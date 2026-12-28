"""Offline source replay. Run with Lean 4.35 and the pinned Mathlib environment."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
CONFIG = json.loads((ROOT / 'comparator.json').read_text())


def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def run(*cmd, **kwargs):
    print('+', *cmd, flush=True)
    return subprocess.run(cmd, check=True, **kwargs)


def compile_exports(work, env):
    """Compile from source with only approved dependencies in the search path."""
    work.mkdir(exist_ok=False)
    lib = work / 'lib'
    (lib / 'Knot').mkdir(parents=True)
    paths = [Path(item).resolve() for item in env.get('LEAN_PATH', '').split(os.pathsep)
             if item and Path(item).is_dir()]
    paths = [p for p in paths if p != ROOT / '.lake/build/lib/lean'
             and p != ROOT and not (p / 'Knot').exists()
             and not (p / 'Solution.olean').exists() and not (p / 'Challenge.olean').exists()]
    if not any((p / 'Mathlib').is_dir() for p in paths):
        raise SystemExit('Provide the pinned Mathlib dependency environment in LEAN_PATH.')
    env['LEAN_PATH'] = os.pathsep.join(map(str, [lib, *paths]))
    env['EXPORT_DIR'] = str(work)
    shutil.copyfile(ROOT / 'comparator.json', work / 'comparator.json')
    proof_files = []
    with (ROOT / 'sources.tsv').open() as f:
        for row in csv.DictReader(f, delimiter='\t'):
            src = Path(row['module'].replace('.', '/') + '.lean')
            if digest(ROOT / src) != row['candidate_sha256']:
                raise SystemExit(f'Candidate source hash mismatch in {src}')
            proof_files.append(src)
    for m in ['Challenge', 'Solution']:
        for src in ([] if m == 'Challenge' else proof_files) + [Path(m + '.lean')]:
            run('lean', '-j1', *(['-DwarningAsError=true'] if m == 'Solution' else []),
                '-o', lib / src.with_suffix('.olean'), src, cwd=ROOT, env=env)
        run('bash', 'export.sh', m, cwd=ROOT, env=env)
        check = work / (m + '-check.lean')
        check.write_text(f'import {m}\n' +
                         ''.join('#check @' + n + '\n' for n in CONFIG['theorem_names']) +
                         ''.join('#print axioms ' + n + '\n' for n in CONFIG['theorem_names']))
        audit = run('lean', '-j1', check, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                    text=True).stdout
        (work / (m + '-check.txt')).write_text(audit)
    c, s = [(work / (m + '-check.txt')).read_text().splitlines()
            for m in ['Challenge', 'Solution']]
    n = len(CONFIG['theorem_names'])
    if c[:-n] != s[:-n]:
        raise SystemExit('Printed types disagree')
    for name, line in zip(CONFIG['theorem_names'], s[-n:]):
        prefix = f"'{name}' depends on axioms: ["
        if not line.startswith(prefix) or not line.endswith(']'):
            raise SystemExit(f'Unexpected axiom report for {name}')
        if set(line[len(prefix):-1].split(', ')) - set(CONFIG['permitted_axioms']):
            raise SystemExit(f'Axiom mismatch for {name}')
    (work / 'manifest').write_text(''.join(
        f'{digest(work / f)}  {f}\n' for f in ['Challenge.jsonl', 'Solution.jsonl', 'comparator.json']))
    print((work / 'manifest').read_text())


def verify(work):
    if digest(ROOT / 'comparator.json') != digest(work / 'comparator.json'):
        raise SystemExit('Configuration mismatch')
    run('sha256sum', '-c', 'manifest', cwd=work)
    run('lake', 'comparator', '--challenge-from-export', 'Challenge.jsonl',
        '--solution-from-export', 'Solution.jsonl', cwd=work)


def negative_case(work, env, old, changed, target):
    """Require a specific rejection while preserving all target names."""
    with tempfile.TemporaryDirectory() as d:
        here = Path(d)
        challenge = (ROOT / 'Challenge.lean').read_text()
        if challenge.count(old) != 1:
            raise SystemExit('Cannot locate the statement or definition to perturb')
        (here / 'Challenge.lean').write_text(challenge.replace(old, changed))
        env['LEAN_PATH'] = str(here) + os.pathsep + env['LEAN_PATH']
        env['EXPORT_DIR'] = str(here)
        run('lean', '-j1', '-o', 'Challenge.olean', 'Challenge.lean', cwd=here, env=env)
        run('bash', 'export.sh', 'Challenge', cwd=ROOT, env=env)
        result = subprocess.run(['lake', 'comparator', '--challenge-from-export', here / 'Challenge.jsonl',
                                 '--solution-from-export', 'Solution.jsonl'], cwd=work, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout)
        if result.returncode != 1 or f"'{target}'" not in result.stdout:
            raise SystemExit('Negative control did not fail for the intended reason')


def negative(work, env):
    cases = [
        ('cost A ≤ Fintype.card ι - 3', 'cost A ≤ Fintype.card ι - 4', 'Knot.Protocol.short_fibre'),
        ('2 ^ (cost A - Drift.delta A) := by sorry', '2 ^ cost A := by sorry', 'Knot.Corrected.short_count'),
        ('s.card ≤ 2 → a s = b s', 's.card ≤ 1 → a s = b s', 'Knot.Short.agree'),
    ]
    for a, b, target in cases:
        negative_case(work, env.copy(), a, b, target)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['export', 'verify', 'negative'])
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    env = os.environ.copy()
    env['LEAN_NUM_THREADS'] = '1'
    if 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' not in subprocess.check_output(
            ['lean', '--version'], text=True):
        raise SystemExit('Expected Lean 4.35.0 release')
    directory = args.directory.resolve()
    if args.mode == 'export':
        compile_exports(directory, env)
    elif args.mode == 'verify':
        verify(directory)
    else:
        negative(directory, env)
