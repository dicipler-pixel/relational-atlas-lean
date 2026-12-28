"""Store each failed mixed or phase test in lexicographic order, least bit first."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
import json

report = StringIO()
with redirect_stdout(report):
    import break_octahedron as t
counts = json.loads(report.getvalue())

def mask(name, cases):
    bits = bytearray()
    failures = 0
    for pos, bad in enumerate(cases):
        if pos % 8 == 0:
            bits.append(0)
        if bad:
            failures += 1
            bits[-1] |= 1 << (pos % 8)
    assert counts[name + '_violations'] == failures
    return dict(tests=pos+1, failures=failures, bits=bits.hex())

def mixed_cases(raw):
    data = [(t.mag(x)-1)//4 % 4 for x in t.X] if raw else t.h
    for x, s, i, j in product(t.X,t.X,t.V,t.V):
        if i == j or s & ((1 << i) | (1 << j)):
            continue
        sign = 1 if ((x >> i) & 1) == ((x >> j) & 1) else -1
        if not raw:
            sign = -sign
        predicted = sign % 4 if i//2 != j//2 else 0
        yield t.mixed(data, x ^ s, i, j) != predicted

def phase_cases():
    for x,s in product(t.X,t.X):
        yield t.mag(x ^ s) != t.mag(x)

out = dict(wrong_sign=mask("wrong_sign",mixed_cases(False)),
           raw_floor_code=mask("raw_floor_code",mixed_cases(True)),
           no_switch_phase=mask("no_switch_phase",phase_cases()))
assert [row['tests'] for row in out.values()] == [30720,30720,4096]
print(json.dumps(out,indent=2))
