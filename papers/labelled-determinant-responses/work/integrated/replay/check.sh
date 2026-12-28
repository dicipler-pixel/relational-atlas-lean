#!/usr/bin/env bash
# Run without -O. No source inputs are overwritten.
set -euo pipefail
cd "$(dirname "$0")"/..
export PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -B replay/fourier_context.py ../geometry "$out"/contexts.csv > "$out"/report
cmp "$out"/contexts.csv replay/fourier_context.csv
cmp "$out"/report replay/fourier_context.txt
python3 -B replay/squares.py | tee "$out"/squares
cmp "$out"/squares replay/squares.txt
python3 -B replay/history/controls.py | cmp - replay/history/expected.json
python3 -B replay/history/blocks.py ../geometry/braids.json
python3 -B replay/history/words.py ../geometry/braids.json | cmp - replay/history/paths.json
for run in history-plane history-breaker roots-geometry-breaker roots-response-breaker tttf;do
    python3 -B "replay/review/$run.py"
done
echo "PASS combined determinant, geometry, word, sign and Fourier checks"
if [[ "${1:-}" == --full ]];then
    python3 -B replay/review/roots-wall-examples.py
    python3 -B replay/roots/verify.py | cmp - replay/roots/expected.txt
    bash replay/finite.sh
    python3 -B ../geometry/replay.py
    echo "PASS full finite replay"
fi
