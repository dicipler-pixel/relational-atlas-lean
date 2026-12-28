#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
export PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -B replay/components.py
python3 -B replay/atlas.py
python3 -B replay/quartic.py
python3 -B replay/review/history-modular.py
python3 -B replay/review/history-smith.py
python3 -B replay/roots/sixth_lift.py --output "$out"/lift.csv
cmp "$out"/lift.csv replay/roots/lift.csv
echo "PASS additional finite checks"
