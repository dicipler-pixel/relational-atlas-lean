#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
P="$(cd "$(dirname "$0")"/.. && pwd)"
cd "$P"/../proofs/controls
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
g++ -O3 -std=c++17 Presented.cpp -o "$out"/presented
"$out"/presented 8 > "$out"/presented.csv 2> "$out"/exceptions.csv
cmp "$out"/presented.csv presented.csv
cmp "$out"/exceptions.csv exceptions.csv
g++ -O2 -std=c++17 -Wall -Wextra G7Audit.cpp -o "$out"/G7Audit
"$out"/G7Audit exceptions.csv > "$out"/independent.csv
cmp "$out"/independent.csv G7Audit.csv
python3 Octahedron.py | cmp - octahedron.json
python3 Expansion.py | cmp - Expansion.json
python3 check_plait.py | cmp - plait.json
python3 check_laurent.py --misses "$out"/row-misses.jsonl | cmp - laurent.json
cmp "$out"/row-misses.jsonl laurent.jsonl

set -eu

g++ -std=c++17 -O3 -Wall -Wextra -Werror Orbit9.cpp -o "$out/orbit9"
"$out/orbit9" >"$out/rows" 2>"$out/exceptions"
cmp "$out/rows" orbit9.csv
cmp "$out/exceptions" orbit9-exceptions.csv
sed '/^int main/,$d;s/\[8\]/[9]/g;s/\[256\]/[512]/g' Presented.cpp >"$out/Predicates.inc"
g++ -std=c++17 -O3 -Wall -Wextra -Werror -I"$out" Cross9.cpp -o "$out/cross9"
"$out/cross9" > "$out/cross9.csv"
tail -1 orbit9.csv | cmp - "$out/cross9.csv"
python3 -B break_octahedron.py | cmp - break_octahedron.json
python3 -B mutation_masks.py | cmp - mutation_masks.json
python3 -B edge_audit.py | cmp - edge_audit.json
python3 -B Disjoint.py | cmp - disjoint.json
