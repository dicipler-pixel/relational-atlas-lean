#!/usr/bin/env bash
set -eu
# Lean 4.35.0. Reproduce the targets supplied to leanexport by Lake Comparator.
# This only serializes proofs. Run the unmodified comparator under bwrap afterward.
out=${EXPORT_DIR:-.}
mkdir -p "$out"
mapfile -t names < <(python3 -c "import json; c=json.load(open('comparator.json')); print(*c['theorem_names'],*c['definition_names'],*c['permitted_axioms'],sep='\\n')")
test "${#names[@]}" -ge 12
fixed=(Quot Quot.mk Quot.lift Quot.ind "${names[@]}" Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
for m in "$@"; do
  leanexport "$m" -- "${fixed[@]}" > "$out/$m.jsonl"
done
