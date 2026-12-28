import Lean
-- Prepend imports of the modules listed in modules.txt before elaborating.
open Lean Meta
#eval show MetaM Unit from do
  let e ← getEnv
  let wanted := (← IO.FS.readFile "modules.txt").splitOn "\n" |>.map String.toName
  for (name, ci) in e.constants.toList do
    let some j := e.getModuleIdxFor? name | continue
    let m := e.header.moduleNames[j.toNat]!
    unless wanted.contains m do continue
    let axs ← collectAxioms name
    for a in axs do
      unless ["propext","Classical.choice","Quot.sound"].contains a.toString do
        throwError "Unexpected axiom {a} in {name}"
    let kind := if ci.isTheorem then "theorem" else "other"
    let t := (← ppExpr ci.type).pretty.replace "\n" " " |>.replace "\t" " "
    IO.println s!"ENTRY\t{m}\t{name}\t{kind}\t{axs}\t{t}"
