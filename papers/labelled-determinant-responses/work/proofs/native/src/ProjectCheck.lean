import LeanChecker
open Lean

-- Replay all archived and new knot declarations together. The starting
-- environment contains the project's external imports only.
unsafe def checkProject : IO Unit := do
  let mut modules := #[]
  for n in ["base","new"] do
    for t in (← IO.FS.readFile ("../checks/" ++ n ++ "-modules.txt")).splitOn "\n" do
      unless t.isEmpty do modules := modules.push t.toName
  let mut ext : Array Import := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for m in modules do
    let path ← findOLean m
    let mut files := #[path]
    for level in [OLeanLevel.server,OLeanLevel.private] do
      let f := level.adjustFileName path
      if ← f.pathExists then files := files.push f
    let parts ← readModuleDataParts files
    let some first := parts[0]? | throw <| IO.userError "empty module"
    let some last := parts.back? | throw <| IO.userError "empty module"
    for imp in first.1.imports do
      if !modules.contains imp.module && !ext.any (fun i => i.module == imp.module) then
        unless imp.module == `Init || (`Mathlib).isPrefixOf imp.module do
          throw <| IO.userError s!"Unexpected external import {imp.module}"
        ext := ext.push { module := imp.module }
    for ci in last.1.constants do
      constants := constants.insert ci.name ci
  let (_,st) ← (importModulesCore ext).run
  let env ← finalizeImport st ext {} 0 false false (isModule := true)
  IO.println s!"external roots {ext.size}, project modules {modules.size}, constants {constants.size}"
  for m in modules do
    if env.header.moduleNames.contains m then
      throw <| IO.userError s!"Project import leaked into reference environment {m}"
  discard <| env.toKernelEnv.replay constants
  IO.println "PASS all project declarations replayed"
#eval checkProject
