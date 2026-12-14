import Lean
import Lean.Replay
import Parse
open Lean

def main (args : List String) : IO Unit := do
  let [file, mod, target, dest] := args | throw <| IO.userError "expected certificate module target destination"
  initSearchPath (← findSysroot)
  let exported ← IO.FS.withFile file .read fun h => LeanExport.parseStream (.ofHandle h)
  IO.println "Parsed. Importing Mathlib."
  (← IO.getStdout).flush
  
  let env ← importModules #[{module := "Mathlib".toName}] {} (trustLevel := 0)
  let env := env.setMainModule mod.toName
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for (n,c) in exported.constMap do
    if !(env.contains n) then
      if c.isAxiom || c.isUnsafe || c.isPartial then
        throw <| IO.userError s!"Disallowed new declaration: {n}"
      fresh := fresh.insert n c
  IO.println s!"Certificate {exported.constMap.size}, new {fresh.size}"
  (← IO.getStdout).flush
  unless fresh.contains target.toName do throw <| IO.userError "Missing target"
  let checked := Environment.ofKernelEnv (← env.toKernelEnv.replay fresh)
  unless (checked.toKernelEnv.find? target.toName).isSome do throw <| IO.userError "Target did not replay"
  writeModule checked dest
  IO.println s!"Replayed {target} to {dest}"

