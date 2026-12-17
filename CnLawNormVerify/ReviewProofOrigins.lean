import Lean

/-! Independent source ownership witness. Does not change the graph extractor. -/
open Lean

def main : IO Unit := do
  let input ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd))
  let roots ← IO.ofExcept (input.getObjValAs? (List String) "roots")
  let modules ← IO.ofExcept (input.getObjValAs? (List String) "modules")
  let requested := Std.HashSet.ofList roots
  initSearchPath (← findSysroot)
  let env ← importModules (modules.toArray.map fun name => { module := name.toName }) {}
  let mut result := []
  for (name, ci) in env.constants do
    if requested.contains name.toString && ci.isTheorem && !isPrivateName name then
      let some idx := env.getModuleIdxFor? name
        | throw <| IO.userError s!"missing declaration module: {name}"
      let module := env.header.moduleNames[idx.toNat]!
      result := (name.toString, toJson module.toString) :: result
  IO.println (Json.mkObj result).compress
