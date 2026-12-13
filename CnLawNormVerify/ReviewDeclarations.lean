import Lean

/-! Offline only. Read requested names as data, never as Lean source.
    Follow project declarations in propositions and definitions, not theorem proofs. -/

open Lean

-- Closed expressions use de Bruijn indices. Drop source metadata and binder
-- spellings, keep binder visibility, literal values, projections and universes.
private def encode (params : List Name) (e : Expr) : Json :=
  let rec visit : Expr → Json
    | .bvar i => .arr #[.str "bound", toJson i]
    | .sort u => .arr #[.str "sort", .str (reprStr u)]
    | .const n us => .arr #[.str "const", .str n.toString, toJson (us.map reprStr)]
    | .app f a => .arr #[.str "app", visit f, visit a]
    | .lam _ t b bi => .arr #[.str "lam", toJson bi.toUInt64, visit t, visit b]
    | .forallE _ t b bi => .arr #[.str "forall", toJson bi.toUInt64, visit t, visit b]
    | .letE _ t v b _ => .arr #[.str "let", visit t, visit v, visit b]
    | .lit (.natVal n) => .arr #[.str "nat", toJson n]
    | .lit (.strVal s) => .arr #[.str "str", .str s]
    | .proj n i b => .arr #[.str "proj", .str n.toString, toJson i, visit b]
    | .mdata _ b => visit b
    | .fvar _ | .mvar _ => panic! "expected a closed declaration"
  visit (e.instantiateLevelParams params (params.zipIdx.map fun (_, i) => .param (.num .anonymous i)))

private def projectDecl (env : Environment) (n : Name) : IO Bool := do
  let some idx := env.getModuleIdxFor? n
    | throw <| IO.userError s!"unresolved declaration: {n}"
  return (`CnLaw).isPrefixOf env.header.moduleNames[idx.toNat]!

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let requested ← IO.ofExcept (Json.parse input >>= fromJson? (α := List String))
  let roots := Std.HashSet.ofList requested
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `CnLaw}] {}
  let mut todo := #[]
  for (n, ci) in env.constants do
    if ci.isTheorem && !isPrivateName n && roots.contains n.toString then
      if ← projectDecl env n then todo := todo.push n
  let mut seen : NameSet := {}
  let mut rows := #[]
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"missing declaration: {n}"
    -- Never let an unresolved root reappear as a seemingly resolved dependency.
    if roots.contains n.toString && (!ci.isTheorem || isPrivateName n) then
      throw <| IO.userError s!"requested theorem is a non-public or non-theorem dependency: {n}"
    let value := ci.value? (allowOpaque := !ci.isTheorem)
    let mut refs := ci.type.getUsedConstants
    if let some v := value then refs := refs ++ v.getUsedConstants
    -- Preserve constructor order in the signature even though graph edges are sets.
    let mut signature := encode ci.levelParams ci.type
    if let .inductInfo ind := ci then
      refs := refs ++ ind.ctors.toArray
      signature := .arr #[.str "inductive", signature, toJson ind.numParams,
        toJson (ind.ctors.map Name.toString)]
    let mut deps := #[]
    for dep in refs do
      if ← projectDecl env dep then
        deps := deps.push dep.toString
        todo := todo.push dep
    rows := rows.push (Json.mkObj [
      ("name", toJson n.toString),
      ("type", toJson signature.compress),
      ("value", toJson (value.map fun v => (encode ci.levelParams v).compress)),
      ("deps", toJson deps)])
  IO.println (Json.arr rows).compress
