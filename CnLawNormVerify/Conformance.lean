import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.ActionVocabulary
import Lean

open Lean CnLaw CnLaw.LawSource CnLaw.LegalModel

private def validAnchor (p : Provision) (quote : String) : Bool :=
  (match p.law with
    | .registered id => !id.trimAscii.isEmpty
    | .pending key title => !key.trimAscii.isEmpty && !title.trimAscii.isEmpty) &&
  !p.edition.trimAscii.isEmpty && !p.paragraph.trimAscii.isEmpty && !quote.trimAscii.isEmpty

private def ordinary (m : String) : Bool := m.startsWith "CnLaw.Semantics."

private def moduleOf (env : Environment) (n : Name) : String :=
  (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i]!.toString) |>.getD ""

private def dependencies (env : Environment) (roots : Array Name) : Std.HashSet Name := Id.run do
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i + 1
    if seen.contains n || !ordinary (moduleOf env n) then continue
    seen := seen.insert n
    if let some c := env.find? n then
      todo := todo ++ c.type.getUsedConstants ++ (c.value?.map (·.getUsedConstants) |>.getD #[])
      match c with
      | .inductInfo d => todo := todo ++ d.ctors.toArray
      | .ctorInfo d => todo := todo.push d.induct
      | _ => pure ()
  return seen

/-- Finite constructor heads of a nonrecursive authored sum; values of payloads
are checked by explicit source-bound slices, not inferred from constructor names. -/
private def enumerationConstructors (n : Name) : MetaM (List Name) := do
  let some (.inductInfo d) := (← getEnv).find? n | return []
  if d.numParams != 0 || d.numIndices != 0 || !d.type.isSort || d.type == mkSort .zero then return []
  if d.isRec || isStructure (← getEnv) n then return []
  if d.ctors.length == 1 && (← getConstInfoCtor d.ctors.head!).numFields != 0 then return []
  return d.ctors

/-- Follow the values inside constructor fields (including products), not
type parameters or mere mentions in source. This preserves role/value pairing
in a single legal mapping while exposing its nested enum constructors. -/
private partial def valueConstructorNames (e : Expr) : MetaM (List (Name × Expr)) := do
  if ← Meta.isProof e then return []
  let e ← Meta.whnf e
  let some name := e.getAppFn.constName? | return []
  let some (.ctorInfo ctor) := (← getEnv).find? name | return []
  let own := if modelTag.hasTag (← getEnv) ctor.induct &&
      !(← enumerationConstructors ctor.induct).isEmpty then [(name,e)] else []
  let fields := e.getAppArgs.extract ctor.numParams (ctor.numParams + ctor.numFields)
  return own ++ (← fields.toList.mapM valueConstructorNames).flatten

/-- Reduce the actual modeled slice, not the string table or an all-constructors default. -/
private partial def listConstructorValues (e : Expr) : MetaM (List (Name × Expr)) := do
  let e ← Meta.whnf e
  if e.isAppOf ``List.nil then return []
  unless e.isAppOf ``List.cons do throwError "cannot reduce enumeration slice: {e}"
  let args := e.getAppArgs
  return (← valueConstructorNames args[1]!) ++ (← listConstructorValues args[2]!)

unsafe def auditSemantics (modules : List String) (sourceRoot : String := ".") (advisory : Bool := false) : MetaM Unit := do
  let env ← getEnv
  let mut errors : Array String := #[]
  let mut roots : Array Name := #[]
  let mut incomplete : Std.HashMap String (Array String) := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!.toString
    if !ordinary m then continue
    for decl in modelTag.ext.getModuleEntries env i do
      let c ← getConstInfo decl
      let modelType ← Meta.whnf c.type
      unless modelType.isAppOf ``LegalModel do continue
      let p ← Meta.evalExpr Provision (mkConst ``Provision) (← Meta.mkAppM ``LegalModel.provision #[mkConst decl])
      let q ← Meta.evalExpr String (mkConst ``String) (← Meta.mkAppM ``LegalModel.quotation #[mkConst decl])
      let support ← Meta.evalExpr (List SourceText) (mkApp (mkConst ``List [0]) (mkConst ``SourceText))
        (← Meta.mkAppM ``LegalModel.supporting #[mkConst decl])
      let complete ← Meta.evalExpr (Option Bool) (mkApp (mkConst ``Option [0]) (mkConst ``Bool))
        (← Meta.mkAppM ``LegalModel.readingCompleteness #[mkConst decl])
      if complete == some true && validAnchor p q && support.all (fun s => validAnchor s.provision s.quotation) then
        roots := roots.push decl
      else if modules.contains m then
        incomplete := incomplete.insert m ((incomplete.getD m #[]).push s!"{decl}: incomplete interpretation/source")
  -- Find source/interpretation-bound, typed adapters from local action types
  -- to the common abstraction. Merely importing Shared is not evidence.
  let mut actionAdapters : Std.HashMap Name (Array Name) := {}
  for decl in roots do
    let modelType ← Meta.whnf (← getConstInfo decl).type
    let target ← Meta.forallTelescope modelType.getAppArgs[0]! fun xs result => do
      if xs.size != 1 then return none
      let result ← Meta.whnf result
      unless result.isAppOf ``List do return none
      let element ← Meta.whnf result.getAppArgs[0]!
      unless element.isConstOf ``CnLaw.Semantics.Shared.ActionVocabulary.Action do return none
      let type ← Meta.whnf (← Meta.inferType xs[0]!)
      return type.constName?
    if let some n := target then
      if actionTypeTag.hasTag env n && moduleOf env n == moduleOf env decl then
        actionAdapters := actionAdapters.insert n ((actionAdapters.getD n #[]).push decl)
  -- A proof-indexed mapping must name the exact list-valued LegalModel in the
  -- same topic module. Neither a second interpretation nor a nonempty table for
  -- some unrelated list can satisfy this requirement.
  let mut mapped : Std.HashSet Name := {}
  let mut mappedConstructors : Std.HashSet Name := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!.toString
    if !ordinary m then continue
    for decl in modelTag.ext.getModuleEntries env i do
      let c ← getConstInfo decl
      let mappingType ← Meta.whnf c.type
      if mappingType.isAppOf ``LegalModel.EnumerationProjection then
        if modules.contains m then
          incomplete := incomplete.insert m ((incomplete.getD m #[]).push
            s!"{decl}: review projection must use norm_projection, not legal_model")
        continue
      unless mappingType.isAppOf ``LegalModel.EnumerationMapping do continue
      let target := mappingType.getAppArgs.back?.bind Expr.constName?
      if let some n := target then
        if roots.contains n && moduleOf env n == m then
          let termsPresent ← Meta.evalExpr Bool (mkConst ``Bool)
            (← Meta.mkAppM ``LegalModel.EnumerationMapping.sourceTermsPresent #[mkConst decl])
          if termsPresent then
            mapped := mapped.insert n
            roots := roots.push decl
            if modules.contains m then
              let values ← listConstructorValues (← Meta.mkAppM ``LegalModel.expected #[mkConst n])
              for (c, value) in values do
                mappedConstructors := mappedConstructors.insert c
                let ctor ← getConstInfoCtor c
                if actionTypeTag.hasTag env ctor.induct then
                  if let #[adapter] := actionAdapters.getD ctor.induct #[] then
                    let ap ← Meta.evalExpr Provision (mkConst ``Provision)
                      (← Meta.mkAppM ``LegalModel.provision #[mkConst adapter])
                    let aq ← Meta.evalExpr String (mkConst ``String)
                      (← Meta.mkAppM ``LegalModel.quotation #[mkConst adapter])
                    let support ← Meta.evalExpr (List SourceText) (mkApp (mkConst ``List [0]) (mkConst ``SourceText))
                      (← Meta.mkAppM ``LegalModel.supporting #[mkConst adapter])
                    let p ← Meta.evalExpr Provision (mkConst ``Provision)
                      (← Meta.mkAppM ``LegalModel.provision #[mkConst n])
                    let q ← Meta.evalExpr String (mkConst ``String)
                      (← Meta.mkAppM ``LegalModel.quotation #[mkConst n])
                    unless (⟨ap, aq⟩ :: support).contains (⟨p, q⟩ : SourceText) do
                      incomplete := incomplete.insert m ((incomplete.getD m #[]).push
                        s!"{decl}: shared action adapter {adapter} lacks exact source for {n}")
                    let f ← Meta.mkAppM ``LegalModel.expected #[mkConst adapter]
                    let sharedType := mkApp (mkConst ``List [0]) (mkConst ``CnLaw.Semantics.Shared.ActionVocabulary.Action)
                    let shared ← Meta.evalExpr (List CnLaw.Semantics.Shared.ActionVocabulary.Action) sharedType (mkApp f value)
                    if shared.isEmpty then
                      incomplete := incomplete.insert m ((incomplete.getD m #[]).push s!"{decl}: unmapped shared action value {c}")
                  else
                    incomplete := incomplete.insert m ((incomplete.getD m #[]).push s!"{decl}: action value {c} has no unique source-bound Shared action adapter")
          else if modules.contains m then
            incomplete := incomplete.insert m ((incomplete.getD m #[]).push s!"{decl}: canonical terms missing from model quotation")
        else if modules.contains m then
          incomplete := incomplete.insert m ((incomplete.getD m #[]).push s!"{decl}: enumeration mapping must reference a complete model in the same topic")
  -- Independent review descriptors have their own classification, and their
  -- dependent target must be the exact complete legal model in the same topic.
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!.toString
    if !ordinary m then continue
    for decl in projectionTag.ext.getModuleEntries env i do
      let ty ← Meta.whnf (← getConstInfo decl).type
      unless ty.isAppOf ``LegalModel.EnumerationProjection do
        if modules.contains m then
          incomplete := incomplete.insert m ((incomplete.getD m #[]).push
            s!"{decl}: norm_projection requires an EnumerationProjection")
        continue
      if let some n := ty.getAppArgs.back?.bind Expr.constName? then
        if roots.contains n && moduleOf env n == m then
          -- Validate association but never mark arbitrary test dependencies as
          -- source-bound normative models.
          continue
      if modules.contains m then
        incomplete := incomplete.insert m ((incomplete.getD m #[]).push
          s!"{decl}: review projection must name a complete model in the same topic")
  for decl in roots do
    let c ← getConstInfo decl
    let m := moduleOf env decl
    let modelType ← Meta.whnf c.type
    if modules.contains m && modelType.isAppOf ``LegalModel then
      let meaningType ← Meta.whnf modelType.getAppArgs[0]!
      if meaningType.isAppOf ``List && !mapped.contains decl then
        incomplete := incomplete.insert m ((incomplete.getD m #[]).push s!"{decl}: missing complete EnumerationMapping")
  let covered := dependencies env roots
  let mut byModule : Std.HashMap String (Array (Name × ConstantInfo)) := {}
  for (n, c) in env.constants.toList do
    let m := moduleOf env n
    if modules.contains m then
      byModule := byModule.insert m ((byModule.getD m #[]).push (n, c))
  for m in modules do
    let before := errors.size
    errors := errors ++ incomplete.getD m #[]
    -- Follow the actual per-module import DAG, not the union across unrelated
    -- modules in a full inventory.
    let mut imports := env.header.moduleNames.filter (fun n => n.toString == m)
    let mut visited : Std.HashSet Name := {}
    let mut j := 0
    while j < imports.size do
      let dep := imports[j]!
      j := j + 1
      if visited.contains dep then continue
      visited := visited.insert dep
      let s := dep.toString
      if s == "CnLawNational" || s.startsWith "CnLawNational." ||
         s == "CnLawNormVerify" || s.startsWith "CnLawNormVerify." ||
         (s.startsWith "CnLaw.Generated." && s.endsWith ".NormVerify") then
        errors := errors.push s!"{m}: forbidden dependency: {s}"
      if let some idx := env.getModuleIdx? dep then
        imports := imports ++ (env.header.moduleData[idx]!.imports.map (·.module))

    let src ← IO.FS.readFile (sourceRoot ++ "/" ++ m.replace "." "/" ++ ".lean")
    let fmap := src.toFileMap
    for (n, c) in byModule.getD m #[] do
      unless (match c with | .defnInfo _ | .inductInfo _ | .opaqueInfo _ | .thmInfo _ => true | _ => false) do continue
      if env.isProjectionFn n then continue
      let some r ← findDeclarationRangesCore? n | continue
      let selected := String.Pos.Raw.extract src (fmap.ofPosition r.selectionRange.pos) (fmap.ofPosition r.selectionRange.endPos)
      -- The compiler supplies the original identifier range; generated deriving
      -- declarations have a different name from that range.
      let authored := n.toString == selected || n.toString.endsWith ("." ++ selected)
      unless authored do continue
      -- Public proof statements must depend on an actual bound legal model;
      -- proof-body references alone do not justify a new normative assertion.
      if let .thmInfo _ := c then
        if let some reason := auxiliaryTag.getParam? env n then
          IO.println s!"REVIEW auxiliary theorem {n}: {reason}"
        else if !(c.type.getUsedConstants.any (fun d =>
            (covered.contains d && modelTag.hasTag env d) ||
            (match env.find? d with
             | some (.ctorInfo ctor) => covered.contains ctor.induct && modelTag.hasTag env ctor.induct
             | _ => false))) then
          errors := errors.push s!"{n}: theorem statement has no bound legal model (classify a pure helper or bind its legal judgment)"
        continue
      let model := modelTag.hasTag env n
      let source := sourceTag.hasTag env n
      let auxiliary := (auxiliaryTag.getParam? env n).isSome
      let projection := projectionTag.hasTag env n
      let result ← Meta.forallTelescope c.type fun _ t => Meta.whnf t
      let reading := result.isAppOf ``Interpretation.Reading
      if (!model && (actionTypeTag.hasTag env n || nonActionTypeTag.hasTag env n)) ||
          (model && (source || auxiliary || projection)) || (source && (auxiliary || projection)) ||
          (auxiliary && (projection || reading || result.isAppOf ``LegalModel ||
            result.isAppOf ``LegalModel.EnumerationProjection || result.isConstOf ``SourceText)) then
        errors := errors.push s!"{n}: incompatible classification"
      else if model then
        let ctors ← enumerationConstructors n
        unless ctors.isEmpty do
          let action := actionTypeTag.hasTag env n
          let nonAction := nonActionTypeTag.hasTag env n
          if action == nonAction then
            errors := errors.push s!"{n}: choose exactly one legal_action or legal_non_action representation role"
          else if action && (actionAdapters.getD n #[]).size != 1 then
            errors := errors.push s!"{n}: missing unique source-bound Shared action adapter"
        for ctor in ctors do
          if let some reason := auxiliaryTag.getParam? env ctor then
            if mappedConstructors.contains ctor then
              errors := errors.push s!"{ctor}: mapped statutory constructor cannot be auxiliary"
            else
              IO.println s!"REVIEW auxiliary constructor {ctor}: {reason}"
          else unless mappedConstructors.contains ctor do
            errors := errors.push s!"{ctor}: missing source-bound enumeration constructor mapping"
        unless covered.contains n do
          errors := errors.push s!"{n}: no complete LegalModel association"
      else if source then
        let s ← Meta.evalExpr SourceText (mkConst ``SourceText) (mkConst n)
        unless validAnchor s.provision s.quotation do
          errors := errors.push s!"{n}: incomplete source anchor"
      else if projection then
        pure () -- exact model association already checked, never a coverage root
      else if auxiliary then
        IO.println s!"REVIEW auxiliary {n}: {(auxiliaryTag.getParam? env n).getD ""}"
      else if reading && covered.contains n then pure ()
      else
        errors := errors.push s!"{n}: unclassified authored declaration"
    IO.println s!"ARCHITECTURE {if errors.size == before then "PASS" else "REVIEW"} {m}: {errors.size - before} issue(s)"
  for e in errors do IO.println s!"ERROR {e}"
  unless errors.isEmpty || advisory do throwError "{errors.size} structural conformance errors"
  IO.println s!"Semantics architecture: {modules.length} module(s), {errors.size} structural issue(s) (not a legal verdict)"
