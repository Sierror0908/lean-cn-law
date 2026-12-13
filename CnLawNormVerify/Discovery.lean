import CnLaw.Kernel.LegalModel.Attributes
import Lean

/-! 仅供生成器使用：从已编译的模型环境取得标记声明，不分析 Lean 源文件。 -/
open Lean CnLaw CnLaw.LawSource CnLaw.LegalModel

private def identityFields : LawIdentity → List (String × Json)
  | .registered id => [("registration", toJson "registered"), ("law", toJson id), ("title", toJson "")]
  | .pending key title => [("registration", toJson "pending"), ("law", toJson key), ("title", toJson title)]

unsafe def discoverNormVerify : MetaM Unit := do
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    let mut directModels : Array Name := #[]
    let mut mappings : Array (Name × Name) := #[]
    let mut projections : Array (Name × Name) := #[]
    for decl in modelTag.ext.getModuleEntries env i do
      let info ← getConstInfo decl
      let ty ← Meta.whnf info.type
      if ty.isAppOf ``LegalModel then
        directModels := directModels.push decl
        continue
      if ty.isAppOf ``LegalModel.EnumerationMapping then
        if let some target := ty.getAppArgs.back?.bind Expr.constName? then
          mappings := mappings.push (target, decl)
        continue

      let kind := match info with | .inductInfo _ => "model_type" | _ => "model"
      let row := Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson kind)]
      IO.println row.compress
    for decl in projectionTag.ext.getModuleEntries env i do
      let ty ← Meta.whnf (← getConstInfo decl).type
      if ty.isAppOf ``LegalModel.EnumerationProjection then
        if let some target := ty.getAppArgs.back?.bind Expr.constName? then
          projections := projections.push (target, decl)
    for decl in sourceTag.ext.getModuleEntries env i do
      let source ← Meta.evalExpr SourceText (mkConst ``SourceText) (mkConst decl)
      let p := source.provision
      let row := Json.mkObj (identityFields p.law ++ [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson "source"),
        ("edition", toJson p.edition), ("article", toJson p.article.base),
        ("suffix", toJson p.article.suffix), ("paragraph", toJson p.paragraph), ("quotation", toJson source.quotation)])
      IO.println row.compress
    for decl in directModels do
      let info ← getConstInfo decl
      let direct := true
      -- A direct list-valued model has the same comparison shape as a former scope binding.
      -- Classify by inferred type, not its declaration name or legal domain.
      let ty ← Meta.whnf info.type
      let meaning ← Meta.whnf ty.getAppArgs[0]!
      let listModel := meaning.isAppOf ``List
      -- Normalize type aliases even under List and qualify names so duplicate
      -- detection cannot be bypassed by a new spelling of the same type.
      let normalized ← Meta.reduceAll meaning
      let meaningType := (← withOptions (fun o => o.setBool `pp.fullNames true) (Meta.ppExpr normalized)).pretty
      let provisionProjection := ``LegalModel.provision
      let quotationProjection := ``LegalModel.quotation
      let p ← Meta.evalExpr Provision (mkConst ``Provision) (← Meta.mkAppM provisionProjection #[mkConst decl])
      let q ← Meta.evalExpr String (mkConst ``String) (← Meta.mkAppM quotationProjection #[mkConst decl])
      let supportingProjection := ``LegalModel.supporting
      let supporting ← Meta.evalExpr (List SourceText) (mkApp (mkConst ``List [0]) (mkConst ``SourceText))
          (← Meta.mkAppM supportingProjection #[mkConst decl])
      let completenessProjection := ``LegalModel.readingCompleteness
      let completeness ← Meta.evalExpr (Option Bool) (mkApp (mkConst ``Option [0]) (mkConst ``Bool))
          (← Meta.mkAppM completenessProjection #[mkConst decl])
      let readingState := match completeness with
        | none => "missing"
        | some false => "incomplete"
        | some true => "declared"
      let supportingJson := supporting.map fun source =>
        let p := source.provision
        Json.mkObj (identityFields p.law ++ [("module", toJson env.header.moduleNames[i]!.toString),
          ("edition", toJson p.edition), ("article", toJson p.article.base), ("suffix", toJson p.article.suffix),
          ("paragraph", toJson p.paragraph), ("quotation", toJson source.quotation)])
      -- Only the actual normative model body/type supplies legal coverage.
      -- An auxiliary review descriptor may contain arbitrary test inputs.
      let used := (info.value?.map (·.getUsedConstants) |>.getD #[]) ++ info.type.getUsedConstants
      let mut modelRefs : Array Name := #[]
      let mut typeRefs : Array Name := #[]
      for ref in used do
        match env.find? ref with
        | some (.inductInfo _) =>
          if modelTag.hasTag env ref && !typeRefs.contains ref then
            typeRefs := typeRefs.push ref
        | some (.ctorInfo c) =>
          if modelTag.hasTag env c.induct && !typeRefs.contains c.induct then
            typeRefs := typeRefs.push c.induct
        | some (.defnInfo d) =>
          if modelTag.hasTag env ref && !modelRefs.contains ref then
            modelRefs := modelRefs.push ref
            for t in d.type.getUsedConstants do
              if modelTag.hasTag env t &&
                  (match env.find? t with | some (.inductInfo _) => true | _ => false) &&
                  !typeRefs.contains t then
                typeRefs := typeRefs.push t
        | _ => pure ()
      -- Marked record/inductive fields are part of the representation too.
      -- Follow only marked types, never treat a shared type as a duplicate judgment.
      let mut typeIndex := 0
      while typeIndex < typeRefs.size do
        let name := typeRefs[typeIndex]!
        if let some (.inductInfo induct) := env.find? name then
          for ctor in induct.ctors do
            if let some (.ctorInfo c) := env.find? ctor then
              for t in c.type.getUsedConstants do
                if modelTag.hasTag env t &&
                    (match env.find? t with | some (.inductInfo _) => true | _ => false) &&
                    !typeRefs.contains t then
                  typeRefs := typeRefs.push t
        typeIndex := typeIndex + 1
      -- A direct model may define its judgment inline, without a separately named function.
      if direct && modelRefs.isEmpty then
        modelRefs := #[decl]
        IO.println (Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
          ("declaration", toJson decl.toString), ("kind", toJson "model")]).compress
      let mut coveredRefs := modelRefs
      let mut ci := 0
      while ci < coveredRefs.size do
        let ref := coveredRefs[ci]!
        ci := ci + 1
        if let some d := env.find? ref then
          for r in d.value?.map (·.getUsedConstants) |>.getD #[] do
            if modelTag.hasTag env r && !coveredRefs.contains r then
              if let some j := env.getModuleIdxFor? r then
                if env.header.moduleNames[j]! == env.header.moduleNames[i]! then
                  coveredRefs := coveredRefs.push r
      let row := Json.mkObj (identityFields p.law ++ [("coveredModels", toJson (coveredRefs.map Name.toString)), ("directModel", toJson direct), ("meaningType", toJson meaningType), ("reading", toJson readingState), ("models", toJson (modelRefs.map Name.toString)), ("enumerationMappings", toJson ((mappings.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("enumerationProjections", toJson ((projections.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("modelTypes", toJson (typeRefs.map Name.toString)), ("supporting", toJson supportingJson), ("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson (if listModel then "scope" else "value")),
        ("edition", toJson p.edition), ("article", toJson p.article.base),
        ("suffix", toJson p.article.suffix), ("paragraph", toJson p.paragraph), ("quotation", toJson q)])
      IO.println row.compress
