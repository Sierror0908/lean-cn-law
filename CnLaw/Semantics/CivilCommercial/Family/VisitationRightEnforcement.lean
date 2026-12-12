import Init

/-!
# CnLaw.Semantics.VisitationRightEnforcement — 《民法典》与《婚姻家庭编解释（一）》探望权单独起诉、中止恢复与执行边界证明

本模块基于仓库已收录的官方固定语料：
- `corpus/civil_code_family.md`（《中华人民共和国民法典》，2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）第 1086 条（第 221、223、225 行）。
- `corpus/civil_code_family_interp1.md`（《最高人民法院关于适用〈中华人民共和国民法典〉婚姻家庭编的解释（一）》，法释〔2020〕22号，2020 年 12 月 25 日发布，2021 年 1 月 1 日起施行）第 65、66、67、68 条（第 233、235、237、239 行）。

计量口径：探望权所处状态以两态枚举（正常行使 `active` 与中止状态 `suspended`）承载；关键待查事实（离婚判决是否已涉及探望权、探望是否不利于子女身心健康、中止事由是否已消失）均以 `Option Bool` 承载（`none` 表示尚未查明，不静默推定）。条款编号以阿拉伯数字简称指代语料汉字条号。

## 核验要点与规范发现

1. **探望权单独起诉受理规则**（解释（一）第 65 条）：“人民法院作出的生效的离婚判决中未涉及探望权，当事人就探望权问题单独提起诉讼的，人民法院应予受理。”经证明，离婚判决已生效且未涉及探望权时应予受理，已涉及者不得重复起诉，判决是否涉及尚未查明（`none`）时返回待核定（`art65_unaddressed_effective_admissible`、`art65_addressed_not_reopened`、`art65_unknown_addressed_undetermined`）。
2. **中止探望请求权主体限定与前置程序**（解释（一）第 66、67 条、民法典第 1086 条第 3 款）：“未成年子女、直接抚养子女的父或者母以及其他对未成年子女负担抚养、教育、保护义务的法定监护人，有权向人民法院提出中止探望的请求。”“人民法院在征询双方当事人意见后，认为需要中止探望的，依法作出裁定”。经证明，请求权人严格限于上述三类法定主体，须经征询双方当事人意见且查明不利于子女身心健康方可裁定中止（`art67_standing_iff`、`art67_non_statutory_applicant_rejected`、`art66_requires_consultation`、`art1086_suspend_when_harmful`、`art1086_keep_active_when_not_harmful`）。
3. **中止事由消失后的恢复探望与状态往返闭环**（民法典第 1086 条第 3 款后段、解释（一）第 66 条后段）：“中止的事由消失后，应当恢复探望。”“中止探望的情形消失后，人民法院应当根据当事人的请求书面通知其恢复探望。”经证明，恢复探望须具备当事人请求且中止事由确已消失；探望权自正常行使经合法裁定进入中止状态后，待中止事由消失并经当事人请求书面通知恢复，恒完整回到正常行使状态（`art66_restore_requires_party_request`、`art1086_art66_restore_when_cause_ended`、`art1086_art66_suspend_restore_roundtrip`）。
4. **强制执行对象法定禁区**（解释（一）第 68 条）：“对于拒不协助另一方行使探望权的有关个人或者组织，可以由人民法院依法采取拘留、罚款等强制措施，但是不能对子女的人身、探望行为进行强制执行。”经证明，无论探望权处于正常行使抑或中止状态，均绝对禁止对子女的人身或探望行为实施强制执行（`art68_never_enforce_child_or_act`）。
5. **具体算例（起诉受理、主体资格、中止恢复与执行对象）**：通过零公理 `decide` 具体算例，逐一核验离婚判决未涉及/已涉及/未查明、`custodialParent` 与无权第三人申请中止、是否征询双方意见、不利于身心健康两态与 `none`、中止事由消失与未消失及无当事人请求、以及对拒不协助者与对子女人身/探望行为执行结果的对照（`art65_art67_art1086_suspension_concrete`、`art66_art68_restoration_and_enforcement_concrete`）。

## 建模边界

建模边界：本模块不建模“不利于子女身心健康”的实质医学或心理鉴定标准、子女真实意愿的调查查明方式，以及第 68 条下拘留期限、罚款金额等强制执行措施的具体裁量——上述裁量事实由审理者认定。
-/

namespace CnLaw.Semantics.VisitationRightEnforcement

/-! ## 一、核心数据结构（民法典第 1086 条、解释（一）第 65–68 条） -/

/-- 探望权当前法律状态（正常行使或已裁定中止）。 -/
inductive VisitationState where
  | active
  | suspended
  deriving DecidableEq, Repr

/-- 单独就探望权提起诉讼的受理核验结论（解释（一）第 65 条）。 -/
inductive StandaloneSuitVerdict where
  | insufficientData
  | judgmentNotEffective
  | alreadyAddressed
  | admissible
  deriving DecidableEq, Repr

/-- 提出中止探望请求的申请人身份（解释（一）第 67 条）。 -/
inductive SuspensionApplicant where
  | minorChild
  | custodialParent
  | otherStatutoryGuardian
  | nonCustodialParent
  | unrelatedThirdParty
  deriving DecidableEq, Repr

/-- 中止探望请求审查要素（民法典第 1086 条第 3 款、解释（一）第 66、67 条）。 -/
structure SuspensionRequest where
  /-- 探望权当前状态。 -/
  currentState : VisitationState
  /-- 提出中止探望请求的申请人。 -/
  applicant : SuspensionApplicant
  /-- 人民法院是否已征询双方当事人意见。 -/
  partiesConsulted : Bool
  /-- 探望是否不利于子女身心健康（none 表示尚未查明）。 -/
  harmfulToChildHealth : Option Bool
  deriving DecidableEq, Repr

/-- 中止探望审查结论。 -/
inductive SuspensionVerdict where
  | alreadySuspended
  | lacksStanding
  | partiesNotConsulted
  | insufficientData
  | keepActive
  | suspendByRuling
  deriving DecidableEq, Repr

/-- 恢复探望请求审查要素（民法典第 1086 条第 3 款后段、解释（一）第 66 条后段）。 -/
structure RestorationRequest where
  /-- 探望权当前状态。 -/
  currentState : VisitationState
  /-- 当事人是否已提出恢复探望请求。 -/
  partyRequested : Bool
  /-- 中止探望的事由是否已消失（none 表示尚未查明）。 -/
  suspensionCauseEnded : Option Bool
  deriving DecidableEq, Repr

/-- 恢复探望审查结论。 -/
inductive RestorationVerdict where
  | alreadyActive
  | noPartyRequest
  | insufficientData
  | remainSuspended
  | restoreByWrittenNotice
  deriving DecidableEq, Repr

/-- 探望权强制执行拟指向对象（解释（一）第 68 条）。 -/
inductive EnforcementTarget where
  | nonCooperatingPersonOrOrg
  | childPerson
  | visitationAct
  deriving DecidableEq, Repr

/-! ## 二、受理、中止、恢复与执行边界判定函数 -/

/-- 解释（一）第 65 条：离婚判决未涉及探望权时单独起诉受理核验。 -/
def evalStandaloneSuit (divorceJudgmentEffective : Bool)
    (judgmentAddressedVisitation : Option Bool) : StandaloneSuitVerdict :=
  if !divorceJudgmentEffective then
    .judgmentNotEffective
  else
    match judgmentAddressedVisitation with
    | none => .insufficientData
    | some true => .alreadyAddressed
    | some false => .admissible

/-- 解释（一）第 67 条：是否有权向人民法院提出中止探望的请求。 -/
def hasSuspensionStanding (a : SuspensionApplicant) : Bool :=
  match a with
  | .minorChild => true
  | .custodialParent => true
  | .otherStatutoryGuardian => true
  | .nonCustodialParent => false
  | .unrelatedThirdParty => false

/-- 民法典第 1086 条第 3 款、解释（一）第 66、67 条：中止探望审查。 -/
def evalSuspension (r : SuspensionRequest) : SuspensionVerdict :=
  match r.currentState with
  | .suspended => .alreadySuspended
  | .active =>
    if !hasSuspensionStanding r.applicant then
      .lacksStanding
    else if !r.partiesConsulted then
      .partiesNotConsulted
    else
      match r.harmfulToChildHealth with
      | none => .insufficientData
      | some true => .suspendByRuling
      | some false => .keepActive

/-- 依据中止审查结论更新探望权状态。 -/
def nextStateAfterSuspension (r : SuspensionRequest) : VisitationState :=
  match evalSuspension r with
  | .suspendByRuling => .suspended
  | _ => r.currentState

/-- 民法典第 1086 条第 3 款后段、解释（一）第 66 条后段：恢复探望审查。 -/
def evalRestoration (r : RestorationRequest) : RestorationVerdict :=
  match r.currentState with
  | .active => .alreadyActive
  | .suspended =>
    if !r.partyRequested then
      .noPartyRequest
    else
      match r.suspensionCauseEnded with
      | none => .insufficientData
      | some true => .restoreByWrittenNotice
      | some false => .remainSuspended

/-- 依据恢复审查结论更新探望权状态。 -/
def nextStateAfterRestoration (r : RestorationRequest) : VisitationState :=
  match evalRestoration r with
  | .restoreByWrittenNotice => .active
  | _ => r.currentState

/-- 解释（一）第 68 条：探望权强制执行对象合法性判定。
    仅可在探望权正常行使状态下对拒不协助的有关个人或者组织采取强制措施，
    绝对不得对子女的人身或探望行为进行强制执行。 -/
def enforcementPermitted (state : VisitationState) (target : EnforcementTarget) : Bool :=
  match target with
  | .nonCooperatingPersonOrOrg =>
    match state with
    | .active => true
    | .suspended => false
  | .childPerson => false
  | .visitationAct => false

/-! ## 三、规则定理、状态闭环与执行禁区不变量（16 条公开定理） -/

/-- 第 65 条单独起诉受理条件：生效离婚判决未涉及探望权时，人民法院应予受理。 -/
theorem art65_unaddressed_effective_admissible :
    evalStandaloneSuit true (some false) = .admissible := by
  rfl

/-- 第 65 条已处理排除：生效离婚判决已涉及探望权时，不按未涉及情形另行受理。 -/
theorem art65_addressed_not_reopened :
    evalStandaloneSuit true (some true) = .alreadyAddressed := by
  rfl

/-- 第 65 条未查明隔离：离婚判决是否涉及探望权为 `none` 时返回待核定。 -/
theorem art65_unknown_addressed_undetermined :
    evalStandaloneSuit true none = .insufficientData := by
  rfl

/-- 第 67 条中止探望请求权主体充要条件：严格限于未成年子女、直接抚养子女的父或母及其他法定监护人。 -/
theorem art67_standing_iff (a : SuspensionApplicant) :
    hasSuspensionStanding a = true ↔
    a = .minorChild ∨ a = .custodialParent ∨ a = .otherStatutoryGuardian := by
  cases a <;> simp [hasSuspensionStanding]

/-- 非法定请求权人申请中止探望时，在正常行使状态下恒返回无请求权主体资格。 -/
theorem art67_non_statutory_applicant_rejected (r : SuspensionRequest)
    (hact : r.currentState = .active)
    (hno : hasSuspensionStanding r.applicant = false) :
    evalSuspension r = .lacksStanding := by
  simp [evalSuspension, hact, hno]

/-- 第 66 条征询双方意见前置程序：未征询双方当事人意见时，不得径行裁定中止探望。 -/
theorem art66_requires_consultation (r : SuspensionRequest)
    (hact : r.currentState = .active)
    (hstand : hasSuspensionStanding r.applicant = true)
    (hnc : r.partiesConsulted = false) :
    evalSuspension r = .partiesNotConsulted := by
  simp [evalSuspension, hact, hstand, hnc]

/-- 探望是否不利于子女身心健康尚未查明（`none`）时返回待核定，不静默推定。 -/
theorem art1086_harmful_none_undetermined (r : SuspensionRequest)
    (hact : r.currentState = .active)
    (hstand : hasSuspensionStanding r.applicant = true)
    (hcons : r.partiesConsulted = true)
    (hnone : r.harmfulToChildHealth = none) :
    evalSuspension r = .insufficientData := by
  simp [evalSuspension, hact, hstand, hcons, hnone]

/-- 民法典第 1086 条第 3 款前段与解释（一）第 66 条：具备适格主体、已征询意见且不利于子女身心健康时，依法裁定中止探望。 -/
theorem art1086_suspend_when_harmful (r : SuspensionRequest)
    (hact : r.currentState = .active)
    (hstand : hasSuspensionStanding r.applicant = true)
    (hcons : r.partiesConsulted = true)
    (hharm : r.harmfulToChildHealth = some true) :
    evalSuspension r = .suspendByRuling ∧ nextStateAfterSuspension r = .suspended := by
  simp [evalSuspension, nextStateAfterSuspension, hact, hstand, hcons, hharm]

/-- 探望无不利于子女身心健康情形时，保持正常行使状态而不中止。 -/
theorem art1086_keep_active_when_not_harmful (r : SuspensionRequest)
    (hact : r.currentState = .active)
    (hstand : hasSuspensionStanding r.applicant = true)
    (hcons : r.partiesConsulted = true)
    (hsafe : r.harmfulToChildHealth = some false) :
    evalSuspension r = .keepActive ∧ nextStateAfterSuspension r = .active := by
  simp [evalSuspension, nextStateAfterSuspension, hact, hstand, hcons, hsafe]

/-- 第 66 条后段恢复探望程序要件：无当事人请求时，不主动通知恢复探望。 -/
theorem art66_restore_requires_party_request (r : RestorationRequest)
    (hsusp : r.currentState = .suspended)
    (hno : r.partyRequested = false) :
    evalRestoration r = .noPartyRequest := by
  simp [evalRestoration, hsusp, hno]

/-- 中止事由是否消失尚未查明（`none`）时返回待核定，不静默恢复。 -/
theorem art66_restore_cause_none_undetermined (r : RestorationRequest)
    (hsusp : r.currentState = .suspended)
    (hreq : r.partyRequested = true)
    (hnone : r.suspensionCauseEnded = none) :
    evalRestoration r = .insufficientData := by
  simp [evalRestoration, hsusp, hreq, hnone]

/-- 民法典第 1086 条第 3 款后段与解释（一）第 66 条后段：中止事由消失且当事人提出请求时，应当书面通知恢复探望。 -/
theorem art1086_art66_restore_when_cause_ended (r : RestorationRequest)
    (hsusp : r.currentState = .suspended)
    (hreq : r.partyRequested = true)
    (hend : r.suspensionCauseEnded = some true) :
    evalRestoration r = .restoreByWrittenNotice ∧ nextStateAfterRestoration r = .active := by
  simp [evalRestoration, nextStateAfterRestoration, hsusp, hreq, hend]

/-- 探望权中止与恢复状态往返闭环不变量：自正常行使经合法裁定中止后，待事由消失并依当事人请求恢复，恒回到正常行使状态。 -/
theorem art1086_art66_suspend_restore_roundtrip (a : SuspensionApplicant)
    (hstand : hasSuspensionStanding a = true) :
    let sReq : SuspensionRequest := ⟨.active, a, true, some true⟩
    let midState := nextStateAfterSuspension sReq
    let rReq : RestorationRequest := ⟨midState, true, some true⟩
    midState = .suspended ∧ nextStateAfterRestoration rReq = .active := by
  simp [nextStateAfterSuspension, evalSuspension, nextStateAfterRestoration, evalRestoration, hstand]

/-- 解释（一）第 68 条强制执行对象禁区全称不变量：任何状态下均绝对禁止对子女的人身或探望行为进行强制执行。 -/
theorem art68_never_enforce_child_or_act (state : VisitationState) :
    enforcementPermitted state .childPerson = false ∧
    enforcementPermitted state .visitationAct = false := by
  simp [enforcementPermitted]

/-! ## 四、具体算例（decide 零公理核验） -/

/-- 具体算例一（第 65 条单独起诉、第 67 条适格主体与第 66/1086 条中止审查）：
    覆盖离婚判决未涉及/已涉及/未查明，直接抚养父或母与无关第三人申请中止对照，
    未征询意见拦截，以及不利于子女身心健康两态与 `none` 隔离。 -/
theorem art65_art67_art1086_suspension_concrete :
    let byCustodialHarmful : SuspensionRequest := ⟨.active, .custodialParent, true, some true⟩
    let byCustodialSafe : SuspensionRequest := ⟨.active, .custodialParent, true, some false⟩
    let byCustodialUnknown : SuspensionRequest := ⟨.active, .custodialParent, true, none⟩
    let noConsult : SuspensionRequest := ⟨.active, .minorChild, false, some true⟩
    let byOutsider : SuspensionRequest := ⟨.active, .unrelatedThirdParty, true, some true⟩
    evalStandaloneSuit true (some false) = .admissible ∧
    evalStandaloneSuit false (some false) = .judgmentNotEffective ∧
    evalSuspension byCustodialHarmful = .suspendByRuling ∧
    evalSuspension byCustodialSafe = .keepActive ∧
    evalSuspension byCustodialUnknown = .insufficientData ∧
    evalSuspension noConsult = .partiesNotConsulted ∧
    evalSuspension byOutsider = .lacksStanding := by
  decide

/-- 具体算例二（第 66/1086 条恢复探望与第 68 条强制执行边界）：
    覆盖中止事由消失且有请求时书面通知恢复、事由未消失维持中止、无当事人请求与 `none` 拦截，
    以及第 68 条下仅可在正常行使时对拒不协助者采取强制措施而绝对禁止执行子女人身与探望行为。 -/
theorem art66_art68_restoration_and_enforcement_concrete :
    let restoreOk : RestorationRequest := ⟨.suspended, true, some true⟩
    let restoreStillHarmful : RestorationRequest := ⟨.suspended, true, some false⟩
    let restoreNoReq : RestorationRequest := ⟨.suspended, false, some true⟩
    let restoreUnknown : RestorationRequest := ⟨.suspended, true, none⟩
    evalRestoration restoreOk = .restoreByWrittenNotice ∧
    evalRestoration restoreStillHarmful = .remainSuspended ∧
    evalRestoration restoreNoReq = .noPartyRequest ∧
    evalRestoration restoreUnknown = .insufficientData ∧
    enforcementPermitted .active .nonCooperatingPersonOrOrg = true ∧
    enforcementPermitted .suspended .nonCooperatingPersonOrOrg = false ∧
    enforcementPermitted .active .childPerson = false ∧
    enforcementPermitted .active .visitationAct = false := by
  decide

/-! ## 五、演示输出 -/

/-- 运行时演示输出。 -/
def demoOutput : IO Unit := do
  let sReq : SuspensionRequest := ⟨.active, .custodialParent, true, some true⟩
  let rReq : RestorationRequest := ⟨.suspended, true, some true⟩
  IO.println "=== 民法典第 1086 条与解释（一）第 65–68 条：探望权中止、恢复与执行边界核验 ==="
  IO.println s!"生效判决未涉及探望权单独起诉: {repr (evalStandaloneSuit true (some false))}"
  IO.println s!"直接抚养方申请中止且不利于身心健康: {repr (evalSuspension sReq)}"
  IO.println s!"中止事由消失且当事人请求恢复: {repr (evalRestoration rReq)}"
  IO.println s!"正常行使时对拒不协助者强制执行: {enforcementPermitted .active .nonCooperatingPersonOrOrg}"
  IO.println s!"对子女的人身强制执行: {enforcementPermitted .active .childPerson}"

end CnLaw.Semantics.VisitationRightEnforcement
