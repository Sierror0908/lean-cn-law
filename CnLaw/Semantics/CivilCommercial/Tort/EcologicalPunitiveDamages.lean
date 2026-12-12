import Init.Omega

/-!
# CnLaw.Semantics.EcologicalPunitiveDamages — 《民法典》第 1232 条与《生态环境侵权惩罚性赔偿解释》语义建模与守恒证明

本模块对《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）第一千二百三十二条，
以及《最高人民法院关于审理生态环境侵权纠纷案件适用惩罚性赔偿的解释》（法释〔2026〕16 号修改决定，
2026 年 7 月 27 日发布，2026 年 8 月 15 日生效；原规定自 2022 年 1 月 20 日起施行）中
构成要件、另行起诉限制、私益与公益计算基数、二倍一般上限、行政罚款与刑事罚金不免责规则及财产不足时的清偿顺位
进行形式化建模。
计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；未核定金额以 `Option Nat` 表示，不静默归零。

1. **另行起诉不予受理与三项实体要件**（《民法典》第 1232 条，《解释》第 3 条第 2 款、第 4 条）：
   被侵权人在生态环境侵权纠纷案件中未提出惩罚性赔偿请求、诉讼终结后基于同一事实另行起诉的，不予受理；
   主张惩罚性赔偿须同时证明违反法律规定、具有故意、造成严重后果三项要件，缺一不成立。
2. **私益与公益双轨计算基数及未核定保留**（《解释》第 8 条第 1 款、第 11 条）：
   私益纠纷以人身损害赔偿金与财产损失数额之和为计算基数；国家规定的机关或者法律规定的组织提起诉讼的，
   以期间服务功能丧失损失与生态环境功能永久性损害损失之和为计算基数；任一项未核定时保持待核定状态。
3. **二倍一般上限与行政罚款、刑事罚金不免责**（《解释》第 9 条第 1 款、第 2 款）：
   惩罚性赔偿金数额一般不超过计算基数的二倍；因同一行为已被行政机关给予罚款或者被人民法院判处罚金的，
   侵权人主张免除惩罚性赔偿责任不予支持，但确定数额时可以综合考虑。
   具体算例：人身损害 200,000 元、财产损失 300,000 元，计算基数 500,000 元，二倍一般上限为 1,000,000 元——
   1,000,000.00 元处于一般上限内，多出 1 分即 1,000,000.01 元超出一般上限；即便已受行政罚款 200,000 元亦不得免责。
4. **财产不足清偿时的双层顺位瀑布与金额守恒**（《解释》第 10 条第 1 款、第 2 款）：
   侵权人财产不足以支付全部民事责任、行政责任和刑事责任时，优先承担民事责任；
   在民事责任内部，优先承担惩罚性赔偿以外的其他责任，再清偿惩罚性赔偿，最后清偿行政罚款或刑事罚金。
   经证明三段实付额与余款之和恒等于可供执行财产总额，且后顺位获偿时前顺位必已足额。
   具体算例：可供执行财产 800,000 元，其他民事责任 500,000 元、惩罚性赔偿 400,000 元、行政罚款 300,000 元时，
   其他民事责任全额受偿 500,000 元，惩罚性赔偿受偿 300,000 元，行政罚款受偿 0 元；
   财产增至 1,000,000 元时，民事两项全额受偿 900,000 元，行政罚款受偿 100,000 元。

建模边界：本模块不建模生态环境修复费用评估与鉴定事实，不建模《解释》第 5 条法律、法规与规章的规范检索、
第 6 条故意与第 7 条严重后果的个案综合判断、第 9 条二倍一般上限以内的酌定倍数与罚金综合考量幅度，
亦不建模第 12 条海洋生态环境侵权纠纷案件的另行规定——上述裁量事实由审理者认定。
-/

namespace CnLaw.Semantics.EcologicalPunitiveDamages

/-! ## 一、诉讼轨道、构成要件与计算基数（民法典第 1232 条；解释第 3、4、8、11 条） -/

/-- 诉讼轨道（解释第 8 条、第 11 条）：民事主体私益诉讼与国家规定机关或法律规定组织代表诉讼。 -/
inductive ClaimTrack where
  | privateTort
  | publicInterest
  deriving Repr, DecidableEq

/-- 惩罚性赔偿实体与程序要件（民法典第 1232 条；解释第 3 条第 2 款、第 4 条）：
    “侵权人违反法律规定故意污染环境、破坏生态造成严重后果的，被侵权人有权请求相应的惩罚性赔偿。”
    “被侵权人在生态环境侵权纠纷案件中没有提出惩罚性赔偿的诉讼请求，诉讼终结后又基于同一污染环境、破坏生态事实另行起诉请求惩罚性赔偿的，人民法院不予受理。”
    “（一）侵权人污染环境、破坏生态的行为违反法律规定；”
    “（二）侵权人具有污染环境、破坏生态的故意；”
    “（三）侵权人污染环境、破坏生态的行为造成严重后果。” -/
structure PunitiveElements where
  claimedInOriginalSuit : Bool
  violatedLaw : Bool
  actedIntentionally : Bool
  seriousConsequence : Bool
  deriving Repr, DecidableEq

/-- 构成要件综合核验（解释第 3 条第 2 款、第 4 条）：起诉程序合规且三项实体要件全部成立。 -/
def elementsSatisfied (e : PunitiveElements) : Bool :=
  e.claimedInOriginalSuit && e.violatedLaw && e.actedIntentionally && e.seriousConsequence

/-- 计算基数输入（解释第 8 条第 1 款、第 11 条）：各项金额单位为分，未核定时为 `none`。 -/
structure BaseLoss where
  personalInjuryFen : Option Nat
  propertyLossFen : Option Nat
  serviceLossFen : Option Nat
  permanentEcoLossFen : Option Nat
  deriving Repr, DecidableEq

/-- 惩罚性赔偿计算基数（解释第 8 条第 1 款、第 11 条）：
    私益轨道“应当以环境污染、生态破坏造成的人身损害赔偿金、财产损失数额作为计算基数”；
    公益代表轨道“应当以生态环境受到损害至修复完成期间服务功能丧失导致的损失、生态环境功能永久性损害造成的损失数额作为计算基数”。
    任一组成项未核定时返回 `none`，不静默归零。 -/
def calcBaseFen (track : ClaimTrack) (b : BaseLoss) : Option Nat :=
  match track with
  | .privateTort =>
    match b.personalInjuryFen, b.propertyLossFen with
    | some p, some prop => some (p + prop)
    | _, _ => none
  | .publicInterest =>
    match b.serviceLossFen, b.permanentEcoLossFen with
    | some s, some perm => some (s + perm)
    | _, _ => none

/-! ## 二、二倍一般上限与行政罚款、刑事罚金不免责（解释第 9 条） -/

/-- 一般上限数额（解释第 9 条第 1 款）：“但一般不超过人身损害赔偿金、财产损失数额的二倍。” -/
def generalCapFen (baseFen : Nat) : Nat :=
  2 * baseFen

/-- 核验拟定惩罚性赔偿金是否处于二倍一般上限内（解释第 9 条第 1 款）。 -/
def withinGeneralCap (punitiveFen baseFen : Nat) : Bool :=
  decide (punitiveFen ≤ generalCapFen baseFen)

/-- 行政罚款或刑事罚金是否免除惩罚性赔偿责任（解释第 9 条第 2 款）：
    “因同一污染环境、破坏生态行为已经被行政机关给予罚款或者被人民法院判处罚金，侵权人主张免除惩罚性赔偿责任的，人民法院不予支持，但在确定惩罚性赔偿金数额时可以综合考虑。” -/
def adminOrCriminalFineExempts (_hasAdminFine _hasCriminalFine : Bool) : Bool :=
  false

/-- 确定惩罚性赔偿金数额时是否存在可综合考虑的行政罚款或刑事罚金（解释第 9 条第 2 款）。 -/
def canConsiderPriorFine (hasAdminFine hasCriminalFine : Bool) : Bool :=
  hasAdminFine || hasCriminalFine

/-- 惩罚性赔偿审查结果。 -/
inductive PunitiveOutcome where
  | inadmissibleSubsequentSuit
  | notEligible
  | pendingValuation
  | awarded (baseFen punitiveFen : Nat) (exceedsGeneralCap fineConsidered : Bool)
  deriving Repr, DecidableEq

/-- 惩罚性赔偿全流程审查（民法典第 1232 条；解释第 3、4、8、9、11 条）：
    先审另行起诉限制，再审三项实体要件，再核定基数与拟定赔偿额，最后标记是否超出二倍一般上限及是否存在可综合考虑的罚款罚金。 -/
def evaluatePunitive
    (e : PunitiveElements)
    (track : ClaimTrack)
    (b : BaseLoss)
    (proposedPunitiveFen : Option Nat)
    (hasAdminFine hasCriminalFine : Bool) : PunitiveOutcome :=
  if !e.claimedInOriginalSuit then
    .inadmissibleSubsequentSuit
  else if !(e.violatedLaw && e.actedIntentionally && e.seriousConsequence) then
    .notEligible
  else
    match calcBaseFen track b, proposedPunitiveFen with
    | some baseFen, some pFen =>
      .awarded baseFen pFen (!withinGeneralCap pFen baseFen) (canConsiderPriorFine hasAdminFine hasCriminalFine)
    | _, _ => .pendingValuation

/-! ## 三、财产不足清偿时的双层顺位瀑布（解释第 10 条） -/

/-- 清偿顺位分配结果（解释第 10 条第 1 款、第 2 款）：
    “侵权人因同一污染环境、破坏生态行为,应当承担包括惩罚性赔偿在内的民事责任、行政责任和刑事责任，其财产不足以支付的，应当优先用于承担民事责任。”
    “侵权人因同一污染环境、破坏生态行为,应当承担包括惩罚性赔偿在内的民事责任，其财产不足以支付的，应当优先用于承担惩罚性赔偿以外的其他责任。” -/
structure WaterfallResult where
  paidOtherCivilFen : Nat
  paidPunitiveFen : Nat
  paidAdminCriminalFen : Nat
  leftoverAssetFen : Nat
  deriving Repr, DecidableEq

/-- 按法定三段顺位分配可供执行财产（解释第 10 条）：
    第一顺位为惩罚性赔偿以外的其他民事责任，第二顺位为惩罚性赔偿，第三顺位为行政罚款与刑事罚金。 -/
def allocateExecutionAssets
    (availableAssetFen otherCivilFen punitiveCivilFen adminCriminalFineFen : Nat) : WaterfallResult :=
  let paidOther := min availableAssetFen otherCivilFen
  let rem1 := availableAssetFen - paidOther
  let paidPunitive := min rem1 punitiveCivilFen
  let rem2 := rem1 - paidPunitive
  let paidFine := min rem2 adminCriminalFineFen
  let leftover := rem2 - paidFine
  { paidOtherCivilFen := paidOther
    paidPunitiveFen := paidPunitive
    paidAdminCriminalFen := paidFine
    leftoverAssetFen := leftover }

/-! ## 四、公开定理 -/

/-- 第 3 条第 2 款：前案未提请求而诉讼终结后另行起诉的，一律不予受理。 -/
theorem art3_subsequent_suit_inadmissible
    (e : PunitiveElements) (track : ClaimTrack) (b : BaseLoss)
    (p : Option Nat) (af cf : Bool) (h : e.claimedInOriginalSuit = false) :
    evaluatePunitive e track b p af cf = .inadmissibleSubsequentSuit := by
  simp [evaluatePunitive, h]

/-- 第 4 条：惩罚性赔偿要件全部成立，当且仅当原诉提出且违法、故意、严重后果三项均成立。 -/
theorem art4_all_three_elements_required (e : PunitiveElements) :
    elementsSatisfied e = true ↔
      e.claimedInOriginalSuit = true ∧
      e.violatedLaw = true ∧
      e.actedIntentionally = true ∧
      e.seriousConsequence = true := by
  cases e with
  | mk c v i s =>
    cases c <;> cases v <;> cases i <;> cases s <;> decide

/-- 第 4 条：原诉已提请求但三项实体要件任缺其一的，不成立惩罚性赔偿责任。 -/
theorem art4_missing_any_element_not_eligible
    (e : PunitiveElements) (track : ClaimTrack) (b : BaseLoss)
    (p : Option Nat) (af cf : Bool)
    (hc : e.claimedInOriginalSuit = true)
    (hmiss : e.violatedLaw = false ∨ e.actedIntentionally = false ∨ e.seriousConsequence = false) :
    evaluatePunitive e track b p af cf = .notEligible := by
  rcases hmiss with h | h | h <;> simp [evaluatePunitive, hc, h]

/-- 第 8 条第 1 款：私益轨道计算基数精确等于人身损害赔偿金与财产损失数额之和。 -/
theorem art8_private_base_exact (p prop : Nat) (s perm : Option Nat) :
    calcBaseFen .privateTort ⟨some p, some prop, s, perm⟩ = some (p + prop) := by
  rfl

/-- 第 8 条第 1 款：私益轨道人身损害赔偿金或财产损失任一项未核定时，计算基数保持 `none` 且审查结果为待核定。 -/
theorem art8_private_missing_loss_pending
    (e : PunitiveElements) (b : BaseLoss) (p : Option Nat) (af cf : Bool)
    (he : elementsSatisfied e = true)
    (hnone : b.personalInjuryFen = none ∨ b.propertyLossFen = none) :
    evaluatePunitive e .privateTort b p af cf = .pendingValuation := by
  have ⟨hc, hv, hi, hs⟩ := (art4_all_three_elements_required e).mp he
  rcases hnone with h | h <;> simp [evaluatePunitive, calcBaseFen, hc, hv, hi, hs, h]

/-- 第 11 条：公益代表轨道计算基数精确等于期间服务功能丧失损失与永久性损害损失之和。 -/
theorem art11_public_interest_base_exact (p prop : Option Nat) (s perm : Nat) :
    calcBaseFen .publicInterest ⟨p, prop, some s, some perm⟩ = some (s + perm) := by
  rfl

/-- 第 9 条第 1 款：惩罚性赔偿金处于一般上限内，当且仅当不超过计算基数的二倍。 -/
theorem art9_general_cap_is_double_base (punitiveFen baseFen : Nat) :
    withinGeneralCap punitiveFen baseFen = true ↔ punitiveFen ≤ 2 * baseFen := by
  unfold withinGeneralCap generalCapFen
  exact decide_eq_true_iff

/-- 第 9 条第 2 款：已受行政罚款或刑事罚金绝不免除惩罚性赔偿责任，要件齐备且数额已核定时仍判予惩罚性赔偿。 -/
theorem art9_fine_never_exempts_punitive
    (e : PunitiveElements) (track : ClaimTrack) (b : BaseLoss)
    (baseFen pFen : Nat) (af cf : Bool)
    (he : elementsSatisfied e = true)
    (hb : calcBaseFen track b = some baseFen) :
    adminOrCriminalFineExempts af cf = false ∧
    evaluatePunitive e track b (some pFen) af cf =
      .awarded baseFen pFen (!withinGeneralCap pFen baseFen) (canConsiderPriorFine af cf) := by
  have ⟨hc, hv, hi, hs⟩ := (art4_all_three_elements_required e).mp he
  refine ⟨rfl, ?_⟩
  simp [evaluatePunitive, hc, hv, hi, hs, hb]

/-- 第 9 条第 2 款：存在行政罚款或刑事罚金时，综合考量标记恒为真。 -/
theorem art9_fine_recorded_for_consideration (af cf : Bool) (h : af = true ∨ cf = true) :
    canConsiderPriorFine af cf = true := by
  rcases h with rfl | rfl <;> simp [canConsiderPriorFine]

/-- 第 10 条：可供执行财产经三段顺位分配后的实付总额与余款之和恒等于可供执行财产总额。 -/
theorem art10_waterfall_asset_conservation (asset otherCivil punitive fine : Nat) :
    let r := allocateExecutionAssets asset otherCivil punitive fine
    r.paidOtherCivilFen + r.paidPunitiveFen + r.paidAdminCriminalFen + r.leftoverAssetFen = asset := by
  simp [allocateExecutionAssets]
  omega

/-- 第 10 条第 2 款：惩罚性赔偿获得清偿（大于 0 分）时，其他民事责任必已足额清偿。 -/
theorem art10_other_civil_priority_over_punitive (asset otherCivil punitive fine : Nat)
    (h : (allocateExecutionAssets asset otherCivil punitive fine).paidPunitiveFen > 0) :
    (allocateExecutionAssets asset otherCivil punitive fine).paidOtherCivilFen = otherCivil := by
  simp [allocateExecutionAssets] at h ⊢
  omega

/-- 第 10 条第 1 款：行政罚款或刑事罚金获得清偿（大于 0 分）时，其他民事责任与惩罚性赔偿必已全部足额清偿。 -/
theorem art10_civil_priority_over_admin_criminal (asset otherCivil punitive fine : Nat)
    (h : (allocateExecutionAssets asset otherCivil punitive fine).paidAdminCriminalFen > 0) :
    (allocateExecutionAssets asset otherCivil punitive fine).paidOtherCivilFen = otherCivil ∧
    (allocateExecutionAssets asset otherCivil punitive fine).paidPunitiveFen = punitive := by
  simp [allocateExecutionAssets] at h ⊢
  omega

/-- 第 10 条：各顺位实付金额均不超过各自法定应承担数额，不发生超额清偿。 -/
theorem art10_waterfall_no_overpayment (asset otherCivil punitive fine : Nat) :
    let r := allocateExecutionAssets asset otherCivil punitive fine
    r.paidOtherCivilFen ≤ otherCivil ∧
    r.paidPunitiveFen ≤ punitive ∧
    r.paidAdminCriminalFen ≤ fine := by
  simp [allocateExecutionAssets]
  omega

/-- 第 10 条：可供执行财产足以覆盖全部三项责任时，三项责任全部足额清偿。 -/
theorem art10_sufficient_assets_full_satisfaction (asset otherCivil punitive fine : Nat)
    (h : otherCivil + punitive + fine ≤ asset) :
    let r := allocateExecutionAssets asset otherCivil punitive fine
    r.paidOtherCivilFen = otherCivil ∧
    r.paidPunitiveFen = punitive ∧
    r.paidAdminCriminalFen = fine ∧
    r.leftoverAssetFen = asset - (otherCivil + punitive + fine) := by
  simp [allocateExecutionAssets]
  omega

/-- 具体算例（第 3、4、8、9 条）：基数 500,000 元（50,000,000 分），二倍上限 1,000,000 元（100,000,000 分）两侧相差 1 分结果分化；
    已受行政罚款不得免责；缺故意不成立；另行起诉不予受理；未核定损失保持待核定。 -/
theorem art9_cap_and_fine_concrete :
    let fullElem : PunitiveElements := ⟨true, true, true, true⟩
    let noIntent : PunitiveElements := ⟨true, true, false, true⟩
    let lateSuit : PunitiveElements := ⟨false, true, true, true⟩
    let base : BaseLoss := ⟨some 20000000, some 30000000, none, none⟩
    let missingBase : BaseLoss := ⟨some 20000000, none, none, none⟩
    evaluatePunitive fullElem .privateTort base (some 100000000) true false =
      .awarded 50000000 100000000 false true ∧
    evaluatePunitive fullElem .privateTort base (some 100000001) true false =
      .awarded 50000000 100000001 true true ∧
    evaluatePunitive noIntent .privateTort base (some 50000000) false false = .notEligible ∧
    evaluatePunitive lateSuit .privateTort base (some 50000000) false false = .inadmissibleSubsequentSuit ∧
    evaluatePunitive fullElem .privateTort missingBase (some 50000000) false false = .pendingValuation := by
  decide

/-- 具体算例（第 10 条）：其他民事责任 500,000 元、惩罚性赔偿 400,000 元、行政罚款 300,000 元；
    财产 800,000 元时民事普通全额受偿 500,000 元、惩罚性受偿 300,000 元、罚款 0 元；
    财产 1,000,000 元时民事两项全额受偿 900,000 元、罚款受偿 100,000 元。 -/
theorem art10_waterfall_priority_concrete :
    allocateExecutionAssets 80000000 50000000 40000000 30000000 =
      ⟨50000000, 30000000, 0, 0⟩ ∧
    allocateExecutionAssets 100000000 50000000 40000000 30000000 =
      ⟨50000000, 40000000, 10000000, 0⟩ := by
  decide

/-- 演示输出。 -/
def demoOutput : IO Unit := do
  IO.println "=== 生态环境侵权惩罚性赔偿（民法典第 1232 条；解释第 3–4、8–11 条） ==="
  let r1 := allocateExecutionAssets 80000000 50000000 40000000 30000000
  IO.println s!"财产 800,000 元清偿结果（分）: 其他民事={r1.paidOtherCivilFen}, 惩罚性={r1.paidPunitiveFen}, 行政刑事={r1.paidAdminCriminalFen}"

end CnLaw.Semantics.EcologicalPunitiveDamages
