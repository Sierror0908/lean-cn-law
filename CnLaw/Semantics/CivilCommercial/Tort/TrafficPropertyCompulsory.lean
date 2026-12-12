import Init

/-!
# CnLaw.Semantics.TrafficPropertyCompulsory — 《道路交通事故损害赔偿解释》第 12、14、15 条财产损失清单与交强险赔付追偿核验

本模块基于仓库已收录的 `corpus/traffic_accident_interp1.md`（《最高人民法院关于审理道路交通事故损害赔偿案件适用法律若干问题的解释》，法释〔2020〕17 号修改决定，2020 年 12 月 23 日公布，2021 年 1 月 1 日起施行，第 49–57 行、第 65 行、第 67–75 行），对第 12 条财产损失四项清单与合计守恒、第 14 条投保人允许驾驶人致投保人损害交强险赔付及本车上人员除外、第 15 条三类特定违法情形下交强险对第三人人身损害限额内赔付及追偿权起算规则进行 Lean 4 正面核验。

计量口径：货币金额统一以整数“分”（`Nat`，1 元 = 100 分）计量；交强险责任限额作为外置参数（`Option Nat`）输入，不将监管调整限额硬编码为法律常量；车辆经营属性、允许驾驶事实、本车上人员身份、第三人人身损害事实及实际赔偿日均以 `Option` 承载，缺失时返回 `none`，不作静默推定。

## 核验内容

1. **财产损失四项清单互斥与合计守恒**（第 12 条）：依据“第十二条 因道路交通事故造成下列财产损失，当事人请求侵权人赔偿的，人民法院应予支持：”及其第（一）至（四）项，对维修费用、车载物品损失、车辆施救费用（第（一）项）、车辆重置费用（第（二）项）、经营性车辆合理停运损失（第（三）项）与非经营性车辆通常替代性交通工具合理费用（第（四）项）建立四项编号映射与拆算模型。经证明：四项分类编号一一对应 1 至 4 且彼此互斥；经营性车辆支持第（三）项停运损失而排除第（四）项替代交通费，非经营性车辆支持第（四）项替代交通费而排除第（三）项停运损失，四项之和恒等于核定财产损失总额，经营属性未查明（`none`）返回 `none`。
2. **允许驾驶人致投保人损害交强险赔付及本车上人员除外**（第 14 条）：依据“第十四条 投保人允许的驾驶人驾驶机动车致使投保人遭受损害，当事人请求承保交强险的保险公司在责任限额范围内予以赔偿的，人民法院应予支持，但投保人为本车上人员的除外。”，经证明：投保人为本车上人员时排除交强险赔付，非投保人允许驾驶人不适用本条；仅当投保人允许驾驶且投保人非本车上人员时，保险公司在交强险责任限额范围内按实际损害与限额较小值赔付，且赔付额恒不超过责任限额与实际损害。具体算例：交强险限额 200,000.00 元（20,000,000 分）、投保人损害 150,000.00 元（15,000,000 分）时，非本车上人员获赔 150,000.00 元，本车上人员则被排除赔付。
3. **三类特定违法情形第三人人身损害交强险赔付及追偿权**（第 15 条）：依据“第十五条 有下列情形之一导致第三人人身损害，当事人请求保险公司在交强险责任限额范围内予以赔偿，人民法院应予支持：”及其三项情形与“保险公司在赔偿范围内向侵权人主张追偿权的，人民法院应予支持。追偿权的诉讼时效期间自保险公司实际赔偿之日起计算。”，经证明：未造成第三人人身损害时不适用本条；存在无证或准驾不符、醉酒或毒驾、故意制造交通事故任一情形致第三人人身损害时，保险公司在责任限额内赔付，追偿权上限恒等于实际赔付额，且追偿权诉讼时效起算日恒等于保险公司实际赔偿之日。

建模边界：本模块与既有 `CnLaw/Semantics/CivilCommercial/Tort/TrafficCompensationOrder.lean`（《民法典》第 1213/1217 条三层赔偿顺位与好意同乘）、`TrafficRecovery.lean`（解释二第 1 条已赔金额封顶记账）及 `TrafficVictimReservation.lean`（第 19 条多被侵权人份额分流）条文不重叠、分工互补；本模块不建模伤残等级评定、交警事故责任比例认定、合理停运损失与通常替代交通费的数额裁量，亦不建模追偿权诉讼时效期间的中止中断及末日顺延——上述事实与裁量由审理者认定。
-/

namespace CnLaw.Semantics.TrafficPropertyCompulsory

/-! ## 一、第 12 条财产损失四项清单与合计守恒（第 12 条） -/

/-- 第 12 条财产损失四项法定类别。 -/
inductive PropertyLossCategory where
  /-- （一）维修被损坏车辆所支出的费用、车辆所载物品的损失、车辆施救费用。 -/
  | repairCargoRescue
  /-- （二）因车辆灭失或者无法修复，为购买交通事故发生时与被损坏车辆价值相当的车辆重置费用。 -/
  | vehicleReplacement
  /-- （三）依法从事货物运输、旅客运输等经营性活动的车辆，因无法从事相应经营活动所产生的合理停运损失。 -/
  | commercialDowntime
  /-- （四）非经营性车辆因无法继续使用，所产生的通常替代性交通工具的合理费用。 -/
  | nonCommercialSubstitute
  deriving DecidableEq, Repr

/-- 第 12 条四项法定类别编号（1 至 4）。 -/
def categoryNumber : PropertyLossCategory → Nat
  | .repairCargoRescue => 1
  | .vehicleReplacement => 2
  | .commercialDowntime => 3
  | .nonCommercialSubstitute => 4

/-- 第 12 条全部四项法定类别列表。 -/
def allPropertyLossCategories : List PropertyLossCategory :=
  [.repairCargoRescue, .vehicleReplacement, .commercialDowntime, .nonCommercialSubstitute]

/-- 第 12 条财产损失核定输入（金额单位：分）：车辆经营属性以 `Option Bool` 承载，未查明时不静默推定。 -/
structure Art12PropertyInput where
  /-- 受损车辆是否依法从事经营性活动（`some true` 经营性，`some false` 非经营性，`none` 未查明）。 -/
  isCommercialVehicle : Option Bool
  /-- 维修被损坏车辆所支出的费用（分）。 -/
  repairFen : Nat
  /-- 车辆所载物品的损失（分）。 -/
  cargoLossFen : Nat
  /-- 车辆施救费用（分）。 -/
  rescueFen : Nat
  /-- 车辆灭失或无法修复时的车辆重置费用（分）。 -/
  replacementFen : Nat
  /-- 经营性车辆合理停运损失（分）。 -/
  commercialDowntimeFen : Nat
  /-- 非经营性车辆通常替代性交通工具合理费用（分）。 -/
  substituteTransportFen : Nat
  deriving DecidableEq, Repr

/-- 第 12 条四项财产损失核定明细（单位：分）。 -/
structure PropertyLossBreakdown where
  /-- 第（一）项小计：维修费 + 车载物品损失 + 施救费（分）。 -/
  item1Fen : Nat
  /-- 第（二）项：车辆重置费用（分）。 -/
  item2Fen : Nat
  /-- 第（三）项：经营性车辆合理停运损失（分）。 -/
  item3Fen : Nat
  /-- 第（四）项：非经营性车辆通常替代性交通工具合理费用（分）。 -/
  item4Fen : Nat
  /-- 四项财产损失核定总额（分）。 -/
  totalFen : Nat
  deriving DecidableEq, Repr

/-- 核定第 12 条四项财产损失明细与总额：依据“（一）维修被损坏车辆所支出的费用、车辆所载物品的损失、车辆施救费用；”“（二）因车辆灭失或者无法修复，为购买交通事故发生时与被损坏车辆价值相当的车辆重置费用；”“（三）依法从事货物运输、旅客运输等经营性活动的车辆，因无法从事相应经营活动所产生的合理停运损失；”“（四）非经营性车辆因无法继续使用，所产生的通常替代性交通工具的合理费用。”。经营属性缺失时返回 `none`。 -/
def evalArt12PropertyLoss (inp : Art12PropertyInput) : Option PropertyLossBreakdown :=
  match inp.isCommercialVehicle with
  | none => none
  | some isComm =>
    let i1 := inp.repairFen + inp.cargoLossFen + inp.rescueFen
    let i2 := inp.replacementFen
    let i3 := if isComm then inp.commercialDowntimeFen else 0
    let i4 := if isComm then 0 else inp.substituteTransportFen
    some ⟨i1, i2, i3, i4, i1 + i2 + i3 + i4⟩

/-! ## 二、第 14 条允许驾驶人致投保人损害与本车上人员除外（第 14 条） -/

/-- 第 14 条核定输入：允许驾驶事实、投保人本车上人员身份、损害额与交强险限额均以 `Option` 承载（单位：分）。 -/
structure Art14PolicyholderDamageInput where
  /-- 驾驶人是否为投保人允许的驾驶人。 -/
  driverPermittedByPolicyholder : Option Bool
  /-- 投保人是否为本车上人员。 -/
  policyholderOnBoard : Option Bool
  /-- 投保人遭受的损害金额（分）。 -/
  damageFen : Option Nat
  /-- 外置交强险责任限额（分）。 -/
  compulsoryLimitFen : Option Nat
  deriving DecidableEq, Repr

/-- 第 14 条核定结果。 -/
inductive Art14Outcome where
  | covered (payableFen : Nat)
  | excludedOnBoard
  | notPermittedDriver
  deriving DecidableEq, Repr

/-- 核定第 14 条交强险赔付资格与金额：“第十四条 投保人允许的驾驶人驾驶机动车致使投保人遭受损害，当事人请求承保交强险的保险公司在责任限额范围内予以赔偿的，人民法院应予支持，但投保人为本车上人员的除外。”。 -/
def evalArt14 (inp : Art14PolicyholderDamageInput) : Option Art14Outcome :=
  match inp.driverPermittedByPolicyholder, inp.policyholderOnBoard with
  | none, _ => none
  | _, none => none
  | some false, some _ => some .notPermittedDriver
  | some true, some true => some .excludedOnBoard
  | some true, some false =>
    match inp.damageFen, inp.compulsoryLimitFen with
    | some d, some lim => some (.covered (min d lim))
    | _, _ => none

/-! ## 三、第 15 条特定违法情形第三人人身损害交强险赔付与追偿权（第 15 条） -/

/-- 第 15 条三类法定违法情形。 -/
inductive Art15Misconduct where
  /-- （一）驾驶人未取得驾驶资格或者未取得相应驾驶资格的。 -/
  | unlicensedOrMismatched
  /-- （二）醉酒、服用国家管制的精神药品或者麻醉药品后驾驶机动车发生交通事故的。 -/
  | intoxicatedOrDrugged
  /-- （三）驾驶人故意制造交通事故的。 -/
  | intentionalCrash
  deriving DecidableEq, Repr

/-- 第 15 条核定输入（金额单位：分，日期以日序号表示）。 -/
structure Art15SpecialAdvanceInput where
  /-- 是否导致第三人人身损害（第 15 条仅适用于第三人人身损害）。 -/
  hasThirdPartyPersonalInjury : Option Bool
  /-- 是否存在第 15 条三项特定违法情形之一。 -/
  misconduct : Option Art15Misconduct
  /-- 第三人人身损害金额（分）。 -/
  personalInjuryLossFen : Option Nat
  /-- 外置交强险责任限额（分）。 -/
  compulsoryLimitFen : Option Nat
  /-- 保险公司实际赔偿之日（日序号，`none` 表示尚未实际赔偿）。 -/
  actualPayoutDay : Option Nat
  deriving DecidableEq, Repr

/-- 第 15 条赔付与追偿权核定明细。 -/
structure Art15Result where
  /-- 保险公司在交强险责任限额范围内应赔付金额（分）。 -/
  insurerPayableFen : Nat
  /-- 保险公司在赔偿范围内向侵权人主张追偿权的最高金额（分）。 -/
  maxSubrogationFen : Nat
  /-- 追偿权诉讼时效起算日（自保险公司实际赔偿之日起计算）。 -/
  subrogationLimitationStartDay : Option Nat
  deriving DecidableEq, Repr

/-- 第 15 条核定结果。 -/
inductive Art15Outcome where
  | advanceAndSubrogate (res : Art15Result)
  | noPersonalInjuryNotCovered
  deriving DecidableEq, Repr

/-- 核定第 15 条交强险限额内赔付与追偿权：“（一）驾驶人未取得驾驶资格或者未取得相应驾驶资格的；”“（二）醉酒、服用国家管制的精神药品或者麻醉药品后驾驶机动车发生交通事故的；”“（三）驾驶人故意制造交通事故的。”及“保险公司在赔偿范围内向侵权人主张追偿权的，人民法院应予支持。追偿权的诉讼时效期间自保险公司实际赔偿之日起计算。”。 -/
def evalArt15 (inp : Art15SpecialAdvanceInput) : Option Art15Outcome :=
  match inp.hasThirdPartyPersonalInjury with
  | none => none
  | some false => some .noPersonalInjuryNotCovered
  | some true =>
    match inp.misconduct, inp.personalInjuryLossFen, inp.compulsoryLimitFen with
    | some _, some loss, some lim =>
      let pay := min loss lim
      some (.advanceAndSubrogate ⟨pay, pay, inp.actualPayoutDay⟩)
    | _, _, _ => none

/-! ## 四、第 12 条财产损失定理（清单互斥、总额守恒与单调性） -/

/-- 第 12 条四项清单编号覆盖与计数守恒定理：四项法定财产损失编号一一对应 1 至 4。 -/
theorem art12_four_categories_conserved :
    allPropertyLossCategories.length = 4 ∧
    allPropertyLossCategories.map categoryNumber = [1, 2, 3, 4] := by
  decide

/-- 第 12 条四项类别编号单射定理：不同法定财产损失类别具有不同编号。 -/
theorem art12_category_number_injective (c1 c2 : PropertyLossCategory)
    (h : categoryNumber c1 = categoryNumber c2) : c1 = c2 := by
  cases c1 <;> cases c2 <;> simp [categoryNumber] at h ⊢

/-- 第 12 条四项财产损失总额守恒定理：核定明细的四项之和恒等于核定总额。 -/
theorem art12_total_conserved (inp : Art12PropertyInput) (b : PropertyLossBreakdown)
    (h : evalArt12PropertyLoss inp = some b) :
    b.item1Fen + b.item2Fen + b.item3Fen + b.item4Fen = b.totalFen := by
  unfold evalArt12PropertyLoss at h
  cases hc : inp.isCommercialVehicle with
  | none => simp [hc] at h
  | some isComm =>
    simp [hc] at h
    subst h
    rfl

/-- 第 12 条经营性车辆互斥定理：经营性车辆支持第（三）项合理停运损失，第（四）项替代交通费为 0。 -/
theorem art12_commercial_excludes_substitute (inp : Art12PropertyInput) (b : PropertyLossBreakdown)
    (hComm : inp.isCommercialVehicle = some true)
    (hEval : evalArt12PropertyLoss inp = some b) :
    b.item3Fen = inp.commercialDowntimeFen ∧ b.item4Fen = 0 := by
  unfold evalArt12PropertyLoss at hEval
  simp [hComm] at hEval
  subst hEval
  exact ⟨rfl, rfl⟩

/-- 第 12 条非经营性车辆互斥定理：非经营性车辆支持第（四）项通常替代交通费，第（三）项停运损失为 0。 -/
theorem art12_noncommercial_excludes_downtime (inp : Art12PropertyInput) (b : PropertyLossBreakdown)
    (hNonComm : inp.isCommercialVehicle = some false)
    (hEval : evalArt12PropertyLoss inp = some b) :
    b.item3Fen = 0 ∧ b.item4Fen = inp.substituteTransportFen := by
  unfold evalArt12PropertyLoss at hEval
  simp [hNonComm] at hEval
  subst hEval
  exact ⟨rfl, rfl⟩

/-- 第 12 条经营属性缺失保留定理：车辆经营属性未查明时返回 `none`，不静默推定。 -/
theorem art12_missing_commercial_status_returns_none (inp : Art12PropertyInput)
    (h : inp.isCommercialVehicle = none) :
    evalArt12PropertyLoss inp = none := by
  unfold evalArt12PropertyLoss
  simp [h]

/-- 第 12 条维修费单调性定理：其他项不变时，维修费增加导致财产损失总额同步增加。 -/
theorem art12_total_monotone_in_repair (isComm : Bool) (r1 r2 c s rep d sub : Nat) (h : r1 ≤ r2)
    (b1 b2 : PropertyLossBreakdown)
    (h1 : evalArt12PropertyLoss ⟨some isComm, r1, c, s, rep, d, sub⟩ = some b1)
    (h2 : evalArt12PropertyLoss ⟨some isComm, r2, c, s, rep, d, sub⟩ = some b2) :
    b1.totalFen ≤ b2.totalFen := by
  unfold evalArt12PropertyLoss at h1 h2
  simp at h1 h2
  subst h1
  subst h2
  cases isComm <;> simp <;> omega

/-! ## 五、第 14 条交强险赔付与本车上人员除外定理 -/

/-- 第 14 条本车上人员除外定理：即便驾驶人经投保人允许，投保人为本车上人员时仍排除交强险赔付。 -/
theorem art14_onboard_policyholder_excluded (inp : Art14PolicyholderDamageInput)
    (hPerm : inp.driverPermittedByPolicyholder = some true)
    (hOn : inp.policyholderOnBoard = some true) :
    evalArt14 inp = some .excludedOnBoard := by
  unfold evalArt14
  simp [hPerm, hOn]

/-- 第 14 条非允许驾驶人排除定理：驾驶人未经投保人允许且本车上人员身份已查明时，不适用本条赔付。 -/
theorem art14_unpermitted_driver_excluded (inp : Art14PolicyholderDamageInput) (onBoard : Bool)
    (hPerm : inp.driverPermittedByPolicyholder = some false)
    (hOn : inp.policyholderOnBoard = some onBoard) :
    evalArt14 inp = some .notPermittedDriver := by
  unfold evalArt14
  simp [hPerm, hOn]

/-- 第 14 条允许驾驶且非本车上人员限额内赔付定理：赔付金额精确等于损害额与交强险限额的较小值，且不超限额、不超实际损害。 -/
theorem art14_permitted_offboard_capped (inp : Art14PolicyholderDamageInput) (d lim : Nat)
    (hPerm : inp.driverPermittedByPolicyholder = some true)
    (hOn : inp.policyholderOnBoard = some false)
    (hDam : inp.damageFen = some d)
    (hLim : inp.compulsoryLimitFen = some lim) :
    evalArt14 inp = some (.covered (min d lim)) ∧
    min d lim ≤ lim ∧ min d lim ≤ d := by
  unfold evalArt14
  simp [hPerm, hOn, hDam, hLim]
  omega

/-- 第 14 条前置事实缺失保留定理：允许驾驶事实或本车上人员身份任一缺失时返回 `none`。 -/
theorem art14_missing_facts_returns_none (inp : Art14PolicyholderDamageInput)
    (h : inp.driverPermittedByPolicyholder = none ∨ inp.policyholderOnBoard = none) :
    evalArt14 inp = none := by
  unfold evalArt14
  rcases h with h1 | h2
  · simp [h1]
  · cases inp.driverPermittedByPolicyholder <;> simp [h2]

/-! ## 六、第 15 条特定违法情形赔付与追偿权定理 -/

/-- 第 15 条无人身损害不适用定理：未导致第三人人身损害时，不适用第 15 条交强险限额赔付规则。 -/
theorem art15_no_personal_injury_not_covered (inp : Art15SpecialAdvanceInput)
    (h : inp.hasThirdPartyPersonalInjury = some false) :
    evalArt15 inp = some .noPersonalInjuryNotCovered := by
  unfold evalArt15
  simp [h]

/-- 第 15 条人身损害或违法情形缺失保留定理：第三人人身损害事实缺失或违法情形缺失时返回 `none`。 -/
theorem art15_missing_injury_or_misconduct_returns_none (inp : Art15SpecialAdvanceInput)
    (h : inp.hasThirdPartyPersonalInjury = none ∨
         (inp.hasThirdPartyPersonalInjury = some true ∧ inp.misconduct = none)) :
    evalArt15 inp = none := by
  unfold evalArt15
  rcases h with h1 | ⟨h2, h3⟩
  · simp [h1]
  · simp [h2, h3]

/-- 第 15 条追偿权与实际赔付等额封顶定理：在任一法定违法情形致第三人人身损害时，保险公司追偿权上限恒等于其实际赔付额，且不超过交强险限额与人身损害额。 -/
theorem art15_subrogation_equals_payable_and_capped (inp : Art15SpecialAdvanceInput)
    (m : Art15Misconduct) (loss lim : Nat) (res : Art15Result)
    (hInj : inp.hasThirdPartyPersonalInjury = some true)
    (hMis : inp.misconduct = some m)
    (hLoss : inp.personalInjuryLossFen = some loss)
    (hLim : inp.compulsoryLimitFen = some lim)
    (hEval : evalArt15 inp = some (.advanceAndSubrogate res)) :
    res.maxSubrogationFen = res.insurerPayableFen ∧
    res.insurerPayableFen ≤ lim ∧
    res.insurerPayableFen ≤ loss := by
  unfold evalArt15 at hEval
  simp [hInj, hMis, hLoss, hLim] at hEval
  subst hEval
  dsimp
  omega

/-- 第 15 条追偿权诉讼时效起算日守恒定理：追偿权诉讼时效起算日恒等于保险公司实际赔偿之日（未实际赔偿时保留 `none`）。 -/
theorem art15_subrogation_start_day_matches_actual_payout (inp : Art15SpecialAdvanceInput)
    (res : Art15Result) (hEval : evalArt15 inp = some (.advanceAndSubrogate res)) :
    res.subrogationLimitationStartDay = inp.actualPayoutDay := by
  unfold evalArt15 at hEval
  cases hInj : inp.hasThirdPartyPersonalInjury with
  | none => simp [hInj] at hEval
  | some b =>
    cases b with
    | false => simp [hInj] at hEval
    | true =>
      cases hMis : inp.misconduct with
      | none => simp [hInj, hMis] at hEval
      | some m =>
        cases hLoss : inp.personalInjuryLossFen with
        | none => simp [hInj, hMis, hLoss] at hEval
        | some loss =>
          cases hLim : inp.compulsoryLimitFen with
          | none => simp [hInj, hMis, hLoss, hLim] at hEval
          | some lim =>
            simp [hInj, hMis, hLoss, hLim] at hEval
            subst hEval
            rfl

/-! ## 七、具体算例（第 12 条、第 14 条、第 15 条） -/

/-- 具体算例一（第 12 条、第 14 条）：核验经营性车辆停运损失与非经营性车辆替代交通费互斥守恒、经营属性缺失返回 `none`，以及第 14 条交强险限额 200,000.00 元下投保人非本车上人员赔付与本车上人员除外。 -/
theorem art12_art14_concrete_examples :
    evalArt12PropertyLoss ⟨some true, 1200000, 300000, 150000, 0, 500000, 80000⟩ =
      some ⟨1650000, 0, 500000, 0, 2150000⟩ ∧
    evalArt12PropertyLoss ⟨some false, 1200000, 300000, 150000, 0, 500000, 80000⟩ =
      some ⟨1650000, 0, 0, 80000, 1730000⟩ ∧
    evalArt12PropertyLoss ⟨none, 1200000, 300000, 150000, 0, 500000, 80000⟩ = none ∧
    evalArt14 ⟨some true, some false, some 15000000, some 20000000⟩ = some (.covered 15000000) ∧
    evalArt14 ⟨some true, some false, some 25000000, some 20000000⟩ = some (.covered 20000000) ∧
    evalArt14 ⟨some true, some true, some 15000000, some 20000000⟩ = some .excludedOnBoard ∧
    evalArt14 ⟨some false, some false, some 15000000, some 20000000⟩ = some .notPermittedDriver ∧
    evalArt14 ⟨some true, none, some 15000000, some 20000000⟩ = none := by
  decide

/-- 具体算例二（第 15 条）：核验无证驾驶、醉酒毒驾、故意制造事故三类违法情形下交强险限额内赔付、追偿权等额封顶、实际赔偿日起算时效，以及无人身损害不适用与缺失返回 `none`。 -/
theorem art15_concrete_three_misconducts_and_subrogation :
    evalArt15 ⟨some true, some .unlicensedOrMismatched, some 12000000, some 18000000, some 100⟩ =
      some (.advanceAndSubrogate ⟨12000000, 12000000, some 100⟩) ∧
    evalArt15 ⟨some true, some .intoxicatedOrDrugged, some 26000000, some 18000000, some 105⟩ =
      some (.advanceAndSubrogate ⟨18000000, 18000000, some 105⟩) ∧
    evalArt15 ⟨some true, some .intentionalCrash, some 18000000, some 18000000, none⟩ =
      some (.advanceAndSubrogate ⟨18000000, 18000000, none⟩) ∧
    evalArt15 ⟨some false, some .intoxicatedOrDrugged, some 5000000, some 18000000, some 110⟩ =
      some .noPersonalInjuryNotCovered ∧
    evalArt15 ⟨none, some .unlicensedOrMismatched, some 5000000, some 18000000, some 110⟩ = none ∧
    evalArt15 ⟨some true, none, some 5000000, some 18000000, some 110⟩ = none := by
  decide

/-- 演示输出。 -/
def demoOutput : String :=
  "TrafficPropertyCompulsory verified: Arts. 12, 14, 15 property loss conservation & compulsory insurance payout/subrogation (17 public theorems)."

end CnLaw.Semantics.TrafficPropertyCompulsory
