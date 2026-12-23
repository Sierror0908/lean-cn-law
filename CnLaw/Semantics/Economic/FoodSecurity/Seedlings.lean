import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国粮食安全保障法（2023-12-29 通过，2024-06-01 施行）
市场监管总局 https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_a42c9f9bfd5c4cdb9b7a4823a204f015.html

第53条第2款禁令 → 第70条责令停止 → 严重情节下的可处罚款及金额核对。
按同一行为、同一拟执法机关判断。金额为整数分，未知估值与零估值分开。
只核对本条直接适用的条件，不判断参照适用、一般免责或实际裁量。
-/

namespace CnLaw.Semantics.FoodSecurity.Seedlings
open CnLaw CnLaw.Organization

@[legal_source] def art53p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_065", "2023-12-29", 53, "2"⟩
  quotation := "禁止故意毁坏在耕地上种植的粮食作物青苗。"

/-- 对同一对象的四项事实。每项均可未定。 -/
@[legal_model] structure Incident where
  /-- 行为人具有毁坏故意。 -/
  intentional : FactStatus
  /-- 实际发生毁坏。 -/
  damaged : FactStatus
  /-- 对象在耕地上种植。 -/
  onCropland : FactStatus
  /-- 对象属于粮食作物青苗。 -/
  grainSeedlings : FactStatus

@[legal_model] def ban : LegalModel (Incident → FactStatus) :=
  ⟨{ source := art53p2
     methods := [.literal]
     conclusion := "第二款独立设禁，不沿用第一款的生产者身份限制。故意、毁坏、种植地和对象须同时成立。"
     scopeNote := "只判断是否触及第二款，不据此确定作物分类或推定故意。"
     externalFacts := ["毁坏事实、主观故意、耕地性质和粮食作物青苗认定。"] },
   fun i => FactStatus.all [i.intentional, i.damaged, i.onCropland, i.grainSeedlings]⟩

/-- 缺少任一肯定认定，均不能确认触及本禁令。 -/
theorem ban_iff (i : Incident) :
    ban.expected i = .established ↔ i.intentional = .established ∧
      i.damaged = .established ∧ i.onCropland = .established ∧ i.grainSeedlings = .established := by
  simp [ban, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 故意未明与已排除故意不同。其他要件被否定时，单凭故意未明不能保持待定。 -/
theorem intent_pending_iff (d c g : FactStatus) :
    ban.expected ⟨.undetermined, d, c, g⟩ = .undetermined ↔
      d ≠ .negated ∧ c ≠ .negated ∧ g ≠ .negated := by
  cases d <;> cases c <;> cases g <;> decide

@[legal_source] def art70 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_065", "2023-12-29", 70, "1"⟩
  quotation := "违反本法规定，故意毁坏在耕地上种植的粮食作物青苗的，由县级以上地方人民政府农业农村主管部门责令停止违法行为；情节严重的，可以处毁坏粮食作物青苗价值五倍以下罚款。"

/-- localAgriculture 指地方人民政府农业农村主管部门，countyUp 指所属政府为县级或以上。 -/
@[legal_model] def stopOrder : LegalModel (Incident → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art70
     supporting := [⟨art53p2, .relatedProvision, "前段所指毁坏行为的禁令。"⟩]
     methods := [.literal]
     conclusion := "责令停止取决于违反禁令和机关身份、层级，不以情节严重为条件。"
     scopeNote := "判断本条对指定机关的要求，不处理地域管辖。"
     externalFacts := ["拟执法机关性质和所属政府层级。"] },
   fun i localAgriculture countyUp => FactStatus.all [ban.expected i, localAgriculture, countyUp]⟩

theorem stop_iff (i : Incident) (a level : FactStatus) :
    stopOrder.expected i a level = .established ↔
      ban.expected i = .established ∧ a = .established ∧ level = .established := by
  simp [stopOrder, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 复用责令停止的构成条件，不要求已作出命令或拒不履行。 -/
@[legal_model] def mayFine : LegalModel (Incident → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art70
     supporting := [⟨art53p2, .relatedProvision, "罚款所针对的违法行为。"⟩]
     methods := [.literal]
     conclusion := "后段承接前段主体和行为，另须情节严重。可以处罚不表示必须处罚。"
     scopeNote := "仅核对罚款授权，不从估值推断严重程度。"
     externalFacts := ["情节严重须独立认定。"] },
   fun i a level serious => (stopOrder.expected i a level).and serious⟩

theorem fine_power_iff (i : Incident) (a level s : FactStatus) :
    mayFine.expected i a level s = .established ↔
      stopOrder.expected i a level = .established ∧ s = .established :=
  FactStatus.and_eq_established_iff _ _

/-- 零表示没有提出正额罚款。只审核提出的正额，不评价选择不罚是否合法。 -/
@[legal_model] def positiveFine :
    LegalModel (Incident → FactStatus → FactStatus → FactStatus → Option Nat → Nat → FactStatus) :=
  ⟨{ source := art70
     methods := [.literal]
     conclusion := "五倍以下包含五倍。仅对有罚款权限的情形核对拟罚金额，基数限于被毁青苗价值。"
     scopeNote := "仅核对本条正额罚款条件及上限，不创设法定最低额。"
     assumptions := ["估值与拟罚金额均以整数分表示，零不代表一笔正额罚款。"]
     externalFacts := ["被毁青苗价值，未核定时输入 none。"] },
   fun i a level s value n =>
     (mayFine.expected i a level s).and
       ((FactStatus.ofBool (decide (0 < n))).and
         (match value with
          | none => .undetermined
          | some v => FactStatus.ofBool (decide (n ≤ 5 * v))))⟩

/-- 任意已知估值和拟罚额下，金额在限内不能替代授权条件。 -/
theorem positive_iff (i : Incident) (a l s : FactStatus) (v n : Nat) :
    positiveFine.expected i a l s (some v) n = .established ↔
      mayFine.expected i a l s = .established ∧ 0 < n ∧ n ≤ 5 * v := by
  by_cases hp : 0 < n <;> by_cases hb : n ≤ 5 * v <;> simp [hp, hb, positiveFine, FactStatus.and_eq_established_iff, FactStatus.ofBool]

/-- 缺估值时，只有正额且授权未被排除才待定，其他情形直接排除。 -/
theorem missing_value (i : Incident) (a l s : FactStatus) (n : Nat) :
    positiveFine.expected i a l s none n =
      if n = 0 ∨ mayFine.expected i a l s = .negated then .negated else .undetermined := by
  unfold positiveFine
  cases h : mayFine.expected i a l s <;> cases n <;> simp [h, FactStatus.ofBool, FactStatus.and]

/-- 存在可通过本条核对的正额当且仅当有授权且估值为正，最小整数分即见证。 -/
theorem exists_positive_iff (i : Incident) (a l s : FactStatus) (v : Nat) :
    (∃ n, positiveFine.expected i a l s (some v) n = .established) ↔
      mayFine.expected i a l s = .established ∧ 0 < v := by
  simp only [positive_iff]
  constructor
  · rintro ⟨n, h, hn, hb⟩
    exact ⟨h, by omega⟩
  · rintro ⟨h, hv⟩
    exact ⟨1, h, by decide, by omega⟩

/-- 对任意估值，超过上限一分即排除，即使裁量事实未明。 -/
theorem above_cap (i : Incident) (a l s : FactStatus) (v : Nat) :
    positiveFine.expected i a l s (some v) (5 * v + 1) = .negated := by
  unfold positiveFine
  cases h : mayFine.expected i a l s <;> simp [show ¬ (5 * v + 1 ≤ 5 * v) by omega, h, FactStatus.ofBool, FactStatus.and]

-- 非严重仍须停止。非故意、非耕地和层级不足分别排除相应路径。
example :
    let i : Incident := ⟨.established, .established, .established, .established⟩
    stopOrder.expected i .established .established = .established ∧
    mayFine.expected i .established .established .negated = .negated ∧
    mayFine.expected i .established .established .undetermined = .undetermined ∧
    ban.expected {i with intentional := .negated} = .negated ∧
    ban.expected {i with onCropland := .negated} = .negated ∧
    stopOrder.expected i .established .negated = .negated := by decide

-- 估值一分时，独立列出上限前、上限和上限后。零估值不同于缺证。
example :
    let check := positiveFine.expected ⟨.established, .established, .established, .established⟩
      .established .established .established
    check (some 1) 0 = .negated ∧ check (some 1) 1 = .established ∧
    check (some 1) 4 = .established ∧ check (some 1) 5 = .established ∧
    check (some 1) 6 = .negated ∧ check (some 0) 1 = .negated ∧
    check none 1 = .undetermined := by decide

/-! ## 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive SeedlingsClause where
  | art53p1LossReduction
  | art53p2ProhibitDestruction
  | art53p3TechSupport
  | art70p1StopAndFine
  deriving DecidableEq, Repr

@[legal_model] def art53p1Model : LegalModel (List SeedlingsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 53 "1"
    "粮食生产者应当加强粮食作物生长期保护和生产作业管理，减少播种、田间管理、收获等环节的粮食损失和浪费。").literalModel
    "粮食生产者应当加强粮食作物生长期保护和生产作业管理，减少各环节损失和浪费。"
    "仅核对第 53 条第 1 款。"
    [.art53p1LossReduction]

@[legal_model] def art53p1Map : LegalModel.EnumerationMapping art53p1Model :=
  art53p1Model.mapSingleExplicit
    "粮食生产者应当加强粮食作物生长期保护和生产作业管理，减少播种、田间管理、收获等环节的粮食损失和浪费"
    [.art53p1LossReduction]

@[norm_projection] def art53p1Projection : LegalModel.EnumerationProjection art53p1Model :=
  art53p1Map.statement .duty "粮食生产者"
    (decode := art53p1Map.decodeExact
      "加强粮食作物生长期保护和生产作业管理，减少播种、田间管理、收获等环节的粮食损失和浪费"
      "粮食生产者应当加强粮食作物生长期保护和生产作业管理，减少播种、田间管理、收获等环节的粮食损失和浪费")

@[legal_model] def art53p2Model : LegalModel (List SeedlingsClause) :=
  art53p2.literalModel
    "禁止故意毁坏在耕地上种植的粮食作物青苗。"
    "仅核对第 53 条第 2 款。"
    [.art53p2ProhibitDestruction]

@[legal_model] def art53p2Map : LegalModel.EnumerationMapping art53p2Model :=
  art53p2Model.mapSingleExplicit "禁止故意毁坏在耕地上种植的粮食作物青苗" [.art53p2ProhibitDestruction]

@[norm_projection] def art53p2Projection : LegalModel.EnumerationProjection art53p2Model :=
  art53p2Map.statement .prohibition "任何主体"
    (decode := art53p2Map.decodeExact
      "故意毁坏在耕地上种植的粮食作物青苗"
      "禁止故意毁坏在耕地上种植的粮食作物青苗")

@[legal_model] def art53p3Model : LegalModel (List SeedlingsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 53 "3"
    "国家鼓励和支持推广适时农业机械收获和产地烘干等实用技术，引导和扶持粮食生产者科学收获、储存粮食，改善粮食收获、储存条件，保障粮食品质良好，减少产后损失。").literalModel
    "国家鼓励和支持推广适时农机收获和产地烘干等实用技术，引导扶持粮食生产者减少产后损失。"
    "仅核对第 53 条第 3 款。"
    [.art53p3TechSupport]

@[legal_model] def art53p3Map : LegalModel.EnumerationMapping art53p3Model :=
  art53p3Model.mapSingleExplicit
    "国家鼓励和支持推广适时农业机械收获和产地烘干等实用技术，引导和扶持粮食生产者科学收获、储存粮食，改善粮食收获、储存条件，保障粮食品质良好，减少产后损失"
    [.art53p3TechSupport]

@[norm_projection] def art53p3Projection : LegalModel.EnumerationProjection art53p3Model :=
  art53p3Map.statement .purpose "国家"
    (decode := art53p3Map.decodeExact
      "鼓励和支持推广适时农业机械收获和产地烘干等实用技术，引导和扶持粮食生产者科学收获、储存粮食，改善粮食收获、储存条件，保障粮食品质良好，减少产后损失"
      "国家鼓励和支持推广适时农业机械收获和产地烘干等实用技术，引导和扶持粮食生产者科学收获、储存粮食，改善粮食收获、储存条件，保障粮食品质良好，减少产后损失")

@[legal_model] def art70p1Model : LegalModel (List SeedlingsClause) :=
  art70.literalModel
    "故意毁坏在耕地上种植的粮食作物青苗的，由县级以上地方人民政府农业农村主管部门责令停止违法行为，情节严重的可处价值五倍以下罚款。"
    "仅核对第 70 条第 1 款。"
    [.art70p1StopAndFine]

@[legal_model] def art70p1Map : LegalModel.EnumerationMapping art70p1Model :=
  art70p1Model.mapSingleExplicit
    "违反本法规定，故意毁坏在耕地上种植的粮食作物青苗的，由县级以上地方人民政府农业农村主管部门责令停止违法行为；情节严重的，可以处毁坏粮食作物青苗价值五倍以下罚款"
    [.art70p1StopAndFine]

@[norm_projection] def art70p1Projection : LegalModel.EnumerationProjection art70p1Model :=
  art70p1Map.statement .penalty "县级以上地方人民政府农业农村主管部门"
    (decode := art70p1Map.decodeExact
      "责令停止违法行为；情节严重的，可以处毁坏粮食作物青苗价值五倍以下罚款"
      "违反本法规定，故意毁坏在耕地上种植的粮食作物青苗的，由县级以上地方人民政府农业农村主管部门责令停止违法行为；情节严重的，可以处毁坏粮食作物青苗价值五倍以下罚款")
    (prerequisites := ["违反本法规定", "故意毁坏在耕地上种植的粮食作物青苗"])
    (quantityConstraint := some "毁坏粮食作物青苗价值五倍以下罚款")

end CnLaw.Semantics.FoodSecurity.Seedlings
