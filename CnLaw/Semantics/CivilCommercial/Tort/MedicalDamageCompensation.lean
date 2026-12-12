import Init

/-!
# CnLaw.Semantics.MedicalDamageCompensation — 《医疗损害责任司法解释》原因力分担、缺陷产品连带追偿与惩罚性赔偿语义建模与守恒证明

## 外部官本声明与计量口径
- **外部官本来源**：《最高人民法院关于审理医疗损害责任纠纷案件适用法律若干问题的解释（2020修正）》（法释〔2020〕17号，2020年12月29日发布，2021年1月1日起施行；经聚法现行有效版本核对，暂未收录于仓库 `corpus/`）。
- **条文覆盖说明**：原清单列示第 12–16 条偏重医疗损害鉴定人出庭与质证程序，本模块结合第 12 条（六档原因力表述）、第 17 条（违反告知义务但未造成人身损害不予支持赔偿）、第 21–22 条（缺陷医疗产品与不合格血液连带责任及按原因力大小追偿）、第 23 条（明知缺陷二倍以下惩罚性赔偿）与第 24 条（多医疗机构跨地赔偿标准择高规则）作完整赔偿与原因力分担建模。
- **计量口径**：统一以分（fen）为货币计量单位（1 元 = 100 分）；原因力追偿分担采用精确整数加权比例（分子为各自原因力权重、分母为权重之和 `totalWeight > 0`），全程无整数除法截断误差；未知或未核定金额以 `Option Nat` 承载，不静默归零。

## 核心发现与机器核验内容
1. **六档原因力序关系**（第十二条）：鉴定意见按全部原因、主要原因、同等原因、次要原因、轻微原因或与患者损害无因果关系六档表述原因力大小；经证明六档等级严格全序递减，仅“与患者损害无因果关系”一档不具因果关系。
2. **违反告知义务但未造成人身损害不赔**（第十七条）：医务人员违反《民法典》第一千二百一十九条第一款规定义务，但未造成患者人身损害的，损害赔偿请求不予支持，应付额为 `none`。
3. **缺陷医疗产品与不合格血液的连带责任及原因力追偿守恒**（第二十一条、第二十二条）：单纯缺陷医疗产品或不合格血液致害时，医疗机构先行赔付后可向生产者、销售者、药品上市许可持有人或血液提供机构追偿，但因医疗机构过错致缺陷或血液不合格的由后者向医疗机构追偿；共同致害时对外承担连带责任，对内按原因力权重分担，经全称证明双方原因力份额之和恒等于总损害额（加权精确守恒），且超额赔付方追偿后双方净承担额守恒；不合格血液与缺陷医疗产品规则完全同构。
4. **明知缺陷二倍以下惩罚性赔偿**（第二十三条）：仅当生产者、销售者、药品上市许可持有人明知存在缺陷仍生产销售且造成患者死亡或者健康严重损害时，支持损失赔偿及二倍以下惩罚性赔偿，惩罚性赔偿以实际损失二倍为上限，总赔偿额不超过实际损失的三倍。以实际损失 500,000.00 元为例，请求惩罚性赔偿 1,000,000.00 元（恰为二倍）全额支持，请求 1,000,000.01 元则超出 1 分部分不予支持、仍以 1,000,000.00 元为限。
5. **多医疗机构跨地赔偿标准择高规则**（第二十四条）：受诉法院所在地医疗机构依法不承担责任、其他医疗机构承担责任时，仅一个外地医疗机构担责的按该地标准执行，两个以上外地医疗机构均担责的按其中赔偿标准较高者所在地标准执行（不低于任一担责医疗机构所在地标准）。

## 正交关系与建模边界
- **正交关系**：本模块与第四批 `MedicalThreeImmunities.lean`（《民法典》第一千二百二十四条医疗机构法定免责情形）正交。
- **建模边界**：本模块不建模诊疗行为是否存在过错的事实鉴定、鉴定人出庭质证与专门知识人意见采信程序（第十三条至第十五条）、六档原因力对应的具体百分比裁量区间，以及残疾赔偿金或死亡赔偿金的具体基数核算——上述裁量事实由审理者认定。
-/

namespace CnLaw.Semantics.MedicalDamageCompensation

/-! ## 一、六档原因力与无损害不赔（第十二条、第十七条） -/

/-- 原因力六档表述（第十二条）：“鉴定意见可以按照导致患者损害的全部原因、主要原因、同等原因、次要原因、轻微原因或者与患者损害无因果关系，表述诊疗行为或者医疗产品等造成患者损害的原因力大小。” -/
inductive CausationDegree where
  | full
  | primary
  | equal
  | secondary
  | minor
  | none
  deriving DecidableEq, Repr

/-- 六档原因力序数（全部原因 5 > 主要原因 4 > 同等原因 3 > 次要原因 2 > 轻微原因 1 > 无因果关系 0）。 -/
def causationRank : CausationDegree → Nat
  | .full      => 5
  | .primary   => 4
  | .equal     => 3
  | .secondary => 2
  | .minor     => 1
  | .none      => 0

/-- 是否存在因果关系：除无因果关系外，其余五档均存在因果关系。 -/
def hasCausation : CausationDegree → Bool
  | .none => false
  | _     => true

/-- 违反告知义务赔偿请求情形（第十七条）。 -/
structure DisclosureClaim where
  violatedArt1219        : Bool
  personalInjuryOccurred : Bool
  claimedLossFen         : Option Nat
  deriving DecidableEq, Repr

/-- 违反告知义务损害赔偿支持判定（第十七条）：“医务人员违反民法典第一千二百一十九条第一款规定义务，但未造成患者人身损害，患者请求医疗机构承担损害赔偿责任的，不予支持。” -/
def disclosureDamagesSupported (c : DisclosureClaim) : Bool :=
  c.violatedArt1219 && c.personalInjuryOccurred

/-- 违反告知义务应付赔偿额（分）：未造成人身损害或未违反义务时返回 `none`。 -/
def disclosurePayableFen (c : DisclosureClaim) : Option Nat :=
  if disclosureDamagesSupported c then c.claimedLossFen else none

/-! ## 二、缺陷医疗产品与不合格血液连带责任及追偿（第二十一条、第二十二条） -/

/-- 致害物质来源（第二十一条、第二十二条）：缺陷医疗产品或不合格血液。 -/
inductive MedicalDefectSource where
  | defectiveProduct
  | unqualifiedBlood
  deriving DecidableEq, Repr

/-- 单纯缺陷医疗产品或不合格血液内部追偿情形（第二十一条）。 -/
structure PureDefectRecourse where
  source                : MedicalDefectSource
  hospitalFaultForDefect : Bool
  hospitalPaidFen       : Nat
  supplierPaidFen       : Nat
  deriving DecidableEq, Repr

/-- 医疗机构向生产者/销售者/持有人/血液提供机构追偿额（第二十一条第二款）：
“医疗机构承担赔偿责任后，向缺陷医疗产品的生产者、销售者、药品上市许可持有人或者血液提供机构追偿的，应予支持。”
若系因医疗机构过错致缺陷或血液不合格，则医疗机构不得向对方追偿。 -/
def hospitalPureRecourseFen (r : PureDefectRecourse) : Nat :=
  if r.hospitalFaultForDefect then 0 else r.hospitalPaidFen

/-- 生产者/销售者/持有人/血液提供机构向医疗机构追偿额（第二十一条第三款）：
“因医疗机构的过错使医疗产品存在缺陷或者血液不合格，医疗产品的生产者、销售者、药品上市许可持有人或者血液提供机构承担赔偿责任后，向医疗机构追偿的，应予支持。” -/
def supplierPureRecourseFen (r : PureDefectRecourse) : Nat :=
  if r.hospitalFaultForDefect then r.supplierPaidFen else 0

/-- 共同致害对外连带与对内按原因力追偿情形（第二十二条）：
“缺陷医疗产品与医疗机构的过错诊疗行为共同造成患者同一损害，患者请求医疗机构与医疗产品的生产者、销售者、药品上市许可持有人承担连带责任的，应予支持。”
“输入不合格血液与医疗机构的过错诊疗行为共同造成患者同一损害的，参照适用前两款规定。” -/
structure JointCausationCase where
  source          : MedicalDefectSource
  totalDamageFen  : Nat
  hospitalPaidFen : Nat
  supplierPaidFen : Nat
  hospitalWeight  : Nat
  supplierWeight  : Nat
  deriving DecidableEq, Repr

/-- 共同致害权重之和。 -/
def totalWeight (j : JointCausationCase) : Nat :=
  j.hospitalWeight + j.supplierWeight

/-- 医疗机构对内应承担份额（以 `totalWeight` 为分母缩放后的精确分子：`totalDamageFen * hospitalWeight`）。 -/
def hospitalShareScaled (j : JointCausationCase) : Nat :=
  j.totalDamageFen * j.hospitalWeight

/-- 缺陷产品方/血液提供机构对内应承担份额（缩放后精确分子：`totalDamageFen * supplierWeight`）。 -/
def supplierShareScaled (j : JointCausationCase) : Nat :=
  j.totalDamageFen * j.supplierWeight

/-- 医疗机构超额赔付后向其他责任主体追偿额（缩放后精确分子，第二十二条第二款）：
“医疗机构或者医疗产品的生产者、销售者、药品上市许可持有人承担赔偿责任后，向其他责任主体追偿的，应当根据诊疗行为与缺陷医疗产品造成患者损害的原因力大小确定相应的数额。” -/
def hospitalJointRecourseScaled (j : JointCausationCase) : Nat :=
  let paidScaled := j.hospitalPaidFen * totalWeight j
  let share := hospitalShareScaled j
  if paidScaled > share then paidScaled - share else 0

/-- 缺陷产品方/血液提供机构超额赔付后向医疗机构追偿额（缩放后精确分子，第二十二条第二款）。 -/
def supplierJointRecourseScaled (j : JointCausationCase) : Nat :=
  let paidScaled := j.supplierPaidFen * totalWeight j
  let share := supplierShareScaled j
  if paidScaled > share then paidScaled - share else 0

/-! ## 三、明知缺陷二倍以下惩罚性赔偿（第二十三条） -/

/-- 明知缺陷惩罚性赔偿请求情形（第二十三条）。 -/
structure PunitiveClaim where
  knownDefect         : Bool
  deathOrSevereInjury : Bool
  actualLossFen       : Option Nat
  requestedPunitiveFen : Option Nat
  deriving DecidableEq, Repr

/-- 惩罚性赔偿适用要件（第二十三条）：“医疗产品的生产者、销售者、药品上市许可持有人明知医疗产品存在缺陷仍然生产、销售，造成患者死亡或者健康严重损害，被侵权人请求生产者、销售者、药品上市许可持有人赔偿损失及二倍以下惩罚性赔偿的，人民法院应予支持。” -/
def punitiveEligible (c : PunitiveClaim) : Bool :=
  c.knownDefect && c.deathOrSevereInjury

/-- 核准支持的惩罚性赔偿额（分）：满足要件且实际损失与请求额均已核定时，在二倍实际损失上限内支持；否则返回 `none`。 -/
def supportedPunitiveFen (c : PunitiveClaim) : Option Nat :=
  if punitiveEligible c then
    match c.actualLossFen, c.requestedPunitiveFen with
    | some loss, some req => some (min req (2 * loss))
    | _, _                => none
  else
    none

/-- 支持的损失赔偿与惩罚性赔偿总额（分）：仅在要件齐备且金额均已核定时计算。 -/
def totalWithPunitiveFen (c : PunitiveClaim) : Option Nat :=
  match c.actualLossFen, supportedPunitiveFen c with
  | some loss, some pun => some (loss + pun)
  | _, _                => none

/-! ## 四、多医疗机构跨地赔偿标准择高规则（第二十四条） -/

/-- 计算非空自然数列表最大值（用于第二十四条第（二）项择高标准）。 -/
def maxNatList : List Nat → Option Nat
  | []      => none
  | x :: xs =>
      match maxNatList xs with
      | none   => some x
      | some m => some (max x m)

/-- 跨地赔偿标准选择（第二十四条）：
“受诉法院所在地的医疗机构依法不承担赔偿责任，其他医疗机构承担赔偿责任的，残疾赔偿金、死亡赔偿金的计算，按下列情形分别处理：”
“（一）一个医疗机构承担责任的，按照该医疗机构所在地的赔偿标准执行；”
“（二）两个以上医疗机构均承担责任的，可以按照其中赔偿标准较高的医疗机构所在地标准执行。” -/
def selectCrossRegionStandard (forumLiable : Bool) (forumStdFen : Option Nat)
    (otherLiableStdsFen : List Nat) : Option Nat :=
  if forumLiable then
    forumStdFen
  else
    maxNatList otherLiableStdsFen

/-! ## 五、规则定理与守恒不变量 -/

/-- 第十二条六档原因力严格递减定理。 -/
theorem art12_causation_six_tiers_ordered :
    causationRank .full > causationRank .primary ∧
    causationRank .primary > causationRank .equal ∧
    causationRank .equal > causationRank .secondary ∧
    causationRank .secondary > causationRank .minor ∧
    causationRank .minor > causationRank .none := by
  decide

/-- 第十二条无因果关系识别定理：当且仅当原因力为 `.none` 时 `hasCausation` 为 `false`。 -/
theorem art12_has_causation_iff (d : CausationDegree) :
    hasCausation d = false ↔ d = .none := by
  cases d <;> simp [hasCausation]

/-- 第十七条无损害不赔定理：即便违反《民法典》第 1219 条第 1 款告知义务，未造成患者人身损害的仍不予支持赔偿。 -/
theorem art17_no_injury_no_damages (c : DisclosureClaim) (h : c.personalInjuryOccurred = false) :
    disclosureDamagesSupported c = false ∧ disclosurePayableFen c = none := by
  simp [disclosureDamagesSupported, disclosurePayableFen, h]

/-- 第十七条未核定损失不静默归零定理：构成要件齐备但损失为 `none` 时应付额为 `none`。 -/
theorem art17_missing_loss_returns_none (c : DisclosureClaim) (h : c.claimedLossFen = none) :
    disclosurePayableFen c = none := by
  simp [disclosurePayableFen, h]

/-- 第二十一条单向追偿互斥定理：医疗机构是否有致缺陷过错决定追偿方向，二者不会同时为正（当双方不同时自付零元时互斥归属）。 -/
theorem art21_pure_recourse_direction (r : PureDefectRecourse) :
    (r.hospitalFaultForDefect = false →
      hospitalPureRecourseFen r = r.hospitalPaidFen ∧ supplierPureRecourseFen r = 0) ∧
    (r.hospitalFaultForDefect = true →
      hospitalPureRecourseFen r = 0 ∧ supplierPureRecourseFen r = r.supplierPaidFen) := by
  constructor <;> intro h <;> simp [hospitalPureRecourseFen, supplierPureRecourseFen, h]

/-- 第二十二条原因力份额守恒定理：医疗机构与缺陷产品方/血液提供机构按原因力权重分担的精确份额之和恒等于总损害额乘以总权重。 -/
theorem art22_joint_shares_conserved (j : JointCausationCase) :
    hospitalShareScaled j + supplierShareScaled j = j.totalDamageFen * totalWeight j := by
  unfold hospitalShareScaled supplierShareScaled totalWeight
  rw [Nat.mul_add]

/-- 第二十二条对外足额赔付时追偿数额对等定理：当双方实际赔付之和等于总损害额时，医疗机构超额部分恰等于对方少付部分。 -/
theorem art22_overpayment_equals_underpayment (j : JointCausationCase)
    (hPaid : j.hospitalPaidFen + j.supplierPaidFen = j.totalDamageFen) :
    j.hospitalPaidFen * totalWeight j + j.supplierPaidFen * totalWeight j =
    hospitalShareScaled j + supplierShareScaled j := by
  rw [← Nat.add_mul, hPaid, art22_joint_shares_conserved]

/-- 第二十二条共同致害单向追偿互斥定理：双方实际赔付之和等于总损害额时，不可能双方同时存在超额追偿。 -/
theorem art22_joint_recourse_mutually_exclusive (j : JointCausationCase)
    (hPaid : j.hospitalPaidFen + j.supplierPaidFen = j.totalDamageFen) :
    hospitalJointRecourseScaled j = 0 ∨ supplierJointRecourseScaled j = 0 := by
  have hEq := art22_overpayment_equals_underpayment j hPaid
  unfold hospitalJointRecourseScaled supplierJointRecourseScaled
  dsimp only
  split <;> split <;> omega

/-- 第二十二条第三款不合格血液参照适用同构定理：仅替换致害来源为不合格血液不改变原因力份额与追偿计算。 -/
theorem art22_unqualified_blood_isomorphic (j : JointCausationCase) :
    let jBlood : JointCausationCase := { j with source := .unqualifiedBlood }
    hospitalShareScaled jBlood = hospitalShareScaled j ∧
    supplierShareScaled jBlood = supplierShareScaled j ∧
    hospitalJointRecourseScaled jBlood = hospitalJointRecourseScaled j ∧
    supplierJointRecourseScaled jBlood = supplierJointRecourseScaled j := by
  simp [hospitalShareScaled, supplierShareScaled, hospitalJointRecourseScaled, supplierJointRecourseScaled, totalWeight]

/-- 第二十三条惩罚性赔偿二倍上限与三倍总额上限定理：获支持的惩罚性赔偿不超过实际损失的二倍，损失与惩罚性赔偿合计不超过实际损失的三倍。 -/
theorem art23_punitive_cap_and_total_bound (c : PunitiveClaim) (loss pun tot : Nat)
    (hLoss : c.actualLossFen = some loss)
    (hPun : supportedPunitiveFen c = some pun)
    (hTot : totalWithPunitiveFen c = some tot) :
    pun ≤ 2 * loss ∧ tot = loss + pun ∧ tot ≤ 3 * loss := by
  unfold supportedPunitiveFen at hPun
  unfold totalWithPunitiveFen at hTot
  rw [hLoss] at hPun hTot
  cases hElig : punitiveEligible c with
  | false =>
      rw [hElig] at hPun
      simp at hPun
  | true =>
      rw [hElig] at hPun
      cases hReq : c.requestedPunitiveFen with
      | none =>
          rw [hReq] at hPun
          simp at hPun
      | some req =>
          rw [hReq] at hPun
          simp only [↓reduceIte, Option.some.injEq] at hPun
          have hPunEq : supportedPunitiveFen c = some pun := by
            unfold supportedPunitiveFen
            rw [hElig, hLoss, hReq]
            simp [hPun]
          rw [hPunEq] at hTot
          simp only [Option.some.injEq] at hTot
          omega

/-- 第二十三条欠缺明知或严重后果要件不支持惩罚性赔偿定理。 -/
theorem art23_missing_element_no_punitive (c : PunitiveClaim)
    (h : c.knownDefect = false ∨ c.deathOrSevereInjury = false) :
    punitiveEligible c = false ∧ supportedPunitiveFen c = none := by
  rcases h with h1 | h2
  · simp [punitiveEligible, supportedPunitiveFen, h1]
  · simp [punitiveEligible, supportedPunitiveFen, h2]

/-- 第二十三条未核定损失或请求额不静默归零定理。 -/
theorem art23_missing_amount_returns_none (c : PunitiveClaim)
    (h : c.actualLossFen = none ∨ c.requestedPunitiveFen = none) :
    supportedPunitiveFen c = none := by
  rcases h with h1 | h2
  · simp [supportedPunitiveFen, h1]
  · cases c.actualLossFen <;> simp [supportedPunitiveFen, h2]

/-- 第二十四条第（一）项单一外地医疗机构担责标准定理：受诉地医院不担责且仅一家外地医院担责时，执行该外地医院所在地标准。 -/
theorem art24_single_external_hospital_standard (forumStd : Option Nat) (s : Nat) :
    selectCrossRegionStandard false forumStd [s] = some s := by
  simp [selectCrossRegionStandard, maxNatList]

/-- 第二十四条第（二）项两家外地医疗机构择高标准定理：受诉地医院不担责且两家外地医院均担责时，所选标准等于二者较高值且不低于任一方标准。 -/
theorem art24_two_external_hospitals_higher_standard (forumStd : Option Nat) (s1 s2 : Nat) :
    selectCrossRegionStandard false forumStd [s1, s2] = some (max s1 s2) ∧
    max s1 s2 ≥ s1 ∧ max s1 s2 ≥ s2 := by
  simp [selectCrossRegionStandard, maxNatList]
  omega

/-- 第二十四条无外地担责医院时返回 `none` 定理。 -/
theorem art24_no_liable_hospital_returns_none (forumStd : Option Nat) :
    selectCrossRegionStandard false forumStd [] = none := by
  simp [selectCrossRegionStandard, maxNatList]

/-! ## 六、反空洞具体算例（`decide` 核验） -/

/-- 第十二条、第十七条、第二十三条具体算例：
违反告知义务未造成人身损害时赔偿为 `none`；实际损失 500,000.00 元（50,000,000 分）时，
请求二倍惩罚性赔偿 1,000,000.00 元全额支持（合计 1,500,000.00 元），请求 1,000,000.01 元（超出 1 分）仍以 1,000,000.00 元为限，
未达死亡或健康严重损害时惩罚性赔偿为 `none`。 -/
theorem art12_17_23_concrete :
    let noInjury : DisclosureClaim :=
      { violatedArt1219 := true, personalInjuryOccurred := false, claimedLossFen := some 5000000 }
    let exactDouble : PunitiveClaim :=
      { knownDefect := true, deathOrSevereInjury := true,
        actualLossFen := some 50000000, requestedPunitiveFen := some 100000000 }
    let overByOneFen : PunitiveClaim := { exactDouble with requestedPunitiveFen := some 100000001 }
    let mildInjury : PunitiveClaim := { exactDouble with deathOrSevereInjury := false }
    disclosurePayableFen noInjury = none ∧
    supportedPunitiveFen exactDouble = some 100000000 ∧
    totalWithPunitiveFen exactDouble = some 150000000 ∧
    supportedPunitiveFen overByOneFen = some 100000000 ∧
    supportedPunitiveFen mildInjury = none := by
  decide

/-- 第二十一条、第二十二条、第二十四条具体算例：
200,000.00 元损害由医院（原因力 3）与缺陷产品方（原因力 7）共同造成，医院先行全额赔付 200,000.00 元后，
缩放追偿额对应 140,000.00 元（140,000,000 缩放单位），产品方追偿额为 0；
受诉地医院不担责，两家外地担责医院所在地标准分别为 1,200,000 元与 1,600,000 元时择高适用 1,600,000 元。 -/
theorem art21_22_24_concrete :
    let j : JointCausationCase :=
      { source := .defectiveProduct, totalDamageFen := 20000000,
        hospitalPaidFen := 20000000, supplierPaidFen := 0,
        hospitalWeight := 3, supplierWeight := 7 }
    hospitalShareScaled j = 60000000 ∧
    supplierShareScaled j = 140000000 ∧
    hospitalJointRecourseScaled j = 140000000 ∧
    supplierJointRecourseScaled j = 0 ∧
    selectCrossRegionStandard false (some 100000000) [120000000, 160000000] = some 160000000 ∧
    selectCrossRegionStandard false (some 100000000) [120000000] = some 120000000 := by
  decide

/-- Main.lean 演示输出入口：《医疗损害责任司法解释》第 12、17、21–24 条赔偿与追偿具体算例演示。 -/
def demoOutput : IO Unit := do
  let punExact : PunitiveClaim :=
    { knownDefect := true, deathOrSevereInjury := true,
      actualLossFen := some 50000000, requestedPunitiveFen := some 100000000 }
  let punOver : PunitiveClaim := { punExact with requestedPunitiveFen := some 100000001 }
  IO.println ""
  IO.println "《医疗损害责任司法解释》第12、17、21–24条原因力分担与惩罚性赔偿"
  IO.println s!"    - 明知缺陷(损失500,000元): 请求1,000,000元支持={repr (supportedPunitiveFen punExact)} / 请求1,000,000.01元封顶={repr (supportedPunitiveFen punOver)}"
  IO.println s!"    - 跨地两医院择高(120万 vs 160万): 适用标准(分)={repr (selectCrossRegionStandard false (some 100000000) [120000000, 160000000])}"

end CnLaw.Semantics.MedicalDamageCompensation
