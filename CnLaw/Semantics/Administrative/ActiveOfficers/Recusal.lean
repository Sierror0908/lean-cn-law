import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国现役军官法》第四章第30–32条（2000年12月28日第二次修正）
修改决定自公布之日起施行。依次判断亲属任职限制、原籍任职限制、履职回避义务。
仅计算该版条文的触发状态，改革期间调整适用及个案任免效力另核。
原文 https://tyjrt.jl.gov.cn/gk/zcfg2022/zh_415516/202207/t20220712_8508043.html
-/
namespace CnLaw.Semantics.Administrative.ActiveOfficers.Recusal
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的逻辑等价引理。"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的逻辑等价引理。"]
private theorem excluded (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第30条：亲属范围与职务关系分别判断 -/

@[legal_source] def art30 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_014", "2000-12-28", 30, "1"⟩
  quotation := "军官之间有夫妻关系、直系血亲关系、三代以内旁系血亲关系以及近姻亲关系的，不得担任有直接上下级或者间隔一级领导关系的职务，不得在同一单位担任双方直接隶属于同一首长的职务，也不得在担任领导职务一方的机关任职。"

/-- 已核实旁系血亲的代数由外部提供。无此关系与事实未定分开。 -/
@[legal_model, legal_non_action] inductive Collateral where
  | absent
  | counted (generation : Nat)
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定无旁系血亲关系的输入状态，非原文明列亲属词项。"] Collateral.absent
attribute [legal_auxiliary "旁系血亲事实尚未核定的输入状态，非原文明列亲属词项。"] Collateral.unknown

@[legal_model] def withinThree : Collateral → FactStatus
  | .absent => .negated
  | .unknown => .undetermined
  | .counted n => if n < 2 then .undetermined else .ofBool (decide (n ≤ 3))

/-- 各类关系可以并存，任何一类成立即足够。 -/
@[legal_model] structure Kin where
  spouse : FactStatus
  lineal : FactStatus
  collateral : Collateral
  closeAffinity : FactStatus

@[legal_model] def listed (k : Kin) : FactStatus :=
  k.spouse.or (k.lineal.or ((withinThree k.collateral).or k.closeAffinity))

@[legal_model] structure Posts where
  direct : FactStatus
  oneInterveningLevel : FactStatus
  sameUnit : FactStatus
  bothDirectToSameChief : FactStatus
  inOtherLeadersOffice : FactStatus

@[legal_model] def pairBan (bothOfficers : FactStatus) (k : Kin) (p : Posts) : FactStatus :=
  bothOfficers.and ((listed k).and (p.direct.or (p.oneInterveningLevel.or
    ((p.sameUnit.and p.bothDirectToSameChief).or p.inOtherLeadersOffice))))

@[legal_model] def pairBinding :=
  LegalModel.mk
    { source := art30, methods := [.literal]
      conclusion := "双方均为军官且属任一列举亲属时，任一禁止配置即触发。共同首长一支还要求同单位且双方均直接隶属。"
      scopeNote := "逐对判断。未触发不授予任职资格。"
      assumptions := ["旁系代数以本人为第一代，0、1视为输入待核，不据此否定亲属关系。"]
      externalFacts := ["军官身份、亲属类别与代数、近姻亲认定、领导层级和机关归属。"] }
    (withinThree, listed, pairBan)

theorem collateral_status (n : Nat) :
    (withinThree (.counted n) = .established ↔ 2 ≤ n ∧ n ≤ 3) ∧
    (withinThree (.counted n) = .undetermined ↔ n < 2) ∧
    (withinThree (.counted n) = .negated ↔ 3 < n) := by
  by_cases h : n < 2
  · simp [withinThree, h, Nat.not_le.mpr h, show ¬3 < n by omega]
  by_cases t : n ≤ 3
  · simp [withinThree, h, t, Nat.le_of_not_lt h, Nat.not_lt.mpr t, FactStatus.ofBool]
  · simp [withinThree, h, t, Nat.lt_of_not_le t, FactStatus.ofBool]

theorem listed_iff (k : Kin) :
    listed k = .established ↔ k.spouse = .established ∨ k.lineal = .established ∨
      withinThree k.collateral = .established ∨ k.closeAffinity = .established := by
  simp only [listed, either]

theorem pairBan_iff (b : FactStatus) (k : Kin) (p : Posts) :
    pairBan b k p = .established ↔ b = .established ∧ listed k = .established ∧
      (p.direct = .established ∨ p.oneInterveningLevel = .established ∨
       (p.sameUnit = .established ∧ p.bothDirectToSameChief = .established) ∨
       p.inOtherLeadersOffice = .established) := by
  simp only [pairBan, FactStatus.and_eq_established_iff, either]

/-! ## 第31条：原籍主官禁任，工作特别需要除外 -/

@[legal_source] def art31 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_014", "2000-12-28", 31, "1"⟩
  quotation := "军官不得在其原籍所在地的军分区（师级警备区）和县、市、市辖区的人民武装部担任主官职务，但是工作特别需要的除外。"

@[legal_model, legal_non_action] inductive UnitKind where
  | militarySubdistrict | divisionGarrison
  | countyArmedForces | cityArmedForces | districtArmedForces
  | other | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定不属于第31条明列五类单位的范围外标记。"] UnitKind.other
attribute [legal_auxiliary "单位类别尚未核定的输入状态，非原文明列单位类别。"] UnitKind.unknown

@[legal_model] def coveredUnit : UnitKind → FactStatus
  | .militarySubdistrict | .divisionGarrison | .countyArmedForces
  | .cityArmedForces | .districtArmedForces => .established
  | .other => .negated
  | .unknown => .undetermined

@[legal_model] def homeBan (u : UnitKind) (officer home chief specialNeed : FactStatus) :
    FactStatus :=
  FactStatus.all [officer, home, coveredUnit u, chief, specialNeed.not]

@[legal_model] def homeBinding :=
  LegalModel.mk
    { source := art31, methods := [.literal]
      conclusion := "原籍所在地、明列单位、主官职务须并存，特别需要仅排除此条禁任。"
      scopeNote := "市辖区与县、市分别编码，不扩展到所有驻原籍单位。"
      assumptions := ["未核定例外时不按无例外处理。"]
      externalFacts := ["军官身份、原籍所在地、单位类别、是否主官及工作特别需要。"] }
    (coveredUnit, homeBan)

theorem homeBan_iff (u : UnitKind) (o h c s : FactStatus) :
    homeBan u o h c s = .established ↔ o = .established ∧ h = .established ∧
      (u = .militarySubdistrict ∨ u = .divisionGarrison ∨ u = .countyArmedForces ∨
       u = .cityArmedForces ∨ u = .districtArmedForces) ∧ c = .established ∧ s = .negated := by
  cases u <;> simp [homeBan, FactStatus.all, FactStatus.and_eq_established_iff, coveredUnit, excluded]

theorem home_exception (u : UnitKind) (o h c : FactStatus) :
    homeBan u o h c .established = .negated := by
  cases u <;> cases o <;> cases h <;> cases c <;> rfl

/-! ## 第32条：只转引亲属范围，不要求利益相关人也是军官 -/

@[legal_source] def art32 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_014", "2000-12-28", 32, "1"⟩
  quotation := "军官在执行职务时，涉及本人或者涉及与本人有本法第三十条所列亲属关系人员的利益关系的，应当回避，但是执行作战任务和其他紧急任务的除外。"

/-- 逐人配对亲属与利益事实，避免将甲的亲属关系与乙的利益拼接。 -/
@[legal_model] def relativeInterest : List (Kin × FactStatus) → FactStatus
  | [] => .negated
  | (k, interest) :: rest => ((listed k).and interest).or (relativeInterest rest)

@[legal_model] def recusal (officer onDuty own : FactStatus) (people : List (Kin × FactStatus))
    (combat otherEmergency : FactStatus) : FactStatus :=
  FactStatus.all [officer, onDuty, own.or (relativeInterest people), combat.not, otherEmergency.not]

@[legal_model] def recusalBinding :=
  LegalModel.mk
    { source := art32, methods := [.literal, .systematic]
      conclusion := "本人或任一所列亲属有利益牵涉即可，执行作战任务或其他紧急任务各自排除本条义务。"
      scopeNote := "仅判断履职回避，不解除第30、31条任职限制。"
      supporting := [⟨art30, .relatedProvision, "第32条明示转引亲属范围，不转引职务配置。"⟩]
      assumptions := ["名单穷尽待查人员，空表表示已核无其他人。未查清时保留未知关系与利益项。"]
      externalFacts := ["军官身份、履职、本人及逐人的亲属和利益事实、任务性质。"] }
    (relativeInterest, recusal)

theorem relativeInterest_iff (xs : List (Kin × FactStatus)) :
    relativeInterest xs = .established ↔
      ∃ x ∈ xs, listed x.1 = .established ∧ x.2 = .established := by
  induction xs with
  | nil => simp [relativeInterest]
  | cons x xs ih =>
    rcases x with ⟨k, i⟩
    simp [relativeInterest, either, FactStatus.and_eq_established_iff, ih]

theorem recusal_iff (o d i : FactStatus) (xs : List (Kin × FactStatus)) (c e : FactStatus) :
    recusal o d i xs c e = .established ↔ o = .established ∧ d = .established ∧
      (i = .established ∨ ∃ x ∈ xs, listed x.1 = .established ∧ x.2 = .established) ∧
      c = .negated ∧ e = .negated := by
  simp [recusal, FactStatus.all, FactStatus.and_eq_established_iff, either, excluded,
    relativeInterest_iff]

theorem task_exception (o d i : FactStatus) (xs : List (Kin × FactStatus)) (c e : FactStatus)
    (h : c = .established ∨ e = .established) : recusal o d i xs c e = .negated := by
  unfold recusal
  generalize i.or (relativeInterest xs) = interest
  rcases h with rfl | rfl <;> cases o <;> cases d <;> cases interest <;> first
    | rfl
    | cases c <;> rfl

/-! ## 合成边界回归 -/

/-- 固定同一单位、双方直接隶属同一首长，仅改变旁系代数或同单位事实。 -/
theorem posting_boundary :
    let k := fun n => Kin.mk .negated .negated (.counted n) .negated
    let p := fun same => Posts.mk .negated .negated same .established .negated
    pairBan .established (k 3) (p .established) = .established ∧
    pairBan .established (k 4) (p .established) = .negated ∧
    pairBan .established (k 3) (p .negated) = .negated ∧
    pairBan .established (k 3) (p .undetermined) = .undetermined := by decide

theorem home_boundary :
    let check := homeBan .districtArmedForces .established .established .established
    check .negated = .established ∧ check .established = .negated ∧
    check .undetermined = .undetermined ∧
    homeBan .other .established .established .established .negated = .negated := by decide

theorem recusal_boundary :
    let k := fun n => Kin.mk .negated .negated (.counted n) .negated
    let check := recusal .established .established .negated
    check [(k 3, .established)] .negated .negated = .established ∧
    check [(k 3, .negated), (k 4, .established)] .negated .negated = .negated ∧
    check [(k 3, .established)] .negated .undetermined = .undetermined ∧
    recusal .established .established .established [] .negated .negated = .established ∧
    recusal .established .established .established [] .negated .established = .negated := by decide

/-! ## 逐条机器核验投影（第30、31、32条） -/

@[legal_model, legal_non_action] inductive RecusalNormClause where
  | art30p1KinPostingBan
  | art31p1HomeChiefBan
  | art32p1DutyRecusal
  deriving DecidableEq, Repr

@[legal_model] def collateralListedModel : LegalModel (List Collateral) :=
  art30.literalModel
    "第30条明列三代以内旁系血亲关系，代数按本人为第一代计为第二代与第三代。"
    "仅绑定三代以内旁系血亲的法定代数范围，不含范围外或未定状态。"
    [.counted 2, .counted 3]

@[legal_model] def collateralListedMapping : LegalModel.EnumerationMapping collateralListedModel :=
  collateralListedModel.mapSingleExplicit "三代以内旁系血亲关系" [.counted 2, .counted 3]

@[legal_model] def coveredUnitModel : LegalModel (List UnitKind) :=
  art31.literalModel
    "第31条明列原籍所在地军分区（师级警备区）和县、市、市辖区人民武装部五类单位。"
    "仅绑定第31条明列的五类单位，不含范围外或未定状态。"
    [.militarySubdistrict, .divisionGarrison, .countyArmedForces, .cityArmedForces, .districtArmedForces]

@[legal_model] def coveredUnitMapping : LegalModel.EnumerationMapping coveredUnitModel :=
  coveredUnitModel.mapAtoms [
    ("军分区", .militarySubdistrict),
    ("师级警备区", .divisionGarrison),
    ("县", .countyArmedForces),
    ("市", .cityArmedForces),
    ("市辖区", .districtArmedForces)]

@[legal_model] def art30p1Model : LegalModel (List RecusalNormClause) :=
  art30.literalModel
    "军官之间有列举亲属关系的，不得担任有直接上下级、间隔一级领导关系、同单位同首长或在领导方机关的职务。"
    "仅核对第30条第1款。"
    [.art30p1KinPostingBan]

@[legal_model] def art30p1Mapping : LegalModel.EnumerationMapping art30p1Model :=
  art30p1Model.mapSingleExplicit "军官之间有夫妻关系、直系血亲关系、三代以内旁系血亲关系以及近姻亲关系的，不得担任有直接上下级或者间隔一级领导关系的职务，不得在同一单位担任双方直接隶属于同一首长的职务，也不得在担任领导职务一方的机关任职"
  [.art30p1KinPostingBan]

@[norm_projection] def art30p1Projection : LegalModel.EnumerationProjection art30p1Model :=
  art30p1Mapping.statement .prohibition "军官之间有夫妻关系、直系血亲关系、三代以内旁系血亲关系以及近姻亲关系的军官"
    (decode := art30p1Mapping.decodeExact
      "不得担任有直接上下级或者间隔一级领导关系的职务，不得在同一单位担任双方直接隶属于同一首长的职务，也不得在担任领导职务一方的机关任职"
      "军官之间有夫妻关系、直系血亲关系、三代以内旁系血亲关系以及近姻亲关系的，不得担任有直接上下级或者间隔一级领导关系的职务，不得在同一单位担任双方直接隶属于同一首长的职务，也不得在担任领导职务一方的机关任职")
    (prerequisites := ["军官之间有夫妻关系、直系血亲关系、三代以内旁系血亲关系以及近姻亲关系"])

@[legal_model] def art31p1Model : LegalModel (List RecusalNormClause) :=
  art31.literalModel
    "军官不得在原籍所在地的军分区（师级警备区）和县、市、市辖区人民武装部担任主官职务，工作特别需要除外。"
    "仅核对第31条第1款。"
    [.art31p1HomeChiefBan]

@[legal_model] def art31p1Mapping : LegalModel.EnumerationMapping art31p1Model :=
  art31p1Model.mapSingleExplicit "军官不得在其原籍所在地的军分区（师级警备区）和县、市、市辖区的人民武装部担任主官职务，但是工作特别需要的除外" [.art31p1HomeChiefBan]

@[norm_projection] def art31p1Projection : LegalModel.EnumerationProjection art31p1Model :=
  art31p1Mapping.statement .prohibition "军官"
    (decode := art31p1Mapping.decodeExact
      "不得在其原籍所在地的军分区（师级警备区）和县、市、市辖区的人民武装部担任主官职务"
      "军官不得在其原籍所在地的军分区（师级警备区）和县、市、市辖区的人民武装部担任主官职务，但是工作特别需要的除外")
    (exceptions := ["工作特别需要的除外"])

@[legal_model] def art32p1Model : LegalModel (List RecusalNormClause) :=
  art32.literalModel
    "军官执行职务涉及本人或第三十条所列亲属利益关系的应当回避，执行作战和其他紧急任务除外。"
    "仅核对第32条第1款。"
    [.art32p1DutyRecusal]

@[legal_model] def art32p1Mapping : LegalModel.EnumerationMapping art32p1Model :=
  art32p1Model.mapSingleExplicit "军官在执行职务时，涉及本人或者涉及与本人有本法第三十条所列亲属关系人员的利益关系的，应当回避，但是执行作战任务和其他紧急任务的除外"
  [.art32p1DutyRecusal]

@[norm_projection] def art32p1Projection : LegalModel.EnumerationProjection art32p1Model :=
  art32p1Mapping.statement .duty "军官"
    (decode := art32p1Mapping.decodeExact
      "应当回避"
      "军官在执行职务时，涉及本人或者涉及与本人有本法第三十条所列亲属关系人员的利益关系的，应当回避，但是执行作战任务和其他紧急任务的除外")
    (prerequisites := ["执行职务时涉及本人或者涉及与本人有本法第三十条所列亲属关系人员的利益关系"])
    (exceptions := ["执行作战任务和其他紧急任务的除外"])

end CnLaw.Semantics.Administrative.ActiveOfficers.Recusal
