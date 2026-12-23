import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine
import CnLaw.Semantics.Social.EmploymentPromotion.EqualRecruitment

/-!
# 《中华人民共和国就业促进法》职业中介扣证、收押金
2008-01-01 起施行，以下采用 2015-04-24 修正并施行的文本（cn_06_019）。
https://www.jyg.gov.cn/rsj/zwxxgk/zc/gjfg/jycy/art/2022/art_e4fecc8f78e7429ab0c267e397024588.html

第41条第（四）项的两种行为 → 第66条两款分别处理 → 第2款按人核验罚款。
只判断本法直接规定的后果，不裁定其他规范转致、处罚竞合或个案减免。
-/
namespace CnLaw.Semantics.EmploymentPromotion
open CnLaw CnLaw.Organization

/-- 同一主体、同一核查范围。扣证包括扣押劳动者居民身份证或其他证件。
收押金仅指向劳动者收取。三项均由外部核定，未查明保留未定。 -/
@[legal_model] structure Facts where
  agency : FactStatus
  documents : FactStatus
  deposit : FactStatus

@[legal_source] def art41item4 : LawSource.SourceText where
  provision := .fromFamily EqualRecruitment.family .v2015 41 "1.4"
  quotation := "（四）扣押劳动者的居民身份证和其他证件，或者向劳动者收取押金；"

@[legal_source] def art41opening : LawSource.SourceText where
  provision := .fromFamily EqualRecruitment.family .v2015 41 "1"
  quotation := "职业中介机构不得有下列行为：\n（一）提供虚假就业信息；\n（二）为无合法证照的用人单位提供职业中介服务；\n（三）伪造、涂改、转让职业中介许可证；\n（四）扣押劳动者的居民身份证和其他证件，或者向劳动者收取押金；\n（五）其他违反法律、法规规定的行为。"

@[legal_model] def prohibited (f : Facts) : FactStatus :=
  f.agency.and (f.documents.or f.deposit)

@[legal_model] def prohibition : LegalModel (Facts → FactStatus) :=
  ⟨{ source := art41item4
     supporting := [⟨art41opening, .relatedProvision, "第41条首句限定禁止行为的主体。"⟩]
     methods := [.literal]
     conclusion := "第（四）项以或者连接，职业中介机构有其中任一行为即触发禁止。"
     scopeNote := "只判断本项，未触发不表示其他行为合法。"
     externalFacts := ["职业中介机构身份、扣证事实与所收款项的押金性质。"] },
   prohibited⟩

theorem prohibited_iff (f : Facts) :
    prohibited f = .established ↔ f.agency = .established ∧
      (f.documents = .established ∨ f.deposit = .established) := by
  rw [prohibited, FactStatus.and_eq_established_iff]
  cases f.documents <;> cases f.deposit <;> simp [FactStatus.or]

/-- 在主体成立且没有已确认行为时，行为缺证不能当作已排除。 -/
theorem unresolved_conduct (d p : FactStatus) :
    prohibited ⟨.established, d, p⟩ = .undetermined ↔
      d ≠ .established ∧ p ≠ .established ∧ (d = .undetermined ∨ p = .undetermined) := by
  cases d <;> cases p <;> decide

@[legal_source] def art66p1 : LawSource.SourceText where
  provision := .fromFamily EqualRecruitment.family .v2015 66 "1"
  quotation := "违反本法规定，职业中介机构扣押劳动者居民身份证等证件的，由劳动行政部门责令限期退还劳动者，并依照有关法律规定给予处罚。"

/-- 第1款的限期退证及处罚转致共同触发，不由此款计算罚款。 -/
@[legal_model] def documentOrder (f : Facts) : FactStatus := f.agency.and f.documents

@[legal_model] def documentRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := art66p1
     supporting := [⟨art41item4, .relatedProvision, "扣证禁令。"⟩]
     methods := [.literal, .systematic]
     conclusion := "职业中介机构扣证，劳动行政部门责令限期退还劳动者，处罚须另查有关法律。"
     scopeNote := "不推定退还天数，不移用第2款的罚款标准。"
     externalFacts := ["主体及扣押劳动者证件的认定。"] },
   documentOrder⟩

@[legal_source] def art66p2 : LawSource.SourceText where
  provision := .fromFamily EqualRecruitment.family .v2015 66 "2"
  quotation := "违反本法规定，职业中介机构向劳动者收取押金的，由劳动行政部门责令限期退还劳动者，并以每人五百元以上二千元以下的标准处以罚款。"

/-- 第2款的限期退押金及罚款共同触发。人数未查清不妨碍判断触发条件。 -/
@[legal_model] def depositOrder (f : Facts) : FactStatus := f.agency.and f.deposit

@[legal_model] def depositRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := art66p2
     supporting := [⟨art41item4, .relatedProvision, "向劳动者收押金的禁令。"⟩]
     methods := [.literal, .systematic]
     conclusion := "职业中介机构向劳动者收押金，劳动行政部门责令限期退还劳动者并处罚款。"
     scopeNote := "不要求同时扣证，不以逾期未退为罚款前提。"
     externalFacts := ["主体及向劳动者收取押金的认定。"] },
   depositOrder⟩

/-- 三值情形均不丢失分支，两款可同时触发。 -/
theorem prohibition_split (f : Facts) :
    prohibited f = (documentOrder f).or (depositOrder f) := by
  obtain ⟨a, d, p⟩ := f
  cases a <;> cases d <;> cases p <;> decide

/-- 单独扣证和单独收押金分别触发对应款，另一行为未定也不阻断。 -/
theorem orders_when_agency (d p : FactStatus) :
    documentOrder ⟨.established, d, p⟩ = d ∧ depositOrder ⟨.established, d, p⟩ = p := by
  cases d <;> cases p <;> decide

theorem both_orders_iff (f : Facts) :
    documentOrder f = .established ∧ depositOrder f = .established ↔
      f.agency = .established ∧ f.documents = .established ∧ f.deposit = .established := by
  simp only [documentOrder, depositOrder, FactStatus.and_eq_established_iff]
  grind

/-- 核对拟处罚款明细，每人一项，单位分。总额落入算术范围仍须逐人核对。
人数为同案已核定的押金涉及人数，未知、零人或明细长度不符均不签认。 -/
@[legal_model] def checkFine (f : Facts) (people : Option Nat) (items : List Nat) : Option Nat :=
  if depositOrder f = .established ∧ people = some items.length ∧
      items ≠ [] ∧ items.all (fun x => decide (50000 ≤ x ∧ x ≤ 200000)) then
    some items.sum
  else none

@[legal_model] def fineRule : LegalModel (Facts → Option Nat → List Nat → Option Nat) :=
  ⟨{ source := art66p2
     methods := [.literal]
     conclusion := "每人五百元至二千元，两端均含。逐人核对后求和。"
     scopeNote := "只验通常幅度。明细是复算工具，不要求文书逐人列示。未签认不表示免罚。"
     assumptions := ["每名涉及押金的劳动者对应一项，按整数分复算，不按收款笔数计。"]
     externalFacts := ["第2款事实、核定人数和明细与人员的一一对应关系。"] },
   checkFine⟩

theorem fine_iff (f : Facts) (n : Option Nat) (xs : List Nat) (total : Nat) :
    checkFine f n xs = some total ↔
      f.agency = .established ∧ f.deposit = .established ∧ n = some xs.length ∧
      xs ≠ [] ∧ (∀ x ∈ xs, 50000 ≤ x ∧ x ≤ 200000) ∧ xs.sum = total := by
  simp [checkFine, depositOrder, FactStatus.and_eq_established_iff, and_assoc]

theorem rejected_iff (f : Facts) (n : Option Nat) (xs : List Nat) :
    checkFine f n xs = none ↔
      depositOrder f ≠ .established ∨ n ≠ some xs.length ∨ xs = [] ∨
      ∃ x ∈ xs, x < 50000 ∨ 200000 < x := by
  have distribute (a b : Prop) : (a → b) ↔ ¬a ∨ b := by grind
  simp [checkFine, distribute]

theorem total_bounds (f : Facts) (n total : Nat) (xs : List Nat)
    (h : checkFine f (some n) xs = some total) :
    0 < n ∧ 50000 * n ≤ total ∧ total ≤ 200000 * n := by
  obtain ⟨_, _, hn, ne, hall, rfl⟩ := (fine_iff ..).mp h
  cases hn
  refine ⟨List.length_pos_iff.mpr ne, ?_⟩
  clear h ne
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hall
    have := ih hall.2
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega

/-- 只要收押金的事实已定，是否扣证不改变单人罚款的两个端点。 -/
theorem single_fine_iff (d : FactStatus) (x : Nat) :
    checkFine ⟨.established, d, .established⟩ (some 1) [x] = some x ↔
      50000 ≤ x ∧ x ≤ 200000 := by
  simp [fine_iff]

/-- 单人明细与共享的强制罚款区间完全等价（共享接口的界值以元给出）。 -/
example (d : FactStatus) (x : Nat) :
    checkFine ⟨.established, d, .established⟩ (some 1) [x] = some x ↔
      FixedFine.accepts (.band false 500 2000) x = true := by
  rw [single_fine_iff, FixedFine.accepts_band]
  simp

example : checkFine ⟨.established, .negated, .established⟩ none [50000] = none ∧
    checkFine ⟨.established, .negated, .established⟩ (some 0) [] = none ∧
    checkFine ⟨.established, .negated, .established⟩ (some 2) [50000] = none ∧
    checkFine ⟨.undetermined, .negated, .established⟩ (some 1) [50000] = none ∧
    prohibited ⟨.negated, .established, .established⟩ = .negated := by decide

/-- 同一总额 1000 元，不能用平均值掩盖一人的下限差一分。 -/
example : checkFine ⟨.established, .negated, .established⟩ (some 2) [50000, 50000] = some 100000 ∧
    checkFine ⟨.established, .negated, .established⟩ (some 2) [49999, 50001] = none := by decide

example : checkFine ⟨.established, .established, .established⟩ (some 1) [200000] = some 200000 ∧
    checkFine ⟨.established, .established, .established⟩ (some 1) [200001] = none ∧
    checkFine ⟨.established, .established, .negated⟩ (some 1) [50000] = none := by decide

/-! ## 逐条原文—规则机器核验投影（第 41、66 条） -/

/-- 第 41、66 条规范分句与禁止行为列举项。 -/
@[legal_model, legal_non_action] inductive AgencyLiabilityClause where
  | art41Stem
  | art41Item1FalseInfo
  | art41Item2UnlicensedEmployer
  | art41Item3ForgeLicense
  | art41Item4DocumentsOrDeposit
  | art41Item5OtherIllegal
  | art66Para1DocumentPenalty
  | art66Para2DepositPenalty
  deriving DecidableEq, Repr

@[legal_model] def art41StemModel : LegalModel (List AgencyLiabilityClause) :=
  (EqualRecruitment.family.source .v2015 41 "1" "职业中介机构不得有下列行为：").literalModel
    "职业中介机构不得有第 41 条列明的五项违法行为。"
    "仅核对第 41 条统领句。"
    [.art41Stem]
@[legal_model] def art41StemMap : LegalModel.EnumerationMapping art41StemModel :=
  art41StemModel.mapSingleExplicit "职业中介机构不得有下列行为" [.art41Stem]
@[norm_projection] def art41StemProjection : LegalModel.EnumerationProjection art41StemModel :=
  art41StemMap.statement .prohibition "职业中介机构"
    (decode := art41StemMap.decodeExact
      "提供虚假就业信息；为无合法证照的用人单位提供职业中介服务；伪造、涂改、转让职业中介许可证；扣押劳动者的居民身份证和其他证件，或者向劳动者收取押金；其他违反法律、法规规定的行为"
      "职业中介机构不得有下列行为")

@[legal_model] def art41ItemsModel : LegalModel (List AgencyLiabilityClause) :=
  art41opening.literalModel
    "第 41 条五项列明职业中介机构禁止实施的行为。"
    "核对第 41 条全部五项全文。"
    [.art41Item1FalseInfo, .art41Item2UnlicensedEmployer, .art41Item3ForgeLicense,
     .art41Item4DocumentsOrDeposit, .art41Item5OtherIllegal]
@[legal_model] def art41ItemsMap : LegalModel.EnumerationMapping art41ItemsModel :=
  art41ItemsModel.mapAtoms [
    ("（一）提供虚假就业信息", .art41Item1FalseInfo),
    ("（二）为无合法证照的用人单位提供职业中介服务", .art41Item2UnlicensedEmployer),
    ("（三）伪造、涂改、转让职业中介许可证", .art41Item3ForgeLicense),
    ("（四）扣押劳动者的居民身份证和其他证件，或者向劳动者收取押金", .art41Item4DocumentsOrDeposit),
    ("（五）其他违反法律、法规规定的行为", .art41Item5OtherIllegal)
  ]

@[legal_model] def art66Para1Model : LegalModel (List AgencyLiabilityClause) :=
  art66p1.literalModel
    "职业中介机构扣押劳动者居民身份证等证件的，责令限期退还并依法处罚。"
    "仅核对第 66 条第 1 款。"
    [.art66Para1DocumentPenalty]
@[legal_model] def art66Para1Map : LegalModel.EnumerationMapping art66Para1Model :=
  art66Para1Model.mapSingleExplicit
    "违反本法规定，职业中介机构扣押劳动者居民身份证等证件的，由劳动行政部门责令限期退还劳动者，并依照有关法律规定给予处罚"
    [.art66Para1DocumentPenalty]
@[norm_projection] def art66Para1Projection : LegalModel.EnumerationProjection art66Para1Model :=
  art66Para1Map.statement .penalty "职业中介机构"
    (decode := art66Para1Map.decodeExact
      "由劳动行政部门责令限期退还劳动者，并依照有关法律规定给予处罚"
      "违反本法规定，职业中介机构扣押劳动者居民身份证等证件的，由劳动行政部门责令限期退还劳动者，并依照有关法律规定给予处罚")
    (prerequisites := ["违反本法规定", "扣押劳动者居民身份证等证件"])
    (proceduralTiming := some "限期")

@[legal_model] def art66Para2Model : LegalModel (List AgencyLiabilityClause) :=
  art66p2.literalModel
    "职业中介机构向劳动者收取押金的，责令限期退还并按每人五百元以上二千元以下罚款。"
    "仅核对第 66 条第 2 款。"
    [.art66Para2DepositPenalty]
@[legal_model] def art66Para2Map : LegalModel.EnumerationMapping art66Para2Model :=
  art66Para2Model.mapSingleExplicit
    "违反本法规定，职业中介机构向劳动者收取押金的，由劳动行政部门责令限期退还劳动者，并以每人五百元以上二千元以下的标准处以罚款"
    [.art66Para2DepositPenalty]
@[norm_projection] def art66Para2Projection : LegalModel.EnumerationProjection art66Para2Model :=
  art66Para2Map.statement .penalty "职业中介机构"
    (decode := art66Para2Map.decodeExact
      "由劳动行政部门责令限期退还劳动者，并以每人五百元以上二千元以下的标准处以罚款"
      "违反本法规定，职业中介机构向劳动者收取押金的，由劳动行政部门责令限期退还劳动者，并以每人五百元以上二千元以下的标准处以罚款")
    (prerequisites := ["违反本法规定", "向劳动者收取押金"])
    (proceduralTiming := some "限期")
    (quantityConstraint := some "每人五百元以上二千元以下")

end CnLaw.Semantics.EmploymentPromotion
