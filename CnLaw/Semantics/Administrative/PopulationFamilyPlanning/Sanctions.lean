import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国人口与计划生育法》第39、40条（2021-08-20第二次修正并施行）

先判断第39条两类禁止行为，再区分第40条两项及其后果，最后核验罚款闭区间。
每次输入针对同一行为。所得与罚款均用整数分，不把没收计入罚款。
官方全文及修正决定 https://www.xinxing.gov.cn/yfxxwsj/gkmlpt/content/1/1937/post_1937759.html
-/

namespace CnLaw.Semantics.Administrative.PopulationFamilyPlanning.Sanctions
open CnLaw CnLaw.Organization

@[legal_source] def art39 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_039", "2021-08-20", 39, "1"⟩
  quotation := "严禁利用超声技术和其他技术手段进行非医学需要的胎儿性别鉴定；严禁非医学需要的选择性别的人工终止妊娠。"

/-- 技术鉴定指以超声或其他技术手段鉴定胎儿性别，终止妊娠须有选择性别要素。
医学需要单独核定，未知不等于没有医学需要。 -/
@[legal_model] def prohibited (technicalIdentification selectiveTermination medicalNeed : FactStatus) :
    FactStatus :=
  (technicalIdentification.or selectiveTermination).and medicalNeed.not

@[legal_model] def prohibitionModel := LegalModel.mk
  { source := art39
    methods := [.literal]
    conclusion := "两类行为各受非医学需要限定，任一成立即可命中禁令。"
    scopeNote := "仅判断本条禁止范围，不推断其他行为合法。"
    externalFacts := ["技术鉴定、选择性别的人工终止妊娠及医学需要分别核定。"] }
  prohibited

theorem prohibited_iff (i t m : FactStatus) :
    prohibited i t m = .established ↔
      (i = .established ∨ t = .established) ∧ m = .negated := by
  cases i <;> cases t <;> cases m <;> decide

@[legal_source] def art40 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_039", "2021-08-20", 40, "1"⟩
  quotation := "违反本法规定，有下列行为之一的，由卫生健康主管部门责令改正，给予警告，没收违法所得；违法所得一万元以上的，处违法所得二倍以上六倍以下的罚款；没有违法所得或者违法所得不足一万元的，处一万元以上三万元以下的罚款；情节严重的，由原发证机关吊销执业证书；构成犯罪的，依法追究刑事责任:\n（一）非法为他人施行计划生育手术的；\n（二）利用超声技术和其他技术手段为他人进行非医学需要的胎儿性别鉴定或者选择性别的人工终止妊娠的。"

/-- 第（一）项的手术须属非法计划生育手术。为他人这一条件也适用于第（二）项。
第二项的技术手段由具体行为事实核定。 -/
@[legal_model] def covered (forOthers illegalSurgery technicalIdentification
    selectiveTermination medicalNeed : FactStatus) : FactStatus :=
  forOthers.and (illegalSurgery.or (prohibited technicalIdentification selectiveTermination medicalNeed))

/-- 已核定无所得填 some 0。未核定金额或未确认适用本条时不输出区间。
适用状态另由 covered 保留，不能从 none 推知行为合法。 -/
@[legal_model] def fineRange (applies : FactStatus) (gain : Option Nat) : Option (Nat × Nat) :=
  match applies, gain with
  | .established, some g =>
    if g < 1000000 then some (1000000, 3000000) else some (2 * g, 6 * g)
  | _, _ => none

/-- 卫健主管部门的改正、警告及没收规则，另列原发证机关吊证及刑责分支。
没收实际数额取决于有无所得，不据此推定存在所得。 -/
@[legal_model] structure Consequences where
  correctionWarningConfiscation : FactStatus
  fine : Option (Nat × Nat)
  revocation : FactStatus
  criminalLiability : FactStatus
  deriving DecidableEq

/-- 严重程度与构成犯罪各自核定，均不由违法所得自动推断。 -/
@[legal_model] def assess (forOthers illegalSurgery technicalIdentification selectiveTermination
    medicalNeed serious crime : FactStatus) (gain : Option Nat) : Consequences :=
  let a := covered forOthers illegalSurgery technicalIdentification selectiveTermination medicalNeed
  ⟨a, fineRange a gain, a.and serious, a.and crime⟩

@[legal_model] def sanctionsModel := LegalModel.mk
  { source := art40
    methods := [.literal, .systematic]
    supporting := [⟨art39, .relatedProvision, "同版第39条分别限定两类行为的非医学需要条件。"⟩]
    conclusion := "两项择一，均须为他人。所得满一万元即按二至六倍，未满或无所得按一至三万元。严重与犯罪分别触发吊证与刑责。"
    scopeNote := "仅核验本条法定后果，不决定个案裁量、处罚竞合、证书是否实际存在或具体罪名。"
    assumptions := ["同一行为的金额用整数分，区间含两端。"]
    externalFacts := ["为他人、手术非法性、技术行为及医学需要、违法所得、严重情节及犯罪构成。"] }
  assess

/-- 任一项即足够，不能以第二项医学条件排除独立成立的第一项。 -/
theorem covered_iff (o s i t m : FactStatus) :
    covered o s i t m = .established ↔ o = .established ∧
      (s = .established ∨ ((i = .established ∨ t = .established) ∧ m = .negated)) := by
  have disj (x y : FactStatus) :
      x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp only [covered, FactStatus.and_eq_established_iff, disj, prohibited_iff]

/-- 禁令成立本身不足以推出第40条适用，缺证与已否定有别。 -/
theorem for_others_boundary (s : FactStatus) :
    prohibited .established .negated .negated = .established ∧
    covered .negated s .established .negated .negated = .negated ∧
    covered .undetermined s .established .negated .negated = .undetermined := by
  cases s <;> decide

theorem additional_effects (o s i t m severe crime : FactStatus) (g : Option Nat) :
    ((assess o s i t m severe crime g).revocation = .established ↔
      covered o s i t m = .established ∧ severe = .established) ∧
    ((assess o s i t m severe crime g).criminalLiability = .established ↔
      covered o s i t m = .established ∧ crime = .established) := by
  simp only [assess, FactStatus.and_eq_established_iff, and_self]

theorem no_range_iff (a : FactStatus) (g : Option Nat) :
    fineRange a g = none ↔ a ≠ .established ∨ g = none := by
  cases a <;> cases g <;> simp [fineRange] <;> split <;> simp

/-- 从行为事实到罚款区间，核对适用状态及所得输入未被替换。 -/
theorem assessment_range (o s i t m severe crime : FactStatus) (g : Option Nat) :
    (assess o s i t m severe crime g).correctionWarningConfiscation = covered o s i t m ∧
    (assess o s i t m severe crime g).fine =
      (if o = .established ∧ (s = .established ∨
          ((i = .established ∨ t = .established) ∧ m = .negated))
       then fineRange .established g else none) := by
  simp only [assess, ← covered_iff]
  cases covered o s i t m <;> simp [fineRange]

/-- 对任意所得和拟处罚款，逐档核对上下限，含零所得。 -/
theorem fine_permitted_iff (g amount : Nat) :
    (∃ lo hi, fineRange .established (some g) = some (lo, hi) ∧ lo ≤ amount ∧ amount ≤ hi) ↔
    (g < 1000000 ∧ 1000000 ≤ amount ∧ amount ≤ 3000000) ∨
    (1000000 ≤ g ∧ 2 * g ≤ amount ∧ amount ≤ 6 * g) := by
  simp only [fineRange]
  split <;> constructor
  all_goals first | (rintro ⟨l, u, h, hl, hu⟩; simp at h; omega) | (intro h; exact ⟨_, _, rfl, by omega⟩)

/-- 两端点单调，但门槛上跳，不能据此断言每个案件的裁量结果递增。 -/
theorem endpoints_monotone (g h l u l' u' : Nat) (le : g ≤ h)
    (first : fineRange .established (some g) = some (l, u))
    (second : fineRange .established (some h) = some (l', u')) :
    l ≤ l' ∧ u ≤ u' ∧ l ≤ u := by
  simp only [fineRange] at first second
  split at first <;> split at second <;> simp at first second <;> omega

/-- 增加一分跨档时上下限分别跳升一万、三万元，两档仍有交集。 -/
theorem threshold_jump :
    fineRange .established (some 999999) = some (1000000, 3000000) ∧
    fineRange .established (some 1000000) = some (2000000, 6000000) ∧
    fineRange .established (some 1000001) = some (2000002, 6000006) := by decide

example : fineRange .established (some 0) = some (1000000, 3000000) ∧
    fineRange .established (some 1) = some (1000000, 3000000) ∧
    fineRange .established none = none := by decide

example : assess .established .negated .negated .established .negated .established .negated
    (some 1000000) = ⟨.established, some (2000000, 6000000), .established, .negated⟩ ∧
    covered .established .negated .negated .established .established = .negated ∧
    covered .established .negated .negated .established .undetermined = .undetermined ∧
    covered .established .established .negated .negated .established = .established := by decide

/-! ## 法条原文规范抽取对照投影（第 39、40 条） -/

@[legal_model, legal_non_action] inductive SanctionsNormClause where
  | art39Prohibition | art40PenaltyIntro
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Art40ViolationItem where
  | illegalSurgeryForOthers
  | sexSelectionForOthers
  deriving DecidableEq, Repr

@[legal_model] def art39ProhibitionScope : LegalModel (List SanctionsNormClause) :=
  LegalModel.literal art39
    "严禁非医学需要的胎儿性别鉴定及选择性别的人工终止妊娠。"
    "限第39条第1款。" [.art39Prohibition]
@[legal_model] def art39ProhibitionMapping :=
  art39ProhibitionScope.mapSingleExplicit
    "严禁利用超声技术和其他技术手段进行非医学需要的胎儿性别鉴定；严禁非医学需要的选择性别的人工终止妊娠。"
    [.art39Prohibition]
@[norm_projection] def art39ProhibitionProjection :=
  art39ProhibitionMapping.statement .prohibition "任何单位和个人"
    (decode := art39ProhibitionMapping.decodeExact
      "利用超声技术和其他技术手段进行非医学需要的胎儿性别鉴定；非医学需要的选择性别的人工终止妊娠"
      "严禁利用超声技术和其他技术手段进行非医学需要的胎儿性别鉴定；严禁非医学需要的选择性别的人工终止妊娠。")

@[legal_model] def art40PenaltyIntroScope : LegalModel (List SanctionsNormClause) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 40 "1"
      "违反本法规定，有下列行为之一的，由卫生健康主管部门责令改正，给予警告，没收违法所得；违法所得一万元以上的，处违法所得二倍以上六倍以下的罚款；没有违法所得或者违法所得不足一万元的，处一万元以上三万元以下的罚款；情节严重的，由原发证机关吊销执业证书；构成犯罪的，依法追究刑事责任:")
    "第40条列举两项违法行为的行政处罚与刑事责任统领罚则。"
    "上游规范抽取记录仅截录冒号前统领句，第（一）（二）项由 art40ItemsMapping 完整映射。"
    [.art40PenaltyIntro]
@[legal_model] def art40PenaltyIntroMapping :=
  art40PenaltyIntroScope.mapSingleExplicit
    "违反本法规定，有下列行为之一的，由卫生健康主管部门责令改正，给予警告，没收违法所得；违法所得一万元以上的，处违法所得二倍以上六倍以下的罚款；没有违法所得或者违法所得不足一万元的，处一万元以上三万元以下的罚款；情节严重的，由原发证机关吊销执业证书；构成犯罪的，依法追究刑事责任:"
    [.art40PenaltyIntro]
@[norm_projection] def art40PenaltyIntroProjection :=
  art40PenaltyIntroMapping.statement .penalty "违反本法规定的行为人"
    (decode := art40PenaltyIntroMapping.decodeExact
      "由卫生健康主管部门责令改正，给予警告，没收违法所得；并处罚款；情节严重的吊销执业证书；构成犯罪的追究刑事责任"
      "违反本法规定，有下列行为之一的，由卫生健康主管部门责令改正，给予警告，没收违法所得；违法所得一万元以上的，处违法所得二倍以上六倍以下的罚款；没有违法所得或者违法所得不足一万元的，处一万元以上三万元以下的罚款；情节严重的，由原发证机关吊销执业证书；构成犯罪的，依法追究刑事责任:")
    (prerequisites := ["非法为他人施行计划生育手术",
      "利用超声技术和其他技术手段为他人进行非医学需要的胎儿性别鉴定或者选择性别的人工终止妊娠"])
    (quantityConstraint := some "违法所得一万元以上的，处违法所得二倍以上六倍以下的罚款；没有违法所得或者违法所得不足一万元的，处一万元以上三万元以下的罚款")

@[legal_model] def art40ItemsScope : LegalModel (List Art40ViolationItem) :=
  LegalModel.literal art40
    "完整映射第40条第（一）（二）项所列两类违法行为原文。"
    "弥补上游抽取记录在冒号处截断导致两项分目未进入单条引文的范围。"
    [.illegalSurgeryForOthers, .sexSelectionForOthers]
@[legal_model] def art40ItemsMapping :=
  art40ItemsScope.mapAtoms
    [("（一）非法为他人施行计划生育手术的；", .illegalSurgeryForOthers),
     ("（二）利用超声技术和其他技术手段为他人进行非医学需要的胎儿性别鉴定或者选择性别的人工终止妊娠的。", .sexSelectionForOthers)]

end CnLaw.Semantics.Administrative.PopulationFamilyPlanning.Sanctions
