import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 就业促进法 · 招用限制、劳动合同与就业歧视诉权

cn_06_019，2008-01-01 起施行，使用 2015-04-24 修正施行文本。
https://www.jyg.gov.cn/rsj/zwxxgk/zc/gjfg/jycy/art/2022/art_e4fecc8f78e7429ab0c267e397024588.html
第27、29、31条分别认定特定违反。第62条仅核验这些路径下劳动者的起诉依据。
同一劳动者、同一被诉主体，逐行为配对违反与就业歧视认定。
-/
namespace CnLaw.Semantics.EqualRecruitment
open CnLaw CnLaw.Organization

inductive Revision where | v2015 deriving DecidableEq
@[legal_auxiliary "全国目录固定正文及本次修正版的施行起点，个案适用另查"]
def edition : Edition.Version :=
  ⟨"cn_06_019", "lexifina/china-law@8cfb75cf/法律/就业促进法",
   "7b2f4f545ba57d34c2f1f3d1909535993141054abebabe78c5093717ddf01251", 20150424, none⟩

@[legal_edition_family] def family : Edition.Family Revision :=
  let r : Edition.Reference := ⟨edition.instrument, "2015-04-24"⟩
  ⟨r.instrument, [(.v2015, ⟨r, "中华人民共和国就业促进法"⟩)], by decide, by decide,
   by decide, by decide, [(.v2015, ⟨r, edition⟩)]⟩

@[legal_auxiliary "三值逻辑中的析取成立条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑中的否定成立条件"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

/-! ## 第27条 · 招用阶段的例外不移入劳动合同 -/

@[legal_source] def art27p2 : LawSource.SourceText where
  provision := .fromFamily family .v2015 27 "2"
  quotation := "用人单位招用人员，除国家规定的不适合妇女的工种或者岗位外，不得以性别为由拒绝录用妇女或者提高对妇女的录用标准。"

/-- 首项为女性应聘者身份，用人单位招用事实另查。例外须有国家规定。
拒录和提高标准分别核实性别原因。 -/
@[legal_model] structure Selection where
  womanApplicant : FactStatus
  nationallyExcludedJob : FactStatus
  refusedForSex : FactStatus
  higherStandardForSex : FactStatus

@[legal_model] structure HiringBreaches where
  refusal : FactStatus
  higherStandard : FactStatus
  deriving DecidableEq

@[legal_model] def hiring : LegalModel (FactStatus → Selection → HiringBreaches) :=
  ⟨{ source := art27p2
     methods := [.literal]
     conclusion := "以性别为由拒录和提高对妇女的录用标准分别受禁止，国家规定不适合妇女的工种或岗位除外。"
     scopeNote := "仅限用人单位招用人员。只排除本款路径，不由例外推定其他差别待遇合法。"
     externalFacts := ["招用主体和应聘者身份、工种或岗位例外的国家依据、拒录及其理由、提高标准及其理由。"] },
   fun employer s =>
     let applies := employer.and (s.womanApplicant.and s.nationallyExcludedJob.not)
     ⟨applies.and s.refusedForSex, applies.and s.higherStandardForSex⟩⟩

theorem hiring_iff (employer : FactStatus) (s : Selection) :
    let b := hiring.expected employer s
    (b.refusal = .established ↔
      employer = .established ∧ s.womanApplicant = .established ∧
      s.nationallyExcludedJob = .negated ∧
      s.refusedForSex = .established) ∧
    (b.higherStandard = .established ↔
      employer = .established ∧ s.womanApplicant = .established ∧
      s.nationallyExcludedJob = .negated ∧
      s.higherStandardForSex = .established) := by
  simp [hiring, FactStatus.and_eq_established_iff, negative, and_assoc]

/-- 已确认提高标准的性别原因，是否拒录不影响这一路径。 -/
theorem raised_only (except refused : FactStatus) :
    (hiring.expected .established ⟨.established, except, refused, .established⟩).higherStandard =
      except.not := by cases except <;> rfl

@[legal_source] def art27p3 : LawSource.SourceText where
  provision := .fromFamily family .v2015 27 "3"
  quotation := "用人单位录用女职工，不得在劳动合同中规定限制女职工结婚、生育的内容。"

@[legal_model] structure Contract where
  womanHired : FactStatus
  marriageLimited : FactStatus
  childbirthLimited : FactStatus

@[legal_model] structure TermBreaches where
  marriage : FactStatus
  childbirth : FactStatus
  deriving DecidableEq

@[legal_model] def terms : LegalModel (Contract → TermBreaches) :=
  ⟨{ source := art27p3
     methods := [.literal]
     conclusion := "用人单位录用女职工，在劳动合同中限制结婚或生育分别违反本款。"
     scopeNote := "限劳动合同约定，不查口头表态、招用条件和合同效力。"
     externalFacts := ["用人单位已录用女职工、劳动合同中限制结婚与限制生育的内容。"] },
   fun c => ⟨c.womanHired.and c.marriageLimited, c.womanHired.and c.childbirthLimited⟩⟩

theorem terms_iff (c : Contract) :
    let b := terms.expected c
    (b.marriage = .established ↔
      c.womanHired = .established ∧ c.marriageLimited = .established) ∧
    (b.childbirth = .established ↔
      c.womanHired = .established ∧ c.childbirthLimited = .established) := by
  simp [terms, FactStatus.and_eq_established_iff]

theorem job_exception_limited (employer : FactStatus) (s : Selection) (m b : FactStatus)
    (h : s.nationallyExcludedJob = .established) :
    hiring.expected employer s = ⟨.negated, .negated⟩ ∧
    terms.expected ⟨.established, m, b⟩ = ⟨m, b⟩ := by
  constructor
  · cases employer <;> cases hr : s.womanApplicant <;>
      simp [hiring, hr, h, FactStatus.not, FactStatus.and]
  · cases m <;> cases b <;> rfl

/-! ## 另两类禁止的适用范围 -/

@[legal_source] def art29p3 : LawSource.SourceText where
  provision := .fromFamily family .v2015 29 "3"
  quotation := "用人单位招用人员，不得歧视残疾人。"

@[legal_model] def disability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art29p3
     methods := [.literal]
     conclusion := "用人单位招用人员时不得歧视残疾人，残疾人身份本身不能证明存在歧视行为。"
     scopeNote := "仅本款禁止，不处理政府统筹安排或其他法律规定的义务。"
     externalFacts := ["用人单位招用人员、劳动者残疾人身份、针对其残疾的歧视行为。"] },
   fun recruiting disabled conduct => recruiting.and (disabled.and conduct)⟩

theorem disability_iff (r d c : FactStatus) :
    disability.expected r d c = .established ↔
      r = .established ∧ d = .established ∧ c = .established := by
  simp [disability, FactStatus.and_eq_established_iff]

@[legal_source] def art31p1 : LawSource.SourceText where
  provision := .fromFamily family .v2015 31 "1"
  quotation := "农村劳动者进城就业享有与城镇劳动者平等的劳动权利，不得对农村劳动者进城就业设置歧视性限制。"

@[legal_model] def rural : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art31p1
     methods := [.literal]
     conclusion := "农村劳动者进城就业受到歧视性限制时命中本条，不额外限定为用人单位招用环节。"
     scopeNote := "仅本条后句，不推定一切就业条件均属歧视性限制。"
     externalFacts := ["农村劳动者身份、进城就业事实、被诉主体设置的限制及歧视性质。"] },
   fun worker urbanEmployment barrier => worker.and (urbanEmployment.and barrier)⟩

theorem rural_iff (w u b : FactStatus) :
    rural.expected w u b = .established ↔
      w = .established ∧ u = .established ∧ b = .established := by
  simp [rural, FactStatus.and_eq_established_iff]

theorem distinct_scopes (d c b : FactStatus) :
    disability.expected .negated d c = .negated ∧
    rural.expected .established .established b = b := by
  cases b <;> exact ⟨rfl, rfl⟩

/-! ## 第62条 · 每项违反与同一行为的就业歧视认定配对 -/

@[legal_source] def art62p1 : LawSource.SourceText where
  provision := .fromFamily family .v2015 62 "1"
  quotation := "违反本法规定，实施就业歧视的，劳动者可以向人民法院提起诉讼。"

@[legal_source] def art3p2 : LawSource.SourceText where
  provision := .fromFamily family .v2015 3 "2"
  quotation := "劳动者就业，不因民族、种族、性别、宗教信仰等不同而受歧视。"

/-- 后两项是在相应限制存在的前提下对该限制就业歧视性质的评价，不能跨条款挪用。
第29条第3款、第31条输入的歧视行为和歧视性限制本身已包含该认定。 -/
@[legal_model] structure Dispute where
  workerClaimant : FactStatus
  selection : Selection
  contract : Contract
  employerRecruiting : FactStatus
  disabled : FactStatus
  disabilityDiscrimination : FactStatus
  ruralWorker : FactStatus
  urbanEmployment : FactStatus
  discriminatoryRestriction : FactStatus
  marriageDiscriminatory : FactStatus
  childbirthDiscriminatory : FactStatus

@[legal_model] def courtBasis : LegalModel (Dispute → FactStatus) :=
  ⟨{ source := art62p1
     supporting := [⟨art3p2, .relatedProvision, "劳动者就业不得因性别不同而受歧视。"⟩,
       ⟨art27p2, .relatedProvision, "性别拒录和提高录用标准。"⟩,
       ⟨art27p3, .relatedProvision, "劳动合同限制结婚或生育。"⟩,
       ⟨art29p3, .relatedProvision, "招用时歧视残疾人。"⟩,
       ⟨art31p1, .relatedProvision, "进城就业的歧视性限制。"⟩]
     methods := [.literal, .systematic]
     conclusion := "就同一行为确认违反本法并构成就业歧视后，劳动者可以向人民法院起诉。任一路径成立即可。"
     scopeNote := "只判断依这几项违反主张第62条的依据，不穷尽本法路径，不推定法院受理、胜诉或赔偿。"
     assumptions := ["结合第3条第2款，将已违反第27条第2款的性别差别待遇按就业歧视处理。",
       "第29条、第31条行为按就业歧视口径评价。第27条第3款各限制的歧视性质逐项输入。"]
     externalFacts := ["同一劳动者与被诉主体、相应争议行为的事实及就业歧视认定。各项事实须相互一致。"] },
   fun x =>
     let h := hiring.expected x.employerRecruiting x.selection
     let t := terms.expected x.contract
     let selection := h.refusal.or h.higherStandard
     let contract := (t.marriage.and x.marriageDiscriminatory).or
       (t.childbirth.and x.childbirthDiscriminatory)
     let d := disability.expected x.employerRecruiting x.disabled x.disabilityDiscrimination
     let r := rural.expected x.ruralWorker x.urbanEmployment x.discriminatoryRestriction
     x.workerClaimant.and ((selection.or contract).or (d.or r))⟩

theorem court_iff (x : Dispute) :
    let h := hiring.expected x.employerRecruiting x.selection
    let t := terms.expected x.contract
    courtBasis.expected x = .established ↔ x.workerClaimant = .established ∧
      (h.refusal = .established ∨
       h.higherStandard = .established ∨
       (t.marriage = .established ∧ x.marriageDiscriminatory = .established) ∨
       (t.childbirth = .established ∧ x.childbirthDiscriminatory = .established) ∨
       disability.expected x.employerRecruiting x.disabled x.disabilityDiscrimination =
         .established ∨
       rural.expected x.ruralWorker x.urbanEmployment x.discriminatoryRestriction =
         .established) := by
  simp only [courtBasis, FactStatus.and_eq_established_iff, either, or_assoc]

/-- 应聘中仅提高标准，无须等到拒录。其他控诉尚未查清，不妨碍本条依据。 -/
theorem raised_suffices (x : Dispute) (w : x.workerClaimant = .established)
    (e : x.employerRecruiting = .established) (a : x.selection.womanApplicant = .established)
    (j : x.selection.nationallyExcludedJob = .negated)
    (r : x.selection.higherStandardForSex = .established) :
    courtBasis.expected x = .established := by
  exact (court_iff x).mpr ⟨w, .inr (.inl ((hiring_iff _ _).2.mpr ⟨e, a, j, r⟩))⟩

/-- 即使其他争点未明，确认农村劳动者进城就业受到歧视性限制即可独立支持起诉。 -/
theorem rural_suffices (x : Dispute) (w : x.workerClaimant = .established)
    (r : x.ruralWorker = .established) (u : x.urbanEmployment = .established)
    (b : x.discriminatoryRestriction = .established) :
    courtBasis.expected x = .established := by
  apply (court_iff x).mpr
  simp [w, rural_iff, r, u, b]

open FactStatus in
/-- 已录用，合同限制结婚，未限制生育，无其他路径。将另一条款按歧视评价
不能替代对结婚限制的评价，后者待查时仍未定。 -/
theorem contract_only (m b : FactStatus) :
    let x : Dispute := ⟨established, ⟨established, negated, negated, negated⟩,
      ⟨established, established, negated⟩, established, negated, negated, negated, negated,
      negated, m, b⟩
    courtBasis.expected x = m := by
  cases m <;> cases b <;> decide

open FactStatus in
example :
    let x : Dispute := ⟨established, ⟨established, undetermined, negated, established⟩,
      ⟨negated, negated, negated⟩, established, established, undetermined, negated, negated,
      negated, negated, negated⟩
    courtBasis.expected x = undetermined ∧
    courtBasis.expected { x with disabilityDiscrimination := established } = established ∧
    courtBasis.expected { x with
      selection := { x.selection with nationallyExcludedJob := negated } } = established ∧
    courtBasis.expected { x with
      selection := { x.selection with nationallyExcludedJob := established }
      disabilityDiscrimination := negated } = negated := by decide

/-! ## 逐条原文—规则机器核验投影（第 27、29、31、62 条） -/

/-- 第 27、29、31、62 条规范分句。 -/
@[legal_model, legal_non_action] inductive EqualRecruitmentClause where
  | art27Para1WomenEqualRight
  | art27Para2NoSexHiringBan
  | art27Para3NoMarriageBirthClause
  | art29Para1DisabledRight
  | art29Para2GovtPlanning
  | art29Para3NoDisabledDiscrim
  | art31RuralEqualRight
  | art31NoRuralDiscrimBarrier
  | art62LawsuitRight
  deriving DecidableEq, Repr

@[legal_model] def art27Para1Model : LegalModel (List EqualRecruitmentClause) :=
  (family.source .v2015 27 "1" "国家保障妇女享有与男子平等的劳动权利。").literalModel
    "国家保障妇女享有与男子平等的劳动权利。"
    "仅核对第 27 条第 1 款。"
    [.art27Para1WomenEqualRight]
@[legal_model] def art27Para1Map : LegalModel.EnumerationMapping art27Para1Model :=
  art27Para1Model.mapSingleExplicit "国家保障妇女享有与男子平等的劳动权利" [.art27Para1WomenEqualRight]
@[norm_projection] def art27Para1Projection : LegalModel.EnumerationProjection art27Para1Model :=
  art27Para1Map.statement .duty "国家"
    (decode := art27Para1Map.decodeExact
      "保障妇女享有与男子平等的劳动权利"
      "国家保障妇女享有与男子平等的劳动权利")

@[legal_model] def art27Para2Model : LegalModel (List EqualRecruitmentClause) :=
  art27p2.literalModel
    "用人单位招用人员除法定例外不得以性别为由拒录妇女或提高录用标准。"
    "仅核对第 27 条第 2 款。"
    [.art27Para2NoSexHiringBan]
@[legal_model] def art27Para2Map : LegalModel.EnumerationMapping art27Para2Model :=
  art27Para2Model.mapSingleExplicit
    "用人单位招用人员，除国家规定的不适合妇女的工种或者岗位外，不得以性别为由拒绝录用妇女或者提高对妇女的录用标准"
    [.art27Para2NoSexHiringBan]
@[norm_projection] def art27Para2Projection : LegalModel.EnumerationProjection art27Para2Model :=
  art27Para2Map.statement .prohibition "用人单位"
    (decode := art27Para2Map.decodeExact
      "以性别为由拒绝录用妇女或者提高对妇女的录用标准"
      "用人单位招用人员，除国家规定的不适合妇女的工种或者岗位外，不得以性别为由拒绝录用妇女或者提高对妇女的录用标准")
    (prerequisites := ["招用人员"])
    (exceptions := ["国家规定的不适合妇女的工种或者岗位"])

@[legal_model] def art27Para3Model : LegalModel (List EqualRecruitmentClause) :=
  art27p3.literalModel
    "用人单位录用女职工不得在劳动合同中规定限制结婚、生育的内容。"
    "仅核对第 27 条第 3 款。"
    [.art27Para3NoMarriageBirthClause]
@[legal_model] def art27Para3Map : LegalModel.EnumerationMapping art27Para3Model :=
  art27Para3Model.mapSingleExplicit "用人单位录用女职工，不得在劳动合同中规定限制女职工结婚、生育的内容" [.art27Para3NoMarriageBirthClause]
@[norm_projection] def art27Para3Projection : LegalModel.EnumerationProjection art27Para3Model :=
  art27Para3Map.statement .prohibition "用人单位"
    (decode := art27Para3Map.decodeExact
      "在劳动合同中规定限制女职工结婚、生育的内容"
      "用人单位录用女职工，不得在劳动合同中规定限制女职工结婚、生育的内容")
    (prerequisites := ["录用女职工"])

@[legal_model] def art29Para1Model : LegalModel (List EqualRecruitmentClause) :=
  (family.source .v2015 29 "1" "国家保障残疾人的劳动权利。").literalModel
    "国家保障残疾人的劳动权利。"
    "仅核对第 29 条第 1 款。"
    [.art29Para1DisabledRight]
@[legal_model] def art29Para1Map : LegalModel.EnumerationMapping art29Para1Model :=
  art29Para1Model.mapSingleExplicit "国家保障残疾人的劳动权利" [.art29Para1DisabledRight]
@[norm_projection] def art29Para1Projection : LegalModel.EnumerationProjection art29Para1Model :=
  art29Para1Map.statement .duty "国家"
    (decode := art29Para1Map.decodeExact "保障残疾人的劳动权利" "国家保障残疾人的劳动权利")

@[legal_model] def art29Para2Model : LegalModel (List EqualRecruitmentClause) :=
  (family.source .v2015 29 "2" "各级人民政府应当对残疾人就业统筹规划，为残疾人创造就业条件。").literalModel
    "各级人民政府须对残疾人就业统筹规划并创造就业条件。"
    "仅核对第 29 条第 2 款。"
    [.art29Para2GovtPlanning]
@[legal_model] def art29Para2Map : LegalModel.EnumerationMapping art29Para2Model :=
  art29Para2Model.mapSingleExplicit "各级人民政府应当对残疾人就业统筹规划，为残疾人创造就业条件" [.art29Para2GovtPlanning]
@[norm_projection] def art29Para2Projection : LegalModel.EnumerationProjection art29Para2Model :=
  art29Para2Map.statement .duty "各级人民政府"
    (decode := art29Para2Map.decodeExact
      "对残疾人就业统筹规划，为残疾人创造就业条件"
      "各级人民政府应当对残疾人就业统筹规划，为残疾人创造就业条件")

@[legal_model] def art29Para3Model : LegalModel (List EqualRecruitmentClause) :=
  art29p3.literalModel
    "用人单位招用人员不得歧视残疾人。"
    "仅核对第 29 条第 3 款。"
    [.art29Para3NoDisabledDiscrim]
@[legal_model] def art29Para3Map : LegalModel.EnumerationMapping art29Para3Model :=
  art29Para3Model.mapSingleExplicit "用人单位招用人员，不得歧视残疾人" [.art29Para3NoDisabledDiscrim]
@[norm_projection] def art29Para3Projection : LegalModel.EnumerationProjection art29Para3Model :=
  art29Para3Map.statement .prohibition "用人单位"
    (decode := art29Para3Map.decodeExact "歧视残疾人" "用人单位招用人员，不得歧视残疾人")
    (prerequisites := ["招用人员"])

@[legal_model] def art31RightModel : LegalModel (List EqualRecruitmentClause) :=
  (family.source .v2015 31 "1" "农村劳动者进城就业享有与城镇劳动者平等的劳动权利").literalModel
    "农村劳动者进城就业享有与城镇劳动者平等的劳动权利。"
    "仅核对第 31 条前半句。"
    [.art31RuralEqualRight]
@[legal_model] def art31RightMap : LegalModel.EnumerationMapping art31RightModel :=
  art31RightModel.mapSingleExplicit "农村劳动者进城就业享有与城镇劳动者平等的劳动权利" [.art31RuralEqualRight]
@[norm_projection] def art31RightProjection : LegalModel.EnumerationProjection art31RightModel :=
  art31RightMap.statement .right "农村劳动者"
    (decode := art31RightMap.decodeExact
      "进城就业享有与城镇劳动者平等的劳动权利"
      "农村劳动者进城就业享有与城镇劳动者平等的劳动权利")
    (prerequisites := ["进城就业"])

@[legal_model] def art31BanModel : LegalModel (List EqualRecruitmentClause) :=
  (family.source .v2015 31 "1" "不得对农村劳动者进城就业设置歧视性限制。").literalModel
    "不得对农村劳动者进城就业设置歧视性限制。"
    "仅核对第 31 条后半句。"
    [.art31NoRuralDiscrimBarrier]
@[legal_model] def art31BanMap : LegalModel.EnumerationMapping art31BanModel :=
  art31BanModel.mapSingleExplicit "不得对农村劳动者进城就业设置歧视性限制" [.art31NoRuralDiscrimBarrier]
@[norm_projection] def art31BanProjection : LegalModel.EnumerationProjection art31BanModel :=
  art31BanMap.statement .prohibition "任何组织或个人"
    (decode := art31BanMap.decodeExact
      "对农村劳动者进城就业设置歧视性限制"
      "不得对农村劳动者进城就业设置歧视性限制")

@[legal_model] def art62ClauseModel : LegalModel (List EqualRecruitmentClause) :=
  art62p1.literalModel
    "违反本法实施就业歧视的劳动者可以向人民法院提起诉讼。"
    "仅核对第 62 条全文。"
    [.art62LawsuitRight]
@[legal_model] def art62ClauseMap : LegalModel.EnumerationMapping art62ClauseModel :=
  art62ClauseModel.mapSingleExplicit "违反本法规定，实施就业歧视的，劳动者可以向人民法院提起诉讼" [.art62LawsuitRight]
@[norm_projection] def art62ClauseProjection : LegalModel.EnumerationProjection art62ClauseModel :=
  art62ClauseMap.statement .right "劳动者"
    (decode := art62ClauseMap.decodeExact
      "向人民法院提起诉讼"
      "违反本法规定，实施就业歧视的，劳动者可以向人民法院提起诉讼")
    (prerequisites := ["违反本法规定", "实施就业歧视"])

end CnLaw.Semantics.EqualRecruitment
