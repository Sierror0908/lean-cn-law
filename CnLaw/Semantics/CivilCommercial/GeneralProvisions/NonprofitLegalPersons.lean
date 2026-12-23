import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《民法典》第87至95条 · 非营利法人资格、捐助人救济与剩余财产

依据 2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》（corpus/civil_code_general.md）。
区分事业单位、社会团体与捐助法人的资格条件，分别检验机构设置、捐助决定撤销请求、善意关系保护及公益剩余财产的去向。
限本节明文路径。第94条第二款的撤销请求不类推到其他法人，对其他法人能否另循救济不作判断。特别法、决议效力与登记事实由外部核定。
每个输出只回答对应条款中的一个问题。事实尚待查明时用 .undetermined，不能以 .negated 代替。
-/

namespace CnLaw.Semantics.CivilCommercial.NonprofitLegalPersons

open CnLaw CnLaw.Organization

/-- 第87条。以公益或其他非营利目的成立的法人，不向出资人、设立人或会员分配利润时符合本条定义。取得收入本身不等于分配利润，终止时的剩余财产另核。 -/
@[legal_model] structure NonprofitStatusFacts where
  /-- 已经具有法人资格。 -/
  isLegalPerson : FactStatus
  /-- 为公益或其他非营利目的成立。 -/
  nonprofitPurpose : FactStatus
  /-- 将利润分配给出资人。 -/
  profitsToContributors : FactStatus
  /-- 将利润分配给设立人。 -/
  profitsToFounders : FactStatus
  /-- 将利润分配给会员。 -/
  profitsToMembers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art87NonprofitStatus :
    LegalModel (NonprofitStatusFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 87 "1"
       "为公益目的或者其他非营利目的成立，不向出资人、设立人或者会员分配所取得利润的法人，为非营利法人。"
     methods := [.literal]
     conclusion := "以公益或其他非营利目的成立的法人，不向出资人、设立人或会员分配利润时符合本条定义。"
     scopeNote := "取得收入本身不等于分配利润，终止时的剩余财产另核。"
     externalFacts := ["已经具有法人资格", "为公益或其他非营利目的成立", "将利润分配给出资人", "将利润分配给设立人", "将利润分配给会员"] },
   fun f =>
     (f.isLegalPerson.and f.nonprofitPurpose).and ((f.profitsToContributors.or
       f.profitsToFounders).or f.profitsToMembers).not⟩

theorem art87_nonprofit_status_established_iff (f : NonprofitStatusFacts) :
    art87NonprofitStatus.expected f = .established ↔
      (f.isLegalPerson = .established ∧ f.nonprofitPurpose = .established) ∧
      ((f.profitsToContributors = .negated ∧ f.profitsToFounders = .negated) ∧
      f.profitsToMembers = .negated) := by
  unfold art87NonprofitStatus
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
      FactStatus.or_eq_negated_iff]

theorem art87_nonprofit_status_negated_iff (f : NonprofitStatusFacts) :
    art87NonprofitStatus.expected f = .negated ↔
      (f.isLegalPerson = .negated ∨ f.nonprofitPurpose = .negated) ∨
      ((f.profitsToContributors = .established ∨ f.profitsToFounders = .established) ∨
      f.profitsToMembers = .established) := by
  unfold art87NonprofitStatus
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
      FactStatus.or_eq_established_iff]

example :
    art87NonprofitStatus.expected ⟨.established, .established, .negated, .negated, .negated⟩ = .established ∧
    art87NonprofitStatus.expected ⟨.established, .established, .negated, .undetermined, .negated⟩ = .undetermined ∧
    art87NonprofitStatus.expected ⟨.established, .established, .undetermined, .established, .negated⟩ = .negated ∧
    art87NonprofitStatus.expected ⟨.established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art87NonprofitStatus.expected ⟨.established, .established, .negated, .negated, .established⟩ = .negated := by
  decide

/-- 第88条。满足法定条件与公益服务目的的事业单位经依法登记成立取得资格，免登的自成立之日起取得。核验截至指定时点是否已成立并符合相应登记路径。 -/
@[legal_model] structure PublicInstitutionStatusFacts where
  /-- 具备法人其他法定条件。 -/
  conditions : FactStatus
  /-- 为适应经济社会发展需要提供公益服务而设立。 -/
  publicService : FactStatus
  /-- 事业单位已经成立。 -/
  established : FactStatus
  /-- 依法免办法人登记。 -/
  registrationExempt : FactStatus
  /-- 已依法办理法人登记。 -/
  registered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art88PublicInstitutionStatus :
    LegalModel (PublicInstitutionStatusFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 88 "1"
       "具备法人条件，为适应经济社会发展需要，提供公益服务设立的事业单位，经依法登记成立，取得事业单位法人资格；依法不需要办理法人登记的，从成立之日起，具有事业单位法人资格。"
     methods := [.literal]
     conclusion := "满足法定条件与公益服务目的的事业单位经依法登记成立取得资格，免登的自成立之日起取得。"
     scopeNote := "核验截至指定时点是否已成立并符合相应登记路径。"
     externalFacts := ["具备法人其他法定条件", "为适应经济社会发展需要提供公益服务而设立", "事业单位已经成立", "依法免办法人登记", "已依法办理法人登记"] },
   fun f =>
     ((f.conditions.and f.publicService).and f.established).and (f.registrationExempt.or
       f.registered)⟩

theorem art88_public_institution_status_established_iff (f : PublicInstitutionStatusFacts) :
    art88PublicInstitutionStatus.expected f = .established ↔
      ((f.conditions = .established ∧ f.publicService = .established) ∧ f.established =
      .established) ∧ (f.registrationExempt = .established ∨ f.registered =
      .established) := by
  unfold art88PublicInstitutionStatus
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art88_public_institution_status_negated_iff (f : PublicInstitutionStatusFacts) :
    art88PublicInstitutionStatus.expected f = .negated ↔
      ((f.conditions = .negated ∨ f.publicService = .negated) ∨ f.established = .negated) ∨
      (f.registrationExempt = .negated ∧ f.registered = .negated) := by
  unfold art88PublicInstitutionStatus
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art88PublicInstitutionStatus.expected ⟨.established, .established, .established, .established, .negated⟩ = .established ∧
    art88PublicInstitutionStatus.expected ⟨.established, .established, .established, .negated, .established⟩ = .established ∧
    art88PublicInstitutionStatus.expected ⟨.established, .established, .established, .negated, .negated⟩ = .negated ∧
    art88PublicInstitutionStatus.expected ⟨.established, .established, .established, .undetermined, .negated⟩ = .undetermined ∧
    art88PublicInstitutionStatus.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated := by
  decide

/-- 第89条。事业单位法人设理事会且法律无特别规定时理事会为决策机构。此项不判定应否设理事会或法定代表人的产生。 -/
@[legal_model] structure CouncilDecisionBodyFacts where
  /-- 系事业单位法人。 -/
  publicInstitution : FactStatus
  /-- 已经设理事会。 -/
  hasCouncil : FactStatus
  /-- 法律另有决策机构规定。 -/
  specialLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art89CouncilDecisionBody :
    LegalModel (CouncilDecisionBodyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 89 "1"
       "事业单位法人设理事会的，除法律另有规定外，理事会为其决策机构。事业单位法人的法定代表人依照法律、行政法规或者法人章程的规定产生。"
     methods := [.literal]
     conclusion := "事业单位法人设理事会且法律无特别规定时理事会为决策机构。"
     scopeNote := "此项不判定应否设理事会或法定代表人的产生。"
     externalFacts := ["系事业单位法人", "已经设理事会", "法律另有决策机构规定"] },
   fun f =>
     (f.publicInstitution.and f.hasCouncil).and f.specialLaw.not⟩

theorem art89_council_decision_body_established_iff (f : CouncilDecisionBodyFacts) :
    art89CouncilDecisionBody.expected f = .established ↔
      (f.publicInstitution = .established ∧ f.hasCouncil = .established) ∧ f.specialLaw =
      .negated := by
  unfold art89CouncilDecisionBody
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art89_council_decision_body_negated_iff (f : CouncilDecisionBodyFacts) :
    art89CouncilDecisionBody.expected f = .negated ↔
      (f.publicInstitution = .negated ∨ f.hasCouncil = .negated) ∨ f.specialLaw =
      .established := by
  unfold art89CouncilDecisionBody
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

example :
    art89CouncilDecisionBody.expected ⟨.established, .established, .negated⟩ = .established ∧
    art89CouncilDecisionBody.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art89CouncilDecisionBody.expected ⟨.established, .established, .established⟩ = .negated ∧
    art89CouncilDecisionBody.expected ⟨.established, .negated, .undetermined⟩ = .negated := by
  decide

/-- 第90条。社会团体取得法人资格还要求会员共同意愿和非营利目的，依法免登的自成立之日起取得。共同意愿与会员共同利益分别核定。 -/
@[legal_model] structure AssociationStatusFacts where
  /-- 具备法人其他法定条件。 -/
  conditions : FactStatus
  /-- 基于会员共同意愿。 -/
  commonWill : FactStatus
  /-- 具有公益、会员共同利益等非营利目的。 -/
  nonprofitPurpose : FactStatus
  /-- 社会团体已成立。 -/
  established : FactStatus
  /-- 依法免办法人登记。 -/
  registrationExempt : FactStatus
  /-- 已依法办理法人登记。 -/
  registered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art90AssociationStatus :
    LegalModel (AssociationStatusFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 90 "1"
       "具备法人条件，基于会员共同意愿，为公益目的或者会员共同利益等非营利目的设立的社会团体，经依法登记成立，取得社会团体法人资格；依法不需要办理法人登记的，从成立之日起，具有社会团体法人资格。"
     methods := [.literal]
     conclusion := "社会团体取得法人资格还要求会员共同意愿和非营利目的，依法免登的自成立之日起取得。"
     scopeNote := "共同意愿与会员共同利益分别核定。"
     externalFacts := ["具备法人其他法定条件", "基于会员共同意愿", "具有公益、会员共同利益等非营利目的", "社会团体已成立", "依法免办法人登记", "已依法办理法人登记"] },
   fun f =>
     (((f.conditions.and f.commonWill).and f.nonprofitPurpose).and f.established).and
       (f.registrationExempt.or f.registered)⟩

theorem art90_association_status_established_iff (f : AssociationStatusFacts) :
    art90AssociationStatus.expected f = .established ↔
      (((f.conditions = .established ∧ f.commonWill = .established) ∧ f.nonprofitPurpose =
      .established) ∧ f.established = .established) ∧ (f.registrationExempt =
      .established ∨ f.registered = .established) := by
  unfold art90AssociationStatus
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art90_association_status_negated_iff (f : AssociationStatusFacts) :
    art90AssociationStatus.expected f = .negated ↔
      (((f.conditions = .negated ∨ f.commonWill = .negated) ∨ f.nonprofitPurpose = .negated)
      ∨ f.established = .negated) ∨ (f.registrationExempt = .negated ∧ f.registered =
      .negated) := by
  unfold art90AssociationStatus
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art90AssociationStatus.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .established ∧
    art90AssociationStatus.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .established ∧
    art90AssociationStatus.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art90AssociationStatus.expected ⟨.established, .established, .established, .established, .undetermined, .negated⟩ = .undetermined ∧
    art90AssociationStatus.expected ⟨.established, .established, .established, .established, .negated, .negated⟩ = .negated := by
  decide

/-- 第91条。核验社会团体法人章程、权力机构和执行机构三项是否齐备。权力机构与执行机构不可相互替代，法定代表人的产生另核。 -/
@[legal_model] structure AssociationOrgansFacts where
  /-- 已依法制定章程。 -/
  charter : FactStatus
  /-- 设有会员大会或会员代表大会等权力机构。 -/
  authority : FactStatus
  /-- 设有理事会等执行机构。 -/
  executive : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art91AssociationOrgans :
    LegalModel (AssociationOrgansFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 91 "1"
       "设立社会团体法人应当依法制定法人章程。"
     methods := [.literal]
     conclusion := "核验社会团体法人章程、权力机构和执行机构三项是否齐备。"
     scopeNote := "权力机构与执行机构不可相互替代，法定代表人的产生另核。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 91 "2"
       "社会团体法人应当设会员大会或者会员代表大会等权力机构。",
        .relatedProvision, "权力机构与执行机构不可相互替代，法定代表人的产生另核。"⟩,
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 91 "3"
       "社会团体法人应当设理事会等执行机构。理事长或者会长等负责人按照法人章程的规定担任法定代表人。",
        .relatedProvision, "权力机构与执行机构不可相互替代，法定代表人的产生另核。"⟩]
     externalFacts := ["已依法制定章程", "设有会员大会或会员代表大会等权力机构", "设有理事会等执行机构"] },
   fun f =>
     (f.charter.and f.authority).and f.executive⟩

theorem art91_association_organs_established_iff (f : AssociationOrgansFacts) :
    art91AssociationOrgans.expected f = .established ↔
      (f.charter = .established ∧ f.authority = .established) ∧ f.executive = .established := by
  unfold art91AssociationOrgans
  simp only [FactStatus.and_eq_established_iff]

theorem art91_association_organs_negated_iff (f : AssociationOrgansFacts) :
    art91AssociationOrgans.expected f = .negated ↔
      (f.charter = .negated ∨ f.authority = .negated) ∨ f.executive = .negated := by
  unfold art91AssociationOrgans
  simp only [FactStatus.and_eq_negated_iff]

example :
    art91AssociationOrgans.expected ⟨.established, .established, .established⟩ = .established ∧
    art91AssociationOrgans.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art91AssociationOrgans.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined ∧
    art91AssociationOrgans.expected ⟨.established, .negated, .undetermined⟩ = .negated := by
  decide

/-- 第92条。公益目的、捐助财产设立、法人条件与依法登记成立均具备时取得本款捐助法人资格。不得直接套用第90条的免登记路径。 -/
@[legal_model] structure EndowedStatusFacts where
  /-- 具备法人其他法定条件。 -/
  conditions : FactStatus
  /-- 为公益目的。 -/
  publicInterest : FactStatus
  /-- 以捐助财产设立基金会或社会服务机构等。 -/
  donation : FactStatus
  /-- 经依法登记成立。 -/
  registered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art92EndowedStatus :
    LegalModel (EndowedStatusFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 92 "1"
       "具备法人条件，为公益目的以捐助财产设立的基金会、社会服务机构等，经依法登记成立，取得捐助法人资格。"
     methods := [.literal]
     conclusion := "公益目的、捐助财产设立、法人条件与依法登记成立均具备时取得本款捐助法人资格。"
     scopeNote := "不得直接套用第90条的免登记路径。"
     externalFacts := ["具备法人其他法定条件", "为公益目的", "以捐助财产设立基金会或社会服务机构等", "经依法登记成立"] },
   fun f =>
     ((f.conditions.and f.publicInterest).and f.donation).and f.registered⟩

theorem art92_endowed_status_established_iff (f : EndowedStatusFacts) :
    art92EndowedStatus.expected f = .established ↔
      ((f.conditions = .established ∧ f.publicInterest = .established) ∧ f.donation =
      .established) ∧ f.registered = .established := by
  unfold art92EndowedStatus
  simp only [FactStatus.and_eq_established_iff]

theorem art92_endowed_status_negated_iff (f : EndowedStatusFacts) :
    art92EndowedStatus.expected f = .negated ↔
      ((f.conditions = .negated ∨ f.publicInterest = .negated) ∨ f.donation = .negated) ∨
      f.registered = .negated := by
  unfold art92EndowedStatus
  simp only [FactStatus.and_eq_negated_iff]

example :
    art92EndowedStatus.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art92EndowedStatus.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art92EndowedStatus.expected ⟨.established, .undetermined, .established, .established⟩ = .undetermined ∧
    art92EndowedStatus.expected ⟨.established, .established, .negated, .established⟩ = .negated := by
  decide

/-- 第92条第2款。依法设立的宗教活动场所具备法人条件且无另行规定时可以依本款申请登记。仅检验一般申请路径，特别规定与实际取得资格另核。 -/
@[legal_model] structure ReligiousVenueApplicationFacts where
  /-- 宗教活动场所依法设立。 -/
  lawfulVenue : FactStatus
  /-- 具备法人条件。 -/
  conditions : FactStatus
  /-- 法律或行政法规另有适用规定。 -/
  specialRule : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art92ReligiousVenueApplication :
    LegalModel (ReligiousVenueApplicationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 92 "2"
       "依法设立的宗教活动场所，具备法人条件的，可以申请法人登记，取得捐助法人资格。法律、行政法规对宗教活动场所有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "依法设立的宗教活动场所具备法人条件且无另行规定时可以依本款申请登记。"
     scopeNote := "仅检验一般申请路径，特别规定与实际取得资格另核。"
     externalFacts := ["宗教活动场所依法设立", "具备法人条件", "法律或行政法规另有适用规定"] },
   fun f =>
     (f.lawfulVenue.and f.conditions).and f.specialRule.not⟩

theorem art92_religious_venue_application_established_iff (f : ReligiousVenueApplicationFacts) :
    art92ReligiousVenueApplication.expected f = .established ↔
      (f.lawfulVenue = .established ∧ f.conditions = .established) ∧ f.specialRule =
      .negated := by
  unfold art92ReligiousVenueApplication
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art92_religious_venue_application_negated_iff (f : ReligiousVenueApplicationFacts) :
    art92ReligiousVenueApplication.expected f = .negated ↔
      (f.lawfulVenue = .negated ∨ f.conditions = .negated) ∨ f.specialRule = .established := by
  unfold art92ReligiousVenueApplication
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

example :
    art92ReligiousVenueApplication.expected ⟨.established, .established, .negated⟩ = .established ∧
    art92ReligiousVenueApplication.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art92ReligiousVenueApplication.expected ⟨.established, .established, .established⟩ = .negated ∧
    art92ReligiousVenueApplication.expected ⟨.negated, .established, .undetermined⟩ = .negated := by
  decide

/-- 第93条。核验捐助法人章程、决策、执行及监督机构是否齐备。监督机构单独核对，负责人的代表资格另核。 -/
@[legal_model] structure EndowedOrgansFacts where
  /-- 已依法制定章程。 -/
  charter : FactStatus
  /-- 设有理事会或民主管理组织等决策机构。 -/
  decisionBody : FactStatus
  /-- 设有执行机构。 -/
  executive : FactStatus
  /-- 设有监事会等监督机构。 -/
  supervisor : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art93EndowedOrgans :
    LegalModel (EndowedOrgansFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 93 "1"
       "设立捐助法人应当依法制定法人章程。"
     methods := [.literal]
     conclusion := "核验捐助法人章程、决策、执行及监督机构是否齐备。"
     scopeNote := "监督机构单独核对，负责人的代表资格另核。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 93 "2"
       "捐助法人应当设理事会、民主管理组织等决策机构，并设执行机构。理事长等负责人按照法人章程的规定担任法定代表人。",
        .relatedProvision, "监督机构单独核对，负责人的代表资格另核。"⟩,
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 93 "3"
       "捐助法人应当设监事会等监督机构。",
        .relatedProvision, "监督机构单独核对，负责人的代表资格另核。"⟩]
     externalFacts := ["已依法制定章程", "设有理事会或民主管理组织等决策机构", "设有执行机构", "设有监事会等监督机构"] },
   fun f =>
     ((f.charter.and f.decisionBody).and f.executive).and f.supervisor⟩

theorem art93_endowed_organs_established_iff (f : EndowedOrgansFacts) :
    art93EndowedOrgans.expected f = .established ↔
      ((f.charter = .established ∧ f.decisionBody = .established) ∧ f.executive =
      .established) ∧ f.supervisor = .established := by
  unfold art93EndowedOrgans
  simp only [FactStatus.and_eq_established_iff]

theorem art93_endowed_organs_negated_iff (f : EndowedOrgansFacts) :
    art93EndowedOrgans.expected f = .negated ↔
      ((f.charter = .negated ∨ f.decisionBody = .negated) ∨ f.executive = .negated) ∨
      f.supervisor = .negated := by
  unfold art93EndowedOrgans
  simp only [FactStatus.and_eq_negated_iff]

example :
    art93EndowedOrgans.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art93EndowedOrgans.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art93EndowedOrgans.expected ⟨.established, .established, .established, .undetermined⟩ = .undetermined ∧
    art93EndowedOrgans.expected ⟨.established, .negated, .established, .undetermined⟩ = .negated := by
  decide

/-- 第94条。捐助人就捐助财产使用管理情况查询时捐助法人应及时如实答复。仅核答复义务触发，不以已答复作为输入，意见建议另核。 -/
@[legal_model] structure DonorReplyFacts where
  /-- 发问者是该捐助法人的捐助人。 -/
  donor : FactStatus
  /-- 查询涉及捐助财产使用或管理。 -/
  inquiry : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art94DonorReply :
    LegalModel (DonorReplyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 94 "1"
       "捐助人有权向捐助法人查询捐助财产的使用、管理情况，并提出意见和建议，捐助法人应当及时、如实答复。"
     methods := [.literal]
     conclusion := "捐助人就捐助财产使用管理情况查询时捐助法人应及时如实答复。"
     scopeNote := "仅核答复义务触发，不以已答复作为输入，意见建议另核。"
     externalFacts := ["发问者是该捐助法人的捐助人", "查询涉及捐助财产使用或管理"] },
   fun f =>
     f.donor.and f.inquiry⟩

theorem art94_donor_reply_established_iff (f : DonorReplyFacts) :
    art94DonorReply.expected f = .established ↔
      f.donor = .established ∧ f.inquiry = .established := by
  unfold art94DonorReply
  simp only [FactStatus.and_eq_established_iff]

theorem art94_donor_reply_negated_iff (f : DonorReplyFacts) :
    art94DonorReply.expected f = .negated ↔
      f.donor = .negated ∨ f.inquiry = .negated := by
  unfold art94DonorReply
  simp only [FactStatus.and_eq_negated_iff]

example :
    art94DonorReply.expected ⟨.established, .established⟩ = .established ∧
    art94DonorReply.expected ⟨.established, .negated⟩ = .negated ∧
    art94DonorReply.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-- 第94条第2款。捐助人等利害关系人或主管机关可针对法定主体作出的程序违法违规或内容违反章程的决定请求法院撤销。只核请求资格与所列事由，不自动撤销，不推广到社会团体或事业单位。 -/
@[legal_model] structure ChallengeDecisionFacts where
  /-- 作出决定者是捐助法人的决策机构、执行机构或法定代表人。 -/
  authorizedActor : FactStatus
  /-- 请求人是捐助人等利害关系人。 -/
  interested : FactStatus
  /-- 请求人是主管机关。 -/
  authority : FactStatus
  /-- 程序违反法律、行政法规或法人章程。 -/
  procedureViolation : FactStatus
  /-- 决定内容违反法人章程。 -/
  substanceViolation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art94ChallengeDecision :
    LegalModel (ChallengeDecisionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 94 "2"
       "捐助法人的决策机构、执行机构或者法定代表人作出决定的程序违反法律、行政法规、法人章程，或者决定内容违反法人章程的，捐助人等利害关系人或者主管机关可以请求人民法院撤销该决定。但是，捐助法人依据该决定与善意相对人形成的民事法律关系不受影响。"
     methods := [.literal]
     conclusion := "捐助人等利害关系人或主管机关可针对法定主体作出的程序违法违规或内容违反章程的决定请求法院撤销。"
     scopeNote := "只核请求资格与所列事由，不自动撤销，不推广到社会团体或事业单位。"
     externalFacts := ["作出决定者是捐助法人的决策机构、执行机构或法定代表人", "请求人是捐助人等利害关系人", "请求人是主管机关", "程序违反法律、行政法规或法人章程", "决定内容违反法人章程"] },
   fun f =>
     (f.authorizedActor.and (f.interested.or f.authority)).and (f.procedureViolation.or
       f.substanceViolation)⟩

theorem art94_challenge_decision_established_iff (f : ChallengeDecisionFacts) :
    art94ChallengeDecision.expected f = .established ↔
      (f.authorizedActor = .established ∧ (f.interested = .established ∨ f.authority =
      .established)) ∧ (f.procedureViolation = .established ∨ f.substanceViolation =
      .established) := by
  unfold art94ChallengeDecision
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art94_challenge_decision_negated_iff (f : ChallengeDecisionFacts) :
    art94ChallengeDecision.expected f = .negated ↔
      (f.authorizedActor = .negated ∨ (f.interested = .negated ∧ f.authority = .negated)) ∨
      (f.procedureViolation = .negated ∧ f.substanceViolation = .negated) := by
  unfold art94ChallengeDecision
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art94ChallengeDecision.expected ⟨.established, .established, .negated, .established, .negated⟩ = .established ∧
    art94ChallengeDecision.expected ⟨.established, .negated, .established, .negated, .established⟩ = .established ∧
    art94ChallengeDecision.expected ⟨.established, .negated, .negated, .established, .established⟩ = .negated ∧
    art94ChallengeDecision.expected ⟨.established, .established, .negated, .undetermined, .negated⟩ = .undetermined ∧
    art94ChallengeDecision.expected ⟨.established, .established, .negated, .negated, .negated⟩ = .negated := by
  decide

/-- 第94条第2款。捐助法人依据该决定与善意相对人形成的民事法律关系不受影响。未满足本句保护条件不当然导致合同无效。 -/
@[legal_model] structure GoodFaithRelationFacts where
  /-- 捐助法人与相对人形成民事法律关系。 -/
  relation : FactStatus
  /-- 该关系依据所争议决定形成。 -/
  basedOnDecision : FactStatus
  /-- 相对人为善意。 -/
  goodFaith : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art94GoodFaithRelation :
    LegalModel (GoodFaithRelationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 94 "2"
       "捐助法人的决策机构、执行机构或者法定代表人作出决定的程序违反法律、行政法规、法人章程，或者决定内容违反法人章程的，捐助人等利害关系人或者主管机关可以请求人民法院撤销该决定。但是，捐助法人依据该决定与善意相对人形成的民事法律关系不受影响。"
     methods := [.literal]
     conclusion := "捐助法人依据该决定与善意相对人形成的民事法律关系不受影响。"
     scopeNote := "未满足本句保护条件不当然导致合同无效。"
     externalFacts := ["捐助法人与相对人形成民事法律关系", "该关系依据所争议决定形成", "相对人为善意"] },
   fun f =>
     (f.relation.and f.basedOnDecision).and f.goodFaith⟩

theorem art94_good_faith_relation_established_iff (f : GoodFaithRelationFacts) :
    art94GoodFaithRelation.expected f = .established ↔
      (f.relation = .established ∧ f.basedOnDecision = .established) ∧ f.goodFaith =
      .established := by
  unfold art94GoodFaithRelation
  simp only [FactStatus.and_eq_established_iff]

theorem art94_good_faith_relation_negated_iff (f : GoodFaithRelationFacts) :
    art94GoodFaithRelation.expected f = .negated ↔
      (f.relation = .negated ∨ f.basedOnDecision = .negated) ∨ f.goodFaith = .negated := by
  unfold art94GoodFaithRelation
  simp only [FactStatus.and_eq_negated_iff]

example :
    art94GoodFaithRelation.expected ⟨.established, .established, .established⟩ = .established ∧
    art94GoodFaithRelation.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art94GoodFaithRelation.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art94GoodFaithRelation.expected ⟨.negated, .established, .undetermined⟩ = .negated := by
  decide

/-- 第95条。公益目的非营利法人终止时不得向出资人、设立人或会员分配剩余财产。仅判断拟议分配是否落入本条禁止，其他情形仍须核对其他规定。 -/
@[legal_model] structure ResidualBanFacts where
  /-- 为公益目的成立的非营利法人。 -/
  publicNonprofit : FactStatus
  /-- 法人终止。 -/
  terminating : FactStatus
  /-- 拟分配对象为出资人、设立人或会员。 -/
  insider : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art95ResidualBan :
    LegalModel (ResidualBanFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 95 "1"
       "为公益目的成立的非营利法人终止时，不得向出资人、设立人或者会员分配剩余财产。剩余财产应当按照法人章程的规定或者权力机构的决议用于公益目的；无法按照法人章程的规定或者权力机构的决议处理的，由主管机关主持转给宗旨相同或者相近的法人，并向社会公告。"
     methods := [.literal]
     conclusion := "公益目的非营利法人终止时不得向出资人、设立人或会员分配剩余财产。"
     scopeNote := "仅判断拟议分配是否落入本条禁止，其他情形仍须核对其他规定。"
     externalFacts := ["为公益目的成立的非营利法人", "法人终止", "拟分配对象为出资人、设立人或会员"] },
   fun f =>
     (f.publicNonprofit.and f.terminating).and f.insider⟩

theorem art95_residual_ban_established_iff (f : ResidualBanFacts) :
    art95ResidualBan.expected f = .established ↔
      (f.publicNonprofit = .established ∧ f.terminating = .established) ∧ f.insider =
      .established := by
  unfold art95ResidualBan
  simp only [FactStatus.and_eq_established_iff]

theorem art95_residual_ban_negated_iff (f : ResidualBanFacts) :
    art95ResidualBan.expected f = .negated ↔
      (f.publicNonprofit = .negated ∨ f.terminating = .negated) ∨ f.insider = .negated := by
  unfold art95ResidualBan
  simp only [FactStatus.and_eq_negated_iff]

example :
    art95ResidualBan.expected ⟨.established, .established, .established⟩ = .established ∧
    art95ResidualBan.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art95ResidualBan.expected ⟨.established, .undetermined, .negated⟩ = .negated ∧
    art95ResidualBan.expected ⟨.established, .established, .undetermined⟩ = .undetermined := by
  decide

/-- 第95条。公益目的非营利法人终止有剩余财产且两条内部途径均不可行时，由主管机关主持转给宗旨相同或相近的法人并向社会公告。只核该法定后备程序的启动，受让人适格与实际公告另核。 -/
@[legal_model] structure ResidualTransferFacts where
  /-- 为公益目的成立的非营利法人。 -/
  publicNonprofit : FactStatus
  /-- 法人终止。 -/
  terminating : FactStatus
  /-- 有剩余财产。 -/
  residual : FactStatus
  /-- 能按章程用于公益目的。 -/
  charterRoute : FactStatus
  /-- 能按权力机构决议用于公益目的。 -/
  resolutionRoute : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art95ResidualTransfer :
    LegalModel (ResidualTransferFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 95 "1"
       "为公益目的成立的非营利法人终止时，不得向出资人、设立人或者会员分配剩余财产。剩余财产应当按照法人章程的规定或者权力机构的决议用于公益目的；无法按照法人章程的规定或者权力机构的决议处理的，由主管机关主持转给宗旨相同或者相近的法人，并向社会公告。"
     methods := [.literal]
     conclusion := "公益目的非营利法人终止有剩余财产且两条内部途径均不可行时，由主管机关主持转给宗旨相同或相近的法人并向社会公告。"
     scopeNote := "只核该法定后备程序的启动，受让人适格与实际公告另核。"
     externalFacts := ["为公益目的成立的非营利法人", "法人终止", "有剩余财产", "能按章程用于公益目的", "能按权力机构决议用于公益目的"] },
   fun f =>
     ((f.publicNonprofit.and f.terminating).and f.residual).and (f.charterRoute.or
       f.resolutionRoute).not⟩

theorem art95_residual_transfer_established_iff (f : ResidualTransferFacts) :
    art95ResidualTransfer.expected f = .established ↔
      ((f.publicNonprofit = .established ∧ f.terminating = .established) ∧ f.residual =
      .established) ∧ (f.charterRoute = .negated ∧ f.resolutionRoute = .negated) := by
  unfold art95ResidualTransfer
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
      FactStatus.or_eq_negated_iff]

theorem art95_residual_transfer_negated_iff (f : ResidualTransferFacts) :
    art95ResidualTransfer.expected f = .negated ↔
      ((f.publicNonprofit = .negated ∨ f.terminating = .negated) ∨ f.residual = .negated) ∨
      (f.charterRoute = .established ∨ f.resolutionRoute = .established) := by
  unfold art95ResidualTransfer
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
      FactStatus.or_eq_established_iff]

example :
    art95ResidualTransfer.expected ⟨.established, .established, .established, .negated, .negated⟩ = .established ∧
    art95ResidualTransfer.expected ⟨.established, .established, .established, .negated, .undetermined⟩ = .undetermined ∧
    art95ResidualTransfer.expected ⟨.established, .established, .established, .undetermined, .established⟩ = .negated ∧
    art95ResidualTransfer.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art95ResidualTransfer.expected ⟨.negated, .established, .established, .negated, .negated⟩ = .negated := by
  decide

-- 分开检查各模型的主引条款和辅助条款，避免数值逻辑正确但引文错位。
example :
    [art87NonprofitStatus.reading,
     art88PublicInstitutionStatus.reading,
     art89CouncilDecisionBody.reading,
     art90AssociationStatus.reading,
     art91AssociationOrgans.reading,
     art92EndowedStatus.reading,
     art92ReligiousVenueApplication.reading,
     art93EndowedOrgans.reading,
     art94DonorReply.reading,
     art94ChallengeDecision.reading,
     art94GoodFaithRelation.reading,
     art95ResidualBan.reading,
     art95ResidualTransfer.reading].map
      (fun r => ((r.source.provision.article.base, r.source.provision.paragraph),
        r.supporting.map (fun s => (s.source.provision.article.base, s.source.provision.paragraph)))) =
      [((87, "1"), []),
       ((88, "1"), []),
       ((89, "1"), []),
       ((90, "1"), []),
       ((91, "1"), [(91, "2"), (91, "3")]),
       ((92, "1"), []),
       ((92, "2"), []),
       ((93, "1"), [(93, "2"), (93, "3")]),
       ((94, "1"), []),
       ((94, "2"), []),
       ((94, "2"), []),
       ((95, "1"), []),
       ((95, "1"), [])] := rfl

/-! ## 原文词项与法律概念

词表与判断函数共享同一版次、条款和辅助引文。词项仅表示列出的概念，
次序不表示法律优先级，未列举的情形不能据此推定为排除。每一词表单独检验原文与解码。 -/

/-- 第87条，禁止利润分配的对象。 -/
@[legal_model, legal_non_action] inductive ProfitRecipient where
  | contributor | founder | member
  deriving DecidableEq, Repr

@[legal_model] def art87ProfitRecipientTerms : LegalModel (List ProfitRecipient) :=
  ⟨{ art87NonprofitStatus.reading with
     conclusion := "区分禁止利润分配的对象。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.contributor, .founder, .member]⟩

@[legal_model] def art87ProfitRecipientTermsMap :
    LegalModel.EnumerationMapping art87ProfitRecipientTerms :=
  { entries :=
      [("出资人", [.contributor]),
       ("设立人", [.founder]),
       ("会员", [.member])] }

example :
    art87ProfitRecipientTermsMap.decode "出资人" = some [.contributor] ∧
    art87ProfitRecipientTermsMap.decode "设立人" = some [.founder] ∧
    art87ProfitRecipientTermsMap.decode "会员" = some [.member] := by
  decide

/-- 第88条，事业单位取得资格的两种路径。 -/
@[legal_model, legal_non_action] inductive InstitutionAcquisition where
  | registered | exempt
  deriving DecidableEq, Repr

@[legal_model] def art88InstitutionAcquisitionTerms : LegalModel (List InstitutionAcquisition) :=
  ⟨{ art88PublicInstitutionStatus.reading with
     conclusion := "区分事业单位取得资格的两种路径。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.registered, .exempt]⟩

@[legal_model] def art88InstitutionAcquisitionTermsMap :
    LegalModel.EnumerationMapping art88InstitutionAcquisitionTerms :=
  { entries :=
      [("经依法登记成立", [.registered]),
       ("依法不需要办理法人登记的，从成立之日起", [.exempt])] }

example :
    art88InstitutionAcquisitionTermsMap.decode "经依法登记成立" = some [.registered] ∧
    art88InstitutionAcquisitionTermsMap.decode "依法不需要办理法人登记的，从成立之日起" = some [.exempt] := by
  decide

/-- 第89条，理事会地位的要件和保留条件。 -/
@[legal_model, legal_non_action] inductive CouncilStatus where
  | council | special | decision
  deriving DecidableEq, Repr

@[legal_model] def art89CouncilStatusTerms : LegalModel (List CouncilStatus) :=
  ⟨{ art89CouncilDecisionBody.reading with
     conclusion := "区分理事会地位的要件和保留条件。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.council, .special, .decision]⟩

@[legal_model] def art89CouncilStatusTermsMap :
    LegalModel.EnumerationMapping art89CouncilStatusTerms :=
  { entries :=
      [("事业单位法人设理事会", [.council]),
       ("除法律另有规定外", [.special]),
       ("理事会为其决策机构", [.decision])] }

example :
    art89CouncilStatusTermsMap.decode "事业单位法人设理事会" = some [.council] ∧
    art89CouncilStatusTermsMap.decode "除法律另有规定外" = some [.special] ∧
    art89CouncilStatusTermsMap.decode "理事会为其决策机构" = some [.decision] := by
  decide

/-- 第90条，社团取得资格的成立基础与登记路径。 -/
@[legal_model, legal_non_action] inductive SocietyAcquisition where
  | commonWill | purpose | registered | exempt
  deriving DecidableEq, Repr

@[legal_model] def art90SocietyAcquisitionTerms : LegalModel (List SocietyAcquisition) :=
  ⟨{ art90AssociationStatus.reading with
     conclusion := "区分社团取得资格的成立基础与登记路径。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.commonWill, .purpose, .registered, .exempt]⟩

@[legal_model] def art90SocietyAcquisitionTermsMap :
    LegalModel.EnumerationMapping art90SocietyAcquisitionTerms :=
  { entries :=
      [("基于会员共同意愿", [.commonWill]),
       ("公益目的或者会员共同利益等非营利目的", [.purpose]),
       ("经依法登记成立", [.registered]),
       ("依法不需要办理法人登记的，从成立之日起", [.exempt])] }

example :
    art90SocietyAcquisitionTermsMap.decode "基于会员共同意愿" = some [.commonWill] ∧
    art90SocietyAcquisitionTermsMap.decode "公益目的或者会员共同利益等非营利目的" = some [.purpose] ∧
    art90SocietyAcquisitionTermsMap.decode "经依法登记成立" = some [.registered] ∧
    art90SocietyAcquisitionTermsMap.decode "依法不需要办理法人登记的，从成立之日起" = some [.exempt] := by
  decide

/-- 第91条，社会团体法人的章程和法定机构。 -/
@[legal_model, legal_non_action] inductive SocietyRequirement where
  | charter | authority | executive
  deriving DecidableEq, Repr

@[legal_model] def art91SocietyRequirementTerms : LegalModel (List SocietyRequirement) :=
  ⟨{ art91AssociationOrgans.reading with
     conclusion := "区分社会团体法人的章程和法定机构。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.charter, .authority, .executive]⟩

@[legal_model] def art91SocietyRequirementTermsMap :
    LegalModel.EnumerationMapping art91SocietyRequirementTerms :=
  { entries :=
      [("依法制定法人章程", [.charter]),
       ("会员大会或者会员代表大会等权力机构", [.authority]),
       ("理事会等执行机构", [.executive])] }

example :
    art91SocietyRequirementTermsMap.decode "依法制定法人章程" = some [.charter] ∧
    art91SocietyRequirementTermsMap.decode "会员大会或者会员代表大会等权力机构" = some [.authority] ∧
    art91SocietyRequirementTermsMap.decode "理事会等执行机构" = some [.executive] := by
  decide

/-- 第92条，捐助法人的明示例举。 -/
@[legal_model, legal_non_action] inductive EndowedExample where
  | foundation | services
  deriving DecidableEq, Repr

@[legal_model] def art92EndowedExampleTerms : LegalModel (List EndowedExample) :=
  ⟨{ art92EndowedStatus.reading with
     conclusion := "区分捐助法人的明示例举。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.foundation, .services]⟩

@[legal_model] def art92EndowedExampleTermsMap :
    LegalModel.EnumerationMapping art92EndowedExampleTerms :=
  { entries :=
      [("基金会", [.foundation]),
       ("社会服务机构", [.services])] }

example :
    art92EndowedExampleTermsMap.decode "基金会" = some [.foundation] ∧
    art92EndowedExampleTermsMap.decode "社会服务机构" = some [.services] := by
  decide

/-- 第92条第2款，宗教活动场所申请登记的要件与保留条件。 -/
@[legal_model, legal_non_action] inductive VenueRegistration where
  | lawful | conditions | special
  deriving DecidableEq, Repr

@[legal_model] def art92VenueRegistrationTerms : LegalModel (List VenueRegistration) :=
  ⟨{ art92ReligiousVenueApplication.reading with
     conclusion := "区分宗教活动场所申请登记的要件与保留条件。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.lawful, .conditions, .special]⟩

@[legal_model] def art92VenueRegistrationTermsMap :
    LegalModel.EnumerationMapping art92VenueRegistrationTerms :=
  { entries :=
      [("依法设立的宗教活动场所", [.lawful]),
       ("具备法人条件", [.conditions]),
       ("法律、行政法规对宗教活动场所有规定的", [.special])] }

example :
    art92VenueRegistrationTermsMap.decode "依法设立的宗教活动场所" = some [.lawful] ∧
    art92VenueRegistrationTermsMap.decode "具备法人条件" = some [.conditions] ∧
    art92VenueRegistrationTermsMap.decode "法律、行政法规对宗教活动场所有规定的" = some [.special] := by
  decide

/-- 第93条，捐助法人的章程和法定机构。 -/
@[legal_model, legal_non_action] inductive EndowmentRequirement where
  | charter | decision | executive | supervision
  deriving DecidableEq, Repr

@[legal_model] def art93EndowmentRequirementTerms : LegalModel (List EndowmentRequirement) :=
  ⟨{ art93EndowedOrgans.reading with
     conclusion := "区分捐助法人的章程和法定机构。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.charter, .decision, .executive, .supervision]⟩

@[legal_model] def art93EndowmentRequirementTermsMap :
    LegalModel.EnumerationMapping art93EndowmentRequirementTerms :=
  { entries :=
      [("依法制定法人章程", [.charter]),
       ("理事会、民主管理组织等决策机构", [.decision]),
       ("执行机构", [.executive]),
       ("监事会等监督机构", [.supervision])] }

example :
    art93EndowmentRequirementTermsMap.decode "依法制定法人章程" = some [.charter] ∧
    art93EndowmentRequirementTermsMap.decode "理事会、民主管理组织等决策机构" = some [.decision] ∧
    art93EndowmentRequirementTermsMap.decode "执行机构" = some [.executive] ∧
    art93EndowmentRequirementTermsMap.decode "监事会等监督机构" = some [.supervision] := by
  decide

/-- 第94条，捐助法人答复的要求。 -/
@[legal_model, legal_non_action] inductive DonorResponse where
  | timely | truthful
  deriving DecidableEq, Repr

@[legal_model] def art94DonorResponseTerms : LegalModel (List DonorResponse) :=
  ⟨{ art94DonorReply.reading with
     conclusion := "区分捐助法人答复的要求。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.timely, .truthful]⟩

@[legal_model] def art94DonorResponseTermsMap :
    LegalModel.EnumerationMapping art94DonorResponseTerms :=
  { entries :=
      [("及时", [.timely]),
       ("如实答复", [.truthful])] }

example :
    art94DonorResponseTermsMap.decode "及时" = some [.timely] ∧
    art94DonorResponseTermsMap.decode "如实答复" = some [.truthful] := by
  decide

/-- 第94条第2款，撤销决定的两类事由。 -/
@[legal_model, legal_non_action] inductive ChallengeGround where
  | procedure | content
  deriving DecidableEq, Repr

@[legal_model] def art94ChallengeGroundTerms : LegalModel (List ChallengeGround) :=
  ⟨{ art94ChallengeDecision.reading with
     conclusion := "区分撤销决定的两类事由。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.procedure, .content]⟩

@[legal_model] def art94ChallengeGroundTermsMap :
    LegalModel.EnumerationMapping art94ChallengeGroundTerms :=
  { entries :=
      [("作出决定的程序违反法律、行政法规、法人章程", [.procedure]),
       ("决定内容违反法人章程", [.content])] }

example :
    art94ChallengeGroundTermsMap.decode "作出决定的程序违反法律、行政法规、法人章程" = some [.procedure] ∧
    art94ChallengeGroundTermsMap.decode "决定内容违反法人章程" = some [.content] := by
  decide

/-- 第95条，公益目的非营利法人不得分配剩余财产的对象。 -/
@[legal_model, legal_non_action] inductive ResidualRecipient where
  | contributor | founder | member
  deriving DecidableEq, Repr

@[legal_model] def art95ResidualRecipientTerms : LegalModel (List ResidualRecipient) :=
  ⟨{ art95ResidualBan.reading with
     conclusion := "区分公益目的非营利法人不得分配剩余财产的对象。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.contributor, .founder, .member]⟩

@[legal_model] def art95ResidualRecipientTermsMap :
    LegalModel.EnumerationMapping art95ResidualRecipientTerms :=
  { entries :=
      [("出资人", [.contributor]),
       ("设立人", [.founder]),
       ("会员", [.member])] }

example :
    art95ResidualRecipientTermsMap.decode "出资人" = some [.contributor] ∧
    art95ResidualRecipientTermsMap.decode "设立人" = some [.founder] ∧
    art95ResidualRecipientTermsMap.decode "会员" = some [.member] := by
  decide

end CnLaw.Semantics.CivilCommercial.NonprofitLegalPersons
