import CnLaw.Semantics.Constitution.GeneralPrinciples.AdministrativeDivisions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国律师法》许可审查与执业边界
2026年第四次修正，2026-09-01施行。https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=107061
第8–12条分查资格、程序、拒发与撤销。第14、38、40、41、51条按单次业务核对。
期间输入均为外部依法核定的计数。事实有冲突时该事实填未定，不据片段作最终许可或处罚。
-/

namespace CnLaw.Semantics.Lawyer.Practice
open CnLaw CnLaw.Organization

/-- 实习按已完成的整年数计。旧证只接受考试制度实施前取得的两类凭证。 -/
@[legal_model] structure Applicant where
  constitution : FactStatus
  partyLeadership : FactStatus
  socialistRuleOfLaw : FactStatus
  examQualification : FactStatus
  priorExamCertificate : FactStatus
  priorLawyerCredential : FactStatus
  internshipYears : Option Nat
  character : FactStatus

@[legal_model] def ordinary : LegalModel (Applicant → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 8 "1"
        "律师应当具备下列条件："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 8 "1.1"
        "（一）拥护中华人民共和国宪法；", .relatedProvision, "拥护宪法。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 8 "1.2"
        "（二）拥护中国共产党领导，拥护我国社会主义法治；", .relatedProvision, "两项拥护均须具备。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 8 "1.3"
        "（三）通过国家统一法律职业资格考试取得法律职业资格；", .relatedProvision, "考试取得资格。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 8 "1.4"
        "（四）在律师事务所实习满一年；", .relatedProvision, "律所实习满一年。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 8 "1.5"
        "（五）品行良好。", .relatedProvision, "品行良好。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 8 "2"
        "实行国家统一法律职业资格考试前取得的国家统一司法考试合格证书、律师资格凭证，与国家统一法律职业资格证书具有同等效力。", .relatedProvision, "制度实施前的凭证具有同等效力。"⟩]
     conclusion := "五项同时满足，按证书同效处理考试资格证明，满一年包含一年。"
     scopeNote := "仅核普通条件，不裁断特许途径或拒发事由。"
     externalFacts := ["实习年限、资格与旧证取得时间、各项拥护及品行。"] },
   fun a => FactStatus.all [a.constitution, a.partyLeadership, a.socialistRuleOfLaw,
     a.examQualification.or (a.priorExamCertificate.or a.priorLawyerCredential),
     match a.internshipYears with
     | none => .undetermined
     | some y => .ofBool (decide (1 ≤ y)),
     a.character]⟩

@[legal_model, legal_non_action] inductive Qualification where
  | constitution | leadershipAndRuleOfLaw | credential | internship | character
  deriving DecidableEq, Repr

@[legal_model] def ordinaryItems : LegalModel (List Qualification) :=
  ⟨ordinary.reading, [.constitution, .leadershipAndRuleOfLaw, .credential, .internship, .character]⟩

@[legal_model] def ordinaryTerms : LegalModel.EnumerationMapping ordinaryItems :=
  { entries := [
      ("拥护中华人民共和国宪法", [.constitution]),
      ("拥护中国共产党领导，拥护我国社会主义法治", [.leadershipAndRuleOfLaw]),
      ("通过国家统一法律职业资格考试取得法律职业资格", [.credential]),
      ("在律师事务所实习满一年", [.internship]),
      ("品行良好", [.character])] }

theorem ordinary_iff (a : Applicant) :
    ordinary.expected a = .established ↔
      a.constitution = .established ∧ a.partyLeadership = .established ∧
      a.socialistRuleOfLaw = .established ∧
      (a.examQualification = .established ∨ a.priorExamCertificate = .established ∨
        a.priorLawyerCredential = .established) ∧
      (∃ y, a.internshipYears = some y ∧ 1 ≤ y) ∧ a.character = .established := by
  have disj (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  cases h : a.internshipYears <;>
    simp [ordinary, FactStatus.all, FactStatus.and_eq_established_iff, disj, h, FactStatus.ofBool] <;> intros <;> split <;> simp_all

example (y : Option Nat) :
    ordinary.expected ⟨.established, .established, .established, .negated, .negated,
      .established, y, .established⟩ =
      match y with
      | none => .undetermined
      | some 0 => .negated
      | some (_ + 1) => .established := by
  cases y with
  | none => rfl
  | some n => cases n <;> rfl

@[legal_model] def deadlines : LegalModel (Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 9 "3"
        "受理申请的部门应当自受理之日起二十日内予以审查，并将审查意见和全部申请材料报送省、自治区、直辖市人民政府司法行政部门。省、自治区、直辖市人民政府司法行政部门应当自收到报送材料之日起十日内予以审核，作出是否准予执业的决定。准予执业的，向申请人颁发律师执业证书；不准予执业的，向申请人书面说明理由。"
     methods := [.literal]
     conclusion := "受理至审查、收到报送材料至审核决定分别含第20日和第10日。"
     scopeNote := "不合算总期，不从发出日推定收件日。发证和书面说明理由另核。"
     externalFacts := ["同案两阶段依法计入日数，未核起止或顺序矛盾的阶段填未知。"] },
   fun review decision =>
     ((match review with
       | none => .undetermined
       | some d => .ofBool (decide (d ≤ 20))),
      (match decision with
       | none => .undetermined
       | some d => .ofBool (decide (d ≤ 10))))⟩

theorem separate_limits (x y : Option Nat) :
    ((deadlines.expected x y).1 = .established ↔ ∃ d, x = some d ∧ d ≤ 20) ∧
    ((deadlines.expected x y).2 = .established ↔ ∃ d, y = some d ∧ d ≤ 10) ∧
    ((deadlines.expected x y).1 = .undetermined ↔ x = none) ∧
    ((deadlines.expected x y).2 = .undetermined ↔ y = none) := by
  cases x <;> cases y <;> simp [deadlines, FactStatus.ofBool] <;> split <;> simp_all <;> split <;> simp_all

theorem no_pooling (n : Nat) (h : n ≤ 9) :
    deadlines.expected (some (21 + n)) (some (9 - n)) = (.negated, .established) ∧
    deadlines.expected (some (19 - n)) (some (11 + n)) = (.established, .negated) := by
  simp [deadlines, FactStatus.ofBool, show ¬21 + n ≤ 20 by omega,
    show 9 - n ≤ 10 by omega, show 19 - n ≤ 20 by omega, show ¬11 + n ≤ 10 by omega]

example : deadlines.expected (some 20) (some 10) = (.established, .established) := by decide

/-- 报送与计时分开。这里复用行政区划类别，收件部门的职能须另行核实。 -/
@[legal_model] def receivingLevels : LegalModel (List Constitution.LocalOrgans.Unit) :=
  ⟨{ source := deadlines.reading.source
     methods := [.literal]
     conclusion := "省、自治区、直辖市是本款报送对象所在的三类省级行政区划。"
     scopeNote := "只取行政区划类型，不推定具体收件部门。" },
   Constitution.LocalOrgans.firstLevelUnits⟩

@[legal_model] def receivingTerms : LegalModel.EnumerationMapping receivingLevels :=
  { entries := [("省", [.province]), ("自治区", [.autonomousRegion]), ("直辖市", [.municipality])] }

@[legal_model] def forwarding :
    LegalModel (Constitution.LocalOrgans.Unit → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := deadlines.reading.source
     methods := [.literal]
     conclusion := "受理部门应向列明层级的人民政府司法行政部门报送审查意见和全部申请材料。"
     scopeNote := "仅核报送对象与内容，不据此启动收件后的期限。"
     externalFacts := ["收件方所属区划、是否为该级政府司法行政部门、意见和全部材料是否已报送。"] },
   fun level competent opinion materials =>
     (.ofBool (receivingLevels.expected.contains level) : FactStatus).and
       (competent.and (opinion.and materials))⟩

theorem forwarding_iff (u : Constitution.LocalOrgans.Unit) (c o m : FactStatus) :
    forwarding.expected u c o m = .established ↔
      (u = .province ∨ u = .autonomousRegion ∨ u = .municipality) ∧
      c = .established ∧ o = .established ∧ m = .established := by
  simp only [forwarding, FactStatus.and_eq_established_iff]
  cases u <;> simp [receivingLevels, Constitution.LocalOrgans.firstLevelUnits, FactStatus.ofBool]

@[legal_model] def refusal : LegalModel (FactStatus → List FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 10 "1"
        "申请人有下列情形之一的，不予颁发律师执业证书："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 10 "1.1"
        "（一）无民事行为能力或者限制民事行为能力的；", .relatedProvision, "能力障碍。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 10 "1.2"
        "（二）受过刑事处罚的，但过失犯罪的除外；", .relatedProvision, "逐次排除过失。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 10 "1.3"
        "（三）被开除公职或者被吊销律师、公证员执业证书的。", .relatedProvision, "开除或吊证。"⟩]
     conclusion := "任一障碍即拒发。刑罚按每次所涉犯罪是否过失逐一过滤，不以一次过失抵消其他犯罪。"
     scopeNote := "限申请人。刑罚清单须完整，未查清是否另有刑罚时加入未定项。"
     externalFacts := ["无或限制民事行为能力、各受罚犯罪的过失属性、开除公职、吊销律师证、公证员证。"] },
   fun incapacity negligent dismissed lawyerRevoked notaryRevoked =>
     incapacity.or ((FactStatus.all negligent).not.or
       (dismissed.or (lawyerRevoked.or notaryRevoked)))⟩

@[legal_model, legal_non_action] inductive RefusalGround where
  | capacity | criminalPenalty | discipline
  deriving DecidableEq, Repr

@[legal_model] def refusalItems : LegalModel (List RefusalGround) :=
  ⟨refusal.reading, [.capacity, .criminalPenalty, .discipline]⟩

@[legal_model] def refusalTerms : LegalModel.EnumerationMapping refusalItems :=
  { entries := [
      ("无民事行为能力或者限制民事行为能力的", [.capacity]),
      ("受过刑事处罚的，但过失犯罪的除外", [.criminalPenalty]),
      ("被开除公职或者被吊销律师、公证员执业证书的", [.discipline])] }

theorem negligence_only (xs : List FactStatus) :
    refusal.expected .negated xs .negated .negated .negated = .negated ↔
      ∀ x ∈ xs, x = .established := by
  rw [← FactStatus.all_eq_established_iff]
  simp only [refusal]
  cases FactStatus.all xs <;> decide

theorem independent_bars (xs : List FactStatus) (a b c d : FactStatus) :
    refusal.expected a (.negated :: xs) b c d = .established ∧
    refusal.expected a xs b c .established = .established := by
  simp only [refusal, FactStatus.all, FactStatus.and]
  cases a <;> cases b <;> cases c <;> cases FactStatus.all xs <;> exact ⟨rfl, rfl⟩

example : refusal.expected .negated [.undetermined] .negated .negated .negated =
    .undetermined := by decide

/-- 年数限紧缺领域专业工作已满的年数。考核指国务院司法行政部门考核。 -/
@[legal_model] structure Specialist where
  bachelorOrHigher : FactStatus
  shortageYears : Option Nat
  seniorTitle : FactStatus
  equivalentLevel : FactStatus
  legalKnowledge : FactStatus
  fullTime : FactStatus
  passedAssessment : FactStatus

@[legal_model] def special : LegalModel (Specialist → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 11 "1"
        "具有高等院校本科以上学历，在法律服务人员紧缺领域从事专业工作满十五年，具有高级职称或者同等专业水平并具有相应的专业法律知识的人员，申请专职律师执业的，经国务院司法行政部门考核合格，准予执业。具体办法由国务院规定。"
     methods := [.literal]
     conclusion := "高级职称与同等专业水平具备其一即可，两者均须另有相应专业法律知识。满十五年含本数。"
     scopeNote := "仅核本条准入条件，不推定考核机关即颁证机关，不处理与其他条件的适用顺序。"
     externalFacts := ["学历、紧缺领域年限、职称或水平、法律知识、专职申请及考核。"] },
   fun a => FactStatus.all [a.bachelorOrHigher,
     match a.shortageYears with
     | none => .undetermined
     | some y => .ofBool (decide (15 ≤ y)),
     a.seniorTitle.or a.equivalentLevel, a.legalKnowledge, a.fullTime, a.passedAssessment]⟩

theorem specialist_iff (a : Specialist) :
    special.expected a = .established ↔
      a.bachelorOrHigher = .established ∧ (∃ y, a.shortageYears = some y ∧ 15 ≤ y) ∧
      (a.seniorTitle = .established ∨ a.equivalentLevel = .established) ∧
      a.legalKnowledge = .established ∧ a.fullTime = .established ∧
      a.passedAssessment = .established := by
  have disj (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  cases h : a.shortageYears <;>
    simp [special, FactStatus.all, FactStatus.and_eq_established_iff, h, disj, FactStatus.ofBool] <;>
    intros <;> split <;> simp_all

example : [some 14, some 15, some 16, none].map (fun y => special.expected
    ⟨.established, y, .negated, .established, .established, .established, .established⟩) =
    [.negated, .established, .established, .undetermined] := by decide

@[legal_model] def revocation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 12 "1"
        "有下列情形之一的，由省、自治区、直辖市人民政府司法行政部门撤销准予执业的决定，并注销被准予执业人员的律师执业证书："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 12 "1.1"
        "（一）申请人以欺诈、贿赂等不正当手段取得律师执业证书的；", .relatedProvision, "欺诈、贿赂之外保留其他不正当手段。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 12 "1.2"
        "（二）对不符合本法规定条件的申请人准予执业的。", .relatedProvision, "不以申请人有过错为条件。"⟩]
     conclusion := "两项任选即触发省级司法行政部门撤销决定并注销证书的义务，再核是否两项均办。"
     scopeNote := "限已准予执业者。首项须以不正当手段取得证书，次项看准予时条件。"
     externalFacts := ["不正当取证、准予时不合条件、省级部门已撤销及已注销。"] },
   fun improper unqualified revoked cancelled =>
     let duty := improper.or unqualified
     (duty, duty.and (revoked.and cancelled))⟩

@[legal_model, legal_non_action] inductive RevocationGround where
  | improperMeans | ineligible
  deriving DecidableEq, Repr

@[legal_model] def revocationItems : LegalModel (List RevocationGround) :=
  ⟨revocation.reading, [.improperMeans, .ineligible]⟩

@[legal_model] def revocationTerms : LegalModel.EnumerationMapping revocationItems :=
  { entries := [
      ("申请人以欺诈、贿赂等不正当手段取得律师执业证书的", [.improperMeans]),
      ("对不符合本法规定条件的申请人准予执业的", [.ineligible])] }

theorem both_steps (i u r c : FactStatus) :
    (revocation.expected i u r c).2 = .established ↔
      (i = .established ∨ u = .established) ∧ r = .established ∧ c = .established := by
  simp only [revocation, FactStatus.and_eq_established_iff]
  cases i <;> cases u <;> simp [FactStatus.or]

@[legal_model] def concurrent : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 14 "1"
        "公务员不得兼任执业律师。"
     methods := [.literal]
     conclusion := "公务员身份与兼任执业律师同时成立时命中禁令。"
     scopeNote := "只核兼任事实，不推及一切法律工作。"
     externalFacts := ["公务员身份与兼任执业律师。"] },
   fun civilServant concurrentPractice => civilServant.and concurrentPractice⟩

@[legal_model] def committee : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 14 "2"
        "律师担任各级人民代表大会常务委员会组成人员的，任职期间不得从事诉讼代理或者辩护业务。"
     methods := [.literal]
     conclusion := "各级人大常委会组成人员任职期间，诉讼代理、辩护任一业务即受限。"
     scopeNote := "限律师。未命中不表示其他业务一概获准。"
     externalFacts := ["业务时在任、诉讼代理、辩护。"] },
   fun serving agency defense => serving.and (agency.or defense)⟩

theorem distinct_restrictions (s c t a d : FactStatus) :
    (concurrent.expected s c = .established ↔ s = .established ∧ c = .established) ∧
    (committee.expected t a d = .established ↔
      t = .established ∧ (a = .established ∨ d = .established)) := by
  simp only [concurrent, committee, FactStatus.and_eq_established_iff]
  cases a <;> cases d <;> simp [FactStatus.or]

open CnLaw.Semantics.OrganizationAuthority

@[legal_model] def evidenceBodies : LegalModel (List OrgType) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 38 "1"
        "受委托的律师根据案情的需要，可以申请人民检察院、人民法院收集、调取证据或者申请人民法院通知证人出庭作证。"
     methods := [.literal]
     conclusion := "申请收集、调取证据列举检察院和法院两类机关。"
     scopeNote := "机关类别不证明具体案件管辖。" },
   [peopleProcuratorateType, peopleCourtType]⟩

@[legal_model] def evidenceTerms : LegalModel.EnumerationMapping evidenceBodies :=
  { entries := [("人民检察院", [peopleProcuratorateType]), ("人民法院", [peopleCourtType])] }

@[legal_model, legal_organization_use] def evidenceRefs : OrganizationReferences evidenceTerms :=
  { referent := fun t => some (.organizationType t) }

@[legal_model] def requestEvidence :
    LegalModel (FactStatus → FactStatus → OrgType → FactStatus × FactStatus) :=
  ⟨{ source := evidenceBodies.reading.source
     methods := [.literal]
     conclusion := "受委托且案情需要时可申请检法机关收集、调取证据，通知证人出庭只列法院。"
     scopeNote := "限律师。分别输出申请收集调取、申请通知证人的本款依据，不判断申请获准。"
     externalFacts := ["同案的委托、案情需要、已核定的申请对象类别。"] },
   fun instructed needed target =>
     let basis := instructed.and needed
     (basis.and (.ofBool (evidenceBodies.expected.contains target)),
      basis.and (.ofBool (decide (target = peopleCourtType))))⟩

@[legal_model] def ownInquiry : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 38 "2"
        "律师自行调查取证的，凭律师执业证书和律师事务所证明，可以向有关单位或者个人调查与承办法律事务有关的情况。"
     methods := [.literal]
     conclusion := "律师证和律所证明须同时具备，且调查与承办事务相关。"
     scopeNote := "限律师向有关单位或个人自行调查，不产生强制配合权。"
     externalFacts := ["律师执业证书、律所证明、关联性。"] },
   fun certificate letter relevant => certificate.and (letter.and relevant)⟩

theorem inquiry_requirements (c l r : FactStatus) :
    ownInquiry.expected c l r = .established ↔
      c = .established ∧ l = .established ∧ r = .established := by
  simp [ownInquiry, FactStatus.and_eq_established_iff]

theorem witness_route (i n : FactStatus) :
    (requestEvidence.expected i n peopleCourtType = (.established, .established) ∧
      requestEvidence.expected i n peopleProcuratorateType = (.established, .negated)) ↔
      i = .established ∧ n = .established := by
  cases i <;> cases n <;> decide

@[legal_model, legal_non_action] inductive SpeechException where
  | security | defamation | disruption
  deriving DecidableEq, Repr

@[legal_model] def speechExceptionScope : LegalModel (List SpeechException) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 40 "2"
        "律师在法庭上发表的代理、辩护意见不受法律追究。但是，发表危害国家安全、恶意诽谤他人、严重扰乱法庭秩序的言论除外。"
     methods := [.literal]
     conclusion := "分别核对三类例外，保留恶意和严重程度要求。"
     scopeNote := "仅列所查条件，组合方式由下列规则确定。"
     externalFacts := ["各项事实分别查明。"] },
   [.security, .defamation, .disruption]⟩

@[legal_model] def speechExceptionScopeTerms : LegalModel.EnumerationMapping speechExceptionScope :=
  { entries := [
      ("危害国家安全", [.security]),
      ("恶意诽谤他人", [.defamation]),
      ("严重扰乱法庭秩序", [.disruption])] }

@[legal_model] def immunity : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → (SpeechException → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 40 "2"
        "律师在法庭上发表的代理、辩护意见不受法律追究。但是，发表危害国家安全、恶意诽谤他人、严重扰乱法庭秩序的言论除外。"
     methods := [.literal]
     conclusion := "限法庭代理或辩护意见，三类例外须全部排除。"
     scopeNote := "限律师。未命中本款保护不判断其他保护或责任。"
     externalFacts := ["律师身份、在法庭上、代理或辩护意见、每类例外。"] },
   fun lawyer court agency defense exception =>
     match lawyer with
     | .established => (court.and (agency.or defense)).and
         (FactStatus.all (speechExceptionScope.expected.map fun e => (exception e).not))
     | _ => .undetermined⟩

theorem protected_iff (l c a d : FactStatus) (f : SpeechException → FactStatus) :
    immunity.expected l c a d f = .established ↔
      l = .established ∧ c = .established ∧ (a = .established ∨ d = .established) ∧
      f .security = .negated ∧ f .defamation = .negated ∧ f .disruption = .negated := by
  have no (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  have disj (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  cases l <;> simp [immunity, speechExceptionScope, FactStatus.all, FactStatus.and_eq_established_iff,
    no, disj, and_assoc]

example : immunity.expected .established .established .negated .established
    (fun e => if e = .defamation then .undetermined else .negated) = .undetermined := by decide

@[legal_model, legal_non_action] inductive Danger where
  | national | publicSafety | personal
  deriving DecidableEq, Repr

@[legal_model] def dangerScope : LegalModel (List Danger) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 41 "2"
        "律师对在执业活动中知悉的委托人和其他人不愿泄露的有关情况和信息，应当予以保密。但是，委托人或者其他人准备或者正在实施危害国家安全、公共安全以及严重危害他人人身安全的犯罪事实和信息除外。"
     methods := [.literal]
     conclusion := "严重程度限定他人人身安全，不单列财产损失。"
     scopeNote := "仅列所查条件，组合方式由下列规则确定。"
     externalFacts := ["各项事实分别查明。"] },
   [.national, .publicSafety, .personal]⟩

@[legal_model] def dangerScopeTerms : LegalModel.EnumerationMapping dangerScope :=
  { entries := [
      ("国家安全", [.national]),
      ("公共安全", [.publicSafety]),
      ("严重危害他人人身安全", [.personal])] }

@[legal_model] def confidentiality : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → (Danger → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 41 "2"
        "律师对在执业活动中知悉的委托人和其他人不愿泄露的有关情况和信息，应当予以保密。但是，委托人或者其他人准备或者正在实施危害国家安全、公共安全以及严重危害他人人身安全的犯罪事实和信息除外。"
     methods := [.literal]
     conclusion := "执业知悉且不愿泄露的情况和信息原则保密。例外须为准备或正在实施的犯罪且符合任一危害。"
     scopeNote := "限律师就委托人或其他人的同一事实判断第二款，不免除第一款义务，不推导报告义务。"
     externalFacts := ["律师身份、执业知悉、不愿泄露、准备犯罪、正在实施犯罪、各类危害。"] },
   fun lawyer learned unwilling preparing ongoing harm =>
     match lawyer with
     | .established =>
       let danger := (FactStatus.all (dangerScope.expected.map fun e => (harm e).not)).not
       (learned.and unwilling).and ((preparing.or ongoing).and danger).not
     | _ => .undetermined⟩

/-- 仅有财产损失且三类危害均排除，犯罪阶段不改变保密结果。 -/
theorem property_alone (p o : FactStatus) :
    confidentiality.expected .established .established .established p o (fun _ => .negated) =
      .established := by
  cases p <;> cases o <;> rfl

theorem danger_and_stage (h : Danger → FactStatus) (p o : FactStatus) :
    confidentiality.expected .established .established .established p o h = .negated ↔
      (p = .established ∨ o = .established) ∧
      (h .national = .established ∨ h .publicSafety = .established ∨
        h .personal = .established) := by
  have yes (x : FactStatus) : x.not = .negated ↔ x = .established := by cases x <;> decide
  have no (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  have neg (x y : FactStatus) : x.and y = .negated ↔
      x = .negated ∨ y = .negated := by cases x <;> cases y <;> decide
  have disj (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  simp [confidentiality, dangerScope, FactStatus.all, FactStatus.established_and,
    FactStatus.and_eq_established_iff, yes, no, neg, disj]

example : confidentiality.expected .established .established .established .established .negated
    (fun e => if e = .personal then .undetermined else .negated) = .undetermined := by decide

theorem confidentiality_subject (l a b p o : FactStatus) (f : Danger → FactStatus)
    (h : l ≠ .established) :
    confidentiality.expected l a b p o f = .undetermined := by
  cases l <;> simp_all [confidentiality]

@[legal_model, legal_non_action] inductive SubjectScope where
  | departure | office
  deriving DecidableEq, Repr

@[legal_model] def subjectScopes : LegalModel (List SubjectScope) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 51 "1.4"
        "（四）从人民法院、人民检察院离任后二年内担任诉讼代理人或者辩护人的；"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 44 "1"
        "曾经担任法官、检察官的律师，从人民法院、人民检察院离任后二年内，不得担任诉讼代理人或者辩护人。", .relatedProvision, "原职限定来自禁止条款。"⟩]
     conclusion := "对照离任事实与特定原职两种主体限定。"
     scopeNote := "仅列所查条件，组合方式由下列规则确定。"
     externalFacts := ["各项事实分别查明。"] },
   [.departure, .office]⟩

@[legal_model] def subjectScopesTerms : LegalModel.EnumerationMapping subjectScopes :=
  { entries := [
      ("从人民法院、人民检察院离任", [.departure]),
      ("曾经担任法官、检察官的律师", [.office])] }

/-- 同一法院或检察院离任后的业务。offset 为业务日相对依法核定的二年期
最后一日的日差，正数表示已过期。身份限定读法另要求曾任法官或检察官。 -/
@[legal_model] structure Departure where
  lawyer : FactStatus
  afterDeparture : FactStatus
  formerJudgeOrProsecutor : FactStatus
  offset : Option Int
  litigationAgent : FactStatus
  defender : FactStatus

@[legal_model] def postService : LegalModel (SubjectScope → Departure → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 51 "1.4"
        "（四）从人民法院、人民检察院离任后二年内担任诉讼代理人或者辩护人的；"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 51 "1"
        "律师有下列行为之一的，由设区的市级或者直辖市的区人民政府司法行政部门给予警告，可以处五千元以下的罚款；有违法所得的，没收违法所得；情节严重的，给予停止执业三个月以下的处罚：", .relatedProvision, "统领句限定律师。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 44 "1"
        "曾经担任法官、检察官的律师，从人民法院、人民检察院离任后二年内，不得担任诉讼代理人或者辩护人。", .relatedProvision, "对照曾任法官、检察官的禁止规范。"⟩]
     conclusion := "按本项文义核离任后期间与业务。另以第44条第一款限缩主体作对照，末日仍在期内。"
     scopeNote := "仅核第（四）项，非律师或身份待核不作处罚判断。选择原职时采用限缩读法，不选择优先解释。"
     externalFacts := ["业务是否在法院或检察院离任后、律师身份、原职、期末日差及所任业务。"] },
   fun restrictRole a =>
     match a.lawyer, a.afterDeparture with
     | .established, .established =>
       let within := match a.offset with
         | none => FactStatus.undetermined
         | some delta => .ofBool (decide (delta ≤ 0))
       let business := within.and (a.litigationAgent.or a.defender)
       if restrictRole = .office then business.and a.formerJudgeOrProsecutor else business
     | _, _ => .undetermined⟩

/-- 以核定末日为零，前日、当日和次日均在量化范围内。 -/
theorem last_day (r : SubjectScope) (d : Int) :
    postService.expected r ⟨.established, .established, .established, some d, .negated, .established⟩ =
      if d ≤ 0 then .established else .negated := by
  cases r <;> by_cases h : d ≤ 0 <;> simp [postService, h, FactStatus.ofBool, FactStatus.and, FactStatus.or]

theorem role_difference (d : Int) (h : d ≤ 0) (role : FactStatus) :
    let a : Departure := ⟨.established, .established, role, some d, .established, .negated⟩
    postService.expected .departure a = .established ∧
    postService.expected .office a = role := by
  simp [postService, h, FactStatus.ofBool, FactStatus.or, FactStatus.established_and]

theorem missing_period (r : SubjectScope) (a : FactStatus) :
    postService.expected r ⟨.established, .established, .established, none, a, .established⟩ =
      .undetermined := by
  cases r <;> cases a <;> rfl

theorem outside_subject (r : SubjectScope) (a : Departure) (h : a.lawyer ≠ .established) :
    postService.expected r a = .undetermined := by
  cases e : a.lawyer <;> simp_all [postService]

theorem departure_required (r : SubjectScope) (a : Departure) (h : a.afterDeparture ≠ .established) :
    postService.expected r a = .undetermined := by
  cases e : a.afterDeparture <;> cases l : a.lawyer <;> simp_all [postService]

example : [-1, 0, 1].map (fun d => postService.expected .departure
    ⟨.established, .established, .negated, some d, .established, .negated⟩) =
    [.established, .established, .negated] := by decide

/-- 防止修法重排后误用旧条号。逐项核对主条、款项与解释所引的辅助条款。 -/
example :
    [ordinary.reading.source, deadlines.reading.source, refusal.reading.source,
     special.reading.source, revocation.reading.source, concurrent.reading.source,
     committee.reading.source, evidenceBodies.reading.source, ownInquiry.reading.source,
     speechExceptionScope.reading.source, immunity.reading.source, dangerScope.reading.source,
     confidentiality.reading.source, subjectScopes.reading.source, postService.reading.source].map
      (fun t => (t.provision.article, t.provision.paragraph)) =
    [(8,"1"), (9,"3"), (10,"1"), (11,"1"), (12,"1"), (14,"1"), (14,"2"),
     (38,"1"), (38,"2"), (40,"2"), (40,"2"), (41,"2"), (41,"2"), (51,"1.4"), (51,"1.4")] := by
  decide

example :
    (ordinary.reading.supporting ++ refusal.reading.supporting ++ revocation.reading.supporting ++
      subjectScopes.reading.supporting ++ postService.reading.supporting).map
      (fun t => (t.source.provision.article, t.source.provision.paragraph)) =
    [(8,"1.1"), (8,"1.2"), (8,"1.3"), (8,"1.4"), (8,"1.5"), (8,"2"),
     (10,"1.1"), (10,"1.2"), (10,"1.3"), (12,"1.1"), (12,"1.2"),
     (44,"1"), (51,"1"), (44,"1")] := by decide

example : evidenceRefs.referent peopleCourtType = some (.organizationType peopleCourtType) ∧
    evidenceRefs.referent peopleProcuratorateType = some (.organizationType peopleProcuratorateType) := by
  decide

end CnLaw.Semantics.Lawyer.Practice
