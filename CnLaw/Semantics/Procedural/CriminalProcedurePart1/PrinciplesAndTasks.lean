import CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国刑事诉讼法》第一编第一章：任务和基本原则（第 1–18 条）

本模块基于 2018 年 10 月 26 日修正施行的《中华人民共和国刑事诉讼法》（`cn_09_001`）官方原文，
对第一编第一章全部 18 条（第 1 条至第 18 条）进行纯内核三态形式化建模与全称双向性质证明。

## 阅读导航与建模口径
- 第 1–2 条：宪法制定依据、立法宗旨与刑事诉讼双重任务（惩罚犯罪与保障无罪/人权并重）。
- 第 3–8 条：公检法专门职权独占与法律特别规定例外、国家安全机关同权条款、独立行使审判权与检察权、
  事实法律基准与平等无特权、分工配合制约及检察法律监督。
- 第 9–15 条：民族语言文字诉讼与翻译、两审终审制、公开审判及法定例外、未经法院依法判决不得定罪、
  人民陪审员制度、诉讼权利保障与控告权、认罪认罚从宽三要件合取规则。
- 第 16–18 条：六项法定不追究刑事责任情形及其四类处理出口、外国人刑事诉讼适用与外交特权豁免、
  国际条约或互惠原则下的刑事司法协助。
- 全部外部事实采用 `FactStatus` 三态表示，不将未核定事实折叠为否定；所有核心定理同时刻画
  `.established` 与 `.negated` 的全称充要条件以锁定 `.undetermined` 保留域。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart1.PrinciplesAndTasks

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-! ## 第一条：立法宗旨与宪法依据 -/

/-- 第一条：立法目的与宪法依据核验输入。 -/
@[legal_model] structure Art1Facts where
  constitutionalBasis : FactStatus
  ensuresCriminalLaw : FactStatus
  punishesCrimeAndProtectsPeople : FactStatus
  safeguardsSecurityAndOrder : FactStatus

/-- 第一条：刑事诉讼法立法依据与宗旨合取校验。 -/
@[legal_model] def art1PurposeModel : LegalModel (Art1Facts → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 1) "1"
      "为了保证刑法的正确实施，惩罚犯罪，保护人民，保障国家安全和社会公共安全，维护社会主义社会秩序，根据宪法，制定本法。")
    "制定本法以宪法为依据，并同时服务于保证刑法正确实施、惩罚犯罪与保护人民、保障国家安全和社会公共安全及维护社会主义社会秩序。"
    "限核验本法立法宗旨与合宪性要素的合取满足状态，不替代具体个案合宪性审查。"
    (fun f =>
      f.constitutionalBasis.and
        (f.ensuresCriminalLaw.and
          (f.punishesCrimeAndProtectsPeople.and f.safeguardsSecurityAndOrder)))
    (externalFacts := ["合宪依据、保证刑法正确实施、惩罚犯罪与保护人民、保障国家安全社会公共安全及社会秩序。"])

/-- 第一条：立法宗旨与宪法依据全称成立与否定充要条件。 -/
theorem art1_purpose_iff (f : Art1Facts) :
    (art1PurposeModel.expected f = .established ↔
      f.constitutionalBasis = .established ∧
      f.ensuresCriminalLaw = .established ∧
      f.punishesCrimeAndProtectsPeople = .established ∧
      f.safeguardsSecurityAndOrder = .established) ∧
    (art1PurposeModel.expected f = .negated ↔
      f.constitutionalBasis = .negated ∨
      f.ensuresCriminalLaw = .negated ∨
      f.punishesCrimeAndProtectsPeople = .negated ∨
      f.safeguardsSecurityAndOrder = .negated) := by
  simp [art1PurposeModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第二条：刑事诉讼法的任务 -/

/-- 第二条：查明犯罪事实、惩罚犯罪与保障无罪及人权的双重任务输入。 -/
@[legal_model] structure Art2Facts where
  accurateTimelyFactFinding : FactStatus
  correctLawApplication : FactStatus
  punishesCriminals : FactStatus
  protectsInnocentFromProsecution : FactStatus
  respectsHumanAndCitizenRights : FactStatus

/-- 第二条：返回（查明事实与追诉任务达成，保障无罪与人权任务达成）。 -/
@[legal_model] def art2TaskModel : LegalModel (Art2Facts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 2) "1"
      "中华人民共和国刑事诉讼法的任务，是保证准确、及时地查明犯罪事实，正确应用法律，惩罚犯罪分子，保障无罪的人不受刑事追究，教育公民自觉遵守法律，积极同犯罪行为作斗争，维护社会主义法制，尊重和保障人权，保护公民的人身权利、财产权利、民主权利和其他权利，保障社会主义建设事业的顺利进行。")
    "刑事诉讼法任务包含准确及时查明事实并依法惩罚犯罪分子，以及保障无罪的人不受刑事追究与尊重保障人权及公民各项权利两大并重维度。"
    "两维任务分别输出，不得以惩罚犯罪维度替代无罪保障与人权保护维度。"
    (fun f =>
      (f.accurateTimelyFactFinding.and (f.correctLawApplication.and f.punishesCriminals),
       f.protectsInnocentFromProsecution.and f.respectsHumanAndCitizenRights))
    (externalFacts := ["准确及时查明事实、正确适用法律、惩罚犯罪分子、保障无罪不受追究、尊重保障人权及公民权利。"])

/-- 第二条：双重任务各输出全称成立与否定充要条件。 -/
theorem art2_task_iff (f : Art2Facts) :
    ((art2TaskModel.expected f).1 = .established ↔
      f.accurateTimelyFactFinding = .established ∧
      f.correctLawApplication = .established ∧
      f.punishesCriminals = .established) ∧
    ((art2TaskModel.expected f).1 = .negated ↔
      f.accurateTimelyFactFinding = .negated ∨
      f.correctLawApplication = .negated ∨
      f.punishesCriminals = .negated) ∧
    ((art2TaskModel.expected f).2 = .established ↔
      f.protectsInnocentFromProsecution = .established ∧
      f.respectsHumanAndCitizenRights = .established) ∧
    ((art2TaskModel.expected f).2 = .negated ↔
      f.protectsInnocentFromProsecution = .negated ∨
      f.respectsHumanAndCitizenRights = .negated) := by
  simp [art2TaskModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第三条：专门职权分工与严格依法办案 -/

/-- 第三条第一款明列的九项刑事诉讼专门职权。 -/
@[legal_model, legal_non_action] inductive Art3SpecializedPower where
  | policeInvestigation
  | policeDetention
  | policeArrestExecution
  | policePreliminaryReview
  | procuratorateProcuratorial
  | procuratorateArrestApproval
  | procuratorateDirectInvestigation
  | procuratoratePublicProsecution
  | courtAdjudication
  deriving DecidableEq, Repr

/-- 第三条第一款：明列由公检法三机关分担的专门职权清单。 -/
@[legal_model] def art3SpecializedPowersModel : LegalModel (List Art3SpecializedPower) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 3) "1"
      "对刑事案件的侦查、拘留、执行逮捕、预审，由公安机关负责。检察、批准逮捕、检察机关直接受理的案件的侦查、提起公诉，由人民检察院负责。审判由人民法院负责。除法律特别规定的以外，其他任何机关、团体和个人都无权行使这些权力。")
    "本款完整列举公安机关四项职权、人民检察院四项职权与人民法院一项职权，共计九项专门刑事诉讼权力。"
    "仅列出本款明列权力，具体个案管辖与法律特别规定例外由后续规则单独核验。"
    [.policeInvestigation, .policeDetention, .policeArrestExecution, .policePreliminaryReview,
     .procuratorateProcuratorial, .procuratorateArrestApproval,
     .procuratorateDirectInvestigation, .procuratoratePublicProsecution, .courtAdjudication]

/-- 第三条第一款九项专门职权的逐字词项映射。 -/
@[legal_model] def art3SpecializedPowersMapping :
    LegalModel.EnumerationMapping art3SpecializedPowersModel :=
  art3SpecializedPowersModel.mapAtoms
    [("侦查", .policeInvestigation),
     ("拘留", .policeDetention),
     ("执行逮捕", .policeArrestExecution),
     ("预审", .policePreliminaryReview),
     ("检察", .procuratorateProcuratorial),
     ("批准逮捕", .procuratorateArrestApproval),
     ("检察机关直接受理的案件的侦查", .procuratorateDirectInvestigation),
     ("提起公诉", .procuratoratePublicProsecution),
     ("审判", .courtAdjudication)]

/-- 第三条：三类专门机关之外的其他主体归类。 -/
@[legal_model, legal_non_action] inductive Art3ActorClass where
  | publicSecurity
  | procuratorate
  | peopleCourt
  | otherEntityOrIndividual
  deriving DecidableEq, Repr

/-- 第三条第一款明列的主体类别清单。 -/
@[legal_model] def art3ActorClassesModel : LegalModel (List Art3ActorClass) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 3) "1"
      "对刑事案件的侦查、拘留、执行逮捕、预审，由公安机关负责。检察、批准逮捕、检察机关直接受理的案件的侦查、提起公诉，由人民检察院负责。审判由人民法院负责。除法律特别规定的以外，其他任何机关、团体和个人都无权行使这些权力。")
    "区分公安机关、人民检察院、人民法院及除法律特别规定外无权行使上述权力的其他任何机关、团体和个人。"
    "主体类别用于判断一般职权归属，国家安全机关等特别授权通过法律特别规定参数另行输入。"
    [.publicSecurity, .procuratorate, .peopleCourt, .otherEntityOrIndividual]

/-- 第三条主体类别词项映射。 -/
@[legal_model] def art3ActorClassesMapping :
    LegalModel.EnumerationMapping art3ActorClassesModel :=
  art3ActorClassesModel.mapAtoms
    [("公安机关", .publicSecurity),
     ("人民检察院", .procuratorate),
     ("人民法院", .peopleCourt),
     ("其他任何机关、团体和个人", .otherEntityOrIndividual)]

/-- 第三条主体类别中三类专门国家机关复用宪法与组织法专题已登记的机关类别定义。 -/
@[legal_model, legal_organization_use] def art3ActorClassesOrgRefs :
    Organization.OrganizationReferences art3ActorClassesMapping :=
  art3ActorClassesMapping.orgRefs fun
    | .publicSecurity =>
        some (.organizationType CnLaw.Semantics.OrganizationAuthority.publicSecurityType)
    | .procuratorate =>
        some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleProcuratorateType)
    | .peopleCourt =>
        some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleCourtType)
    | .otherEntityOrIndividual => none

/-- 第三条第一款：判定某类主体在某项专门职权上是否属于法定主管机关。 -/
@[legal_auxiliary "依第三条第一款文字对应判定主体与九项职权的法定配对，供绑定模型调用"]
def art3DefaultOwner (actor : Art3ActorClass) (power : Art3SpecializedPower) : Bool :=
  match actor, power with
  | .publicSecurity, .policeInvestigation
  | .publicSecurity, .policeDetention
  | .publicSecurity, .policeArrestExecution
  | .publicSecurity, .policePreliminaryReview => true
  | .procuratorate, .procuratorateProcuratorial
  | .procuratorate, .procuratorateArrestApproval
  | .procuratorate, .procuratorateDirectInvestigation
  | .procuratorate, .procuratoratePublicProsecution => true
  | .peopleCourt, .courtAdjudication => true
  | _, _ => false

/-- 第三条第一、二款：权力行使合法性及严格守法双输出模型。 -/
@[legal_model] def art3PowerAndComplianceModel :
    LegalModel (Art3ActorClass → Art3SpecializedPower → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 3) "1"
      "对刑事案件的侦查、拘留、执行逮捕、预审，由公安机关负责。检察、批准逮捕、检察机关直接受理的案件的侦查、提起公诉，由人民检察院负责。审判由人民法院负责。除法律特别规定的以外，其他任何机关、团体和个人都无权行使这些权力。")
    "专门职权由对应主管机关行使，或由法律特别规定授权行使；进行刑事诉讼同时须严格遵守本法和其他法律的有关规定。"
    "第一输出为是否具备职权主体资格，第二输出为结合第二款严格遵守本法及其他法律后的程序合规状态。"
    (fun actor power specialLawGrant obeysCpl obeysOtherLaws =>
      let hasPower := (FactStatus.ofBool (art3DefaultOwner actor power)).or specialLawGrant
      (hasPower, hasPower.and (obeysCpl.and obeysOtherLaws)))
    (supporting :=
      [.related
        (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 3) "2"
          "人民法院、人民检察院和公安机关进行刑事诉讼，必须严格遵守本法和其他法律的有关规定。")
        "第三条第二款：严格遵守本法和其他法律有关规定的义务。"])
    (externalFacts := ["是否存在法律特别规定授权、是否严格遵守本法、是否严格遵守其他法律有关规定。"])

/-- 第三条：职权资格与程序合规全称成立及否定充要条件。 -/
theorem art3_power_and_compliance_iff
    (actor : Art3ActorClass) (power : Art3SpecializedPower)
    (specialLawGrant obeysCpl obeysOtherLaws : FactStatus) :
    ((art3PowerAndComplianceModel.expected actor power specialLawGrant obeysCpl obeysOtherLaws).1 = .established ↔
      art3DefaultOwner actor power = true ∨ specialLawGrant = .established) ∧
    ((art3PowerAndComplianceModel.expected actor power specialLawGrant obeysCpl obeysOtherLaws).1 = .negated ↔
      art3DefaultOwner actor power = false ∧ specialLawGrant = .negated) ∧
    ((art3PowerAndComplianceModel.expected actor power specialLawGrant obeysCpl obeysOtherLaws).2 = .established ↔
      (art3DefaultOwner actor power = true ∨ specialLawGrant = .established) ∧
      obeysCpl = .established ∧ obeysOtherLaws = .established) ∧
    ((art3PowerAndComplianceModel.expected actor power specialLawGrant obeysCpl obeysOtherLaws).2 = .negated ↔
      (art3DefaultOwner actor power = false ∧ specialLawGrant = .negated) ∨
      obeysCpl = .negated ∨ obeysOtherLaws = .negated) := by
  simp [art3PowerAndComplianceModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, ofBool_est_iff, ofBool_neg_iff]

/-! ## 第四条：国家安全机关职权 -/

/-- 第四条：国家安全机关办理危害国家安全刑事案件行使与公安机关相同职权。 -/
@[legal_model] def art4StateSecurityPowerModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 4) "1"
      "国家安全机关依照法律规定，办理危害国家安全的刑事案件，行使与公安机关相同的职权。")
    "国家安全机关须同时具备主体身份、依照法律规定及所办案件为危害国家安全刑事案件三项条件，方行使与公安机关相同的职权。"
    "仅判定是否适用第四条同等职权，不替代具体强制措施的法定程序要件。"
    (fun isStateSecurityOrgan isNatSecCriminalCase inAccordanceWithLaw =>
      isStateSecurityOrgan.and (isNatSecCriminalCase.and inAccordanceWithLaw))
    (externalFacts := ["办理主体为国家安全机关、案件属危害国家安全刑事案件、依照法律规定办理。"])

/-- 第四条：国家安全机关行使与公安机关相同职权全称充要条件。 -/
theorem art4_state_security_power_iff (org natSec lawful : FactStatus) :
    (art4StateSecurityPowerModel.expected org natSec lawful = .established ↔
      org = .established ∧ natSec = .established ∧ lawful = .established) ∧
    (art4StateSecurityPowerModel.expected org natSec lawful = .negated ↔
      org = .negated ∨ natSec = .negated ∨ lawful = .negated) := by
  simp [art4StateSecurityPowerModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第五条：独立行使审判权与检察权 -/

/-- 第五条：独立行使审判权/检察权免受三类外部干涉输入。 -/
@[legal_model] structure Art5IndependenceFacts where
  exercisedPerLaw : FactStatus
  adminOrganInterference : FactStatus
  socialOrgInterference : FactStatus
  individualInterference : FactStatus

/-- 第五条：判断是否依法独立行使审判权或检察权且未受行政机关、社会团体或个人干涉。 -/
@[legal_model] def art5IndependenceModel : LegalModel (Art5IndependenceFacts → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 5) "1"
      "人民法院依照法律规定独立行使审判权，人民检察院依照法律规定独立行使检察权，不受行政机关、社会团体和个人的干涉。")
    "独立行使审判权或检察权须同时满足依照法律规定且不受行政机关、社会团体和个人任一方干涉。"
    "行政机关、社会团体和个人三类干涉源分项核验，任一存在即否定独立行使状态。"
    (fun f =>
      f.exercisedPerLaw.and
        (f.adminOrganInterference.not.and
          (f.socialOrgInterference.not.and f.individualInterference.not)))
    (externalFacts := ["依照法律规定行使、有无行政机关/社会团体/个人干涉。"])

/-- 第五条：独立行使审判权与检察权全称充要条件。 -/
theorem art5_independence_iff (f : Art5IndependenceFacts) :
    (art5IndependenceModel.expected f = .established ↔
      f.exercisedPerLaw = .established ∧
      f.adminOrganInterference = .negated ∧
      f.socialOrgInterference = .negated ∧
      f.individualInterference = .negated) ∧
    (art5IndependenceModel.expected f = .negated ↔
      f.exercisedPerLaw = .negated ∨
      f.adminOrganInterference = .established ∨
      f.socialOrgInterference = .established ∨
      f.individualInterference = .established) := by
  simp [art5IndependenceModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-! ## 第六条：以事实为根据、以法律为准绳及公民一律平等 -/

/-- 第六条：办案基本准则与平等无特权输入。 -/
@[legal_model] structure Art6Facts where
  reliesOnMasses : FactStatus
  basedOnFacts : FactStatus
  governedByLaw : FactStatus
  equalApplicationToAllCitizens : FactStatus
  privilegePermitted : FactStatus

/-- 第六条：返回（事实法律与群众原则合规，适用法律一律平等且无特权合规）。 -/
@[legal_model] def art6PrincipleModel : LegalModel (Art6Facts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 6) "1"
      "人民法院、人民检察院和公安机关进行刑事诉讼，必须依靠群众，必须以事实为根据，以法律为准绳。对于一切公民，在适用法律上一律平等，在法律面前，不允许有任何特权。")
    "刑事诉讼须同时贯彻依靠群众、以事实为根据、以法律为准绳三项准则，并在适用法律上对一切公民一律平等且不允许任何特权。"
    "两项输出分别刻画办案基准原则与平等反特权原则。"
    (fun f =>
      (f.reliesOnMasses.and (f.basedOnFacts.and f.governedByLaw),
       f.equalApplicationToAllCitizens.and f.privilegePermitted.not))
    (externalFacts := ["依靠群众、以事实为根据、以法律为准绳、适用法律一律平等、是否存在特权。"])

/-- 第六条：办案准则与平等无特权双输出全称充要条件。 -/
theorem art6_principle_iff (f : Art6Facts) :
    ((art6PrincipleModel.expected f).1 = .established ↔
      f.reliesOnMasses = .established ∧ f.basedOnFacts = .established ∧ f.governedByLaw = .established) ∧
    ((art6PrincipleModel.expected f).1 = .negated ↔
      f.reliesOnMasses = .negated ∨ f.basedOnFacts = .negated ∨ f.governedByLaw = .negated) ∧
    ((art6PrincipleModel.expected f).2 = .established ↔
      f.equalApplicationToAllCitizens = .established ∧ f.privilegePermitted = .negated) ∧
    ((art6PrincipleModel.expected f).2 = .negated ↔
      f.equalApplicationToAllCitizens = .negated ∨ f.privilegePermitted = .established) := by
  simp [art6PrincipleModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-! ## 第七条：分工负责、互相配合、互相制约 -/

/-- 第七条：公检法分工负责、互相配合、互相制约三要件模型。 -/
@[legal_model] def art7CoordinationChecksModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 7) "1"
      "人民法院、人民检察院和公安机关进行刑事诉讼，应当分工负责，互相配合，互相制约，以保证准确有效地执行法律。")
    "公检法进行刑事诉讼须同时满足分工负责、互相配合、互相制约三项要求，三者缺一不可。"
    "仅刻画三项法定原则的合取合规，不以配合替代分工或制约。"
    (fun divisionOfLabor mutualCoordination mutualChecks =>
      divisionOfLabor.and (mutualCoordination.and mutualChecks))
    (externalFacts := ["是否做到分工负责、互相配合、互相制约。"])

/-- 第七条：分工配合制约三要件全称充要条件。 -/
theorem art7_coordination_checks_iff (div coord checks : FactStatus) :
    (art7CoordinationChecksModel.expected div coord checks = .established ↔
      div = .established ∧ coord = .established ∧ checks = .established) ∧
    (art7CoordinationChecksModel.expected div coord checks = .negated ↔
      div = .negated ∨ coord = .negated ∨ checks = .negated) := by
  simp [art7CoordinationChecksModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第八条：人民检察院法律监督 -/

/-- 第八条：人民检察院依法对刑事诉讼实行法律监督。 -/
@[legal_model] def art8LegalSupervisionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 8) "1"
      "人民检察院依法对刑事诉讼实行法律监督。")
    "人民检察院在刑事诉讼范围内依法行使法律监督权，主体、活动范围与依法性三者共同构成合法监督前提。"
    "仅核验一般法律监督权前提，具体纠正违法程序见各分则条款。"
    (fun isProcuratorate isCriminalProceeding inAccordanceWithLaw =>
      isProcuratorate.and (isCriminalProceeding.and inAccordanceWithLaw))
    (externalFacts := ["主体为人民检察院、对象属刑事诉讼活动、依法实施监督。"])

/-- 第八条：检察法律监督全称充要条件。 -/
theorem art8_legal_supervision_iff (proc crim lawful : FactStatus) :
    (art8LegalSupervisionModel.expected proc crim lawful = .established ↔
      proc = .established ∧ crim = .established ∧ lawful = .established) ∧
    (art8LegalSupervisionModel.expected proc crim lawful = .negated ↔
      proc = .negated ∨ crim = .negated ∨ lawful = .negated) := by
  simp [art8LegalSupervisionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第九条：各民族语言文字诉讼权利与翻译保障 -/

/-- 第九条：民族语言文字诉讼与翻译保障输入。 -/
@[legal_model] structure Art9LanguageFacts where
  isCitizen : FactStatus
  isLitigationParticipant : FactStatus
  understandsLocalCommonLanguage : FactStatus
  isMinorityConcentratedArea : FactStatus
  isMultiEthnicArea : FactStatus

/-- 第九条第一、二款：返回（本民族语言诉讼权，应当提供翻译，当地通用语言审讯及文字发布文件义务）。 -/
@[legal_model] def art9LanguageRightsModel :
    LegalModel (Art9LanguageFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 9) "1"
      "各民族公民都有用本民族语言文字进行诉讼的权利。人民法院、人民检察院和公安机关对于不通晓当地通用的语言文字的诉讼参与人，应当为他们翻译。")
    "各民族公民均享有使用本民族语言文字诉讼的权利；对不通晓当地通用语言文字的诉讼参与人应当提供翻译；在少数民族聚居或多民族杂居地区，应当以当地通用语言审讯并以当地通用文字发布判决书、布告和其他文件。"
    "三项输出分别对应本民族语言权、翻译义务与特定地区当地通用语言文字义务，互相独立校验。"
    (fun f =>
      (f.isCitizen,
       f.isLitigationParticipant.and f.understandsLocalCommonLanguage.not,
       f.isMinorityConcentratedArea.or f.isMultiEthnicArea))
    (supporting :=
      [.related
        (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 9) "2"
          "在少数民族聚居或者多民族杂居的地区，应当用当地通用的语言进行审讯，用当地通用的文字发布判决书、布告和其他文件。")
        "第九条第二款：少数民族聚居或多民族杂居地区的审讯语言与文件文字义务。"])
    (externalFacts := ["公民身份、诉讼参与人身份、是否通晓当地通用语言文字、是否属少数民族聚居或多民族杂居地区。"])

/-- 第九条：民族语言权利、翻译义务及地区通用语义务三输出全称充要条件。 -/
theorem art9_language_rights_iff (f : Art9LanguageFacts) :
    ((art9LanguageRightsModel.expected f).1 = .established ↔ f.isCitizen = .established) ∧
    ((art9LanguageRightsModel.expected f).1 = .negated ↔ f.isCitizen = .negated) ∧
    ((art9LanguageRightsModel.expected f).2.1 = .established ↔
      f.isLitigationParticipant = .established ∧ f.understandsLocalCommonLanguage = .negated) ∧
    ((art9LanguageRightsModel.expected f).2.1 = .negated ↔
      f.isLitigationParticipant = .negated ∨ f.understandsLocalCommonLanguage = .established) ∧
    ((art9LanguageRightsModel.expected f).2.2 = .established ↔
      f.isMinorityConcentratedArea = .established ∨ f.isMultiEthnicArea = .established) ∧
    ((art9LanguageRightsModel.expected f).2.2 = .negated ↔
      f.isMinorityConcentratedArea = .negated ∧ f.isMultiEthnicArea = .negated) := by
  simp [art9LanguageRightsModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第十条：两审终审制 -/

/-- 第十条：人民法院审判案件实行两审终审制。返回（未超两审普通审级上限，已达二审终审审级）。 -/
@[legal_model] def art10TwoInstanceFinalityModel :
    LegalModel (FactStatus → Option Nat → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 10) "1" "人民法院审判案件，实行两审终审制。")
    "人民法院普通审判程序实行两审终审制，普通审级不超过二审且第二审裁判即告终审。"
    "限普通审级计数，不替代最高人民法院一审终审、死刑复核或审判监督程序等特别规定。"
    (fun isCourtTrial ordinaryInstanceCount =>
      (isCourtTrial.and (withinLimit 2 ordinaryInstanceCount),
       isCourtTrial.and (exactCount 2 ordinaryInstanceCount)))
    (externalFacts := ["是否属人民法院审判案件、当前已进行的普通审级数（未知传 none）。"])

/-- 第十条：两审终审上限与二审终审触发全称充要条件。 -/
theorem art10_two_instance_finality_iff (isCourt : FactStatus) (insts : Option Nat) :
    ((art10TwoInstanceFinalityModel.expected isCourt insts).1 = .established ↔
      isCourt = .established ∧ ∃ n, insts = some n ∧ n ≤ 2) ∧
    ((art10TwoInstanceFinalityModel.expected isCourt insts).1 = .negated ↔
      isCourt = .negated ∨ ∃ n, insts = some n ∧ 2 < n) ∧
    ((art10TwoInstanceFinalityModel.expected isCourt insts).2 = .established ↔
      isCourt = .established ∧ insts = some 2) ∧
    ((art10TwoInstanceFinalityModel.expected isCourt insts).2 = .negated ↔
      isCourt = .negated ∨ ∃ n, insts = some n ∧ n ≠ 2) := by
  simp [art10TwoInstanceFinalityModel, LegalModel.literal, and_est_iff, and_neg_iff,
    withinLimit_est_iff, withinLimit_neg_iff, exactCount_est_iff, exactCount_neg_iff]

/-! ## 第十一条：公开审判原则与辩护保障义务 -/

/-- 第十一条：返回（应当公开审判，被告人有权获得辩护且法院负有保障义务）。 -/
@[legal_model] def art11PublicTrialAndDefenseModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 11) "1"
      "人民法院审判案件，除本法另有规定的以外，一律公开进行。被告人有权获得辩护，人民法院有义务保证被告人获得辩护。")
    "人民法院审判案件原则上一律公开进行，仅在存在本法另有规定的不公开情形时除外；被告人享有辩护权且人民法院负有相应保障义务。"
    "第一输出在存在本法另有规定时否定公开义务，第二输出不因不公开审理而减损被告人辩护权与法院保障义务。"
    (fun isCourtTrial hasStatutoryClosedException isDefendant =>
      (isCourtTrial.and hasStatutoryClosedException.not,
       isCourtTrial.and isDefendant))
    (externalFacts := ["是否属人民法院审判案件、是否存在本法另有规定的不公开例外、是否属被告人。"])

/-- 第十一条：公开审判及辩护保障双输出全称充要条件。 -/
theorem art11_public_trial_and_defense_iff (isCourt closedEx isDef : FactStatus) :
    ((art11PublicTrialAndDefenseModel.expected isCourt closedEx isDef).1 = .established ↔
      isCourt = .established ∧ closedEx = .negated) ∧
    ((art11PublicTrialAndDefenseModel.expected isCourt closedEx isDef).1 = .negated ↔
      isCourt = .negated ∨ closedEx = .established) ∧
    ((art11PublicTrialAndDefenseModel.expected isCourt closedEx isDef).2 = .established ↔
      isCourt = .established ∧ isDef = .established) ∧
    ((art11PublicTrialAndDefenseModel.expected isCourt closedEx isDef).2 = .negated ↔
      isCourt = .negated ∨ isDef = .negated) := by
  simp [art11PublicTrialAndDefenseModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-! ## 第十二条：未经人民法院依法判决不得确定有罪 -/

/-- 第十二条：返回（可以确定有罪的前提已具备，禁止确定有罪）。 -/
@[legal_model] def art12PresumptionOfInnocenceModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 12) "1" "未经人民法院依法判决，对任何人都不得确定有罪。")
    "仅在经人民法院作出且依法作出的判决后方可确定有罪；任一前提缺失均不得确定有罪。"
    "两个输出互为强克莱尼否定，未查明法院判决或依法性时保持未定而不推定有罪。"
    (fun byPeopleCourt lawfulJudgment =>
      let validJudgment := byPeopleCourt.and lawfulJudgment
      (validJudgment, validJudgment.not))
    (externalFacts := ["是否由人民法院作出判决、该判决是否依法作出。"])

/-- 第十二条：未经法院依法判决不得定罪双输出全称充要条件。 -/
theorem art12_presumption_of_innocence_iff (byCourt lawful : FactStatus) :
    ((art12PresumptionOfInnocenceModel.expected byCourt lawful).1 = .established ↔
      byCourt = .established ∧ lawful = .established) ∧
    ((art12PresumptionOfInnocenceModel.expected byCourt lawful).1 = .negated ↔
      byCourt = .negated ∨ lawful = .negated) ∧
    ((art12PresumptionOfInnocenceModel.expected byCourt lawful).2 = .established ↔
      byCourt = .negated ∨ lawful = .negated) ∧
    ((art12PresumptionOfInnocenceModel.expected byCourt lawful).2 = .negated ↔
      byCourt = .established ∧ lawful = .established) := by
  simp [art12PresumptionOfInnocenceModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-! ## 第十三条：人民陪审员陪审制度 -/

/-- 第十三条：人民法院审判案件依照本法实行人民陪审员陪审的制度。 -/
@[legal_model] def art13AssessorSystemModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 13) "1" "人民法院审判案件，依照本法实行人民陪审员陪审的制度。")
    "人民法院审判案件在符合本法陪审适用范围与组成规定时实行人民陪审员陪审制度。"
    "具体合议庭陪审员比例与适用案件范围结合人民陪审员法及审判组织编条款另行核验。"
    (fun isCourtTrial statutoryAssessorApplicable =>
      isCourtTrial.and statutoryAssessorApplicable)
    (externalFacts := ["是否属人民法院审判案件、是否符合本法关于实行人民陪审员陪审的法定情形。"])

/-- 第十三条：人民陪审员陪审制度适用全称充要条件。 -/
theorem art13_assessor_system_iff (isCourt applicable : FactStatus) :
    (art13AssessorSystemModel.expected isCourt applicable = .established ↔
      isCourt = .established ∧ applicable = .established) ∧
    (art13AssessorSystemModel.expected isCourt applicable = .negated ↔
      isCourt = .negated ∨ applicable = .negated) := by
  simp [art13AssessorSystemModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第十四条：诉讼权利保障义务与侵权控告权 -/

/-- 第十四条：权利保障与侵权控告输入。 -/
@[legal_model] structure Art14RightsFacts where
  isSuspectDefendantOrParticipant : FactStatus
  isLitigationParticipant : FactStatus
  isJudicialOrInvestigatingOfficer : FactStatus
  infringesLitigationRights : FactStatus
  commitsPersonalInsult : FactStatus

/-- 第十四条第一、二款：返回（公检法负有权利保障义务，诉讼参与人享有控告权）。 -/
@[legal_model] def art14RightsAndComplaintModel :
    LegalModel (Art14RightsFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 14) "1"
      "人民法院、人民检察院和公安机关应当保障犯罪嫌疑人、被告人和其他诉讼参与人依法享有的辩护权和其他诉讼权利。")
    "第一款确立公检法保障犯罪嫌疑人、被告人及其他诉讼参与人法定诉讼权利的义务；第二款赋予诉讼参与人对办案人员侵犯公民诉讼权利或人身侮辱任一行为提出控告的权利。"
    "两项侵权事由呈析取关系，任一成立且主体适格即触发控告权。"
    (fun f =>
      (f.isSuspectDefendantOrParticipant,
       f.isLitigationParticipant.and
         (f.isJudicialOrInvestigatingOfficer.and
           (f.infringesLitigationRights.or f.commitsPersonalInsult))))
    (supporting :=
      [.related
        (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 14) "2"
          "诉讼参与人对于审判人员、检察人员和侦查人员侵犯公民诉讼权利和人身侮辱的行为，有权提出控告。")
        "第十四条第二款：诉讼参与人针对侵权或人身侮辱行为的控告权。"])
    (externalFacts := ["是否属犯罪嫌疑人/被告人/诉讼参与人、行为人是否属审判/检察/侦查人员、是否侵犯诉讼权利或人身侮辱。"])

/-- 第十四条：权利保障义务与控告权双输出全称充要条件。 -/
theorem art14_rights_and_complaint_iff (f : Art14RightsFacts) :
    ((art14RightsAndComplaintModel.expected f).1 = .established ↔
      f.isSuspectDefendantOrParticipant = .established) ∧
    ((art14RightsAndComplaintModel.expected f).1 = .negated ↔
      f.isSuspectDefendantOrParticipant = .negated) ∧
    ((art14RightsAndComplaintModel.expected f).2 = .established ↔
      f.isLitigationParticipant = .established ∧
      f.isJudicialOrInvestigatingOfficer = .established ∧
      (f.infringesLitigationRights = .established ∨ f.commitsPersonalInsult = .established)) ∧
    ((art14RightsAndComplaintModel.expected f).2 = .negated ↔
      f.isLitigationParticipant = .negated ∨
      f.isJudicialOrInvestigatingOfficer = .negated ∨
      (f.infringesLitigationRights = .negated ∧ f.commitsPersonalInsult = .negated)) := by
  simp [art14RightsAndComplaintModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-! ## 第十五条：认罪认罚从宽制度 -/

/-- 第十五条：认罪认罚从宽三项法定要件输入。 -/
@[legal_model] structure Art15LeniencyFacts where
  voluntaryTruthfulConfession : FactStatus
  admitsChargedFacts : FactStatus
  willingToAcceptPunishment : FactStatus

/-- 第十五条：自愿如实供述、承认指控犯罪事实、愿意接受处罚三者俱备方可依法从宽处理。 -/
@[legal_model] def art15LeniencyPleaModel : LegalModel (Art15LeniencyFacts → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 15) "1"
      "犯罪嫌疑人、被告人自愿如实供述自己的罪行，承认指控的犯罪事实，愿意接受处罚的，可以依法从宽处理。")
    "认罪认罚从宽的法定资格须同时满足自愿如实供述、承认指控犯罪事实与愿意接受处罚三项要件；结果为“可以依法从宽处理”，保留具体从宽幅度裁量。"
    "仅核验从宽资格要件，不自动决定具体量刑减让幅度。"
    (fun f =>
      f.voluntaryTruthfulConfession.and
        (f.admitsChargedFacts.and f.willingToAcceptPunishment))
    (externalFacts := ["是否自愿如实供述罪行、是否承认指控犯罪事实、是否愿意接受处罚。"])

/-- 第十五条：认罪认罚从宽资格全称成立与否定充要条件。 -/
theorem art15_leniency_plea_iff (f : Art15LeniencyFacts) :
    (art15LeniencyPleaModel.expected f = .established ↔
      f.voluntaryTruthfulConfession = .established ∧
      f.admitsChargedFacts = .established ∧
      f.willingToAcceptPunishment = .established) ∧
    (art15LeniencyPleaModel.expected f = .negated ↔
      f.voluntaryTruthfulConfession = .negated ∨
      f.admitsChargedFacts = .negated ∨
      f.willingToAcceptPunishment = .negated) := by
  simp [art15LeniencyPleaModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第十六条：法定不追究刑事责任情形 -/

/-- 第十六条第（一）至（六）项明列的不追究刑事责任情形。 -/
@[legal_model, legal_non_action] inductive Art16BarGround where
  | obviouslyMinorNotCrime
  | limitationExpired
  | specialAmnestyExempt
  | privateComplaintMissingOrWithdrawn
  | suspectOrDefendantDeceased
  | otherStatutoryExemption
  deriving DecidableEq, Repr

/-- 第十六条：六项法定不追究刑事责任情形明列模型。 -/
@[legal_model] def art16BarGroundsModel : LegalModel (List Art16BarGround) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 16) "1"
      "有下列情形之一的，不追究刑事责任，已经追究的，应当撤销案件，或者不起诉，或者终止审理，或者宣告无罪：")
    "第十六条第（一）至（六）项完整列明六类阻却刑事追究的情形，其中第（六）项指向其他法律明确规定的免予追究情形。"
    "各情形独立构成阻却事由，第（一）至（六）项均以具体子项原文支撑。"
    [.obviouslyMinorNotCrime, .limitationExpired, .specialAmnestyExempt,
     .privateComplaintMissingOrWithdrawn, .suspectOrDefendantDeceased, .otherStatutoryExemption]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 16) "1.1" "（一）情节显著轻微、危害不大，不认为是犯罪的；") "第一项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 16) "1.2" "（二）犯罪已过追诉时效期限的；") "第二项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 16) "1.3" "（三）经特赦令免除刑罚的；") "第三项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 16) "1.4" "（四）依照刑法告诉才处理的犯罪，没有告诉或者撤回告诉的；") "第四项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 16) "1.5" "（五）犯罪嫌疑人、被告人死亡的；") "第五项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 16) "1.6" "（六）其他法律规定免予追究刑事责任的。") "第六项"])

/-- 第十六条六项阻却事由词项映射。 -/
@[legal_model] def art16BarGroundsMapping :
    LegalModel.EnumerationMapping art16BarGroundsModel :=
  art16BarGroundsModel.mapAtoms
    [("情节显著轻微、危害不大，不认为是犯罪的", .obviouslyMinorNotCrime),
     ("犯罪已过追诉时效期限的", .limitationExpired),
     ("经特赦令免除刑罚的", .specialAmnestyExempt),
     ("依照刑法告诉才处理的犯罪，没有告诉或者撤回告诉的", .privateComplaintMissingOrWithdrawn),
     ("犯罪嫌疑人、被告人死亡的", .suspectOrDefendantDeceased),
     ("其他法律规定免予追究刑事责任的", .otherStatutoryExemption)]

/-- 第十六条已经追究时的四类法定处理出口。 -/
@[legal_model, legal_non_action] inductive Art16Disposal where
  | revokeCase
  | nonProsecution
  | terminateTrial
  | acquit
  deriving DecidableEq, Repr

/-- 第十六条：已经追究时的四类处理方式明列模型。 -/
@[legal_model] def art16DisposalsModel : LegalModel (List Art16Disposal) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 16) "1"
      "有下列情形之一的，不追究刑事责任，已经追究的，应当撤销案件，或者不起诉，或者终止审理，或者宣告无罪：")
    "已经进入诉讼程序的案件发现第十六条情形时，对应侦查、审查起诉及审判阶段分别采取撤销案件、不起诉、终止审理或宣告无罪。"
    "仅登记四类法定出口，具体阶段选配依各编分则规则确定。"
    [.revokeCase, .nonProsecution, .terminateTrial, .acquit]

/-- 第十六条四类处理出口词项映射。 -/
@[legal_model] def art16DisposalsMapping :
    LegalModel.EnumerationMapping art16DisposalsModel :=
  art16DisposalsModel.mapAtoms
    [("撤销案件", .revokeCase),
     ("不起诉", .nonProsecution),
     ("终止审理", .terminateTrial),
     ("宣告无罪", .acquit)]

/-- 第十六条：返回（触发不追究刑事责任，已追究情形应当启动四类终结处理之一）。 -/
@[legal_model] def art16NonProsecutionModel :
    LegalModel ((Art16BarGround → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 16) "1"
      "有下列情形之一的，不追究刑事责任，已经追究的，应当撤销案件，或者不起诉，或者终止审理，或者宣告无罪：")
    "六项情形满足其一即不得追究刑事责任；若案件已经追究，则应当依法撤销案件、不起诉、终止审理或者宣告无罪。"
    "六项事由按强克莱尼析取合并：任一确定成立即触发阻却，全部否定方排除阻却，其余保持未定。"
    (fun groundStatus alreadyInitiated =>
      let barred := anyOf (art16BarGroundsModel.expected.map groundStatus)
      (barred, barred.and alreadyInitiated))
    (externalFacts := ["六项阻却事由各自是否成立、案件是否已经追究。"])

/-- 第十六条：不追究刑事责任与已追究终结义务双输出全称充要条件。 -/
theorem art16_non_prosecution_iff (g : Art16BarGround → FactStatus) (initiated : FactStatus) :
    ((art16NonProsecutionModel.expected g initiated).1 = .established ↔
      g .obviouslyMinorNotCrime = .established ∨
      g .limitationExpired = .established ∨
      g .specialAmnestyExempt = .established ∨
      g .privateComplaintMissingOrWithdrawn = .established ∨
      g .suspectOrDefendantDeceased = .established ∨
      g .otherStatutoryExemption = .established) ∧
    ((art16NonProsecutionModel.expected g initiated).1 = .negated ↔
      g .obviouslyMinorNotCrime = .negated ∧
      g .limitationExpired = .negated ∧
      g .specialAmnestyExempt = .negated ∧
      g .privateComplaintMissingOrWithdrawn = .negated ∧
      g .suspectOrDefendantDeceased = .negated ∧
      g .otherStatutoryExemption = .negated) ∧
    ((art16NonProsecutionModel.expected g initiated).2 = .established ↔
      (g .obviouslyMinorNotCrime = .established ∨
       g .limitationExpired = .established ∨
       g .specialAmnestyExempt = .established ∨
       g .privateComplaintMissingOrWithdrawn = .established ∨
       g .suspectOrDefendantDeceased = .established ∨
       g .otherStatutoryExemption = .established) ∧
      initiated = .established) ∧
    ((art16NonProsecutionModel.expected g initiated).2 = .negated ↔
      (g .obviouslyMinorNotCrime = .negated ∧
       g .limitationExpired = .negated ∧
       g .specialAmnestyExempt = .negated ∧
       g .privateComplaintMissingOrWithdrawn = .negated ∧
       g .suspectOrDefendantDeceased = .negated ∧
       g .otherStatutoryExemption = .negated) ∨
      initiated = .negated) := by
  simp [art16NonProsecutionModel, art16BarGroundsModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff]

/-! ## 第十七条：外国人犯罪适用本法与外交特权豁免 -/

/-- 第十七条第一、二款：返回（适用本法普通程序，应当通过外交途径解决）。 -/
@[legal_model] def art17ForeignerJurisdictionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 17) "1"
      "对于外国人犯罪应当追究刑事责任的，适用本法的规定。")
    "外国人犯罪应当追究刑事责任的，不享有外交特权和豁免权时适用本法；享有外交特权和豁免权的，依第二款通过外交途径解决。"
    "两款合看构成互斥分流，外交特权与豁免权未查明时两路输出均保持未定。"
    (fun isForeigner criminallyLiable hasDiplomaticImmunity =>
      let base := isForeigner.and criminallyLiable
      (base.and hasDiplomaticImmunity.not,
       base.and hasDiplomaticImmunity))
    (supporting :=
      [.related
        (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 17) "2"
          "对于享有外交特权和豁免权的外国人犯罪应当追究刑事责任的，通过外交途径解决。")
        "第十七条第二款：享有外交特权和豁免权外国人的外交途径例外。"])
    (externalFacts := ["行为人是否属外国人、是否依法应当追究刑事责任、是否享有外交特权和豁免权。"])

/-- 第十七条：外国人适用本法与外交途径分流全称充要条件。 -/
theorem art17_foreigner_jurisdiction_iff (foreigner liable immunity : FactStatus) :
    ((art17ForeignerJurisdictionModel.expected foreigner liable immunity).1 = .established ↔
      foreigner = .established ∧ liable = .established ∧ immunity = .negated) ∧
    ((art17ForeignerJurisdictionModel.expected foreigner liable immunity).1 = .negated ↔
      foreigner = .negated ∨ liable = .negated ∨ immunity = .established) ∧
    ((art17ForeignerJurisdictionModel.expected foreigner liable immunity).2 = .established ↔
      foreigner = .established ∧ liable = .established ∧ immunity = .established) ∧
    ((art17ForeignerJurisdictionModel.expected foreigner liable immunity).2 = .negated ↔
      foreigner = .negated ∨ liable = .negated ∨ immunity = .negated) := by
  simp [art17ForeignerJurisdictionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-! ## 第十八条：刑事司法协助 -/

/-- 第十八条：基于国际条约或互惠原则相互请求刑事司法协助。 -/
@[legal_model] def art18JudicialAssistanceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 18) "1"
      "根据中华人民共和国缔结或者参加的国际条约，或者按照互惠原则，我国司法机关和外国司法机关可以相互请求刑事司法协助。")
    "我国司法机关与外国司法机关相互请求刑事司法协助，须存在中华人民共和国缔结或参加的国际条约，或者遵循互惠原则，二者具备其一即可。"
    "仅核验请求协助的法律依据前提，具体协助审查与拒绝事由适用国际刑事司法协助法。"
    (fun bothJudicialOrgans prcTreatyBasis reciprocityBasis =>
      bothJudicialOrgans.and (prcTreatyBasis.or reciprocityBasis))
    (externalFacts := ["请求与被请求主体是否为我国与外国司法机关、有无我国缔结或参加的国际条约、是否具备互惠原则基础。"])

/-- 第十八条：刑事司法协助请求前提全称充要条件。 -/
theorem art18_judicial_assistance_iff (organs treaty reciprocity : FactStatus) :
    (art18JudicialAssistanceModel.expected organs treaty reciprocity = .established ↔
      organs = .established ∧ (treaty = .established ∨ reciprocity = .established)) ∧
    (art18JudicialAssistanceModel.expected organs treaty reciprocity = .negated ↔
      organs = .negated ∨ (treaty = .negated ∧ reciprocity = .negated)) := by
  simp [art18JudicialAssistanceModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-! ## 边界与三态未决保留验证例 -/

example :
    (art3PowerAndComplianceModel.expected .otherEntityOrIndividual .policeInvestigation
      .negated .established .established).1 = .negated ∧
    (art3PowerAndComplianceModel.expected .otherEntityOrIndividual .policeInvestigation
      .established .established .established).2 = .established := by decide

example :
    art10TwoInstanceFinalityModel.expected .established (some 2) = (.established, .established) ∧
    art10TwoInstanceFinalityModel.expected .established (some 3) = (.negated, .negated) ∧
    art10TwoInstanceFinalityModel.expected .established none = (.undetermined, .undetermined) := by
  decide

example :
    art15LeniencyPleaModel.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art15LeniencyPleaModel.expected ⟨.established, .negated, .established⟩ = .negated := by
  decide

example :
    art17ForeignerJurisdictionModel.expected .established .established .established =
      (.negated, .established) ∧
    art17ForeignerJurisdictionModel.expected .established .established .undetermined =
      (.undetermined, .undetermined) := by decide

end CnLaw.Semantics.Procedural.CriminalProcedurePart1.PrinciplesAndTasks
