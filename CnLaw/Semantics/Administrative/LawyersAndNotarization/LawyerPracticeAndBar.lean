import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国律师法》律师业务、权利义务与律师协会（增补语义模型）

正式法名：《中华人民共和国律师法》（`cn_04_027`，2026 年 8 月 28 日第四次修正，2026 年 9 月 1 日施行）。
权威文本依据：全国人大网公布文本与仓库固定镜像 `china-law-mirror/法律/律师法`。

## 阅读导航
本模块补齐第四章（第 31–37、39、42–46 条）与第五章（第 47–50 条）全部未覆盖实质规范：
- 业务范围与角色职责：第 31 条七类业务枚举、第 32 条法律顾问职责、第 33 条代理权限边界、第 34 条辩护人实体职责及 2026 年刑事辩护全覆盖条款；
- 委托解除与刑事执业保障：第 35 条委托人自由解聘与律师仅凭三项法定事由拒绝之不对称规则、第 36 条辩护律师三证会见及不被监听权、第 37 条审查起诉之日起阅卷权、第 39 条辩论辩护权保障；
- 执业禁止与离任隔离：第 42 条双方代理及本人或近亲属利益冲突禁令、第 43 条八项禁止行为枚举、第 44 条曾任法官/检察官离任后二年精确公历禁业期（采用 `CnLaw.Kernel.TimePeriod`）与 2026 年新增第 2 款公务员离职衔接、第 45 条法律援助义务、第 46 条 2026 年新增公益法律服务统筹；
- 律师协会治理：第 47 条三级律协设置、第 48 条章程备案与不抵触层级、第 49 条强制双重会员制、第 50 条八项法定职责及行业规范不抵触约束。

## 口径与边界
- 第 44 条第 1 款“离任后二年内”严格调用 `CnLaw.TimePeriod.computePeriodEnd` 按公历年计算（`PeriodSpec.years 2`），绝不使用 `730` 日近似。
- 第 42 条与第 51 条第（三）项、第 44 条与第 51 条第（四）项的跨条文冲突证明位于 `LawyerLiabilityAndDefects.lean`。
-/

namespace CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPracticeAndBar
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值否定成立的充要条件，不涉及具体法条判断"]
private theorem fs_not_eq_established (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取成立的充要条件，不涉及具体法条判断"]
private theorem fs_or_eq_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "公历年届满日期计算（不含法定节假日顺延的纯粹自然年口径，用于核对法定禁业届满日）"]
private def calendarPeriodEnd (start : Ymd) (spec : PeriodSpec) : TimeOutcome Ymd :=
  computePeriodEnd start spec .excludeStartDay .noRollover (fun _ => .workday)

/-! ## 第四章 律师的业务和权利、义务（第 31–37、39、42–46 条） -/

/-- 第 31 条律师可以从事的七类法定业务枚举。 -/
@[legal_model, legal_non_action] inductive LawyerBusinessKind where
  | legalCounsel | civilAdminLitigation | criminalDefenseAndVictimAgency
  | petitionAgency | mediationArbitration | nonLitigationService | consultationAndDrafting
  deriving DecidableEq, Repr

@[legal_model] def lawyerBusinessKinds : LegalModel (List LawyerBusinessKind) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 31 "1"
        "律师可以从事下列业务："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 31 "1.1"
        "（一）接受自然人、法人或者其他组织的委托，担任法律顾问；", .relatedProvision, "法律顾问业务。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 31 "1.2"
        "（二）接受民事案件、行政案件当事人的委托，担任代理人，参加诉讼；", .relatedProvision, "民行诉讼代理。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 31 "1.3"
        "（三）接受刑事案件犯罪嫌疑人、被告人的委托或者依法接受法律援助机构的指派，担任辩护人，接受自诉案件自诉人、公诉案件被害人或者其近亲属的委托，担任代理人，参加诉讼；",
        .relatedProvision, "刑事辩护、法援指派及自诉人/被害人代理。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 31 "1.4"
        "（四）接受委托，代理各类诉讼案件的申诉；", .relatedProvision, "各类申诉代理。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 31 "1.5"
        "（五）接受委托，参加调解、仲裁活动；", .relatedProvision, "调解与仲裁。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 31 "1.6"
        "（六）接受委托，提供非诉讼法律服务；", .relatedProvision, "非诉讼法律服务。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 31 "1.7"
        "（七）解答有关法律的询问、代写诉讼文书和有关法律事务的其他文书。", .relatedProvision, "咨询与代书。"⟩]
     conclusion := "明列律师依法可以从事的七类业务；除第（三）项刑事辩护可基于法律援助机构指派及第（七）项咨询代书外，其余各类均以接受委托为前提。"
     scopeNote := "仅核业务范围与授权来源，具体执业禁止（如第 14 条第 2 款、第 44 条）另核。" },
   [.legalCounsel, .civilAdminLitigation, .criminalDefenseAndVictimAgency,
    .petitionAgency, .mediationArbitration, .nonLitigationService, .consultationAndDrafting]⟩

@[legal_model] def lawyerBusinessKindsTerms :
    LegalModel.EnumerationMapping lawyerBusinessKinds :=
  { entries := [
      ("接受自然人、法人或者其他组织的委托，担任法律顾问", [.legalCounsel]),
      ("接受民事案件、行政案件当事人的委托，担任代理人，参加诉讼", [.civilAdminLitigation]),
      ("接受刑事案件犯罪嫌疑人、被告人的委托或者依法接受法律援助机构的指派，担任辩护人，接受自诉案件自诉人、公诉案件被害人或者其近亲属的委托，担任代理人，参加诉讼",
        [.criminalDefenseAndVictimAgency]),
      ("接受委托，代理各类诉讼案件的申诉", [.petitionAgency]),
      ("接受委托，参加调解、仲裁活动", [.mediationArbitration]),
      ("接受委托，提供非诉讼法律服务", [.nonLitigationService]),
      ("解答有关法律的询问、代写诉讼文书和有关法律事务的其他文书", [.consultationAndDrafting])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

@[legal_model] def businessAuthorization :
    LegalModel (FactStatus → LawyerBusinessKind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := lawyerBusinessKinds.reading.source
     methods := [.literal]
     supporting := lawyerBusinessKinds.reading.supporting
     conclusion := "核定特定业务类别的授权来源：第（三）项接受委托或法援指派均可，第（七）项不以正式委托合同为唯一前提，其余五项均须接受委托。"
     scopeNote := "须确认律师身份；不替代第 28 条律所统一收案要求。"
     externalFacts := ["律师身份、业务类别、是否接受委托、是否接受法律援助机构指派。"] },
   fun isLawyer kind entrusted legalAidAssigned =>
     match isLawyer with
     | .established =>
       match kind with
       | .criminalDefenseAndVictimAgency => entrusted.or legalAidAssigned
       | .consultationAndDrafting => .established
       | _ => entrusted
     | _ => .undetermined⟩

theorem lawyer_business_authorization_iff (k : LawyerBusinessKind) (e a : FactStatus) :
    businessAuthorization.expected .established k e a = .established ↔
      match k with
      | .criminalDefenseAndVictimAgency => e = .established ∨ a = .established
      | .consultationAndDrafting => True
      | _ => e = .established := by
  cases k <;> simp [businessAuthorization, fs_or_eq_established]

/-- 第 32 条法律顾问职责履行核查输入。 -/
@[legal_model] structure LegalCounselFacts where
  servesAsLegalCounsel : FactStatus
  followsAgreement : FactStatus
  providesOpinionsOrDocumentsOrRepresentation : FactStatus
  safeguardsClientRights : FactStatus

@[legal_model] def legalCounselDuty : LegalModel (LegalCounselFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 32 "1"
        "律师担任法律顾问的，应当按照约定为委托人就有关法律问题提供意见，草拟、审查法律文书，代理参加诉讼、调解或者仲裁活动，办理委托的其他法律事务，维护委托人的合法权益。"
     methods := [.literal]
     conclusion := "律师担任法律顾问时，须依约履行顾问范围内的具体法律事务并维护委托人合法权益。"
     scopeNote := "具体服务项目取决于委托合同约定，不要求每一顾问合同同时包含诉讼与非诉全部子项。"
     externalFacts := ["法律顾问身份、是否按约定履职、是否实际提供约定法律服务及是否维护委托人合法权益。"] },
   fun f =>
     match f.servesAsLegalCounsel with
     | .established => FactStatus.all [f.followsAgreement,
         f.providesOpinionsOrDocumentsOrRepresentation, f.safeguardsClientRights]
     | _ => .undetermined⟩

theorem legal_counsel_duty_iff (f : LegalCounselFacts) :
    legalCounselDuty.expected f = .established ↔
      f.servesAsLegalCounsel = .established ∧ f.followsAgreement = .established ∧
      f.providesOpinionsOrDocumentsOrRepresentation = .established ∧
      f.safeguardsClientRights = .established := by
  cases h : f.servesAsLegalCounsel <;>
    simp [legalCounselDuty, h, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第 33 条诉讼与非诉讼代理人在受委托权限内履职核查。 -/
@[legal_model] def agentWithinAuthority :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 33 "1"
        "律师担任诉讼法律事务代理人或者非诉讼法律事务代理人的，应当在受委托的权限内，维护委托人的合法权益。"
     methods := [.literal]
     conclusion := "担任诉讼或非诉讼代理人均须在受委托权限内行事并维护委托人合法权益，越权代理不合本条义务。"
     scopeNote := "仅核权限边界与合法权益维护，不判断越权代理在民法典上的表见代理效力。"
     externalFacts := ["诉讼代理人或非诉讼代理人身份、代理行为是否在授权范围内、是否维护委托人合法权益。"] },
   fun litigationAgent nonLitigationAgent withinScope safeguardsRights =>
     FactStatus.all [litigationAgent.or nonLitigationAgent, withinScope, safeguardsRights]⟩

theorem agent_within_authority_iff (l nl w s : FactStatus) :
    agentWithinAuthority.expected l nl w s = .established ↔
      (l = .established ∨ nl = .established) ∧ w = .established ∧ s = .established := by
  simp only [agentWithinAuthority, FactStatus.all, FactStatus.and_eq_established_iff,
    fs_or_eq_established, and_true]

/-- 第 34 条刑事辩护人实体职责及 2026 年刑事辩护全覆盖条款。 -/
@[legal_model] structure DefenseCounselFacts where
  isDefender : FactStatus
  basedOnFactsAndLaw : FactStatus
  presentsExculpatoryOrMitigatingMaterials : FactStatus
  safeguardsProceduralAndLawfulRights : FactStatus

@[legal_model] def defenseCounselDuty : LegalModel (DefenseCounselFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 34 "1"
        "律师担任辩护人的，应当根据事实和法律，提出犯罪嫌疑人、被告人无罪、罪轻或者减轻、免除其刑事责任的材料和意见，维护犯罪嫌疑人、被告人的诉讼权利和其他合法权益。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 34 "2"
        "国家推进刑事案件律师辩护全覆盖，具体办法由国务院司法行政部门会同有关单位规定。",
        .relatedProvision, "2026 年修正新增第二款确立刑事案件律师辩护全覆盖的制度方向与授权主体。"⟩]
     conclusion := "辩护律师须根据事实和法律提出无罪、罪轻或减轻、免除刑责的材料和意见，并维护被追诉人的诉讼权利及其他合法权益。"
     scopeNote := "具体辩护全覆盖适用阶段与指派程序由国务院司法行政部门会同有关单位另行规定。"
     externalFacts := ["辩护人身份、是否立足事实与法律、是否提出法定辩护材料意见及是否维护诉讼与合法权益。"] },
   fun f =>
     match f.isDefender with
     | .established => FactStatus.all [f.basedOnFactsAndLaw,
         f.presentsExculpatoryOrMitigatingMaterials, f.safeguardsProceduralAndLawfulRights]
     | _ => .undetermined⟩

theorem defense_counsel_duty_iff (f : DefenseCounselFacts) :
    defenseCounselDuty.expected f = .established ↔
      f.isDefender = .established ∧ f.basedOnFactsAndLaw = .established ∧
      f.presentsExculpatoryOrMitigatingMaterials = .established ∧
      f.safeguardsProceduralAndLawfulRights = .established := by
  cases h : f.isDefender <;>
    simp [defenseCounselDuty, h, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第 35 条第 2 款律师接受委托后有权拒绝辩护或者代理的三项法定情形。 -/
@[legal_model, legal_non_action] inductive LawyerRefusalGround where
  | unlawfulMatter | illegalUseOfService | concealedMaterialFacts
  deriving DecidableEq, Repr

@[legal_model] def lawyerRefusalGrounds : LegalModel (List LawyerRefusalGround) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 35 "2"
        "律师接受委托后，无正当理由的，不得拒绝辩护或者代理。但是，委托事项违法、委托人利用律师提供的服务从事违法活动或者委托人故意隐瞒与案件有关的重要事实的，律师有权拒绝辩护或者代理。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 35 "1"
        "委托人可以拒绝已委托的律师为其继续辩护或者代理，同时可以另行委托律师担任辩护人或者代理人。",
        .relatedProvision, "第一款赋予委托人单方解除与另行委托权，与第二款律师严格受限形成非对称解除结构。"⟩]
     conclusion := "明列律师接受委托后有权拒绝继续辩护或代理的三项法定特别情形，并与“正当理由”一般例外相区分。"
     scopeNote := "委托人单方拒绝无需法定事由；律师拒绝须有正当理由或命中三项特别情形之一。" },
   [.unlawfulMatter, .illegalUseOfService, .concealedMaterialFacts]⟩

@[legal_model] def lawyerRefusalGroundsTerms :
    LegalModel.EnumerationMapping lawyerRefusalGrounds :=
  { entries := [
      ("委托事项违法", [.unlawfulMatter]),
      ("委托人利用律师提供的服务从事违法活动", [.illegalUseOfService]),
      ("委托人故意隐瞒与案件有关的重要事实", [.concealedMaterialFacts])] }

/-- 第 35 条委托人解除权与律师拒绝权的不对称核查。 -/
@[legal_model] def engagementTermination :
    LegalModel (FactStatus → FactStatus → (LawyerRefusalGround → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := lawyerRefusalGrounds.reading.source
     methods := [.literal]
     supporting := lawyerRefusalGrounds.reading.supporting
     conclusion := "在已接受委托前提下：（1）委托人随时有权拒绝继续代理/辩护；（2）律师仅在具备正当理由或三项法定事由之一时方可拒绝。"
     scopeNote := "不处理解除后的费用结算与违约责任。"
     externalFacts := ["是否已成立委托关系、是否存在其他正当理由以及三项法定拒绝情形。"] },
   fun accepted otherJustCause statutoryGround =>
     let anyStatutory := (lawyerRefusalGrounds.expected.map statutoryGround).foldr FactStatus.or .negated
     (accepted, accepted.and (otherJustCause.or anyStatutory))⟩

theorem engagement_termination_asymmetry_iff (acc jc : FactStatus)
    (g : LawyerRefusalGround → FactStatus) :
    (engagementTermination.expected acc jc g).1 = .established ∧
    (engagementTermination.expected acc jc g).2 = .established ↔
      acc = .established ∧
      (jc = .established ∨ g .unlawfulMatter = .established ∨
       g .illegalUseOfService = .established ∨ g .concealedMaterialFacts = .established) := by
  simp only [engagementTermination, lawyerRefusalGrounds, List.map, List.foldr,
    FactStatus.and_eq_established_iff, fs_or_eq_established]
  constructor
  · intro ⟨h1, _, h2⟩
    rcases h2 with h | h | h | h | h
    · exact ⟨h1, Or.inl h⟩
    · exact ⟨h1, Or.inr (Or.inl h)⟩
    · exact ⟨h1, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨h1, Or.inr (Or.inr (Or.inr h))⟩
    · cases h
  · intro ⟨h1, h2⟩
    refine ⟨h1, h1, ?_⟩
    rcases h2 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- 第 36 条辩护律师会见在押或监视居住犯罪嫌疑人、被告人及不被监听权。 -/
@[legal_model] structure DefenseMeetingFacts where
  isDefender : FactStatus
  hasLawyerCertificate : FactStatus
  hasFirmLetter : FactStatus
  hasPowerOfAttorney : FactStatus
  hasLegalAidLetter : FactStatus
  inCustodyOrSurveillance : FactStatus

@[legal_model] def defenseMeetingRight :
    LegalModel (DefenseMeetingFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 36 "1"
        "律师担任辩护人的，有权持律师执业证书、律师事务所证明和委托书或者法律援助公函，依照刑事诉讼法的规定会见在押或者被监视居住的犯罪嫌疑人、被告人。辩护律师会见犯罪嫌疑人、被告人时不被监听。"
     methods := [.literal]
     conclusion := "辩护律师持齐“三证”（律师证、律所证明、委托书或法援公函）即可依法会见在押或监视居住的被追诉人，且会见全程不被监听。"
     scopeNote := "特别重大案件侦查期间会见许可须另依《刑事诉讼法》核验；本条明确三证门槛与不被监听原则。"
     externalFacts := ["辩护人身份、三项凭证齐备情况及被会见人是否处于在押或监视居住状态。"] },
   fun f =>
     let canMeet := FactStatus.all [f.isDefender, f.hasLawyerCertificate, f.hasFirmLetter,
       f.hasPowerOfAttorney.or f.hasLegalAidLetter, f.inCustodyOrSurveillance]
     (canMeet, f.isDefender)⟩

theorem defense_meeting_right_iff (f : DefenseMeetingFacts) :
    (defenseMeetingRight.expected f).1 = .established ↔
      f.isDefender = .established ∧ f.hasLawyerCertificate = .established ∧
      f.hasFirmLetter = .established ∧
      (f.hasPowerOfAttorney = .established ∨ f.hasLegalAidLetter = .established) ∧
      f.inCustodyOrSurveillance = .established := by
  simp only [defenseMeetingRight, FactStatus.all, FactStatus.and_eq_established_iff,
    fs_or_eq_established, and_true]

/-- 第 37 条辩护律师自审查起诉之日起的阅卷权。 -/
@[legal_model] def dossierAccessRight :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 37 "1"
        "律师担任辩护人的，自人民检察院对案件审查起诉之日起，有权查阅、摘抄、复制本案的案卷材料。"
     methods := [.literal]
     conclusion := "辩护律师查阅、摘抄、复制本案案卷材料的权利以案件进入人民检察院审查起诉阶段为起算节点。"
     scopeNote := "侦查阶段尚未移送审查起诉时不落入本条授权；不涉及涉密案卷的特别保密管理程序。"
     externalFacts := ["辩护人身份、人民检察院是否已对本案开始审查起诉。"] },
   fun isDefender prosecutionReviewStarted => isDefender.and prosecutionReviewStarted⟩

theorem dossier_access_right_iff (d p : FactStatus) :
    dossierAccessRight.expected d p = .established ↔
      d = .established ∧ p = .established := by
  simp only [dossierAccessRight, FactStatus.and_eq_established_iff]

/-- 第 39 条诉讼代理人、辩护人辩论或者辩护权受保障。 -/
@[legal_model] def debateDefenseProtection :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 39 "1"
        "律师担任诉讼代理人或者辩护人的，其辩论或者辩护的权利依法受到保障。"
     methods := [.literal]
     conclusion := "律师担任诉讼代理人或辩护人任一角色时，均触发本条法定辩论或辩护权利保障。"
     scopeNote := "仅核权利保障触发主体，具体庭审发言规范与豁免例外另见第 40 条。"
     externalFacts := ["律师是否在本案中担任诉讼代理人或辩护人。"] },
   fun isLitigationAgent isDefender => isLitigationAgent.or isDefender⟩

theorem debate_defense_protection_iff (a d : FactStatus) :
    debateDefenseProtection.expected a d = .established ↔
      a = .established ∨ d = .established := by
  simp only [debateDefenseProtection, fs_or_eq_established]

/-- 第 42 条禁止双方代理及本人或者其近亲属利益冲突代理（注意原文“或者”为析取）。 -/
@[legal_model] structure ConflictOfInterestFacts where
  isLawyer : FactStatus
  representsBothSidesInSameCase : FactStatus
  conflictWithSelf : FactStatus
  conflictWithCloseRelative : FactStatus

@[legal_model] def conflictOfInterestProhibited :
    LegalModel (ConflictOfInterestFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 42 "1"
        "律师不得在同一案件中为双方当事人担任代理人，不得代理与本人或者其近亲属有利益冲突的法律事务。"
     methods := [.literal]
     conclusion := "律师在同一案件中双方代理，或者代理仅与本人、仅与近亲属或与双方均有利害冲突的事务，均命中本条禁令。"
     scopeNote := "原文明确采用析取词“或者”；与第 51 条第（三）项“本人及其近亲属”的表述差异在 LawyerLiabilityAndDefects 中专章证明。"
     externalFacts := ["律师身份、是否同案双方代理、与本人或近亲属是否存在利益冲突。"] },
   fun f =>
     match f.isLawyer with
     | .established => f.representsBothSidesInSameCase.or
         (f.conflictWithSelf.or f.conflictWithCloseRelative)
     | _ => .undetermined⟩

theorem conflict_of_interest_art42_iff (f : ConflictOfInterestFacts) :
    conflictOfInterestProhibited.expected f = .established ↔
      f.isLawyer = .established ∧
      (f.representsBothSidesInSameCase = .established ∨
       f.conflictWithSelf = .established ∨
       f.conflictWithCloseRelative = .established) := by
  cases h : f.isLawyer <;>
    simp [conflictOfInterestProhibited, h, fs_or_eq_established]

/-- 第 43 条律师执业活动八项禁止行为枚举。 -/
@[legal_model, legal_non_action] inductive ProhibitedPracticeAct where
  | privateEngagementOrFee | seekDisputedInterest | colludeWithOpponent
  | improperContactWithOfficials | briberyOrImproperInfluence
  | falseEvidenceOrObstruction | inciteUnlawfulDisputeMeans | disruptHearingOrder
  deriving DecidableEq, Repr

@[legal_model] def prohibitedPracticeActs : LegalModel (List ProhibitedPracticeAct) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 43 "1"
        "律师在执业活动中不得有下列行为："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 43 "1.1"
        "（一）私自接受委托、收取费用，接受委托人的财物或者其他利益；", .relatedProvision, "对应第 52 条第（一）项。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 43 "1.2"
        "（二）利用提供法律服务的便利牟取当事人争议的权益；", .relatedProvision, "对应第 52 条第（三）项。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 43 "1.3"
        "（三）接受对方当事人的财物或者其他利益，与对方当事人或者第三人恶意串通，侵害委托人的权益；",
        .relatedProvision, "对应第 53 条第（五）项。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 43 "1.4"
        "（四）违反规定会见法官、检察官、仲裁员以及其他有关工作人员；", .relatedProvision, "对应第 53 条第（一）项。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 43 "1.5"
        "（五）向法官、检察官、仲裁员以及其他有关工作人员行贿，介绍贿赂或者指使、诱导当事人行贿，或者以其他不正当方式影响法官、检察官、仲裁员以及其他有关工作人员依法办理案件；",
        .relatedProvision, "对应第 53 条第（一）（二）项。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 43 "1.6"
        "（六）故意提供虚假证据或者威胁、利诱他人提供虚假证据，妨碍对方当事人合法取得证据；",
        .relatedProvision, "对应第 53 条第（四）项。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 43 "1.7"
        "（七）煽动、教唆当事人采取扰乱公共秩序、危害公共安全等非法手段解决争议；",
        .relatedProvision, "对应第 53 条第（七）项。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 43 "1.8"
        "（八）扰乱法庭、仲裁庭秩序，干扰诉讼、仲裁活动的正常进行。",
        .relatedProvision, "对应第 53 条第（六）项。"⟩]
     conclusion := "完整列举律师在执业活动中禁止实施的八类行为，任一成立即构成违法执业。"
     scopeNote := "仅核行为禁止；相应行政处罚档次与情节严重吊证另见第 52、53 条。" },
   [.privateEngagementOrFee, .seekDisputedInterest, .colludeWithOpponent,
    .improperContactWithOfficials, .briberyOrImproperInfluence,
    .falseEvidenceOrObstruction, .inciteUnlawfulDisputeMeans, .disruptHearingOrder]⟩

@[legal_model] def prohibitedPracticeActsTerms :
    LegalModel.EnumerationMapping prohibitedPracticeActs :=
  { entries := [
      ("私自接受委托、收取费用，接受委托人的财物或者其他利益", [.privateEngagementOrFee]),
      ("利用提供法律服务的便利牟取当事人争议的权益", [.seekDisputedInterest]),
      ("接受对方当事人的财物或者其他利益，与对方当事人或者第三人恶意串通，侵害委托人的权益", [.colludeWithOpponent]),
      ("违反规定会见法官、检察官、仲裁员以及其他有关工作人员", [.improperContactWithOfficials]),
      ("向法官、检察官、仲裁员以及其他有关工作人员行贿，介绍贿赂或者指使、诱导当事人行贿，或者以其他不正当方式影响法官、检察官、仲裁员以及其他有关工作人员依法办理案件",
        [.briberyOrImproperInfluence]),
      ("故意提供虚假证据或者威胁、利诱他人提供虚假证据，妨碍对方当事人合法取得证据", [.falseEvidenceOrObstruction]),
      ("煽动、教唆当事人采取扰乱公共秩序、危害公共安全等非法手段解决争议", [.inciteUnlawfulDisputeMeans]),
      ("扰乱法庭、仲裁庭秩序，干扰诉讼、仲裁活动的正常进行", [.disruptHearingOrder])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

@[legal_model] def practiceProhibitionHit :
    LegalModel (FactStatus → (ProhibitedPracticeAct → FactStatus) → FactStatus) :=
  ⟨{ source := prohibitedPracticeActs.reading.source
     methods := [.literal]
     supporting := prohibitedPracticeActs.reading.supporting
     conclusion := "在执业律师前提下，八项禁止行为任一确证即触发本条违禁。"
     scopeNote := "非律师或身份未定返回未定。"
     externalFacts := ["律师身份及八项行为的逐项事实查明状态。"] },
   fun isLawyer actStatus =>
     match isLawyer with
     | .established => (prohibitedPracticeActs.expected.map actStatus).foldr FactStatus.or .negated
     | _ => .undetermined⟩

theorem prohibited_practice_art43_iff (isLawyer : FactStatus)
    (act : ProhibitedPracticeAct → FactStatus) :
    practiceProhibitionHit.expected isLawyer act = .established ↔
      isLawyer = .established ∧ ∃ a : ProhibitedPracticeAct, act a = .established := by
  cases isLawyer with
  | negated => simp [practiceProhibitionHit]
  | undetermined => simp [practiceProhibitionHit]
  | established =>
    simp only [practiceProhibitionHit, prohibitedPracticeActs, List.map, List.foldr,
      fs_or_eq_established, true_and]
    constructor
    · intro h
      rcases h with h | h | h | h | h | h | h | h | h
      · exact ⟨.privateEngagementOrFee, h⟩
      · exact ⟨.seekDisputedInterest, h⟩
      · exact ⟨.colludeWithOpponent, h⟩
      · exact ⟨.improperContactWithOfficials, h⟩
      · exact ⟨.briberyOrImproperInfluence, h⟩
      · exact ⟨.falseEvidenceOrObstruction, h⟩
      · exact ⟨.inciteUnlawfulDisputeMeans, h⟩
      · exact ⟨.disruptHearingOrder, h⟩
      · cases h
    · intro ⟨a, ha⟩
      cases a <;> simp [ha]

/-- 第 44 条第 1 款与第 2 款（2026 年修正新增）：离任法官/检察官二年公历禁业期及公务员离职管理衔接。 -/
@[legal_model] structure PostDepartureFacts where
  isLawyer : FactStatus
  formerJudgeOrProsecutor : FactStatus
  departureDate : Ymd
  actDate : Ymd
  litigationAgentOrDefender : FactStatus
  formerJudicialOrAdminStaffResignedOrRetired : FactStatus
  compliesWithCivilServantPostLeaveRules : FactStatus

@[legal_model] def postDepartureRule :
    LegalModel (PostDepartureFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 44 "1"
        "曾经担任法官、检察官的律师，从人民法院、人民检察院离任后二年内，不得担任诉讼代理人或者辩护人。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 44 "2"
        "人民法院、人民检察院、司法行政部门等单位工作人员辞去公职或者退休后，从事律师职业或者在律师事务所工作的，应当遵守公务员离职管理的有关规定。",
        .relatedProvision, "2026 年修正新增第二款，区分一般离职工作人员遵守公务员离职规定与第一款二年诉讼禁业。"⟩]
     conclusion := "第一款采用公历二年精确期满日（`PeriodSpec.years 2`），在离任日至届满日（含）期间禁止曾任法官/检察官的律师担任诉讼代理人或辩护人；第二款核验相关单位离职退休人员遵守公务员离职规定。"
     scopeNote := "日期非法或行为日早于离任日时 fail-closed 返回未定；不代替与第 51 条第（四）项主体范围冲突的判断。"
     assumptions := ["按民法及行政法通常公历年计法，自离任次日起算满二年（不含节假日顺延），闰日 2 月 29 日按对应年月末日 2 月 28 日届满。"]
     externalFacts := ["律师身份、原任法官/检察官身份、确切离任日与行为日、是否担任诉讼代理人或辩护人、公务员离职管理合规情况。"] },
   fun f =>
     let withinTwoYears : FactStatus :=
       if !f.departureDate.valid || !f.actDate.valid || f.actDate.lt f.departureDate then
         .undetermined
       else
         match calendarPeriodEnd f.departureDate (.years 2) with
         | .determined endDay => .ofBool (f.actDate.le endDay)
         | .unknown _ => .undetermined
     let para1Banned := FactStatus.all [f.isLawyer, f.formerJudgeOrProsecutor,
       withinTwoYears, f.litigationAgentOrDefender]
     let para2Ok := f.formerJudicialOrAdminStaffResignedOrRetired.not.or
       f.compliesWithCivilServantPostLeaveRules
     (para1Banned, para2Ok)⟩

theorem post_departure_ban_art44_iff (f : PostDepartureFacts) (endDay : Ymd)
    (hvalid : f.departureDate.valid = true ∧ f.actDate.valid = true ∧
      f.actDate.lt f.departureDate = false)
    (hend : calendarPeriodEnd f.departureDate (.years 2) = .determined endDay) :
    (postDepartureRule.expected f).1 = .established ↔
      f.isLawyer = .established ∧ f.formerJudgeOrProsecutor = .established ∧
      f.actDate.le endDay = true ∧ f.litigationAgentOrDefender = .established := by
  simp only [postDepartureRule, hvalid.1, hvalid.2.1, hvalid.2.2, Bool.not_true,
    Bool.false_or, hend, FactStatus.all, FactStatus.and_eq_established_iff, and_true]
  cases hle : f.actDate.le endDay <;> simp [FactStatus.ofBool]

/-- 闰年精确公历验证：2024-02-29 离任满二年届满日为 2026-02-28（非硬编码 730 天），2026-02-28 仍在禁业期内而 2026-03-01 已期满。 -/
theorem post_departure_leap_day_calendar_exact :
    (postDepartureRule.expected ⟨.established, .established, ⟨2024, 2, 29⟩, ⟨2026, 2, 28⟩,
      .established, .negated, .negated⟩).1 = .established ∧
    (postDepartureRule.expected ⟨.established, .established, ⟨2024, 2, 29⟩, ⟨2026, 3, 1⟩,
      .established, .negated, .negated⟩).1 = .negated := by
  decide

/-- 第 45 条律师和律师事务所的法律援助义务。 -/
@[legal_model] def legalAidObligation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 45 "1"
        "律师、律师事务所应当按照国家规定履行法律援助义务，为受援人提供符合标准的法律服务，维护受援人的合法权益。"
     methods := [.literal]
     conclusion := "律师或律师事务所按国家规定负有法律援助义务时，须提供符合标准的法律服务并维护受援人合法权益。"
     scopeNote := "拒绝履行法律援助义务的行政处罚见第 51 条第（五）项及第 54 条第（六）项。"
     externalFacts := ["是否负有国家规定的法律援助指派/义务、所提供服务是否符合标准、是否维护受援人合法权益。"] },
   fun isLawyerOrFirm assignedByNationalRules meetsStandard safeguardsRecipient =>
     FactStatus.all [isLawyerOrFirm, assignedByNationalRules, meetsStandard, safeguardsRecipient]⟩

theorem legal_aid_obligation_iff (s a m r : FactStatus) :
    legalAidObligation.expected s a m r = .established ↔
      s = .established ∧ a = .established ∧ m = .established ∧ r = .established := by
  simp only [legalAidObligation, FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第 46 条（2026 年修正新增）公益法律服务与法律援助统筹引导义务。 -/
@[legal_model] def publicInterestCoordination :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 46 "1"
        "鼓励和支持律师事务所、律师参与公益法律服务，依法提供法律援助，司法行政部门、律师协会应当加强统筹和组织引导。"
     methods := [.literal]
     conclusion := "司法行政部门与律师协会对律师及律所参与公益法律服务和依法提供法律援助负有统筹与组织引导职责。"
     scopeNote := "2026 年修正新增条款；不强制设定公益服务固定时长指标。"
     externalFacts := ["主体是否属司法行政部门或律师协会、是否履行统筹职责、是否履行组织引导职责。"] },
   fun isJusticeOrBar coordinates organizesAndGuides =>
     FactStatus.all [isJusticeOrBar, coordinates, organizesAndGuides]⟩

theorem public_interest_coordination_iff (o c g : FactStatus) :
    publicInterestCoordination.expected o c g = .established ↔
      o = .established ∧ c = .established ∧ g = .established := by
  simp only [publicInterestCoordination, FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-! ## 第五章 律师协会（第 47–50 条） -/

/-- 第 47 条律师协会三级设立架构枚举。 -/
@[legal_model, legal_non_action] inductive BarAssociationTier where
  | national | provincial | prefectureCity
  deriving DecidableEq, Repr

@[legal_model] def barAssociationTiers : LegalModel (List BarAssociationTier) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 47 "2"
        "全国设立中华全国律师协会，省、自治区、直辖市设立地方律师协会，设区的市根据需要可以设立地方律师协会。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 47 "1"
        "律师协会是社会团体法人，是律师的自律性组织。", .relatedProvision, "律师协会的法人性质与自律定位。"⟩]
     conclusion := "全国与省级应当设立律师协会，设区的市根据需要可以设立（区别于《公证法》第 4 条未设市级公证协会）。"
     scopeNote := "仅核设立层级与必设/可设区分。" },
   [.national, .provincial, .prefectureCity]⟩

@[legal_model] def barAssociationTiersTerms :
    LegalModel.EnumerationMapping barAssociationTiers :=
  { entries := [
      ("全国设立中华全国律师协会", [.national]),
      ("省、自治区、直辖市设立地方律师协会", [.provincial]),
      ("设区的市根据需要可以设立地方律师协会", [.prefectureCity])] }

@[legal_model] def barAssociationSetup : LegalModel (BarAssociationTier → FactStatus → FactStatus) :=
  ⟨{ source := barAssociationTiers.reading.source
     methods := [.literal]
     supporting := barAssociationTiers.reading.supporting
     conclusion := "全国与省级无条件依法设立；设区的市需结合当地实际需要设立。"
     scopeNote := "是否具备当地需要为外部裁量事实。"
     externalFacts := ["设区的市是否具备设立地方律师协会的需要。"] },
   fun tier localNeed =>
     match tier with
     | .national | .provincial => .established
     | .prefectureCity => localNeed⟩

theorem bar_association_setup_iff (t : BarAssociationTier) (n : FactStatus) :
    barAssociationSetup.expected t n = .established ↔
      t = .national ∨ t = .provincial ∨ (t = .prefectureCity ∧ n = .established) := by
  cases t <;> simp [barAssociationSetup]

/-- 第 48 条全国与地方律师协会章程制定、备案及不抵触规则。 -/
@[legal_model] structure BarCharterFacts where
  isNational : FactStatus
  adoptedByMemberCongress : FactStatus
  filedWithCorrespondingJusticeAdmin : FactStatus
  conflictsWithNationalCharter : FactStatus

@[legal_model] def barCharterValidity : LegalModel (BarCharterFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 48 "1"
        "全国律师协会章程由全国会员代表大会制定，报国务院司法行政部门备案。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 48 "2"
        "地方律师协会章程由地方会员代表大会制定，报同级司法行政部门备案。地方律师协会章程不得与全国律师协会章程相抵触。",
        .relatedProvision, "地方章程备案及对全国章程的从属不抵触规则。"⟩]
     conclusion := "全国与地方章程均须经本级会员代表大会制定并报同级司法行政部门备案；地方章程还不得与全国章程相抵触。"
     scopeNote := "仅核制定主体、备案程序与位阶不抵触，不替代章程实体合法性审查。"
     externalFacts := ["是否全国律协、是否经会员代表大会制定、是否报同级司法行政部门备案、是否与全国章程抵触。"] },
   fun f =>
     let base := f.adoptedByMemberCongress.and f.filedWithCorrespondingJusticeAdmin
     match f.isNational with
     | .established => base
     | .negated => base.and f.conflictsWithNationalCharter.not
     | .undetermined => .undetermined⟩

theorem bar_charter_validity_iff (f : BarCharterFacts) :
    barCharterValidity.expected f = .established ↔
      f.adoptedByMemberCongress = .established ∧
      f.filedWithCorrespondingJusticeAdmin = .established ∧
      (f.isNational = .established ∨
       (f.isNational = .negated ∧ f.conflictsWithNationalCharter = .negated)) := by
  cases h : f.isNational <;>
    simp [barCharterValidity, h, FactStatus.and_eq_established_iff, fs_not_eq_established, and_assoc]

/-- 第 49 条律师与律师事务所的强制双重会员资格。 -/
@[legal_model] def dualBarMembership : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 49 "1"
        "律师、律师事务所应当加入所在地的地方律师协会。加入地方律师协会的律师、律师事务所，同时是全国律师协会的会员。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 49 "2"
        "律师协会会员享有律师协会章程规定的权利，履行律师协会章程规定的义务。",
        .relatedProvision, "会员依章程享有权利与履行义务。"⟩]
     conclusion := "律师和律师事务所依法须加入所在地地方律协，一旦加入即自动同时取得全国律师协会会员身份。"
     scopeNote := "输出（是否满足强制入会义务，是否同时取得全国律协会员身份）。"
     externalFacts := ["主体是否为执业律师或律所、是否已加入所在地地方律师协会。"] },
   fun isLawyerOrFirm joinedLocalBar =>
     (isLawyerOrFirm.and joinedLocalBar, isLawyerOrFirm.and joinedLocalBar)⟩

theorem dual_bar_membership_iff (s j : FactStatus) :
    dualBarMembership.expected s j = (.established, .established) ↔
      s = .established ∧ j = .established := by
  simp only [dualBarMembership, Prod.mk.injEq, FactStatus.and_eq_established_iff, and_self]

/-- 第 50 条律师协会八项法定职责枚举及行业规范不抵触上位法规则。 -/
@[legal_model, legal_non_action] inductive BarDuty where
  | protectPractice | exchangeExperience | formulateNormsAndDiscipline | trainingAndAssessment
  | manageInternship | rewardAndDiscipline | handleComplaintsAndAppeals | otherStatutoryDuties
  deriving DecidableEq, Repr

@[legal_model] def barDuties : LegalModel (List BarDuty) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 50 "1"
        "律师协会应当履行下列职责："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 50 "1.1"
        "（一）保障律师依法执业，维护律师的合法权益；", .relatedProvision, "维权保障。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 50 "1.2"
        "（二）总结、交流律师工作经验；", .relatedProvision, "经验交流。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 50 "1.3"
        "（三）制定行业规范和惩戒规则；", .relatedProvision, "制定规范与惩戒规则。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 50 "1.4"
        "（四）组织律师业务培训和职业道德、执业纪律教育，对律师的执业活动进行考核；", .relatedProvision, "培训教育考核。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 50 "1.5"
        "（五）组织管理申请律师执业人员的实习活动，对实习人员进行考核；", .relatedProvision, "实习管理考核。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 50 "1.6"
        "（六）对律师、律师事务所实施奖励和惩戒；", .relatedProvision, "奖惩。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 50 "1.7"
        "（七）受理对律师的投诉或者举报，调解律师执业活动中发生的纠纷，受理律师的申诉；", .relatedProvision, "投诉举报调解申诉。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 50 "1.8"
        "（八）法律、行政法规、规章以及律师协会章程规定的其他职责。", .relatedProvision, "其他法定与章程职责。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 50 "2"
        "律师协会制定的行业规范和惩戒规则，不得与有关法律、行政法规、规章相抵触。",
        .relatedProvision, "行业规范与惩戒规则的合法性边界。"⟩]
     conclusion := "明列律师协会八项法定职责，并确立行业规范与惩戒规则不得与法律、行政法规、规章相抵触的位阶红线。"
     scopeNote := "仅核职责范围与规范层级不抵触，不替代具体惩戒程序的合法性审查。" },
   [.protectPractice, .exchangeExperience, .formulateNormsAndDiscipline, .trainingAndAssessment,
    .manageInternship, .rewardAndDiscipline, .handleComplaintsAndAppeals, .otherStatutoryDuties]⟩

@[legal_model] def barDutiesTerms : LegalModel.EnumerationMapping barDuties :=
  { entries := [
      ("保障律师依法执业，维护律师的合法权益", [.protectPractice]),
      ("总结、交流律师工作经验", [.exchangeExperience]),
      ("制定行业规范和惩戒规则", [.formulateNormsAndDiscipline]),
      ("组织律师业务培训和职业道德、执业纪律教育，对律师的执业活动进行考核", [.trainingAndAssessment]),
      ("组织管理申请律师执业人员的实习活动，对实习人员进行考核", [.manageInternship]),
      ("对律师、律师事务所实施奖励和惩戒", [.rewardAndDiscipline]),
      ("受理对律师的投诉或者举报，调解律师执业活动中发生的纠纷，受理律师的申诉", [.handleComplaintsAndAppeals]),
      ("法律、行政法规、规章以及律师协会章程规定的其他职责", [.otherStatutoryDuties])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

@[legal_model] def barRuleHierarchyValid :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 50 "2"
        "律师协会制定的行业规范和惩戒规则，不得与有关法律、行政法规、规章相抵触。"
     methods := [.literal]
     conclusion := "律师协会制定的行业规范与惩戒规则须同时排除与法律、行政法规、规章三类上位规范的抵触。"
     scopeNote := "任一抵触状态未查明时返回未定。"
     externalFacts := ["是否与有关法律抵触、是否与行政法规抵触、是否与规章抵触。"] },
   fun conflictsLaw conflictsAdminReg conflictsMinistryRule =>
     FactStatus.all [conflictsLaw.not, conflictsAdminReg.not, conflictsMinistryRule.not]⟩

theorem bar_duties_and_hierarchy_iff (l r m : FactStatus) :
    barRuleHierarchyValid.expected l r m = .established ↔
      l = .negated ∧ r = .negated ∧ m = .negated := by
  simp only [barRuleHierarchyValid, FactStatus.all, FactStatus.and_eq_established_iff,
    fs_not_eq_established, and_true]

/-! ## 匿名回归检验 -/

example : (defenseMeetingRight.expected ⟨.established, .established, .established,
    .negated, .established, .established⟩).1 = .established := by decide
example : (defenseMeetingRight.expected ⟨.established, .established, .negated,
    .established, .negated, .established⟩).1 = .negated := by decide
example : barCharterValidity.expected ⟨.negated, .established, .established, .established⟩ =
    .negated := by decide
example : barAssociationSetup.expected .prefectureCity .negated = .negated := by decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem lawyer_business_authorization_tristate_iff (isLawyer : FactStatus)
    (k : LawyerBusinessKind) (e a : FactStatus) :
    (isLawyer ≠ .established → businessAuthorization.expected isLawyer k e a = .undetermined) ∧
    (businessAuthorization.expected .established k e a = .negated ↔
      match k with
      | .criminalDefenseAndVictimAgency => e = .negated ∧ a = .negated
      | .consultationAndDrafting => False
      | _ => e = .negated) := by
  constructor
  · intro hne
    cases isLawyer
    · exact absurd rfl hne
    · rfl
    · rfl
  · cases k <;> simp [businessAuthorization, FactStatus.or_eq_negated_iff]

theorem legal_counsel_duty_negated_iff (f : LegalCounselFacts) :
    (legalCounselDuty.expected f = .negated ↔
      f.servesAsLegalCounsel = .established ∧
      (f.followsAgreement = .negated ∨
       f.providesOpinionsOrDocumentsOrRepresentation = .negated ∨
       f.safeguardsClientRights = .negated)) ∧
    (f.servesAsLegalCounsel ≠ .established → legalCounselDuty.expected f = .undetermined) := by
  constructor
  · cases hs : f.servesAsLegalCounsel <;>
      simp [legalCounselDuty, hs, FactStatus.all, FactStatus.and_eq_negated_iff]
  · intro hne
    cases hs : f.servesAsLegalCounsel
    · exact absurd hs hne
    · simp [legalCounselDuty, hs]
    · simp [legalCounselDuty, hs]

theorem agent_within_authority_negated_iff (l nl w s : FactStatus) :
    agentWithinAuthority.expected l nl w s = .negated ↔
      (l = .negated ∧ nl = .negated) ∨ w = .negated ∨ s = .negated := by
  simp [agentWithinAuthority, FactStatus.all,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem defense_counsel_duty_negated_iff (f : DefenseCounselFacts) :
    (defenseCounselDuty.expected f = .negated ↔
      f.isDefender = .established ∧
      (f.basedOnFactsAndLaw = .negated ∨
       f.presentsExculpatoryOrMitigatingMaterials = .negated ∨
       f.safeguardsProceduralAndLawfulRights = .negated)) ∧
    (f.isDefender ≠ .established → defenseCounselDuty.expected f = .undetermined) := by
  constructor
  · cases hd : f.isDefender <;>
      simp [defenseCounselDuty, hd, FactStatus.all, FactStatus.and_eq_negated_iff]
  · intro hne
    cases hd : f.isDefender
    · exact absurd hd hne
    · simp [defenseCounselDuty, hd]
    · simp [defenseCounselDuty, hd]

theorem engagement_termination_tristate_iff (acc jc : FactStatus)
    (g : LawyerRefusalGround → FactStatus) :
    (engagementTermination.expected acc jc g).1 = acc ∧
    ((engagementTermination.expected acc jc g).2 = .established ↔
      acc = .established ∧
      (jc = .established ∨ ∃ r : LawyerRefusalGround, g r = .established)) ∧
    ((engagementTermination.expected acc jc g).2 = .negated ↔
      acc = .negated ∨ (jc = .negated ∧ ∀ r : LawyerRefusalGround, g r = .negated)) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [engagementTermination, lawyerRefusalGrounds, List.map, List.foldr,
      FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, reduceCtorEq, or_false]
    constructor
    · rintro ⟨hacc, hjc | h1 | h2 | h3⟩
      · exact ⟨hacc, Or.inl hjc⟩
      · exact ⟨hacc, Or.inr ⟨.unlawfulMatter, h1⟩⟩
      · exact ⟨hacc, Or.inr ⟨.illegalUseOfService, h2⟩⟩
      · exact ⟨hacc, Or.inr ⟨.concealedMaterialFacts, h3⟩⟩
    · rintro ⟨hacc, hjc | ⟨r, hr⟩⟩
      · exact ⟨hacc, Or.inl hjc⟩
      · cases r
        · exact ⟨hacc, Or.inr (Or.inl hr)⟩
        · exact ⟨hacc, Or.inr (Or.inr (Or.inl hr))⟩
        · exact ⟨hacc, Or.inr (Or.inr (Or.inr hr))⟩
  · simp only [engagementTermination, lawyerRefusalGrounds, List.map, List.foldr,
      FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, and_true]
    constructor
    · rintro (hacc | ⟨hjc, h1, h2, h3⟩)
      · exact Or.inl hacc
      · right
        refine ⟨hjc, fun r => ?_⟩
        cases r <;> assumption
    · rintro (hacc | ⟨hjc, hall⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨hjc, hall .unlawfulMatter, hall .illegalUseOfService,
          hall .concealedMaterialFacts⟩

theorem defense_meeting_right_tristate_iff (f : DefenseMeetingFacts) :
    ((defenseMeetingRight.expected f).1 = .negated ↔
      f.isDefender = .negated ∨
      f.hasLawyerCertificate = .negated ∨
      f.hasFirmLetter = .negated ∨
      (f.hasPowerOfAttorney = .negated ∧ f.hasLegalAidLetter = .negated) ∨
      f.inCustodyOrSurveillance = .negated) ∧
    (defenseMeetingRight.expected f).2 = f.isDefender := by
  refine ⟨?_, rfl⟩
  simp [defenseMeetingRight, FactStatus.all,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem dossier_access_right_negated_iff (d p : FactStatus) :
    dossierAccessRight.expected d p = .negated ↔ d = .negated ∨ p = .negated := by
  simp [dossierAccessRight, FactStatus.and_eq_negated_iff]

theorem debate_defense_protection_negated_iff (a d : FactStatus) :
    debateDefenseProtection.expected a d = .negated ↔ a = .negated ∧ d = .negated := by
  simp [debateDefenseProtection, FactStatus.or_eq_negated_iff]

theorem conflict_of_interest_art42_negated_iff (f : ConflictOfInterestFacts) :
    (conflictOfInterestProhibited.expected f = .negated ↔
      f.isLawyer = .established ∧
      f.representsBothSidesInSameCase = .negated ∧
      f.conflictWithSelf = .negated ∧
      f.conflictWithCloseRelative = .negated) ∧
    (f.isLawyer ≠ .established → conflictOfInterestProhibited.expected f = .undetermined) := by
  constructor
  · cases hl : f.isLawyer <;>
      simp [conflictOfInterestProhibited, hl, FactStatus.or_eq_negated_iff]
  · intro hne
    cases hl : f.isLawyer
    · exact absurd hl hne
    · simp [conflictOfInterestProhibited, hl]
    · simp [conflictOfInterestProhibited, hl]

theorem prohibited_practice_art43_negated_iff (isLawyer : FactStatus)
    (act : ProhibitedPracticeAct → FactStatus) :
    (practiceProhibitionHit.expected isLawyer act = .negated ↔
      isLawyer = .established ∧ ∀ a : ProhibitedPracticeAct, act a = .negated) ∧
    (isLawyer ≠ .established → practiceProhibitionHit.expected isLawyer act = .undetermined) := by
  constructor
  · cases isLawyer
    · simp only [practiceProhibitionHit, prohibitedPracticeActs, List.map, List.foldr,
        FactStatus.or_eq_negated_iff, and_true, true_and]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ a
        cases a <;> assumption
      · intro hall
        exact ⟨hall _, hall _, hall _, hall _, hall _, hall _, hall _, hall _⟩
    · simp [practiceProhibitionHit]
    · simp [practiceProhibitionHit]
  · intro hne
    cases isLawyer
    · exact absurd rfl hne
    · rfl
    · rfl

theorem post_departure_ban_art44_negated_iff (f : PostDepartureFacts) (endDay : Ymd)
    (hvalid : f.departureDate.valid = true ∧ f.actDate.valid = true ∧
      f.actDate.lt f.departureDate = false)
    (hend : calendarPeriodEnd f.departureDate (.years 2) = .determined endDay) :
    (postDepartureRule.expected f).1 = .negated ↔
      f.isLawyer = .negated ∨
      f.formerJudgeOrProsecutor = .negated ∨
      f.actDate.le endDay = false ∨
      f.litigationAgentOrDefender = .negated := by
  rcases hvalid with ⟨hd, ha, hlt⟩
  simp [postDepartureRule, hd, ha, hlt, hend, FactStatus.all,
    FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

theorem post_departure_para2_tristate_iff (f : PostDepartureFacts) :
    ((postDepartureRule.expected f).2 = .established ↔
      f.formerJudicialOrAdminStaffResignedOrRetired = .negated ∨
      f.compliesWithCivilServantPostLeaveRules = .established) ∧
    ((postDepartureRule.expected f).2 = .negated ↔
      f.formerJudicialOrAdminStaffResignedOrRetired = .established ∧
      f.compliesWithCivilServantPostLeaveRules = .negated) := by
  simp [postDepartureRule, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem legal_aid_obligation_negated_iff (s a m r : FactStatus) :
    legalAidObligation.expected s a m r = .negated ↔
      s = .negated ∨ a = .negated ∨ m = .negated ∨ r = .negated := by
  simp [legalAidObligation, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem public_interest_coordination_negated_iff (o c g : FactStatus) :
    publicInterestCoordination.expected o c g = .negated ↔
      o = .negated ∨ c = .negated ∨ g = .negated := by
  simp [publicInterestCoordination, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem bar_association_setup_tristate_eq (t : BarAssociationTier) (n : FactStatus) :
    barAssociationSetup.expected t n =
      match t with
      | .national | .provincial => .established
      | .prefectureCity => n := by
  cases t <;> rfl

theorem bar_charter_validity_negated_iff (f : BarCharterFacts) :
    (barCharterValidity.expected f = .negated ↔
      (f.isNational = .established ∧
        (f.adoptedByMemberCongress = .negated ∨ f.filedWithCorrespondingJusticeAdmin = .negated)) ∨
      (f.isNational = .negated ∧
        (f.adoptedByMemberCongress = .negated ∨
         f.filedWithCorrespondingJusticeAdmin = .negated ∨
         f.conflictsWithNationalCharter = .established))) ∧
    (f.isNational = .undetermined → barCharterValidity.expected f = .undetermined) := by
  constructor
  · cases hn : f.isNational <;>
      simp [barCharterValidity, hn, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
        or_assoc]
  · intro hu
    simp [barCharterValidity, hu]

theorem dual_bar_membership_tristate_iff (s j : FactStatus) :
    (dualBarMembership.expected s j).1 = (dualBarMembership.expected s j).2 ∧
    ((dualBarMembership.expected s j).1 = .established ↔ s = .established ∧ j = .established) ∧
    ((dualBarMembership.expected s j).1 = .negated ↔ s = .negated ∨ j = .negated) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [dualBarMembership, FactStatus.and_eq_established_iff]
  · simp [dualBarMembership, FactStatus.and_eq_negated_iff]

theorem bar_duties_and_hierarchy_negated_iff (l r m : FactStatus) :
    barRuleHierarchyValid.expected l r m = .negated ↔
      l = .established ∨ r = .established ∨ m = .established := by
  simp [barRuleHierarchyValid, FactStatus.all,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

end CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPracticeAndBar
