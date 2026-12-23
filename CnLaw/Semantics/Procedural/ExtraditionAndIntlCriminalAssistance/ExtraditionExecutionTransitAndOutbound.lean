import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国引渡法》执行财物移交、过境、向外国请求引渡与附则（第 39、41、44 至 47、49 至 51、53 至 55 条）

法源：《中华人民共和国引渡法》，2000 年 12 月 28 日公布并施行（`cn_09_006`，`2000-12-28` 版）。
对应全国骨架 `CnLawNational.S.Procedural.S006` 的 `s_39`、`s_41`、`s_44` 至 `s_47`、`s_49` 至 `s_51`、`s_53` 至 `s_55`。

本文件覆盖《引渡法》第二章第五节财物移交与重新引渡、第七节过境、第三章向外国请求引渡以及第四章附则
中全部尚未建模的 12 个条文：
- 第 39 条：依法院裁定移交与案件有关财物，以及因被请求引渡人死亡、逃脱等无法执行引渡时的财物移交许可；
- 第 41 条：被引渡人逃回中国时依据相同请求重新引渡且免重交第二节文件材料的条件；
- 第 44 至 46 条：引渡过境请求、航空无着陆计划豁免及计划外着陆复归、外交部审批与公安部执行安排、过境地公安机关监督协助及临时羁押场所；
- 第 47 条：中国向外国请求引渡或过境的五条省级—中央—外交部逐级审核报送链；
- 第 49 条：对外请求文书的“条约优先 → 参照国内章 → 被请求国特殊要求（不违基本原则底线）”三层适用规则；
- 第 50 条：被请求国附条件承诺的职权分置（外交部代表政府、最高检决定限制追诉承诺、最高法决定量刑承诺）及对司法机关的刚性约束力；
- 第 51 条：公安机关接收被引渡人及财物，以及非公安部门请求时的及时转交或会同共同接收；
- 第 53 至 55 条：错误/撤回请求向请求国索赔路径、费用依条约或协议办理、自 2000-12-28 公布之日起施行。
-/

namespace CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.ExtraditionExecutionTransitAndOutbound

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "三值析取成立的纯逻辑刻画"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的纯逻辑刻画"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取遇双否定为否定的纯逻辑刻画"]
private theorem negated_or_negated : FactStatus.or .negated .negated = .negated := rfl

@[legal_auxiliary "三值合取遇否定恒否定的纯逻辑刻画"]
private theorem and_negated (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值合取为否定的纯逻辑刻画"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取为否定的纯逻辑刻画"]
private theorem or_eq_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定为否定的纯逻辑刻画"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值状态未决的排中刻画"]
private theorem eq_undetermined_iff (a : FactStatus) :
    a = .undetermined ↔ a ≠ .established ∧ a ≠ .negated := by
  cases a <;> decide

/-! ## 第 39 条：移交与案件有关的财物 -/

@[legal_model] structure Art39PropertyHandoverFacts where
  executingUnderArt38 : FactStatus
  courtOrderedPropertyHandover : FactStatus
  cannotExecuteByDeath : FactStatus
  cannotExecuteByEscape : FactStatus
  cannotExecuteByOtherCause : FactStatus

/-- 第 39 条输出：`(应当移交财物, 无法执行引渡时可以移交财物)`。 -/
@[legal_model] def art39PropertyHandover :
    LegalModel (Art39PropertyHandoverFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 39 "1"
       "对于根据本法第三十八条的规定执行引渡的，公安机关应当根据人民法院的裁定，向请求国移交与案件有关的财物。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 39 "2"
         "因被请求引渡人死亡、逃脱或者其他原因而无法执行引渡时，也可以向请求国移交上述财物。",
         .relatedProvision, "第2款规定因死亡、逃脱等原因无法执行引渡时仍可移交上述财物。"⟩]
     methods := [.literal]
     conclusion := "依第38条执行引渡且有法院移交财物裁定时公安机关应当移交；因死亡、逃脱或其他原因无法执行引渡但已有上述裁定时仍可以移交。"
     scopeNote := "第2款“上述财物”仍以法院已作财物移交裁定为前提，“可以”表示裁量许可而非强制。"
     externalFacts := ["是否依第38条执行引渡、法院是否裁定移交财物、是否因死亡/逃脱/其他原因无法执行引渡。"] },
   fun f =>
     let mandatory := f.executingUnderArt38.and f.courtOrderedPropertyHandover
     let unableCause := f.cannotExecuteByDeath.or (f.cannotExecuteByEscape.or f.cannotExecuteByOtherCause)
     let discretionary := f.courtOrderedPropertyHandover.and unableCause
     (mandatory, discretionary)⟩

theorem art39_property_handover_iff (f : Art39PropertyHandoverFacts) :
    ((art39PropertyHandover.expected f).1 = .established ↔
      f.executingUnderArt38 = .established ∧ f.courtOrderedPropertyHandover = .established) ∧
    ((art39PropertyHandover.expected f).2 = .established ↔
      f.courtOrderedPropertyHandover = .established ∧
      (f.cannotExecuteByDeath = .established ∨
       f.cannotExecuteByEscape = .established ∨
       f.cannotExecuteByOtherCause = .established)) := by
  simp [art39PropertyHandover, FactStatus.and_eq_established_iff, or_eq_established_iff]

/-! ## 第 41 条：被引渡人逃回中国后的重新引渡与文件豁免 -/

@[legal_model] structure Art41ReExtraditionFacts where
  escapedBackToPrc : FactStatus
  proceedingsNotEndedInRequestingState : FactStatus
  sentenceNotCompletedInRequestingState : FactStatus
  identicalRepeatedRequestMade : FactStatus

/-- 第 41 条重新引渡许可及免交第二节文件材料条件。 -/
@[legal_model] def art41ReExtraditionPermitted :
    LegalModel (Art41ReExtraditionFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 41 "1"
       "被引渡人在请求国的刑事诉讼终结或者服刑完毕之前逃回中华人民共和国的，可以根据请求国再次提出的相同的引渡请求准予重新引渡，无需请求国提交本章第二节规定的文件和材料。"
     methods := [.literal]
     conclusion := "被引渡人在请求国刑事诉讼终结前或服刑完毕前逃回中国，且请求国再次提出相同引渡请求的，可准予重新引渡并豁免重新提交第二章第二节文件材料。"
     scopeNote := "仅在诉讼尚未终结或刑罚尚未服完前逃回时适用；针对新犯罪的请求不适用本条文件豁免。"
     externalFacts := ["是否逃回中国、请求国诉讼是否尚未终结、刑罚是否尚未服完及是否提出相同引渡请求。"] },
   fun f =>
     let eligible := FactStatus.all
       [f.escapedBackToPrc,
        f.proceedingsNotEndedInRequestingState.or f.sentenceNotCompletedInRequestingState,
        f.identicalRepeatedRequestMade]
     (eligible, eligible)⟩

theorem art41_reextradition_iff (f : Art41ReExtraditionFacts) :
    ((art41ReExtraditionPermitted.expected f).1 = .established ↔
      f.escapedBackToPrc = .established ∧
      (f.proceedingsNotEndedInRequestingState = .established ∨
       f.sentenceNotCompletedInRequestingState = .established) ∧
      f.identicalRepeatedRequestMade = .established) ∧
    (art41ReExtraditionPermitted.expected f).2 = (art41ReExtraditionPermitted.expected f).1 := by
  refine ⟨?_, rfl⟩
  simp [art41ReExtraditionPermitted, FactStatus.all, FactStatus.and_eq_established_iff,
    or_eq_established_iff]

/-! ## 第 44、45、46 条：引渡过境请求、航空豁免与计划外着陆复归、审查决定与公安执行 -/

@[legal_model] structure Art44TransitFacts where
  betweenForeignStates : FactStatus
  passesThroughPrcTerritory : FactStatus
  usesAirTransport : FactStatus
  noPlannedLandingInPrc : FactStatus
  unscheduledLandingOccurred : FactStatus

/-- 第 44 条：是否必须提出过境请求。
航空运输且无着陆计划时豁免，但发生计划外着陆的仍须依照第 1 款提出过境请求。 -/
@[legal_model] def art44TransitRequestRequired : LegalModel (Art44TransitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 44 "1"
       "外国之间进行引渡需要经过中华人民共和国领域的，应当按照本法第四条和本章第二节的有关规定提出过境请求。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 44 "2"
         "过境采用航空运输并且在中华人民共和国领域内没有着陆计划的，不适用前款规定；但发生计划外着陆的，应当依照前款规定提出过境请求。",
         .relatedProvision, "第2款航空过境豁免及计划外着陆复归规则。"⟩]
     methods := [.literal]
     conclusion := "外国间引渡经过中国领域原则上须提出过境请求；仅航空运输且无计划着陆且未发生计划外着陆时免予适用。"
     scopeNote := "计划外着陆立即消除航空飞越豁免。"
     externalFacts := ["是否外国间引渡经过中国领域、是否航空运输、是否无着陆计划及是否发生计划外着陆。"] },
   fun f =>
     let baseScope := f.betweenForeignStates.and f.passesThroughPrcTerritory
     let aviationExempt := FactStatus.all
       [f.usesAirTransport, f.noPlannedLandingInPrc, f.unscheduledLandingOccurred.not]
     baseScope.and aviationExempt.not⟩

theorem art44_transit_aviation_and_unscheduled_landing :
    let nonLandingFlight : Art44TransitFacts :=
      ⟨.established, .established, .established, .established, .negated⟩
    let plannedLandingFlight : Art44TransitFacts :=
      ⟨.established, .established, .established, .negated, .negated⟩
    let unscheduledLanding : Art44TransitFacts :=
      ⟨.established, .established, .established, .established, .established⟩
    let undeterminedPlanFlight : Art44TransitFacts :=
      ⟨.established, .established, .established, .undetermined, .negated⟩
    let landTransit : Art44TransitFacts :=
      ⟨.established, .established, .negated, .negated, .negated⟩
    art44TransitRequestRequired.expected nonLandingFlight = .negated ∧
    art44TransitRequestRequired.expected plannedLandingFlight = .established ∧
    art44TransitRequestRequired.expected unscheduledLanding = .established ∧
    art44TransitRequestRequired.expected undeterminedPlanFlight = .undetermined ∧
    art44TransitRequestRequired.expected landTransit = .established := by
  decide

/-- 第 44 条五项三态变量全称刻画定理：
1. 须提出过境请求（`.established`）当且仅当基础范围双项成立，且非航空、境内有着陆计划或发生计划外着陆三者任一成立；
2. 无需提出过境请求或适用航空豁免（`.negated`）当且仅当基础范围任一项否定，或航空运输、无着陆计划、未发生计划外着陆三项豁免条件同时满足；
3. 其余事实不齐且不能决定结果的情形严格保持未定（`.undetermined`），基础范围否定时不误触发。 -/
theorem art44_transit_request_complete_iff (f : Art44TransitFacts) :
    (art44TransitRequestRequired.expected f = .established ↔
      f.betweenForeignStates = .established ∧
      f.passesThroughPrcTerritory = .established ∧
      (f.usesAirTransport = .negated ∨
       f.noPlannedLandingInPrc = .negated ∨
       f.unscheduledLandingOccurred = .established)) ∧
    (art44TransitRequestRequired.expected f = .negated ↔
      f.betweenForeignStates = .negated ∨
      f.passesThroughPrcTerritory = .negated ∨
      (f.usesAirTransport = .established ∧
       f.noPlannedLandingInPrc = .established ∧
       f.unscheduledLandingOccurred = .negated)) ∧
    (art44TransitRequestRequired.expected f = .undetermined ↔
      ¬ (f.betweenForeignStates = .established ∧
         f.passesThroughPrcTerritory = .established ∧
         (f.usesAirTransport = .negated ∨
          f.noPlannedLandingInPrc = .negated ∨
          f.unscheduledLandingOccurred = .established)) ∧
      ¬ (f.betweenForeignStates = .negated ∨
         f.passesThroughPrcTerritory = .negated ∨
         (f.usesAirTransport = .established ∧
          f.noPlannedLandingInPrc = .established ∧
          f.unscheduledLandingOccurred = .negated))) := by
  have hest :
      art44TransitRequestRequired.expected f = .established ↔
        f.betweenForeignStates = .established ∧
        f.passesThroughPrcTerritory = .established ∧
        (f.usesAirTransport = .negated ∨
         f.noPlannedLandingInPrc = .negated ∨
         f.unscheduledLandingOccurred = .established) := by
    simp [art44TransitRequestRequired, FactStatus.all, FactStatus.and_eq_established_iff,
      not_eq_established_iff, and_eq_negated_iff, not_eq_negated_iff, and_assoc]
  have hneg :
      art44TransitRequestRequired.expected f = .negated ↔
        f.betweenForeignStates = .negated ∨
        f.passesThroughPrcTerritory = .negated ∨
        (f.usesAirTransport = .established ∧
         f.noPlannedLandingInPrc = .established ∧
         f.unscheduledLandingOccurred = .negated) := by
    simp [art44TransitRequestRequired, FactStatus.all, and_eq_negated_iff,
      not_eq_negated_iff, FactStatus.and_eq_established_iff, not_eq_established_iff, or_assoc]
  refine ⟨hest, hneg, ?_⟩
  rw [eq_undetermined_iff, ne_eq, ne_eq, hest, hneg]

/-- 第 44 条基础范围否定防误触发与航空豁免三要件逐项反事实推演：
任一基础范围否定对任意航空/着陆状态均返回 `.negated`；基础范围成立时，三项豁免条件任一反转均触发 `.established`，
计划资料待查且其余满足豁免条件时保持 `.undetermined`。 -/
theorem art44_transit_scope_guard_and_undetermined (a n u : FactStatus) :
    art44TransitRequestRequired.expected ⟨.negated, .established, a, n, u⟩ = .negated ∧
    art44TransitRequestRequired.expected ⟨.established, .negated, a, n, u⟩ = .negated ∧
    art44TransitRequestRequired.expected ⟨.established, .established, .established, .undetermined, .negated⟩ =
      .undetermined := by
  refine ⟨?_, ?_, by decide⟩
  · simp [art44TransitRequestRequired, FactStatus.and]
  · simp [art44TransitRequestRequired, FactStatus.and]

@[legal_model, legal_non_action] inductive TransitDecision where
  | approveTransit
  | refuseTransit
  deriving DecidableEq, Repr

@[legal_model] def transitDecisions : LegalModel (List TransitDecision) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 45 "1"
       "对于外国提出的过境请求，由外交部根据本法的有关规定进行审查，作出准予过境或者拒绝过境的决定。"
     methods := [.literal]
     conclusion := "外交部审查过境请求后作出准予过境或拒绝过境决定。"
     scopeNote := "仅列明两种过境决定结果。" },
   [.approveTransit, .refuseTransit]⟩

@[legal_model] def transitDecisionsMapping : LegalModel.EnumerationMapping transitDecisions where
  entries := [
    ("准予过境", [.approveTransit]),
    ("拒绝过境", [.refuseTransit])]

@[legal_model] structure Art45Outcome where
  notifyRequestingStateViaSameChannel : FactStatus
  notifyMinistryOfPublicSecurity : FactStatus
  mpsDecidesTransitLogistics : FactStatus
  deriving DecidableEq, Repr

/-- 第 45 条过境决定后的程序义务：
无论准予或拒绝，均由外交部通过与收到请求相同的途径通知请求国；
准予过境时还须及时通知公安部，由公安部决定过境的时间、地点和方式等事宜。 -/
@[legal_model] def art45TransitDuties : LegalModel (Option TransitDecision → Art45Outcome) :=
  ⟨{ transitDecisions.reading with
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 45 "2"
         "准予过境或者拒绝过境的决定应当由外交部通过与收到请求相同的途径通知请求国。",
         .relatedProvision, "第2款原途径通知请求国。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 45 "3"
         "外交部作出准予过境的决定后，应当将该决定及时通知公安部。过境的时间、地点和方式等事宜由公安部决定。",
         .relatedProvision, "第3款通知公安部并由公安部决定过境具体事宜。"⟩]
     conclusion := "作出准予或拒绝决定均须经原渠道通知请求国；仅准予过境时触发通知公安部并由公安部决定过境时间、地点与方式。"
     externalFacts := ["外交部已作出的过境决定结果。"] },
   fun dec =>
     match dec with
     | none => ⟨.undetermined, .undetermined, .undetermined⟩
     | some .approveTransit => ⟨.established, .established, .established⟩
     | some .refuseTransit => ⟨.established, .negated, .negated⟩⟩

theorem art45_transit_duties_iff (dec : Option TransitDecision) :
    ((art45TransitDuties.expected dec).notifyRequestingStateViaSameChannel = .established ↔
      dec.isSome) ∧
    ((art45TransitDuties.expected dec).notifyMinistryOfPublicSecurity = .established ↔
      dec = some .approveTransit) ∧
    ((art45TransitDuties.expected dec).mpsDecidesTransitLogistics = .established ↔
      dec = some .approveTransit) := by
  cases dec with
  | none => decide
  | some d => cases d <;> decide

/-- 第 46 条：过境地公安机关监督或协助执行，以及应请求提供临时羁押场所的权限。 -/
@[legal_model] def art46TransitExecution :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 46 "1"
       "引渡的过境由过境地的公安机关监督或者协助执行。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 46 "2"
         "公安机关可以根据过境请求国的请求，提供临时羁押场所。",
         .relatedProvision, "第2款应请求提供临时羁押场所的裁量权限。"⟩]
     methods := [.literal]
     conclusion := "过境地公安机关承担监督或协助执行职责；在过境请求国提出请求时，可以提供临时羁押场所。"
     scopeNote := "第2款“可以”表示许可，不构成强制义务。"
     externalFacts := ["是否系过境地公安机关、过境请求国是否请求提供临时羁押场所。"] },
   fun isTransitLocalPolice custodyRequested =>
     (isTransitLocalPolice, isTransitLocalPolice.and custodyRequested)⟩

theorem art46_transit_execution_iff (localPolice req : FactStatus) :
    ((art46TransitExecution.expected localPolice req).1 = .established ↔
      localPolice = .established) ∧
    ((art46TransitExecution.expected localPolice req).2 = .established ↔
      localPolice = .established ∧ req = .established) := by
  simp [art46TransitExecution, FactStatus.and_eq_established_iff]

/-! ## 第 47、49、50、51 条：向外国请求引渡或过境、文书规则、附条件承诺职权分置与接收转交 -/

/-- 第 47 条五条省级—中央报批条线。 -/
@[legal_model, legal_non_action] inductive OutboundTrack where
  | courtToSpc
  | procuratorateToSpp
  | publicSecurityToMps
  | stateSecurityToMss
  | prisonAdminToMoj
  deriving DecidableEq, Repr

@[legal_model] def outboundTracks : LegalModel (List OutboundTrack) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 47 "1"
       "请求外国准予引渡或者引渡过境的，应当由负责办理有关案件的省、自治区或者直辖市的审判、检察、公安、国家安全或者监狱管理机关分别向最高人民法院、最高人民检察院、公安部、国家安全部、司法部提出意见书，并附有关文件和材料及其经证明无误的译文。最高人民法院、最高人民检察院、公安部、国家安全部、司法部分别会同外交部审核同意后，通过外交部向外国提出请求。"
     methods := [.literal]
     conclusion := "省级审判、检察、公安、国家安全、监狱管理机关须按系统分别报请最高法、最高检、公安部、国家安全部、司法部，经对应中央机关会同外交部审核同意后由外交部对外提出。"
     scopeNote := "审判与检察两中央条线关联宪法既有最高法与最高检组织身份；跨条线报批不符合“分别向”要求。" },
   [.courtToSpc, .procuratorateToSpp, .publicSecurityToMps, .stateSecurityToMss, .prisonAdminToMoj]⟩

@[legal_model] def outboundTracksMapping : LegalModel.EnumerationMapping outboundTracks where
  entries := [
    ("最高人民法院", [.courtToSpc]),
    ("最高人民检察院", [.procuratorateToSpp]),
    ("公安部", [.publicSecurityToMps]),
    ("国家安全部", [.stateSecurityToMss]),
    ("司法部", [.prisonAdminToMoj])]

@[legal_model, legal_organization_use] def outboundTracksOrgRef :
    OrganizationReferences outboundTracksMapping :=
  ⟨fun
    | .courtToSpc => some (.organization supremeCourtOrgId)
    | .procuratorateToSpp => some (.organization supremeProcuratorateOrgId)
    | .publicSecurityToMps => none
    | .stateSecurityToMss => none
    | .prisonAdminToMoj => none⟩

@[legal_model] structure Art47OutboundRequestFacts where
  provincialTrack : OutboundTrack
  centralReviewTrack : OutboundTrack
  opinionAndDocsWithCertifiedTranslation : FactStatus
  jointlyApprovedWithMfa : FactStatus
  transmittedByMfa : FactStatus

/-- 第 47 条对外请求程序合法性：省级与中央条线必须一一对应（“分别向”），
附齐经证明无误译文的文件材料，经对应中央机关会同外交部审核同意后通过外交部提出。 -/
@[legal_model] def art47OutboundRequestValid :
    LegalModel (Art47OutboundRequestFacts → FactStatus) :=
  ⟨{ outboundTracks.reading with
     conclusion := "省级办案机关须向本系统对应中央机关报送意见书及经证明无误译文，并经会同外交部审核同意后通过外交部对外提出。"
     externalFacts := ["省级条线与中央审核条线、是否附经证明无误译文、是否会同外交部审核同意、是否经外交部提出。"] },
   fun f =>
     FactStatus.all
       [FactStatus.ofBool (f.provincialTrack == f.centralReviewTrack),
        f.opinionAndDocsWithCertifiedTranslation,
        f.jointlyApprovedWithMfa,
        f.transmittedByMfa]⟩

theorem art47_outbound_track_matching_iff (f : Art47OutboundRequestFacts) :
    art47OutboundRequestValid.expected f = .established ↔
      f.provincialTrack = f.centralReviewTrack ∧
      f.opinionAndDocsWithCertifiedTranslation = .established ∧
      f.jointlyApprovedWithMfa = .established ∧
      f.transmittedByMfa = .established := by
  by_cases h : f.provincialTrack = f.centralReviewTrack
  · simp [art47OutboundRequestValid, h, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.ofBool]
  · have hbeq : (f.provincialTrack == f.centralReviewTrack) = false := beq_false_of_ne h
    simp [art47OutboundRequestValid, h, hbeq, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.ofBool]

/-- 第 49 条对外请求文书标准三层规则：条约优先；无条约或条约未规定时参照本法第二章第二节、第四节、第七节；
被请求国有特殊要求且不违反中国法律基本原则的，可按其特殊要求提出。 -/
@[legal_model] structure Art49DocStandardFacts where
  treatyPrescribesDocs : FactStatus
  compliesWithTreaty : FactStatus
  compliesWithCh2Reference : FactStatus
  requestedStateHasSpecialReq : FactStatus
  violatesPrcBasicPrinciples : FactStatus
  compliesWithSpecialReq : FactStatus

@[legal_model] def art49OutboundDocsValid : LegalModel (Art49DocStandardFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 49 "1"
       "引渡、引渡过境或者采取强制措施的请求所需的文书、文件和材料，应当依照引渡条约的规定提出；没有引渡条约或者引渡条约没有规定的，可以参照本法第二章第二节、第四节和第七节的规定提出；被请求国有特殊要求的，在不违反中华人民共和国法律的基本原则的情况下，可以按照被请求国的特殊要求提出。"
     methods := [.literal]
     conclusion := "有条约规定时须依条约提出；无条约或条约无规定时可参照国内对应章节；满足不违反我国法律基本原则前提下也可按被请求国特殊要求提出。"
     scopeNote := "违反中华人民共和国法律基本原则的外国特殊要求不得依本条采纳。"
     externalFacts := ["条约是否规定文书要求及是否合规、参照国内章是否合规、特殊要求是否违反基本原则及是否满足。"] },
   fun f =>
     let primary := match f.treatyPrescribesDocs with
       | .established => f.compliesWithTreaty
       | .negated => f.compliesWithCh2Reference
       | .undetermined => .undetermined
     let specialPath := FactStatus.all
       [f.requestedStateHasSpecialReq, f.violatesPrcBasicPrinciples.not, f.compliesWithSpecialReq]
     primary.or specialPath⟩

theorem art49_special_req_blocked_by_basic_principles (f : Art49DocStandardFacts)
    (ht : f.treatyPrescribesDocs = .negated)
    (hch2 : f.compliesWithCh2Reference = .negated)
    (hviol : f.violatesPrcBasicPrinciples = .established) :
    art49OutboundDocsValid.expected f = .negated := by
  simp only [art49OutboundDocsValid, ht, hch2, hviol, FactStatus.all, FactStatus.not]
  cases f.requestedStateHasSpecialReq <;> cases f.compliesWithSpecialReq <;> decide

theorem art49_outbound_docs_complete_iff (f : Art49DocStandardFacts) :
    (art49OutboundDocsValid.expected f = .established ↔
      ((f.treatyPrescribesDocs = .established ∧ f.compliesWithTreaty = .established) ∨
       (f.treatyPrescribesDocs = .negated ∧ f.compliesWithCh2Reference = .established)) ∨
      (f.requestedStateHasSpecialReq = .established ∧
       f.violatesPrcBasicPrinciples = .negated ∧
       f.compliesWithSpecialReq = .established)) ∧
    (art49OutboundDocsValid.expected f = .negated ↔
      ((f.treatyPrescribesDocs = .established ∧ f.compliesWithTreaty = .negated) ∨
       (f.treatyPrescribesDocs = .negated ∧ f.compliesWithCh2Reference = .negated)) ∧
      (f.requestedStateHasSpecialReq = .negated ∨
       f.violatesPrcBasicPrinciples = .established ∨
       f.compliesWithSpecialReq = .negated)) := by
  cases ht : f.treatyPrescribesDocs <;>
    simp [art49OutboundDocsValid, ht, FactStatus.all, or_eq_established_iff, or_eq_negated_iff,
      FactStatus.and_eq_established_iff, and_eq_negated_iff, not_eq_established_iff,
      not_eq_negated_iff]

/-- 第 50 条附条件承诺类别与职权分置。 -/
@[legal_model, legal_non_action] inductive AssuranceCategory where
  | generalGovernmentCondition
  | prosecutionRestriction
  | sentencingAssurance
  deriving DecidableEq, Repr

@[legal_model] def assuranceCategories : LegalModel (List AssuranceCategory) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 50 "1"
       "被请求国就准予引渡附加条件的，对于不损害中华人民共和国主权、国家利益、公共利益的，可以由外交部代表中华人民共和国政府向被请求国作出承诺。对于限制追诉的承诺，由最高人民检察院决定；对于量刑的承诺，由最高人民法院决定。"
     methods := [.literal]
     conclusion := "对外附条件承诺按内容分置：一般政府承诺由外交部代表政府作出，限制追诉承诺由最高人民检察院决定，量刑承诺由最高人民法院决定，均以不损害主权、国家利益与公共利益为前提。"
     scopeNote := "三类承诺权限互相分置，最高检与最高法分别行使专属决定权。" },
   [.generalGovernmentCondition, .prosecutionRestriction, .sentencingAssurance]⟩

@[legal_model] def assuranceCategoriesMapping :
    LegalModel.EnumerationMapping assuranceCategories where
  entries := [
    ("可以由外交部代表中华人民共和国政府向被请求国作出承诺", [.generalGovernmentCondition]),
    ("限制追诉的承诺", [.prosecutionRestriction]),
    ("量刑的承诺", [.sentencingAssurance])]

@[legal_model] def art50JudicialDeciders : LegalModel (List OrgId) :=
  ⟨{ assuranceCategories.reading with
     conclusion := "限制追诉承诺的决定机关为最高人民检察院，量刑承诺的决定机关为最高人民法院。" },
   [supremeProcuratorateOrgId, supremeCourtOrgId]⟩

@[legal_model] def art50JudicialDecidersMapping :
    LegalModel.EnumerationMapping art50JudicialDeciders where
  entries := [
    ("最高人民检察院", [supremeProcuratorateOrgId]),
    ("最高人民法院", [supremeCourtOrgId])]

@[legal_model, legal_organization_use] def art50JudicialDecidersRef :
    OrganizationReferences art50JudicialDecidersMapping :=
  ⟨fun id => some (.organization id)⟩

@[legal_model] structure Art50AssuranceFacts where
  category : AssuranceCategory
  harmsSovereigntyOrNationalOrPublicInterest : FactStatus
  mfaActsForGovernment : FactStatus
  decidingJudicialOrgan : Option OrgId

/-- 第 50 条附条件承诺合法性及第 2 款司法约束力：`(承诺作出合法, 司法机关追诉审判须受该承诺约束)`。 -/
@[legal_model] def art50AssuranceAuthority :
    LegalModel (Art50AssuranceFacts → FactStatus × FactStatus) :=
  ⟨{ assuranceCategories.reading with
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 50 "2"
         "在对被引渡人追究刑事责任时，司法机关应当受所作出的承诺的约束。",
         .relatedProvision, "第2款确立有效承诺对司法机关追责的刚性约束力。"⟩]
     conclusion := "不损害主权、国家利益与公共利益时，外交部可对外作出一般政府承诺；限制追诉承诺须由最高人民检察院决定，量刑承诺须由最高人民法院决定；合法作出的承诺对我国司法机关具有刚性约束力。"
     scopeNote := "损害国家主权、国家利益或公共利益的附加条件一律不得承诺；最高法不得替代最高检决定限制追诉，最高检亦不得替代最高法决定量刑承诺。"
     externalFacts := ["承诺类别、是否损害主权/国家/公共利益、外交部代表行为及实际决定机关。"] },
   fun f =>
     let safe := f.harmsSovereigntyOrNationalOrPublicInterest.not
     let competent := match f.category with
       | .generalGovernmentCondition => f.mfaActsForGovernment
       | .prosecutionRestriction =>
         FactStatus.ofBool (f.decidingJudicialOrgan == some supremeProcuratorateOrgId)
       | .sentencingAssurance =>
         FactStatus.ofBool (f.decidingJudicialOrgan == some supremeCourtOrgId)
     let valid := safe.and competent
     (valid, valid)⟩

theorem art50_disjoint_assurance_competence :
    let sppProsecution : Art50AssuranceFacts :=
      ⟨.prosecutionRestriction, .negated, .established, some supremeProcuratorateOrgId⟩
    let spcProsecutionWrong : Art50AssuranceFacts :=
      ⟨.prosecutionRestriction, .negated, .established, some supremeCourtOrgId⟩
    let spcSentencing : Art50AssuranceFacts :=
      ⟨.sentencingAssurance, .negated, .established, some supremeCourtOrgId⟩
    let sppSentencingWrong : Art50AssuranceFacts :=
      ⟨.sentencingAssurance, .negated, .established, some supremeProcuratorateOrgId⟩
    let harmfulRejected : Art50AssuranceFacts :=
      ⟨.sentencingAssurance, .established, .established, some supremeCourtOrgId⟩
    art50AssuranceAuthority.expected sppProsecution = (.established, .established) ∧
    art50AssuranceAuthority.expected spcProsecutionWrong = (.negated, .negated) ∧
    art50AssuranceAuthority.expected spcSentencing = (.established, .established) ∧
    art50AssuranceAuthority.expected sppSentencingWrong = (.negated, .negated) ∧
    art50AssuranceAuthority.expected harmfulRejected = (.negated, .negated) := by
  decide

theorem art50_assurance_authority_complete_iff (f : Art50AssuranceFacts) :
    (art50AssuranceAuthority.expected f).2 = (art50AssuranceAuthority.expected f).1 ∧
    ((art50AssuranceAuthority.expected f).1 = .established ↔
      f.harmsSovereigntyOrNationalOrPublicInterest = .negated ∧
      match f.category with
      | .generalGovernmentCondition => f.mfaActsForGovernment = .established
      | .prosecutionRestriction => f.decidingJudicialOrgan = some supremeProcuratorateOrgId
      | .sentencingAssurance => f.decidingJudicialOrgan = some supremeCourtOrgId) ∧
    ((art50AssuranceAuthority.expected f).1 = .negated ↔
      f.harmsSovereigntyOrNationalOrPublicInterest = .established ∨
      match f.category with
      | .generalGovernmentCondition => f.mfaActsForGovernment = .negated
      | .prosecutionRestriction => f.decidingJudicialOrgan ≠ some supremeProcuratorateOrgId
      | .sentencingAssurance => f.decidingJudicialOrgan ≠ some supremeCourtOrgId) := by
  refine ⟨rfl, ?_, ?_⟩
  · cases hc : f.category with
    | generalGovernmentCondition =>
      simp [art50AssuranceAuthority, hc, FactStatus.and_eq_established_iff, not_eq_established_iff]
    | prosecutionRestriction =>
      by_cases ho : f.decidingJudicialOrgan = some supremeProcuratorateOrgId
      · simp [art50AssuranceAuthority, hc, ho, FactStatus.and_eq_established_iff,
          not_eq_established_iff, FactStatus.ofBool]
      · have hbeq : (f.decidingJudicialOrgan == some supremeProcuratorateOrgId) = false :=
          beq_false_of_ne ho
        simp [art50AssuranceAuthority, hc, ho, hbeq, FactStatus.and_eq_established_iff,
          not_eq_established_iff, FactStatus.ofBool]
    | sentencingAssurance =>
      by_cases ho : f.decidingJudicialOrgan = some supremeCourtOrgId
      · simp [art50AssuranceAuthority, hc, ho, FactStatus.and_eq_established_iff,
          not_eq_established_iff, FactStatus.ofBool]
      · have hbeq : (f.decidingJudicialOrgan == some supremeCourtOrgId) = false :=
          beq_false_of_ne ho
        simp [art50AssuranceAuthority, hc, ho, hbeq, FactStatus.and_eq_established_iff,
          not_eq_established_iff, FactStatus.ofBool]
  · cases hc : f.category with
    | generalGovernmentCondition =>
      simp [art50AssuranceAuthority, hc, and_eq_negated_iff, not_eq_negated_iff]
    | prosecutionRestriction =>
      by_cases ho : f.decidingJudicialOrgan = some supremeProcuratorateOrgId
      · simp [art50AssuranceAuthority, hc, ho, and_eq_negated_iff, not_eq_negated_iff,
          FactStatus.ofBool]
      · have hbeq : (f.decidingJudicialOrgan == some supremeProcuratorateOrgId) = false :=
          beq_false_of_ne ho
        simp [art50AssuranceAuthority, hc, ho, hbeq, and_eq_negated_iff, not_eq_negated_iff,
          FactStatus.ofBool]
    | sentencingAssurance =>
      by_cases ho : f.decidingJudicialOrgan = some supremeCourtOrgId
      · simp [art50AssuranceAuthority, hc, ho, and_eq_negated_iff, not_eq_negated_iff,
          FactStatus.ofBool]
      · have hbeq : (f.decidingJudicialOrgan == some supremeCourtOrgId) = false :=
          beq_false_of_ne ho
        simp [art50AssuranceAuthority, hc, ho, hbeq, and_eq_negated_iff, not_eq_negated_iff,
          FactStatus.ofBool]

/-- 第 51 条：公安机关负责接收被引渡人及财物；其他部门请求的须及时转交或会同共同接收。 -/
@[legal_model] structure Art51ReceptionFacts where
  receivedByPublicSecurity : FactStatus
  requestedByOtherDepartment : FactStatus
  timelyTransferredToRequester : FactStatus
  jointlyReceivedWithRequester : FactStatus

@[legal_model] def art51ReceptionCompliant : LegalModel (Art51ReceptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 51 "1"
       "公安机关负责接收外国准予引渡的人以及与案件有关的财物。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 51 "2"
         "对于其他部门提出引渡请求的，公安机关在接收被引渡人以及与案件有关的财物后，应当及时转交提出引渡请求的部门；也可以会同有关部门共同接收被引渡人以及与案件有关的财物。",
         .relatedProvision, "第2款其他部门请求时的及时转交或共同接收规则。"⟩]
     methods := [.literal]
     conclusion := "公安机关负责接收；属其他部门提出请求的，须及时转交或会同有关部门共同接收。"
     scopeNote := "公安机关自身请求时仅需公安机关接收即可。"
     externalFacts := ["公安机关是否接收、是否由其他部门请求、是否及时转交或会同共同接收。"] },
   fun f =>
     match f.requestedByOtherDepartment with
     | .negated => f.receivedByPublicSecurity
     | .established =>
       (f.receivedByPublicSecurity.and f.timelyTransferredToRequester).or
         f.jointlyReceivedWithRequester
     | .undetermined => .undetermined⟩

theorem art51_reception_iff (f : Art51ReceptionFacts) :
    (f.requestedByOtherDepartment = .negated →
      (art51ReceptionCompliant.expected f = .established ↔ f.receivedByPublicSecurity = .established)) ∧
    (f.requestedByOtherDepartment = .established →
      (art51ReceptionCompliant.expected f = .established ↔
        (f.receivedByPublicSecurity = .established ∧ f.timelyTransferredToRequester = .established) ∨
        f.jointlyReceivedWithRequester = .established)) ∧
    (f.requestedByOtherDepartment = .undetermined →
      art51ReceptionCompliant.expected f = .undetermined) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [art51ReceptionCompliant, h]
  · intro h
    simp [art51ReceptionCompliant, h, or_eq_established_iff, FactStatus.and_eq_established_iff]
  · intro h; simp [art51ReceptionCompliant, h]

/-! ## 第 53、54、55 条：索赔指向请求国、费用规则与施行日期 -/

@[legal_model] structure Art53CompensationFacts where
  withdrawnByRequestingState : FactStatus
  abandonedByRequestingState : FactStatus
  erroneousRequest : FactStatus
  harmCaused : FactStatus
  claimSubmittedToRequestingState : FactStatus

/-- 第 53 条赔偿请求归属：撤回、放弃或错误请求造成损害的，赔偿请求应当向请求国提出。 -/
@[legal_model] def art53ClaimProperlyAddressed :
    LegalModel (Art53CompensationFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 53 "1"
       "请求国提出请求后撤销、放弃引渡请求，或者提出引渡请求错误，给被请求引渡人造成损害，被请求引渡人提出赔偿的，应当向请求国提出。"
     methods := [.literal]
     conclusion := "因请求国撤回、放弃或错误提出引渡请求致损的，法定索赔相对方为请求国。"
     scopeNote := "仅确定本法明示的索赔指向，不判断国内国家赔偿法在独立违法执行情形下的适用。"
     externalFacts := ["是否撤回、放弃或错误请求、是否造成损害、赔偿请求是否向请求国提出。"] },
   fun f =>
     let trigger := (f.withdrawnByRequestingState.or
       (f.abandonedByRequestingState.or f.erroneousRequest)).and f.harmCaused
     (trigger, trigger.and f.claimSubmittedToRequestingState)⟩

theorem art53_compensation_venue_iff (f : Art53CompensationFacts) :
    ((art53ClaimProperlyAddressed.expected f).1 = .established ↔
      (f.withdrawnByRequestingState = .established ∨
       f.abandonedByRequestingState = .established ∨
       f.erroneousRequest = .established) ∧
      f.harmCaused = .established) ∧
    ((art53ClaimProperlyAddressed.expected f).2 = .established ↔
      ((f.withdrawnByRequestingState = .established ∨
        f.abandonedByRequestingState = .established ∨
        f.erroneousRequest = .established) ∧
       f.harmCaused = .established) ∧
      f.claimSubmittedToRequestingState = .established) := by
  simp [art53ClaimProperlyAddressed, FactStatus.and_eq_established_iff, or_eq_established_iff]

/-- 第 54 条：办理引渡案件产生的费用，依照共同参加或签订的引渡条约或者协议办理。 -/
@[legal_model] def art54CostAllocationCompliant :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 54 "1"
       "办理引渡案件产生的费用，依照请求国和被请求国共同参加、签订的引渡条约或者协议办理。"
     methods := [.literal]
     conclusion := "引渡费用须依照双方共同参加或签订的引渡条约或者协议分担。"
     scopeNote := "双方既无共同条约亦无专项协议时，第54条未设默认单方负担比例，保持待协商或未决。"
     externalFacts := ["双方是否存在共同条约或费用协议，以及费用处理是否符合其约定。"] },
   fun hasTreatyOrAgreement compliesWithIt =>
     match hasTreatyOrAgreement with
     | .established => compliesWithIt
     | .negated => .undetermined
     | .undetermined => .undetermined⟩

theorem art54_costs_iff (hasT comp : FactStatus) :
    art54CostAllocationCompliant.expected hasT comp = .established ↔
      hasT = .established ∧ comp = .established := by
  cases hasT <;> cases comp <;> decide

/-- 第 55 条：本法自公布之日起施行（2000 年 12 月 28 日公布施行）。
本模型仅检验待查日期是否不早于本法公布施行日，不构成统一登记的 `TemporalValidity.Directive`。 -/
@[legal_model] def art55EffectiveOnDate : LegalModel (Ymd → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 55 "1"
       "本法自公布之日起施行。"
     methods := [.literal]
     conclusion := "《中华人民共和国引渡法》于2000年12月28日公布并于当日施行；有效公历日期不早于2000年12月28日即落入施行日起时间范围。"
     scopeNote := "仅作公历生效日边界比对，无效日期保持未决；历史溯及力或后续修法另核。"
     externalFacts := ["待核验的公历日期。"] },
   fun queryDay =>
     if !queryDay.valid then .undetermined
     else FactStatus.ofBool ((Ymd.mk 2000 12 28).le queryDay)⟩

theorem art55_effective_date_boundary :
    art55EffectiveOnDate.expected ⟨2000, 12, 27⟩ = .negated ∧
    art55EffectiveOnDate.expected ⟨2000, 12, 28⟩ = .established ∧
    art55EffectiveOnDate.expected ⟨2026, 12, 18⟩ = .established ∧
    art55EffectiveOnDate.expected ⟨2000, 2, 30⟩ = .undetermined := by
  decide

theorem art55_effective_on_date_iff (d : Ymd) :
    (d.valid = false → art55EffectiveOnDate.expected d = .undetermined) ∧
    (d.valid = true →
      (art55EffectiveOnDate.expected d = .established ↔ (Ymd.mk 2000 12 28).le d = true) ∧
      (art55EffectiveOnDate.expected d = .negated ↔ (Ymd.mk 2000 12 28).le d = false)) := by
  refine ⟨fun hv => by simp [art55EffectiveOnDate, hv], fun hv => ?_⟩
  cases hle : (Ymd.mk 2000 12 28).le d <;>
    simp [art55EffectiveOnDate, hv, hle, FactStatus.ofBool]

example :
    outboundTracksOrgRef.referent .courtToSpc = some (.organization supremeCourtIdentity.expected) ∧
    outboundTracksOrgRef.referent .procuratorateToSpp =
      some (.organization supremeProcuratorateIdentity.expected) ∧
    art50JudicialDecidersRef.referent supremeCourtOrgId =
      some (.organization supremeCourtIdentity.expected) ∧
    art50JudicialDecidersRef.referent supremeProcuratorateOrgId =
      some (.organization supremeProcuratorateIdentity.expected) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 三态否定与完整刻画补充定理 -/

theorem art39_property_handover_negated_iff (f : Art39PropertyHandoverFacts) :
    ((art39PropertyHandover.expected f).1 = .negated ↔
      f.executingUnderArt38 = .negated ∨ f.courtOrderedPropertyHandover = .negated) ∧
    ((art39PropertyHandover.expected f).2 = .negated ↔
      f.courtOrderedPropertyHandover = .negated ∨
      (f.cannotExecuteByDeath = .negated ∧
       f.cannotExecuteByEscape = .negated ∧
       f.cannotExecuteByOtherCause = .negated)) := by
  simp [art39PropertyHandover, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art41_reextradition_negated_iff (f : Art41ReExtraditionFacts) :
    (art41ReExtraditionPermitted.expected f).1 = .negated ↔
      f.escapedBackToPrc = .negated ∨
      (f.proceedingsNotEndedInRequestingState = .negated ∧
       f.sentenceNotCompletedInRequestingState = .negated) ∨
      f.identicalRepeatedRequestMade = .negated := by
  simp [art41ReExtraditionPermitted, FactStatus.all, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff]

theorem art45_transit_duties_negated_iff (dec : Option TransitDecision) :
    ((art45TransitDuties.expected dec).notifyRequestingStateViaSameChannel = .negated ↔ False) ∧
    ((art45TransitDuties.expected dec).notifyMinistryOfPublicSecurity = .negated ↔
      dec = some .refuseTransit) ∧
    ((art45TransitDuties.expected dec).mpsDecidesTransitLogistics = .negated ↔
      dec = some .refuseTransit) := by
  cases dec with
  | none => decide
  | some d => cases d <;> decide

theorem art46_transit_execution_negated_iff (localPolice req : FactStatus) :
    ((art46TransitExecution.expected localPolice req).1 = .negated ↔
      localPolice = .negated) ∧
    ((art46TransitExecution.expected localPolice req).2 = .negated ↔
      localPolice = .negated ∨ req = .negated) := by
  simp [art46TransitExecution, FactStatus.and_eq_negated_iff]

theorem art47_outbound_track_matching_negated_iff (f : Art47OutboundRequestFacts) :
    art47OutboundRequestValid.expected f = .negated ↔
      f.provincialTrack ≠ f.centralReviewTrack ∨
      f.opinionAndDocsWithCertifiedTranslation = .negated ∨
      f.jointlyApprovedWithMfa = .negated ∨
      f.transmittedByMfa = .negated := by
  simp [art47OutboundRequestValid, FactStatus.all, FactStatus.and_eq_negated_iff,
    FactStatus.ofBool_eq_negated_iff]

theorem art51_reception_negated_iff (f : Art51ReceptionFacts) :
    art51ReceptionCompliant.expected f = .negated ↔
      (f.requestedByOtherDepartment = .negated ∧ f.receivedByPublicSecurity = .negated) ∨
      (f.requestedByOtherDepartment = .established ∧
        (f.receivedByPublicSecurity = .negated ∨ f.timelyTransferredToRequester = .negated) ∧
        f.jointlyReceivedWithRequester = .negated) := by
  cases h : f.requestedByOtherDepartment <;>
    simp [art51ReceptionCompliant, h, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem art53_compensation_venue_negated_iff (f : Art53CompensationFacts) :
    ((art53ClaimProperlyAddressed.expected f).1 = .negated ↔
      (f.withdrawnByRequestingState = .negated ∧
       f.abandonedByRequestingState = .negated ∧
       f.erroneousRequest = .negated) ∨
      f.harmCaused = .negated) ∧
    ((art53ClaimProperlyAddressed.expected f).2 = .negated ↔
      ((f.withdrawnByRequestingState = .negated ∧
        f.abandonedByRequestingState = .negated ∧
        f.erroneousRequest = .negated) ∨
       f.harmCaused = .negated) ∨
      f.claimSubmittedToRequestingState = .negated) := by
  simp [art53ClaimProperlyAddressed, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art54_costs_negated_iff (hasT comp : FactStatus) :
    art54CostAllocationCompliant.expected hasT comp = .negated ↔
      hasT = .established ∧ comp = .negated := by
  cases hasT <;> cases comp <;> decide

end CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.ExtraditionExecutionTransitAndOutbound
