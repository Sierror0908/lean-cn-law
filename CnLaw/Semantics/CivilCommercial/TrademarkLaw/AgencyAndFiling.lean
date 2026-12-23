import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions

/-!
# 《中华人民共和国商标法》商标代理与商标注册申请（第 19 条至第 27 条）

法源：《中华人民共和国商标法》（2019 年第四次修正，2019-11-01 施行，编号 `cn_03_002`）第 19 条至第 27 条；
配套核对《中华人民共和国商标法实施条例》（2014-05-01 施行）第 12 条第 1 款期限起算及节假日顺延规则、第 20 条境外首次申请副本证明要求。

## 本模块覆盖内容
- 第 19 条：商标代理机构诚实信用与保密义务（第 1 款）、不得注册情形明确告知义务（第 2 款）、
  明知或应知涉第 4/15/32 条禁止接受委托（第 3 款）及仅限代理服务申请自身商标禁令（第 4 款）；
- 第 20 条：商标代理行业组织严格入会条件、行业惩戒与及时向社会公布义务；
- 第 21 条：商标国际注册遵循中国缔结或参加的国际条约制度与国务院具体办法；
- 第 22 条：按商品分类表填报、一标多类申请、书面或数据电文提交方式；
- 第 23、24 条：核定商品范围外增项与改变注册商标标志均须另行/重新提出注册申请（区别于第 41 条变更名义地址）；
- 第 25、26 条：外国首次申请优先权（6 个自然月）与国际展览会首次使用优先权（6 个自然月），
  以及 3 个自然月内补交副本或证明文件期限——全面采用 `CnLaw.Kernel.TimePeriod` 精确历法与节假日顺延；
- 第 27 条：商标注册申报事项与材料的真实、准确、完整义务。
-/

namespace CnLaw.Semantics.CivilCommercial.TrademarkLaw.AgencyAndFiling

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions

/-! ## 第 19 条：商标代理机构四项核心义务与禁止规则 -/

/-- 第 19 条审查事实。 -/
@[legal_model] structure AgencyConductFacts where
  /-- 第 1 款：保密义务——在代理过程中知悉商业秘密且存在泄密/未保密行为。 -/
  knowsTradeSecret : FactStatus
  keepsTradeSecretConfidential : FactStatus
  /-- 第 2 款：委托申请商标可能存在本法不得注册情形且已明确告知委托人。 -/
  possibleNonRegistrability : FactStatus
  explicitlyInformedPrincipal : FactStatus
  /-- 第 3 款：知道或应当知道委托申请属于第 4、15、32 条规定情形。 -/
  knowsOrOughtToKnowArt4_15_32 : FactStatus
  acceptedMandate : FactStatus
  /-- 第 4 款：商标代理机构申请注册的商标是否用于其自身代理服务。 -/
  agencyFilesOwnApplication : FactStatus
  forOwnAgencyServicesOnly : FactStatus
  deriving DecidableEq, Repr

/-- 第 19 条四款合规与违法判定结果。 -/
@[legal_model] structure Art19Assessment where
  confidentialityBreached : FactStatus
  noticeDutyBreached : FactStatus
  prohibitedMandateViolated : FactStatus
  selfRegistrationBanViolated : FactStatus
  deriving DecidableEq, Repr

/-- 第 19 条第 1–4 款：完整建模代理机构保密、告知、禁止接案（第 4/15/32 条）与禁止非代理服务注册。 -/
@[legal_model] def art19AgencyCompliance : LegalModel (AgencyConductFacts → Art19Assessment) :=
  ⟨{ source := family.source .v2019 19 "1"
       "商标代理机构应当遵循诚实信用原则，遵守法律、行政法规，按照被代理人的委托办理商标注册申请或者其他商标事宜；对在代理过程中知悉的被代理人的商业秘密，负有保密义务。"
     supporting := [
       ⟨family.source .v2019 19 "2"
         "委托人申请注册的商标可能存在本法规定不得注册情形的，商标代理机构应当明确告知委托人。",
        .relatedProvision, "第19条第2款明示不得注册风险告知义务。"⟩,
       ⟨family.source .v2019 19 "3"
         "商标代理机构知道或者应当知道委托人申请注册的商标属于本法第四条、第十五条和第三十二条规定情形的，不得接受其委托。",
        .relatedProvision, "第19条第3款禁止接受涉第4、15、32条之委托。"⟩,
       ⟨family.source .v2019 19 "4"
         "商标代理机构除对其代理服务申请商标注册外，不得申请注册其他商标。",
        .relatedProvision, "第19条第4款限制代理机构自行注册范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "分别判定商业秘密保密违反、不得注册情形告知义务违反、涉第4/15/32条违规接受委托、代理机构申请非代理服务商标四类违规。"
     scopeNote := "违反第19条第3款、第4款的行政处罚与停止受理业务后果见第68条；违反第4款的异议与无效事由见第33、44条。"
     externalFacts := ["商业秘密知悉与保密事实、不得注册风险告知事实、知道或应当知道第4/15/32条情形与接案事实、代理机构自申商标指定服务范围。"] },
   fun f =>
     ⟨f.knowsTradeSecret.and f.keepsTradeSecretConfidential.not,
      f.possibleNonRegistrability.and f.explicitlyInformedPrincipal.not,
      f.knowsOrOughtToKnowArt4_15_32.and f.acceptedMandate,
      f.agencyFilesOwnApplication.and f.forOwnAgencyServicesOnly.not⟩⟩

theorem art19_prohibited_mandate_iff (f : AgencyConductFacts) :
    ((art19AgencyCompliance.expected f).prohibitedMandateViolated = .established ↔
      f.knowsOrOughtToKnowArt4_15_32 = .established ∧ f.acceptedMandate = .established) ∧
    ((art19AgencyCompliance.expected f).prohibitedMandateViolated = .negated ↔
      f.knowsOrOughtToKnowArt4_15_32 = .negated ∨ f.acceptedMandate = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

theorem art19_agency_own_service_mark_permitted (f : AgencyConductFacts)
    (h : f.forOwnAgencyServicesOnly = .established) :
    (art19AgencyCompliance.expected f).selfRegistrationBanViolated = .negated := by
  simp [art19AgencyCompliance, h, FactStatus.not, fact_and_negated]

/-! ## 第 20 条与第 21 条：行业自律公开与商标国际注册 -/

/-- 第 20 条：商标代理行业组织严格执行入会条件、对违规会员惩戒并及时向社会公布。 -/
@[legal_model] def art20AssociationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 20 "1"
       "商标代理行业组织应当按照章程规定，严格执行吸纳会员的条件，对违反行业自律规范的会员实行惩戒。商标代理行业组织对其吸纳的会员和对会员的惩戒情况，应当及时向社会公布。"
     methods := [.literal]
     conclusion := "行业组织同时履行严格把关入会条件、对违规会员实施惩戒并及时公开入会及惩戒情况时，符合本条合规要求。"
     scopeNote := "仅校验行业组织的三项法定自律与信息公开职责，不替代具体行业章程细则。"
     externalFacts := ["是否按章程严格执行入会条件、是否对违规会员实行惩戒、是否及时向社会公布会员与惩戒情况。"] },
   fun strictAdmission disciplinedViolators timelyPublicDisclosure =>
     strictAdmission.and (disciplinedViolators.and timelyPublicDisclosure)⟩

theorem art20_missing_disclosure_fails (a d : FactStatus) :
    art20AssociationDuty.expected a d .negated = .negated := by
  cases a <;> cases d <;> rfl

/-- 第 21 条：商标国际注册须遵循中国缔结或参加的国际条约制度及国务院具体办法。 -/
@[legal_model] def art21InternationalRegistration :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 21 "1"
       "商标国际注册遵循中华人民共和国缔结或者参加的有关国际条约确立的制度，具体办法由国务院规定。"
     methods := [.literal]
     conclusion := "国际商标注册须符合中国缔结或参加的相关国际条约制度（如马德里协定及其议定书）以及国务院规定的具体办法。"
     scopeNote := "本条为转致与授权条款，具体国际注册程序见《商标法实施条例》第五章及马德里体系规则。"
     externalFacts := ["涉案国际注册申请是否符合相关国际条约制度以及国务院具体实施办法。"] },
   fun compliesTreatySystem compliesStateCouncilRules =>
     compliesTreatySystem.and compliesStateCouncilRules⟩

theorem art21_international_reg_iff (t r : FactStatus) :
    (art21InternationalRegistration.expected t r = .established ↔
      t = .established ∧ r = .established) ∧
    (art21InternationalRegistration.expected t r = .negated ↔
      t = .negated ∨ r = .negated) :=
  ⟨FactStatus.and_eq_established_iff t r, FactStatus.and_eq_negated_iff t r⟩

/-! ## 第 22、23、24、27 条：一标多类填报、增项重申、变更标志重申与真实完整义务 -/

/-- 第 22 条第 3 款明列的两种文件提交方式。 -/
@[legal_model, legal_non_action] inductive FilingForm where
  | writtenDocument
  | electronicDataMessage
  deriving DecidableEq, Repr

@[legal_model] def allowedFilingForms : LegalModel (List FilingForm) :=
  ⟨{ source := family.source .v2019 22 "3"
       "商标注册申请等有关文件，可以以书面方式或者数据电文方式提出。"
     methods := [.literal]
     conclusion := "商标注册申请等有关文件可以采用书面方式或数据电文方式提出。"
     scopeNote := "仅列明第22条第3款的法定提交形式。"
     externalFacts := ["申请人实际提交商标文件所采用的形式。"] },
   [.writtenDocument, .electronicDataMessage]⟩

@[legal_model] def allowedFilingFormsMapping :
    LegalModel.EnumerationMapping allowedFilingForms :=
  { entries := [
      ("书面方式", [.writtenDocument]),
      ("数据电文方式", [.electronicDataMessage])] }

/-- 第 22 条第 1–3 款：按分类表填报、一标多类单份申请与提交形式核验。 -/
@[legal_model] def art22FilingCompliance :
    LegalModel (FactStatus → Nat → FilingForm → FactStatus) :=
  ⟨{ source := family.source .v2019 22 "1"
       "商标注册申请人应当按规定的商品分类表填报使用商标的商品类别和商品名称，提出注册申请。"
     supporting := [
       ⟨family.source .v2019 22 "2"
         "商标注册申请人可以通过一份申请就多个类别的商品申请注册同一商标。",
        .relatedProvision, "第22条第2款确立一标多类制度。"⟩,
       ⟨family.source .v2019 22 "3"
         "商标注册申请等有关文件，可以以书面方式或者数据电文方式提出。",
        .relatedProvision, "第22条第3款允许书面或数据电文提交。"⟩]
     methods := [.literal]
     conclusion := "按规定商品分类表填报至少一个类别的商品类别及名称，并以书面或数据电文方式提出的，符合第22条基本形式要求（支持单份申请覆盖多个类别）。"
     scopeNote := "具体商品分类表（类似商品和服务区分表）及数据电文技术规范由主管部门另行规定。"
     externalFacts := ["是否按规定分类表填报商品类别和名称、所填商品类别数。"] },
   fun followsClassification classCount _form =>
     followsClassification.and (FactStatus.ofBool (decide (1 ≤ classCount)))⟩

theorem art22_multi_class_single_application_allowed (n : Nat) (h : 1 ≤ n) (fm : FilingForm) :
    art22FilingCompliance.expected .established n fm = .established := by
  simp [art22FilingCompliance, h, FactStatus.ofBool, FactStatus.and]

theorem art22_zero_classes_rejected (c : FactStatus) (fm : FilingForm) :
    art22FilingCompliance.expected c 0 fm = .negated := by
  cases c <;> rfl

/-- 第 23 条与第 24 条：在核定使用范围外商品取得专用权，或改变注册商标标志的，均须另行/重新提出注册申请。 -/
@[legal_model] def art23NewGoodsRequiresNewApplication :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 23 "1"
       "注册商标需要在核定使用范围之外的商品上取得商标专用权的，应当另行提出注册申请。"
     methods := [.literal]
     conclusion := "属于已注册商标且拟在核定使用商品范围之外取得专用权的，必须另行提出新的注册申请，不能通过简单变更覆盖。"
     scopeNote := "区别于第41条变更注册人名义、地址等注册事项。"
     externalFacts := ["是否属于注册商标，以及目标商品是否超出原核定使用商品范围。"] },
   fun isRegistered outsideApprovedGoods =>
     isRegistered.and outsideApprovedGoods⟩

theorem art23_outside_scope_requires_new_filing :
    art23NewGoodsRequiresNewApplication.expected .established .established = .established := rfl

@[legal_model] def art24SignChangeRequiresReapplication :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 24 "1"
       "注册商标需要改变其标志的，应当重新提出注册申请。"
     methods := [.literal]
     conclusion := "注册商标需要改变其标志本身时，应当重新提出注册申请；自行改变使用将触及第49条第1款限期改正乃至撤销后果。"
     scopeNote := "仅判定改变标志是否触发重新注册申请义务；不替代对具体改动是否构成“改变标志”的事实认定。"
     externalFacts := ["是否属于注册商标，以及拟作修改是否改变商标标志。"] },
   fun isRegistered altersSign =>
     isRegistered.and altersSign⟩

theorem art24_sign_change_requires_reapplication_iff (r a : FactStatus) :
    (art24SignChangeRequiresReapplication.expected r a = .established ↔
      r = .established ∧ a = .established) ∧
    (art24SignChangeRequiresReapplication.expected r a = .negated ↔
      r = .negated ∨ a = .negated) :=
  ⟨FactStatus.and_eq_established_iff r a, FactStatus.and_eq_negated_iff r a⟩

/-- 第 27 条：申请商标注册所申报事项与提供材料的真实、准确、完整三要件核验。 -/
@[legal_model] def art27DeclarationIntegrity :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 27 "1"
       "为申请商标注册所申报的事项和所提供的材料应当真实、准确、完整。"
     methods := [.literal]
     conclusion := "申报事项与提供材料同时满足真实、准确、完整三项要求时，符合第27条义务。"
     scopeNote := "以欺骗手段取得注册的无效宣告后果见第44条；代理机构伪造变造文件的处罚见第68条第1款第1项。"
     externalFacts := ["所申报事项与所提供材料是否真实、准确、完整。"] },
   fun truthful accurate complete =>
     truthful.and (accurate.and complete)⟩

theorem art27_integrity_iff (t a c : FactStatus) :
    (art27DeclarationIntegrity.expected t a c = .established ↔
      t = .established ∧ a = .established ∧ c = .established) ∧
    (art27DeclarationIntegrity.expected t a c = .negated ↔
      t = .negated ∨ a = .negated ∨ c = .negated) := by
  cases t <;> cases a <;> cases c <;> decide

/-! ## 第 25 条与第 26 条：外国首次申请优先权与国际展览会优先权（`TimePeriod` 精确历法） -/

/-- 将 `TimeOutcome DeadlineStatus` 映射为三值 `FactStatus` 的纯辅助桥接函数。 -/
@[legal_auxiliary "将内核TimePeriod期间结果无损映射至三值FactStatus，未知原因保持undetermined"]
def deadlineToFactStatus : TimeOutcome DeadlineStatus → FactStatus
  | .determined .timely => .established
  | .determined .expired => .negated
  | .unknown _ => .undetermined

/-- 按《商标法实施条例》第 12 条第 1 款计算起算日不含当日、公历月/年且节假日顺延的截止日并判定是否逾期。 -/
@[legal_auxiliary "按实施条例第12条第1款统一计算起算日不计入且节假日顺延的期间及时性"]
def withinCalendarPeriod (sched : DaySchedule) (anchor eventDay : Ymd) (spec : PeriodSpec)
    (lastDayClock : Option (Nat × Nat)) : FactStatus :=
  match computePeriodEnd anchor spec .excludeStartDay .rolloverToNextWorkday sched with
  | .unknown _ => .undetermined
  | .determined lastDay =>
    deadlineToFactStatus (checkDeadline anchor lastDay eventDay lastDayClock)

/-- 第 25 条外国优先权审查输入。 -/
@[legal_model] structure ForeignPriorityFacts where
  foreignFirstFilingDate : Ymd
  chinaFilingDate : Ymd
  chinaFilingClock : Option (Nat × Nat)
  copySubmissionDate : Ymd
  copySubmissionClock : Option (Nat × Nat)
  sameMarkAndSameGoods : FactStatus
  treatyOrReciprocityBasis : FactStatus
  writtenDeclarationAtFiling : FactStatus
  certifiedFirstCopyComplete : FactStatus
  deriving Repr

/-- 第 25 条第 1、2 款：自外国首次申请之日起 6 个自然月内在中国就相同商品以同一商标申请，
并在申请时书面声明且 3 个自然月内提交经证明的首次申请文件副本，方享有优先权；否则视为未要求优先权。 -/
@[legal_model] def art25ForeignPriority :
    LegalModel (DaySchedule → ForeignPriorityFacts → FactStatus) :=
  ⟨{ source := family.source .v2019 25 "1"
       "商标注册申请人自其商标在外国第一次提出商标注册申请之日起六个月内，又在中国就相同商品以同一商标提出商标注册申请的，依照该外国同中国签订的协议或者共同参加的国际条约，或者按照相互承认优先权的原则，可以享有优先权。"
     supporting := [
       ⟨family.source .v2019 25 "2"
         "依照前款要求优先权的，应当在提出商标注册申请的时候提出书面声明，并且在三个月内提交第一次提出的商标注册申请文件的副本；未提出书面声明或者逾期未提交商标注册申请文件副本的，视为未要求优先权。",
        .relatedProvision, "第25条第2款规定书面声明及3个月副本提交期限与失权后果。"⟩,
       ⟨{ provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例", "2014-05-01", 12, "1"⟩
          quotation := "除本条第二款规定的情形外，商标法和本条例规定的各种期限开始的当日不计算在期限内。期限以年或者月计算的，以期限最后一月的相应日为期限届满日；该月无相应日的，以该月最后一日为期限届满日；期限届满日是节假日的，以节假日后的第一个工作日为期限届满日。" },
        .companionNorm, "按实施条例第12条第1款以公历月计算6个月与3个月期间并适用节假日顺延。"⟩]
     methods := [.literal, .systematic]
     conclusion := "须同时满足：中国申请落入外国首次申请日起6个自然月内、相同商品与同一商标、具备条约或对等基础、申请时书面声明，且在3个自然月内提交合格副本。"
     scopeNote := "所有期间采用 TimePeriod 公历月计算与节假日顺延，绝不以 180 天或 90 天近似。副本证明及中文译文要件另见实施条例第6、20条。"
     assumptions := ["3个月副本提交期限起算日为中国提出商标注册申请之日，按实施条例第12条第1款不计入起算日当日。"]
     externalFacts := ["法定工作日历、外国首次申请日、中国申请日、副本提交日、末日时点、条约对等基础及副本证明完整性。"] },
   fun sched f =>
     let filingTimely := withinCalendarPeriod sched f.foreignFirstFilingDate f.chinaFilingDate
       (.months 6) f.chinaFilingClock
     let copyTimely := withinCalendarPeriod sched f.chinaFilingDate f.copySubmissionDate
       (.months 3) f.copySubmissionClock
     filingTimely.and (f.sameMarkAndSameGoods.and (f.treatyOrReciprocityBasis.and
       (f.writtenDeclarationAtFiling.and (copyTimely.and f.certifiedFirstCopyComplete))))⟩

theorem art25_missing_declaration_forfeits_priority (sched : DaySchedule) (f : ForeignPriorityFacts)
    (h : f.writtenDeclarationAtFiling = .negated) :
    art25ForeignPriority.expected sched f = .negated := by
  unfold art25ForeignPriority
  dsimp only
  simp [h, fact_negated_and, fact_and_negated]

/-- 第 26 条国际展览会优先权审查输入。 -/
@[legal_model] structure ExhibitionPriorityFacts where
  exhibitionFirstUseDate : Ymd
  chinaFilingDate : Ymd
  chinaFilingClock : Option (Nat × Nat)
  proofSubmissionDate : Ymd
  proofSubmissionClock : Option (Nat × Nat)
  qualifyingInternationalExhibition : FactStatus
  firstUseOnExhibitedGoods : FactStatus
  writtenDeclarationAtFiling : FactStatus
  exhibitionProofComplete : FactStatus
  deriving Repr

/-- 第 26 条第 1、2 款：在中国政府主办或承认的国际展览会展出商品上首次使用的，
自展出之日起 6 个自然月内可享优先权，且须在申请时书面声明并在 3 个自然月内提交展览会名称、使用证据及展出日期等证明文件。 -/
@[legal_model] def art26ExhibitionPriority :
    LegalModel (DaySchedule → ExhibitionPriorityFacts → FactStatus) :=
  ⟨{ source := family.source .v2019 26 "1"
       "商标在中国政府主办的或者承认的国际展览会展出的商品上首次使用的，自该商品展出之日起六个月内，该商标的注册申请人可以享有优先权。"
     supporting := [
       ⟨family.source .v2019 26 "2"
         "依照前款要求优先权的，应当在提出商标注册申请的时候提出书面声明，并且在三个月内提交展出其商品的展览会名称、在展出商品上使用该商标的证据、展出日期等证明文件；未提出书面声明或者逾期未提交证明文件的，视为未要求优先权。",
        .relatedProvision, "第26条第2款规定书面声明、3个月提交证明文件期限及视为未要求优先权后果。"⟩,
       ⟨{ provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例", "2014-05-01", 12, "1"⟩
          quotation := "除本条第二款规定的情形外，商标法和本条例规定的各种期限开始的当日不计算在期限内。期限以年或者月计算的，以期限最后一月的相应日为期限届满日；该月无相应日的，以该月最后一日为期限届满日；期限届满日是节假日的，以节假日后的第一个工作日为期限届满日。" },
        .companionNorm, "按实施条例第12条第1款以公历月计算6个月与3个月期间并适用节假日顺延。"⟩]
     methods := [.literal, .systematic]
     conclusion := "须同时满足：系中国政府主办或承认的国际展览会展出商品上首次使用、自展出日起6个自然月内申请、申请时书面声明、且3个自然月内提交齐备证明文件。"
     scopeNote := "采用 TimePeriod 精确公历月计算（例如 3 月 1 日起 6 个月为 9 月 1 日，历时 184 天而非 180 天）。"
     assumptions := ["3个月证明文件提交期限自中国提出商标注册申请之日起算，不含当日。"]
     externalFacts := ["法定工作日历、展出日、申请日、证明提交日、展览会认可资格及证明文件完整性。"] },
   fun sched f =>
     let filingTimely := withinCalendarPeriod sched f.exhibitionFirstUseDate f.chinaFilingDate
       (.months 6) f.chinaFilingClock
     let proofTimely := withinCalendarPeriod sched f.chinaFilingDate f.proofSubmissionDate
       (.months 3) f.proofSubmissionClock
     filingTimely.and (f.qualifyingInternationalExhibition.and (f.firstUseOnExhibitedGoods.and
       (f.writtenDeclarationAtFiling.and (proofTimely.and f.exhibitionProofComplete))))⟩

theorem art26_missing_proof_forfeits_priority (sched : DaySchedule) (f : ExhibitionPriorityFacts)
    (h : f.exhibitionProofComplete = .negated) :
    art26ExhibitionPriority.expected sched f = .negated := by
  unfold art26ExhibitionPriority
  dsimp only
  simp [h, fact_and_negated]

/-- 精确公历月边界验证：2024-03-01 展出，6 个自然月届满日为 2024-09-01（距起算日 184 天，
远大于 180 天近似值）；在全工作日历下 2024-09-01 及时提交符合第 26 条 6 个月期限。 -/
theorem art26_six_calendar_months_exceeds_180_days :
    let allWork : DaySchedule := fun _ => .workday
    let f : ExhibitionPriorityFacts :=
      { exhibitionFirstUseDate := ⟨2024, 3, 1⟩
        chinaFilingDate := ⟨2024, 9, 1⟩
        chinaFilingClock := some (600, 1440)
        proofSubmissionDate := ⟨2024, 12, 1⟩
        proofSubmissionClock := some (600, 1440)
        qualifyingInternationalExhibition := .established
        firstUseOnExhibitedGoods := .established
        writtenDeclarationAtFiling := .established
        exhibitionProofComplete := .established }
    art26ExhibitionPriority.expected allWork f = .established := by
  decide

end CnLaw.Semantics.CivilCommercial.TrademarkLaw.AgencyAndFiling
