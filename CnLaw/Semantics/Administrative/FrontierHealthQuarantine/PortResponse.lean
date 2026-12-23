import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.GeneralPrinciples.AdministrativeDivisions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国国境卫生检疫法》口岸查验与应急处置
2024-06-28 修订，2025-01-01 施行。商务部转载全国人大网全文
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=102318

第3、11、12、21、22条核对目录、人员和物品，第34至37条区分启动、
措施决定、事先公布与后续处置。每次核对同一事项。否定仅指所查条件不满足，
不判断处罚、最终放行或其他法源。证据冲突未消解时按未核定输入。
-/

namespace CnLaw.Semantics.FrontierHealthQuarantine.PortResponse
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans

@[legal_auxiliary "三值析取成立的逻辑等价式"]
private theorem either_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的逻辑等价式"]
private theorem not_yes (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 两类目录的公布手续 -/

@[legal_model, legal_non_action] inductive Catalogue where
  | quarantine | monitoring
  deriving DecidableEq, Repr

@[legal_model] def catalogues : LegalModel (List Catalogue) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 3, "2"⟩,
        "检疫传染病目录，由国务院疾病预防控制部门会同海关总署编制、调整，报国务院批准后公布。监测传染病目录，由国务院疾病预防控制部门会同海关总署编制、调整并公布。"⟩
     methods := [.literal]
     conclusion := "两类目录分别核对，不从新发或原因不明推定已列入目录。"
     scopeNote := "仅定位本句所列类别，具体事实另核。" },
   [.quarantine, .monitoring]⟩

@[legal_model] def cataloguesTerms : LegalModel.EnumerationMapping catalogues :=
  { entries := [("检疫传染病目录", [.quarantine]),
                ("监测传染病目录", [.monitoring])] }

@[legal_model] def publication : LegalModel (Catalogue → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := catalogues.reading.source
     methods := [.literal]
     externalFacts := ["协同编制或调整、公布及事先批准事实。"]
     conclusion := "两类均查国务院疾控部门会同海关总署编制或调整及随后公布。检疫目录另查公布前报经国务院批准。"
     scopeNote := "只核本次公布程序，监测目录不以该款未要求的批准为条件。" },
   fun kind joint published priorApproval =>
     let common := joint.and published
     match kind with
     | .quarantine => common.and priorApproval
     | .monitoring => common⟩

theorem catalogue_difference (j p a : FactStatus) :
    (publication.expected .quarantine j p a = .established ↔
      (j = .established ∧ p = .established) ∧ a = .established) ∧
    (publication.expected .monitoring j p a = .established ↔
      j = .established ∧ p = .established) := by
  simp [publication, FactStatus.and_eq_established_iff]

example : publication.expected .quarantine .established .established .undetermined =
    .undetermined := by decide

/-! ## 海关对人员的查验与后续处置 -/

@[legal_model] def inspection : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 11, "1"⟩,
        "对进境出境人员，海关可以要求如实申报健康状况及相关信息，进行体温检测、医学巡查，必要时可以查阅旅行证件。"⟩
     methods := [.literal]
     externalFacts := ["人员进出境及查阅必要性。"]
     conclusion := "进出境人员可被要求如实申报健康状况及相关信息，查阅旅行证件另须必要。"
     scopeNote := "两项都是海关权限，不推定已经提出要求。" },
   fun crossing necessary => (crossing, crossing.and necessary)⟩

@[legal_model] def refusal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 11, "3"⟩,
        "进境的外国人拒绝接受本条规定的检疫查验措施的，海关可以作出不准其进境的决定，并同时通知移民管理机构。"⟩
     methods := [.literal]
     externalFacts := ["进境、外国人身份、拒绝本条查验措施及海关作出不准进境决定。"]
     conclusion := "进境外国人拒绝本条措施时海关可决定不准进境。第二项核本款路径下已决定时同时通知移民管理机构的义务。"
     scopeNote := "第一项只核授权条件。第二项对超出授权或依据未明的决定保持未决。" },
   fun inbound foreigner refused denied =>
     let power := inbound.and (foreigner.and refused)
     (power, if power = .established then denied else .undetermined)⟩

theorem passport_need (n : FactStatus) :
    inspection.expected .established n = (.established, n) := by
  cases n <;> rfl

theorem notice_trigger (i f r d : FactStatus) :
    (refusal.expected i f r d).2 = .established ↔
      (i = .established ∧ f = .established ∧ r = .established) ∧ d = .established := by
  simp [refusal, FactStatus.and_eq_established_iff]
  split <;> simp_all

example : refusal.expected .negated .established .established .established =
    (.negated, .undetermined) := by decide

@[legal_model, legal_non_action] inductive Finding where
  | infected | suspected
  deriving DecidableEq, Repr

@[legal_model] def findings : LegalModel (List Finding) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 12, "1"⟩,
        "海关依据检疫医师提供的检疫查验结果，对判定为检疫传染病染疫人、疑似染疫人的，应当立即采取有效的现场防控措施，并及时通知口岸所在地县级以上地方人民政府疾病预防控制部门。"⟩
     methods := [.literal]
     conclusion := "这里的疑似对象也限检疫传染病。"
     scopeNote := "仅定位本句所列类别，具体事实另核。" },
   [.infected, .suspected]⟩

@[legal_model] def findingsTerms : LegalModel.EnumerationMapping findings :=
  { entries := [("检疫传染病染疫人", [.infected]),
                ("疑似染疫人", [.suspected])] }

@[legal_model] def transfer : LegalModel ((Finding → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 12, "1"⟩,
        "海关依据检疫医师提供的检疫查验结果，对判定为检疫传染病染疫人、疑似染疫人的，应当立即采取有效的现场防控措施，并及时通知口岸所在地县级以上地方人民政府疾病预防控制部门。接到通知的疾病预防控制部门应当及时组织将检疫传染病染疫人、疑似染疫人接送至县级以上地方人民政府指定的医疗机构或者其他场所实施隔离治疗或者医学观察。有关医疗机构和场所应当及时接收。"⟩
     methods := [.literal]
     externalFacts := ["两种判定及该疾控部门收到相应通知的事实。"]
     conclusion := "检疫医师查验结果中的任一上述判定触发海关立即有效现场防控和及时通知。口岸所在地县级以上地方政府疾控部门接到该通知后须及时组织接送。"
     scopeNote := "第二项只查接送义务触发，不在隔离治疗与医学观察间代选。" },
   fun finding received =>
     let duty := (finding .infected).or (finding .suspected)
     (duty, if duty = .negated ∧ received = .established then .undetermined
            else duty.and received)⟩

@[legal_model] def priority :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 12, "2"⟩,
        "对可能患有监测传染病的人员，海关应当发给就诊方便卡，并及时通知口岸所在地县级以上地方人民政府疾病预防控制部门。对持有就诊方便卡的人员，医疗机构应当优先诊治。"⟩
     methods := [.literal]
     externalFacts := ["患病可能性、发卡、及时通知及就诊时持卡情况。"]
     conclusion := "可能患监测传染病触发海关发卡和及时通知，医疗机构优先诊治看是否持卡。"
     scopeNote := "第一项查触发后发卡与及时通知是否均已履行，第二项查优先诊治义务。发卡与就诊时持卡分别取证。" },
   fun possible issued notified holds =>
     (if possible = .established then issued.and notified else .undetermined, holds)⟩

example : transfer.expected (fun _ => .negated) .established =
    (.negated, .undetermined) := by decide

theorem transfer_iff (f : Finding → FactStatus) (r : FactStatus) :
    (transfer.expected f r).2 = .established ↔
      (f .infected = .established ∨ f .suspected = .established) ∧ r = .established := by
  simp only [transfer]
  split
  · rename_i h
    rw [← either_yes, h.1]
    simp
  · simp [FactStatus.and_eq_established_iff, either_yes]

theorem suspected_and_card (i n : FactStatus) :
    transfer.expected (fun | .infected => i | .suspected => .established) .established =
      (.established, .established) ∧
    priority.expected .established .established n .undetermined = (n, .undetermined) := by
  cases i <;> cases n <;> exact ⟨rfl, rfl⟩

/-! ## 托运申报和特殊物品审批 -/

@[legal_model, legal_non_action] inductive Declarant where
  | consignor | agent
  deriving DecidableEq, Repr

@[legal_model] def declarants : LegalModel (List Declarant) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 21, "1"⟩,
        "托运尸体、骸骨进境出境的，托运人或者其代理人应当按照规定向海关如实申报"⟩
     methods := [.literal]
     conclusion := "托运人和该托运人的代理人可择一申报。"
     scopeNote := "仅定位本句所列类别，具体事实另核。" },
   [.consignor, .agent]⟩

@[legal_model] def declarantsTerms : LegalModel.EnumerationMapping declarants :=
  { entries := [("托运人", [.consignor]),
                ("其代理人", [.agent])] }

@[legal_model, legal_non_action] inductive Remains where
  | body | bones
  deriving DecidableEq, Repr

@[legal_model] def remains : LegalModel (List Remains) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 21, "1"⟩,
        "托运尸体、骸骨进境出境的"⟩
     methods := [.literal]
     conclusion := "本款托运涵盖两类对象。"
     scopeNote := "仅定位本句所列类别，具体事实另核。" },
   [.body, .bones]⟩

@[legal_model] def remainsTerms : LegalModel.EnumerationMapping remains :=
  { entries := [("尸体", [.body]),
                ("骸骨", [.bones])] }

@[legal_model] def consignment :
    LegalModel ((Declarant → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 21, "1"⟩,
        "托运尸体、骸骨进境出境的，托运人或者其代理人应当按照规定向海关如实申报，经检疫查验合格后，方可进境出境。"⟩
     methods := [.literal]
     externalFacts := ["各主体申报及事前查验合格情况。"]
     conclusion := "第一项核实任一法定主体按规定向海关如实申报，第二项单查进出境前查验合格。"
     scopeNote := "限托运尸体或骸骨进出境。两项均不能单独推出放行。" },
   fun reports passed => ((reports .consignor).or (reports .agent), passed)⟩

@[legal_model] def cremation : LegalModel (Remains → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 21, "2"⟩,
        "因患检疫传染病死亡的，尸体应当就近火化。"⟩
     methods := [.literal]
     externalFacts := ["对象和死亡原因。"]
     conclusion := "因患检疫传染病死亡的尸体应就近火化。"
     scopeNote := "仅核本款明示对象，不推定骸骨可进出境。" },
   fun kind cause => match kind with | .body => cause | .bones => .negated⟩

theorem declaration_and_check (r : Declarant → FactStatus) (p : FactStatus) :
    consignment.expected r p = (.established, .established) ↔
      (r .consignor = .established ∨ r .agent = .established) ∧ p = .established := by
  simp [consignment, either_yes]

theorem cause_controls (c : FactStatus) :
    cremation.expected .body c = c ∧ cremation.expected .bones c = .negated :=
  ⟨rfl, rfl⟩

@[legal_model, legal_non_action] inductive Goods where
  | humanTissue | pathogen | biological
  deriving DecidableEq, Repr

@[legal_model] def namedGoods : LegalModel (List Goods) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 22, "1"⟩,
        "血液等人体组织、病原微生物、生物制品等关系公共卫生安全的货物、物品"⟩
     methods := [.literal]
     conclusion := "只列明示类别，其他关系公共卫生安全的货物、物品另核。"
     scopeNote := "仅定位本句所列类别，具体事实另核。" },
   [.humanTissue, .pathogen, .biological]⟩

@[legal_model] def namedGoodsTerms : LegalModel.EnumerationMapping namedGoods :=
  { entries := [("血液等人体组织", [.humanTissue]),
                ("病原微生物", [.pathogen]),
                ("生物制品", [.biological])] }

@[legal_model] def goodsScope : LegalModel ((Goods → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := namedGoods.reading.source
     methods := [.literal]
     externalFacts := ["各明列类别和其他关系公共卫生安全的物品归属。"]
     conclusion := "明列类别或经核实属于其余法定范围均可进入管理例外审查。"
     scopeNote := "不因不在明列范围就推定不涉及公共卫生安全。" },
   fun named other =>
     (named .humanTissue).or ((named .pathogen).or ((named .biological).or other))⟩

@[legal_model, legal_non_action] inductive Regime where
  | drug | veterinary | device
  deriving DecidableEq, Repr

@[legal_model] def exceptions : LegalModel (List Regime) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 22, "1"⟩,
        "除纳入药品、兽药、医疗器械管理的外"⟩
     methods := [.literal]
     conclusion := "任一管理类别即可进入本条除外范围。"
     scopeNote := "仅定位本句所列类别，具体事实另核。" },
   [.drug, .veterinary, .device]⟩

@[legal_model] def exceptionsTerms : LegalModel.EnumerationMapping exceptions :=
  { entries := [("药品", [.drug]),
                ("兽药", [.veterinary]),
                ("医疗器械", [.device])] }

@[legal_model] def specialGoods :
    LegalModel (FactStatus → (Regime → FactStatus) → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 22, "1"⟩,
        "血液等人体组织、病原微生物、生物制品等关系公共卫生安全的货物、物品进境出境，除纳入药品、兽药、医疗器械管理的外，应当由海关事先实施卫生检疫审批，并经检疫查验合格后方可进境出境。"⟩
     methods := [.literal]
     externalFacts := ["货物物品性质、管理归属、事先审批及查验结果。"]
     conclusion := "第一项是本条特别程序适用条件。适用时第二项查海关事先审批与进出境前查验合格两项。"
     scopeNote := "关系公共卫生安全的范围开放。除外或适用未明时不作通关结论。" },
   fun covered managed prior passed =>
     let excluded := (managed .drug).or ((managed .veterinary).or (managed .device))
     let duty := covered.and excluded.not
     (duty, if duty = .established then prior.and passed else .undetermined)⟩

theorem special_iff (c : FactStatus) (m : Regime → FactStatus) (a p : FactStatus) :
    (specialGoods.expected c m a p).2 = .established ↔
      (c = .established ∧ m .drug = .negated ∧ m .veterinary = .negated ∧
        m .device = .negated) ∧ a = .established ∧ p = .established := by
  simp [specialGoods, FactStatus.and_eq_established_iff, not_yes, FactStatus.or_eq_negated_iff]
  split <;> simp_all [FactStatus.and_eq_established_iff]

theorem open_goods (o a p : FactStatus) :
    (specialGoods.expected (goodsScope.expected (fun _ => .negated) o)
      (fun _ => .negated) a p).2 = .established ↔
      o = .established ∧ a = .established ∧ p = .established := by
  rw [special_iff]
  cases o <;> simp [goodsScope, FactStatus.or]

theorem device_exception (d v a p : FactStatus) :
    specialGoods.expected .established
      (fun | .drug => d | .veterinary => v | .device => .established) a p =
      (.negated, .undetermined) := by
  cases d <;> cases v <;> rfl

example : specialGoods.expected .established (fun _ => .undetermined) .established .established =
    (.undetermined, .undetermined) := by decide

/-! ## 第五章的适用、提请与支持职责 -/

@[legal_model] def chapter : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 34, "1"⟩,
        "发生重大传染病疫情，需要在口岸采取应急处置措施的，适用本章规定。"⟩
     methods := [.literal]
     externalFacts := ["疫情重大性及口岸应急需要。"]
     conclusion := "重大疫情和口岸处置需要共同触发本章。"
     scopeNote := "不从发生疫情直接推定口岸需要。" },
   fun major need => major.and need⟩

theorem chapter_iff (m n : FactStatus) :
    chapter.expected m n = .established ↔ m = .established ∧ n = .established :=
  FactStatus.and_eq_established_iff m n

@[legal_model, legal_non_action] inductive Applicant where
  | customs | health | control
  deriving DecidableEq, Repr

@[legal_model] def applicants : LegalModel (List Applicant) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 35, "1"⟩,
        "发生重大传染病疫情，需要在口岸采取应急处置措施的，海关总署、国务院卫生健康主管部门、国务院疾病预防控制部门应当提请国务院批准启动应急响应。"⟩
     methods := [.literal]
     conclusion := "提请主体限这三部门，配合工作的其他部门不据此取得提请职责。"
     scopeNote := "仅定位本句所列类别，具体事实另核。" },
   [.customs, .health, .control]⟩

@[legal_model] def applicantsTerms : LegalModel.EnumerationMapping applicants :=
  { entries := [("海关总署", [.customs]),
                ("国务院卫生健康主管部门", [.health]),
                ("国务院疾病预防控制部门", [.control])] }

@[legal_model] def request :
    LegalModel (FactStatus → FactStatus → (Applicant → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := applicants.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨chapter.reading.source, .relatedProvision, "本章适用前提。"⟩]
     externalFacts := ["各部门参与本次提请的事实。"]
     conclusion := "触发时核三部门是否均参与提请国务院批准启动，允许共同提请。"
     scopeNote := "不要求三份文书，不由提请推出批准或具体措施决定。" },
   fun major need filed =>
     let due := chapter.expected major need
     (due, if due = .established then
       (filed .customs).and ((filed .health).and (filed .control)) else .undetermined)⟩

@[legal_model] def supportBodies : LegalModel (List OrgType) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 35, "2"⟩,
        "口岸所在地县级以上地方人民政府"⟩
     methods := [.literal]
     conclusion := "按地方人民政府类别识别支持主体，另核地域和层级。"
     scopeNote := "仅定位本句所列类别，具体事实另核。" },
   [localGovernmentType]⟩

@[legal_model] def supportBodiesTerms : LegalModel.EnumerationMapping supportBodies :=
  { entries := [("地方人民政府", [localGovernmentType])] }

@[legal_model, legal_organization_use] def supportBodiesRefs : OrganizationReferences supportBodiesTerms :=
  ⟨fun o => some (.organizationType o)⟩

@[legal_model] def supportDuty :
    LegalModel (FactStatus → FactStatus → Option OrgType → FactStatus → Option Ordering → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 35, "2"⟩,
        "口岸所在地县级以上地方人民政府应当为应急处置提供场所、设施、设备、物资以及人力和技术等支持。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨chapter.reading.source, .relatedProvision, "本章适用前提。"⟩]
     externalFacts := ["机关类别、口岸所在地及与县级相比的实际层级。"]
     conclusion := "本章适用时，口岸所在地县级及以上地方政府应提供支持。"
     scopeNote := "只判断地方政府的支持义务。类别未明或不符则待核。层级按低于、等于、高于县级比较。" },
   fun major need body atPort rank =>
     if body = some localGovernmentType then
       let eligible := match rank with
         | none => FactStatus.undetermined
         | some .lt => FactStatus.negated
         | some .eq | some .gt => FactStatus.established
       (chapter.expected major need).and (atPort.and eligible)
     else .undetermined⟩

theorem request_iff (m n : FactStatus) (f : Applicant → FactStatus) :
    (request.expected m n f).2 = .established ↔
      (m = .established ∧ n = .established) ∧ f .customs = .established ∧
        f .health = .established ∧ f .control = .established := by
  simp [request, chapter_iff]
  split <;> simp_all [FactStatus.and_eq_established_iff]

/-- 已知地域与两项应急条件时，比较县级上下的边界。任一机关类别缺证均不作归责。 -/
theorem local_support (m n t : FactStatus) (r : Option Ordering) (body : Option OrgType) :
    (supportDuty.expected m n (some localGovernmentType) t r = .established ↔
      (m = .established ∧ n = .established) ∧ t = .established ∧
        (r = some .eq ∨ r = some .gt)) ∧
    supportDuty.expected m n none t r = .undetermined ∧
    supportDuty.expected .established .established body .established none = .undetermined := by
  refine ⟨?_, rfl, ?_⟩
  · cases r with
    | none => simp [supportDuty, chapter_iff, FactStatus.and_eq_established_iff]
    | some l => cases l <;> simp [supportDuty, chapter_iff, FactStatus.and_eq_established_iff]
  · simp only [supportDuty]
    split <;> rfl

example : supportDuty.expected .established .established (some localCongressType)
    .established (some .eq) = .undetermined := by decide

example : supportDuty.expected .established .established (some localGovernmentType)
    .established (some .lt) = .negated := by decide

/-! ## 第36条第1款第4项与第2款。时间只表示同一时间轴上已核实的先后。 -/

@[legal_model] def decisionMaker : LegalModel (List OrgId) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 36, "1"⟩,
        "经国务院决定"⟩
     methods := [.literal]
     conclusion := "具体措施须有国务院决定。"
     scopeNote := "仅定位本句所列类别，具体事实另核。" },
   [stateCouncilOrgId]⟩

@[legal_model] def decisionMakerTerms : LegalModel.EnumerationMapping decisionMaker :=
  { entries := [("国务院", [stateCouncilOrgId])] }

@[legal_model, legal_organization_use] def decisionMakerRefs : OrganizationReferences decisionMakerTerms :=
  ⟨fun o => some (.organization o)⟩

@[legal_model, legal_non_action] inductive PortTarget where
  | port | functions
  deriving DecidableEq, Repr

@[legal_model] def portTargets : LegalModel (List PortTarget) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 36, "1.4"⟩,
        "（四）暂时关闭有关口岸或者暂停有关口岸部分功能；"⟩
     methods := [.literal]
     conclusion := "分别核对暂时关闭的口岸和暂停的部分功能。"
     scopeNote := "仅定位本句所列类别，具体事实另核。" },
   [.port, .functions]⟩

@[legal_model] def portTargetsTerms : LegalModel.EnumerationMapping portTargets :=
  { entries := [("有关口岸", [.port]),
                ("有关口岸部分功能", [.functions])] }

@[legal_model] def authority :
    LegalModel (FactStatus → FactStatus → FactStatus → PortTarget → (OrgId → PortTarget → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 36, "1"⟩,
        "根据重大传染病疫情应急处置需要，经国务院决定，可以采取下列措施："⟩
     methods := [.literal, .systematic]
     supporting := [⟨chapter.reading.source, .relatedProvision, "口岸应急处置的前提。"⟩,
       ⟨portTargets.reading.source, .relatedProvision, "限定措施与对象。"⟩]
     externalFacts := ["具体措施需要及国务院决定对该措施的覆盖。"]
     conclusion := "本章适用、具体措施有应急需要且国务院决定涵盖同一措施时，具备本项权限条件。"
     scopeNote := "仅核暂时关闭有关口岸或暂停部分功能。按机关和对象核实决定，只读取国务院的具体决定，地方支持、启动批准均不能充当该决定。" },
   fun major need specific target decided =>
     (chapter.expected major need).and (specific.and (decided stateCouncilOrgId target))⟩

@[legal_model] def advance : LegalModel (Option Int → Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 36, "2"⟩,
        "采取前款规定的应急处置措施，应当事先公布。"⟩
     methods := [.literal]
     externalFacts := ["同一措施的公布和实施时点。"]
     conclusion := "事先要求公布严格早于实施，同时公布不满足。"
     scopeNote := "同一精度的整数时点，精度不足以排序时传入未核。仅核已知实施时点，未查到公布时间不等于已证实未公布。" },
   fun announced start => match announced with
     | none => .undetermined
     | some t => .ofBool (decide (t < start))⟩

theorem authority_iff (m n s : FactStatus) (t : PortTarget) (d : OrgId → PortTarget → FactStatus) :
    authority.expected m n s t d = .established ↔
      (m = .established ∧ n = .established) ∧ s = .established ∧ d stateCouncilOrgId t = .established := by
  simp [authority, chapter_iff, FactStatus.and_eq_established_iff]

/-- 按同一项措施合查权限和公告顺序，不判断应急响应启动程序已经完成。 -/
@[legal_model] def procedure :
    LegalModel (FactStatus → FactStatus → FactStatus → PortTarget →
      (OrgId → PortTarget → FactStatus) → Option Int → Int → FactStatus) :=
  ⟨{ source := advance.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨authority.reading.source, .relatedProvision, "具体决定和应急需要。"⟩,
       ⟨portTargets.reading.source, .relatedProvision, "只检验第4项。"⟩]
     conclusion := "决定范围和事先公布须分别满足。"
     scopeNote := "只核这两方面，不推断措施的全部合法性。" },
   fun m n s t d a start => (authority.expected m n s t d).and (advance.expected a start)⟩

theorem prior_iff (a t : Int) :
    advance.expected (some a) t = .established ↔ a < t := by
  by_cases h : a < t <;> simp [advance, FactStatus.ofBool, h]

theorem procedure_iff (m n s : FactStatus) (t : PortTarget)
    (d : OrgId → PortTarget → FactStatus) (a start : Int) :
    procedure.expected m n s t d (some a) start = .established ↔
      ((m = .established ∧ n = .established) ∧ s = .established ∧
        d stateCouncilOrgId t = .established) ∧ a < start := by
  simp [procedure, FactStatus.and_eq_established_iff, authority_iff, prior_iff]

/-- 即使公告提前且其他机关支持关闭，国务院只决定暂停部分功能仍不足以关闭口岸。 -/
theorem partial_only (start : Int) (d : OrgId → PortTarget → FactStatus)
    (hp : d stateCouncilOrgId .port = .negated)
    (hf : d stateCouncilOrgId .functions = .established) :
    procedure.expected .established .established .established .port d
      (some (start - 1)) start = .negated ∧
    procedure.expected .established .established .established .functions d
      (some (start - 1)) start = .established := by
  constructor
  · simp [procedure, authority, chapter, hp, FactStatus.and]
  · rw [procedure_iff]
    exact ⟨⟨⟨rfl, rfl⟩, rfl, hf⟩, by omega⟩

theorem missing_time (m n s : FactStatus) (t : PortTarget)
    (d : OrgId → PortTarget → FactStatus) (start : Int) :
    procedure.expected m n s t d none start = .undetermined ↔
      authority.expected m n s t d ≠ .negated := by
  simp only [procedure, advance]
  cases authority.expected m n s t d <;> decide

theorem timing_edges (t : Int) :
    advance.expected (some (t - 1)) t = .established ∧
    advance.expected (some t) t = .negated ∧
    advance.expected (some (t + 1)) t = .negated ∧
    advance.expected none t = .undetermined := by
  simp [advance, FactStatus.ofBool, show t - 1 < t by omega, show ¬ t + 1 < t by omega]

@[legal_model] def followUp : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_009", "2024-06-28", 37, "1"⟩,
        "采取本章规定的应急处置措施，应当根据重大传染病疫情防控的实际情况，及时调整或者解除，并予以公布。"⟩
     methods := [.literal]
     externalFacts := ["及时且符合实际的调整、解除及对应公布。"]
     conclusion := "依实际防控情况及时调整或解除，且须公布相应处理。"
     scopeNote := "限已采取的本章措施和同一次处理。及时性随实际情况核定，不移用事先公布标准。" },
   fun adjusted lifted published => (adjusted.or lifted).and published⟩

theorem follow_up_iff (a l p : FactStatus) :
    followUp.expected a l p = .established ↔
      (a = .established ∨ l = .established) ∧ p = .established := by
  simp [followUp, FactStatus.and_eq_established_iff, either_yes]

example : followUp.expected .negated .established .negated = .negated := by decide

/-! 交叉核对机关引用与本次选取的款项，防止规则保持不变而条号或机关漂移。 -/

example : supportBodiesRefs.referent localGovernmentType = some (.organizationType localGovernmentType) ∧
    decisionMakerRefs.referent stateCouncilOrgId = some (.organization stateCouncilOrgId) :=
  ⟨rfl, rfl⟩

example :
    [catalogues.reading.source, inspection.reading.source, refusal.reading.source,
      findings.reading.source, transfer.reading.source, priority.reading.source,
      declarants.reading.source, remains.reading.source, consignment.reading.source,
      cremation.reading.source, namedGoods.reading.source, exceptions.reading.source,
      specialGoods.reading.source].map (fun x => (x.provision.article, x.provision.paragraph)) =
    [(3,"2"), (11,"1"), (11,"3"), (12,"1"), (12,"1"), (12,"2"),
      (21,"1"), (21,"1"), (21,"1"), (21,"2"), (22,"1"), (22,"1"), (22,"1")] := by rfl

example :
    [chapter.reading.source, applicants.reading.source, supportBodies.reading.source,
      supportDuty.reading.source, decisionMaker.reading.source, portTargets.reading.source,
      authority.reading.source, advance.reading.source, followUp.reading.source].map
        (fun x => (x.provision.article, x.provision.paragraph)) =
    [(34,"1"), (35,"1"), (35,"2"), (35,"2"), (36,"1"), (36,"1.4"), (36,"1"),
      (36,"2"), (37,"1")] := by rfl

/-! ## 逐条原文—规则机器核验投影（第 3、11、12、21、22、34–37 条） -/

/-- 第 3、11、12、21、22、34–37 条规范分句与应急措施列举项。 -/
@[legal_model, legal_non_action] inductive PortResponseClause where
  | art3Para1Definition
  | art3Para2CatalogueProcedure
  | art3Para3CatalogueAdjustment
  | art11Para1BasicInspection
  | art11Para2AdditionalInspection
  | art11Para3RefusalOfEntry
  | art12Para1CustomsControl
  | art12Para1CdcTransfer
  | art12Para1FacilityReceive
  | art12Para2CardAndNotice
  | art12Para2PriorityCare
  | art21Para1DeclareRemains
  | art21Para1PassRemains
  | art21Para2Cremation
  | art22Para1SpecialGoodsApproval
  | art34Para1ChapterScope
  | art35Para1RequestApproval
  | art35Para1CooperateResponse
  | art35Para2LocalSupport
  | art36Para1EmergencyStem
  | art36Para1Item1Sampling
  | art36Para1Item2BanGoods
  | art36Para1Item3DesignatePort
  | art36Para1Item4ClosePort
  | art36Para1Item5CloseBorder
  | art36Para1Item6OtherMeasures
  | art36Para2AdvancePublish
  | art37Para1AdjustOrLift
  deriving DecidableEq, Repr

@[legal_model] def art3Para1Model : LegalModel (List PortResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 3) "1"
    "本法所称传染病，包括检疫传染病、监测传染病和其他需要在口岸采取相应卫生检疫措施的新发传染病、突发原因不明的传染病。").literalModel
    "界定本法所称传染病的范围。"
    "仅核对第 3 条第 1 款。"
    [.art3Para1Definition]
@[legal_model] def art3Para1Map : LegalModel.EnumerationMapping art3Para1Model :=
  art3Para1Model.mapSingleExplicit "本法所称传染病，包括检疫传染病、监测传染病和其他需要在口岸采取相应卫生检疫措施的新发传染病、突发原因不明的传染病" [.art3Para1Definition]
@[norm_projection] def art3Para1Projection : LegalModel.EnumerationProjection art3Para1Model :=
  art3Para1Map.statement .composition "本法"
    (decode := art3Para1Map.decodeExact
      "传染病包括检疫传染病、监测传染病和其他需要在口岸采取相应卫生检疫措施的新发传染病、突发原因不明的传染病"
      "本法所称传染病，包括检疫传染病、监测传染病和其他需要在口岸采取相应卫生检疫措施的新发传染病、突发原因不明的传染病")

@[legal_model] def art3Para2Model : LegalModel (List PortResponseClause) :=
  catalogues.reading.source.literalModel
    "检疫传染病目录报国务院批准后公布，监测传染病目录编制调整并公布。"
    "仅核对第 3 条第 2 款。"
    [.art3Para2CatalogueProcedure]
@[legal_model] def art3Para2Map : LegalModel.EnumerationMapping art3Para2Model :=
  art3Para2Model.mapSingleExplicit "检疫传染病目录，由国务院疾病预防控制部门会同海关总署编制、调整，报国务院批准后公布。监测传染病目录，由国务院疾病预防控制部门会同海关总署编制、调整并公布"
  [.art3Para2CatalogueProcedure]
@[norm_projection] def art3Para2Projection : LegalModel.EnumerationProjection art3Para2Model :=
  art3Para2Map.statement .procedure "国务院疾病预防控制部门会同海关总署"
    (decode := art3Para2Map.decodeExact
      "编制、调整检疫传染病目录，报国务院批准后公布；编制、调整并公布监测传染病目录"
      "检疫传染病目录，由国务院疾病预防控制部门会同海关总署编制、调整，报国务院批准后公布。监测传染病目录，由国务院疾病预防控制部门会同海关总署编制、调整并公布")

@[legal_model] def art3Para3Model : LegalModel (List PortResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 3) "3"
    "检疫传染病目录、监测传染病目录应当根据境内外传染病暴发、流行情况和危害程度及时调整。").literalModel
    "两类目录应当根据境内外疫情和危害程度及时调整。"
    "仅核对第 3 条第 3 款。"
    [.art3Para3CatalogueAdjustment]
@[legal_model] def art3Para3Map : LegalModel.EnumerationMapping art3Para3Model :=
  art3Para3Model.mapSingleExplicit "检疫传染病目录、监测传染病目录应当根据境内外传染病暴发、流行情况和危害程度及时调整" [.art3Para3CatalogueAdjustment]
@[norm_projection] def art3Para3Projection : LegalModel.EnumerationProjection art3Para3Model :=
  art3Para3Map.statement .duty "国务院疾病预防控制部门、海关总署"
    (decode := art3Para3Map.decodeExact
      "根据境内外传染病暴发、流行情况和危害程度及时调整检疫传染病目录、监测传染病目录"
      "检疫传染病目录、监测传染病目录应当根据境内外传染病暴发、流行情况和危害程度及时调整")
    (prerequisites := ["根据境内外传染病暴发、流行情况和危害程度"])
    (proceduralTiming := some "及时")

@[legal_model] def art11Para1Model : LegalModel (List PortResponseClause) :=
  inspection.reading.source.literalModel
    "海关可对进出境人员要求健康申报、体温检测、医学巡查并在必要时查阅旅行证件。"
    "仅核对第 11 条第 1 款。"
    [.art11Para1BasicInspection]
@[legal_model] def art11Para1Map : LegalModel.EnumerationMapping art11Para1Model :=
  art11Para1Model.mapSingleExplicit "对进境出境人员，海关可以要求如实申报健康状况及相关信息，进行体温检测、医学巡查，必要时可以查阅旅行证件" [.art11Para1BasicInspection]
@[norm_projection] def art11Para1Projection : LegalModel.EnumerationProjection art11Para1Model :=
  art11Para1Map.statement .authority "海关"
    (decode := art11Para1Map.decodeExact
      "要求如实申报健康状况及相关信息，进行体温检测、医学巡查，必要时可以查阅旅行证件"
      "对进境出境人员，海关可以要求如实申报健康状况及相关信息，进行体温检测、医学巡查，必要时可以查阅旅行证件")
    (prerequisites := ["对进境出境人员"])
    (proceduralTiming := some "必要时")

@[legal_model] def art11Para2Model : LegalModel (List PortResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 11) "2"
    "除前款规定的检疫查验措施外，海关还可以根据情况对有关进境出境人员实施下列检疫查验措施：\n（一）要求提供疫苗接种证明或者其他预防措施证明并进行核查；\n（二）进行流行病学调查、医学检查；\n（三）法律、行政法规规定的其他检疫查验措施。").literalModel
    "海关还可根据情况对有关进出境人员实施疫苗接种证明核查、流调医检及其他法定查验措施。"
    "仅核对第 11 条第 2 款。"
    [.art11Para2AdditionalInspection]
@[legal_model] def art11Para2Map : LegalModel.EnumerationMapping art11Para2Model :=
  art11Para2Model.mapSingleExplicit "除前款规定的检疫查验措施外，海关还可以根据情况对有关进境出境人员实施下列检疫查验措施：\n（一）要求提供疫苗接种证明或者其他预防措施证明并进行核查；\n（二）进行流行病学调查、医学检查；\n（三）法律、行政法规规定的其他检疫查验措施"
  [.art11Para2AdditionalInspection]
@[norm_projection] def art11Para2Projection : LegalModel.EnumerationProjection art11Para2Model :=
  art11Para2Map.statement .authority "海关"
    (decode := art11Para2Map.decodeExact
      "根据情况对有关进境出境人员实施要求提供疫苗接种证明或者其他预防措施证明并进行核查、进行流行病学调查和医学检查、法律行政法规规定的其他检疫查验措施"
      "除前款规定的检疫查验措施外，海关还可以根据情况对有关进境出境人员实施下列检疫查验措施：\n（一）要求提供疫苗接种证明或者其他预防措施证明并进行核查；\n（二）进行流行病学调查、医学检查；\n（三）法律、行政法规规定的其他检疫查验措施")
    (prerequisites := ["除前款规定的检疫查验措施外", "根据情况"])
    (joinPrintedLines := true)

@[legal_model] def art11Para3Model : LegalModel (List PortResponseClause) :=
  refusal.reading.source.literalModel
    "进境外国人拒绝接受检疫查验措施的，海关可决定不准进境并同时通知移民管理机构。"
    "仅核对第 11 条第 3 款。"
    [.art11Para3RefusalOfEntry]
@[legal_model] def art11Para3Map : LegalModel.EnumerationMapping art11Para3Model :=
  art11Para3Model.mapSingleExplicit "进境的外国人拒绝接受本条规定的检疫查验措施的，海关可以作出不准其进境的决定，并同时通知移民管理机构" [.art11Para3RefusalOfEntry]
@[norm_projection] def art11Para3Projection : LegalModel.EnumerationProjection art11Para3Model :=
  art11Para3Map.statement .authority "海关"
    (decode := art11Para3Map.decodeExact
      "作出不准其进境的决定，并同时通知移民管理机构"
      "进境的外国人拒绝接受本条规定的检疫查验措施的，海关可以作出不准其进境的决定，并同时通知移民管理机构")
    (prerequisites := ["进境的外国人拒绝接受本条规定的检疫查验措施"])

@[legal_model] def art12Para1CustomsModel : LegalModel (List PortResponseClause) :=
  findings.reading.source.literalModel
    "海关对判定为检疫传染病染疫人、疑似染疫人的应当立即采取现场防控并及时通知疾控部门。"
    "仅核对第 12 条第 1 款第 1 句。"
    [.art12Para1CustomsControl]
@[legal_model] def art12Para1CustomsMap : LegalModel.EnumerationMapping art12Para1CustomsModel :=
  art12Para1CustomsModel.mapSingleExplicit "海关依据检疫医师提供的检疫查验结果，对判定为检疫传染病染疫人、疑似染疫人的，应当立即采取有效的现场防控措施，并及时通知口岸所在地县级以上地方人民政府疾病预防控制部门"
  [.art12Para1CustomsControl]
@[norm_projection] def art12Para1CustomsProjection : LegalModel.EnumerationProjection art12Para1CustomsModel :=
  art12Para1CustomsMap.statement .duty "海关"
    (decode := art12Para1CustomsMap.decodeExact
      "立即采取有效的现场防控措施，并及时通知口岸所在地县级以上地方人民政府疾病预防控制部门"
      "海关依据检疫医师提供的检疫查验结果，对判定为检疫传染病染疫人、疑似染疫人的，应当立即采取有效的现场防控措施，并及时通知口岸所在地县级以上地方人民政府疾病预防控制部门")
    (prerequisites := ["依据检疫医师提供的检疫查验结果，对判定为检疫传染病染疫人、疑似染疫人"])
    (proceduralTiming := some "立即")

@[legal_model] def art12Para1CdcModel : LegalModel (List PortResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 12) "1"
    "接到通知的疾病预防控制部门应当及时组织将检疫传染病染疫人、疑似染疫人接送至县级以上地方人民政府指定的医疗机构或者其他场所实施隔离治疗或者医学观察。").literalModel
    "接到通知的疾控部门应当及时组织接送实施隔离治疗或者医学观察。"
    "仅核对第 12 条第 1 款第 2 句。"
    [.art12Para1CdcTransfer]
@[legal_model] def art12Para1CdcMap : LegalModel.EnumerationMapping art12Para1CdcModel :=
  art12Para1CdcModel.mapSingleExplicit "接到通知的疾病预防控制部门应当及时组织将检疫传染病染疫人、疑似染疫人接送至县级以上地方人民政府指定的医疗机构或者其他场所实施隔离治疗或者医学观察"
  [.art12Para1CdcTransfer]
@[norm_projection] def art12Para1CdcProjection : LegalModel.EnumerationProjection art12Para1CdcModel :=
  art12Para1CdcMap.statement .duty "接到通知的疾病预防控制部门"
    (decode := art12Para1CdcMap.decodeExact
      "及时组织将检疫传染病染疫人、疑似染疫人接送至县级以上地方人民政府指定的医疗机构或者其他场所实施隔离治疗或者医学观察"
      "接到通知的疾病预防控制部门应当及时组织将检疫传染病染疫人、疑似染疫人接送至县级以上地方人民政府指定的医疗机构或者其他场所实施隔离治疗或者医学观察")
    (prerequisites := ["接到通知"])
    (proceduralTiming := some "及时")

@[legal_model] def art12Para1FacilityModel : LegalModel (List PortResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 12) "1"
    "有关医疗机构和场所应当及时接收。").literalModel
    "有关医疗机构和场所应当及时接收。"
    "仅核对第 12 条第 1 款第 3 句。"
    [.art12Para1FacilityReceive]
@[legal_model] def art12Para1FacilityMap : LegalModel.EnumerationMapping art12Para1FacilityModel :=
  art12Para1FacilityModel.mapSingleExplicit "有关医疗机构和场所应当及时接收" [.art12Para1FacilityReceive]
@[norm_projection] def art12Para1FacilityProjection : LegalModel.EnumerationProjection art12Para1FacilityModel :=
  art12Para1FacilityMap.statement .duty "有关医疗机构和场所"
    (decode := art12Para1FacilityMap.decodeExact "及时接收" "有关医疗机构和场所应当及时接收")
    (proceduralTiming := some "及时")

@[legal_model] def art12Para2CustomsModel : LegalModel (List PortResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 12) "2"
    "对可能患有监测传染病的人员，海关应当发给就诊方便卡，并及时通知口岸所在地县级以上地方人民政府疾病预防控制部门。").literalModel
    "对可能患有监测传染病的人员，海关应当发给就诊方便卡并及时通知疾控部门。"
    "仅核对第 12 条第 2 款第 1 句。"
    [.art12Para2CardAndNotice]
@[legal_model] def art12Para2CustomsMap : LegalModel.EnumerationMapping art12Para2CustomsModel :=
  art12Para2CustomsModel.mapSingleExplicit "对可能患有监测传染病的人员，海关应当发给就诊方便卡，并及时通知口岸所在地县级以上地方人民政府疾病预防控制部门"
  [.art12Para2CardAndNotice]
@[norm_projection] def art12Para2CustomsProjection : LegalModel.EnumerationProjection art12Para2CustomsModel :=
  art12Para2CustomsMap.statement .duty "海关"
    (decode := art12Para2CustomsMap.decodeExact
      "发给就诊方便卡，并及时通知口岸所在地县级以上地方人民政府疾病预防控制部门"
      "对可能患有监测传染病的人员，海关应当发给就诊方便卡，并及时通知口岸所在地县级以上地方人民政府疾病预防控制部门")
    (prerequisites := ["对可能患有监测传染病的人员"])
    (proceduralTiming := some "及时")

@[legal_model] def art12Para2HospitalModel : LegalModel (List PortResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 12) "2"
    "对持有就诊方便卡的人员，医疗机构应当优先诊治。").literalModel
    "对持有就诊方便卡的人员，医疗机构应当优先诊治。"
    "仅核对第 12 条第 2 款第 2 句。"
    [.art12Para2PriorityCare]
@[legal_model] def art12Para2HospitalMap : LegalModel.EnumerationMapping art12Para2HospitalModel :=
  art12Para2HospitalModel.mapSingleExplicit "对持有就诊方便卡的人员，医疗机构应当优先诊治" [.art12Para2PriorityCare]
@[norm_projection] def art12Para2HospitalProjection : LegalModel.EnumerationProjection art12Para2HospitalModel :=
  art12Para2HospitalMap.statement .duty "医疗机构"
    (decode := art12Para2HospitalMap.decodeExact "优先诊治" "对持有就诊方便卡的人员，医疗机构应当优先诊治")
    (prerequisites := ["对持有就诊方便卡的人员"])

@[legal_model] def art21Para1DeclareModel : LegalModel (List PortResponseClause) :=
  declarants.reading.source.literalModel
    "托运尸体、骸骨进出境的，托运人或者其代理人应当按规定向海关如实申报。"
    "仅核对第 21 条第 1 款申报分句。"
    [.art21Para1DeclareRemains]
@[legal_model] def art21Para1DeclareMap : LegalModel.EnumerationMapping art21Para1DeclareModel :=
  art21Para1DeclareModel.mapSingleExplicit "托运尸体、骸骨进境出境的，托运人或者其代理人应当按照规定向海关如实申报" [.art21Para1DeclareRemains]
@[norm_projection] def art21Para1DeclareProjection : LegalModel.EnumerationProjection art21Para1DeclareModel :=
  art21Para1DeclareMap.statement .duty "托运人或者其代理人"
    (decode := art21Para1DeclareMap.decodeExact "按照规定向海关如实申报" "托运尸体、骸骨进境出境的，托运人或者其代理人应当按照规定向海关如实申报")
    (prerequisites := ["托运尸体、骸骨进境出境"])

@[legal_model] def art21Para1PassModel : LegalModel (List PortResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 21) "1"
    "经检疫查验合格后，方可进境出境。").literalModel
    "尸体、骸骨经检疫查验合格后方可进出境。"
    "仅核对第 21 条第 1 款放行分句。"
    [.art21Para1PassRemains]
@[legal_model] def art21Para1PassMap : LegalModel.EnumerationMapping art21Para1PassModel :=
  art21Para1PassModel.mapSingleExplicit "经检疫查验合格后，方可进境出境" [.art21Para1PassRemains]
@[norm_projection] def art21Para1PassProjection : LegalModel.EnumerationProjection art21Para1PassModel :=
  art21Para1PassMap.statement .permission "托运人或者其代理人"
    (prerequisites := ["经检疫查验合格"])

@[legal_model] def art21Para2Model : LegalModel (List PortResponseClause) :=
  cremation.reading.source.literalModel
    "因患检疫传染病死亡的尸体应当就近火化。"
    "仅核对第 21 条第 2 款。"
    [.art21Para2Cremation]
@[legal_model] def art21Para2Map : LegalModel.EnumerationMapping art21Para2Model :=
  art21Para2Model.mapSingleExplicit "因患检疫传染病死亡的，尸体应当就近火化" [.art21Para2Cremation]
@[norm_projection] def art21Para2Projection : LegalModel.EnumerationProjection art21Para2Model :=
  art21Para2Map.statement .duty "因患检疫传染病死亡的，尸体"
    (decode := art21Para2Map.decodeExact "就近火化" "因患检疫传染病死亡的，尸体应当就近火化")
    (prerequisites := ["因患检疫传染病死亡"])

@[legal_model] def art22Para1Model : LegalModel (List PortResponseClause) :=
  specialGoods.reading.source.literalModel
    "关系公共卫生安全的特殊物品进出境除法定例外外须经海关事先审批并查验合格。"
    "仅核对第 22 条第 1 款。"
    [.art22Para1SpecialGoodsApproval]
@[legal_model] def art22Para1Map : LegalModel.EnumerationMapping art22Para1Model :=
  art22Para1Model.mapSingleExplicit "血液等人体组织、病原微生物、生物制品等关系公共卫生安全的货物、物品进境出境，除纳入药品、兽药、医疗器械管理的外，应当由海关事先实施卫生检疫审批，并经检疫查验合格后方可进境出境"
  [.art22Para1SpecialGoodsApproval]
@[norm_projection] def art22Para1Projection : LegalModel.EnumerationProjection art22Para1Model :=
  art22Para1Map.statement .duty "血液等人体组织、病原微生物、生物制品等关系公共卫生安全的货物、物品"
    (decode := art22Para1Map.decodeExact
      "由海关事先实施卫生检疫审批，并经检疫查验合格后方可进境出境"
      "血液等人体组织、病原微生物、生物制品等关系公共卫生安全的货物、物品进境出境，除纳入药品、兽药、医疗器械管理的外，应当由海关事先实施卫生检疫审批，并经检疫查验合格后方可进境出境")
    (prerequisites := ["进境出境", "除纳入药品、兽药、医疗器械管理的外"])
    (exceptions := ["纳入药品、兽药、医疗器械管理"])

@[legal_model] def art34Para1Model : LegalModel (List PortResponseClause) :=
  chapter.reading.source.literalModel
    "发生重大传染病疫情需要在口岸采取应急处置措施的适用第五章规定。"
    "仅核对第 34 条第 1 款。"
    [.art34Para1ChapterScope]
@[legal_model] def art34Para1Map : LegalModel.EnumerationMapping art34Para1Model :=
  art34Para1Model.mapSingleExplicit "发生重大传染病疫情，需要在口岸采取应急处置措施的，适用本章规定" [.art34Para1ChapterScope]
@[norm_projection] def art34Para1Projection : LegalModel.EnumerationProjection art34Para1Model :=
  art34Para1Map.statement .purpose "口岸应急处置措施"
    (prerequisites := ["发生重大传染病疫情", "需要在口岸采取应急处置措施"])
    (territorialScope := some "本章规定")

@[legal_model] def art35Para1RequestModel : LegalModel (List PortResponseClause) :=
  applicants.reading.source.literalModel
    "海关总署、国务院卫生健康主管部门、国务院疾病预防控制部门应当提请国务院批准启动应急响应。"
    "仅核对第 35 条第 1 款第 1 句。"
    [.art35Para1RequestApproval]
@[legal_model] def art35Para1RequestMap : LegalModel.EnumerationMapping art35Para1RequestModel :=
  art35Para1RequestModel.mapSingleExplicit "发生重大传染病疫情，需要在口岸采取应急处置措施的，海关总署、国务院卫生健康主管部门、国务院疾病预防控制部门应当提请国务院批准启动应急响应"
  [.art35Para1RequestApproval]
@[norm_projection] def art35Para1RequestProjection : LegalModel.EnumerationProjection art35Para1RequestModel :=
  art35Para1RequestMap.statement .duty "海关总署、国务院卫生健康主管部门、国务院疾病预防控制部门"
    (decode := art35Para1RequestMap.decodeExact
      "提请国务院批准启动应急响应"
      "发生重大传染病疫情，需要在口岸采取应急处置措施的，海关总署、国务院卫生健康主管部门、国务院疾病预防控制部门应当提请国务院批准启动应急响应")
    (prerequisites := ["发生重大传染病疫情，需要在口岸采取应急处置措施"])

@[legal_model] def art35Para1CooperateModel : LegalModel (List PortResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 35) "1"
    "海关总署、国务院卫生健康主管部门、国务院疾病预防控制部门和其他有关部门应当依据各自职责，密切配合开展相关的应急处置工作。").literalModel
    "有关部门应当依据各自职责密切配合开展应急处置工作。"
    "仅核对第 35 条第 1 款第 2 句。"
    [.art35Para1CooperateResponse]
@[legal_model] def art35Para1CooperateMap : LegalModel.EnumerationMapping art35Para1CooperateModel :=
  art35Para1CooperateModel.mapSingleExplicit "海关总署、国务院卫生健康主管部门、国务院疾病预防控制部门和其他有关部门应当依据各自职责，密切配合开展相关的应急处置工作"
  [.art35Para1CooperateResponse]
@[norm_projection] def art35Para1CooperateProjection : LegalModel.EnumerationProjection art35Para1CooperateModel :=
  art35Para1CooperateMap.statement .duty "海关总署、国务院卫生健康主管部门、国务院疾病预防控制部门和其他有关部门"
    (decode := art35Para1CooperateMap.decodeExact
      "依据各自职责，密切配合开展相关的应急处置工作"
      "海关总署、国务院卫生健康主管部门、国务院疾病预防控制部门和其他有关部门应当依据各自职责，密切配合开展相关的应急处置工作")
    (prerequisites := ["启动应急响应"])

@[legal_model] def art35Para2Model : LegalModel (List PortResponseClause) :=
  supportDuty.reading.source.literalModel
    "口岸所在地县级以上地方人民政府应当为应急处置提供场所、设施、设备、物资及人力技术支持。"
    "仅核对第 35 条第 2 款。"
    [.art35Para2LocalSupport]
@[legal_model] def art35Para2Map : LegalModel.EnumerationMapping art35Para2Model :=
  art35Para2Model.mapSingleExplicit "口岸所在地县级以上地方人民政府应当为应急处置提供场所、设施、设备、物资以及人力和技术等支持" [.art35Para2LocalSupport]
@[norm_projection] def art35Para2Projection : LegalModel.EnumerationProjection art35Para2Model :=
  art35Para2Map.statement .duty "口岸所在地县级以上地方人民政府"
    (decode := art35Para2Map.decodeExact
      "为应急处置提供场所、设施、设备、物资以及人力和技术等支持"
      "口岸所在地县级以上地方人民政府应当为应急处置提供场所、设施、设备、物资以及人力和技术等支持")
    (prerequisites := ["应急处置需要"])

@[legal_model] def art36Para1StemModel : LegalModel (List PortResponseClause) :=
  authority.reading.source.literalModel
    "根据重大传染病疫情应急处置需要，经国务院决定可采取法定六类应急措施。"
    "仅核对第 36 条第 1 款统领句。"
    [.art36Para1EmergencyStem]
@[legal_model] def art36Para1StemMap : LegalModel.EnumerationMapping art36Para1StemModel :=
  art36Para1StemModel.mapSingleExplicit "根据重大传染病疫情应急处置需要，经国务院决定，可以采取下列措施" [.art36Para1EmergencyStem]
@[norm_projection] def art36Para1StemProjection : LegalModel.EnumerationProjection art36Para1StemModel :=
  art36Para1StemMap.statement .permission "国务院"
    (decode := art36Para1StemMap.decodeExact
      "决定采取下列措施：（一）对来自特定国家或者地区的人员实施采样检验；（二）禁止特定货物、物品进境出境；（三）指定进境出境口岸；（四）暂时关闭有关口岸或者暂停有关口岸部分功能；（五）暂时封锁有关国境；（六）其他必要的应急处置措施"
      "根据重大传染病疫情应急处置需要，经国务院决定，可以采取下列措施")
    (prerequisites := ["根据重大传染病疫情应急处置需要"])

@[legal_model] def art36Para1ItemsModel : LegalModel (List PortResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_009", "2024-06-28"⟩ (.ordinary 36) "1"
    "根据重大传染病疫情应急处置需要，经国务院决定，可以采取下列措施：\n（一）对来自特定国家或者地区的人员实施采样检验；\n（二）禁止特定货物、物品进境出境；\n（三）指定进境出境口岸；\n（四）暂时关闭有关口岸或者暂停有关口岸部分功能；\n（五）暂时封锁有关国境；\n（六）其他必要的应急处置措施。").literalModel
    "第 36 条第 1 款六项列明经国务院决定可采取的应急处置措施。"
    "核对第 36 条第 1 款六项措施全文。"
    [.art36Para1Item1Sampling, .art36Para1Item2BanGoods, .art36Para1Item3DesignatePort,
     .art36Para1Item4ClosePort, .art36Para1Item5CloseBorder, .art36Para1Item6OtherMeasures]
@[legal_model] def art36Para1ItemsMap : LegalModel.EnumerationMapping art36Para1ItemsModel :=
  art36Para1ItemsModel.mapAtoms [
    ("（一）对来自特定国家或者地区的人员实施采样检验", .art36Para1Item1Sampling),
    ("（二）禁止特定货物、物品进境出境", .art36Para1Item2BanGoods),
    ("（三）指定进境出境口岸", .art36Para1Item3DesignatePort),
    ("（四）暂时关闭有关口岸或者暂停有关口岸部分功能", .art36Para1Item4ClosePort),
    ("（五）暂时封锁有关国境", .art36Para1Item5CloseBorder),
    ("（六）其他必要的应急处置措施", .art36Para1Item6OtherMeasures)
  ]

@[legal_model] def art36Para2Model : LegalModel (List PortResponseClause) :=
  advance.reading.source.literalModel
    "采取前款规定的应急处置措施应当事先公布。"
    "仅核对第 36 条第 2 款。"
    [.art36Para2AdvancePublish]
@[legal_model] def art36Para2Map : LegalModel.EnumerationMapping art36Para2Model :=
  art36Para2Model.mapSingleExplicit "采取前款规定的应急处置措施，应当事先公布" [.art36Para2AdvancePublish]
@[norm_projection] def art36Para2Projection : LegalModel.EnumerationProjection art36Para2Model :=
  art36Para2Map.statement .duty "采取应急处置措施的单位"
    (decode := art36Para2Map.decodeExact "事先公布" "采取前款规定的应急处置措施，应当事先公布")
    (prerequisites := ["采取前款规定的应急处置措施"])
    (proceduralTiming := some "事先")

@[legal_model] def art37Para1Model : LegalModel (List PortResponseClause) :=
  followUp.reading.source.literalModel
    "采取本章应急处置措施应当根据疫情防控实际情况及时调整或者解除并予以公布。"
    "仅核对第 37 条第 1 款。"
    [.art37Para1AdjustOrLift]
@[legal_model] def art37Para1Map : LegalModel.EnumerationMapping art37Para1Model :=
  art37Para1Model.mapSingleExplicit "采取本章规定的应急处置措施，应当根据重大传染病疫情防控的实际情况，及时调整或者解除，并予以公布" [.art37Para1AdjustOrLift]
@[norm_projection] def art37Para1Projection : LegalModel.EnumerationProjection art37Para1Model :=
  art37Para1Map.statement .duty "采取应急处置措施的单位"
    (decode := art37Para1Map.decodeExact
      "根据重大传染病疫情防控的实际情况，及时调整或者解除应急处置措施，并予以公布"
      "采取本章规定的应急处置措施，应当根据重大传染病疫情防控的实际情况，及时调整或者解除，并予以公布")
    (prerequisites := ["采取本章规定的应急处置措施"])
    (proceduralTiming := some "根据实际情况及时")

end CnLaw.Semantics.FrontierHealthQuarantine.PortResponse
