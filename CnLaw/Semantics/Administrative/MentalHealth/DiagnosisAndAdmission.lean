import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国精神卫生法》：诊断、送诊、留院与住院程序（第25–40、74、75条）

2012-10-26 通过，2013-05-01 施行；现行文本为 2018-04-27 修正（施行日 2018-04-27）。
公开官方来源：国家法律法规数据库 https://flk.npc.gov.cn/ （2018-04-27 修正文本，核对日期 2026-12-15）。
本文件逐字引用任务提供的现行文本，不写入商业数据库链接。

阅读导航：
- 第25条：机构开展诊断、治疗活动的准入条件；
- 第27条：禁止违背本人意志的医学检查；
- 第28条：自愿送诊、第2款制止送诊与不得拒诊；
- 第29条：诊断由精神科执业医师作出；第28条第2款送诊者的留院、立即指派与及时出结论；
- 第25、28、29条衔接分歧：对不具备第25条条件而接到第28条第2款送诊的案件，并列三种
  未获有权解释确认的候选读法并证明其结论分歧，不选定现行法结论，不认定立法瑕疵；
- 第30–36条：住院原则与两类情形、监护人同意、再次诊断与鉴定、鉴定人面见与回避、
  鉴定记录、再次诊断/鉴定后的处理、住院手续；
- 第37–40条：权利告知、设施设备安全保障、治疗方案告知、保护性医疗措施；
- 第74、75条：拒绝诊断、未及时检查评估、违法保护性医疗措施的责任衔接与暂停执业期限区间。

未建模边界：第26条原则性规定与诊断标准制定；各条适用的医学技术标准内容；医疗损害
具体数额与民事责任；其他章节。事实分已证实/已否定/未核定三值，起算日、医学判断、
机构资质与监护人资格等由外部核定。本模块不重复第42、43条（Treatment.lean）、
第44、83条（全国审计）与第76条（定额罚款）。
-/

namespace CnLaw.Semantics.MentalHealth.Diagnosis
open CnLaw CnLaw.Organization

/-! ## 公共三值辅助恒等式（纯逻辑，非独立法律判断） -/

@[legal_auxiliary "三元事实否定律：仅已否定使否定成立"]
private theorem not_eq_established (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三元事实强 Kleene 析取恒等式"]
private theorem or_eq_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三元事实强 Kleene 合取否定恒等式"]
private theorem and_eq_negated (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三元条件义务：非 A 或 B 仅当 A 已否定或 B 已证成才成立"]
private theorem not_or_established (a b : FactStatus) :
    a.not.or b = .established ↔ a = .negated ∨ b = .established := by
  rw [or_eq_established, not_eq_established]

@[legal_auxiliary "布尔真值编码：ofBool 仅在 true 时成立"]
private theorem ofBool_eq_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-! ## 第25条：开展精神障碍诊断、治疗活动的条件 -/

@[legal_source] def art25p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 25, "1"⟩
  quotation := "开展精神障碍诊断、治疗活动，应当具备下列条件，并依照医疗机构的管理规定办理有关手续：\n（一）有与从事的精神障碍诊断、治疗相适应的精神科执业医师、护士；\n（二）有满足开展精神障碍诊断、治疗需要的设施和设备；\n（三）有完善的精神障碍诊断、治疗管理制度和质量监控制度。"

@[legal_source] def art25p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 25, "2"⟩
  quotation := "从事精神障碍诊断、治疗的专科医疗机构还应当配备从事心理治疗的人员。"

/-- 机构条件按原文逐项核定；管理制度与质量监控分列核实，专科机构另核心理治疗人员。 -/
@[legal_model] structure InstitutionConditions where
  /-- 有与从事的精神障碍诊断、治疗相适应的精神科执业医师、护士。 -/
  qualifiedStaff : FactStatus
  /-- 有满足开展精神障碍诊断、治疗需要的设施和设备。 -/
  facilities : FactStatus
  /-- 有完善的精神障碍诊断、治疗管理制度。 -/
  management : FactStatus
  /-- 有完善的质量监控制度。 -/
  qualityControl : FactStatus
  /-- 依照医疗机构的管理规定办理有关手续。 -/
  formalities : FactStatus
  /-- 属于从事精神障碍诊断、治疗的专科医疗机构。 -/
  specialized : FactStatus
  /-- 已配备从事心理治疗的人员（仅专科机构为必要条件）。 -/
  psychotherapists : FactStatus
  deriving DecidableEq, Repr

/-- 非专科机构不因缺少心理治疗人员而否定条件；专科机构则必须配备。 -/
@[legal_model] def conditionsMet (c : InstitutionConditions) : FactStatus :=
  .all [c.qualifiedStaff, c.facilities, c.management, c.qualityControl, c.formalities,
    c.specialized.not.or c.psychotherapists]

@[legal_model] def conditionsRule : LegalModel (InstitutionConditions → FactStatus) :=
  ⟨{ source := art25p1
     methods := [.literal, .systematic]
     supporting := [⟨art25p2, .relatedProvision, "同条第二款：仅专科医疗机构追加心理治疗人员要件。"⟩]
     conclusion := "开展诊断治疗活动须同时具备人员、设施设备、管理与质量监控制度及机构手续；专科医疗机构另须配备心理治疗人员。"
     scopeNote := "仅核第25条准入条件，不判断人员设施是否达到相适应程度；不以此直接推断第28、29条接诊义务的归属。"
     assumptions := ["管理制度与质量监控分列核实；机构是否属于专科医疗机构由外部事实核定。"]
     externalFacts := ["精神科执业医师与护士的资质配比、设施设备、制度文件、机构管理手续、机构类别及心理治疗人员配备。"] },
   conditionsMet⟩

/-- 四项条件并列；专科机构缺心理治疗人员即不满足，非专科机构缺少该人员不影响。 -/
theorem conditionsMet_iff (c : InstitutionConditions) :
    conditionsRule.expected c = .established ↔
      c.qualifiedStaff = .established ∧ c.facilities = .established ∧
      c.management = .established ∧ c.qualityControl = .established ∧
      c.formalities = .established ∧
      (c.specialized = .negated ∨ c.psychotherapists = .established) := by
  simp [conditionsRule, conditionsMet, FactStatus.all_eq_established_iff, not_or_established]

/-- 合成对照：专科机构缺心理治疗人员不满足条件，非专科机构不因此受阻。 -/
theorem conditions_specialized_boundary :
    conditionsMet ⟨.established, .established, .established, .established, .established,
      .established, .negated⟩ = .negated ∧
    conditionsMet ⟨.established, .established, .established, .established, .established,
      .negated, .negated⟩ = .established ∧
    conditionsMet ⟨.established, .established, .established, .established, .established,
      .undetermined, .negated⟩ = .undetermined := by decide

/-! ## 第27条：诊断依据与禁止违背本人意志的医学检查 -/

@[legal_source] def art27p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 27, "2"⟩
  quotation := "除法律另有规定外，不得违背本人意志进行确定其是否患有精神障碍的医学检查。"

/-- 违背本人意志且无法律另有规定的授权时，本款禁止的检查成立。 -/
@[legal_model] def compulsoryExamBan (againstWill authorizedByLaw : FactStatus) : FactStatus :=
  againstWill.and authorizedByLaw.not

@[legal_model] def examBanRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art27p2
     methods := [.literal]
     conclusion := "违背本人意志进行确定是否患精神障碍的医学检查，除法律另有规定外即属禁止。"
     scopeNote := "仅核第27条第2款的禁止；不判断何种法律构成‘法律另有规定’，不涵盖一般体检或紧急救治检查。"
     externalFacts := ["是否违背本人意志、是否存在法律另有规定的授权。"] },
   compulsoryExamBan⟩

/-- 两要件同时具备才落入禁止；授权未核定时保留未定。 -/
theorem compulsoryExamBan_iff (w a : FactStatus) :
    examBanRule.expected w a = .established ↔ w = .established ∧ a = .negated := by
  simp [examBanRule, compulsoryExamBan, FactStatus.and_eq_established_iff, not_eq_established]

/-! ## 第28条：送诊途径与不得拒绝诊断 -/

@[legal_source] def art28p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 28, "1"⟩
  quotation := "除个人自行到医疗机构进行精神障碍诊断外，疑似精神障碍患者的近亲属可以将其送往医疗机构进行精神障碍诊断。对查找不到近亲属的流浪乞讨疑似精神障碍患者，由当地民政等有关部门按照职责分工，帮助送往医疗机构进行精神障碍诊断。"

@[legal_source] def art28p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 28, "2"⟩
  quotation := "疑似精神障碍患者发生伤害自身、危害他人安全的行为，或者有伤害自身、危害他人安全的危险的，其近亲属、所在单位、当地公安机关应当立即采取措施予以制止，并将其送往医疗机构进行精神障碍诊断。"

@[legal_source] def art28p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 28, "3"⟩
  quotation := "医疗机构接到送诊的疑似精神障碍患者，不得拒绝为其作出诊断。"

/-- 送诊途径事实。第2款须同时具备伤害自身或危害他人安全（行为或危险）、立即制止与送往三项。 -/
@[legal_model] structure Referral where
  /-- 个人自行到医疗机构进行诊断。 -/
  selfVisit : FactStatus
  /-- 疑似精神障碍患者的近亲属将其送往。 -/
  relativeSend : FactStatus
  /-- 查找不到近亲属的流浪乞讨人员由当地民政等有关部门按职责分工帮助送往。 -/
  vagrantHelp : FactStatus
  /-- 发生伤害自身、危害他人安全的行为，或者有相应危险。 -/
  harmOrDanger : FactStatus
  /-- 近亲属、所在单位、当地公安机关已立即采取措施予以制止。 -/
  stoppedImmediately : FactStatus
  /-- 近亲属、所在单位、当地公安机关已将其送往医疗机构。 -/
  sentByAuthorities : FactStatus
  deriving DecidableEq, Repr

/-- 第28条第1款的非强制送诊途径，三选一即可。 -/
@[legal_model] def voluntaryReferral (r : Referral) : FactStatus :=
  r.selfVisit.or (r.relativeSend.or r.vagrantHelp)

/-- 第28条第2款的制止送诊，三项均须核实。 -/
@[legal_model] def emergencyReferral (r : Referral) : FactStatus :=
  .all [r.harmOrDanger, r.stoppedImmediately, r.sentByAuthorities]

@[legal_model] def voluntaryRule : LegalModel (Referral → FactStatus) :=
  ⟨{ source := art28p1
     methods := [.literal]
     conclusion := "除自行就诊外，近亲属可以送诊；查找不到近亲属的流浪乞讨人员由民政等部门帮助送诊。"
     scopeNote := "仅识别第28条第1款途径；不判断‘查找不到近亲属’或部门职责分工，也不由此推出强制留院。"
     externalFacts := ["就诊或送诊主体、近亲属查找情况与部门职责分工事实。"] },
   voluntaryReferral⟩

@[legal_model] def emergencyRule : LegalModel (Referral → FactStatus) :=
  ⟨{ source := art28p2
     methods := [.literal]
     conclusion := "发生伤害自身、危害他人安全的行为或有相应危险时，近亲属、所在单位、当地公安机关应当立即制止并送往诊断。"
     scopeNote := "仅核第2款三项要件；三类主体任一实施均落入本款，不判断危险程度或行为紧迫性。"
     externalFacts := ["伤害自身或危害他人安全的行为/危险、制止措施及送诊主体事实。"] },
   emergencyReferral⟩

/-- 第1款三种途径任一成立即属自愿送诊；不因 harmless 事实未核定而受阻。 -/
theorem voluntaryReferral_iff (r : Referral) :
    voluntaryRule.expected r = .established ↔
      r.selfVisit = .established ∨ r.relativeSend = .established ∨
        r.vagrantHelp = .established := by
  simp [voluntaryRule, voluntaryReferral, or_eq_established]

/-- 第2款三项缺一不可。 -/
theorem emergencyReferral_iff (r : Referral) :
    emergencyRule.expected r = .established ↔
      r.harmOrDanger = .established ∧ r.stoppedImmediately = .established ∧
        r.sentByAuthorities = .established := by
  simp [emergencyRule, emergencyReferral, FactStatus.all_eq_established_iff]

/-- 接诊机构事实：已接到送诊患者，以及是否拒绝作出诊断。 -/
@[legal_model] structure Reception where
  received : FactStatus
  refusedDiagnosis : FactStatus
  deriving DecidableEq, Repr

/-- 接到送诊患者而拒绝诊断即落入第28条第3款的禁止。 -/
@[legal_model] def refusalViolation (k : Reception) : FactStatus :=
  k.received.and k.refusedDiagnosis

@[legal_model] def refusalRule : LegalModel (Reception → FactStatus) :=
  ⟨{ source := art28p3
     methods := [.literal]
     conclusion := "医疗机构接到送诊的疑似精神障碍患者后，拒绝为其作出诊断即违反第3款；送诊不限于第1款，接诊机构资质在本款未作限定。"
     scopeNote := "仅核不得拒绝诊断；未检验诊断是否实际及时正确，也不在此解决与第25条准入条件的衔接。"
     assumptions := ["‘拒绝作出诊断’是积极拒绝行为，与未及时出具结论分别记录。"]
     externalFacts := ["接诊事实、拒绝诊断的事实与形式。"] },
   refusalViolation⟩

theorem refusalViolation_iff (k : Reception) :
    refusalRule.expected k = .established ↔
      k.received = .established ∧ k.refusedDiagnosis = .established := by
  simp [refusalRule, refusalViolation, FactStatus.and_eq_established_iff]

/-! ## 第29条：精神科执业医师诊断与第28条第2款送诊者的留院指派义务 -/

@[legal_source] def art29p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 29, "1"⟩
  quotation := "精神障碍的诊断应当由精神科执业医师作出。"

@[legal_source] def art29p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 29, "2"⟩
  quotation := "医疗机构接到依照本法第二十八条第二款规定送诊的疑似精神障碍患者，应当将其留院，立即指派精神科执业医师进行诊断，并及时出具诊断结论。"

/-- 已作出诊断及作出者是否为精神科执业医师分别核定。 -/
@[legal_model] structure Diagnosis where
  conducted : FactStatus
  byPsychiatrist : FactStatus
  conclusionIssued : FactStatus
  deriving DecidableEq, Repr

/-- 已作出诊断但非精神科执业医师作出，即违反第29条第1款。 -/
@[legal_model] def unqualifiedDiagnosis (d : Diagnosis) : FactStatus :=
  d.conducted.and d.byPsychiatrist.not

@[legal_model] def psychiatristRule : LegalModel (Diagnosis → FactStatus) :=
  ⟨{ source := art29p1
     methods := [.literal]
     conclusion := "精神障碍诊断应由精神科执业医师作出；非精神科执业医师作出即与本款不符。"
     scopeNote := "仅核诊断主体资格；不判断具体医师注册范围，也不以本条替代第25条机构条件。"
     externalFacts := ["是否实际作出诊断、作出者是否为精神科执业医师。"] },
   unqualifiedDiagnosis⟩

theorem unqualifiedDiagnosis_iff (d : Diagnosis) :
    psychiatristRule.expected d = .established ↔
      d.conducted = .established ∧ d.byPsychiatrist = .negated := by
  simp [psychiatristRule, unqualifiedDiagnosis, FactStatus.and_eq_established_iff, not_eq_established]

/-- 第28条第2款送诊的完整接诊案件：机构条件、接诊与三项履行动作分别记录。 -/
@[legal_model] structure AdmissionCase where
  referral : Referral
  conditions : InstitutionConditions
  /-- 医疗机构已接到送诊患者。 -/
  received : FactStatus
  /-- 已将患者留院。 -/
  retained : FactStatus
  /-- 已立即指派精神科执业医师进行诊断。 -/
  assignedPsychiatrist : FactStatus
  /-- 已及时出具诊断结论。 -/
  concluded : FactStatus
  /-- 已取得具备第25条条件的其他机构精神科执业医师支持（会诊或派驻）。 -/
  superiorSupport : FactStatus
  deriving DecidableEq, Repr

/-- 第29条第2款义务的触发：依第28条第2款送诊且机构已接到。 -/
@[legal_model] def para2Trigger (c : AdmissionCase) : FactStatus :=
  (emergencyReferral c.referral).and c.received

/-- 第29条第2款全部履行动作：留院、立即指派、及时出结论。 -/
@[legal_model] def para2Compliant (c : AdmissionCase) : FactStatus :=
  .all [para2Trigger c, c.retained, c.assignedPsychiatrist, c.concluded]

@[legal_model] def retentionRule : LegalModel (AdmissionCase → FactStatus) :=
  ⟨{ source := art29p2
     methods := [.literal]
     conclusion := "接到依第28条第2款送诊的疑似患者，医疗机构应当留院、立即指派精神科执业医师诊断并及时出具结论，三项分别核实。"
     scopeNote := "仅按原文文义判断第29条第2款义务是否履行；不自动解决与第25条准入条件的衔接，也不判断机构是否具备条件。"
     assumptions := ["送诊是否属于第28条第2款由 emergencyReferral 外部核定；接诊机构身份由外部核定。"]
     externalFacts := ["送诊依据、接诊事实、留院、指派精神科执业医师及出具结论的事实与时间。"] },
   para2Compliant⟩

/-- 第2款三项履行动作缺一不可。 -/
theorem para2Compliant_iff (c : AdmissionCase) :
    retentionRule.expected c = .established ↔
      para2Trigger c = .established ∧ c.retained = .established ∧
        c.assignedPsychiatrist = .established ∧ c.concluded = .established := by
  simp [retentionRule, para2Compliant, FactStatus.all_eq_established_iff]

/-- 第25条条件不具备而第28条第2款送诊已到达的衔接状态；仅标记两项要求同时成立。 -/
@[legal_model] def capabilityConflict (c : AdmissionCase) : FactStatus :=
  (para2Trigger c).and (conditionsMet c.conditions).not

@[legal_model] def conflictRule : LegalModel (AdmissionCase → FactStatus) :=
  ⟨{ source := art29p2
     methods := [.literal, .systematic]
     supporting := [⟨art25p1, .relatedProvision, "开展诊断治疗活动须具备人员、设施设备、制度等条件。"⟩,
       ⟨art28p3, .relatedProvision, "医疗机构接到送诊患者不得拒绝作出诊断。"⟩]
     conclusion := "第29条第2款对依第28条第2款送诊者课以留院、立即指派与及时出结论义务；第25条同时要求开展诊断治疗须具备准入条件。两项要求的适用条件可在同一接诊案件上同时成立。"
     scopeNote := "仅证明两项法定要求的适用条件可同时成立并产生义务与准入条件的张力；不认定立法瑕疵，不将任何候选解释定为现行法结论，待法学复核。"
     externalFacts := ["机构是否具备第25条各项条件、是否接到依第28条第2款送诊患者。"] },
   capabilityConflict⟩

theorem capabilityConflict_iff (c : AdmissionCase) :
    conflictRule.expected c = .established ↔
      para2Trigger c = .established ∧ conditionsMet c.conditions = .negated := by
  simp [conflictRule, capabilityConflict, FactStatus.and_eq_established_iff, not_eq_established]

/-- 交付全部履行动作不消除资质衔接状态：资质缺口与义务触发仍同时成立。 -/
theorem conflict_duties_coexist (c : AdmissionCase)
    (h : capabilityConflict c = .established) :
    para2Trigger c = .established ∧ conditionsMet c.conditions = .negated ∧
      retentionRule.expected ({ c with retained := .established, assignedPsychiatrist := .established, concluded := .established }) = .established := by
  obtain ⟨ht, hc⟩ := (capabilityConflict_iff c).mp h
  exact ⟨ht, hc, (para2Compliant_iff _).mpr ⟨ht, rfl, rfl, rfl⟩⟩

/-- 争议适用域：不具备第25条条件而接到第28条第2款送诊的接诊案件。 -/
@[legal_model] def conflictDomain (c : AdmissionCase) : Prop :=
  capabilityConflict c = .established

/-- 候选读法一（转诊优先）：只有具备第25条条件时才成立本地留院指派义务。 -/
@[legal_model] def localDutyTransfer (c : AdmissionCase) : FactStatus :=
  (para2Trigger c).and (conditionsMet c.conditions)

/-- 候选读法二（就地诊断）：第29条第2款文义不因第25条条件欠缺而免除本地义务。 -/
@[legal_model] def localDutyOnSite (c : AdmissionCase) : FactStatus :=
  para2Trigger c

/-- 候选读法三（上级会诊）：保留留院义务，但本地诊断义务以取得符合第25条条件的医师支持为条件。 -/
@[legal_model] def localDutyConsult (c : AdmissionCase) : FactStatus :=
  (para2Trigger c).and ((conditionsMet c.conditions).or c.superiorSupport)

/-- 候选读法仅为研究性对照，三种均标为未核验，不得作为现行法结论。 -/
@[legal_model] def transferCandidate : Interpretation.Candidate AdmissionCase :=
  { id := "mh-diagnosis-25-29-transfer-first"
    provisionId := "cn_04_059:29"
    methods := [.literal, .systematic]
    basis :=
      { kind := .doctrinalOpinion
        sourceTitle := "候选解释（转诊优先）：先转诊至符合第25条条件的医疗机构"
        scopeNote := "未见有权解释或配套规范确认；仅用于形式化比较，非现行法结论，待法学复核。" }
    status := .unverified
    applies := conflictDomain
    holds := fun c => localDutyTransfer c = .established }

@[legal_model] def onSiteCandidate : Interpretation.Candidate AdmissionCase :=
  { id := "mh-diagnosis-25-29-on-site"
    provisionId := "cn_04_059:29"
    methods := [.literal]
    basis :=
      { kind := .doctrinalOpinion
        sourceTitle := "候选解释（就地诊断）：第29条第2款文义直接课予本地留院指派义务"
        scopeNote := "未见有权解释确认其可不受第25条准入限制；仅用于形式化比较，非现行法结论，待法学复核。" }
    status := .unverified
    applies := conflictDomain
    holds := fun c => localDutyOnSite c = .established }

@[legal_model] def consultationCandidate : Interpretation.Candidate AdmissionCase :=
  { id := "mh-diagnosis-25-29-upper-consultation"
    provisionId := "cn_04_059:29"
    methods := [.literal, .systematic]
    basis :=
      { kind := .doctrinalOpinion
        sourceTitle := "候选解释（上级会诊）：留院并请求符合第25条条件的上级医师支持"
        scopeNote := "未见有权解释确认；仅用于形式化比较，非现行法结论，待法学复核。" }
    status := .unverified
    applies := conflictDomain
    holds := fun c => localDutyConsult c = .established }

@[legal_model] def admissionCandidates : List (Interpretation.Candidate AdmissionCase) :=
  [transferCandidate, onSiteCandidate, consultationCandidate]

/-- 候选集合并列的绑定说明；自身不是现行规则，不进入可接受规则集。 -/
@[legal_model] def interpretationBinding :
    LegalModel (AdmissionCase → List (Interpretation.Candidate AdmissionCase)) :=
  ⟨{ source := art29p2
     methods := [.literal, .systematic]
     supporting := [⟨art25p1, .relatedProvision, "准入条件可否限制第29条接诊义务存在多种未定读法。"⟩,
       ⟨art28p3, .relatedProvision, "不得拒绝诊断的明文未限定机构资质。"⟩]
     conclusion := "三种候选读法对同一无资质机构接诊案件给出不同本地义务结论；均未经有权规范确认，不择一作为现行法结论。"
     scopeNote := "仅登记候选解释及分歧，不构成法学定性；不得据此认定立法瑕疵。"
     assumptions := ["superiorSupport 是外部事实，仅作为上级会诊读法的条件输入，非现行法明文要求。"]
     externalFacts := ["机构是否具备第25条条件、是否接到第28条第2款送诊、是否取得符合第25条条件的医师支持。"] },
   fun _ => admissionCandidates⟩

/-- 同一无资质接诊案件上，转诊优先读法与就地诊断读法结论相反。 -/
theorem transfer_onSite_disagreement :
    Interpretation.DisagreeOn conflictDomain transferCandidate.holds onSiteCandidate.holds := by
  refine ⟨⟨⟨.negated, .negated, .negated, .established, .established, .established⟩,
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated⟩,
      .established, .negated, .negated, .negated, .negated⟩, ?_, ?_⟩
  · unfold conflictDomain capabilityConflict para2Trigger emergencyReferral conditionsMet
    decide
  · refine Or.inr ⟨?_, ?_⟩
    · unfold onSiteCandidate localDutyOnSite para2Trigger emergencyReferral
      decide
    · unfold transferCandidate localDutyTransfer conditionsMet para2Trigger emergencyReferral
      decide

/-- 同一案件上，就地诊断读法与上级会诊读法结论相反（未取得上级支持时）。 -/
theorem onSite_consultation_disagreement :
    Interpretation.DisagreeOn conflictDomain onSiteCandidate.holds consultationCandidate.holds := by
  refine ⟨⟨⟨.negated, .negated, .negated, .established, .established, .established⟩,
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated⟩,
      .established, .negated, .negated, .negated, .negated⟩, ?_, ?_⟩
  · unfold conflictDomain capabilityConflict para2Trigger emergencyReferral conditionsMet
    decide
  · refine Or.inl ⟨?_, ?_⟩
    · unfold onSiteCandidate localDutyOnSite para2Trigger emergencyReferral
      decide
    · unfold consultationCandidate localDutyConsult conditionsMet para2Trigger emergencyReferral
      decide

/-- 三种候选读法均为未核验，均不进入现行可接受规则集。 -/
theorem admissionCandidates_not_current :
    ∀ cand ∈ admissionCandidates, cand.isCurrent = false := by
  intro cand hmem
  simp [admissionCandidates] at hmem
  rcases hmem with rfl | rfl | rfl <;> rfl

/-- 无核实读法进入现行规则集时，争议问题不存在现行规则下的确定结论。 -/
theorem conflict_unresolved_in_current_rules (c : AdmissionCase)
    (_h : capabilityConflict c = .established) :
    ¬ Interpretation.ConclusionAt admissionCandidates 0 c
        (para2Trigger c = .established) := by
  intro hconcl
  obtain ⟨cand, hmem, helig⟩ := hconcl.1
  have hnc : cand.isCurrent = false := admissionCandidates_not_current cand hmem
  simp [Interpretation.Candidate.eligibleAt, hnc] at helig

/-! ## 第30条：住院自愿原则与第2款两类情形 -/

@[legal_source] def art30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 30, "1"⟩
  quotation := "精神障碍的住院治疗实行自愿原则。"

@[legal_source] def art30p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 30, "2"⟩
  quotation := "诊断结论、病情评估表明，就诊者为严重精神障碍患者并有下列情形之一的，应当对其实施住院治疗：\n（一）已经发生伤害自身的行为，或者有伤害自身的危险的；\n（二）已经发生危害他人安全的行为，或者有危害他人安全的危险的。"

/-- 第30条第2款的两类情形与严重精神障碍分别核定。 -/
@[legal_model] structure HospitalizationGrounds where
  /-- 诊断结论、病情评估表明为严重精神障碍患者。 -/
  serious : FactStatus
  /-- 已经发生伤害自身的行为。 -/
  selfHarmConduct : FactStatus
  /-- 有伤害自身的危险。 -/
  selfHarmDanger : FactStatus
  /-- 已经发生危害他人安全的行为。 -/
  harmOthersConduct : FactStatus
  /-- 有危害他人安全的危险。 -/
  harmOthersDanger : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def selfHarmItem (g : HospitalizationGrounds) : FactStatus :=
  g.selfHarmConduct.or g.selfHarmDanger

@[legal_model] def harmOthersItem (g : HospitalizationGrounds) : FactStatus :=
  g.harmOthersConduct.or g.harmOthersDanger

/-- 严重精神障碍且有第2款第1项或第2项情形之一，即具备第30条第2款住院依据。 -/
@[legal_model] def groundsPara2 (g : HospitalizationGrounds) : FactStatus :=
  g.serious.and ((selfHarmItem g).or (harmOthersItem g))

@[legal_model] def groundsRule : LegalModel (HospitalizationGrounds → FactStatus) :=
  ⟨{ source := art30p2
     methods := [.literal]
     conclusion := "严重精神障碍加两类情形之一（行为或危险择一）构成第2款住院依据。"
     scopeNote := "仅判断第30条第2款的住院依据是否存在；不判断实际住院是否已具备第31条同意或第35条处理，也不评价危险程度。"
     externalFacts := ["诊断结论与病情评估、严重精神障碍认定、伤害自身或危害他人安全的行为或危险。"] },
   groundsPara2⟩

/-- 两类情形按行为或危险择一，严重精神障碍为共同前提。 -/
theorem groundsPara2_iff (g : HospitalizationGrounds) :
    groundsRule.expected g = .established ↔ g.serious = .established ∧
      ((g.selfHarmConduct = .established ∨ g.selfHarmDanger = .established) ∨
       (g.harmOthersConduct = .established ∨ g.harmOthersDanger = .established)) := by
  simp [groundsRule, groundsPara2, selfHarmItem, harmOthersItem,
    FactStatus.and_eq_established_iff, or_eq_established]

/-- 住院依据：自愿，或具备第30条第2款情形。第31条监护人同意另查。 -/
@[legal_model] def permissibleAdmission (g : HospitalizationGrounds)
    (voluntary : FactStatus) : FactStatus :=
  voluntary.or (groundsPara2 g)

@[legal_model] def admissionRule : LegalModel (HospitalizationGrounds → FactStatus → FactStatus) :=
  ⟨{ source := art30p1
     methods := [.literal, .systematic]
     supporting := [⟨art30p2, .relatedProvision, "第30条第2款列举非自愿住院的两类情形。"⟩]
     conclusion := "住院治疗以自愿为原则；第2款严重精神障碍加两类情形之一构成非自愿住院依据。"
     scopeNote := "仅判断第30条意义下的住院依据；第31条监护人同意及第32条以下程序另行核对，本模型不直接授权实施住院。"
     externalFacts := ["本人自愿意愿、严重精神障碍诊断评估、两类行为或危险事实。"] },
   permissibleAdmission⟩

theorem permissibleAdmission_iff (g : HospitalizationGrounds) (v : FactStatus) :
    admissionRule.expected g v = .established ↔
      v = .established ∨ groundsPara2 g = .established := by
  simp [admissionRule, permissibleAdmission, or_eq_established]

/-! ## 第31条：第30条第2款第1项的监护人同意门槛与居家看护 -/

@[legal_source] def art31 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 31, "1"⟩
  quotation := "精神障碍患者有本法第三十条第二款第一项情形的，经其监护人同意，医疗机构应当对患者实施住院治疗；监护人不同意的，医疗机构不得对患者实施住院治疗。监护人应当对在家居住的患者做好看护管理。"

/-- 第30条第2款第1项基础：严重精神障碍且有伤害自身行为或危险。 -/
@[legal_model] def item1Basis (g : HospitalizationGrounds) : FactStatus :=
  g.serious.and (selfHarmItem g)

/-- 监护人同意时应当住院。 -/
@[legal_model] def item1Hospitalization (g : HospitalizationGrounds)
    (guardianConsent : FactStatus) : FactStatus :=
  (item1Basis g).and guardianConsent

/-- 监护人不同意时不得住院。 -/
@[legal_model] def item1Prohibition (g : HospitalizationGrounds)
    (guardianConsent : FactStatus) : FactStatus :=
  (item1Basis g).and guardianConsent.not

@[legal_model] def guardianConsentRule :
    LegalModel (HospitalizationGrounds → FactStatus → FactStatus) :=
  ⟨{ source := art31
     methods := [.literal]
     conclusion := "第30条第2款第1项情形下，经监护人同意医疗机构应当实施住院治疗。"
     scopeNote := "仅核第1项情形的监护人同意门槛；不核第2项的第35条同意及公安协助，不判断监护资格。"
     externalFacts := ["第1项基础事实、监护人身份与同意。"] },
   item1Hospitalization⟩

@[legal_model] def guardianRefusalRule :
    LegalModel (HospitalizationGrounds → FactStatus → FactStatus) :=
  ⟨{ source := art31
     methods := [.literal]
     conclusion := "第30条第2款第1项情形下，监护人不同意的，医疗机构不得实施住院治疗。"
     scopeNote := "仅核第1项情形下监护人不同意的不得住院；不推断其他情形或紧急措施的合法性。"
     externalFacts := ["第1项基础事实、监护人身份与不同意。"] },
   item1Prohibition⟩

theorem item1Hospitalization_iff (g : HospitalizationGrounds) (c : FactStatus) :
    guardianConsentRule.expected g c = .established ↔
      g.serious = .established ∧
        (g.selfHarmConduct = .established ∨ g.selfHarmDanger = .established) ∧
        c = .established := by
  simp [guardianConsentRule, item1Hospitalization, item1Basis, selfHarmItem,
    FactStatus.and_eq_established_iff, or_eq_established, and_assoc]

theorem item1Prohibition_iff (g : HospitalizationGrounds) (c : FactStatus) :
    guardianRefusalRule.expected g c = .established ↔
      g.serious = .established ∧
        (g.selfHarmConduct = .established ∨ g.selfHarmDanger = .established) ∧
        c = .negated := by
  simp [guardianRefusalRule, item1Prohibition, item1Basis, selfHarmItem,
    FactStatus.and_eq_established_iff, or_eq_established, not_eq_established, and_assoc]

/-- 居家患者的看护管理事实。 -/
@[legal_model] structure HomeCare where
  atHome : FactStatus
  guardianProvidesCare : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def homeCareBreach (h : HomeCare) : FactStatus :=
  h.atHome.and h.guardianProvidesCare.not

@[legal_model] def homeCareRule : LegalModel (HomeCare → FactStatus) :=
  ⟨{ source := art31
     methods := [.literal]
     conclusion := "对在家居住的患者，监护人应当做好看护管理；在家居住而未尽看护即与本款不符。"
     scopeNote := "仅核居家看护管理义务的触发与履行；不判断看护是否达到合理程度，也不将居家等同于监护人拒绝住院。"
     externalFacts := ["是否在家居住、监护人是否实际看护管理。"] },
   homeCareBreach⟩

theorem homeCareBreach_iff (h : HomeCare) :
    homeCareRule.expected h = .established ↔
      h.atHome = .established ∧ h.guardianProvidesCare = .negated := by
  simp [homeCareRule, homeCareBreach, FactStatus.and_eq_established_iff, not_eq_established]

/-! ## 第32条：再次诊断的提出、期限、人员与鉴定 -/

@[legal_source] def art32p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 32, "1"⟩
  quotation := "精神障碍患者有本法第三十条第二款第二项情形，患者或者其监护人对需要住院治疗的诊断结论有异议，不同意对患者实施住院治疗的，可以要求再次诊断和鉴定。"

@[legal_source] def art32p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 32, "2"⟩
  quotation := "依照前款规定要求再次诊断的，应当自收到诊断结论之日起三日内向原医疗机构或者其他具有合法资质的医疗机构提出。承担再次诊断的医疗机构应当在接到再次诊断要求后指派二名初次诊断医师以外的精神科执业医师进行再次诊断，并及时出具再次诊断结论。承担再次诊断的执业医师应当到收治患者的医疗机构面见、询问患者，该医疗机构应当予以配合。"

@[legal_source] def art32p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 32, "3"⟩
  quotation := "对再次诊断结论有异议的，可以自主委托依法取得执业资质的鉴定机构进行精神障碍医学鉴定；医疗机构应当公示经公告的鉴定机构名单和联系方式。接受委托的鉴定机构应当指定本机构具有该鉴定事项执业资格的二名以上鉴定人共同进行鉴定，并及时出具鉴定报告。"

/-- 再次诊断请求权与提出期限。daysElapsed 为自收到诊断结论之日起已经过日数（起算由外部核定）。 -/
@[legal_model] structure RediagnosisRequest where
  /-- 有第30条第2款第2项情形。 -/
  item2Situation : FactStatus
  /-- 患者或监护人对需要住院治疗的诊断结论有异议，不同意实施住院治疗。 -/
  objection : FactStatus
  /-- 已要求再次诊断。 -/
  requested : FactStatus
  /-- 自收到诊断结论之日起已经过的日数，起算方法由外部核定。 -/
  daysElapsed : Nat
  /-- 向原医疗机构或者其他具有合法资质的医疗机构提出。 -/
  toQualifiedInstitution : FactStatus
  deriving DecidableEq, Repr

/-- 第32条第1款的再次诊断请求权触发；是否已经提出要求不影响请求权本身的成立。 -/
@[legal_model] def rediagnosisTrigger (r : RediagnosisRequest) : FactStatus :=
  .all [r.item2Situation, r.objection]

/-- 三日期限按已过日数比较，三日含本数；不自行推定起算日。 -/
@[legal_model] def rediagnosisWithinDays (n : Nat) : FactStatus :=
  FactStatus.ofBool (decide (n ≤ 3))

/-- 第32条第2款第一句：在请求权基础上，已经提出、三日内、向合格机构提出三者齐备。 -/
@[legal_model] def rediagnosisRequestOk (r : RediagnosisRequest) : FactStatus :=
  .all [rediagnosisTrigger r, r.requested, rediagnosisWithinDays r.daysElapsed, r.toQualifiedInstitution]

@[legal_model] def rediagnosisRightRule : LegalModel (RediagnosisRequest → FactStatus) :=
  ⟨{ source := art32p1
     methods := [.literal]
     conclusion := "第30条第2款第2项情形下，患者或监护人有异议并不同意住院时，可以要求再次诊断和鉴定；请求权本身不以已经提出请求为前提。"
     scopeNote := "仅核再次诊断请求权的触发；是否已经提出要求、三日期限与受理机构在第二款程序中核对，不判断异议是否合理，也不将‘可以要求’当作自动启动鉴定的义务。"
     externalFacts := ["第2项情形、异议与不同意住院的事实；是否提出请求另于第二款程序中核定。"] },
   rediagnosisTrigger⟩

@[legal_model] def rediagnosisTimingRule : LegalModel (RediagnosisRequest → FactStatus) :=
  ⟨{ source := art32p2
     methods := [.literal]
     conclusion := "再次诊断要求应自收到诊断结论之日起三日内向原医疗机构或其他具有合法资质的医疗机构提出。"
     scopeNote := "仅核三日内的提出路径；起算日与期间计算规则由外部核定，模型只比较外部给定的已过日数是否不超过三日。"
     assumptions := ["daysElapsed 是外部核定的已过日数；三日含本数，不自行推定起算日或顺延规则。"]
     externalFacts := ["收到诊断结论之日、实际提出日以及受理机构是否属原机构或具有合法资质。"] },
   rediagnosisRequestOk⟩

theorem rediagnosisTrigger_iff (r : RediagnosisRequest) :
    rediagnosisRightRule.expected r = .established ↔
      r.item2Situation = .established ∧ r.objection = .established := by
  simp [rediagnosisRightRule, rediagnosisTrigger, FactStatus.all_eq_established_iff]

/-- 尚未行使请求权的患者或监护人仍享有第32条第1款的再次诊断请求权。 -/
theorem rediagnosis_right_before_request (r : RediagnosisRequest)
    (hitem : r.item2Situation = .established) (hobj : r.objection = .established)
    (_hreq : r.requested = .negated) :
    rediagnosisRightRule.expected r = .established := by
  simp [rediagnosisRightRule, rediagnosisTrigger, hitem, hobj,
    FactStatus.all_eq_established_iff]

theorem rediagnosisRequestOk_iff (r : RediagnosisRequest) :
    rediagnosisTimingRule.expected r = .established ↔
      r.item2Situation = .established ∧ r.objection = .established ∧
        r.requested = .established ∧ r.daysElapsed ≤ 3 ∧
        r.toQualifiedInstitution = .established := by
  simp [rediagnosisTimingRule, rediagnosisRequestOk, rediagnosisTrigger,
    rediagnosisWithinDays, FactStatus.all_eq_established_iff, ofBool_eq_established_iff, and_assoc]

/-- 三日期限端点：第三日含本数，第四日已逾期，同日提出未逾期。 -/
theorem rediagnosis_day_boundary :
    rediagnosisWithinDays 3 = .established ∧
    rediagnosisWithinDays 4 = .negated ∧
    rediagnosisWithinDays 0 = .established := by decide

/-- 再次诊断承担机构与医师的事实。assigned 为指派的精神科执业医师人数。 -/
@[legal_model] structure RediagnosisPanel where
  /-- 已接到再次诊断要求。 -/
  triggered : FactStatus
  /-- 指派的精神科执业医师人数。 -/
  assigned : Nat
  /-- 被指派者均为初次诊断医师以外。 -/
  outsideInitial : FactStatus
  /-- 执业医师已到收治患者的医疗机构面见、询问患者。 -/
  metPatient : FactStatus
  /-- 收治患者的医疗机构予以配合。 -/
  institutionCooperated : FactStatus
  /-- 已及时出具再次诊断结论。 -/
  conclusionIssued : FactStatus
  deriving DecidableEq, Repr

/-- 原文称“二名”，模型按不少于二名比较；是否排除多于二名待法学复核。 -/
@[legal_model] def rediagnosisPanelCount (n : Nat) : FactStatus :=
  FactStatus.ofBool (decide (2 ≤ n))

@[legal_model] def rediagnosisPanelOk (p : RediagnosisPanel) : FactStatus :=
  .all [p.triggered, rediagnosisPanelCount p.assigned, p.outsideInitial, p.metPatient,
    p.institutionCooperated, p.conclusionIssued]

@[legal_model] def rediagnosisPanelRule : LegalModel (RediagnosisPanel → FactStatus) :=
  ⟨{ source := art32p2
     methods := [.literal, .systematic]
     supporting := [⟨art32p1, .relatedProvision, "再次诊断要求以第1款请求权为基础。"⟩]
     conclusion := "接到要求后须指派二名初次诊断医师以外的精神科执业医师，面见询问并由收治机构配合，及时出具再次诊断结论。"
     scopeNote := "仅核第32条第2款的人员、面见、配合与出结论要件；不判断医师具体执业范围，也不替代鉴定程序。"
     assumptions := ["‘二名’按不少于二名检验；多于二名是否符合‘指派二名’待法学复核。"]
     externalFacts := ["接到要求、指派人数与初次诊断医师名单、面见询问及配合事实、出结论时间。"] },
   rediagnosisPanelOk⟩

theorem rediagnosisPanelOk_iff (p : RediagnosisPanel) :
    rediagnosisPanelRule.expected p = .established ↔
      p.triggered = .established ∧ 2 ≤ p.assigned ∧
        p.outsideInitial = .established ∧ p.metPatient = .established ∧
        p.institutionCooperated = .established ∧ p.conclusionIssued = .established := by
  simp [rediagnosisPanelRule, rediagnosisPanelOk, rediagnosisPanelCount,
    FactStatus.all_eq_established_iff, ofBool_eq_established_iff]

/-- 二名端点：二名满足，一名不足。 -/
theorem rediagnosisPanel_boundary :
    rediagnosisPanelCount 2 = .established ∧
    rediagnosisPanelCount 1 = .negated ∧
    rediagnosisPanelCount 3 = .established := by decide

/-- 鉴定指派的机构与鉴定人事实。 -/
@[legal_model] structure AppraisalPanel where
  /-- 自主委托依法取得执业资质的鉴定机构。 -/
  institutionEntrusted : FactStatus
  /-- 指定的鉴定人人数。 -/
  appraisers : Nat
  /-- 均具有该鉴定事项执业资格。 -/
  qualifiedForMatter : FactStatus
  /-- 指定的鉴定人属于接受委托的鉴定机构。 -/
  belongToEntrustedInstitution : FactStatus
  /-- 二名以上鉴定人共同进行鉴定。 -/
  jointAppraisal : FactStatus
  /-- 已及时出具鉴定报告。 -/
  reportIssued : FactStatus
  /-- 医疗机构已公示经公告的鉴定机构名单和联系方式。 -/
  listPublished : FactStatus
  deriving DecidableEq, Repr

/-- “二名以上鉴定人”含二名。 -/
@[legal_model] def appraisalCount (n : Nat) : FactStatus :=
  FactStatus.ofBool (decide (2 ≤ n))

@[legal_model] def appraisalPanelOk (a : AppraisalPanel) : FactStatus :=
  .all [a.institutionEntrusted, appraisalCount a.appraisers, a.qualifiedForMatter,
    a.belongToEntrustedInstitution, a.jointAppraisal, a.reportIssued, a.listPublished]

@[legal_model] def appraisalPanelRule : LegalModel (AppraisalPanel → FactStatus) :=
  ⟨{ source := art32p3
     methods := [.literal]
     conclusion := "对再次诊断结论有异议可自主委托有资质鉴定机构；机构须公示名单和联系方式；受委托机构指定本机构二名以上有该事项执业资格的鉴定人共同鉴定并及时出报告。"
     scopeNote := "仅核第32条第3款的委托、公示、人数与资格、鉴定人属于受托机构、共同鉴定与报告要件；不判断鉴定技术方法或报告实质正确性。"
     assumptions := ["鉴定人按不少于二名；鉴定人属于受托机构与共同鉴定分别作为独立外部事实核定，不能由人数与资格推出。"]
     externalFacts := ["委托事实、鉴定机构资质、公示情况、鉴定人人数及资格、鉴定人是否属于受托机构、是否共同鉴定、报告出具事实。"] },
   appraisalPanelOk⟩

theorem appraisalPanelOk_iff (a : AppraisalPanel) :
    appraisalPanelRule.expected a = .established ↔
      a.institutionEntrusted = .established ∧ 2 ≤ a.appraisers ∧
        a.qualifiedForMatter = .established ∧
        a.belongToEntrustedInstitution = .established ∧
        a.jointAppraisal = .established ∧ a.reportIssued = .established ∧
        a.listPublished = .established := by
  simp [appraisalPanelRule, appraisalPanelOk, appraisalCount,
    FactStatus.all_eq_established_iff, ofBool_eq_established_iff]

/-- 二名以上端点。 -/
theorem appraisalPanel_boundary :
    appraisalCount 2 = .established ∧
    appraisalCount 1 = .negated := by decide

/-- 人数与资格满足但缺少受托机构归属或共同鉴定事实时，第32条第3款要求不成立。 -/
theorem appraisalPanel_joint_and_belong_required :
    appraisalPanelOk
      ⟨.established, 2, .established, .established, .negated,
        .established, .established⟩ = .negated ∧
    appraisalPanelOk
      ⟨.established, 2, .established, .negated, .established,
        .established, .established⟩ = .negated := by decide

/-! ## 第33条：鉴定人面见询问、机构配合与回避 -/

@[legal_source] def art33p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 33, "1"⟩
  quotation := "鉴定人应当到收治精神障碍患者的医疗机构面见、询问患者，该医疗机构应当予以配合。"

@[legal_source] def art33p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 33, "2"⟩
  quotation := "鉴定人本人或者其近亲属与鉴定事项有利害关系，可能影响其独立、客观、公正进行鉴定的，应当回避。"

@[legal_model] structure AppraiserContact where
  metPatient : FactStatus
  institutionCooperated : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def appraiserContactOk (a : AppraiserContact) : FactStatus :=
  .all [a.metPatient, a.institutionCooperated]

@[legal_model] def appraiserContactRule : LegalModel (AppraiserContact → FactStatus) :=
  ⟨{ source := art33p1
     methods := [.literal]
     conclusion := "鉴定人应到收治机构面见、询问患者，收治机构应予配合，两面分别核实。"
     scopeNote := "仅核第33条第1款的面见询问与配合；不判断询问内容是否充分。"
     externalFacts := ["面见询问事实、收治机构配合事实。"] },
   appraiserContactOk⟩

theorem appraiserContactOk_iff (a : AppraiserContact) :
    appraiserContactRule.expected a = .established ↔
      a.metPatient = .established ∧ a.institutionCooperated = .established := by
  simp [appraiserContactRule, appraiserContactOk, FactStatus.all_eq_established_iff]

/-- 利害关系及可能影响独立、客观、公正均已含在 hasInterest 外部事实内。 -/
@[legal_model] structure Recusal where
  hasInterest : FactStatus
  recused : FactStatus
  deriving DecidableEq, Repr

/-- 有利害关系可能影响公正而未回避，即违反第33条第2款。 -/
@[legal_model] def recusalViolation (r : Recusal) : FactStatus :=
  r.hasInterest.and r.recused.not

@[legal_model] def recusalRule : LegalModel (Recusal → FactStatus) :=
  ⟨{ source := art33p2
     methods := [.literal]
     conclusion := "鉴定人本人或其近亲属与鉴定事项有利害关系且可能影响独立、客观、公正进行鉴定时应当回避。"
     scopeNote := "仅核回避义务的触发与履行；利害关系是否‘可能影响’公正及近亲属范围由外部核定。"
     externalFacts := ["利害关系与影响公正的可能性、是否回避。"] },
   recusalViolation⟩

theorem recusalViolation_iff (r : Recusal) :
    recusalRule.expected r = .established ↔
      r.hasInterest = .established ∧ r.recused = .negated := by
  simp [recusalRule, recusalViolation, FactStatus.and_eq_established_iff, not_eq_established]

/-! ## 第34条：鉴定行为规范与鉴定记录 -/

@[legal_source] def art34p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 34, "1"⟩
  quotation := "鉴定机构、鉴定人应当遵守有关法律、法规、规章的规定，尊重科学，恪守职业道德，按照精神障碍鉴定的实施程序、技术方法和操作规范，依法独立进行鉴定，出具客观、公正的鉴定报告。"

@[legal_source] def art34p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 34, "2"⟩
  quotation := "鉴定人应当对鉴定过程进行实时记录并签名。记录的内容应当真实、客观、准确、完整，记录的文本或者声像载体应当妥善保存。"

@[legal_model] structure AppraisalConduct where
  /-- 遵守法律法规规章、尊重科学、恪守职业道德，并按实施程序、技术方法和操作规范。 -/
  followsRules : FactStatus
  /-- 依法独立进行鉴定。 -/
  independent : FactStatus
  /-- 出具客观、公正的鉴定报告。 -/
  reportFair : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def appraisalConductOk (c : AppraisalConduct) : FactStatus :=
  .all [c.followsRules, c.independent, c.reportFair]

@[legal_model] def appraisalConductRule : LegalModel (AppraisalConduct → FactStatus) :=
  ⟨{ source := art34p1
     methods := [.literal]
     conclusion := "鉴定机构与鉴定人须遵守规范、依法独立鉴定并出具客观公正报告。"
     scopeNote := "仅核第34条第1款的原则性行为要求；技术方法是否合规以外部专业判断为准，不在此确定。"
     externalFacts := ["是否遵守实施程序、技术方法与操作规范，是否独立，报告是否客观公正。"] },
   appraisalConductOk⟩

theorem appraisalConductOk_iff (c : AppraisalConduct) :
    appraisalConductRule.expected c = .established ↔
      c.followsRules = .established ∧ c.independent = .established ∧
        c.reportFair = .established := by
  simp [appraisalConductRule, appraisalConductOk, FactStatus.all_eq_established_iff]

@[legal_model] structure AppraisalRecord where
  /-- 对鉴定过程进行实时记录。 -/
  realtimeRecord : FactStatus
  /-- 鉴定人签名。 -/
  signed : FactStatus
  /-- 记录内容真实。 -/
  truthful : FactStatus
  /-- 记录内容客观。 -/
  objective : FactStatus
  /-- 记录内容准确。 -/
  accurate : FactStatus
  /-- 记录内容完整。 -/
  contentComplete : FactStatus
  /-- 记录文本或者声像载体妥善保存。 -/
  preserved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def appraisalRecordOk (r : AppraisalRecord) : FactStatus :=
  .all [r.realtimeRecord, r.signed, r.truthful, r.objective, r.accurate,
    r.contentComplete, r.preserved]

@[legal_model] def appraisalRecordRule : LegalModel (AppraisalRecord → FactStatus) :=
  ⟨{ source := art34p2
     methods := [.literal]
     conclusion := "实时记录并签名，内容真实、客观、准确、完整，文本或声像载体妥善保存，各项分别核实。"
     scopeNote := "仅核第34条第2款的记录与保存要件；不判断记录证据证明力。"
     externalFacts := ["实时记录与签名、记录内容四项品质、载体保存情况。"] },
   appraisalRecordOk⟩

theorem appraisalRecordOk_iff (r : AppraisalRecord) :
    appraisalRecordRule.expected r = .established ↔
      r.realtimeRecord = .established ∧ r.signed = .established ∧
        r.truthful = .established ∧ r.objective = .established ∧
        r.accurate = .established ∧ r.contentComplete = .established ∧
        r.preserved = .established := by
  simp [appraisalRecordRule, appraisalRecordOk, FactStatus.all_eq_established_iff]

/-! ## 第35条：再次诊断/鉴定后的处理、公安协助与期间内继续治疗 -/

@[legal_source] def art35p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 35, "1"⟩
  quotation := "再次诊断结论或者鉴定报告表明，不能确定就诊者为严重精神障碍患者，或者患者不需要住院治疗的，医疗机构不得对其实施住院治疗。"

@[legal_source] def art35p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 35, "2"⟩
  quotation := "再次诊断结论或者鉴定报告表明，精神障碍患者有本法第三十条第二款第二项情形的，其监护人应当同意对患者实施住院治疗。监护人阻碍实施住院治疗或者患者擅自脱离住院治疗的，可以由公安机关协助医疗机构采取措施对患者实施住院治疗。"

@[legal_source] def art35p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 35, "3"⟩
  quotation := "在相关机构出具再次诊断结论、鉴定报告前，收治精神障碍患者的医疗机构应当按照诊疗规范的要求对患者实施住院治疗。"

@[legal_model] structure PostReview where
  /-- 再次诊断结论或鉴定报告表明不能确定就诊者为严重精神障碍患者。 -/
  cannotDetermineSerious : FactStatus
  /-- 再次诊断结论或鉴定报告表明患者不需要住院治疗。 -/
  noHospitalizationNeeded : FactStatus
  /-- 再次诊断结论或鉴定报告表明患者有第30条第2款第2项情形。 -/
  item2Situation : FactStatus
  /-- 监护人同意对患者实施住院治疗。 -/
  guardianConsent : FactStatus
  /-- 监护人阻碍实施住院治疗。 -/
  guardianObstructs : FactStatus
  /-- 患者擅自脱离住院治疗。 -/
  patientAbsconds : FactStatus
  /-- 医疗机构已对患者实施住院治疗。 -/
  hospitalized : FactStatus
  deriving DecidableEq, Repr

/-- 不能确定严重精神障碍或不需要住院，两项任一成立即构成第35条第1款的不得住院依据。 -/
@[legal_model] def noHospitalizationGround (p : PostReview) : FactStatus :=
  p.cannotDetermineSerious.or p.noHospitalizationNeeded

/-- 有上述依据仍实施住院即违反第35条第1款。 -/
@[legal_model] def unlawfulHospitalization (p : PostReview) : FactStatus :=
  (noHospitalizationGround p).and p.hospitalized

@[legal_model] def postReviewBarRule : LegalModel (PostReview → FactStatus) :=
  ⟨{ source := art35p1
     methods := [.literal]
     conclusion := "再次诊断或鉴定表明不能确定严重精神障碍或不需要住院时，医疗机构不得实施住院治疗。"
     scopeNote := "仅核第35条第1款的禁止；不判断再次诊断或鉴定结论本身是否正确。"
     externalFacts := ["再次诊断结论或鉴定报告内容、是否实际实施住院治疗。"] },
   unlawfulHospitalization⟩

theorem unlawfulHospitalization_iff (p : PostReview) :
    postReviewBarRule.expected p = .established ↔
      (p.cannotDetermineSerious = .established ∨ p.noHospitalizationNeeded = .established) ∧
        p.hospitalized = .established := by
  simp [postReviewBarRule, unlawfulHospitalization, noHospitalizationGround,
    FactStatus.and_eq_established_iff, or_eq_established]

/-- 第2项情形确认后监护人不同意的，违反第35条第2款的同意义务。 -/
@[legal_model] def guardianConsentBreach (p : PostReview) : FactStatus :=
  p.item2Situation.and p.guardianConsent.not

@[legal_model] def postReviewConsentRule : LegalModel (PostReview → FactStatus) :=
  ⟨{ source := art35p2
     methods := [.literal]
     conclusion := "再次诊断或鉴定表明有第30条第2款第2项情形时，监护人应当同意实施住院治疗。"
     scopeNote := "仅核监护人同意义务；不判断第1项情形，不将本条与第31条混同。"
     externalFacts := ["再次诊断或鉴定结论、监护人是否同意。"] },
   guardianConsentBreach⟩

theorem guardianConsentBreach_iff (p : PostReview) :
    postReviewConsentRule.expected p = .established ↔
      p.item2Situation = .established ∧ p.guardianConsent = .negated := by
  simp [postReviewConsentRule, guardianConsentBreach, FactStatus.and_eq_established_iff,
    not_eq_established]

/-- 公安机关协助的前提：第2项情形确认，且监护人阻碍或患者擅自脱离。 -/
@[legal_model] def policeAssistancePrecondition (p : PostReview) : FactStatus :=
  p.item2Situation.and (p.guardianObstructs.or p.patientAbsconds)

@[legal_model] def policeAssistanceRule : LegalModel (PostReview → FactStatus) :=
  ⟨{ source := art35p2
     methods := [.literal]
     conclusion := "第2项情形确认后，监护人阻碍或患者擅自脱离住院时，可以由公安机关协助医疗机构采取措施。"
     scopeNote := "仅核第2款后段‘可以’由公安机关协助的前提；不判断是否必须协助、协助措施种类或限度。"
     externalFacts := ["第2项情形、监护人阻碍或患者擅自脱离的事实。"] },
   policeAssistancePrecondition⟩

theorem policeAssistancePrecondition_iff (p : PostReview) :
    policeAssistanceRule.expected p = .established ↔
      p.item2Situation = .established ∧
        (p.guardianObstructs = .established ∨ p.patientAbsconds = .established) := by
  simp [policeAssistanceRule, policeAssistancePrecondition, FactStatus.and_eq_established_iff,
    or_eq_established]

/-- 再次诊断结论、鉴定报告出具前的在院期间事实。 -/
@[legal_model] structure PendingCare where
  /-- 相关机构尚未出具再次诊断结论、鉴定报告。 -/
  pendingConclusionOrReport : FactStatus
  /-- 医疗机构属收治精神障碍患者的医疗机构。 -/
  inCare : FactStatus
  /-- 已按诊疗规范的要求对患者实施住院治疗。 -/
  hospitalizedPerNorms : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def pendingCareOk (p : PendingCare) : FactStatus :=
  .all [p.pendingConclusionOrReport, p.inCare, p.hospitalizedPerNorms]

@[legal_model] def pendingCareRule : LegalModel (PendingCare → FactStatus) :=
  ⟨{ source := art35p3
     methods := [.literal]
     conclusion := "在相关机构出具再次诊断结论、鉴定报告前，收治机构应当按诊疗规范要求对患者实施住院治疗。"
     scopeNote := "仅核第3款期间内继续治疗的义务；不判断诊疗规范的具体医学内容。"
     externalFacts := ["是否已出具结论或报告、收治事实、是否按诊疗规范实施住院治疗。"] },
   pendingCareOk⟩

theorem pendingCareOk_iff (p : PendingCare) :
    pendingCareRule.expected p = .established ↔
      p.pendingConclusionOrReport = .established ∧ p.inCare = .established ∧
        p.hospitalizedPerNorms = .established := by
  simp [pendingCareRule, pendingCareOk, FactStatus.all_eq_established_iff]

/-! ## 第36条：住院手续办理主体与病历记录 -/

@[legal_source] def art36p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 36, "1"⟩
  quotation := "诊断结论表明需要住院治疗的精神障碍患者，本人没有能力办理住院手续的，由其监护人办理住院手续；患者属于查找不到监护人的流浪乞讨人员的，由送诊的有关部门办理住院手续。"

@[legal_source] def art36p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 36, "2"⟩
  quotation := "精神障碍患者有本法第三十条第二款第二项情形，其监护人不办理住院手续的，由患者所在单位、村民委员会或者居民委员会办理住院手续，并由医疗机构在患者病历中予以记录。"

/-- 住院手续办理主体事实。 -/
@[legal_model] structure Formalities where
  /-- 诊断结论表明需要住院治疗。 -/
  needsHospitalization : FactStatus
  /-- 本人没有能力办理住院手续。 -/
  lacksCapacity : FactStatus
  /-- 可以查找到监护人。 -/
  guardianLocatable : FactStatus
  /-- 属于查找不到监护人的流浪乞讨人员。 -/
  vagrant : FactStatus
  /-- 有第30条第2款第2项情形。 -/
  item2Situation : FactStatus
  /-- 监护人不办理住院手续。 -/
  guardianNotHandling : FactStatus
  /-- 患者所在单位、村民委员会或者居民委员会已办理住院手续。 -/
  substituteHandled : FactStatus
  /-- 医疗机构已在患者病历中予以记录。 -/
  recordedInChart : FactStatus
  deriving DecidableEq, Repr

/-- 第36条第1款前段：需要住院、本人无能力、有监护人可办理时由监护人办理。 -/
@[legal_model] def guardianFormalitiesDuty (f : Formalities) : FactStatus :=
  .all [f.needsHospitalization, f.lacksCapacity, f.guardianLocatable]

/-- 第36条第1款后段：查找不到监护人的流浪乞讨人员由送诊的有关部门办理。 -/
@[legal_model] def departmentFormalitiesDuty (f : Formalities) : FactStatus :=
  .all [f.needsHospitalization, f.guardianLocatable.not, f.vagrant]

@[legal_model] def guardianFormalitiesRule : LegalModel (Formalities → FactStatus) :=
  ⟨{ source := art36p1
     methods := [.literal]
     conclusion := "诊断结论表明需要住院、本人没有能力办理手续且有监护人的，由监护人办理住院手续。"
     scopeNote := "仅核第36条第1款前段的办理主体；不判断本人行为能力的医学认定，也不判断监护人是否实际办理。"
     assumptions := ["‘有监护人’以可查找到监护人为外部事实；与流浪乞讨后段并行。"]
     externalFacts := ["是否需要住院、本人办理能力、监护人是否存在可查找到。"] },
   guardianFormalitiesDuty⟩

@[legal_model] def departmentFormalitiesRule : LegalModel (Formalities → FactStatus) :=
  ⟨{ source := art36p1
     methods := [.literal]
     conclusion := "查找不到监护人的流浪乞讨患者，由送诊的有关部门办理住院手续。"
     scopeNote := "仅核第1款后段的办理主体；原文后段未重复‘本人没有能力办理’要件，模型不擅自追加，待法学复核。"
     assumptions := ["以‘查找不到监护人’且‘流浪乞讨’为触发，不额外要求本人无能力。"]
     externalFacts := ["是否需要住院、是否查找不到监护人、是否属流浪乞讨人员。"] },
   departmentFormalitiesDuty⟩

/-- 第36条第2款触发：第2项情形且监护人不办理住院手续。 -/
@[legal_model] def substituteFormalitiesTrigger (f : Formalities) : FactStatus :=
  f.item2Situation.and f.guardianNotHandling

/-- 第36条第2款：由所在单位、村委会或居委会办理，并由医疗机构在病历中记录。 -/
@[legal_model] def substituteFormalitiesOk (f : Formalities) : FactStatus :=
  .all [substituteFormalitiesTrigger f, f.substituteHandled, f.recordedInChart]

@[legal_model] def substituteFormalitiesRule : LegalModel (Formalities → FactStatus) :=
  ⟨{ source := art36p2
     methods := [.literal]
     conclusion := "第2项情形下监护人不办理住院手续的，由患者所在单位、村民委员会或者居民委员会办理，医疗机构须在病历中记录。"
     scopeNote := "仅核第36条第2款的替代办理主体与病历记录；不判断三者之间的具体分工。"
     externalFacts := ["第2项情形、监护人未办理、替代主体办理及病历记录事实。"] },
   substituteFormalitiesOk⟩

theorem guardianFormalitiesDuty_iff (f : Formalities) :
    guardianFormalitiesRule.expected f = .established ↔
      f.needsHospitalization = .established ∧ f.lacksCapacity = .established ∧
        f.guardianLocatable = .established := by
  simp [guardianFormalitiesRule, guardianFormalitiesDuty, FactStatus.all_eq_established_iff]

theorem departmentFormalitiesDuty_iff (f : Formalities) :
    departmentFormalitiesRule.expected f = .established ↔
      f.needsHospitalization = .established ∧ f.guardianLocatable = .negated ∧
        f.vagrant = .established := by
  simp [departmentFormalitiesRule, departmentFormalitiesDuty,
    FactStatus.all_eq_established_iff, not_eq_established]

theorem substituteFormalitiesOk_iff (f : Formalities) :
    substituteFormalitiesRule.expected f = .established ↔
      f.item2Situation = .established ∧ f.guardianNotHandling = .established ∧
        f.substituteHandled = .established ∧ f.recordedInChart = .established := by
  simp [substituteFormalitiesRule, substituteFormalitiesOk, substituteFormalitiesTrigger,
    FactStatus.all_eq_established_iff, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 第37–39条：权利告知、安全保障与治疗方案告知 -/

@[legal_source] def art37 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 37, "1"⟩
  quotation := "医疗机构及其医务人员应当将精神障碍患者在诊断、治疗过程中享有的权利，告知患者或者其监护人。"

@[legal_source] def art38 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 38, "1"⟩
  quotation := "医疗机构应当配备适宜的设施、设备，保护就诊和住院治疗的精神障碍患者的人身安全，防止其受到伤害，并为住院患者创造尽可能接近正常生活的环境和条件。"

@[legal_source] def art39 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 39, "1"⟩
  quotation := "医疗机构及其医务人员应当遵循精神障碍诊断标准和治疗规范，制定治疗方案，并向精神障碍患者或者其监护人告知治疗方案和治疗方法、目的以及可能产生的后果。"

@[legal_model] structure RightsNotice where
  /-- 义务主体为医疗机构及其医务人员。 -/
  byInstitutionStaff : FactStatus
  /-- 告知诊断、治疗过程中享有的权利。 -/
  informedRights : FactStatus
  /-- 告知患者或者其监护人。 -/
  toPatientOrGuardian : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def rightsNoticeOk (n : RightsNotice) : FactStatus :=
  .all [n.byInstitutionStaff, n.informedRights, n.toPatientOrGuardian]

@[legal_model] def rightsNoticeRule : LegalModel (RightsNotice → FactStatus) :=
  ⟨{ source := art37
     methods := [.literal]
     conclusion := "医疗机构及其医务人员应将诊断、治疗过程中享有的权利告知患者或其监护人。"
     scopeNote := "仅核第37条权利告知；告知内容是否完整、权利种类范围由外部核定，不以此替代具体程序同意。"
     externalFacts := ["告知主体、告知内容、告知对象。"] },
   rightsNoticeOk⟩

theorem rightsNoticeOk_iff (n : RightsNotice) :
    rightsNoticeRule.expected n = .established ↔
      n.byInstitutionStaff = .established ∧ n.informedRights = .established ∧
        n.toPatientOrGuardian = .established := by
  simp [rightsNoticeRule, rightsNoticeOk, FactStatus.all_eq_established_iff]

/-- 第38条设施设备安全保障；住院患者另查接近正常生活的环境与条件。 -/
@[legal_model] structure SafetyFacilities where
  /-- 配备适宜的设施、设备。 -/
  adequateFacilities : FactStatus
  /-- 保护就诊和住院治疗患者的人身安全。 -/
  protectsSafety : FactStatus
  /-- 防止其受到伤害。 -/
  preventsHarm : FactStatus
  /-- 就诊者属于住院患者。 -/
  inpatient : FactStatus
  /-- 为住院患者创造尽可能接近正常生活的环境和条件。 -/
  homeLikeEnvironment : FactStatus
  deriving DecidableEq, Repr

/-- 环境与条件义务仅指向住院患者；非住院患者不因此受阻，住院患者未提供则未满足。 -/
@[legal_model] def environmentSatisfied (s : SafetyFacilities) : FactStatus :=
  s.inpatient.not.or s.homeLikeEnvironment

@[legal_model] def safetyOk (s : SafetyFacilities) : FactStatus :=
  .all [s.adequateFacilities, s.protectsSafety, s.preventsHarm, environmentSatisfied s]

@[legal_model] def safetyRule : LegalModel (SafetyFacilities → FactStatus) :=
  ⟨{ source := art38
     methods := [.literal, .systematic]
     conclusion := "医疗机构须配备适宜设施设备，保护就诊和住院患者安全并防止伤害；住院患者另须尽量接近正常生活的环境和条件。"
     scopeNote := "仅核第38条设施设备与安全保障的结构性要件；‘适宜’及‘尽可能接近正常生活’的程度由外部核定。"
     assumptions := ["住院患者身份由外部事实核定；非住院患者不触发环境条件分支。"]
     externalFacts := ["设施设备是否适宜、安全保护与防止伤害事实、是否住院及环境条件。"] },
   safetyOk⟩

theorem safetyOk_iff (s : SafetyFacilities) :
    safetyRule.expected s = .established ↔
      s.adequateFacilities = .established ∧ s.protectsSafety = .established ∧
        s.preventsHarm = .established ∧
        (s.inpatient = .negated ∨ s.homeLikeEnvironment = .established) := by
  simp [safetyRule, safetyOk, environmentSatisfied, FactStatus.all_eq_established_iff,
    not_or_established]

/-- 第39条治疗方案与告知内容。 -/
@[legal_model] structure TreatmentDisclosure where
  /-- 遵循精神障碍诊断标准和治疗规范。 -/
  followsStandards : FactStatus
  /-- 制定治疗方案。 -/
  planFormulated : FactStatus
  /-- 告知治疗方案。 -/
  informedPlan : FactStatus
  /-- 告知治疗方法。 -/
  informedMethod : FactStatus
  /-- 告知治疗目的。 -/
  informedPurpose : FactStatus
  /-- 告知可能产生的后果。 -/
  informedConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def treatmentDisclosureOk (d : TreatmentDisclosure) : FactStatus :=
  .all [d.followsStandards, d.planFormulated, d.informedPlan, d.informedMethod,
    d.informedPurpose, d.informedConsequences]

@[legal_model] def treatmentDisclosureRule : LegalModel (TreatmentDisclosure → FactStatus) :=
  ⟨{ source := art39
     methods := [.literal]
     conclusion := "医疗机构及其医务人员应遵循诊断标准和治疗规范、制定治疗方案，并告知治疗方案、方法、目的及可能后果。"
     scopeNote := "仅核第39条计划与告知要件；不判断治疗方案在医学上是否适当，也不替代第43条书面同意。"
     externalFacts := ["是否遵循标准规范、方案是否制定、四项告知内容是否完成。"] },
   treatmentDisclosureOk⟩

theorem treatmentDisclosureOk_iff (d : TreatmentDisclosure) :
    treatmentDisclosureRule.expected d = .established ↔
      d.followsStandards = .established ∧ d.planFormulated = .established ∧
        d.informedPlan = .established ∧ d.informedMethod = .established ∧
        d.informedPurpose = .established ∧ d.informedConsequences = .established := by
  simp [treatmentDisclosureRule, treatmentDisclosureOk, FactStatus.all_eq_established_iff]

/-! ## 第40条：保护性医疗措施的前提、程序与禁止惩罚 -/

@[legal_source] def art40p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 40, "1"⟩
  quotation := "精神障碍患者在医疗机构内发生或者将要发生伤害自身、危害他人安全、扰乱医疗秩序的行为，医疗机构及其医务人员在没有其他可替代措施的情况下，可以实施约束、隔离等保护性医疗措施。实施保护性医疗措施应当遵循诊断标准和治疗规范，并在实施后告知患者的监护人。"

@[legal_source] def art40p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 40, "2"⟩
  quotation := "禁止利用约束、隔离等保护性医疗措施惩罚精神障碍患者。"

/-- 第75条第1款法源先置于此，供第40条违法实施的处罚衔接模型引用。 -/
@[legal_source] def art75 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 75, "1"⟩
  quotation := "医疗机构及其工作人员有下列行为之一的，由县级以上人民政府卫生行政部门责令改正，对直接负责的主管人员和其他直接责任人员依法给予或者责令给予降低岗位等级或者撤职的处分；对有关医务人员，暂停六个月以上一年以下执业活动；情节严重的，给予或者责令给予开除的处分，并吊销有关医务人员的执业证书：\n（一）违反本法规定实施约束、隔离等保护性医疗措施的；\n（二）违反本法规定，强迫精神障碍患者劳动的；\n（三）违反本法规定对精神障碍患者实施外科手术或者实验性临床医疗的；\n（四）违反本法规定，侵害精神障碍患者的通讯和会见探访者等权利的；\n（五）违反精神障碍诊断标准，将非精神障碍患者诊断为精神障碍患者的。"

/-- 保护性医疗措施各要件；“发生或将要发生”作为完整事实由外部核定。 -/
@[legal_model] structure ProtectiveMeasure where
  /-- 患者处于医疗机构内。 -/
  inInstitution : FactStatus
  /-- 发生或者将要发生伤害自身的行为。 -/
  harmSelf : FactStatus
  /-- 发生或者将要发生危害他人安全的行为。 -/
  harmOthers : FactStatus
  /-- 发生或者将要发生扰乱医疗秩序的行为。 -/
  disruptOrder : FactStatus
  /-- 没有其他可替代措施。 -/
  noAlternative : FactStatus
  /-- 已实施约束、隔离等保护性医疗措施。 -/
  measureUsed : FactStatus
  /-- 实施遵循诊断标准和治疗规范。 -/
  followedStandards : FactStatus
  /-- 实施后已告知患者的监护人。 -/
  notifiedGuardian : FactStatus
  /-- 利用约束、隔离等措施惩罚患者。 -/
  punishmentPurpose : FactStatus
  deriving DecidableEq, Repr

/-- 三类行为之一在机构内发生或将要发生，即进入保护性措施适用范围。 -/
@[legal_model] def protectiveTrigger (p : ProtectiveMeasure) : FactStatus :=
  .all [p.inInstitution, (p.harmSelf.or p.harmOthers).or p.disruptOrder]

/-- 第40条第1款的许可前提：上述情形且无其他可替代措施。 -/
@[legal_model] def protectivePermitted (p : ProtectiveMeasure) : FactStatus :=
  (protectiveTrigger p).and p.noAlternative

/-- 实施保护性措施的程序要求：遵循诊断标准和治疗规范，实施后告知监护人。 -/
@[legal_model] def protectiveProcedureOk (p : ProtectiveMeasure) : FactStatus :=
  .all [p.followedStandards, p.notifiedGuardian]

/-- 实施了措施却不具备许可前提或不遵守程序，即属于违反第40条第1款实施。 -/
@[legal_model] def unlawfulMeasure (p : ProtectiveMeasure) : FactStatus :=
  p.measureUsed.and ((protectivePermitted p).and (protectiveProcedureOk p)).not

@[legal_model] def protectivePermissionRule : LegalModel (ProtectiveMeasure → FactStatus) :=
  ⟨{ source := art40p1
     methods := [.literal, .systematic]
     conclusion := "患者发生或将要发生三类行为之一且在机构内时，在没有其他可替代措施的情况下才可以实施约束、隔离等保护性医疗措施；实施须遵循标准规范并在实施后告知监护人。"
     scopeNote := "仅核第40条第1款许可前提；不判断何种措施属于‘约束、隔离等’，也不判断具体医学必要性，不输出施治许可。"
     assumptions := ["‘发生或者将要发生’作为外部核定的完整事实；三类行为可并存。"]
     externalFacts := ["机构内事实、三类行为或即将发生事实、是否存在其他可替代措施。"] },
   protectivePermitted⟩

@[legal_model] def protectiveViolationRule : LegalModel (ProtectiveMeasure → FactStatus) :=
  ⟨{ source := art40p1
     methods := [.literal, .systematic]
     supporting := [⟨art75, .relatedProvision, "同法第75条第1款第1项对违反本法规定实施保护性医疗措施设定处分与暂停执业。"⟩]
     conclusion := "已实施措施而缺少许可前提（情形或无替代措施）或未遵循标准规范、未在实施后告知监护人的，构成违反第40条第1款实施。"
     scopeNote := "仅核第40条第1款的不法实施判定；与第75条责任衔接，但不自行决定处分种类或期限。"
     externalFacts := ["是否实施措施、许可前提是否齐备、是否遵循标准规范并在实施后告知监护人。"] },
   unlawfulMeasure⟩

/-- 第40条第2款的禁止惩罚：实施措施且以惩罚为目的即落入禁止。 -/
@[legal_model] def unlawfulPunishment (p : ProtectiveMeasure) : FactStatus :=
  p.measureUsed.and p.punishmentPurpose

@[legal_model] def punishmentBanRule : LegalModel (ProtectiveMeasure → FactStatus) :=
  ⟨{ source := art40p2
     methods := [.literal]
     conclusion := "禁止利用约束、隔离等保护性医疗措施惩罚精神障碍患者；措施本身的存在不排除禁止。"
     scopeNote := "仅核第40条第2款禁止；不判断惩罚目的的证据认定，也不以第1款许可前提替代本款禁止。"
     externalFacts := ["是否利用措施、是否以惩罚患者为目的。"] },
   unlawfulPunishment⟩

theorem protectiveTrigger_iff (p : ProtectiveMeasure) :
    protectiveTrigger p = .established ↔
      p.inInstitution = .established ∧
        ((p.harmSelf = .established ∨ p.harmOthers = .established) ∨
          p.disruptOrder = .established) := by
  simp [protectiveTrigger, FactStatus.all_eq_established_iff, or_eq_established]

theorem protectivePermitted_iff (p : ProtectiveMeasure) :
    protectivePermissionRule.expected p = .established ↔
      protectiveTrigger p = .established ∧ p.noAlternative = .established := by
  simp [protectivePermissionRule, protectivePermitted, FactStatus.and_eq_established_iff]

/-- 缺少许可前提或违反实施程序任一成立，且实际实施措施，即构成违法实施。 -/
theorem unlawfulMeasure_iff (p : ProtectiveMeasure) :
    protectiveViolationRule.expected p = .established ↔
      p.measureUsed = .established ∧
        (protectivePermitted p = .negated ∨ protectiveProcedureOk p = .negated) := by
  simp [protectiveViolationRule, unlawfulMeasure, FactStatus.and_eq_established_iff,
    not_eq_established, and_eq_negated]

theorem unlawfulPunishment_iff (p : ProtectiveMeasure) :
    punishmentBanRule.expected p = .established ↔
      p.measureUsed = .established ∧ p.punishmentPurpose = .established := by
  simp [punishmentBanRule, unlawfulPunishment, FactStatus.and_eq_established_iff]

/-- 合成对照：有替代措施、未遵循标准、未告知监护人或以惩罚为目的均构成违反或触发禁止；未实施措施不构成。 -/
theorem protective_boundaries :
    let p : ProtectiveMeasure :=
      ⟨.established, .established, .negated, .negated, .established,
        .established, .established, .established, .negated⟩
    unlawfulMeasure p = .negated ∧
    protectivePermitted p = .established ∧
    unlawfulMeasure ({ p with noAlternative := .negated }) = .established ∧
    unlawfulMeasure ({ p with noAlternative := .undetermined }) = .undetermined ∧
    unlawfulMeasure ({ p with followedStandards := .negated }) = .established ∧
    unlawfulMeasure ({ p with notifiedGuardian := .negated }) = .established ∧
    unlawfulMeasure ({ p with measureUsed := .negated }) = .negated ∧
    unlawfulPunishment ({ p with punishmentPurpose := .established }) = .established ∧
    protectivePermitted ({ p with harmSelf := .negated, harmOthers := .negated, disruptOrder := .negated }) = .negated := by decide

/-- 即使具备许可前提，以惩罚为目的仍落入第40条第2款禁止。 -/
theorem punishment_not_excused_by_permission :
    let p : ProtectiveMeasure :=
      ⟨.established, .established, .negated, .negated, .established,
        .established, .established, .established, .established⟩
    protectivePermitted p = .established ∧ unlawfulPunishment p = .established ∧
      unlawfulMeasure p = .negated := by decide


/-! ## 第74条：拒绝诊断与未及时检查评估的责任衔接 -/

@[legal_source] def art74 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", .ordinary 74, "1"⟩
  quotation := "医疗机构及其工作人员有下列行为之一的，由县级以上人民政府卫生行政部门责令改正，给予警告；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予或者责令给予降低岗位等级或者撤职、开除的处分，并可以责令有关医务人员暂停一个月以上六个月以下执业活动：\n（一）拒绝对送诊的疑似精神障碍患者作出诊断的；\n（二）对依照本法第三十条第二款规定实施住院治疗的患者未及时进行检查评估或者未根据评估结果作出处理的。"

/-- 第74条第1款第2项事实：依第30条第2款住院、及时检查评估、根据评估结果处理。 -/
@[legal_model] structure Liability74 where
  /-- 患者系依照第30条第2款规定实施住院治疗。 -/
  hospitalizedUnder30p2 : FactStatus
  /-- 已及时进行检查评估。 -/
  timelyAssessed : FactStatus
  /-- 已根据评估结果作出处理。 -/
  handledPerAssessment : FactStatus
  deriving DecidableEq, Repr

/-- 第74条第1款第2项：未及时检查评估或者未根据评估结果处理。 -/
@[legal_model] def item2Breach74 (l : Liability74) : FactStatus :=
  l.hospitalizedUnder30p2.and (l.timelyAssessed.not.or l.handledPerAssessment.not)

/-- 第74条两项行为择一：第1项拒绝诊断（与第28条第3款同构），第2项未及时评估或未处理。 -/
@[legal_model] def breach74 (k : Reception) (l : Liability74) : FactStatus :=
  (refusalViolation k).or (item2Breach74 l)

@[legal_model] def liability74Rule : LegalModel (Reception → Liability74 → FactStatus) :=
  ⟨{ source := art74
     methods := [.literal, .systematic]
     supporting := [⟨art28p3, .relatedProvision, "第1项拒绝诊断与第28条第3款不得拒诊对应。"⟩,
       ⟨art30p2, .relatedProvision, "第2项限定于依第30条第2款住院治疗的患者。"⟩]
     conclusion := "拒绝对送诊疑似患者作出诊断，或对依第30条第2款住院患者未及时检查评估、未根据评估结果处理，均为第74条所列违法行为。"
     scopeNote := "仅核第74条违法行为要件；不判断情节严重、处分种类、机关裁量或时效，也不替代第44条出院程序。"
     externalFacts := ["接诊与拒绝诊断事实、住院依据、检查评估及处理事实。"] },
   breach74⟩

theorem breach74_iff (k : Reception) (l : Liability74) :
    liability74Rule.expected k l = .established ↔
      (k.received = .established ∧ k.refusedDiagnosis = .established) ∨
        (l.hospitalizedUnder30p2 = .established ∧
          (l.timelyAssessed = .negated ∨ l.handledPerAssessment = .negated)) := by
  simp [liability74Rule, breach74, refusalViolation, item2Breach74, or_eq_established,
    FactStatus.and_eq_established_iff, not_eq_established]

/-- 第74条情节严重时“可以责令暂停一个月以上六个月以下执业活动”。 -/
@[legal_model] def suspension74Range (serious : FactStatus) (months : Nat) : FactStatus :=
  serious.and (FactStatus.ofBool (decide (1 ≤ months ∧ months ≤ 6)))

@[legal_model] def suspension74Rule : LegalModel (FactStatus → Nat → FactStatus) :=
  ⟨{ source := art74
     methods := [.literal]
     conclusion := "情节严重的，对有关医务人员可以责令暂停一个月以上六个月以下执业活动，一月和六月均含本数。"
     scopeNote := "仅核情节严重时的暂停执业月数区间；‘可以’属机关裁量，模型不判断是否实际暂停、情节是否严重。"
     assumptions := ["月数按整月计，不折算为日。"]
     externalFacts := ["情节是否严重、拟暂停执业的整月数。"] },
   suspension74Range⟩

theorem suspension74Range_iff (s : FactStatus) (m : Nat) :
    suspension74Rule.expected s m = .established ↔
      s = .established ∧ 1 ≤ m ∧ m ≤ 6 := by
  simp [suspension74Rule, suspension74Range, FactStatus.and_eq_established_iff,
    ofBool_eq_established_iff]

theorem suspension74_boundary :
    suspension74Range .established 1 = .established ∧
    suspension74Range .established 6 = .established ∧
    suspension74Range .established 0 = .negated ∧
    suspension74Range .established 7 = .negated ∧
    suspension74Range .negated 3 = .negated := by decide

/-! ## 第75条：违法保护性医疗措施的责任衔接与暂停执业期限 -/

/-- 第75条“六个月以上一年以下”，一年按十二个月比较。 -/
@[legal_model] def suspension75Range (months : Nat) : FactStatus :=
  FactStatus.ofBool (decide (6 ≤ months ∧ months ≤ 12))

/-- 第75条第1款第1项“违反本法规定实施约束、隔离等保护性医疗措施”的违法基础：
同时接入第40条第1款违法实施与第40条第2款禁止的惩罚性利用，不以第1款许可排除第2款禁止。 -/
@[legal_model] def liability75Basis (p : ProtectiveMeasure) : FactStatus :=
  (unlawfulMeasure p).or (unlawfulPunishment p)

/-- 第75条第1款第1项违法实施保护性医疗措施（接第40条两款）与暂停执业期限区间一并核验。 -/
@[legal_model] def liability75 (p : ProtectiveMeasure) (months : Nat) : FactStatus :=
  (liability75Basis p).and (suspension75Range months)

@[legal_model] def liability75Rule : LegalModel (ProtectiveMeasure → Nat → FactStatus) :=
  ⟨{ source := art75
     methods := [.literal, .systematic]
     supporting := [⟨art40p1, .relatedProvision, "第75条第1款第1项援引‘违反本法规定实施约束、隔离等保护性医疗措施’，前提见第40条。"⟩,
       ⟨art40p2, .relatedProvision, "以惩罚为目的利用约束、隔离措施另受第40条第2款禁止。"⟩]
     conclusion := "违反本法规定实施约束、隔离等保护性医疗措施的，卫生行政部门责令改正并对责任人员处分；对有关医务人员暂停六个月以上一年以下执业活动，六月和十二月含本数。第40条第1款违法实施与第40条第2款以惩罚为目的利用措施均进入本项违法性判断。"
     scopeNote := "仅核第75条第1款第1项违法性与暂停执业月数区间；处分种类、吊销、情节严重及其他各项不在本模型范围。"
     assumptions := ["一年按十二个月比较；不将其他条文的暂停期限混入本条；第40条第2款惩罚性利用按文义纳入第75条第1款第1项“违反本法规定实施”，该解释边界待法学复核。"]
     externalFacts := ["是否存在第40条第1款违法实施或第40条第2款禁止的惩罚性利用、拟暂停执业的整月数。"] },
   liability75⟩

/-- 使用与 `punishment_not_excused_by_permission` 相同的输入，第40条第2款惩罚性
利用成立时第75条第1款第1项处罚衔接亦成立；不因第40条第1款许可前提具备而排除。 -/
theorem punishment_enters_liability75 :
    let p : ProtectiveMeasure :=
      ⟨.established, .established, .negated, .negated, .established,
        .established, .established, .established, .established⟩
    unlawfulPunishment p = .established ∧
    liability75Rule.expected p 6 = .established := by decide

theorem liability75Basis_iff (p : ProtectiveMeasure) :
    liability75Basis p = .established ↔
      unlawfulMeasure p = .established ∨ unlawfulPunishment p = .established := by
  simp [liability75Basis, or_eq_established]

/-- 第75条责任完全不取决于第40条许可是否具备的违法基础，且同时覆盖惩罚性利用。 -/
theorem liability75_iff (p : ProtectiveMeasure) (m : Nat) :
    liability75Rule.expected p m = .established ↔
      (unlawfulMeasure p = .established ∨ unlawfulPunishment p = .established) ∧
        6 ≤ m ∧ m ≤ 12 := by
  simp [liability75Rule, liability75, liability75Basis, suspension75Range,
    FactStatus.and_eq_established_iff, or_eq_established, ofBool_eq_established_iff]

theorem suspension75_boundary :
    suspension75Range 6 = .established ∧
    suspension75Range 12 = .established ∧
    suspension75Range 5 = .negated ∧
    suspension75Range 13 = .negated := by decide

/-- 第40条违法实施成立且期限在六个月以上一年以下，即落入第75条第1款第1项的处罚衔接。 -/
theorem protection_to_liability75_bridge :
    let p : ProtectiveMeasure :=
      ⟨.established, .established, .negated, .negated, .negated,
        .established, .established, .established, .negated⟩
    protectiveViolationRule.expected p = .established ∧
    liability75Rule.expected p 6 = .established ∧
    liability75Rule.expected p 12 = .established ∧
    liability75Rule.expected p 5 = .negated ∧
    liability75Rule.expected p 13 = .negated := by decide

/-- 合成对照：未实施措施、合法且非惩罚实施均不构成违法衔接；实施措施但违反实施程序时才落入第75条区间。 -/
theorem liability75_boundaries :
    let p : ProtectiveMeasure :=
      ⟨.established, .established, .negated, .negated, .established,
        .negated, .established, .established, .negated⟩
    liability75Rule.expected p 6 = .negated ∧
    liability75Rule.expected ({ p with measureUsed := .established }) 6 = .negated ∧
    liability75Rule.expected ({ p with measureUsed := .established, followedStandards := .negated }) 6 = .established := by decide

/-- 第40条第2款路径的三种状态：惩罚目的成立时落入第75条处罚衔接；未核定时保留未定；
未实施措施时即使目的成立也不构成违法实施。 -/
theorem liability75_punishment_cases :
    let p : ProtectiveMeasure :=
      ⟨.established, .established, .negated, .negated, .established,
        .established, .established, .established, .negated⟩
    unlawfulMeasure p = .negated ∧
    liability75Rule.expected { p with punishmentPurpose := .established } 6 = .established ∧
    liability75Rule.expected { p with punishmentPurpose := .undetermined } 6 = .undetermined ∧
    liability75Rule.expected { p with measureUsed := .negated, punishmentPurpose := .established } 6 = .negated := by decide

/-! ## 逐条原文机器对照投影（NormVerify） -/

/-- 第25、27至40、74、75条的结构化规范条款类型。 -/
@[legal_model, legal_non_action] inductive DiagnosisAdmissionNormClause where
  | art25p1r0
  | art25p1r1
  | art25p1r2
  | art25p1r3
  | art25p2r4
  | art27p1r0
  | art27p2r1
  | art28p1r0
  | art28p1r1
  | art28p2r2
  | art28p3r3
  | art28p1Prefix
  | art29p1r0
  | art29p2r1
  | art30p1r0
  | art30p2r1
  | art30p2_1
  | art30p2_2
  | art31p1r0
  | art31p1r1
  | art31p1r2
  | art32p1r0
  | art32p2r1
  | art32p2r2
  | art32p2r3
  | art32p2r4
  | art32p3r5
  | art32p3r6
  | art32p3r7
  | art33p1r0
  | art33p1r1
  | art33p2r2
  | art34p1r0
  | art34p2r1
  | art34p2r2
  | art35p1r0
  | art35p2r1
  | art35p2r2
  | art35p3r3
  | art36p1r0
  | art36p1r1
  | art36p2r2
  | art36p2r3
  | art37p1r0
  | art38p1r0
  | art39p1r0
  | art40p1r0
  | art40p1r1
  | art40p2r2
  | art74p1r0
  | art74p1r1
  | art74p1r2
  | art74p1_1
  | art74p1_2
  | art75p1r0
  | art75p1r1
  | art75p1r2
  | art75p1r3
  | art75p1r4
  | art75p1_1
  | art75p1_2
  | art75p1_3
  | art75p1_4
  | art75p1_5
  deriving DecidableEq

@[legal_model] def art25p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 25 "1"
    "开展精神障碍诊断、治疗活动，应当具备下列条件，并依照医疗机构的管理规定办理有关手续：").literalModel
    "核对《精神卫生法》第25条第1款规范：开展精神障碍诊断、治疗活动的机构—应当具备法定条件并依照医疗机构管理规定办理有关手续。"
    "仅核对第25条第1款该规范片段的逐条机器对照投影。"
    [.art25p1r0]

@[legal_model] def art25p1r0Mapping : LegalModel.EnumerationMapping art25p1r0Model :=
  art25p1r0Model.mapSingleExplicit "开展精神障碍诊断、治疗活动，应当具备下列条件，并依照医疗机构的管理规定办理有关手续" [.art25p1r0]

@[norm_projection] def art25p1r0Projection : LegalModel.EnumerationProjection art25p1r0Model :=
  art25p1r0Mapping.statement .duty "开展精神障碍诊断、治疗活动的机构"
    (decode := art25p1r0Mapping.decodeExact
      "应当具备法定条件并依照医疗机构管理规定办理有关手续"
      "开展精神障碍诊断、治疗活动，应当具备下列条件，并依照医疗机构的管理规定办理有关手续")
    (prerequisites := ["开展精神障碍诊断、治疗活动"])

@[legal_model] def art25p1r1Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 25 "1"
    "有与从事的精神障碍诊断、治疗相适应的精神科执业医师、护士；").literalModel
    "核对《精神卫生法》第25条第1款规范：开展精神障碍诊断、治疗活动的机构—有与从事的精神障碍诊断、治疗相适应的精神科执业医师、护士。"
    "仅核对第25条第1款该规范片段的逐条机器对照投影。"
    [.art25p1r1]

@[legal_model] def art25p1r1Mapping : LegalModel.EnumerationMapping art25p1r1Model :=
  art25p1r1Model.mapSingleExplicit "有与从事的精神障碍诊断、治疗相适应的精神科执业医师、护士" [.art25p1r1]

@[norm_projection] def art25p1r1Projection : LegalModel.EnumerationProjection art25p1r1Model :=
  art25p1r1Mapping.statement .duty "开展精神障碍诊断、治疗活动的机构"
    (decode := art25p1r1Mapping.decodeExact
      "有与从事的精神障碍诊断、治疗相适应的精神科执业医师、护士"
      "有与从事的精神障碍诊断、治疗相适应的精神科执业医师、护士")
    (prerequisites := ["开展精神障碍诊断、治疗活动"])

@[legal_model] def art25p1r2Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 25 "1"
    "有满足开展精神障碍诊断、治疗需要的设施和设备；").literalModel
    "核对《精神卫生法》第25条第1款规范：开展精神障碍诊断、治疗活动的机构—有满足开展精神障碍诊断、治疗需要的设施和设备。"
    "仅核对第25条第1款该规范片段的逐条机器对照投影。"
    [.art25p1r2]

@[legal_model] def art25p1r2Mapping : LegalModel.EnumerationMapping art25p1r2Model :=
  art25p1r2Model.mapSingleExplicit "有满足开展精神障碍诊断、治疗需要的设施和设备" [.art25p1r2]

@[norm_projection] def art25p1r2Projection : LegalModel.EnumerationProjection art25p1r2Model :=
  art25p1r2Mapping.statement .duty "开展精神障碍诊断、治疗活动的机构"
    (decode := art25p1r2Mapping.decodeExact
      "有满足开展精神障碍诊断、治疗需要的设施和设备"
      "有满足开展精神障碍诊断、治疗需要的设施和设备")
    (prerequisites := ["开展精神障碍诊断、治疗活动"])

@[legal_model] def art25p1r3Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 25 "1"
    "有完善的精神障碍诊断、治疗管理制度和质量监控制度。").literalModel
    "核对《精神卫生法》第25条第1款规范：开展精神障碍诊断、治疗活动的机构—有完善的精神障碍诊断、治疗管理制度和质量监控制度。"
    "仅核对第25条第1款该规范片段的逐条机器对照投影。"
    [.art25p1r3]

@[legal_model] def art25p1r3Mapping : LegalModel.EnumerationMapping art25p1r3Model :=
  art25p1r3Model.mapSingleExplicit "有完善的精神障碍诊断、治疗管理制度和质量监控制度" [.art25p1r3]

@[norm_projection] def art25p1r3Projection : LegalModel.EnumerationProjection art25p1r3Model :=
  art25p1r3Mapping.statement .duty "开展精神障碍诊断、治疗活动的机构"
    (decode := art25p1r3Mapping.decodeExact
      "有完善的精神障碍诊断、治疗管理制度和质量监控制度"
      "有完善的精神障碍诊断、治疗管理制度和质量监控制度")
    (prerequisites := ["开展精神障碍诊断、治疗活动"])

@[legal_model] def art25p2r4Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 25 "2"
    "从事精神障碍诊断、治疗的专科医疗机构还应当配备从事心理治疗的人员。").literalModel
    "核对《精神卫生法》第25条第2款规范：从事精神障碍诊断、治疗的专科医疗机构—还应当配备从事心理治疗的人员。"
    "仅核对第25条第2款该规范片段的逐条机器对照投影。"
    [.art25p2r4]

@[legal_model] def art25p2r4Mapping : LegalModel.EnumerationMapping art25p2r4Model :=
  art25p2r4Model.mapSingleExplicit "从事精神障碍诊断、治疗的专科医疗机构还应当配备从事心理治疗的人员" [.art25p2r4]

@[norm_projection] def art25p2r4Projection : LegalModel.EnumerationProjection art25p2r4Model :=
  art25p2r4Mapping.statement .duty "从事精神障碍诊断、治疗的专科医疗机构"
    (decode := art25p2r4Mapping.decodeExact
      "还应当配备从事心理治疗的人员"
      "从事精神障碍诊断、治疗的专科医疗机构还应当配备从事心理治疗的人员")
    (prerequisites := ["属于专科医疗机构"])

@[legal_model] def art27p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 27 "1"
    "精神障碍的诊断应当以精神健康状况为依据。").literalModel
    "核对《精神卫生法》第27条第1款规范：诊断机构及精神科执业医师—精神障碍的诊断应当以精神健康状况为依据。"
    "仅核对第27条第1款该规范片段的逐条机器对照投影。"
    [.art27p1r0]

@[legal_model] def art27p1r0Mapping : LegalModel.EnumerationMapping art27p1r0Model :=
  art27p1r0Model.mapSingleExplicit "精神障碍的诊断应当以精神健康状况为依据" [.art27p1r0]

@[norm_projection] def art27p1r0Projection : LegalModel.EnumerationProjection art27p1r0Model :=
  art27p1r0Mapping.statement .duty "诊断机构及精神科执业医师"
    (decode := art27p1r0Mapping.decodeExact
      "精神障碍的诊断应当以精神健康状况为依据"
      "精神障碍的诊断应当以精神健康状况为依据")
    (prerequisites := ["进行精神障碍诊断"])

@[legal_model] def art27p2r1Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 27 "2"
    "除法律另有规定外，不得违背本人意志进行确定其是否患有精神障碍的医学检查。").literalModel
    "核对《精神卫生法》第27条第2款规范：任何组织或个人—不得违背本人意志进行确定其是否患有精神障碍的医学检查。"
    "仅核对第27条第2款该规范片段的逐条机器对照投影。"
    [.art27p2r1]

@[legal_model] def art27p2r1Mapping : LegalModel.EnumerationMapping art27p2r1Model :=
  art27p2r1Model.mapSingleExplicit "除法律另有规定外，不得违背本人意志进行确定其是否患有精神障碍的医学检查" [.art27p2r1]

@[norm_projection] def art27p2r1Projection : LegalModel.EnumerationProjection art27p2r1Model :=
  art27p2r1Mapping.statement .prohibition "任何组织或个人"
    (decode := art27p2r1Mapping.decodeExact
      "不得违背本人意志进行确定其是否患有精神障碍的医学检查"
      "除法律另有规定外，不得违背本人意志进行确定其是否患有精神障碍的医学检查")
    (exceptions := ["法律另有规定"])

@[legal_model] def art28p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 28 "1"
    "疑似精神障碍患者的近亲属可以将其送往医疗机构进行精神障碍诊断。").literalModel
    "核对《精神卫生法》第28条第1款规范：疑似精神障碍患者的近亲属—可以将疑似精神障碍患者送往医疗机构进行精神障碍诊断。"
    "仅核对第28条第1款该规范片段的逐条机器对照投影。"
    [.art28p1r0]

@[legal_model] def art28p1r0Mapping : LegalModel.EnumerationMapping art28p1r0Model :=
  art28p1r0Model.mapSingleExplicit "疑似精神障碍患者的近亲属可以将其送往医疗机构进行精神障碍诊断" [.art28p1r0]

@[norm_projection] def art28p1r0Projection : LegalModel.EnumerationProjection art28p1r0Model :=
  art28p1r0Mapping.statement .permission "疑似精神障碍患者的近亲属"
    (decode := art28p1r0Mapping.decodeExact
      "可以将疑似精神障碍患者送往医疗机构进行精神障碍诊断"
      "疑似精神障碍患者的近亲属可以将其送往医疗机构进行精神障碍诊断")
    (prerequisites := ["疑似精神障碍患者未自行到医疗机构诊断"])

@[legal_model] def art28p1r1Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 28 "1"
    "对查找不到近亲属的流浪乞讨疑似精神障碍患者，由当地民政等有关部门按照职责分工，帮助送往医疗机构进行精神障碍诊断。").literalModel
    "核对《精神卫生法》第28条第1款规范：当地民政等有关部门—按照职责分工帮助送往医疗机构进行精神障碍诊断。"
    "仅核对第28条第1款该规范片段的逐条机器对照投影。"
    [.art28p1r1]

@[legal_model] def art28p1r1Mapping : LegalModel.EnumerationMapping art28p1r1Model :=
  art28p1r1Model.mapSingleExplicit "对查找不到近亲属的流浪乞讨疑似精神障碍患者，由当地民政等有关部门按照职责分工，帮助送往医疗机构进行精神障碍诊断" [.art28p1r1]

@[norm_projection] def art28p1r1Projection : LegalModel.EnumerationProjection art28p1r1Model :=
  art28p1r1Mapping.statement .duty "当地民政等有关部门"
    (decode := art28p1r1Mapping.decodeExact
      "按照职责分工帮助送往医疗机构进行精神障碍诊断"
      "对查找不到近亲属的流浪乞讨疑似精神障碍患者，由当地民政等有关部门按照职责分工，帮助送往医疗机构进行精神障碍诊断")
    (prerequisites := ["查找不到近亲属的流浪乞讨疑似精神障碍患者"])

@[legal_model] def art28p2r2Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 28 "2"
    "疑似精神障碍患者发生伤害自身、危害他人安全的行为，或者有伤害自身、危害他人安全的危险的，其近亲属、所在单位、当地公安机关应当立即采取措施予以制止，并将其送往医疗机构进行精神障碍诊断。").literalModel
    "核对《精神卫生法》第28条第2款规范：近亲属、所在单位、当地公安机关—应当立即采取措施予以制止，并将其送往医疗机构进行精神障碍诊断。"
    "仅核对第28条第2款该规范片段的逐条机器对照投影。"
    [.art28p2r2]

@[legal_model] def art28p2r2Mapping : LegalModel.EnumerationMapping art28p2r2Model :=
  art28p2r2Model.mapSingleExplicit "疑似精神障碍患者发生伤害自身、危害他人安全的行为，或者有伤害自身、危害他人安全的危险的，其近亲属、所在单位、当地公安机关应当立即采取措施予以制止，并将其送往医疗机构进行精神障碍诊断"
  [.art28p2r2]

@[norm_projection] def art28p2r2Projection : LegalModel.EnumerationProjection art28p2r2Model :=
  art28p2r2Mapping.statement .duty "近亲属、所在单位、当地公安机关"
    (decode := art28p2r2Mapping.decodeExact
      "应当立即采取措施予以制止，并将其送往医疗机构进行精神障碍诊断"
      "疑似精神障碍患者发生伤害自身、危害他人安全的行为，或者有伤害自身、危害他人安全的危险的，其近亲属、所在单位、当地公安机关应当立即采取措施予以制止，并将其送往医疗机构进行精神障碍诊断")
    (prerequisites := ["疑似精神障碍患者发生伤害自身、危害他人安全的行为，或者有伤害自身、危害他人安全的危险"])
    (proceduralTiming := some "立即")

@[legal_model] def art28p3r3Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 28 "3"
    "医疗机构接到送诊的疑似精神障碍患者，不得拒绝为其作出诊断。").literalModel
    "核对《精神卫生法》第28条第3款规范：医疗机构—不得拒绝为送诊的疑似精神障碍患者作出诊断。"
    "仅核对第28条第3款该规范片段的逐条机器对照投影。"
    [.art28p3r3]

@[legal_model] def art28p3r3Mapping : LegalModel.EnumerationMapping art28p3r3Model :=
  art28p3r3Model.mapSingleExplicit "医疗机构接到送诊的疑似精神障碍患者，不得拒绝为其作出诊断" [.art28p3r3]

@[norm_projection] def art28p3r3Projection : LegalModel.EnumerationProjection art28p3r3Model :=
  art28p3r3Mapping.statement .prohibition "医疗机构"
    (decode := art28p3r3Mapping.decodeExact
      "不得拒绝为送诊的疑似精神障碍患者作出诊断"
      "医疗机构接到送诊的疑似精神障碍患者，不得拒绝为其作出诊断")
    (prerequisites := ["接到送诊的疑似精神障碍患者"])

@[legal_model] def art28p1PrefixModel : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 28 "1"
    "除个人自行到医疗机构进行精神障碍诊断外，").literalModel
    "覆盖《精神卫生法》第28条第1款前置分句实质内容。"
    "补齐上游抽取未收录入引文的前置分句，确保本地原文零遗漏。"
    [.art28p1Prefix]

@[legal_model] def art28p1PrefixMapping : LegalModel.EnumerationMapping art28p1PrefixModel :=
  art28p1PrefixModel.mapSingleExplicit "除个人自行到医疗机构进行精神障碍诊断外" [.art28p1Prefix]

@[legal_model] def art29p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 29 "1"
    "精神障碍的诊断应当由精神科执业医师作出。").literalModel
    "核对《精神卫生法》第29条第1款规范：精神科执业医师—精神障碍的诊断应当由精神科执业医师作出。"
    "仅核对第29条第1款该规范片段的逐条机器对照投影。"
    [.art29p1r0]

@[legal_model] def art29p1r0Mapping : LegalModel.EnumerationMapping art29p1r0Model :=
  art29p1r0Model.mapSingleExplicit "精神障碍的诊断应当由精神科执业医师作出" [.art29p1r0]

@[norm_projection] def art29p1r0Projection : LegalModel.EnumerationProjection art29p1r0Model :=
  art29p1r0Mapping.statement .duty "精神科执业医师"
    (decode := art29p1r0Mapping.decodeExact
      "精神障碍的诊断应当由精神科执业医师作出"
      "精神障碍的诊断应当由精神科执业医师作出")
    (prerequisites := ["进行精神障碍诊断"])

@[legal_model] def art29p2r1Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 29 "2"
    "医疗机构接到依照本法第二十八条第二款规定送诊的疑似精神障碍患者，应当将其留院，立即指派精神科执业医师进行诊断，并及时出具诊断结论。").literalModel
    "核对《精神卫生法》第29条第2款规范：医疗机构—应当将患者留院，立即指派精神科执业医师进行诊断，并及时出具诊断结论。"
    "仅核对第29条第2款该规范片段的逐条机器对照投影。"
    [.art29p2r1]

@[legal_model] def art29p2r1Mapping : LegalModel.EnumerationMapping art29p2r1Model :=
  art29p2r1Model.mapSingleExplicit "医疗机构接到依照本法第二十八条第二款规定送诊的疑似精神障碍患者，应当将其留院，立即指派精神科执业医师进行诊断，并及时出具诊断结论" [.art29p2r1]

@[norm_projection] def art29p2r1Projection : LegalModel.EnumerationProjection art29p2r1Model :=
  art29p2r1Mapping.statement .duty "医疗机构"
    (decode := art29p2r1Mapping.decodeExact
      "应当将患者留院，立即指派精神科执业医师进行诊断，并及时出具诊断结论"
      "医疗机构接到依照本法第二十八条第二款规定送诊的疑似精神障碍患者，应当将其留院，立即指派精神科执业医师进行诊断，并及时出具诊断结论")
    (prerequisites := ["接到依照本法第二十八条第二款规定送诊的疑似精神障碍患者"])
    (proceduralTiming := some "立即")

@[legal_model] def art30p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 30 "1"
    "精神障碍的住院治疗实行自愿原则。").literalModel
    "核对《精神卫生法》第30条第1款规范：精神障碍的住院治疗—实行自愿原则。"
    "仅核对第30条第1款该规范片段的逐条机器对照投影。"
    [.art30p1r0]

@[legal_model] def art30p1r0Mapping : LegalModel.EnumerationMapping art30p1r0Model :=
  art30p1r0Model.mapSingleExplicit "精神障碍的住院治疗实行自愿原则" [.art30p1r0]

@[norm_projection] def art30p1r0Projection : LegalModel.EnumerationProjection art30p1r0Model :=
  art30p1r0Mapping.statement .purpose "精神障碍的住院治疗"
    (decode := art30p1r0Mapping.decodeExact
      "实行自愿原则"
      "精神障碍的住院治疗实行自愿原则")

@[legal_model] def art30p2r1Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 30 "2"
    "诊断结论、病情评估表明，就诊者为严重精神障碍患者并有下列情形之一的，应当对其实施住院治疗：").literalModel
    "核对《精神卫生法》第30条第2款规范：医疗机构—应当对严重精神障碍患者实施住院治疗。"
    "仅核对第30条第2款该规范片段的逐条机器对照投影。"
    [.art30p2r1]

@[legal_model] def art30p2r1Mapping : LegalModel.EnumerationMapping art30p2r1Model :=
  art30p2r1Model.mapSingleExplicit "诊断结论、病情评估表明，就诊者为严重精神障碍患者并有下列情形之一的，应当对其实施住院治疗" [.art30p2r1]

@[norm_projection] def art30p2r1Projection : LegalModel.EnumerationProjection art30p2r1Model :=
  art30p2r1Mapping.statement .duty "医疗机构"
    (decode := art30p2r1Mapping.decodeExact
      "应当对严重精神障碍患者实施住院治疗"
      "诊断结论、病情评估表明，就诊者为严重精神障碍患者并有下列情形之一的，应当对其实施住院治疗")
    (prerequisites := ["诊断结论、病情评估表明就诊者为严重精神障碍患者", "有已经发生伤害自身的行为或者有伤害自身的危险的情形，或者有已经发生危害他人安全的行为或者有危害他人安全的危险的情形"])

@[legal_model] def art30p2ItemsModel : LegalModel (List DiagnosisAdmissionNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 30 "2"
      "诊断结论、病情评估表明，就诊者为严重精神障碍患者并有下列情形之一的，应当对其实施住院治疗：\n（一）已经发生伤害自身的行为，或者有伤害自身的危险的；\n（二）已经发生危害他人安全的行为，或者有危害他人安全的危险的。")
    "完整映射《精神卫生法》第30条第2款所列各分项实质内容。"
    "逐项覆盖第30条第2款全部实质原文，不遗漏上游抽取未收录的分项。"
    [.art30p2_1, .art30p2_2]
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 30 "2.1" "（一）已经发生伤害自身的行为，或者有伤害自身的危险的；") "第30条第2.1项",
      .related (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 30 "2.2" "（二）已经发生危害他人安全的行为，或者有危害他人安全的危险的。") "第30条第2.2项"])

@[legal_model] def art30p2ItemsMapping : LegalModel.EnumerationMapping art30p2ItemsModel :=
  art30p2ItemsModel.mapAtoms [
    ("已经发生伤害自身的行为，或者有伤害自身的危险的", .art30p2_1),
    ("已经发生危害他人安全的行为，或者有危害他人安全的危险的", .art30p2_2)]

@[legal_model] def art31p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 31 "1"
    "精神障碍患者有本法第三十条第二款第一项情形的，经其监护人同意，医疗机构应当对患者实施住院治疗；").literalModel
    "核对《精神卫生法》第31条第1款规范：医疗机构—经监护人同意，应当对患者实施住院治疗。"
    "仅核对第31条第1款该规范片段的逐条机器对照投影。"
    [.art31p1r0]

@[legal_model] def art31p1r0Mapping : LegalModel.EnumerationMapping art31p1r0Model :=
  art31p1r0Model.mapSingleExplicit "精神障碍患者有本法第三十条第二款第一项情形的，经其监护人同意，医疗机构应当对患者实施住院治疗" [.art31p1r0]

@[norm_projection] def art31p1r0Projection : LegalModel.EnumerationProjection art31p1r0Model :=
  art31p1r0Mapping.statement .duty "医疗机构"
    (decode := art31p1r0Mapping.decodeExact
      "经监护人同意，应当对患者实施住院治疗"
      "精神障碍患者有本法第三十条第二款第一项情形的，经其监护人同意，医疗机构应当对患者实施住院治疗")
    (prerequisites := ["精神障碍患者有本法第三十条第二款第一项情形", "监护人同意"])

@[legal_model] def art31p1r1Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 31 "1"
    "监护人不同意的，医疗机构不得对患者实施住院治疗。").literalModel
    "核对《精神卫生法》第31条第1款规范：医疗机构—不得对患者实施住院治疗。"
    "仅核对第31条第1款该规范片段的逐条机器对照投影。"
    [.art31p1r1]

@[legal_model] def art31p1r1Mapping : LegalModel.EnumerationMapping art31p1r1Model :=
  art31p1r1Model.mapSingleExplicit "监护人不同意的，医疗机构不得对患者实施住院治疗" [.art31p1r1]

@[norm_projection] def art31p1r1Projection : LegalModel.EnumerationProjection art31p1r1Model :=
  art31p1r1Mapping.statement .prohibition "医疗机构"
    (decode := art31p1r1Mapping.decodeExact
      "不得对患者实施住院治疗"
      "监护人不同意的，医疗机构不得对患者实施住院治疗")
    (prerequisites := ["精神障碍患者有本法第三十条第二款第一项情形", "监护人不同意"])

@[legal_model] def art31p1r2Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 31 "1"
    "监护人应当对在家居住的患者做好看护管理。").literalModel
    "核对《精神卫生法》第31条第1款规范：监护人—应当对在家居住的患者做好看护管理。"
    "仅核对第31条第1款该规范片段的逐条机器对照投影。"
    [.art31p1r2]

@[legal_model] def art31p1r2Mapping : LegalModel.EnumerationMapping art31p1r2Model :=
  art31p1r2Model.mapSingleExplicit "监护人应当对在家居住的患者做好看护管理" [.art31p1r2]

@[norm_projection] def art31p1r2Projection : LegalModel.EnumerationProjection art31p1r2Model :=
  art31p1r2Mapping.statement .duty "监护人"
    (decode := art31p1r2Mapping.decodeExact
      "应当对在家居住的患者做好看护管理"
      "监护人应当对在家居住的患者做好看护管理")
    (prerequisites := ["患者在家居住"])

@[legal_model] def art32p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 32 "1"
    "精神障碍患者有本法第三十条第二款第二项情形，患者或者其监护人对需要住院治疗的诊断结论有异议，不同意对患者实施住院治疗的，可以要求再次诊断和鉴定。").literalModel
    "核对《精神卫生法》第32条第1款规范：精神障碍患者或者其监护人—可以要求再次诊断和鉴定。"
    "仅核对第32条第1款该规范片段的逐条机器对照投影。"
    [.art32p1r0]

@[legal_model] def art32p1r0Mapping : LegalModel.EnumerationMapping art32p1r0Model :=
  art32p1r0Model.mapSingleExplicit "精神障碍患者有本法第三十条第二款第二项情形，患者或者其监护人对需要住院治疗的诊断结论有异议，不同意对患者实施住院治疗的，可以要求再次诊断和鉴定"
  [.art32p1r0]

@[norm_projection] def art32p1r0Projection : LegalModel.EnumerationProjection art32p1r0Model :=
  art32p1r0Mapping.statement .permission "精神障碍患者或者其监护人"
    (decode := art32p1r0Mapping.decodeExact
      "可以要求再次诊断和鉴定"
      "精神障碍患者有本法第三十条第二款第二项情形，患者或者其监护人对需要住院治疗的诊断结论有异议，不同意对患者实施住院治疗的，可以要求再次诊断和鉴定")
    (prerequisites := ["患者有本法第三十条第二款第二项情形", "对需要住院治疗的诊断结论有异议", "不同意对患者实施住院治疗"])

@[legal_model] def art32p2r1Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 32 "2"
    "依照前款规定要求再次诊断的，应当自收到诊断结论之日起三日内向原医疗机构或者其他具有合法资质的医疗机构提出。").literalModel
    "核对《精神卫生法》第32条第2款规范：要求再次诊断的患者或者其监护人—应当自收到诊断结论之日起三日内向原医疗机构或者其他具有合法资质的医疗机构提出再次诊断要求。"
    "仅核对第32条第2款该规范片段的逐条机器对照投影。"
    [.art32p2r1]

@[legal_model] def art32p2r1Mapping : LegalModel.EnumerationMapping art32p2r1Model :=
  art32p2r1Model.mapSingleExplicit "依照前款规定要求再次诊断的，应当自收到诊断结论之日起三日内向原医疗机构或者其他具有合法资质的医疗机构提出" [.art32p2r1]

@[norm_projection] def art32p2r1Projection : LegalModel.EnumerationProjection art32p2r1Model :=
  art32p2r1Mapping.statement .procedure "要求再次诊断的患者或者其监护人"
    (decode := art32p2r1Mapping.decodeExact
      "应当自收到诊断结论之日起三日内向原医疗机构或者其他具有合法资质的医疗机构提出再次诊断要求"
      "依照前款规定要求再次诊断的，应当自收到诊断结论之日起三日内向原医疗机构或者其他具有合法资质的医疗机构提出")
    (prerequisites := ["依照前款规定要求再次诊断"])
    (proceduralTiming := some "自收到诊断结论之日起三日内")
    (quantityConstraint := some "三日")

@[legal_model] def art32p2r2Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 32 "2"
    "承担再次诊断的医疗机构应当在接到再次诊断要求后指派二名初次诊断医师以外的精神科执业医师进行再次诊断，并及时出具再次诊断结论。").literalModel
    "核对《精神卫生法》第32条第2款规范：承担再次诊断的医疗机构—应当在接到再次诊断要求后指派二名初次诊断医师以外的精神科执业医师进行再次诊断，并及时出具再次诊断结论。"
    "仅核对第32条第2款该规范片段的逐条机器对照投影。"
    [.art32p2r2]

@[legal_model] def art32p2r2Mapping : LegalModel.EnumerationMapping art32p2r2Model :=
  art32p2r2Model.mapSingleExplicit "承担再次诊断的医疗机构应当在接到再次诊断要求后指派二名初次诊断医师以外的精神科执业医师进行再次诊断，并及时出具再次诊断结论" [.art32p2r2]

@[norm_projection] def art32p2r2Projection : LegalModel.EnumerationProjection art32p2r2Model :=
  art32p2r2Mapping.statement .duty "承担再次诊断的医疗机构"
    (decode := art32p2r2Mapping.decodeExact
      "应当在接到再次诊断要求后指派二名初次诊断医师以外的精神科执业医师进行再次诊断，并及时出具再次诊断结论"
      "承担再次诊断的医疗机构应当在接到再次诊断要求后指派二名初次诊断医师以外的精神科执业医师进行再次诊断，并及时出具再次诊断结论")
    (prerequisites := ["接到再次诊断要求"])
    (quantityConstraint := some "二名")

@[legal_model] def art32p2r3Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 32 "2"
    "承担再次诊断的执业医师应当到收治患者的医疗机构面见、询问患者，该医疗机构应当予以配合。").literalModel
    "核对《精神卫生法》第32条第2款规范：承担再次诊断的执业医师—应当到收治患者的医疗机构面见、询问患者。"
    "仅核对第32条第2款该规范片段的逐条机器对照投影。"
    [.art32p2r3]

@[legal_model] def art32p2r3Mapping : LegalModel.EnumerationMapping art32p2r3Model :=
  art32p2r3Model.mapSingleExplicit "承担再次诊断的执业医师应当到收治患者的医疗机构面见、询问患者，该医疗机构应当予以配合" [.art32p2r3]

@[norm_projection] def art32p2r3Projection : LegalModel.EnumerationProjection art32p2r3Model :=
  art32p2r3Mapping.statement .duty "承担再次诊断的执业医师"
    (decode := art32p2r3Mapping.decodeExact
      "应当到收治患者的医疗机构面见、询问患者"
      "承担再次诊断的执业医师应当到收治患者的医疗机构面见、询问患者，该医疗机构应当予以配合")
    (prerequisites := ["进行再次诊断"])

@[legal_model] def art32p2r4Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 32 "2"
    "该医疗机构应当予以配合。").literalModel
    "核对《精神卫生法》第32条第2款规范：收治患者的医疗机构—应当予以配合。"
    "仅核对第32条第2款该规范片段的逐条机器对照投影。"
    [.art32p2r4]

@[legal_model] def art32p2r4Mapping : LegalModel.EnumerationMapping art32p2r4Model :=
  art32p2r4Model.mapSingleExplicit "该医疗机构应当予以配合" [.art32p2r4]

@[norm_projection] def art32p2r4Projection : LegalModel.EnumerationProjection art32p2r4Model :=
  art32p2r4Mapping.statement .duty "收治患者的医疗机构"
    (decode := art32p2r4Mapping.decodeExact
      "应当予以配合"
      "该医疗机构应当予以配合")
    (prerequisites := ["再次诊断执业医师面见、询问患者"])

@[legal_model] def art32p3r5Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 32 "3"
    "对再次诊断结论有异议的，可以自主委托依法取得执业资质的鉴定机构进行精神障碍医学鉴定；").literalModel
    "核对《精神卫生法》第32条第3款规范：对再次诊断结论有异议的患者或者其监护人—可以自主委托依法取得执业资质的鉴定机构进行精神障碍医学鉴定。"
    "仅核对第32条第3款该规范片段的逐条机器对照投影。"
    [.art32p3r5]

@[legal_model] def art32p3r5Mapping : LegalModel.EnumerationMapping art32p3r5Model :=
  art32p3r5Model.mapSingleExplicit "对再次诊断结论有异议的，可以自主委托依法取得执业资质的鉴定机构进行精神障碍医学鉴定" [.art32p3r5]

@[norm_projection] def art32p3r5Projection : LegalModel.EnumerationProjection art32p3r5Model :=
  art32p3r5Mapping.statement .permission "对再次诊断结论有异议的患者或者其监护人"
    (decode := art32p3r5Mapping.decodeExact
      "可以自主委托依法取得执业资质的鉴定机构进行精神障碍医学鉴定"
      "对再次诊断结论有异议的，可以自主委托依法取得执业资质的鉴定机构进行精神障碍医学鉴定")
    (prerequisites := ["对再次诊断结论有异议"])

@[legal_model] def art32p3r6Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 32 "3"
    "医疗机构应当公示经公告的鉴定机构名单和联系方式。").literalModel
    "核对《精神卫生法》第32条第3款规范：医疗机构—应当公示经公告的鉴定机构名单和联系方式。"
    "仅核对第32条第3款该规范片段的逐条机器对照投影。"
    [.art32p3r6]

@[legal_model] def art32p3r6Mapping : LegalModel.EnumerationMapping art32p3r6Model :=
  art32p3r6Model.mapSingleExplicit "医疗机构应当公示经公告的鉴定机构名单和联系方式" [.art32p3r6]

@[norm_projection] def art32p3r6Projection : LegalModel.EnumerationProjection art32p3r6Model :=
  art32p3r6Mapping.statement .duty "医疗机构"
    (decode := art32p3r6Mapping.decodeExact
      "应当公示经公告的鉴定机构名单和联系方式"
      "医疗机构应当公示经公告的鉴定机构名单和联系方式")

@[legal_model] def art32p3r7Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 32 "3"
    "接受委托的鉴定机构应当指定本机构具有该鉴定事项执业资格的二名以上鉴定人共同进行鉴定，并及时出具鉴定报告。").literalModel
    "核对《精神卫生法》第32条第3款规范：接受委托的鉴定机构—应当指定本机构具有该鉴定事项执业资格的二名以上鉴定人共同进行鉴定，并及时出具鉴定报告。"
    "仅核对第32条第3款该规范片段的逐条机器对照投影。"
    [.art32p3r7]

@[legal_model] def art32p3r7Mapping : LegalModel.EnumerationMapping art32p3r7Model :=
  art32p3r7Model.mapSingleExplicit "接受委托的鉴定机构应当指定本机构具有该鉴定事项执业资格的二名以上鉴定人共同进行鉴定，并及时出具鉴定报告" [.art32p3r7]

@[norm_projection] def art32p3r7Projection : LegalModel.EnumerationProjection art32p3r7Model :=
  art32p3r7Mapping.statement .duty "接受委托的鉴定机构"
    (decode := art32p3r7Mapping.decodeExact
      "应当指定本机构具有该鉴定事项执业资格的二名以上鉴定人共同进行鉴定，并及时出具鉴定报告"
      "接受委托的鉴定机构应当指定本机构具有该鉴定事项执业资格的二名以上鉴定人共同进行鉴定，并及时出具鉴定报告")
    (prerequisites := ["接受委托进行精神障碍医学鉴定"])
    (quantityConstraint := some "二名以上")

@[legal_model] def art33p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 33 "1"
    "鉴定人应当到收治精神障碍患者的医疗机构面见、询问患者，该医疗机构应当予以配合。").literalModel
    "核对《精神卫生法》第33条第1款规范：鉴定人—应当到收治精神障碍患者的医疗机构面见、询问患者。"
    "仅核对第33条第1款该规范片段的逐条机器对照投影。"
    [.art33p1r0]

@[legal_model] def art33p1r0Mapping : LegalModel.EnumerationMapping art33p1r0Model :=
  art33p1r0Model.mapSingleExplicit "鉴定人应当到收治精神障碍患者的医疗机构面见、询问患者，该医疗机构应当予以配合" [.art33p1r0]

@[norm_projection] def art33p1r0Projection : LegalModel.EnumerationProjection art33p1r0Model :=
  art33p1r0Mapping.statement .duty "鉴定人"
    (decode := art33p1r0Mapping.decodeExact
      "应当到收治精神障碍患者的医疗机构面见、询问患者"
      "鉴定人应当到收治精神障碍患者的医疗机构面见、询问患者，该医疗机构应当予以配合")
    (prerequisites := ["进行精神障碍医学鉴定"])

@[legal_model] def art33p1r1Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 33 "1"
    "该医疗机构应当予以配合。").literalModel
    "核对《精神卫生法》第33条第1款规范：收治精神障碍患者的医疗机构—应当予以配合。"
    "仅核对第33条第1款该规范片段的逐条机器对照投影。"
    [.art33p1r1]

@[legal_model] def art33p1r1Mapping : LegalModel.EnumerationMapping art33p1r1Model :=
  art33p1r1Model.mapSingleExplicit "该医疗机构应当予以配合" [.art33p1r1]

@[norm_projection] def art33p1r1Projection : LegalModel.EnumerationProjection art33p1r1Model :=
  art33p1r1Mapping.statement .duty "收治精神障碍患者的医疗机构"
    (decode := art33p1r1Mapping.decodeExact
      "应当予以配合"
      "该医疗机构应当予以配合")
    (prerequisites := ["鉴定人面见、询问患者"])

@[legal_model] def art33p2r2Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 33 "2"
    "鉴定人本人或者其近亲属与鉴定事项有利害关系，可能影响其独立、客观、公正进行鉴定的，应当回避。").literalModel
    "核对《精神卫生法》第33条第2款规范：鉴定人—应当回避。"
    "仅核对第33条第2款该规范片段的逐条机器对照投影。"
    [.art33p2r2]

@[legal_model] def art33p2r2Mapping : LegalModel.EnumerationMapping art33p2r2Model :=
  art33p2r2Model.mapSingleExplicit "鉴定人本人或者其近亲属与鉴定事项有利害关系，可能影响其独立、客观、公正进行鉴定的，应当回避" [.art33p2r2]

@[norm_projection] def art33p2r2Projection : LegalModel.EnumerationProjection art33p2r2Model :=
  art33p2r2Mapping.statement .duty "鉴定人"
    (decode := art33p2r2Mapping.decodeExact
      "应当回避"
      "鉴定人本人或者其近亲属与鉴定事项有利害关系，可能影响其独立、客观、公正进行鉴定的，应当回避")
    (prerequisites := ["鉴定人本人或者其近亲属与鉴定事项有利害关系，可能影响其独立、客观、公正进行鉴定"])

@[legal_model] def art34p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 34 "1"
    "鉴定机构、鉴定人应当遵守有关法律、法规、规章的规定，尊重科学，恪守职业道德，按照精神障碍鉴定的实施程序、技术方法和操作规范，依法独立进行鉴定，出具客观、公正的鉴定报告。").literalModel
    "核对《精神卫生法》第34条第1款规范：鉴定机构、鉴定人—应当遵守有关法律、法规、规章的规定，尊重科学，恪守职业道德，按照精神障碍鉴定的实施程序、技术方法和操作规范，依法独立进行鉴定，出具客观、公正的鉴定报告。"
    "仅核对第34条第1款该规范片段的逐条机器对照投影。"
    [.art34p1r0]

@[legal_model] def art34p1r0Mapping : LegalModel.EnumerationMapping art34p1r0Model :=
  art34p1r0Model.mapSingleExplicit "鉴定机构、鉴定人应当遵守有关法律、法规、规章的规定，尊重科学，恪守职业道德，按照精神障碍鉴定的实施程序、技术方法和操作规范，依法独立进行鉴定，出具客观、公正的鉴定报告"
  [.art34p1r0]

@[norm_projection] def art34p1r0Projection : LegalModel.EnumerationProjection art34p1r0Model :=
  art34p1r0Mapping.statement .duty "鉴定机构、鉴定人"
    (decode := art34p1r0Mapping.decodeExact
      "应当遵守有关法律、法规、规章的规定，尊重科学，恪守职业道德，按照精神障碍鉴定的实施程序、技术方法和操作规范，依法独立进行鉴定，出具客观、公正的鉴定报告"
      "鉴定机构、鉴定人应当遵守有关法律、法规、规章的规定，尊重科学，恪守职业道德，按照精神障碍鉴定的实施程序、技术方法和操作规范，依法独立进行鉴定，出具客观、公正的鉴定报告")
    (prerequisites := ["进行精神障碍鉴定"])

@[legal_model] def art34p2r1Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 34 "2"
    "鉴定人应当对鉴定过程进行实时记录并签名。").literalModel
    "核对《精神卫生法》第34条第2款规范：鉴定人—应当对鉴定过程进行实时记录并签名。"
    "仅核对第34条第2款该规范片段的逐条机器对照投影。"
    [.art34p2r1]

@[legal_model] def art34p2r1Mapping : LegalModel.EnumerationMapping art34p2r1Model :=
  art34p2r1Model.mapSingleExplicit "鉴定人应当对鉴定过程进行实时记录并签名" [.art34p2r1]

@[norm_projection] def art34p2r1Projection : LegalModel.EnumerationProjection art34p2r1Model :=
  art34p2r1Mapping.statement .duty "鉴定人"
    (decode := art34p2r1Mapping.decodeExact
      "应当对鉴定过程进行实时记录并签名"
      "鉴定人应当对鉴定过程进行实时记录并签名")
    (prerequisites := ["进行鉴定"])
    (proceduralTiming := some "实时")

@[legal_model] def art34p2r2Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 34 "2"
    "记录的内容应当真实、客观、准确、完整，记录的文本或者声像载体应当妥善保存。").literalModel
    "核对《精神卫生法》第34条第2款规范：鉴定人—记录的内容应当真实、客观、准确、完整，记录的文本或者声像载体应当妥善保存。"
    "仅核对第34条第2款该规范片段的逐条机器对照投影。"
    [.art34p2r2]

@[legal_model] def art34p2r2Mapping : LegalModel.EnumerationMapping art34p2r2Model :=
  art34p2r2Model.mapSingleExplicit "记录的内容应当真实、客观、准确、完整，记录的文本或者声像载体应当妥善保存" [.art34p2r2]

@[norm_projection] def art34p2r2Projection : LegalModel.EnumerationProjection art34p2r2Model :=
  art34p2r2Mapping.statement .duty "鉴定人"
    (decode := art34p2r2Mapping.decodeExact
      "记录的内容应当真实、客观、准确、完整，记录的文本或者声像载体应当妥善保存"
      "记录的内容应当真实、客观、准确、完整，记录的文本或者声像载体应当妥善保存")

@[legal_model] def art35p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 35 "1"
    "再次诊断结论或者鉴定报告表明，不能确定就诊者为严重精神障碍患者，或者患者不需要住院治疗的，医疗机构不得对其实施住院治疗。").literalModel
    "核对《精神卫生法》第35条第1款规范：医疗机构—不得对患者实施住院治疗。"
    "仅核对第35条第1款该规范片段的逐条机器对照投影。"
    [.art35p1r0]

@[legal_model] def art35p1r0Mapping : LegalModel.EnumerationMapping art35p1r0Model :=
  art35p1r0Model.mapSingleExplicit "再次诊断结论或者鉴定报告表明，不能确定就诊者为严重精神障碍患者，或者患者不需要住院治疗的，医疗机构不得对其实施住院治疗" [.art35p1r0]

@[norm_projection] def art35p1r0Projection : LegalModel.EnumerationProjection art35p1r0Model :=
  art35p1r0Mapping.statement .prohibition "医疗机构"
    (decode := art35p1r0Mapping.decodeExact
      "不得对患者实施住院治疗"
      "再次诊断结论或者鉴定报告表明，不能确定就诊者为严重精神障碍患者，或者患者不需要住院治疗的，医疗机构不得对其实施住院治疗")
    (prerequisites := ["再次诊断结论或者鉴定报告表明不能确定就诊者为严重精神障碍患者，或者患者不需要住院治疗"])

@[legal_model] def art35p2r1Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 35 "2"
    "再次诊断结论或者鉴定报告表明，精神障碍患者有本法第三十条第二款第二项情形的，其监护人应当同意对患者实施住院治疗。").literalModel
    "核对《精神卫生法》第35条第2款规范：监护人—应当同意对患者实施住院治疗。"
    "仅核对第35条第2款该规范片段的逐条机器对照投影。"
    [.art35p2r1]

@[legal_model] def art35p2r1Mapping : LegalModel.EnumerationMapping art35p2r1Model :=
  art35p2r1Model.mapSingleExplicit "再次诊断结论或者鉴定报告表明，精神障碍患者有本法第三十条第二款第二项情形的，其监护人应当同意对患者实施住院治疗" [.art35p2r1]

@[norm_projection] def art35p2r1Projection : LegalModel.EnumerationProjection art35p2r1Model :=
  art35p2r1Mapping.statement .duty "监护人"
    (decode := art35p2r1Mapping.decodeExact
      "应当同意对患者实施住院治疗"
      "再次诊断结论或者鉴定报告表明，精神障碍患者有本法第三十条第二款第二项情形的，其监护人应当同意对患者实施住院治疗")
    (prerequisites := ["再次诊断结论或者鉴定报告表明精神障碍患者有本法第三十条第二款第二项情形"])

@[legal_model] def art35p2r2Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 35 "2"
    "监护人阻碍实施住院治疗或者患者擅自脱离住院治疗的，可以由公安机关协助医疗机构采取措施对患者实施住院治疗。").literalModel
    "核对《精神卫生法》第35条第2款规范：公安机关—可以协助医疗机构采取措施对患者实施住院治疗。"
    "仅核对第35条第2款该规范片段的逐条机器对照投影。"
    [.art35p2r2]

@[legal_model] def art35p2r2Mapping : LegalModel.EnumerationMapping art35p2r2Model :=
  art35p2r2Model.mapSingleExplicit "监护人阻碍实施住院治疗或者患者擅自脱离住院治疗的，可以由公安机关协助医疗机构采取措施对患者实施住院治疗" [.art35p2r2]

@[norm_projection] def art35p2r2Projection : LegalModel.EnumerationProjection art35p2r2Model :=
  art35p2r2Mapping.statement .permission "公安机关"
    (decode := art35p2r2Mapping.decodeExact
      "可以协助医疗机构采取措施对患者实施住院治疗"
      "监护人阻碍实施住院治疗或者患者擅自脱离住院治疗的，可以由公安机关协助医疗机构采取措施对患者实施住院治疗")
    (prerequisites := ["监护人阻碍实施住院治疗或者患者擅自脱离住院治疗"])

@[legal_model] def art35p3r3Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 35 "3"
    "在相关机构出具再次诊断结论、鉴定报告前，收治精神障碍患者的医疗机构应当按照诊疗规范的要求对患者实施住院治疗。").literalModel
    "核对《精神卫生法》第35条第3款规范：收治精神障碍患者的医疗机构—应当按照诊疗规范的要求对患者实施住院治疗。"
    "仅核对第35条第3款该规范片段的逐条机器对照投影。"
    [.art35p3r3]

@[legal_model] def art35p3r3Mapping : LegalModel.EnumerationMapping art35p3r3Model :=
  art35p3r3Model.mapSingleExplicit "在相关机构出具再次诊断结论、鉴定报告前，收治精神障碍患者的医疗机构应当按照诊疗规范的要求对患者实施住院治疗" [.art35p3r3]

@[norm_projection] def art35p3r3Projection : LegalModel.EnumerationProjection art35p3r3Model :=
  art35p3r3Mapping.statement .duty "收治精神障碍患者的医疗机构"
    (decode := art35p3r3Mapping.decodeExact
      "应当按照诊疗规范的要求对患者实施住院治疗"
      "在相关机构出具再次诊断结论、鉴定报告前，收治精神障碍患者的医疗机构应当按照诊疗规范的要求对患者实施住院治疗")
    (prerequisites := ["在相关机构出具再次诊断结论、鉴定报告前"])

@[legal_model] def art36p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 36 "1"
    "诊断结论表明需要住院治疗的精神障碍患者，本人没有能力办理住院手续的，由其监护人办理住院手续；").literalModel
    "核对《精神卫生法》第36条第1款规范：监护人—办理住院手续。"
    "仅核对第36条第1款该规范片段的逐条机器对照投影。"
    [.art36p1r0]

@[legal_model] def art36p1r0Mapping : LegalModel.EnumerationMapping art36p1r0Model :=
  art36p1r0Model.mapSingleExplicit "诊断结论表明需要住院治疗的精神障碍患者，本人没有能力办理住院手续的，由其监护人办理住院手续" [.art36p1r0]

@[norm_projection] def art36p1r0Projection : LegalModel.EnumerationProjection art36p1r0Model :=
  art36p1r0Mapping.statement .duty "监护人"
    (decode := art36p1r0Mapping.decodeExact
      "办理住院手续"
      "诊断结论表明需要住院治疗的精神障碍患者，本人没有能力办理住院手续的，由其监护人办理住院手续")
    (prerequisites := ["诊断结论表明需要住院治疗的精神障碍患者", "本人没有能力办理住院手续"])

@[legal_model] def art36p1r1Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 36 "1"
    "患者属于查找不到监护人的流浪乞讨人员的，由送诊的有关部门办理住院手续。").literalModel
    "核对《精神卫生法》第36条第1款规范：送诊的有关部门—办理住院手续。"
    "仅核对第36条第1款该规范片段的逐条机器对照投影。"
    [.art36p1r1]

@[legal_model] def art36p1r1Mapping : LegalModel.EnumerationMapping art36p1r1Model :=
  art36p1r1Model.mapSingleExplicit "患者属于查找不到监护人的流浪乞讨人员的，由送诊的有关部门办理住院手续" [.art36p1r1]

@[norm_projection] def art36p1r1Projection : LegalModel.EnumerationProjection art36p1r1Model :=
  art36p1r1Mapping.statement .duty "送诊的有关部门"
    (decode := art36p1r1Mapping.decodeExact
      "办理住院手续"
      "患者属于查找不到监护人的流浪乞讨人员的，由送诊的有关部门办理住院手续")
    (prerequisites := ["患者属于查找不到监护人的流浪乞讨人员"])

@[legal_model] def art36p2r2Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 36 "2"
    "精神障碍患者有本法第三十条第二款第二项情形，其监护人不办理住院手续的，由患者所在单位、村民委员会或者居民委员会办理住院手续，并由医疗机构在患者病历中予以记录。").literalModel
    "核对《精神卫生法》第36条第2款规范：患者所在单位、村民委员会或者居民委员会—办理住院手续。"
    "仅核对第36条第2款该规范片段的逐条机器对照投影。"
    [.art36p2r2]

@[legal_model] def art36p2r2Mapping : LegalModel.EnumerationMapping art36p2r2Model :=
  art36p2r2Model.mapSingleExplicit "精神障碍患者有本法第三十条第二款第二项情形，其监护人不办理住院手续的，由患者所在单位、村民委员会或者居民委员会办理住院手续，并由医疗机构在患者病历中予以记录"
  [.art36p2r2]

@[norm_projection] def art36p2r2Projection : LegalModel.EnumerationProjection art36p2r2Model :=
  art36p2r2Mapping.statement .duty "患者所在单位、村民委员会或者居民委员会"
    (decode := art36p2r2Mapping.decodeExact
      "办理住院手续"
      "精神障碍患者有本法第三十条第二款第二项情形，其监护人不办理住院手续的，由患者所在单位、村民委员会或者居民委员会办理住院手续，并由医疗机构在患者病历中予以记录")
    (prerequisites := ["精神障碍患者有本法第三十条第二款第二项情形", "监护人不办理住院手续"])

@[legal_model] def art36p2r3Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 36 "2"
    "并由医疗机构在患者病历中予以记录。").literalModel
    "核对《精神卫生法》第36条第2款规范：医疗机构—在患者病历中予以记录。"
    "仅核对第36条第2款该规范片段的逐条机器对照投影。"
    [.art36p2r3]

@[legal_model] def art36p2r3Mapping : LegalModel.EnumerationMapping art36p2r3Model :=
  art36p2r3Model.mapSingleExplicit "并由医疗机构在患者病历中予以记录" [.art36p2r3]

@[norm_projection] def art36p2r3Projection : LegalModel.EnumerationProjection art36p2r3Model :=
  art36p2r3Mapping.statement .duty "医疗机构"
    (decode := art36p2r3Mapping.decodeExact
      "在患者病历中予以记录"
      "并由医疗机构在患者病历中予以记录")
    (prerequisites := ["患者所在单位、村民委员会或者居民委员会办理住院手续"])

@[legal_model] def art37p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 37 "1"
    "医疗机构及其医务人员应当将精神障碍患者在诊断、治疗过程中享有的权利，告知患者或者其监护人。").literalModel
    "核对《精神卫生法》第37条第1款规范：医疗机构及其医务人员—将精神障碍患者在诊断、治疗过程中享有的权利告知患者或者其监护人。"
    "仅核对第37条第1款该规范片段的逐条机器对照投影。"
    [.art37p1r0]

@[legal_model] def art37p1r0Mapping : LegalModel.EnumerationMapping art37p1r0Model :=
  art37p1r0Model.mapSingleExplicit "医疗机构及其医务人员应当将精神障碍患者在诊断、治疗过程中享有的权利，告知患者或者其监护人" [.art37p1r0]

@[norm_projection] def art37p1r0Projection : LegalModel.EnumerationProjection art37p1r0Model :=
  art37p1r0Mapping.statement .duty "医疗机构及其医务人员"
    (decode := art37p1r0Mapping.decodeExact
      "将精神障碍患者在诊断、治疗过程中享有的权利告知患者或者其监护人"
      "医疗机构及其医务人员应当将精神障碍患者在诊断、治疗过程中享有的权利，告知患者或者其监护人")
    (prerequisites := ["在诊断、治疗过程中"])

@[legal_model] def art38p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 38 "1"
    "医疗机构应当配备适宜的设施、设备，保护就诊和住院治疗的精神障碍患者的人身安全，防止其受到伤害，并为住院患者创造尽可能接近正常生活的环境和条件。").literalModel
    "核对《精神卫生法》第38条第1款规范：医疗机构—配备适宜的设施、设备，保护就诊和住院治疗的精神障碍患者的人身安全，防止其受到伤害，并为住院患者创造尽可能接近正常生活的环境和条件。"
    "仅核对第38条第1款该规范片段的逐条机器对照投影。"
    [.art38p1r0]

@[legal_model] def art38p1r0Mapping : LegalModel.EnumerationMapping art38p1r0Model :=
  art38p1r0Model.mapSingleExplicit "医疗机构应当配备适宜的设施、设备，保护就诊和住院治疗的精神障碍患者的人身安全，防止其受到伤害，并为住院患者创造尽可能接近正常生活的环境和条件"
  [.art38p1r0]

@[norm_projection] def art38p1r0Projection : LegalModel.EnumerationProjection art38p1r0Model :=
  art38p1r0Mapping.statement .duty "医疗机构"
    (decode := art38p1r0Mapping.decodeExact
      "配备适宜的设施、设备，保护就诊和住院治疗的精神障碍患者的人身安全，防止其受到伤害，并为住院患者创造尽可能接近正常生活的环境和条件"
      "医疗机构应当配备适宜的设施、设备，保护就诊和住院治疗的精神障碍患者的人身安全，防止其受到伤害，并为住院患者创造尽可能接近正常生活的环境和条件")

@[legal_model] def art39p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 39 "1"
    "医疗机构及其医务人员应当遵循精神障碍诊断标准和治疗规范，制定治疗方案，并向精神障碍患者或者其监护人告知治疗方案和治疗方法、目的以及可能产生的后果。").literalModel
    "核对《精神卫生法》第39条第1款规范：医疗机构及其医务人员—遵循精神障碍诊断标准和治疗规范，制定治疗方案，并向精神障碍患者或者其监护人告知治疗方案和治疗方法、目的以及可能产生的后果。"
    "仅核对第39条第1款该规范片段的逐条机器对照投影。"
    [.art39p1r0]

@[legal_model] def art39p1r0Mapping : LegalModel.EnumerationMapping art39p1r0Model :=
  art39p1r0Model.mapSingleExplicit "医疗机构及其医务人员应当遵循精神障碍诊断标准和治疗规范，制定治疗方案，并向精神障碍患者或者其监护人告知治疗方案和治疗方法、目的以及可能产生的后果"
  [.art39p1r0]

@[norm_projection] def art39p1r0Projection : LegalModel.EnumerationProjection art39p1r0Model :=
  art39p1r0Mapping.statement .duty "医疗机构及其医务人员"
    (decode := art39p1r0Mapping.decodeExact
      "遵循精神障碍诊断标准和治疗规范，制定治疗方案，并向精神障碍患者或者其监护人告知治疗方案和治疗方法、目的以及可能产生的后果"
      "医疗机构及其医务人员应当遵循精神障碍诊断标准和治疗规范，制定治疗方案，并向精神障碍患者或者其监护人告知治疗方案和治疗方法、目的以及可能产生的后果")

@[legal_model] def art40p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 40 "1"
    "精神障碍患者在医疗机构内发生或者将要发生伤害自身、危害他人安全、扰乱医疗秩序的行为，医疗机构及其医务人员在没有其他可替代措施的情况下，可以实施约束、隔离等保护性医疗措施。").literalModel
    "核对《精神卫生法》第40条第1款规范：医疗机构及其医务人员—实施约束、隔离等保护性医疗措施。"
    "仅核对第40条第1款该规范片段的逐条机器对照投影。"
    [.art40p1r0]

@[legal_model] def art40p1r0Mapping : LegalModel.EnumerationMapping art40p1r0Model :=
  art40p1r0Model.mapSingleExplicit "精神障碍患者在医疗机构内发生或者将要发生伤害自身、危害他人安全、扰乱医疗秩序的行为，医疗机构及其医务人员在没有其他可替代措施的情况下，可以实施约束、隔离等保护性医疗措施"
  [.art40p1r0]

@[norm_projection] def art40p1r0Projection : LegalModel.EnumerationProjection art40p1r0Model :=
  art40p1r0Mapping.statement .permission "医疗机构及其医务人员"
    (decode := art40p1r0Mapping.decodeExact
      "实施约束、隔离等保护性医疗措施"
      "精神障碍患者在医疗机构内发生或者将要发生伤害自身、危害他人安全、扰乱医疗秩序的行为，医疗机构及其医务人员在没有其他可替代措施的情况下，可以实施约束、隔离等保护性医疗措施")
    (prerequisites := ["精神障碍患者在医疗机构内发生或者将要发生伤害自身、危害他人安全、扰乱医疗秩序的行为", "没有其他可替代措施"])

@[legal_model] def art40p1r1Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 40 "1"
    "实施保护性医疗措施应当遵循诊断标准和治疗规范，并在实施后告知患者的监护人。").literalModel
    "核对《精神卫生法》第40条第1款规范：医疗机构及其医务人员—实施保护性医疗措施应当遵循诊断标准和治疗规范，并在实施后告知患者的监护人。"
    "仅核对第40条第1款该规范片段的逐条机器对照投影。"
    [.art40p1r1]

@[legal_model] def art40p1r1Mapping : LegalModel.EnumerationMapping art40p1r1Model :=
  art40p1r1Model.mapSingleExplicit "实施保护性医疗措施应当遵循诊断标准和治疗规范，并在实施后告知患者的监护人" [.art40p1r1]

@[norm_projection] def art40p1r1Projection : LegalModel.EnumerationProjection art40p1r1Model :=
  art40p1r1Mapping.statement .duty "医疗机构及其医务人员"
    (decode := art40p1r1Mapping.decodeExact
      "实施保护性医疗措施应当遵循诊断标准和治疗规范，并在实施后告知患者的监护人"
      "实施保护性医疗措施应当遵循诊断标准和治疗规范，并在实施后告知患者的监护人")
    (prerequisites := ["实施保护性医疗措施"])
    (proceduralTiming := some "实施后")

@[legal_model] def art40p2r2Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 40 "2"
    "禁止利用约束、隔离等保护性医疗措施惩罚精神障碍患者。").literalModel
    "核对《精神卫生法》第40条第2款规范：任何组织和个人—利用约束、隔离等保护性医疗措施惩罚精神障碍患者。"
    "仅核对第40条第2款该规范片段的逐条机器对照投影。"
    [.art40p2r2]

@[legal_model] def art40p2r2Mapping : LegalModel.EnumerationMapping art40p2r2Model :=
  art40p2r2Model.mapSingleExplicit "禁止利用约束、隔离等保护性医疗措施惩罚精神障碍患者" [.art40p2r2]

@[norm_projection] def art40p2r2Projection : LegalModel.EnumerationProjection art40p2r2Model :=
  art40p2r2Mapping.statement .prohibition "任何组织和个人"
    (decode := art40p2r2Mapping.decodeExact
      "利用约束、隔离等保护性医疗措施惩罚精神障碍患者"
      "禁止利用约束、隔离等保护性医疗措施惩罚精神障碍患者")

@[legal_model] def art74p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 74 "1"
    "医疗机构及其工作人员有下列行为之一的，由县级以上人民政府卫生行政部门责令改正，给予警告；").literalModel
    "核对《精神卫生法》第74条第1款规范：医疗机构及其工作人员—责令改正，给予警告。"
    "仅核对第74条第1款该规范片段的逐条机器对照投影。"
    [.art74p1r0]

@[legal_model] def art74p1r0Mapping : LegalModel.EnumerationMapping art74p1r0Model :=
  art74p1r0Model.mapSingleExplicit "医疗机构及其工作人员有下列行为之一的，由县级以上人民政府卫生行政部门责令改正，给予警告" [.art74p1r0]

@[norm_projection] def art74p1r0Projection : LegalModel.EnumerationProjection art74p1r0Model :=
  art74p1r0Mapping.statement .penalty "医疗机构及其工作人员"
    (decode := art74p1r0Mapping.decodeExact
      "责令改正，给予警告"
      "医疗机构及其工作人员有下列行为之一的，由县级以上人民政府卫生行政部门责令改正，给予警告")
    (prerequisites := ["有拒绝对送诊的疑似精神障碍患者作出诊断的行为", "有对依照本法第三十条第二款规定实施住院治疗的患者未及时进行检查评估或者未根据评估结果作出处理的行为"])

@[legal_model] def art74p1r1Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 74 "1"
    "情节严重的，对直接负责的主管人员和其他直接责任人员依法给予或者责令给予降低岗位等级或者撤职、开除的处分，并可以责令有关医务人员暂停一个月以上六个月以下执业活动：").literalModel
    "核对《精神卫生法》第74条第1款规范：直接负责的主管人员和其他直接责任人员—依法给予或者责令给予降低岗位等级或者撤职、开除的处分。"
    "仅核对第74条第1款该规范片段的逐条机器对照投影。"
    [.art74p1r1]

@[legal_model] def art74p1r1Mapping : LegalModel.EnumerationMapping art74p1r1Model :=
  art74p1r1Model.mapSingleExplicit "情节严重的，对直接负责的主管人员和其他直接责任人员依法给予或者责令给予降低岗位等级或者撤职、开除的处分，并可以责令有关医务人员暂停一个月以上六个月以下执业活动"
  [.art74p1r1]

@[norm_projection] def art74p1r1Projection : LegalModel.EnumerationProjection art74p1r1Model :=
  art74p1r1Mapping.statement .penalty "直接负责的主管人员和其他直接责任人员"
    (decode := art74p1r1Mapping.decodeExact
      "依法给予或者责令给予降低岗位等级或者撤职、开除的处分"
      "情节严重的，对直接负责的主管人员和其他直接责任人员依法给予或者责令给予降低岗位等级或者撤职、开除的处分，并可以责令有关医务人员暂停一个月以上六个月以下执业活动")
    (prerequisites := ["医疗机构及其工作人员有本条所列行为之一", "情节严重"])

@[legal_model] def art74p1r2Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 74 "1"
    "并可以责令有关医务人员暂停一个月以上六个月以下执业活动：").literalModel
    "核对《精神卫生法》第74条第1款规范：有关医务人员—暂停一个月以上六个月以下执业活动。"
    "仅核对第74条第1款该规范片段的逐条机器对照投影。"
    [.art74p1r2]

@[legal_model] def art74p1r2Mapping : LegalModel.EnumerationMapping art74p1r2Model :=
  art74p1r2Model.mapSingleExplicit "并可以责令有关医务人员暂停一个月以上六个月以下执业活动" [.art74p1r2]

@[norm_projection] def art74p1r2Projection : LegalModel.EnumerationProjection art74p1r2Model :=
  art74p1r2Mapping.statement .penalty "有关医务人员"
    (decode := art74p1r2Mapping.decodeExact
      "暂停一个月以上六个月以下执业活动"
      "并可以责令有关医务人员暂停一个月以上六个月以下执业活动")
    (prerequisites := ["医疗机构及其工作人员有本条所列行为之一", "情节严重"])
    (quantityConstraint := some "一个月以上六个月以下")

@[legal_model] def art74p1ItemsModel : LegalModel (List DiagnosisAdmissionNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 74 "1"
      "医疗机构及其工作人员有下列行为之一的，由县级以上人民政府卫生行政部门责令改正，给予警告；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予或者责令给予降低岗位等级或者撤职、开除的处分，并可以责令有关医务人员暂停一个月以上六个月以下执业活动：\n（一）拒绝对送诊的疑似精神障碍患者作出诊断的；\n（二）对依照本法第三十条第二款规定实施住院治疗的患者未及时进行检查评估或者未根据评估结果作出处理的。")
    "完整映射《精神卫生法》第74条第1款所列各分项实质内容。"
    "逐项覆盖第74条第1款全部实质原文，不遗漏上游抽取未收录的分项。"
    [.art74p1_1, .art74p1_2]
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 74 "1.1" "（一）拒绝对送诊的疑似精神障碍患者作出诊断的；") "第74条第1.1项",
      .related (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 74 "1.2" "（二）对依照本法第三十条第二款规定实施住院治疗的患者未及时进行检查评估或者未根据评估结果作出处理的。") "第74条第1.2项"])

@[legal_model] def art74p1ItemsMapping : LegalModel.EnumerationMapping art74p1ItemsModel :=
  art74p1ItemsModel.mapAtoms [
    ("拒绝对送诊的疑似精神障碍患者作出诊断的", .art74p1_1),
    ("对依照本法第三十条第二款规定实施住院治疗的患者未及时进行检查评估或者未根据评估结果作出处理的", .art74p1_2)]

@[legal_model] def art75p1r0Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 75 "1"
    "医疗机构及其工作人员有下列行为之一的，由县级以上人民政府卫生行政部门责令改正，").literalModel
    "核对《精神卫生法》第75条第1款规范：医疗机构及其工作人员—责令改正。"
    "仅核对第75条第1款该规范片段的逐条机器对照投影。"
    [.art75p1r0]

@[legal_model] def art75p1r0Mapping : LegalModel.EnumerationMapping art75p1r0Model :=
  art75p1r0Model.mapSingleExplicit "医疗机构及其工作人员有下列行为之一的，由县级以上人民政府卫生行政部门责令改正" [.art75p1r0]

@[norm_projection] def art75p1r0Projection : LegalModel.EnumerationProjection art75p1r0Model :=
  art75p1r0Mapping.statement .penalty "医疗机构及其工作人员"
    (decode := art75p1r0Mapping.decodeExact
      "责令改正"
      "医疗机构及其工作人员有下列行为之一的，由县级以上人民政府卫生行政部门责令改正")
    (prerequisites := ["有违反本法规定实施约束、隔离等保护性医疗措施的行为", "有违反本法规定强迫精神障碍患者劳动的行为", "有违反本法规定对精神障碍患者实施外科手术或者实验性临床医疗的行为", "有违反本法规定侵害精神障碍患者的通讯和会见探访者等权利的行为", "有违反精神障碍诊断标准将非精神障碍患者诊断为精神障碍患者的行为"])

@[legal_model] def art75p1r1Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 75 "1"
    "对直接负责的主管人员和其他直接责任人员依法给予或者责令给予降低岗位等级或者撤职的处分；").literalModel
    "核对《精神卫生法》第75条第1款规范：直接负责的主管人员和其他直接责任人员—依法给予或者责令给予降低岗位等级或者撤职的处分。"
    "仅核对第75条第1款该规范片段的逐条机器对照投影。"
    [.art75p1r1]

@[legal_model] def art75p1r1Mapping : LegalModel.EnumerationMapping art75p1r1Model :=
  art75p1r1Model.mapSingleExplicit "对直接负责的主管人员和其他直接责任人员依法给予或者责令给予降低岗位等级或者撤职的处分" [.art75p1r1]

@[norm_projection] def art75p1r1Projection : LegalModel.EnumerationProjection art75p1r1Model :=
  art75p1r1Mapping.statement .penalty "直接负责的主管人员和其他直接责任人员"
    (decode := art75p1r1Mapping.decodeExact
      "依法给予或者责令给予降低岗位等级或者撤职的处分"
      "对直接负责的主管人员和其他直接责任人员依法给予或者责令给予降低岗位等级或者撤职的处分")
    (prerequisites := ["医疗机构及其工作人员有本条所列行为之一"])

@[legal_model] def art75p1r2Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 75 "1"
    "对有关医务人员，暂停六个月以上一年以下执业活动；").literalModel
    "核对《精神卫生法》第75条第1款规范：有关医务人员—暂停六个月以上一年以下执业活动。"
    "仅核对第75条第1款该规范片段的逐条机器对照投影。"
    [.art75p1r2]

@[legal_model] def art75p1r2Mapping : LegalModel.EnumerationMapping art75p1r2Model :=
  art75p1r2Model.mapSingleExplicit "对有关医务人员，暂停六个月以上一年以下执业活动" [.art75p1r2]

@[norm_projection] def art75p1r2Projection : LegalModel.EnumerationProjection art75p1r2Model :=
  art75p1r2Mapping.statement .penalty "有关医务人员"
    (decode := art75p1r2Mapping.decodeExact
      "暂停六个月以上一年以下执业活动"
      "对有关医务人员，暂停六个月以上一年以下执业活动")
    (prerequisites := ["医疗机构及其工作人员有本条所列行为之一"])
    (quantityConstraint := some "六个月以上一年以下")

@[legal_model] def art75p1r3Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 75 "1"
    "情节严重的，给予或者责令给予开除的处分，并吊销有关医务人员的执业证书：").literalModel
    "核对《精神卫生法》第75条第1款规范：直接负责的主管人员和其他直接责任人员—给予或者责令给予开除的处分。"
    "仅核对第75条第1款该规范片段的逐条机器对照投影。"
    [.art75p1r3]

@[legal_model] def art75p1r3Mapping : LegalModel.EnumerationMapping art75p1r3Model :=
  art75p1r3Model.mapSingleExplicit "情节严重的，给予或者责令给予开除的处分，并吊销有关医务人员的执业证书" [.art75p1r3]

@[norm_projection] def art75p1r3Projection : LegalModel.EnumerationProjection art75p1r3Model :=
  art75p1r3Mapping.statement .penalty "直接负责的主管人员和其他直接责任人员"
    (decode := art75p1r3Mapping.decodeExact
      "给予或者责令给予开除的处分"
      "情节严重的，给予或者责令给予开除的处分，并吊销有关医务人员的执业证书")
    (prerequisites := ["医疗机构及其工作人员有本条所列行为之一", "情节严重"])

@[legal_model] def art75p1r4Model : LegalModel (List DiagnosisAdmissionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 75 "1"
    "并吊销有关医务人员的执业证书：").literalModel
    "核对《精神卫生法》第75条第1款规范：有关医务人员—吊销执业证书。"
    "仅核对第75条第1款该规范片段的逐条机器对照投影。"
    [.art75p1r4]

@[legal_model] def art75p1r4Mapping : LegalModel.EnumerationMapping art75p1r4Model :=
  art75p1r4Model.mapSingleExplicit "并吊销有关医务人员的执业证书" [.art75p1r4]

@[norm_projection] def art75p1r4Projection : LegalModel.EnumerationProjection art75p1r4Model :=
  art75p1r4Mapping.statement .penalty "有关医务人员"
    (decode := art75p1r4Mapping.decodeExact
      "吊销执业证书"
      "并吊销有关医务人员的执业证书")
    (prerequisites := ["医疗机构及其工作人员有本条所列行为之一", "情节严重"])

@[legal_model] def art75p1ItemsModel : LegalModel (List DiagnosisAdmissionNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 75 "1"
      "医疗机构及其工作人员有下列行为之一的，由县级以上人民政府卫生行政部门责令改正，对直接负责的主管人员和其他直接责任人员依法给予或者责令给予降低岗位等级或者撤职的处分；对有关医务人员，暂停六个月以上一年以下执业活动；情节严重的，给予或者责令给予开除的处分，并吊销有关医务人员的执业证书：\n（一）违反本法规定实施约束、隔离等保护性医疗措施的；\n（二）违反本法规定，强迫精神障碍患者劳动的；\n（三）违反本法规定对精神障碍患者实施外科手术或者实验性临床医疗的；\n（四）违反本法规定，侵害精神障碍患者的通讯和会见探访者等权利的；\n（五）违反精神障碍诊断标准，将非精神障碍患者诊断为精神障碍患者的。")
    "完整映射《精神卫生法》第75条第1款所列各分项实质内容。"
    "逐项覆盖第75条第1款全部实质原文，不遗漏上游抽取未收录的分项。"
    [.art75p1_1, .art75p1_2, .art75p1_3, .art75p1_4, .art75p1_5]
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 75 "1.1" "（一）违反本法规定实施约束、隔离等保护性医疗措施的；") "第75条第1.1项",
      .related (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 75 "1.2" "（二）违反本法规定，强迫精神障碍患者劳动的；") "第75条第1.2项",
      .related (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 75 "1.3" "（三）违反本法规定对精神障碍患者实施外科手术或者实验性临床医疗的；") "第75条第1.3项",
      .related (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 75 "1.4" "（四）违反本法规定，侵害精神障碍患者的通讯和会见探访者等权利的；") "第75条第1.4项",
      .related (LawSource.SourceText.inEdition ⟨"cn_04_059", "2018-04-27"⟩ 75 "1.5" "（五）违反精神障碍诊断标准，将非精神障碍患者诊断为精神障碍患者的。") "第75条第1.5项"])

@[legal_model] def art75p1ItemsMapping : LegalModel.EnumerationMapping art75p1ItemsModel :=
  art75p1ItemsModel.mapAtoms [
    ("违反本法规定实施约束、隔离等保护性医疗措施的", .art75p1_1),
    ("违反本法规定，强迫精神障碍患者劳动的", .art75p1_2),
    ("违反本法规定对精神障碍患者实施外科手术或者实验性临床医疗的", .art75p1_3),
    ("违反本法规定，侵害精神障碍患者的通讯和会见探访者等权利的", .art75p1_4),
    ("违反精神障碍诊断标准，将非精神障碍患者诊断为精神障碍患者的", .art75p1_5)]

end CnLaw.Semantics.MentalHealth.Diagnosis
