import CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-!
# 《中华人民共和国刑事诉讼法》第二编第二章第四至六节：勘验检查、搜查与查封扣押冻结（第 128–145 条）

本模块基于 2018 年 10 月 26 日修正施行的《中华人民共和国刑事诉讼法》（`cn_09_001`）官方原文，
对第二编第二章第四节勘验检查（第 128–135 条）、第五节搜查（第 136–140 条）及第六节查封扣押物证书证与冻结财产（第 141–145 条）
共计 18 条进行纯内核三态建模与全称双向验证。

## 阅读导航
- 第 128–135 条：四类勘验检查对象及专门人员参与、现场保护与立即通知义务、勘验检查证明文件、死因不明尸体解剖与家属通知、人身检查（强制检查仅限犯罪嫌疑人、检查妇女身体限女工作人员或医师）、勘验笔录双签、检察复验复查、侦查实验审批与三项绝对禁令。
- 第 136–140 条：搜查对象范围、单位个人交出正反证据义务、搜查证原则与拘捕遇紧急情况无证搜查双要件例外、搜查在场见证及搜查妇女身体仅限女工作人员（不含医师）、搜查笔录签章及在逃/拒签注明规则。
- 第 141–145 条：查封扣押相关性门槛与妥善保管禁损毁、清单一式二份与三方签章、邮件电报扣押审批与解除通知、五类金融资产查询冻结与绝对禁止重复冻结、查明确实无关财产三日内解除退还。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart1.InspectionSearchSeizure

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-! ## 第一百二十八条至第一百三十五条：勘验、检查与侦查实验 -/

/-- 第一百二十八条明列的四类勘验检查对象。 -/
@[legal_model, legal_non_action] inductive Art128InspectionTarget where
  | crimePlace
  | item
  | humanBody
  | corpse
  deriving DecidableEq, Repr

/-- 第一百二十八条：四类勘验检查对象明列模型。 -/
@[legal_model] def art128InspectionTargetsModel : LegalModel (List Art128InspectionTarget) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 128) "1"
      "侦查人员对于与犯罪有关的场所、物品、人身、尸体应当进行勘验或者检查。在必要的时候，可以指派或者聘请具有专门知识的人，在侦查人员的主持下进行勘验、检查。")
    "完整列举与犯罪有关的场所、物品、人身、尸体四类勘验或检查对象。"
    "须与犯罪有关方触发本条勘验检查职责。"
    [.crimePlace, .item, .humanBody, .corpse]

/-- 第一百二十八条四类勘验检查对象词项映射。 -/
@[legal_model] def art128InspectionTargetsMapping :
    LegalModel.EnumerationMapping art128InspectionTargetsModel :=
  art128InspectionTargetsModel.mapAtoms
    [("场所", .crimePlace),
     ("物品", .item),
     ("人身", .humanBody),
     ("尸体", .corpse)]

/-- 第一百二十八条：勘验检查职责及专门知识人员在侦查人员主持下参与条件。 -/
@[legal_model] def art128InspectionModel :
    LegalModel (FactStatus → (Art128InspectionTarget → FactStatus) → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 128) "1"
      "侦查人员对于与犯罪有关的场所、物品、人身、尸体应当进行勘验或者检查。在必要的时候，可以指派或者聘请具有专门知识的人，在侦查人员的主持下进行勘验、检查。")
    "与犯罪有关的四类对象之一存在时应当勘验检查；必要时指派或聘请专门知识人员须在侦查人员主持下进行。"
    "两项输出分别核验勘验检查职责触发与专门人员参与合法性。"
    (fun relatedToCrime targetStatus necessary chairedByInvestigator =>
      let duty := relatedToCrime.and (anyOf (art128InspectionTargetsModel.expected.map targetStatus))
      (duty, duty.and (necessary.and chairedByInvestigator)))
    (externalFacts := ["对象是否与犯罪有关、是否属场所/物品/人身/尸体、是否必要聘请专门知识人员、是否在侦查人员主持下进行。"])

/-- 第一百二十八条：勘验检查职责与专门人员主持参与双输出全称充要条件。 -/
theorem art128_inspection_iff (rel : FactStatus) (t : Art128InspectionTarget → FactStatus)
    (nec chair : FactStatus) :
    ((art128InspectionModel.expected rel t nec chair).1 = .established ↔
      rel = .established ∧
      (t .crimePlace = .established ∨ t .item = .established ∨
       t .humanBody = .established ∨ t .corpse = .established)) ∧
    ((art128InspectionModel.expected rel t nec chair).1 = .negated ↔
      rel = .negated ∨
      (t .crimePlace = .negated ∧ t .item = .negated ∧
       t .humanBody = .negated ∧ t .corpse = .negated)) ∧
    ((art128InspectionModel.expected rel t nec chair).2 = .established ↔
      (rel = .established ∧
       (t .crimePlace = .established ∨ t .item = .established ∨
        t .humanBody = .established ∨ t .corpse = .established)) ∧
      nec = .established ∧ chair = .established) ∧
    ((art128InspectionModel.expected rel t nec chair).2 = .negated ↔
      (rel = .negated ∨
       (t .crimePlace = .negated ∧ t .item = .negated ∧
        t .humanBody = .negated ∧ t .corpse = .negated)) ∨
      nec = .negated ∨ chair = .negated) := by
  simp [art128InspectionModel, art128InspectionTargetsModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff]

/-- 第一百二十九条：任何单位和个人保护犯罪现场并立即通知公安机关的双重义务。 -/
@[legal_model] def art129CrimeSceneProtectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 129) "1"
      "任何单位和个人，都有义务保护犯罪现场，并且立即通知公安机关派员勘验。")
    "面对犯罪现场，任何单位和个人须同时履行保护现场与立即通知公安机关派员勘验两项义务。"
    "两项义务呈合取关系，缺一即未完整履行本条法定义务。"
    (fun isCrimeScene protectedScene immediatelyNotifiedPolice =>
      isCrimeScene.not.or (protectedScene.and immediatelyNotifiedPolice))
    (externalFacts := ["是否属犯罪现场、是否保护犯罪现场、是否立即通知公安机关派员勘验。"])

/-- 第一百二十九条：犯罪现场保护与立即通知公安机关全称充要条件。 -/
theorem art129_crime_scene_protection_iff (scene prot notif : FactStatus) :
    (art129CrimeSceneProtectionModel.expected scene prot notif = .established ↔
      scene = .negated ∨ (prot = .established ∧ notif = .established)) ∧
    (art129CrimeSceneProtectionModel.expected scene prot notif = .negated ↔
      scene = .established ∧ (prot = .negated ∨ notif = .negated)) := by
  simp [art129CrimeSceneProtectionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百三十条：侦查人员执行勘验、检查必须持有检察院或公安机关证明文件。 -/
@[legal_model] def art130InspectionCertificateModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 130) "1" "侦查人员执行勘验、检查，必须持有人民检察院或者公安机关的证明文件。")
    "执行勘验、检查的合法性以侦查人员身份与持有检察院或公安机关证明文件共同成立为前提。"
    "无证明文件即否定勘验检查执业手续合规性。"
    (fun isInvestigator holdsProcOrPoliceCert => isInvestigator.and holdsProcOrPoliceCert)
    (externalFacts := ["执行主体是否侦查人员、是否持有检察院或公安机关证明文件。"])

/-- 第一百三十条：勘验检查持证要求全称充要条件。 -/
theorem art130_inspection_certificate_iff (inv cert : FactStatus) :
    (art130InspectionCertificateModel.expected inv cert = .established ↔
      inv = .established ∧ cert = .established) ∧
    (art130InspectionCertificateModel.expected inv cert = .negated ↔
      inv = .negated ∨ cert = .negated) := by
  simp [art130InspectionCertificateModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百三十一条：死因不明尸体由公安机关决定解剖并通知死者家属到场。 -/
@[legal_model] def art131AutopsyModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 131) "1" "对于死因不明的尸体，公安机关有权决定解剖，并且通知死者家属到场。")
    "尸体死因不明且由公安机关决定时有权解剖；决定解剖的必须同步履行通知死者家属到场义务。"
    "两项输出区分解剖决定权与通知家属程序完备性。"
    (fun causeOfDeathUnknown decidedByPolice notifiedFamilyToAttend =>
      let power := causeOfDeathUnknown.and decidedByPolice
      (power, power.and notifiedFamilyToAttend))
    (externalFacts := ["尸体死因是否不明、是否由公安机关决定解剖、是否通知死者家属到场。"])

/-- 第一百三十一条：尸体解剖权与通知家属到场双输出全称充要条件。 -/
theorem art131_autopsy_iff (unk police fam : FactStatus) :
    ((art131AutopsyModel.expected unk police fam).1 = .established ↔
      unk = .established ∧ police = .established) ∧
    ((art131AutopsyModel.expected unk police fam).1 = .negated ↔
      unk = .negated ∨ police = .negated) ∧
    ((art131AutopsyModel.expected unk police fam).2 = .established ↔
      unk = .established ∧ police = .established ∧ fam = .established) ∧
    ((art131AutopsyModel.expected unk police fam).2 = .negated ↔
      unk = .negated ∨ police = .negated ∨ fam = .negated) := by
  simp [art131AutopsyModel, LegalModel.literal, and_est_iff, and_neg_iff, and_assoc, or_assoc]

/-- 第一百三十二条第一、二、三款：人身检查、生物样本采集、犯罪嫌疑人拒绝时强制检查及妇女身体检查限定。
返回（可对犯罪嫌疑人实施强制检查，妇女身体检查人员合规）。 -/
@[legal_model] def art132PersonalExaminationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 132) "1"
      "为了确定被害人、犯罪嫌疑人的某些特征、伤害情况或者生理状态，可以对人身进行检查，可以提取指纹信息，采集血液、尿液等生物样本。")
    "人身检查可提取指纹与生物样本；第二款仅授权在犯罪嫌疑人拒绝且侦查人员认为必要时实施强制检查（不适用于被害人）；第三款要求检查妇女身体必须由女工作人员或医师进行。"
    "第一输出严格限定强制检查对象为犯罪嫌疑人，第二输出严格校验妇女检查人员资格。"
    (fun isSuspect refusedExam investigatorFindsNecessary isFemale byFemaleStaff byPhysician =>
      (isSuspect.and (refusedExam.and investigatorFindsNecessary),
       isFemale.not.or (byFemaleStaff.or byPhysician)))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 132) "2" "犯罪嫌疑人如果拒绝检查，侦查人员认为必要的时候，可以强制检查。")
        "第二款：仅限犯罪嫌疑人拒绝且必要时可强制检查。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 132) "3" "检查妇女的身体，应当由女工作人员或者医师进行。")
        "第三款：检查妇女身体须由女工作人员或医师进行。"])
    (externalFacts := ["被检查人是否犯罪嫌疑人、是否拒绝检查、侦查人员是否认为必要、被检查人是否妇女、是否由女工作人员或医师进行。"])

/-- 第一百三十二条：嫌疑人强制检查与妇女身体检查资格双输出全称充要条件。 -/
theorem art132_personal_examination_iff (susp ref nec fem femStaff phys : FactStatus) :
    ((art132PersonalExaminationModel.expected susp ref nec fem femStaff phys).1 = .established ↔
      susp = .established ∧ ref = .established ∧ nec = .established) ∧
    ((art132PersonalExaminationModel.expected susp ref nec fem femStaff phys).1 = .negated ↔
      susp = .negated ∨ ref = .negated ∨ nec = .negated) ∧
    ((art132PersonalExaminationModel.expected susp ref nec fem femStaff phys).2 = .established ↔
      fem = .negated ∨ femStaff = .established ∨ phys = .established) ∧
    ((art132PersonalExaminationModel.expected susp ref nec fem femStaff phys).2 = .negated ↔
      fem = .established ∧ femStaff = .negated ∧ phys = .negated) := by
  simp [art132PersonalExaminationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百三十三条：勘验、检查笔录须由参加勘验检查的人和见证人共同签名或盖章。 -/
@[legal_model] def art133InspectionRecordModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 133) "1"
      "勘验、检查的情况应当写成笔录，由参加勘验、检查的人和见证人签名或者盖章。")
    "勘验、检查笔录合法完备须同时满足制作笔录、参加勘验检查人员签章与见证人签章三项要件。"
    "三要件缺一即否定笔录形式合规。"
    (fun writtenRecord participantsSignedOrSealed witnessesSignedOrSealed =>
      writtenRecord.and (participantsSignedOrSealed.and witnessesSignedOrSealed))
    (externalFacts := ["是否写成笔录、参加勘验检查人员是否签章、见证人是否签章。"])

/-- 第一百三十三条：勘验检查笔录三要件全称充要条件。 -/
theorem art133_inspection_record_iff (rec part wit : FactStatus) :
    (art133InspectionRecordModel.expected rec part wit = .established ↔
      rec = .established ∧ part = .established ∧ wit = .established) ∧
    (art133InspectionRecordModel.expected rec part wit = .negated ↔
      rec = .negated ∨ part = .negated ∨ wit = .negated) := by
  simp [art133InspectionRecordModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百三十四条：检察院审查案件可要求公安复验、复查并派检察人员参加。 -/
@[legal_model] def art134ReinspectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 134) "1"
      "人民检察院审查案件的时候，对公安机关的勘验、检查，认为需要复验、复查时，可以要求公安机关复验、复查，并且可以派检察人员参加。")
    "人民检察院在审查案件阶段认为需要复验、复查公安机关勘验检查的，同时享有要求公安复验复查权与派检察人员参加权。"
    "两项权限共享审查案件与认为需要复验复查前提。"
    (fun procReviewingCase needsReinspection =>
      let ok := procReviewingCase.and needsReinspection
      (ok, ok))
    (externalFacts := ["是否处于人民检察院审查案件阶段、检察院是否认为需要复验复查。"])

/-- 第一百三十四条：检察要求复验复查与派员参加双输出全称充要条件。 -/
theorem art134_reinspection_iff (rev need : FactStatus) :
    ((art134ReinspectionModel.expected rev need).1 = .established ↔
      rev = .established ∧ need = .established) ∧
    ((art134ReinspectionModel.expected rev need).1 = .negated ↔
      rev = .negated ∨ need = .negated) ∧
    ((art134ReinspectionModel.expected rev need).2 = .established ↔
      rev = .established ∧ need = .established) ∧
    ((art134ReinspectionModel.expected rev need).2 = .negated ↔
      rev = .negated ∨ need = .negated) := by
  simp [art134ReinspectionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百三十五条第一至三款：侦查实验审批、笔录签章与三项绝对禁令。 -/
@[legal_model] structure Art135ExperimentFacts where
  necessaryToAscertainFacts : FactStatus
  approvedByPoliceChief : FactStatus
  recordWrittenAndSignedByParticipants : FactStatus
  causesDanger : FactStatus
  insultsDignity : FactStatus
  offendsPublicMorals : FactStatus

/-- 第一百三十五条：返回（侦查实验启动与笔录合规且未触犯三项禁令，触犯任一绝对禁令）。 -/
@[legal_model] def art135InvestigativeExperimentModel :
    LegalModel (Art135ExperimentFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 135) "1" "为了查明案情，在必要的时候，经公安机关负责人批准，可以进行侦查实验。")
    "侦查实验须具备查明案情必要、公安机关负责人批准、制作笔录并由参加人签章，且严禁任何足以造成危险、侮辱人格或者有伤风化的行为。"
    "三项禁止行为任一成立即构成违法实验并否定整体合规性。"
    (fun f =>
      let prohibited := f.causesDanger.or (f.insultsDignity.or f.offendsPublicMorals)
      (f.necessaryToAscertainFacts.and
        (f.approvedByPoliceChief.and
          (f.recordWrittenAndSignedByParticipants.and prohibited.not)),
       prohibited))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 135) "2" "侦查实验的情况应当写成笔录，由参加实验的人签名或者盖章。")
        "第二款：侦查实验笔录与签章义务。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 135) "3" "侦查实验，禁止一切足以造成危险、侮辱人格或者有伤风化的行为。")
        "第三款：侦查实验三项绝对禁止行为。"])
    (externalFacts := ["是否查明案情必要、是否经公安机关负责人批准、是否成笔录并签章、是否足以造成危险/侮辱人格/有伤风化。"])

/-- 第一百三十五条：侦查实验合规与绝对禁令双输出全称充要条件。 -/
theorem art135_investigative_experiment_iff (f : Art135ExperimentFacts) :
    ((art135InvestigativeExperimentModel.expected f).1 = .established ↔
      f.necessaryToAscertainFacts = .established ∧
      f.approvedByPoliceChief = .established ∧
      f.recordWrittenAndSignedByParticipants = .established ∧
      f.causesDanger = .negated ∧ f.insultsDignity = .negated ∧ f.offendsPublicMorals = .negated) ∧
    ((art135InvestigativeExperimentModel.expected f).1 = .negated ↔
      f.necessaryToAscertainFacts = .negated ∨
      f.approvedByPoliceChief = .negated ∨
      f.recordWrittenAndSignedByParticipants = .negated ∨
      f.causesDanger = .established ∨ f.insultsDignity = .established ∨
      f.offendsPublicMorals = .established) ∧
    ((art135InvestigativeExperimentModel.expected f).2 = .established ↔
      f.causesDanger = .established ∨ f.insultsDignity = .established ∨
      f.offendsPublicMorals = .established) ∧
    ((art135InvestigativeExperimentModel.expected f).2 = .negated ↔
      f.causesDanger = .negated ∧ f.insultsDignity = .negated ∧
      f.offendsPublicMorals = .negated) := by
  simp [art135InvestigativeExperimentModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第一百三十六条至第一百四十条：搜查权限、证据交出、搜查证、在场见证与笔录 -/

/-- 第一百三十六条：搜查法定目的与对象范围。 -/
@[legal_model] def art136SearchScopeModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 136) "1"
      "为了收集犯罪证据、查获犯罪人，侦查人员可以对犯罪嫌疑人以及可能隐藏罪犯或者犯罪证据的人的身体、物品、住处和其他有关的地方进行搜查。")
    "搜查须由侦查人员为收集犯罪证据或查获犯罪人目的，针对犯罪嫌疑人或可能隐藏罪犯、犯罪证据人员的身体、物品、住处及其他有关地方实施。"
    "目的、主体与对象范围三要件合取。"
    (fun forEvidenceOrApprehension isInvestigator isSuspectOrPossibleHider =>
      forEvidenceOrApprehension.and (isInvestigator.and isSuspectOrPossibleHider))
    (externalFacts := ["是否为了收集犯罪证据或查获犯罪人、是否由侦查人员实施、对象是否犯罪嫌疑人或可能隐藏罪犯/证据的人及其相关场所物品。"])

/-- 第一百三十六条：搜查法定范围全称充要条件。 -/
theorem art136_search_scope_iff (purp inv targ : FactStatus) :
    (art136SearchScopeModel.expected purp inv targ = .established ↔
      purp = .established ∧ inv = .established ∧ targ = .established) ∧
    (art136SearchScopeModel.expected purp inv targ = .negated ↔
      purp = .negated ∨ inv = .negated ∨ targ = .negated) := by
  simp [art136SearchScopeModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百三十七条：任何单位和个人按检察院、公安机关要求交出证明有罪或无罪的证据义务。 -/
@[legal_model] def art137EvidenceSurrenderModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 137) "1"
      "任何单位和个人，有义务按照人民检察院和公安机关的要求，交出可以证明犯罪嫌疑人有罪或者无罪的物证、书证、视听资料等证据。")
    "检察院或公安机关依法要求，且材料系可证明犯罪嫌疑人有罪或无罪的物证、书证、视听资料等证据时，任何单位和个人负有交出义务。"
    "包含证明无罪的证据，不得仅限有罪证据。"
    (fun requestedByProcOrPolice provesGuiltOrInnocence =>
      requestedByProcOrPolice.and provesGuiltOrInnocence)
    (externalFacts := ["是否经人民检察院或公安机关要求、所持物证书证视听资料等是否可证明犯罪嫌疑人有罪或无罪。"])

/-- 第一百三十七条：交出正反证据义务全称充要条件。 -/
theorem art137_evidence_surrender_iff (req prov : FactStatus) :
    (art137EvidenceSurrenderModel.expected req prov = .established ↔
      req = .established ∧ prov = .established) ∧
    (art137EvidenceSurrenderModel.expected req prov = .negated ↔
      req = .negated ∨ prov = .negated) := by
  simp [art137EvidenceSurrenderModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百三十八条第一、二款：搜查证原则及执行逮捕/拘留遇紧急情况无证搜查例外。 -/
@[legal_model] def art138SearchWarrantModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 138) "1" "进行搜查，必须向被搜查人出示搜查证。")
    "进行搜查原则上必须向被搜查人出示搜查证；仅在执行逮捕或拘留同时遇有紧急情况时，方可不另用搜查证。"
    "紧急情况脱离执行逮捕/拘留背景，或者执行逮捕/拘留但无紧急情况，均不得免除搜查证。"
    (fun showedSearchWarrant executingArrestOrDetention emergencySituation =>
      showedSearchWarrant.or (executingArrestOrDetention.and emergencySituation))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 138) "2" "在执行逮捕、拘留的时候，遇有紧急情况，不另用搜查证也可以进行搜查。")
        "第二款：执行逮捕、拘留遇紧急情况的无证搜查双要件例外。"])
    (externalFacts := ["是否向被搜查人出示搜查证、是否正在执行逮捕或拘留、是否遇有紧急情况。"])

/-- 第一百三十八条：搜查证与拘捕紧急例外全称充要条件。 -/
theorem art138_search_warrant_iff (warrant exec emerg : FactStatus) :
    (art138SearchWarrantModel.expected warrant exec emerg = .established ↔
      warrant = .established ∨ (exec = .established ∧ emerg = .established)) ∧
    (art138SearchWarrantModel.expected warrant exec emerg = .negated ↔
      warrant = .negated ∧ (exec = .negated ∨ emerg = .negated)) := by
  simp [art138SearchWarrantModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-- 第一百三十九条第一、二款：搜查在场见证与搜查妇女身体仅限女工作人员（与第 132 条检查妇女允许医师形成明确对照）。 -/
@[legal_model] def art139SearchPresenceAndFemaleModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 139) "1" "在搜查的时候，应当有被搜查人或者他的家属，邻居或者其他见证人在场。")
    "搜查须同时具备被搜查人或其家属在场以及邻居或其他见证人在场；搜查妇女的身体必须由女工作人员进行（本款不规定可由医师替代）。"
    "两项输出分别核验在场见证合规与搜查妇女身体人员限定。"
    (fun searchedOrFamilyPresent neighborOrOtherWitnessPresent isFemaleBodySearch byFemaleStaff =>
      (searchedOrFamilyPresent.and neighborOrOtherWitnessPresent,
       isFemaleBodySearch.not.or byFemaleStaff))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 139) "2" "搜查妇女的身体，应当由女工作人员进行。")
        "第二款：搜查妇女身体仅限女工作人员进行。"])
    (externalFacts := ["被搜查人或其家属是否在场、邻居或其他见证人是否在场、是否搜查妇女身体、是否由女工作人员进行。"])

/-- 第一百三十九条：搜查见证与妇女搜查限定双输出全称充要条件。 -/
theorem art139_search_presence_and_female_iff (fam wit fem femaleStaff : FactStatus) :
    ((art139SearchPresenceAndFemaleModel.expected fam wit fem femaleStaff).1 = .established ↔
      fam = .established ∧ wit = .established) ∧
    ((art139SearchPresenceAndFemaleModel.expected fam wit fem femaleStaff).1 = .negated ↔
      fam = .negated ∨ wit = .negated) ∧
    ((art139SearchPresenceAndFemaleModel.expected fam wit fem femaleStaff).2 = .established ↔
      fem = .negated ∨ femaleStaff = .established) ∧
    ((art139SearchPresenceAndFemaleModel.expected fam wit fem femaleStaff).2 = .negated ↔
      fem = .established ∧ femaleStaff = .negated) := by
  simp [art139SearchPresenceAndFemaleModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百四十条：搜查笔录签章及被搜查人/家属在逃或拒签注明规则。 -/
@[legal_model] def art140SearchRecordModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 140) "1"
      "搜查的情况应当写成笔录，由侦查人员和被搜查人或者他的家属，邻居或者其他见证人签名或者盖章。如果被搜查人或者他的家属在逃或者拒绝签名、盖章，应当在笔录上注明。")
    "搜查笔录须由侦查人员及邻居/见证人签章，并由被搜查人或其家属签章；仅在被搜查人或其家属在逃或拒签且已在笔录上注明时，方替代其签章。"
    "在逃或拒签而未在笔录上注明的，仍构成搜查笔录程序瑕疵。"
    (fun investigatorSigned witnessSigned searchedOrFamilySigned atLargeOrRefused notedInRecord =>
      investigatorSigned.and
        (witnessSigned.and (searchedOrFamilySigned.or (atLargeOrRefused.and notedInRecord))))
    (externalFacts := ["侦查人员是否签章、邻居或其他见证人是否签章、被搜查人或其家属是否签章、被搜查人或其家属是否在逃或拒签、是否在笔录上注明。"])

/-- 第一百四十条：搜查笔录签章与在逃拒签注明全称充要条件。 -/
theorem art140_search_record_iff (inv wit fam ref noted : FactStatus) :
    (art140SearchRecordModel.expected inv wit fam ref noted = .established ↔
      inv = .established ∧ wit = .established ∧
      (fam = .established ∨ (ref = .established ∧ noted = .established))) ∧
    (art140SearchRecordModel.expected inv wit fam ref noted = .negated ↔
      inv = .negated ∨ wit = .negated ∨
      (fam = .negated ∧ (ref = .negated ∨ noted = .negated))) := by
  simp [art140SearchRecordModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-! ## 第一百四十一条至第一百四十五条：查封、扣押、邮件扣押、金融财产冻结与三日退还 -/

/-- 第一百四十一条第一、二款：查封扣押相关性规则与禁止使用调换损毁。
返回（应当查封扣押，禁止查封扣押，保管封存合规）。 -/
@[legal_model] def art141SeizureScopeAndCustodyModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 141) "1"
      "在侦查活动中发现的可用以证明犯罪嫌疑人有罪或者无罪的各种财物、文件，应当查封、扣押；与案件无关的财物、文件，不得查封、扣押。")
    "可用以证明有罪或无罪的财物文件应当查封扣押，与案件无关的不得查封扣押；已查封扣押的财物文件须妥善保管封存且严禁使用、调换或损毁。"
    "前两输出按相关性互斥，第三输出检验第二款妥善保管且未滥用损毁。"
    (fun usableToProveGuiltOrInnocence properlyKeptOrSealed usedSubstitutedOrDamaged =>
      (usableToProveGuiltOrInnocence,
       usableToProveGuiltOrInnocence.not,
       properlyKeptOrSealed.and usedSubstitutedOrDamaged.not))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 141) "2" "对查封、扣押的财物、文件，要妥善保管或者封存，不得使用、调换或者损毁。")
        "第二款：妥善保管封存与禁止使用、调换或损毁。"])
    (externalFacts := ["财物文件是否可用以证明犯罪嫌疑人有罪或无罪、是否妥善保管或封存、是否被使用/调换/损毁。"])

/-- 第一百四十一条：查封扣押相关性与保管禁令三输出全称充要条件。 -/
theorem art141_seizure_scope_and_custody_iff (rel kept abused : FactStatus) :
    ((art141SeizureScopeAndCustodyModel.expected rel kept abused).1 = .established ↔
      rel = .established) ∧
    ((art141SeizureScopeAndCustodyModel.expected rel kept abused).1 = .negated ↔
      rel = .negated) ∧
    ((art141SeizureScopeAndCustodyModel.expected rel kept abused).2.1 = .established ↔
      rel = .negated) ∧
    ((art141SeizureScopeAndCustodyModel.expected rel kept abused).2.1 = .negated ↔
      rel = .established) ∧
    ((art141SeizureScopeAndCustodyModel.expected rel kept abused).2.2 = .established ↔
      kept = .established ∧ abused = .negated) ∧
    ((art141SeizureScopeAndCustodyModel.expected rel kept abused).2.2 = .negated ↔
      kept = .negated ∨ abused = .established) := by
  simp [art141SeizureScopeAndCustodyModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第一百四十二条：查封扣押当场查点、清单一式二份、三方签章及分交持有人与附卷。 -/
@[legal_model] def art142SeizureInventoryModel :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 142) "1"
      "对查封、扣押的财物、文件，应当会同在场见证人和被查封、扣押财物、文件持有人查点清楚，当场开列清单一式二份，由侦查人员、见证人和持有人签名或者盖章，一份交给持有人，另一份附卷备查。")
    "查封扣押清单须会同见证人与持有人查点清楚、当场开列一式二份（精确为 2 份）、由侦查人员/见证人/持有人三方签章，并一份交持有人一份附卷。"
    "清单份数不足或非 2 份直接否定本条形式合规。"
    (fun countedWithWitnessAndHolder listCopies allThreePartiesSigned deliveredOneAndFiledOne =>
      countedWithWitnessAndHolder.and
        ((exactCount 2 listCopies).and (allThreePartiesSigned.and deliveredOneAndFiledOne)))
    (externalFacts := ["是否会同见证人和持有人查点清楚、当场开列清单份数（未知传 none）、三方是否签章、是否一份交持有人另一份附卷。"])

/-- 第一百四十二条：查封扣押一式二份清单与三方签章全称充要条件。 -/
theorem art142_seizure_inventory_iff (cnt : FactStatus) (copies : Option Nat)
    (signed dist : FactStatus) :
    (art142SeizureInventoryModel.expected cnt copies signed dist = .established ↔
      cnt = .established ∧ copies = some 2 ∧ signed = .established ∧ dist = .established) ∧
    (art142SeizureInventoryModel.expected cnt copies signed dist = .negated ↔
      cnt = .negated ∨ (∃ n, copies = some n ∧ n ≠ 2) ∨
      signed = .negated ∨ dist = .negated) := by
  simp [art142SeizureInventoryModel, LegalModel.literal, and_est_iff, and_neg_iff,
    exactCount_est_iff, exactCount_neg_iff]

/-- 第一百四十三条第一、二款：扣押邮件、电报的公安/检察批准及不再需要时立即通知邮电机关。 -/
@[legal_model] def art143MailSeizureModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 143) "1"
      "侦查人员认为需要扣押犯罪嫌疑人的邮件、电报的时候，经公安机关或者人民检察院批准，即可通知邮电机关将有关的邮件、电报检交扣押。")
    "扣押犯罪嫌疑人邮件、电报须具备侦查需要且经公安机关或人民检察院批准；不再需要继续扣押的，应当立即通知邮电机关解除。"
    "两项输出分别刻画合法通知扣押前提与不再需要时的立即通知义务。"
    (fun needToSeizeMail approvedByPoliceOrProc stillNeeded =>
      (needToSeizeMail.and approvedByPoliceOrProc, stillNeeded.not))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 143) "2" "不需要继续扣押的时候，应即通知邮电机关。")
        "第二款：不需要继续扣押时立即通知邮电机关。"])
    (externalFacts := ["侦查人员是否认为需要扣押邮件电报、是否经公安机关或检察院批准、是否仍需要继续扣押。"])

/-- 第一百四十三条：邮件电报审批扣押与立即通知解除双输出全称充要条件。 -/
theorem art143_mail_seizure_iff (need app still : FactStatus) :
    ((art143MailSeizureModel.expected need app still).1 = .established ↔
      need = .established ∧ app = .established) ∧
    ((art143MailSeizureModel.expected need app still).1 = .negated ↔
      need = .negated ∨ app = .negated) ∧
    ((art143MailSeizureModel.expected need app still).2 = .established ↔
      still = .negated) ∧
    ((art143MailSeizureModel.expected need app still).2 = .negated ↔
      still = .established) := by
  simp [art143MailSeizureModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第一百四十四条明列的五类可依法查询、冻结的犯罪嫌疑人金融财产。 -/
@[legal_model, legal_non_action] inductive Art144FinancialAsset where
  | deposits
  | remittances
  | bonds
  | stocks
  | fundShares
  deriving DecidableEq, Repr

/-- 第一百四十四条第一款：五类金融财产明列模型。 -/
@[legal_model] def art144FinancialAssetsModel : LegalModel (List Art144FinancialAsset) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 144) "1"
      "人民检察院、公安机关根据侦查犯罪的需要，可以依照规定查询、冻结犯罪嫌疑人的存款、汇款、债券、股票、基金份额等财产。有关单位和个人应当配合。")
    "完整列明存款、汇款、债券、股票、基金份额五类典型可查询冻结的金融财产。"
    "条文含“等财产”开放兜底，本枚举仅固定原文显式列举的五类资产。"
    [.deposits, .remittances, .bonds, .stocks, .fundShares]

/-- 第一百四十四条第一款五类金融财产词项映射。 -/
@[legal_model] def art144FinancialAssetsMapping :
    LegalModel.EnumerationMapping art144FinancialAssetsModel :=
  art144FinancialAssetsModel.mapAtoms
    [("存款", .deposits),
     ("汇款", .remittances),
     ("债券", .bonds),
     ("股票", .stocks),
     ("基金份额", .fundShares)]

/-- 第一百四十四条第一、二款：金融财产查询冻结与绝对禁止重复冻结。
返回（可依法实施冻结且不触犯重复冻结禁令，禁止重复冻结触发）。 -/
@[legal_model] def art144AssetFreezeModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 144) "1"
      "人民检察院、公安机关根据侦查犯罪的需要，可以依照规定查询、冻结犯罪嫌疑人的存款、汇款、债券、股票、基金份额等财产。有关单位和个人应当配合。")
    "检察院或公安机关因侦查需要依照规定可冻结犯罪嫌疑人相关财产，但已被冻结的财产严禁重复冻结。"
    "第二款绝对禁止重复冻结作为硬性阻却条件直接并入合法冻结输出。"
    (fun neededByProcOrPolice followsRegulations alreadyFrozen =>
      (neededByProcOrPolice.and (followsRegulations.and alreadyFrozen.not),
       alreadyFrozen))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 144) "2" "犯罪嫌疑人的存款、汇款、债券、股票、基金份额等财产已被冻结的，不得重复冻结。")
        "第二款：已被冻结财产不得重复冻结。"])
    (externalFacts := ["是否检察院或公安机关因侦查犯罪需要、是否依照规定办理、该财产是否已被冻结。"])

/-- 第一百四十四条：合法冻结与禁止重复冻结双输出全称充要条件。 -/
theorem art144_asset_freeze_iff (need reg frozen : FactStatus) :
    ((art144AssetFreezeModel.expected need reg frozen).1 = .established ↔
      need = .established ∧ reg = .established ∧ frozen = .negated) ∧
    ((art144AssetFreezeModel.expected need reg frozen).1 = .negated ↔
      need = .negated ∨ reg = .negated ∨ frozen = .established) ∧
    ((art144AssetFreezeModel.expected need reg frozen).2 = .established ↔
      frozen = .established) ∧
    ((art144AssetFreezeModel.expected need reg frozen).2 = .negated ↔
      frozen = .negated) := by
  simp [art144AssetFreezeModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第一百四十五条：经查明确实与案件无关的查封扣押冻结财产须在三日以内解除并退还。 -/
@[legal_model] def art145UnrelatedAssetReleaseModel :
    LegalModel (FactStatus → Option Nat → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 145) "1"
      "对查封、扣押的财物、文件、邮件、电报或者冻结的存款、汇款、债券、股票、基金份额等财产，经查明确实与案件无关的，应当在三日以内解除查封、扣押、冻结，予以退还。")
    "经查明确实与案件无关的查封、扣押或冻结财产，必须在查明后三日以内解除措施并予以退还。"
    "两项输出区分解除退还义务触发与三日闭上界时限合规。"
    (fun confirmedUnrelated releaseAndReturnDays =>
      (confirmedUnrelated,
       confirmedUnrelated.not.or (withinLimit 3 releaseAndReturnDays)))
    (externalFacts := ["是否经查明确实与案件无关、自查明至解除退还计入日数（未知传 none）。"])

/-- 第一百四十五条：无关财产解除义务与三日内退还时限双输出全称充要条件。 -/
theorem art145_unrelated_asset_release_iff (unrel : FactStatus) (days : Option Nat) :
    ((art145UnrelatedAssetReleaseModel.expected unrel days).1 = .established ↔
      unrel = .established) ∧
    ((art145UnrelatedAssetReleaseModel.expected unrel days).1 = .negated ↔
      unrel = .negated) ∧
    ((art145UnrelatedAssetReleaseModel.expected unrel days).2 = .established ↔
      unrel = .negated ∨ ∃ d, days = some d ∧ d ≤ 3) ∧
    ((art145UnrelatedAssetReleaseModel.expected unrel days).2 = .negated ↔
      unrel = .established ∧ ∃ d, days = some d ∧ 3 < d) := by
  simp [art145UnrelatedAssetReleaseModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, withinLimit_est_iff, withinLimit_neg_iff]

/-! ## 边界与跨条对照验证例 -/

-- 第 132 条（检查妇女身体可由医师进行）与第 139 条（搜查妇女身体仅限女工作人员）的法定对比
example :
    (art132PersonalExaminationModel.expected .negated .established .established
      .established .negated .established) = (.negated, .established) ∧
    (art139SearchPresenceAndFemaleModel.expected .established .established
      .established .negated).2 = .negated := by decide

example :
    art145UnrelatedAssetReleaseModel.expected .established (some 3) = (.established, .established) ∧
    art145UnrelatedAssetReleaseModel.expected .established (some 4) = (.established, .negated) ∧
    art145UnrelatedAssetReleaseModel.expected .established none = (.established, .undetermined) := by
  decide

end CnLaw.Semantics.Procedural.CriminalProcedurePart1.InspectionSearchSeizure
