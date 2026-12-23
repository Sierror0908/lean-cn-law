import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反恐怖主义法》安置教育的评估、解除与监督
2015-12-27 通过，2016-01-01 施行；仅核对 2018-04-27 修正并于当日施行的文本。
第 30 条全文四款。原文与北京市人民政府法规库、正义网刊载文本逐字一致。
http://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201912/t20191211_1055941.html

每次查询同一被安置教育人员、同一安置教育决定和同一年度评估。
被安置教育人身份、评估结论、法院决定和检察监督各自独立核定，不相互推定。
FactStatus 保留未核事实；年度为连续整年序，不折算实际日历。
本模块只核验第 30 条明示的解除触发条件，不认定该条是否完备，也不推导立法定性。
-/
namespace CnLaw.Semantics.Counterterrorism.PlacementEducation
open CnLaw CnLaw.Organization

@[legal_source] def art30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_060", "2018-04-27", 30, "1"⟩
  quotation := "对恐怖活动罪犯和极端主义罪犯被判处徒刑以上刑罚的，监狱、看守所应当在刑满释放前根据其犯罪性质、情节和社会危害程度，服刑期间的表现，释放后对所居住社区的影响等进行社会危险性评估。进行社会危险性评估，应当听取有关基层组织和原办案机关的意见。经评估具有社会危险性的，监狱、看守所应当向罪犯服刑地的中级人民法院提出安置教育建议，并将建议书副本抄送同级人民检察院。"

@[legal_source] def art30p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_060", "2018-04-27", 30, "2"⟩
  quotation := "罪犯服刑地的中级人民法院对于确有社会危险性的，应当在罪犯刑满释放前作出责令其在刑满释放后接受安置教育的决定。决定书副本应当抄送同级人民检察院。被决定安置教育的人员对决定不服的，可以向上一级人民法院申请复议。"

@[legal_source] def art30p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_060", "2018-04-27", 30, "3"⟩
  quotation := "安置教育由省级人民政府组织实施。安置教育机构应当每年对被安置教育人员进行评估，对于确有悔改表现，不致再危害社会的，应当及时提出解除安置教育的意见，报决定安置教育的中级人民法院作出决定。被安置教育人员有权申请解除安置教育。"

@[legal_source] def art30p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_060", "2018-04-27", 30, "4"⟩
  quotation := "人民检察院对安置教育的决定和执行实行监督。"

/-- 社会危险性评估义务。 -/
@[legal_model] def assessmentDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "社会危险性评估义务。"
     scopeNote := "不以已经评估为成立条件；法定时点为刑满释放前。"
     externalFacts := ["适格服刑人员", "责任监所"] },
    fun o i => (o).and i⟩

theorem assessmentDuty_iff (o i : FactStatus) :
    assessmentDuty.expected o i = .established ↔
      o = .established ∧ i = .established := by
  cases o <;> cases i <;> decide

theorem assessmentDuty_negated_iff (o i : FactStatus) :
    assessmentDuty.expected o i = .negated ↔
      o = .negated ∨ i = .negated := by
  cases o <;> cases i <;> decide

/-- 评估义务与按时评估的事实均已核实。 -/
@[legal_model] def assessmentPerformance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "评估义务与按时评估的事实均已核实。"
     scopeNote := "否定结果不等于评估义务不存在。"
     externalFacts := ["适格服刑人员", "责任监所", "是否已在刑满释放前评估"] },
    fun o i b => ((o).and i).and b⟩

theorem assessmentPerformance_iff (o i b : FactStatus) :
    assessmentPerformance.expected o i b = .established ↔
      o = .established ∧ i = .established ∧ b = .established := by
  cases o <;> cases i <;> cases b <;> decide

theorem assessmentPerformance_negated_iff (o i b : FactStatus) :
    assessmentPerformance.expected o i b = .negated ↔
      o = .negated ∨ i = .negated ∨ b = .negated := by
  cases o <;> cases i <;> cases b <;> decide

/-- 在该法定评估中听取两方意见的义务。 -/
@[legal_model] def hearingDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "在该法定评估中听取两方意见的义务。"
     scopeNote := "适用于这一法定评估程序，不以已经启动或听取为要件。"
     externalFacts := ["适格服刑人员", "责任监所"] },
    fun o i => (o).and i⟩

theorem hearingDuty_iff (o i : FactStatus) :
    hearingDuty.expected o i = .established ↔
      o = .established ∧ i = .established := by
  cases o <;> cases i <;> decide

theorem hearingDuty_negated_iff (o i : FactStatus) :
    hearingDuty.expected o i = .negated ↔
      o = .negated ∨ i = .negated := by
  cases o <;> cases i <;> decide

/-- 两方意见均已在该法定评估程序中听取。 -/
@[legal_model] def hearingPerformance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "两方意见均已在该法定评估程序中听取。"
     scopeNote := "漏听不否定听取义务或评估义务。"
     externalFacts := ["适格服刑人员", "责任监所", "已听取基层组织", "已听取原办案机关"] },
    fun o i g a => (((o).and i).and g).and a⟩

theorem hearingPerformance_iff (o i g a : FactStatus) :
    hearingPerformance.expected o i g a = .established ↔
      o = .established ∧ i = .established ∧ g = .established ∧ a = .established := by
  cases o <;> cases i <;> cases g <;> cases a <;> decide

theorem hearingPerformance_negated_iff (o i g a : FactStatus) :
    hearingPerformance.expected o i g a = .negated ↔
      o = .negated ∨ i = .negated ∨ g = .negated ∨ a = .negated := by
  cases o <;> cases i <;> cases g <;> cases a <;> decide

/-- 向服刑地中级人民法院提出建议的义务。 -/
@[legal_model] def recommendationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "向服刑地中级人民法院提出建议的义务。"
     scopeNote := "受文法院是法定目的地；错报不消灭义务。"
     externalFacts := ["评估认定社会危险性", "责任监所"] },
    fun d i => (d).and i⟩

theorem recommendationDuty_iff (d i : FactStatus) :
    recommendationDuty.expected d i = .established ↔
      d = .established ∧ i = .established := by
  cases d <;> cases i <;> decide

theorem recommendationDuty_negated_iff (d i : FactStatus) :
    recommendationDuty.expected d i = .negated ↔
      d = .negated ∨ i = .negated := by
  cases d <;> cases i <;> decide

/-- 提交建议的法定条件和履行均已核实。 -/
@[legal_model] def recommendationPerformance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "提交建议的法定条件和履行均已核实。"
     scopeNote := "没有建议或受文法院不符不消灭义务。"
     externalFacts := ["评估认定社会危险性", "责任监所", "已提出建议", "收到建议的法院为服刑地中院"] },
    fun d i r c => (((d).and i).and r).and c⟩

theorem recommendationPerformance_iff (d i r c : FactStatus) :
    recommendationPerformance.expected d i r c = .established ↔
      d = .established ∧ i = .established ∧ r = .established ∧ c = .established := by
  cases d <;> cases i <;> cases r <;> cases c <;> decide

theorem recommendationPerformance_negated_iff (d i r c : FactStatus) :
    recommendationPerformance.expected d i r c = .negated ↔
      d = .negated ∨ i = .negated ∨ r = .negated ∨ c = .negated := by
  cases d <;> cases i <;> cases r <;> cases c <;> decide

/-- 抄送建议书副本的义务。 -/
@[legal_model] def recommendationCopyDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "抄送建议书副本的义务。"
     scopeNote := "与建议同段触发；抄送对象是同级人民检察院。"
     externalFacts := ["评估认定社会危险性", "责任监所"] },
    fun d i => (d).and i⟩

theorem recommendationCopyDuty_iff (d i : FactStatus) :
    recommendationCopyDuty.expected d i = .established ↔
      d = .established ∧ i = .established := by
  cases d <;> cases i <;> decide

theorem recommendationCopyDuty_negated_iff (d i : FactStatus) :
    recommendationCopyDuty.expected d i = .negated ↔
      d = .negated ∨ i = .negated := by
  cases d <;> cases i <;> decide

/-- 建议书已依法抄送。 -/
@[legal_model] def recommendationCopyPerformance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "建议书已依法抄送。"
     scopeNote := "尚无建议书或漏抄不消灭抄送要求。"
     externalFacts := ["评估认定社会危险性", "责任监所", "已有建议书", "已抄送同级检察院"] },
    fun d i r c => (((d).and i).and r).and c⟩

theorem recommendationCopyPerformance_iff (d i r c : FactStatus) :
    recommendationCopyPerformance.expected d i r c = .established ↔
      d = .established ∧ i = .established ∧ r = .established ∧ c = .established := by
  cases d <;> cases i <;> cases r <;> cases c <;> decide

theorem recommendationCopyPerformance_negated_iff (d i r c : FactStatus) :
    recommendationCopyPerformance.expected d i r c = .negated ↔
      d = .negated ∨ i = .negated ∨ r = .negated ∨ c = .negated := by
  cases d <;> cases i <;> cases r <;> cases c <;> decide

/-- 在刑满释放前作出安置教育决定的义务。 -/
@[legal_model] def decisionDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p2, methods := [.literal]
     conclusion := "在刑满释放前作出安置教育决定的义务。"
     scopeNote := "法院是法定责任主体，不以实际已决定为要件。"
     externalFacts := ["确有社会危险性", "是否为服刑地中级人民法院"] },
    fun d c => (d).and c⟩

theorem decisionDuty_iff (d c : FactStatus) :
    decisionDuty.expected d c = .established ↔
      d = .established ∧ c = .established := by
  cases d <;> cases c <;> decide

theorem decisionDuty_negated_iff (d c : FactStatus) :
    decisionDuty.expected d c = .negated ↔
      d = .negated ∨ c = .negated := by
  cases d <;> cases c <;> decide

/-- 法定决定义务和按时决定均已核实。 -/
@[legal_model] def decisionPerformance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p2, methods := [.literal]
     conclusion := "法定决定义务和按时决定均已核实。"
     scopeNote := "迟作决定不否定原义务，不核其他合法要素。"
     externalFacts := ["确有社会危险性", "法定责任法院", "已于释放前作出决定"] },
    fun d c b => ((d).and c).and b⟩

theorem decisionPerformance_iff (d c b : FactStatus) :
    decisionPerformance.expected d c b = .established ↔
      d = .established ∧ c = .established ∧ b = .established := by
  cases d <;> cases c <;> cases b <;> decide

theorem decisionPerformance_negated_iff (d c b : FactStatus) :
    decisionPerformance.expected d c b = .negated ↔
      d = .negated ∨ c = .negated ∨ b = .negated := by
  cases d <;> cases c <;> cases b <;> decide

/-- 对依法应作的决定抄送副本的要求。 -/
@[legal_model] def decisionCopyDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p2, methods := [.literal]
     conclusion := "对依法应作的决定抄送副本的要求。"
     scopeNote := "无决定书时尚不能抄送，但不以已抄送判定义务。"
     externalFacts := ["确有社会危险性", "法定责任法院"] },
    fun d c => (d).and c⟩

theorem decisionCopyDuty_iff (d c : FactStatus) :
    decisionCopyDuty.expected d c = .established ↔
      d = .established ∧ c = .established := by
  cases d <;> cases c <;> decide

theorem decisionCopyDuty_negated_iff (d c : FactStatus) :
    decisionCopyDuty.expected d c = .negated ↔
      d = .negated ∨ c = .negated := by
  cases d <;> cases c <;> decide

/-- 决定书副本已依法抄送。 -/
@[legal_model] def decisionCopyPerformance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p2, methods := [.literal]
     conclusion := "决定书副本已依法抄送。"
     scopeNote := "不以此判断决定本身是否及时。"
     externalFacts := ["确有社会危险性", "法定责任法院", "决定书已形成", "已抄送同级检察院"] },
    fun d c w s => (((d).and c).and w).and s⟩

theorem decisionCopyPerformance_iff (d c w s : FactStatus) :
    decisionCopyPerformance.expected d c w s = .established ↔
      d = .established ∧ c = .established ∧ w = .established ∧ s = .established := by
  cases d <;> cases c <;> cases w <;> cases s <;> decide

theorem decisionCopyPerformance_negated_iff (d c w s : FactStatus) :
    decisionCopyPerformance.expected d c w s = .negated ↔
      d = .negated ∨ c = .negated ∨ w = .negated ∨ s = .negated := by
  cases d <;> cases c <;> cases w <;> cases s <;> decide

/-- 有权向上一级人民法院申请复议。 -/
@[legal_model] def reconsiderationRight :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p2, methods := [.literal]
     conclusion := "有权向上一级人民法院申请复议。"
     scopeNote := "不以实际提出申请为要件。"
     externalFacts := ["被决定安置教育", "对决定不服"] },
    fun s d => (s).and d⟩

theorem reconsiderationRight_iff (s d : FactStatus) :
    reconsiderationRight.expected s d = .established ↔
      s = .established ∧ d = .established := by
  cases s <;> cases d <;> decide

theorem reconsiderationRight_negated_iff (s d : FactStatus) :
    reconsiderationRight.expected s d = .negated ↔
      s = .negated ∨ d = .negated := by
  cases s <;> cases d <;> decide

/-- 复议申请已向正确层级法院提出。 -/
@[legal_model] def reconsiderationExercise :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p2, methods := [.literal]
     conclusion := "复议申请已向正确层级法院提出。"
     scopeNote := "实际未申请或投错法院不取消申请权。"
     externalFacts := ["被决定安置教育", "对决定不服", "已申请", "实际受文法院为上一级人民法院"] },
    fun s d a c => (((s).and d).and a).and c⟩

theorem reconsiderationExercise_iff (s d a c : FactStatus) :
    reconsiderationExercise.expected s d a c = .established ↔
      s = .established ∧ d = .established ∧ a = .established ∧ c = .established := by
  cases s <;> cases d <;> cases a <;> cases c <;> decide

theorem reconsiderationExercise_negated_iff (s d a c : FactStatus) :
    reconsiderationExercise.expected s d a c = .negated ↔
      s = .negated ∨ d = .negated ∨ a = .negated ∨ c = .negated := by
  cases s <;> cases d <;> cases a <;> cases c <;> decide

/-- 组织实施主体符合法定层级。 -/
@[legal_model] def provincialOrganization :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art30p3, methods := [.literal]
     conclusion := "组织实施主体符合法定层级。"
     scopeNote := "仅核组织主体，不核执行机构。"
     externalFacts := ["组织实施主体为省级人民政府"] },
    fun p => p⟩

theorem provincialOrganization_iff (p : FactStatus) :
    provincialOrganization.expected p = .established ↔
      p = .established := by
  cases p <;> decide

theorem provincialOrganization_negated_iff (p : FactStatus) :
    provincialOrganization.expected p = .negated ↔
      p = .negated := by
  cases p <;> decide

/-- 相应年度应进行评估。 -/
@[legal_model] def annualEvaluationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p3, methods := [.literal]
     conclusion := "相应年度应进行评估。"
     scopeNote := "年度起算与日历另核；不以实际评估为要件。"
     externalFacts := ["被安置教育", "是否为责任安置教育机构"] },
    fun p i => (p).and i⟩

theorem annualEvaluationDuty_iff (p i : FactStatus) :
    annualEvaluationDuty.expected p i = .established ↔
      p = .established ∧ i = .established := by
  cases p <;> cases i <;> decide

theorem annualEvaluationDuty_negated_iff (p i : FactStatus) :
    annualEvaluationDuty.expected p i = .negated ↔
      p = .negated ∨ i = .negated := by
  cases p <;> cases i <;> decide

/-- 该年度的评估义务及履行已核实。 -/
@[legal_model] def annualEvaluationPerformance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p3, methods := [.literal]
     conclusion := "该年度的评估义务及履行已核实。"
     scopeNote := "漏评不否定评估义务。"
     externalFacts := ["被安置教育", "责任安置教育机构", "该年度已评估"] },
    fun p i e => ((p).and i).and e⟩

theorem annualEvaluationPerformance_iff (p i e : FactStatus) :
    annualEvaluationPerformance.expected p i e = .established ↔
      p = .established ∧ i = .established ∧ e = .established := by
  cases p <;> cases i <;> cases e <;> decide

theorem annualEvaluationPerformance_negated_iff (p i e : FactStatus) :
    annualEvaluationPerformance.expected p i e = .negated ↔
      p = .negated ∨ i = .negated ∨ e = .negated := by
  cases p <;> cases i <;> cases e <;> decide

/-- 机构应及时提出解除意见。 -/
@[legal_model] def releaseOpinionDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p3, methods := [.literal]
     conclusion := "机构应及时提出解除意见。"
     scopeNote := "两实质条件并列；不硬设天数。"
     externalFacts := ["被安置教育", "责任安置教育机构", "确有悔改表现", "不致再危害社会"] },
    fun p i r s => (((p).and i).and r).and s⟩

theorem releaseOpinionDuty_iff (p i r s : FactStatus) :
    releaseOpinionDuty.expected p i r s = .established ↔
      p = .established ∧ i = .established ∧ r = .established ∧ s = .established := by
  cases p <;> cases i <;> cases r <;> cases s <;> decide

theorem releaseOpinionDuty_negated_iff (p i r s : FactStatus) :
    releaseOpinionDuty.expected p i r s = .negated ↔
      p = .negated ∨ i = .negated ∨ r = .negated ∨ s = .negated := by
  cases p <;> cases i <;> cases r <;> cases s <;> decide

/-- 该解除意见路径的决定主体匹配。 -/
@[legal_model] def releaseDecisionAuthority :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p3, methods := [.literal]
     conclusion := "该解除意见路径的决定主体匹配。"
     scopeNote := "不证明法院已经作出决定或已准予解除；不评价个人申请的处理路径。"
     externalFacts := ["机构已提出解除意见", "本次受文法院为原决定中院"] },
    fun o c => (o).and c⟩

theorem releaseDecisionAuthority_iff (o c : FactStatus) :
    releaseDecisionAuthority.expected o c = .established ↔
      o = .established ∧ c = .established := by
  cases o <;> cases c <;> decide

theorem releaseDecisionAuthority_negated_iff (o c : FactStatus) :
    releaseDecisionAuthority.expected o c = .negated ↔
      o = .negated ∨ c = .negated := by
  cases o <;> cases c <;> decide

/-- 有权申请解除安置教育。 -/
@[legal_model] def applicationRight :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art30p3, methods := [.literal]
     conclusion := "有权申请解除安置教育。"
     scopeNote := "不以提出申请、机构意见、评估结论或准予解除为要件。"
     externalFacts := ["被安置教育人员身份"] },
    fun p => p⟩

theorem applicationRight_iff (p : FactStatus) :
    applicationRight.expected p = .established ↔
      p = .established := by
  cases p <;> decide

theorem applicationRight_negated_iff (p : FactStatus) :
    applicationRight.expected p = .negated ↔
      p = .negated := by
  cases p <;> decide

/-- 申请权及其实际行使均已核实。 -/
@[legal_model] def applicationExercise :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p3, methods := [.literal]
     conclusion := "申请权及其实际行使均已核实。"
     scopeNote := "未行使不影响申请权；不判断最终解除。"
     externalFacts := ["被安置教育人员身份", "已提出解除申请"] },
    fun p a => (p).and a⟩

theorem applicationExercise_iff (p a : FactStatus) :
    applicationExercise.expected p a = .established ↔
      p = .established ∧ a = .established := by
  cases p <;> cases a <;> decide

theorem applicationExercise_negated_iff (p a : FactStatus) :
    applicationExercise.expected p a = .negated ↔
      p = .negated ∨ a = .negated := by
  cases p <;> cases a <;> decide

/-- 应对安置教育决定实行监督。 -/
@[legal_model] def decisionSupervisionDuty :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art30p4, methods := [.literal]
     conclusion := "应对安置教育决定实行监督。"
     scopeNote := "法条规定的是职责，不以实际监督为要件。"
     externalFacts := ["是否为人民检察院"] },
    fun p => p⟩

theorem decisionSupervisionDuty_iff (p : FactStatus) :
    decisionSupervisionDuty.expected p = .established ↔
      p = .established := by
  cases p <;> decide

theorem decisionSupervisionDuty_negated_iff (p : FactStatus) :
    decisionSupervisionDuty.expected p = .negated ↔
      p = .negated := by
  cases p <;> decide

/-- 应对安置教育执行实行监督。 -/
@[legal_model] def executionSupervisionDuty :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art30p4, methods := [.literal]
     conclusion := "应对安置教育执行实行监督。"
     scopeNote := "不以是否已经监督安置教育决定为前提。"
     externalFacts := ["是否为人民检察院"] },
    fun p => p⟩

theorem executionSupervisionDuty_iff (p : FactStatus) :
    executionSupervisionDuty.expected p = .established ↔
      p = .established := by
  cases p <;> decide

theorem executionSupervisionDuty_negated_iff (p : FactStatus) :
    executionSupervisionDuty.expected p = .negated ↔
      p = .negated := by
  cases p <;> decide

/-- 决定一侧的监督已经履行。 -/
@[legal_model] def decisionSupervisionPerformance :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p4, methods := [.literal]
     conclusion := "决定一侧的监督已经履行。"
     scopeNote := "不推定执行一侧已监督。"
     externalFacts := ["是否为人民检察院", "已经监督安置教育决定"] },
    fun p d => (p).and d⟩

theorem decisionSupervisionPerformance_iff (p d : FactStatus) :
    decisionSupervisionPerformance.expected p d = .established ↔
      p = .established ∧ d = .established := by
  cases p <;> cases d <;> decide

theorem decisionSupervisionPerformance_negated_iff (p d : FactStatus) :
    decisionSupervisionPerformance.expected p d = .negated ↔
      p = .negated ∨ d = .negated := by
  cases p <;> cases d <;> decide

/-- 执行一侧的监督已经履行。 -/
@[legal_model] def executionSupervisionPerformance :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p4, methods := [.literal]
     conclusion := "执行一侧的监督已经履行。"
     scopeNote := "不推定决定一侧已监督。"
     externalFacts := ["是否为人民检察院", "已经监督安置教育执行"] },
    fun p e => (p).and e⟩

theorem executionSupervisionPerformance_iff (p e : FactStatus) :
    executionSupervisionPerformance.expected p e = .established ↔
      p = .established ∧ e = .established := by
  cases p <;> cases e <;> decide

theorem executionSupervisionPerformance_negated_iff (p e : FactStatus) :
    executionSupervisionPerformance.expected p e = .negated ↔
      p = .negated ∨ e = .negated := by
  cases p <;> cases e <;> decide

/-- 决定与执行两侧的监督均已履行。 -/
@[legal_model] def procuratorateSupervision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p4, methods := [.literal]
     conclusion := "决定与执行两侧的监督均已履行。"
     scopeNote := "合并履行检查；一侧未履行不等于另一侧未履行或监督义务不存在。"
     externalFacts := ["是否为人民检察院", "已经监督安置教育决定", "已经监督安置教育执行"] },
    fun p d e => ((p).and d).and e⟩

theorem procuratorateSupervision_iff (p d e : FactStatus) :
    procuratorateSupervision.expected p d e = .established ↔
      p = .established ∧ d = .established ∧ e = .established := by
  cases p <;> cases d <;> cases e <;> decide

theorem procuratorateSupervision_negated_iff (p d e : FactStatus) :
    procuratorateSupervision.expected p d e = .negated ↔
      p = .negated ∨ d = .negated ∨ e = .negated := by
  cases p <;> cases d <;> cases e <;> decide

/-! ## 年度序列与回归

序列中的每个记录是一年；同一序列固定在安置状态和责任机构。
逐年检验评估是否履行，与解除意见的两项实质事实分别核对，不从评估行为推定结论。
-/

/-- 一个整年的外部事实输入。 -/
@[legal_auxiliary "逐年事实记录；法律判断由评估与解除意见法律模型承担。"]
structure YearReview where
  reformed : FactStatus
  notDangerous : FactStatus
  evaluated : FactStatus

/-- 适格主体固定；任意一年只要缺一个实质条件，该年不触发解除意见。 -/
theorem no_release_across_any_number_of_years (years : List YearReview)
    (h : ∀ y ∈ years, y.reformed = .negated ∨ y.notDangerous = .negated) :
    ∀ y ∈ years,
      releaseOpinionDuty.expected .established .established y.reformed y.notDangerous =
        .negated := by
  intro y hy
  rcases h y hy with hReformed | hDangerous
  · exact (releaseOpinionDuty_negated_iff _ _ _ _).mpr (Or.inr (Or.inr (Or.inl hReformed)))
  · exact (releaseOpinionDuty_negated_iff _ _ _ _).mpr (Or.inr (Or.inr (Or.inr hDangerous)))

/-- 在整个序列都属于安置期间、责任机构适格时，每年都须评估。
实际是否评估由右侧逐年判断，而不是在前提中假定已经履行。 -/
theorem annual_duty_holds_every_year (years : List YearReview) :
    ∀ y ∈ years,
      annualEvaluationDuty.expected .established .established = .established ∧
      annualEvaluationPerformance.expected .established .established y.evaluated = y.evaluated :=
  fun y _ => by cases y.evaluated <;> decide

/-- 未申请或申请事实未知，只改变行使结果。 -/
theorem application_right_not_lost_by_nonexercise (a : FactStatus) :
    applicationRight.expected .established = .established ∧
    applicationExercise.expected .established a = a := by
  cases a <;> decide

/-- 迟评不取消义务。 -/
theorem assessment_duty_not_lost_by_delay (b : FactStatus) :
    assessmentDuty.expected .established .established = .established ∧
    assessmentPerformance.expected .established .established b = b := by
  cases b <;> decide

/-- 漏抄或抄送事实未核，不取消适用的两个抄送要求。 -/
theorem copy_duties_not_lost_by_nonperformance (s : FactStatus) :
    recommendationCopyDuty.expected .established .established = .established ∧
    decisionCopyDuty.expected .established .established = .established ∧
    recommendationCopyPerformance.expected .established .established .established s = s ∧
    decisionCopyPerformance.expected .established .established .established s = s := by
  cases s <;> decide

example : applicationRight.expected .negated = .negated ∧
    applicationRight.expected .undetermined = .undetermined ∧
    annualEvaluationDuty.expected .established .negated = .negated ∧
    annualEvaluationDuty.expected .established .undetermined = .undetermined := by decide

example : decisionSupervisionPerformance.expected .established .established = .established ∧
    executionSupervisionPerformance.expected .established .negated = .negated ∧
    executionSupervisionDuty.expected .established = .established ∧
    procuratorateSupervision.expected .established .established .negated = .negated := by decide

example :
    [YearReview.mk .negated .established .established,
     YearReview.mk .established .negated .negated].map
      (fun y => releaseOpinionDuty.expected .established .established y.reformed y.notDangerous) =
      [.negated, .negated] := by decide

example :
    [YearReview.mk .negated .established .established,
     YearReview.mk .established .established .negated].map
      (fun y => releaseOpinionDuty.expected .established .established y.reformed y.notDangerous) =
      [.negated, .established] := by decide

example :
    [assessmentDuty.reading.source,
     assessmentPerformance.reading.source,
     hearingDuty.reading.source,
     hearingPerformance.reading.source,
     recommendationDuty.reading.source,
     recommendationPerformance.reading.source,
     recommendationCopyDuty.reading.source,
     recommendationCopyPerformance.reading.source,
     decisionDuty.reading.source,
     decisionPerformance.reading.source,
     decisionCopyDuty.reading.source,
     decisionCopyPerformance.reading.source,
     reconsiderationRight.reading.source,
     reconsiderationExercise.reading.source,
     provincialOrganization.reading.source,
     annualEvaluationDuty.reading.source,
     annualEvaluationPerformance.reading.source,
     releaseOpinionDuty.reading.source,
     releaseDecisionAuthority.reading.source,
     applicationRight.reading.source,
     applicationExercise.reading.source,
     decisionSupervisionDuty.reading.source,
     executionSupervisionDuty.reading.source,
     decisionSupervisionPerformance.reading.source,
     executionSupervisionPerformance.reading.source,
     procuratorateSupervision.reading.source].map
      (fun x => (x.provision.article, x.provision.paragraph)) =
      [(30, "1"), (30, "1"), (30, "1"), (30, "1"), (30, "1"), (30, "1"), (30, "1"), (30, "1"), (30, "2"), (30, "2"), (30, "2"), (30, "2"), (30, "2"), (30, "2"), (30, "3"), (30, "3"), (30, "3"), (30, "3"), (30, "3"), (30, "3"), (30, "3"), (30, "4"), (30, "4"), (30, "4"), (30, "4"), (30, "4")] := by decide

example :
    (assessmentDuty.reading.source.provision.law,
     assessmentDuty.reading.source.provision.edition) =
      (LawSource.LawIdentity.registered "cn_04_060", "2018-04-27") := by decide

end CnLaw.Semantics.Counterterrorism.PlacementEducation
