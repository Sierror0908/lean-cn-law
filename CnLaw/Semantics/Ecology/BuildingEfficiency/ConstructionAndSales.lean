import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国节约能源法》建筑节能与售房责任
2018-10-26 第二次修正并施行。第35、79条分开判断工程和参建单位，
第37条核公共建筑运行，第36、80条跟踪同一开发企业的同一销售事项。
末尾仅比较《民用建筑节能条例》第43条与未明示罚款的数额，不决定规范适用。
金额为整数分，事实均按本次核查时点输入，未核实保留未定。
https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673623.shtml
-/

namespace CnLaw.Semantics.BuildingEfficiency
open CnLaw CnLaw.Organization

/-- 分列审批禁令、停工并限期改正命令、销售及使用禁令。 -/
@[legal_model] structure Controls where
  noApproval : FactStatus
  stopAfterStart : FactStatus
  stopBeforeCompletion : FactStatus
  noSaleOrUse : FactStatus
  deriving DecidableEq

@[legal_model] def project : LegalModel (FactStatus → FactStatus → FactStatus → Controls) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 35, "2"⟩,
       "不符合建筑节能标准的建筑工程，建设主管部门不得批准开工建设；已经开工建设的，应当责令停止施工、限期改正；已经建成的，不得销售或者使用。"⟩
     methods := [.literal, .systematic]
     conclusion := "不达标统领三项。建设主管部门不得批准开工，建成后禁售禁用。停工并限改按曾开工与开工未建成两种读法并列。"
     scopeNote := "不推断完工后仍有施工可停。条件消失不等于自动撤销既有决定。"
     externalFacts := ["工程当前不达标、已经开工、已经建成。"] },
   fun fails started built => ⟨fails, fails.and started, (fails.and started).and built.not, fails.and built⟩⟩

theorem construction_steps (s b : FactStatus) :
    project.expected .established s b = ⟨.established, s, s.and b.not, b⟩ := by
  cases s <;> cases b <;> rfl

/-- 已建成且曾不合格，重新核定达标和仍未查清的结果不同。 -/
theorem recheck (s : FactStatus) :
    (project.expected .established s .established).noSaleOrUse = .established ∧
    (project.expected .undetermined s .established).noSaleOrUse = .undetermined ∧
    project.expected .negated s .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  cases s <;> decide

/-- 对同一工程的停工并限改命令作解释比较。两项都未认定为有权解释。 -/
@[legal_model] def stopReadings :
    LegalModel (Interpretation.Candidate Controls × Interpretation.Candidate Controls) :=
  ⟨{ source := project.reading.source
     methods := [.literal, .systematic]
     conclusion := "已开工可按历史事实理解，也可结合后接的已建成分句理解为施工阶段。"
     scopeNote := "只比较停工并限改这一组合命令。第79条另行责改不受此比较支配。" },
   ({ id := "started", provisionId := "cn_07_011:2018-10-26:35.2"
      methods := [.literal]
      basis := { kind := .statutoryText, sourceTitle := "节约能源法第35条第2款"
                 scopeNote := "已经开工未明写终点。" }
      status := .unverified
      applies := fun c => c.noApproval = .established
      holds := fun c => c.stopAfterStart = .established },
    { id := "under-construction", provisionId := "cn_07_011:2018-10-26:35.2"
      methods := [.systematic]
      basis := { kind := .statutoryText, sourceTitle := "节约能源法第35条第2款"
                 scopeNote := "停工以施工尚可停止为背景，已建成另列。" }
      status := .unverified
      applies := fun c => c.noApproval = .established
      holds := fun c => c.stopBeforeCompletion = .established })⟩

theorem completion_divergence (b : FactStatus) :
    let c := project.expected .established .established b
    stopReadings.expected.1.applies c ∧ stopReadings.expected.2.applies c ∧
    stopReadings.expected.1.holds c ∧
    (stopReadings.expected.2.holds c ↔ b = .negated) ∧
    c.stopBeforeCompletion = b.not ∧ c.noSaleOrUse = b := by
  cases b <;> simp [stopReadings, project, FactStatus.and, FactStatus.not]

/-- 一次按一个已核实的参建身份判断，建设、设计、施工、监理分别取证。 -/
@[legal_model, legal_non_action] inductive Role where
  | owner | designer | builder | supervisor
  deriving DecidableEq

@[legal_model] def participants : LegalModel (List Role) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 35, "1"⟩,
       "建筑工程的建设、设计、施工和监理单位应当遵守建筑节能标准。"⟩
     methods := [.literal]
     conclusion := "四类单位各自负遵守标准的义务。"
     scopeNote := "工程不达标不能替代各单位违反标准的认定。" },
   [.owner, .designer, .builder, .supervisor]⟩

@[legal_model] def participantTerms : LegalModel.EnumerationMapping participants where
  entries := [("建设", [.owner]), ("设计", [.designer]), ("施工", [.builder]), ("监理单位", [.supervisor])]

@[legal_model] def professionals : LegalModel (List Role) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 79, "2"⟩,
       "设计单位、施工单位、监理单位违反建筑节能标准的，由建设主管部门责令改正，处十万元以上五十万元以下罚款；情节严重的，由颁发资质证书的部门降低资质等级或者吊销资质证书；造成损失的，依法承担赔偿责任。"⟩
     methods := [.literal]
     conclusion := "分号后两项仍以本款三类单位为主体。"
     scopeNote := "建设单位另按第一款核查。" }, [.designer, .builder, .supervisor]⟩

@[legal_model] def professionalTerms : LegalModel.EnumerationMapping professionals where
  entries := [("设计单位", [.designer]), ("施工单位", [.builder]), ("监理单位", [.supervisor])]

/-- 分别表示建设主管部门责令改正、应罚且拟罚额合限、发证部门降级或吊证、依法赔偿。 -/
@[legal_model] structure Liability where
  correction : FactStatus
  fineFits : FactStatus
  certificate : FactStatus
  damages : FactStatus
  deriving DecidableEq

/-- 只核对闭区间，不把金额不合限解释为免责。 -/
@[legal_auxiliary "通用自然数闭区间判断，无具体金额或法律效果"]
def within (lo hi n : Nat) : FactStatus := if lo ≤ n ∧ n ≤ hi then .established else .negated

@[legal_model] def liability :
    LegalModel (Role → FactStatus → FactStatus → FactStatus → Nat → Liability) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 79, "1"⟩,
       "建设单位违反建筑节能标准的，由建设主管部门责令改正，处二十万元以上五十万元以下罚款。"⟩
     supporting := [⟨professionals.reading.source, .relatedProvision, "第二款另定起罚额及两项附随后果。"⟩,
       ⟨participants.reading.source, .relatedProvision, "按负有义务的单位逐一查明违反事实。"⟩]
     methods := [.literal, .systematic]
     conclusion := "两款均须责令改正并处罚款。第二款降级或吊证取决于情节严重，赔偿另看致损。"
     scopeNote := "只判断本条明定后果，不排除其他赔偿依据，不选择具体资质处分。"
     externalFacts := ["身份、该单位违反标准、情节严重、因该违反造成损失、拟罚金额（分）。"] },
   fun role breach serious loss n =>
     let special := decide (role ∈ professionals.expected)
     let violation := (FactStatus.ofBool (decide (role ∈ participants.expected))).and breach
     let extra := violation.and (FactStatus.ofBool special)
     ⟨violation, violation.and (within (if special then 10000000 else 20000000) 50000000 n),
       extra.and serious, extra.and loss⟩⟩

theorem separate_responsibility (r : Role) (s b g l : FactStatus) (n : Nat) :
    (project.expected .established s b).noApproval = .established ∧
    liability.expected r .negated g l n = ⟨.negated, .negated, .negated, .negated⟩ := by
  cases r <;> exact ⟨rfl, rfl⟩

theorem role_ranges (r : Role) (v g l : FactStatus) (n : Nat) :
    (liability.expected r v g l n).fineFits = .established ↔
      v = .established ∧ (if r = .owner then 20000000 else 10000000) ≤ n ∧ n ≤ 50000000 := by
  cases r <;> simp [liability, participants, professionals, within, FactStatus.and_eq_established_iff,
    FactStatus.ofBool]

theorem independent_consequences (r : Role) (g l : FactStatus) (n : Nat) :
    let x := liability.expected r .established g l n
    x.correction = .established ∧
    (x.certificate, x.damages) = if r = .owner then (.negated, .negated) else (g, l) := by
  cases r <;> cases g <;> cases l <;> exact ⟨rfl, rfl⟩

/-- 公共建筑使用空调采暖或制冷，任一用途即纳入。 -/
@[legal_model] def temperature :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 37, "1"⟩,
       "使用空调采暖、制冷的公共建筑应当实行室内温度控制制度。具体办法由国务院建设主管部门制定。"⟩
     methods := [.literal]
     conclusion := "并列两种用法，核查公共建筑是否负有且未履行温控制度义务。"
     scopeNote := "不设温度数值，不核定具体办法制定权限或个案豁免。"
     externalFacts := ["公共建筑、用空调采暖、用空调制冷、已实行制度。"] },
   fun pub heat cool implemented => (pub.and (heat.or cool)).and implemented.not⟩

theorem temperature_iff (p h c i : FactStatus) :
    temperature.expected p h c i = .established ↔
      p = .established ∧ (h = .established ∨ c = .established) ∧ i = .negated := by
  cases p <;> cases h <;> cases c <;> cases i <;> decide

theorem cooling_suffices (h : FactStatus) :
    temperature.expected .established h .established .negated = .established ∧
    temperature.expected .established h .established .undetermined = .undetermined := by
  cases h <;> decide

@[legal_source] def saleText : LawSource.SourceText where
  provision := ⟨.registered "cn_07_011", "2018-10-26", 36, "1"⟩
  quotation := "房地产开发企业在销售房屋时，应当向购买人明示所售房屋的节能措施、保温工程保修期等信息，在房屋买卖合同、质量保证书和使用说明书中载明，并对其真实性、准确性负责。"

/-- 三份载体，分别核对是否载明应披露的信息。 -/
@[legal_model, legal_non_action] inductive Document where
  | contract | warranty | manual
  deriving DecidableEq

@[legal_model] def documents : LegalModel (List Document) :=
  ⟨{ source := saleText
     methods := [.literal]
     conclusion := "并列载体由和连接，须逐份载明。"
     scopeNote := "不由文件存在推定内容已载明。" }, [.contract, .warranty, .manual]⟩

@[legal_model] def documentTerms : LegalModel.EnumerationMapping documents where
  entries := [("房屋买卖合同", [.contract]), ("质量保证书", [.warranty]), ("使用说明书", [.manual])]

/-- 每个披露渠道各自核实两项明列信息以及是否满足其余适用披露要求。 -/
@[legal_model] structure Information where
  measures : FactStatus
  warrantyPeriod : FactStatus
  remainingRequirementsMet : FactStatus

@[legal_model] def complete (i : Information) : FactStatus :=
  (i.measures.and i.warrantyPeriod).and i.remainingRequirementsMet

@[legal_model] structure Sale where
  developerSelling : FactStatus
  shownToBuyer : Information
  recorded : Document → Information
  truthful : FactStatus
  accurate : FactStatus

/-- 未明示与整体履行存在缺项分开输出。 -/
@[legal_model] def disclosure : LegalModel (Sale → FactStatus × FactStatus) :=
  ⟨{ source := saleText
     methods := [.literal]
     conclusion := "逐项核明示，另将三份文件、真实性和准确性合并核查。缺一份载明不直接等于未明示。"
     scopeNote := "等所及的其他应披露内容由外部核定。无其他适用要求时该项满足。"
     externalFacts := ["开发企业售房、向购买人明示和各文件载明情况、信息真实及准确。"] },
   fun s =>
     let shown := complete s.shownToBuyer
     let written := FactStatus.all (documents.expected.map fun d => complete (s.recorded d))
     (s.developerSelling.and shown.not,
      s.developerSelling.and (((shown.and written).and s.truthful).and s.accurate).not)⟩

theorem compliance_iff (s : Sale) (h : s.developerSelling = .established) :
    (disclosure.expected s).2 = .negated ↔
      ((complete s.shownToBuyer = .established ∧
        (∀ d, complete (s.recorded d) = .established)) ∧
        s.truthful = .established) ∧ s.accurate = .established := by
  have neg (x : FactStatus) : x.not = .negated ↔ x = .established := by cases x <;> decide
  simp only [disclosure, h, FactStatus.established_and, neg, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff, List.forall_mem_map]
  have allDocs (d : Document) : d ∈ documents.expected := by cases d <;> decide
  simp [allDocs]

theorem disclosure_failure (s : Sale) :
    (disclosure.expected s).1 = .established ↔
      s.developerSelling = .established ∧
      (s.shownToBuyer.measures = .negated ∨ s.shownToBuyer.warrantyPeriod = .negated ∨
       s.shownToBuyer.remainingRequirementsMet = .negated) := by
  rw [show (disclosure.expected s).1 = s.developerSelling.and (complete s.shownToBuyer).not
        from rfl, FactStatus.and_eq_established_iff]
  apply and_congr_right
  intro _
  generalize s.shownToBuyer = i
  obtain ⟨m, w, r⟩ := i
  cases m <;> cases w <;> cases r <;> decide

theorem other_information_pending (s : Sale) (h : s.developerSelling = .established)
    (i : s.shownToBuyer = ⟨.established, .established, .undetermined⟩) :
    (disclosure.expected s).1 = .undetermined := by
  simp only [disclosure, h, i]
  rfl

/-- 未明示的限改、逾期罚款，及虚假宣传的改正、罚款。两项罚款均核拟罚额。 -/
@[legal_model] structure Enforcement where
  orderByDeadline : FactStatus
  omissionFine : FactStatus
  correctPromotion : FactStatus
  promotionFine : FactStatus

@[legal_model] def enforcement :
    LegalModel (Sale → FactStatus → FactStatus → FactStatus → Nat → Enforcement) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 80, "1"⟩,
       "房地产开发企业违反本法规定，在销售房屋时未向购买人明示所售房屋的节能措施、保温工程保修期等信息的，由建设主管部门责令限期改正，逾期不改正的，处三万元以上五万元以下罚款；对以上信息作虚假宣传的，由建设主管部门责令改正，处五万元以上二十万元以下罚款。"⟩
     supporting := [⟨saleText, .relatedProvision, "以明示义务界定信息范围，另查虚假宣传事实。"⟩]
     methods := [.literal, .systematic]
     conclusion := "建设主管部门对未明示先限改，实际限改后逾期未改才罚。虚假宣传直接责改并罚。"
     scopeNote := "仅核开发企业售房场景。两项分别检验同一候选金额，不合并处罚，不推定宣传发生。"
     externalFacts := ["售房事实、已作限改命令、该期限届满仍未改、对上述信息虚假宣传、候选金额（分）。"] },
   fun s ordered overdue falseAd n =>
     let omission := (disclosure.expected s).1
     let promotion := s.developerSelling.and falseAd
     ⟨omission, ((omission.and ordered).and overdue).and (within 3000000 5000000 n),
       promotion, promotion.and (within 5000000 20000000 n)⟩⟩

theorem omission_iff (s : Sale) (o t a : FactStatus) (n : Nat) :
    (enforcement.expected s o t a n).omissionFine = .established ↔
      ((s.developerSelling = .established ∧ complete s.shownToBuyer = .negated) ∧
        o = .established) ∧ t = .established ∧ 3000000 ≤ n ∧ n ≤ 5000000 := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [enforcement, disclosure, within, FactStatus.and_eq_established_iff, neg, and_assoc]

theorem promotion_iff (s : Sale) (o t a : FactStatus) (n : Nat) :
    (enforcement.expected s o t a n).promotionFine = .established ↔
      (s.developerSelling = .established ∧ a = .established) ∧ 5000000 ≤ n ∧ n ≤ 20000000 := by
  simp [enforcement, within, FactStatus.and_eq_established_iff]

theorem missing_manual (s : Sale) (h : s.developerSelling = .established)
    (i : complete s.shownToBuyer = .established)
    (m : complete (s.recorded .manual) = .negated) (o t a : FactStatus) (n : Nat) :
    (disclosure.expected s).2 = .established ∧
    (enforcement.expected s o t a n).orderByDeadline = .negated ∧
    (enforcement.expected s o t a n).omissionFine = .negated := by
  simp only [enforcement, disclosure, documents, List.map, FactStatus.all, h, i, m]
  cases complete (s.recorded .contract) <;> cases complete (s.recorded .warranty) <;> exact ⟨rfl, rfl, rfl⟩

/-- 即使填入逾期，实际未责令限改也不能启动未明示罚款。虚假宣传独立处理。 -/
theorem no_order (s : Sale) (h : s.developerSelling = .established)
    (t : FactStatus) (n : Nat) (lo : 5000000 ≤ n) (hi : n ≤ 20000000) :
    (enforcement.expected s .negated t .established n).omissionFine = .negated ∧
    (enforcement.expected s .negated t .established n).correctPromotion = .established ∧
    (enforcement.expected s .negated t .established n).promotionFine = .established := by
  refine ⟨?_, ?_, (promotion_iff ..).2 ⟨⟨h, rfl⟩, lo, hi⟩⟩
  · simp only [enforcement]
    cases (disclosure.expected s).1 <;> rfl
  · simp only [enforcement, h]
    rfl

theorem pending_deadline (s : Sale) (h : (disclosure.expected s).1 = .established)
    (a : FactStatus) (n : Nat) (lo : 3000000 ≤ n) (hi : n ≤ 5000000) :
    (enforcement.expected s .established .undetermined a n).omissionFine = .undetermined := by
  simp only [enforcement, h, within, ite_eq_left (And.intro lo hi)]
  rfl

/-- 只比较同一未明示行为在两个条文下的金额约束。总额指交付使用的房屋销售总额。
https://www.mee.gov.cn/ywgz/fgbz/xzfg/202610/t20261009_1175945.shtml -/
@[legal_model] def cap : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := ⟨⟨.registered "1825", "2026-08-15", 43, "1"⟩,
       "逾期未改正的，处交付使用的房屋销售总额2%以下的罚款"⟩
     methods := [.literal]
     conclusion := "上限包含等值，交叉相乘避免舍入。"
     scopeNote := "只核条例上限。商品房范围、行为同一性、适用依据和销售总额另核。"
     externalFacts := ["交付使用的房屋销售总额与拟罚款，均以分计。"] },
   fun total n => decide (100 * n ≤ 2 * total)⟩

/-- 同时满足两处金额限制的数存在，当且仅当基数至少为150万元。不推定应当同时适用。 -/
theorem common_amount_iff (s : Sale) (h : (disclosure.expected s).1 = .established)
    (a : FactStatus) (total : Nat) :
    (∃ n, (enforcement.expected s .established .established a n).omissionFine = .established ∧
      cap.expected total n = true) ↔ 150000000 ≤ total := by
  simp [enforcement, h, FactStatus.established_and, within, cap]
  constructor
  · rintro ⟨n, ⟨lo, _⟩, bound⟩
    omega
  · intro ht
    exact ⟨3000000, by omega⟩

/-- 核算分界两侧各一分，另用共同金额定理排除分界以下的其他金额。 -/
theorem cap_edges (s : Sale) (h : (disclosure.expected s).1 = .established) (a : FactStatus) :
    (enforcement.expected s .established .established a 3000000).omissionFine = .established ∧
    cap.expected 149999999 3000000 = false ∧ cap.expected 150000000 3000000 = true ∧
    cap.expected 150000001 3000000 = true := by
  simp only [enforcement, h]
  exact ⟨rfl, rfl, rfl, rfl⟩

-- 合成见证：应明示的保修期确实漏告，已限改且逾期未改，宣传事实未明。
example :
    let s : Sale := ⟨.established, ⟨.established, .negated, .established⟩,
      fun _ => ⟨.established, .established, .established⟩, .established, .established⟩
    (enforcement.expected s .established .established .undetermined 2999999).omissionFine = .negated ∧
    (enforcement.expected s .established .established .undetermined 3000000).omissionFine = .established ∧
    (enforcement.expected s .established .established .undetermined 3000001).omissionFine = .established := by
  decide

-- 金额证明不读取条号，另锁定工程阶段、单位分流、披露与配套上限的条款位置。
example :
    [project.reading.source, participants.reading.source, professionals.reading.source,
     liability.reading.source, temperature.reading.source, documents.reading.source,
     enforcement.reading.source, cap.reading.source].map
        (fun x => (x.provision.article, x.provision.paragraph)) =
      [(35, "2"), (35, "1"), (79, "2"), (79, "1"), (37, "1"), (36, "1"),
       (80, "1"), (43, "1")] := by decide

/-! ## NormVerify 逐条原文—规则机器对照投影（第35、36、37、79、80条） -/

/-- 第35条第1款：建筑工程参建各方遵守建筑节能标准义务。 -/
@[legal_model, legal_non_action] inductive Art35p1Clause where
  | complyWithBuildingEnergyStandard
  deriving DecidableEq, Repr

@[legal_model] def art35p1Scope : LegalModel (List Art35p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 35) "1"
    "建筑工程的建设、设计、施工和监理单位应当遵守建筑节能标准。").literalModel
    "建筑工程的建设、设计、施工和监理单位应当遵守建筑节能标准。"
    "对应第35条第1款。"
    [.complyWithBuildingEnergyStandard]

@[legal_model] def art35p1Mapping : LegalModel.EnumerationMapping art35p1Scope :=
  art35p1Scope.mapSingle "建筑工程的建设、设计、施工和监理单位应当遵守建筑节能标准。"

@[norm_projection] def art35p1Projection :
    LegalModel.EnumerationProjection art35p1Scope :=
  art35p1Mapping.statement .duty "建筑工程的建设、设计、施工和监理单位"
    (decode := art35p1Mapping.decodeExact
      "遵守建筑节能标准"
      "建筑工程的建设、设计、施工和监理单位应当遵守建筑节能标准。")

/-- 第35条第2款前段：建设主管部门不得批准不达标建筑工程开工建设。 -/
@[legal_model, legal_non_action] inductive Art35p2aClause where
  | banApprovalOfNonCompliantProject
  deriving DecidableEq, Repr

@[legal_model] def art35p2aScope : LegalModel (List Art35p2aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 35) "2"
    "不符合建筑节能标准的建筑工程，建设主管部门不得批准开工建设；").literalModel
    "不符合建筑节能标准的建筑工程，建设主管部门不得批准开工建设。"
    "对应第35条第2款第1分句。"
    [.banApprovalOfNonCompliantProject]

@[legal_model] def art35p2aMapping : LegalModel.EnumerationMapping art35p2aScope :=
  art35p2aScope.mapSingle "不符合建筑节能标准的建筑工程，建设主管部门不得批准开工建设；"

@[norm_projection] def art35p2aProjection :
    LegalModel.EnumerationProjection art35p2aScope :=
  art35p2aMapping.statement .prohibition "建设主管部门"
    (decode := art35p2aMapping.decodeExact
      "批准不符合建筑节能标准的建筑工程开工建设"
      "不符合建筑节能标准的建筑工程，建设主管部门不得批准开工建设；")
    (prerequisites := ["建筑工程不符合建筑节能标准"])

/-- 第35条第2款中段：已经开工建设的责令停止施工、限期改正（上游抽取记录仅列「已经开工建设的」，未带入前段「不符合建筑节能标准的建筑工程」总前提，故仅保留原文字符映射而不附 `@[norm_projection]`，使第35条诚实保留为部分覆盖待复核）。 -/
@[legal_model, legal_non_action] inductive Art35p2bClause where
  | orderStopAndRectify
  deriving DecidableEq, Repr

@[legal_model] def art35p2bScope : LegalModel (List Art35p2bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 35) "2"
    "已经开工建设的，应当责令停止施工、限期改正；").literalModel
    "不符合建筑节能标准的建筑工程已经开工建设的，应当责令停止施工、限期改正。"
    "仅补齐第35条第2款第2分句原文字符映射；因上游抽取记录未带入前段不达标总前提，不附投影以避免支撑整条完整结论。"
    [.orderStopAndRectify]

@[legal_model] def art35p2bMapping : LegalModel.EnumerationMapping art35p2bScope :=
  art35p2bScope.mapSingle "已经开工建设的，应当责令停止施工、限期改正；"

/-- 第35条第2款后段：已经建成的不得销售或者使用。 -/
@[legal_model, legal_non_action] inductive Art35p2cClause where
  | banSaleOrUseOfCompletedBuilding
  deriving DecidableEq, Repr

@[legal_model] def art35p2cScope : LegalModel (List Art35p2cClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 35) "2"
    "已经建成的，不得销售或者使用。").literalModel
    "已经建成的，不得销售或者使用。"
    "对应第35条第2款第3分句。"
    [.banSaleOrUseOfCompletedBuilding]

@[legal_model] def art35p2cMapping : LegalModel.EnumerationMapping art35p2cScope :=
  art35p2cScope.mapSingle "已经建成的，不得销售或者使用。"

@[norm_projection] def art35p2cProjection :
    LegalModel.EnumerationProjection art35p2cScope :=
  art35p2cMapping.statement .prohibition "任何单位"
    (decode := art35p2cMapping.decodeExact
      "销售或者使用不符合建筑节能标准的已建成建筑工程"
      "已经建成的，不得销售或者使用。")
    (prerequisites := ["已经建成的"])

/-- 第35条第3款：建设主管部门加强在建建筑工程执行建筑节能标准的监督检查。 -/
@[legal_model, legal_non_action] inductive Art35p3Clause where
  | superviseOngoingConstruction
  deriving DecidableEq, Repr

@[legal_model] def art35p3Scope : LegalModel (List Art35p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 35) "3"
    "建设主管部门应当加强对在建建筑工程执行建筑节能标准情况的监督检查。").literalModel
    "建设主管部门应当加强对在建建筑工程执行建筑节能标准情况的监督检查。"
    "对应第35条第3款。"
    [.superviseOngoingConstruction]

@[legal_model] def art35p3Mapping : LegalModel.EnumerationMapping art35p3Scope :=
  art35p3Scope.mapSingle "建设主管部门应当加强对在建建筑工程执行建筑节能标准情况的监督检查。"

@[norm_projection] def art35p3Projection :
    LegalModel.EnumerationProjection art35p3Scope :=
  art35p3Mapping.statement .duty "建设主管部门"
    (decode := art35p3Mapping.decodeExact
      "加强对在建建筑工程执行建筑节能标准情况的监督检查"
      "建设主管部门应当加强对在建建筑工程执行建筑节能标准情况的监督检查。")

/-- 第36条第1款：房地产开发企业售房明示、载明及真实准确性义务。 -/
@[legal_model, legal_non_action] inductive Art36p1Clause where
  | discloseAndRecordEnergyInfo
  deriving DecidableEq, Repr

@[legal_model] def art36p1Scope : LegalModel (List Art36p1Clause) :=
  saleText.literalModel
    "房地产开发企业售房时应当向购买人明示、在三份文件载明节能信息并对其真实性准确性负责。"
    "对应第36条第1款。"
    [.discloseAndRecordEnergyInfo]

@[legal_model] def art36p1Mapping : LegalModel.EnumerationMapping art36p1Scope :=
  art36p1Scope.mapSingle
    "房地产开发企业在销售房屋时，应当向购买人明示所售房屋的节能措施、保温工程保修期等信息，在房屋买卖合同、质量保证书和使用说明书中载明，并对其真实性、准确性负责。"

@[norm_projection] def art36p1Projection :
    LegalModel.EnumerationProjection art36p1Scope :=
  art36p1Mapping.statement .duty "房地产开发企业"
    (decode := art36p1Mapping.decodeExact
      "向购买人明示所售房屋的节能措施、保温工程保修期等信息，在房屋买卖合同、质量保证书和使用说明书中载明，并对其真实性、准确性负责"
      "房地产开发企业在销售房屋时，应当向购买人明示所售房屋的节能措施、保温工程保修期等信息，在房屋买卖合同、质量保证书和使用说明书中载明，并对其真实性、准确性负责。")
    (prerequisites := ["销售房屋时"])
    (proceduralTiming := some "销售房屋时")

/-- 第37条第1款前段：使用空调采暖制冷的公共建筑实行室内温度控制制度。 -/
@[legal_model, legal_non_action] inductive Art37p1aClause where
  | enforceIndoorTempControl
  deriving DecidableEq, Repr

@[legal_model] def art37p1aScope : LegalModel (List Art37p1aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 37) "1"
    "使用空调采暖、制冷的公共建筑应当实行室内温度控制制度。").literalModel
    "使用空调采暖、制冷的公共建筑应当实行室内温度控制制度。"
    "对应第37条第1款第1句。"
    [.enforceIndoorTempControl]

@[legal_model] def art37p1aMapping : LegalModel.EnumerationMapping art37p1aScope :=
  art37p1aScope.mapSingle "使用空调采暖、制冷的公共建筑应当实行室内温度控制制度。"

@[norm_projection] def art37p1aProjection :
    LegalModel.EnumerationProjection art37p1aScope :=
  art37p1aMapping.statement .duty "使用空调采暖、制冷的公共建筑"
    (decode := art37p1aMapping.decodeExact
      "实行室内温度控制制度"
      "使用空调采暖、制冷的公共建筑应当实行室内温度控制制度。")

/-- 第37条第1款后段：国务院建设主管部门制定具体办法。 -/
@[legal_model, legal_non_action] inductive Art37p1bClause where
  | formulateTempControlMeasures
  deriving DecidableEq, Repr

@[legal_model] def art37p1bScope : LegalModel (List Art37p1bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 37) "1"
    "具体办法由国务院建设主管部门制定。").literalModel
    "具体办法由国务院建设主管部门制定。"
    "对应第37条第1款第2句。"
    [.formulateTempControlMeasures]

@[legal_model] def art37p1bMapping : LegalModel.EnumerationMapping art37p1bScope :=
  art37p1bScope.mapSingle "具体办法由国务院建设主管部门制定。"

@[norm_projection] def art37p1bProjection :
    LegalModel.EnumerationProjection art37p1bScope :=
  art37p1bMapping.statement .authority "国务院建设主管部门"
    (decode := art37p1bMapping.decodeExact
      "制定具体办法"
      "具体办法由国务院建设主管部门制定。")

/-- 第79条第1款：建设单位违反建筑节能标准的责令改正与罚款。 -/
@[legal_model, legal_non_action] inductive Art79p1Clause where
  | penalizeOwnerBreach
  deriving DecidableEq, Repr

@[legal_model] def art79p1Scope : LegalModel (List Art79p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 79) "1"
    "建设单位违反建筑节能标准的，由建设主管部门责令改正，处二十万元以上五十万元以下罚款。").literalModel
    "建设单位违反建筑节能标准的，由建设主管部门责令改正并处二十万元以上五十万元以下罚款。"
    "对应第79条第1款。"
    [.penalizeOwnerBreach]

@[legal_model] def art79p1Mapping : LegalModel.EnumerationMapping art79p1Scope :=
  art79p1Scope.mapSingle "建设单位违反建筑节能标准的，由建设主管部门责令改正，处二十万元以上五十万元以下罚款。"

@[norm_projection] def art79p1Projection :
    LegalModel.EnumerationProjection art79p1Scope :=
  art79p1Mapping.statement .penalty "违反建筑节能标准的建设单位"
    (decode := art79p1Mapping.decodeExact
      "由建设主管部门责令改正，处二十万元以上五十万元以下罚款"
      "建设单位违反建筑节能标准的，由建设主管部门责令改正，处二十万元以上五十万元以下罚款。")
    (prerequisites := ["违反建筑节能标准"])
    (quantityConstraint := some "二十万元以上五十万元以下罚款")

/-- 第79条第2款：设计、施工、监理单位违反建筑节能标准的法律责任。 -/
@[legal_model, legal_non_action] inductive Art79p2Clause where
  | penalizeProfessionalBreach
  deriving DecidableEq, Repr

@[legal_model] def art79p2Scope : LegalModel (List Art79p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 79) "2"
    "设计单位、施工单位、监理单位违反建筑节能标准的，由建设主管部门责令改正，处十万元以上五十万元以下罚款；情节严重的，由颁发资质证书的部门降低资质等级或者吊销资质证书；造成损失的，依法承担赔偿责任。").literalModel
    "第79条第2款分三支适用：（1）基础分支：设计、施工、监理单位违反建筑节能标准的，由建设主管部门责令改正，处十万元以上五十万元以下罚款；（2）情节严重分支：仅在情节严重时，由颁发资质证书的部门降低资质等级或者吊销资质证书；（3）致损赔偿分支：仅在造成损失时，依法承担赔偿责任。后两项附加后果各自受独立条件约束，互不自动推导。"
    "对应第79条第2款；三类后果及其在情节严重与造成损失四种组合下的独立条件约束由既有模型 liability 及定理 independent_consequences 刻画。投影保留 proceduralTiming 字段原形（“情节严重的；造成损失的”）仅用于与上游锁定提取快照逐字对照，二者系实质触发条件而非程序办理期限，不得将本字段报为已核验的程序期限。"
    [.penalizeProfessionalBreach]

@[legal_model] def art79p2Mapping : LegalModel.EnumerationMapping art79p2Scope :=
  art79p2Scope.mapSingle
    "设计单位、施工单位、监理单位违反建筑节能标准的，由建设主管部门责令改正，处十万元以上五十万元以下罚款；情节严重的，由颁发资质证书的部门降低资质等级或者吊销资质证书；造成损失的，依法承担赔偿责任。"

@[norm_projection] def art79p2Projection :
    LegalModel.EnumerationProjection art79p2Scope :=
  art79p2Mapping.statement .penalty "违反建筑节能标准的设计单位、施工单位、监理单位"
    (decode := art79p2Mapping.decodeExact
      "由建设主管部门责令改正，处十万元以上五十万元以下罚款；情节严重的，由颁发资质证书的部门降低资质等级或者吊销资质证书；造成损失的，依法承担赔偿责任"
      "设计单位、施工单位、监理单位违反建筑节能标准的，由建设主管部门责令改正，处十万元以上五十万元以下罚款；情节严重的，由颁发资质证书的部门降低资质等级或者吊销资质证书；造成损失的，依法承担赔偿责任。")
    (prerequisites := ["违反建筑节能标准"])
    -- 仅用于对齐上游锁定提取快照的 when 字段；“情节严重的”“造成损失的”系实质触发条件，非程序办理期限。
    (proceduralTiming := some "情节严重的；造成损失的")
    (quantityConstraint := some "十万元以上五十万元以下罚款")

/-- 第80条第1款：房地产开发企业未明示或虚假宣传节能信息的行政处罚。 -/
@[legal_model, legal_non_action] inductive Art80p1Clause where
  | penalizeDisclosureOrFalseAd
  deriving DecidableEq, Repr

@[legal_model] def art80p1Scope : LegalModel (List Art80p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 80) "1"
    "房地产开发企业违反本法规定，在销售房屋时未向购买人明示所售房屋的节能措施、保温工程保修期等信息的，由建设主管部门责令限期改正，逾期不改正的，处三万元以上五万元以下罚款；对以上信息作虚假宣传的，由建设主管部门责令改正，处五万元以上二十万元以下罚款。").literalModel
    "房地产开发企业售房未明示信息限期改正与逾期罚款，以及虚假宣传责令改正与罚款。"
    "对应第80条第1款。"
    [.penalizeDisclosureOrFalseAd]

@[legal_model] def art80p1Mapping : LegalModel.EnumerationMapping art80p1Scope :=
  art80p1Scope.mapSingle
    "房地产开发企业违反本法规定，在销售房屋时未向购买人明示所售房屋的节能措施、保温工程保修期等信息的，由建设主管部门责令限期改正，逾期不改正的，处三万元以上五万元以下罚款；对以上信息作虚假宣传的，由建设主管部门责令改正，处五万元以上二十万元以下罚款。"

@[norm_projection] def art80p1Projection :
    LegalModel.EnumerationProjection art80p1Scope :=
  art80p1Mapping.statement .penalty
    "违反本法规定在销售房屋时未向购买人明示所售房屋的节能措施、保温工程保修期等信息或者对以上信息作虚假宣传的房地产开发企业"
    (decode := art80p1Mapping.decodeExact
      "由建设主管部门责令限期改正，逾期不改正的，处三万元以上五万元以下罚款；对以上信息作虚假宣传的，由建设主管部门责令改正，处五万元以上二十万元以下罚款"
      "房地产开发企业违反本法规定，在销售房屋时未向购买人明示所售房屋的节能措施、保温工程保修期等信息的，由建设主管部门责令限期改正，逾期不改正的，处三万元以上五万元以下罚款；对以上信息作虚假宣传的，由建设主管部门责令改正，处五万元以上二十万元以下罚款。")
    (prerequisites := [
      "违反本法规定",
      "在销售房屋时未向购买人明示所售房屋的节能措施、保温工程保修期等信息，或者对以上信息作虚假宣传"
    ])
    (proceduralTiming := some "逾期不改正的")
    (quantityConstraint := some "三万元以上五万元以下罚款；五万元以上二十万元以下罚款")

end CnLaw.Semantics.BuildingEfficiency
