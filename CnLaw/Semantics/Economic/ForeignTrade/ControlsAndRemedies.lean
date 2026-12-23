import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国对外贸易法》进出口管理、调查与贸易救济
2025-12-27 修订，2026-03-01 施行。商务部公布文本见
https://www.mofcom.gov.cn/zfxxgk/gkml/art/2025/art_fdc193e921ce4a298fe46e85c242b54e.html

第18、29条选项判断采取措施的事由，第17、21条查同一交易实际受何种管理。
第41、42条区分调查权限与程序，第45、47、48条只判国家可采取措施的实体要件。
每个输入均针对同一对象、同一方向和同一时点，事实有争议时填未定。
否定仅指所问条件不成立，不裁判其他依据、处罚、合同效力或最终通关结果。
-/

namespace CnLaw.Semantics.Economic.ForeignTrade.ControlsAndRemedies
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的确证条件，供各条拆分备选事实"] private theorem either_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 国家可以采取措施的部分事由 -/

@[legal_model] def goodsGround : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
    FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.4"
       "（四）国内供应短缺或者为有效保护可能用竭的自然资源的；"
     supporting := [⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.7"
       "（七）为建立或者加快建立国内特定产业的；", .relatedProvision, "建立产业为另一独立目的。"⟩,
       ⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1"
       "国家基于下列原因，可以禁止或者限制有关货物、技术进出口，或者采取其他必要的措施：", .relatedProvision, "有关货物、技术的措施权限。"⟩]
     methods := [.literal]
     conclusion := "供应短缺或有效保护可能用竭资源的目的均可单独成立，建立和加快建立国内特定产业亦各自足够。"
     scopeNote := "仅查第4、7项，不确定具体禁限措施或目录归属。"
     externalFacts := ["国内供应短缺、保护目的与资源性质、建立或加快建立国内特定产业的目的。"] },
   fun shortage conserve establish accelerate =>
     (shortage.or conserve).or (establish.or accelerate)⟩

theorem goods_ground_iff (s c e a : FactStatus) :
    goodsGround.expected s c e a = .established ↔
      (s = .established ∨ c = .established) ∨ (e = .established ∨ a = .established) := by
  simp only [goodsGround, either_yes]

@[legal_model] def serviceGround : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 29 "1.3"
       "（三）为建立或者加快建立国内特定服务产业的；"
     supporting := [⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 29 "1.4"
       "（四）为保障国家外汇收支平衡的；", .relatedProvision, "外汇收支平衡目的可独立成立。"⟩,
       ⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 29 "1"
       "国家基于下列原因，可以禁止或者限制有关的国际服务贸易，或者采取其他必要的措施：", .relatedProvision, "国际服务贸易的措施权限。"⟩]
     methods := [.literal]
     conclusion := "建立或加快建立的目的须指向国内特定服务产业。"
     scopeNote := "只问第3、4项，不以货物供应短缺替代服务产业目的。"
     externalFacts := ["分别核定两种服务产业目的及保障国家外汇收支平衡的目的。"] },
   fun establish accelerate balance => (establish.or accelerate).or balance⟩

theorem service_ground_iff (e a b : FactStatus) :
    serviceGround.expected e a b = .established ↔
      (e = .established ∨ a = .established) ∨ b = .established := by
  simp only [serviceGround, either_yes]

/-! ## 自动许可、备案与限制进出口许可 -/

/-- 分别核对主管部门或受托机构的应许可义务和海关验放的凭证条件。 -/
@[legal_model] def automatic :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 17 "2"
       "实行自动许可的进出口货物，收货人、发货人在办理海关报关手续前提出自动许可申请的，国务院对外贸易主管部门或者其委托的机构应当予以许可；海关凭提交的自动许可证明，办理验放手续。"
     supporting := [⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 17 "1"
       "国务院对外贸易主管部门基于监测进出口情况的需要，可以对部分自由进出口的货物实行进出口自动许可并发布其目录。", .relatedProvision, "须核实该自由进出口货物确已实行自动许可。"⟩]
     methods := [.literal]
     conclusion := "收货人或发货人报关前申请触发应许可义务，验放另查证明提交。"
     scopeNote := "申请人身份不符或不明时不判其申请效果。未满足时间条件不推出应拒绝。"
     externalFacts := ["实行自动许可、申请人身份、报关前提出申请、已提交自动许可证明。"] },
   fun covered party prior proof =>
     (if party = .established then covered.and prior else .undetermined, covered.and proof)⟩

theorem automatic_iff (c p t d : FactStatus) :
    (automatic.expected c p t d).1 = .established ↔
      p = .established ∧ c = .established ∧ t = .established := by
  by_cases h : p = .established <;> simp [automatic, h, FactStatus.and_eq_established_iff]

theorem proof_separate (t d : FactStatus) :
    automatic.expected .established .established t d = (t, d) := by
  simp [automatic, FactStatus.established_and]

example (c t d : FactStatus) :
    automatic.expected c .negated t d = (.undetermined, c.and d) := by rfl

/-- 以同一技术进出口合同为单位，分别问备案义务、法定去向是否已满足。 -/
@[legal_model] def filing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 17 "3"
       "进出口属于自由进出口的技术，应当向国务院对外贸易主管部门或者其委托的机构办理合同备案登记。"
     supporting := [⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 21 "1"
       "国家对限制进出口的货物，实行配额、许可证等方式管理；对限制进出口的技术，实行许可证管理。", .relatedProvision, "同笔技术交易若同时报作自由和限制，先复核分类。"⟩]
     methods := [.literal]
     conclusion := "自由进出口技术须备案，向主管部门或受托机构办理均可。"
     scopeNote := "自由与限制的分类证据冲突时两问均未定。第二问只核备案路径，不认定迟延。"
     externalFacts := ["自由、限制分类及向两个法定去向办理备案的事实。"] },
   fun free restricted central delegated =>
     if free = .established ∧ restricted = .established then (.undetermined, .undetermined)
     else (free, free.and (central.or delegated))⟩

theorem filing_route (c d : FactStatus) :
    (filing.expected .established .negated c d).2 = .established ↔
      c = .established ∨ d = .established := by
  simp [filing, FactStatus.established_and, either_yes]

@[legal_model] def management : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 21 "1"
       "国家对限制进出口的货物，实行配额、许可证等方式管理；"
     methods := [.literal]
     conclusion := "限制货物按配额或许可证管理均落入明列方式，等字保留其他方式。"
     scopeNote := "仅识别明列方式，不将关税配额自动算作本款配额。"
     externalFacts := ["货物受限及实际配额、许可证管理。"] },
   fun goods quota licence => goods.and (quota.or licence)⟩

@[legal_model] def technology : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 21 "1"
       "对限制进出口的技术，实行许可证管理。"
     supporting := [⟨filing.reading.source, .relatedProvision, "自由技术另走备案路径。"⟩]
     methods := [.literal]
     conclusion := "技术受限即有许可证管理要求。"
     scopeNote := "同一交易的分类冲突须复核，不把合同备案当作许可。"
     externalFacts := ["技术自由和受限分类。"] },
   fun free tech => if free = .established ∧ tech = .established then .undetermined else tech⟩

theorem technology_conflict (c d : FactStatus) :
    filing.expected .established .established c d = (.undetermined, .undetermined) ∧
    technology.expected .established .established = .undetermined := ⟨rfl, rfl⟩

theorem ground_without_control (c e a : FactStatus) :
    goodsGround.expected .established c e a = .established ∧
    management.expected .negated .negated .negated = .negated := by
  exact ⟨by cases c <;> cases e <;> cases a <;> rfl, rfl⟩

@[legal_model] def permission :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 21 "2"
       "实行配额、许可证管理的货物、技术，应当按照国务院规定经国务院对外贸易主管部门或者经其会同国务院其他有关部门许可，方可进口或者出口。"
     supporting := [⟨management.reading.source, .relatedProvision, "核定管理方式后再查许可。"⟩,
       ⟨technology.reading.source, .relatedProvision, "限制技术的许可证要求。"⟩]
     methods := [.literal]
     conclusion := "对实行配额或许可证管理的交易，须有主管部门单独或会同有关部门依国务院规定作出的许可。"
     scopeNote := "只判断本款许可条件适用且满足，不判断其他进出口条件。"
     externalFacts := ["实际受本款管理、按规定单独许可或共同许可。"] },
   fun managed alone joint => managed.and (alone.or joint)⟩

theorem goods_permission_iff (g q l a j : FactStatus) :
    permission.expected (management.expected g q l) a j = .established ↔
      (g = .established ∧ (q = .established ∨ l = .established)) ∧
      (a = .established ∨ j = .established) := by
  simp only [permission, management, FactStatus.and_eq_established_iff, either_yes]

theorem quota_without_permission (l : FactStatus) :
    permission.expected (management.expected .established .established l)
      .negated .negated = .negated := by cases l <;> rfl

theorem restricted_technology (c d a j : FactStatus) :
    filing.expected .negated .established c d = (.negated, .negated) ∧
    permission.expected (technology.expected .negated .established) a j = a.or j := by
  exact ⟨rfl, FactStatus.established_and _⟩

/-! ## 救济调查的启动和公告 -/

@[legal_model] def inquiry :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 41 "1.3"
       "（三）为确定是否应当依法采取反倾销、反补贴或者保障措施等对外贸易救济措施，需要调查的事项；"
     supporting := [⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 41 "1"
       "为了维护对外贸易秩序，国务院对外贸易主管部门可以自行或者会同国务院其他有关部门，依照法律、行政法规的规定对下列事项进行调查：", .relatedProvision, "目的、发起机关和法律依据均受统领句限定。"⟩]
     methods := [.literal]
     conclusion := "为维护秩序依法调查救济所需事项，主管部门可以自行或会同其他有关部门开展。"
     scopeNote := "只问第3项。未确认主管部门参与时不判其他机关权限。"
     externalFacts := ["维护秩序且依法律、行政法规规定、为确定救济而需调查、主管部门自行或会同调查。"] },
   fun lawful needed alone joint =>
     if alone.or joint = .established then lawful.and needed else .undetermined⟩

theorem inquiry_iff (l n a j : FactStatus) :
    inquiry.expected l n a j = .established ↔
      (a = .established ∨ j = .established) ∧ l = .established ∧ n = .established := by
  by_cases h : a.or j = .established
  · simp [inquiry, h, ← either_yes, FactStatus.and_eq_established_iff]
  · simp [inquiry, h, ← either_yes]

/-- 方式类别，分类对象是程序形式。 -/
@[legal_model, legal_non_action] inductive Form where
  | questionnaire | hearing | field | commissioned
  deriving DecidableEq

@[legal_model] def forms : LegalModel (List Form) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 42 "2"
       "书面问卷、召开听证会、实地调查、委托调查"
     methods := [.literal]
     conclusion := "列出四种明示程序形式。"
     scopeNote := "仅供识别明列方式，未列方式须另核。" },
   [.questionnaire, .hearing, .field, .commissioned]⟩

@[legal_model] def formTerms : LegalModel.EnumerationMapping forms :=
  { entries := [("书面问卷", [.questionnaire]), ("召开听证会", [.hearing]),
                ("实地调查", [.field]), ("委托调查", [.commissioned])] }

@[legal_model] def methodBasis : LegalModel ((Form → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 42 "2"
       "调查可以采取书面问卷、召开听证会、实地调查、委托调查等方式进行。"
     methods := [.literal]
     conclusion := "四种方式任选其一即可找到明文依据，其他方式由外部核实。"
     scopeNote := "仅问有无至少一种有依据的方式，不为同时采用的其他方式背书。"
     externalFacts := ["每种方式是否采用，另有已采用且有依据的方式是否成立。"] },
   fun used other => forms.expected.foldr (fun f acc => (used f).or acc) other⟩

theorem methods_iff (u : Form → FactStatus) (o : FactStatus) :
    methodBasis.expected u o = .established ↔
      u .questionnaire = .established ∨ u .hearing = .established ∨
      u .field = .established ∨ u .commissioned = .established ∨ o = .established := by
  simp only [methodBasis, forms, List.foldr, either_yes]

example : methodBasis.expected (fun _ => .negated) .undetermined = .undetermined := rfl

/-- 对已启动且已有调查结果的案件，分别检查两次公告及结案文书。 -/
@[legal_model] def notices :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 42 "3"
       "国务院对外贸易主管部门根据调查结果，提出调查报告或者作出处理裁定，并发布公告。"
     supporting := [⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 42 "1"
       "启动对外贸易调查，由国务院对外贸易主管部门发布公告。", .relatedProvision, "启动公告另查，不能由结案公告替代。"⟩]
     methods := [.literal]
     conclusion := "主管部门须在启动时公告，依结果提出报告或作出裁定并公告。"
     scopeNote := "只核对主管部门在两阶段的行为，调查其他程序另核。"
     externalFacts := ["启动公告、依结果提出报告或作出处理裁定、结案公告。"] },
   fun start report ruling finish => start.and ((report.or ruling).and finish)⟩

theorem notices_iff (s r d f : FactStatus) :
    notices.expected s r d f = .established ↔
      s = .established ∧ (r = .established ∨ d = .established) ∧ f = .established := by
  simp only [notices, FactStatus.and_eq_established_iff, either_yes]

/-! ## 三类进口救济。各损害输入均包含由该条所述进口事实造成的因果判断。 -/

/-- 前两项针对已建立的国内产业，第三项针对建立国内产业。每类措施独立取证。 -/
@[legal_model] structure MaterialEffects where
  injury : FactStatus
  threat : FactStatus
  obstruction : FactStatus

@[legal_model] def material (e : MaterialEffects) : FactStatus :=
  (e.injury.or e.threat).or e.obstruction

/-- 同一可比数量的出口价与正常价值，按统一币种以分计，不能精确比较时不填。 -/
@[legal_model] def belowNormal : Option (Nat × Nat) → FactStatus
  | none => .undetermined
  | some (price, normal) => .ofBool (decide (price < normal))

@[legal_model] def dumping :
    LegalModel (FactStatus → Option (Nat × Nat) → MaterialEffects → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 45 "1"
       "其他国家或者地区的产品以低于正常价值的倾销方式进入我国市场，对已建立的国内产业造成实质损害或者产生实质损害威胁，或者对建立国内产业造成实质阻碍的，国家可以采取反倾销措施，消除或者减轻这种损害或者损害的威胁或者阻碍。"
     methods := [.literal]
     conclusion := "境外产品以倾销方式进入我国市场须低于正常价值，三类实质影响具备其一即可满足损害条件。"
     scopeNote := "仅查反倾销实体要件，不计算正常价值、税率或决定措施。"
     assumptions := ["比较对为同一口径的精确分值。缺证不以零补足。"]
     externalFacts := ["境外产品进入我国市场及价格以外的倾销事实、可比价格、各项实质影响及因果关系。"] },
   fun entry values effects => entry.and ((belowNormal values).and (material effects))⟩

theorem dumping_iff (i : FactStatus) (p n : Nat) (e : MaterialEffects) :
    dumping.expected i (some (p, n)) e = .established ↔
      i = .established ∧ p < n ∧
      ((e.injury = .established ∨ e.threat = .established) ∨ e.obstruction = .established) := by
  simp only [dumping, FactStatus.and_eq_established_iff, material, either_yes]
  by_cases h : p < n <;> simp [belowNormal, h, FactStatus.ofBool]

theorem normal_edges (n : Nat) (e : MaterialEffects) :
    dumping.expected .established (some (n, n+1)) e = material e ∧
    dumping.expected .established (some (n, n)) e = .negated ∧
    dumping.expected .established (some (n+1, n)) e = .negated := by
  simp [dumping, belowNormal, FactStatus.ofBool, FactStatus.established_and]
  rw [decide_eq_false (show ¬ n + 1 < n by omega)]
  exact ⟨rfl, rfl⟩

theorem price_missing (i : FactStatus) (e : MaterialEffects) :
    dumping.expected i none e =
      if i = .negated ∨ material e = .negated then .negated else .undetermined := by
  change i.and (FactStatus.undetermined.and (material e)) = _
  cases i <;> cases material e <;> decide

@[legal_model] def countervailing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → MaterialEffects → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 47 "1"
       "进口的产品直接或者间接地接受出口国家或者地区给予的任何形式的专向性补贴，对已建立的国内产业造成实质损害或者产生实质损害威胁，或者对建立国内产业造成实质阻碍的，国家可以采取反补贴措施，消除或者减轻这种损害或者损害的威胁或者阻碍。"
     methods := [.literal]
     conclusion := "进口产品直接或间接受出口国或地区给予的补贴均可，但须具有专向性且造成相应实质影响。"
     scopeNote := "仅核反补贴实体要件，未要求低价或进口激增。"
     externalFacts := ["产品进口、直接和间接受出口国或地区补贴、专向性、本项补贴进口所致影响。"] },
   fun imported direct indirect specific e =>
     imported.and ((direct.or indirect).and (specific.and (material e)))⟩

theorem subsidy_iff (i d r s : FactStatus) (e : MaterialEffects) :
    countervailing.expected i d r s e = .established ↔
      i = .established ∧ (d = .established ∨ r = .established) ∧ s = .established ∧
      ((e.injury = .established ∨ e.threat = .established) ∨ e.obstruction = .established) := by
  simp only [countervailing, material, FactStatus.and_eq_established_iff, either_yes]

theorem indirect_obstruction (s : FactStatus) :
    countervailing.expected .established .negated .established s
      ⟨.negated, .negated, .established⟩ = s := by cases s <;> rfl

@[legal_model] def safeguard :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 48 "1"
       "因进口产品数量大量增加，对生产同类产品或者与其直接竞争的产品的国内产业造成严重损害或者严重损害威胁的，国家可以采取必要的保障措施，消除或者减轻这种损害或者损害的威胁，并可以对该产业提供必要的支持。"
     methods := [.literal]
     conclusion := "进口数量大量增加须对生产同类或直接竞争产品的国内产业造成严重损害或严重损害威胁。"
     scopeNote := "仅查保障措施实体门槛，不决定具体措施的必要性或产业支持。"
     externalFacts := ["数量大量增加、国内产业产品同类或直接竞争、由此造成的严重损害和威胁。"] },
   fun surge like competing serious threat =>
     surge.and ((like.or competing).and (serious.or threat))⟩

theorem safeguard_iff (q l c s t : FactStatus) :
    safeguard.expected q l c s t = .established ↔
      q = .established ∧ (l = .established ∨ c = .established) ∧
      (s = .established ∨ t = .established) := by
  simp only [safeguard, FactStatus.and_eq_established_iff, either_yes]

theorem obstruction_not_serious_injury (n : Nat) (q l c : FactStatus) :
    dumping.expected .established (some (n, n+1)) ⟨.negated, .negated, .established⟩ =
      .established ∧ safeguard.expected q l c .negated .negated = .negated := by
  rw [(normal_edges n _).1]
  cases q <;> cases l <;> cases c <;> decide

-- 2025 年修订后按各判断的主法源、辅引顺序核对条号，防止旧条号或相邻条号混入。
example :
    [goodsGround.reading, serviceGround.reading, automatic.reading, filing.reading,
     management.reading, technology.reading, permission.reading, inquiry.reading,
     forms.reading, methodBasis.reading, notices.reading, dumping.reading,
     countervailing.reading, safeguard.reading].map
       (fun r => r.source.provision.article :: r.supporting.map (·.source.provision.article)) =
    [[18, 18, 18], [29, 29, 29], [17, 17], [17, 21], [21], [21, 17], [21, 21, 21],
     [41, 41], [42], [42], [42, 42], [45], [47], [48]] := rfl


/-! ## NormVerify 逐条结构化对照投影 -/

/-- 本模块已建模条款的逐条结构化规范分句索引（供 NormVerify 机器对照核验）。 -/
@[legal_model, legal_non_action] inductive ForeignTradeControlsNormClause where
  | art17_r0
  | art17_r1
  | art17_r2
  | art17_r3
  | art18_u0
  | art18_u1
  | art18_u2
  | art18_u3
  | art18_u4
  | art18_u5
  | art18_u6
  | art18_u7
  | art18_u8
  | art18_u9
  | art18_u10
  | art18_u11
  | art18_r0
  | art21_r0
  | art21_r1
  | art21_r2
  | art29_u0
  | art29_u1
  | art29_u2
  | art29_u3
  | art29_u4
  | art29_u5
  | art29_u6
  | art29_r0
  | art41_u0
  | art41_u1
  | art41_u2
  | art41_u3
  | art41_u4
  | art41_u5
  | art41_u6
  | art41_r0
  | art42_r0
  | art42_r1
  | art42_r2
  | art45_r0
  | art47_r0
  | art48_r0
  deriving DecidableEq

@[legal_model] def ftcArt17R0Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 17 "1"
    "国务院对外贸易主管部门基于监测进出口情况的需要，可以对部分自由进出口的货物实行进出口自动许可并发布其目录。").literalModel
    "第17条第1款规定：国务院对外贸易主管部门——对部分自由进出口的货物实行进出口自动许可并发布其目录。"
    "仅核对第17条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art17_r0]

@[legal_model] def ftcArt17R0Mapping : LegalModel.EnumerationMapping ftcArt17R0Model :=
  ftcArt17R0Model.mapSingleExplicit "国务院对外贸易主管部门基于监测进出口情况的需要，可以对部分自由进出口的货物实行进出口自动许可并发布其目录" [.art17_r0]

@[norm_projection] def ftcArt17R0Projection : LegalModel.EnumerationProjection ftcArt17R0Model :=
  ftcArt17R0Mapping.statement .authority "国务院对外贸易主管部门"
    (decode := ftcArt17R0Mapping.decodeExact "对部分自由进出口的货物实行进出口自动许可并发布其目录"
      "国务院对外贸易主管部门基于监测进出口情况的需要，可以对部分自由进出口的货物实行进出口自动许可并发布其目录")
    (prerequisites := ["基于监测进出口情况的需要"])

@[legal_model] def ftcArt17R1Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 17 "2"
    "实行自动许可的进出口货物，收货人、发货人在办理海关报关手续前提出自动许可申请的，国务院对外贸易主管部门或者其委托的机构应当予以许可；").literalModel
    "第17条第2款规定：国务院对外贸易主管部门或者其委托的机构——对收货人、发货人在办理海关报关手续前提出的自动许可申请予以许可。"
    "仅核对第17条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art17_r1]

@[legal_model] def ftcArt17R1Mapping : LegalModel.EnumerationMapping ftcArt17R1Model :=
  ftcArt17R1Model.mapSingleExplicit "实行自动许可的进出口货物，收货人、发货人在办理海关报关手续前提出自动许可申请的，国务院对外贸易主管部门或者其委托的机构应当予以许可" [.art17_r1]

@[norm_projection] def ftcArt17R1Projection : LegalModel.EnumerationProjection ftcArt17R1Model :=
  ftcArt17R1Mapping.statement .duty "国务院对外贸易主管部门或者其委托的机构"
    (decode := ftcArt17R1Mapping.decodeExact "对收货人、发货人在办理海关报关手续前提出的自动许可申请予以许可"
      "实行自动许可的进出口货物，收货人、发货人在办理海关报关手续前提出自动许可申请的，国务院对外贸易主管部门或者其委托的机构应当予以许可")
    (prerequisites := ["实行自动许可的进出口货物", "收货人、发货人在办理海关报关手续前提出自动许可申请"])
    (proceduralTiming := some "办理海关报关手续前")

@[legal_model] def ftcArt17R2Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 17 "2"
    "海关凭提交的自动许可证明，办理验放手续。").literalModel
    "第17条第2款规定：海关——凭提交的自动许可证明办理验放手续。"
    "仅核对第17条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art17_r2]

@[legal_model] def ftcArt17R2Mapping : LegalModel.EnumerationMapping ftcArt17R2Model :=
  ftcArt17R2Model.mapSingleExplicit "海关凭提交的自动许可证明，办理验放手续" [.art17_r2]

@[norm_projection] def ftcArt17R2Projection : LegalModel.EnumerationProjection ftcArt17R2Model :=
  ftcArt17R2Mapping.statement .procedure "海关"
    (decode := ftcArt17R2Mapping.decodeExact "凭提交的自动许可证明办理验放手续"
      "海关凭提交的自动许可证明，办理验放手续")
    (prerequisites := ["提交自动许可证明"])

@[legal_model] def ftcArt17R3Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 17 "3"
    "进出口属于自由进出口的技术，应当向国务院对外贸易主管部门或者其委托的机构办理合同备案登记。").literalModel
    "第17条第3款规定：进出口属于自由进出口技术的经营者——向国务院对外贸易主管部门或者其委托的机构办理合同备案登记。"
    "仅核对第17条第3款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art17_r3]

@[legal_model] def ftcArt17R3Mapping : LegalModel.EnumerationMapping ftcArt17R3Model :=
  ftcArt17R3Model.mapSingleExplicit "进出口属于自由进出口的技术，应当向国务院对外贸易主管部门或者其委托的机构办理合同备案登记" [.art17_r3]

@[norm_projection] def ftcArt17R3Projection : LegalModel.EnumerationProjection ftcArt17R3Model :=
  ftcArt17R3Mapping.statement .duty "进出口属于自由进出口技术的经营者"
    (decode := ftcArt17R3Mapping.decodeExact "向国务院对外贸易主管部门或者其委托的机构办理合同备案登记"
      "进出口属于自由进出口的技术，应当向国务院对外贸易主管部门或者其委托的机构办理合同备案登记")
    (prerequisites := ["进出口属于自由进出口的技术"])

@[legal_model] def ftcArt18U0Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.1"
    "（一）为维护国家安全、社会公共利益或者公共道德的；").literalModel
    "第18条第1.1款（项）原文规范内容：为维护国家安全、社会公共利益或者公共道德的。"
    "补齐第18条第1.1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u0]

@[legal_model] def ftcArt18U0Mapping : LegalModel.EnumerationMapping ftcArt18U0Model :=
  ftcArt18U0Model.mapSingleExplicit "为维护国家安全、社会公共利益或者公共道德的" [.art18_u0]

@[legal_model] def ftcArt18U1Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.2"
    "（二）为保护人的健康或者安全，保护动物、植物的生命或者健康，保护环境的；").literalModel
    "第18条第1.2款（项）原文规范内容：为保护人的健康或者安全，保护动物、植物的生命或者健康，保护环境的。"
    "补齐第18条第1.2款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u1]

@[legal_model] def ftcArt18U1Mapping : LegalModel.EnumerationMapping ftcArt18U1Model :=
  ftcArt18U1Model.mapSingleExplicit "为保护人的健康或者安全，保护动物、植物的生命或者健康，保护环境的" [.art18_u1]

@[legal_model] def ftcArt18U2Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.3"
    "（三）为实施与黄金或者白银进出口有关的措施的；").literalModel
    "第18条第1.3款（项）原文规范内容：为实施与黄金或者白银进出口有关的措施的。"
    "补齐第18条第1.3款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u2]

@[legal_model] def ftcArt18U2Mapping : LegalModel.EnumerationMapping ftcArt18U2Model :=
  ftcArt18U2Model.mapSingleExplicit "为实施与黄金或者白银进出口有关的措施的" [.art18_u2]

@[legal_model] def ftcArt18U3Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.4"
    "（四）国内供应短缺或者为有效保护可能用竭的自然资源的；").literalModel
    "第18条第1.4款（项）原文规范内容：国内供应短缺或者为有效保护可能用竭的自然资源的。"
    "补齐第18条第1.4款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u3]

@[legal_model] def ftcArt18U3Mapping : LegalModel.EnumerationMapping ftcArt18U3Model :=
  ftcArt18U3Model.mapSingleExplicit "国内供应短缺或者为有效保护可能用竭的自然资源的" [.art18_u3]

@[legal_model] def ftcArt18U4Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.5"
    "（五）输往国家或者地区的市场容量有限的；").literalModel
    "第18条第1.5款（项）原文规范内容：输往国家或者地区的市场容量有限的。"
    "补齐第18条第1.5款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u4]

@[legal_model] def ftcArt18U4Mapping : LegalModel.EnumerationMapping ftcArt18U4Model :=
  ftcArt18U4Model.mapSingleExplicit "输往国家或者地区的市场容量有限的" [.art18_u4]

@[legal_model] def ftcArt18U5Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.6"
    "（六）出口秩序出现严重混乱的；").literalModel
    "第18条第1.6款（项）原文规范内容：出口秩序出现严重混乱的。"
    "补齐第18条第1.6款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u5]

@[legal_model] def ftcArt18U5Mapping : LegalModel.EnumerationMapping ftcArt18U5Model :=
  ftcArt18U5Model.mapSingleExplicit "出口秩序出现严重混乱的" [.art18_u5]

@[legal_model] def ftcArt18U6Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.7"
    "（七）为建立或者加快建立国内特定产业的；").literalModel
    "第18条第1.7款（项）原文规范内容：为建立或者加快建立国内特定产业的。"
    "补齐第18条第1.7款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u6]

@[legal_model] def ftcArt18U6Mapping : LegalModel.EnumerationMapping ftcArt18U6Model :=
  ftcArt18U6Model.mapSingleExplicit "为建立或者加快建立国内特定产业的" [.art18_u6]

@[legal_model] def ftcArt18U7Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.8"
    "（八）对任何形式的农业、畜牧业、渔业产品有必要限制进口的；").literalModel
    "第18条第1.8款（项）原文规范内容：对任何形式的农业、畜牧业、渔业产品有必要限制进口的。"
    "补齐第18条第1.8款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u7]

@[legal_model] def ftcArt18U7Mapping : LegalModel.EnumerationMapping ftcArt18U7Model :=
  ftcArt18U7Model.mapSingleExplicit "对任何形式的农业、畜牧业、渔业产品有必要限制进口的" [.art18_u7]

@[legal_model] def ftcArt18U8Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.9"
    "（九）为保障国家国际金融地位和国际收支平衡的；").literalModel
    "第18条第1.9款（项）原文规范内容：为保障国家国际金融地位和国际收支平衡的。"
    "补齐第18条第1.9款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u8]

@[legal_model] def ftcArt18U8Mapping : LegalModel.EnumerationMapping ftcArt18U8Model :=
  ftcArt18U8Model.mapSingleExplicit "为保障国家国际金融地位和国际收支平衡的" [.art18_u8]

@[legal_model] def ftcArt18U9Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.10"
    "（十）依照法律、行政法规的规定，其他需要禁止或者限制有关货物、技术进出口，或者采取其他必要措施的；").literalModel
    "第18条第1.10款（项）原文规范内容：依照法律、行政法规的规定，其他需要禁止或者限制有关货物、技术进出口，或者采取其他必要措施的。"
    "补齐第18条第1.10款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u9]

@[legal_model] def ftcArt18U9Mapping : LegalModel.EnumerationMapping ftcArt18U9Model :=
  ftcArt18U9Model.mapSingleExplicit "依照法律、行政法规的规定，其他需要禁止或者限制有关货物、技术进出口，或者采取其他必要措施的" [.art18_u9]

@[legal_model] def ftcArt18U10Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.11"
    "（十一）根据中华人民共和国缔结或者参加的国际条约、协定的规定，其他需要禁止或者限制有关货物、技术进出口，或者采取其他必要措施的；").literalModel
    "第18条第1.11款（项）原文规范内容：根据中华人民共和国缔结或者参加的国际条约、协定的规定，其他需要禁止或者限制有关货物、技术进出口，或者采取其他必要措施的。"
    "补齐第18条第1.11款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u10]

@[legal_model] def ftcArt18U10Mapping : LegalModel.EnumerationMapping ftcArt18U10Model :=
  ftcArt18U10Model.mapSingleExplicit "根据中华人民共和国缔结或者参加的国际条约、协定的规定，其他需要禁止或者限制有关货物、技术进出口，或者采取其他必要措施的" [.art18_u10]

@[legal_model] def ftcArt18U11Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.12"
    "（十二）其他需要禁止或者限制有关货物、技术进出口，或者采取其他必要措施的。").literalModel
    "第18条第1.12款（项）原文规范内容：其他需要禁止或者限制有关货物、技术进出口，或者采取其他必要措施的。"
    "补齐第18条第1.12款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u11]

@[legal_model] def ftcArt18U11Mapping : LegalModel.EnumerationMapping ftcArt18U11Model :=
  ftcArt18U11Model.mapSingleExplicit "其他需要禁止或者限制有关货物、技术进出口，或者采取其他必要措施的" [.art18_u11]

@[legal_model] def ftcArt18R0Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1"
    "国家基于下列原因，可以禁止或者限制有关货物、技术进出口，或者采取其他必要的措施：").literalModel
    "第18条第1款规定：国家——禁止或者限制有关货物、技术进出口，或者采取其他必要的措施。"
    "仅核对第18条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art18_r0]

@[legal_model] def ftcArt18R0Mapping : LegalModel.EnumerationMapping ftcArt18R0Model :=
  ftcArt18R0Model.mapSingleExplicit "国家基于下列原因，可以禁止或者限制有关货物、技术进出口，或者采取其他必要的措施" [.art18_r0]

@[norm_projection] def ftcArt18R0Projection : LegalModel.EnumerationProjection ftcArt18R0Model :=
  ftcArt18R0Mapping.statement .permission "国家"
    (decode := ftcArt18R0Mapping.decodeExact "禁止或者限制有关货物、技术进出口，或者采取其他必要的措施"
      "国家基于下列原因，可以禁止或者限制有关货物、技术进出口，或者采取其他必要的措施")
    (prerequisites := ["基于本条所列原因之一"])

@[legal_model] def ftcArt21R0Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 21 "1"
    "国家对限制进出口的货物，实行配额、许可证等方式管理；对限制进出口的技术，实行许可证管理。").literalModel
    "第21条第1款规定：国家——对限制进出口的货物实行配额、许可证等方式管理；对限制进出口的技术实行许可证管理。"
    "仅核对第21条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art21_r0]

@[legal_model] def ftcArt21R0Mapping : LegalModel.EnumerationMapping ftcArt21R0Model :=
  ftcArt21R0Model.mapSingleExplicit "国家对限制进出口的货物，实行配额、许可证等方式管理；对限制进出口的技术，实行许可证管理" [.art21_r0]

@[norm_projection] def ftcArt21R0Projection : LegalModel.EnumerationProjection ftcArt21R0Model :=
  ftcArt21R0Mapping.statement .procedure "国家"
    (decode := ftcArt21R0Mapping.decodeExact "对限制进出口的货物实行配额、许可证等方式管理；对限制进出口的技术实行许可证管理"
      "国家对限制进出口的货物，实行配额、许可证等方式管理；对限制进出口的技术，实行许可证管理")
    (prerequisites := ["货物、技术属于限制进出口范围"])

@[legal_model] def ftcArt21R1Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 21 "2"
    "实行配额、许可证管理的货物、技术，应当按照国务院规定经国务院对外贸易主管部门或者经其会同国务院其他有关部门许可，方可进口或者出口。").literalModel
    "第21条第2款规定：进出口经营者——经国务院对外贸易主管部门或者经其会同国务院其他有关部门许可，方可进口或者出口。"
    "仅核对第21条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art21_r1]

@[legal_model] def ftcArt21R1Mapping : LegalModel.EnumerationMapping ftcArt21R1Model :=
  ftcArt21R1Model.mapSingleExplicit "实行配额、许可证管理的货物、技术，应当按照国务院规定经国务院对外贸易主管部门或者经其会同国务院其他有关部门许可，方可进口或者出口" [.art21_r1]

@[norm_projection] def ftcArt21R1Projection : LegalModel.EnumerationProjection ftcArt21R1Model :=
  ftcArt21R1Mapping.statement .duty "进出口经营者"
    (decode := ftcArt21R1Mapping.decodeExact "经国务院对外贸易主管部门或者经其会同国务院其他有关部门许可，方可进口或者出口"
      "实行配额、许可证管理的货物、技术，应当按照国务院规定经国务院对外贸易主管部门或者经其会同国务院其他有关部门许可，方可进口或者出口")
    (prerequisites := ["货物、技术实行配额、许可证管理"])

@[legal_model] def ftcArt21R2Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 21 "3"
    "国家对部分进出口货物可以实行关税配额管理。").literalModel
    "第21条第3款规定：国家——对部分进出口货物实行关税配额管理。"
    "仅核对第21条第3款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art21_r2]

@[legal_model] def ftcArt21R2Mapping : LegalModel.EnumerationMapping ftcArt21R2Model :=
  ftcArt21R2Model.mapSingleExplicit "国家对部分进出口货物可以实行关税配额管理" [.art21_r2]

@[norm_projection] def ftcArt21R2Projection : LegalModel.EnumerationProjection ftcArt21R2Model :=
  ftcArt21R2Mapping.statement .permission "国家"
    (decode := ftcArt21R2Mapping.decodeExact "对部分进出口货物实行关税配额管理"
      "国家对部分进出口货物可以实行关税配额管理")

@[legal_model] def ftcArt29U0Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 29 "1.1"
    "（一）为维护国家安全、社会公共利益或者公共道德的；").literalModel
    "第29条第1.1款（项）原文规范内容：为维护国家安全、社会公共利益或者公共道德的。"
    "补齐第29条第1.1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art29_u0]

@[legal_model] def ftcArt29U0Mapping : LegalModel.EnumerationMapping ftcArt29U0Model :=
  ftcArt29U0Model.mapSingleExplicit "为维护国家安全、社会公共利益或者公共道德的" [.art29_u0]

@[legal_model] def ftcArt29U1Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 29 "1.2"
    "（二）为保护人的健康或者安全，保护动物、植物的生命或者健康，保护环境的；").literalModel
    "第29条第1.2款（项）原文规范内容：为保护人的健康或者安全，保护动物、植物的生命或者健康，保护环境的。"
    "补齐第29条第1.2款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art29_u1]

@[legal_model] def ftcArt29U1Mapping : LegalModel.EnumerationMapping ftcArt29U1Model :=
  ftcArt29U1Model.mapSingleExplicit "为保护人的健康或者安全，保护动物、植物的生命或者健康，保护环境的" [.art29_u1]

@[legal_model] def ftcArt29U2Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 29 "1.3"
    "（三）为建立或者加快建立国内特定服务产业的；").literalModel
    "第29条第1.3款（项）原文规范内容：为建立或者加快建立国内特定服务产业的。"
    "补齐第29条第1.3款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art29_u2]

@[legal_model] def ftcArt29U2Mapping : LegalModel.EnumerationMapping ftcArt29U2Model :=
  ftcArt29U2Model.mapSingleExplicit "为建立或者加快建立国内特定服务产业的" [.art29_u2]

@[legal_model] def ftcArt29U3Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 29 "1.4"
    "（四）为保障国家外汇收支平衡的；").literalModel
    "第29条第1.4款（项）原文规范内容：为保障国家外汇收支平衡的。"
    "补齐第29条第1.4款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art29_u3]

@[legal_model] def ftcArt29U3Mapping : LegalModel.EnumerationMapping ftcArt29U3Model :=
  ftcArt29U3Model.mapSingleExplicit "为保障国家外汇收支平衡的" [.art29_u3]

@[legal_model] def ftcArt29U4Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 29 "1.5"
    "（五）依照法律、行政法规的规定，其他需要禁止或者限制有关的国际服务贸易，或者采取其他必要措施的；").literalModel
    "第29条第1.5款（项）原文规范内容：依照法律、行政法规的规定，其他需要禁止或者限制有关的国际服务贸易，或者采取其他必要措施的。"
    "补齐第29条第1.5款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art29_u4]

@[legal_model] def ftcArt29U4Mapping : LegalModel.EnumerationMapping ftcArt29U4Model :=
  ftcArt29U4Model.mapSingleExplicit "依照法律、行政法规的规定，其他需要禁止或者限制有关的国际服务贸易，或者采取其他必要措施的" [.art29_u4]

@[legal_model] def ftcArt29U5Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 29 "1.6"
    "（六）根据中华人民共和国缔结或者参加的国际条约、协定的规定，其他需要禁止或者限制有关的国际服务贸易，或者采取其他必要措施的；").literalModel
    "第29条第1.6款（项）原文规范内容：根据中华人民共和国缔结或者参加的国际条约、协定的规定，其他需要禁止或者限制有关的国际服务贸易，或者采取其他必要措施的。"
    "补齐第29条第1.6款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art29_u5]

@[legal_model] def ftcArt29U5Mapping : LegalModel.EnumerationMapping ftcArt29U5Model :=
  ftcArt29U5Model.mapSingleExplicit "根据中华人民共和国缔结或者参加的国际条约、协定的规定，其他需要禁止或者限制有关的国际服务贸易，或者采取其他必要措施的" [.art29_u5]

@[legal_model] def ftcArt29U6Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 29 "1.7"
    "（七）其他需要禁止或者限制有关的国际服务贸易，或者采取其他必要措施的。").literalModel
    "第29条第1.7款（项）原文规范内容：其他需要禁止或者限制有关的国际服务贸易，或者采取其他必要措施的。"
    "补齐第29条第1.7款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art29_u6]

@[legal_model] def ftcArt29U6Mapping : LegalModel.EnumerationMapping ftcArt29U6Model :=
  ftcArt29U6Model.mapSingleExplicit "其他需要禁止或者限制有关的国际服务贸易，或者采取其他必要措施的" [.art29_u6]

@[legal_model] def ftcArt29R0Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 29 "1"
    "国家基于下列原因，可以禁止或者限制有关的国际服务贸易，或者采取其他必要的措施：").literalModel
    "第29条第1款规定：国家——禁止或者限制有关的国际服务贸易，或者采取其他必要的措施。"
    "仅核对第29条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art29_r0]

@[legal_model] def ftcArt29R0Mapping : LegalModel.EnumerationMapping ftcArt29R0Model :=
  ftcArt29R0Model.mapSingleExplicit "国家基于下列原因，可以禁止或者限制有关的国际服务贸易，或者采取其他必要的措施" [.art29_r0]

@[norm_projection] def ftcArt29R0Projection : LegalModel.EnumerationProjection ftcArt29R0Model :=
  ftcArt29R0Mapping.statement .authority "国家"
    (decode := ftcArt29R0Mapping.decodeExact "禁止或者限制有关的国际服务贸易，或者采取其他必要的措施"
      "国家基于下列原因，可以禁止或者限制有关的国际服务贸易，或者采取其他必要的措施")
    (prerequisites := ["为维护国家安全、社会公共利益或者公共道德", "为保护人的健康或者安全，保护动物、植物的生命或者健康，保护环境", "为建立或者加快建立国内特定服务产业", "为保障国家外汇收支平衡", "依照法律、行政法规的规定，其他需要禁止或者限制有关的国际服务贸易，或者采取其他必要措施", "根据中华人民共和国缔结或者参加的国际条约、协定的规定，其他需要禁止或者限制有关的国际服务贸易，或者采取其他必要措施"])
    (territorialScope := some "国际服务贸易")

@[legal_model] def ftcArt41U0Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 41 "1.1"
    "（一）货物进出口、技术进出口、国际服务贸易对国内产业及其竞争力的影响；").literalModel
    "第41条第1.1款（项）原文规范内容：货物进出口、技术进出口、国际服务贸易对国内产业及其竞争力的影响。"
    "补齐第41条第1.1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art41_u0]

@[legal_model] def ftcArt41U0Mapping : LegalModel.EnumerationMapping ftcArt41U0Model :=
  ftcArt41U0Model.mapSingleExplicit "货物进出口、技术进出口、国际服务贸易对国内产业及其竞争力的影响" [.art41_u0]

@[legal_model] def ftcArt41U1Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 41 "1.2"
    "（二）有关国家或者地区与贸易有关的壁垒；").literalModel
    "第41条第1.2款（项）原文规范内容：有关国家或者地区与贸易有关的壁垒。"
    "补齐第41条第1.2款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art41_u1]

@[legal_model] def ftcArt41U1Mapping : LegalModel.EnumerationMapping ftcArt41U1Model :=
  ftcArt41U1Model.mapSingleExplicit "有关国家或者地区与贸易有关的壁垒" [.art41_u1]

@[legal_model] def ftcArt41U2Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 41 "1.3"
    "（三）为确定是否应当依法采取反倾销、反补贴或者保障措施等对外贸易救济措施，需要调查的事项；").literalModel
    "第41条第1.3款（项）原文规范内容：为确定是否应当依法采取反倾销、反补贴或者保障措施等对外贸易救济措施，需要调查的事项。"
    "补齐第41条第1.3款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art41_u2]

@[legal_model] def ftcArt41U2Mapping : LegalModel.EnumerationMapping ftcArt41U2Model :=
  ftcArt41U2Model.mapSingleExplicit "为确定是否应当依法采取反倾销、反补贴或者保障措施等对外贸易救济措施，需要调查的事项" [.art41_u2]

@[legal_model] def ftcArt41U3Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 41 "1.4"
    "（四）规避对外贸易救济措施的行为；").literalModel
    "第41条第1.4款（项）原文规范内容：规避对外贸易救济措施的行为。"
    "补齐第41条第1.4款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art41_u3]

@[legal_model] def ftcArt41U3Mapping : LegalModel.EnumerationMapping ftcArt41U3Model :=
  ftcArt41U3Model.mapSingleExplicit "规避对外贸易救济措施的行为" [.art41_u3]

@[legal_model] def ftcArt41U4Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 41 "1.5"
    "（五）对外贸易中有关国家安全利益的事项；").literalModel
    "第41条第1.5款（项）原文规范内容：对外贸易中有关国家安全利益的事项。"
    "补齐第41条第1.5款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art41_u4]

@[legal_model] def ftcArt41U4Mapping : LegalModel.EnumerationMapping ftcArt41U4Model :=
  ftcArt41U4Model.mapSingleExplicit "对外贸易中有关国家安全利益的事项" [.art41_u4]

@[legal_model] def ftcArt41U5Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 41 "1.6"
    "（六）为执行本法第十条、第三十二条第二款、第三十四条、第三十五条的规定，需要调查的事项；").literalModel
    "第41条第1.6款（项）原文规范内容：为执行本法第十条、第三十二条第二款、第三十四条、第三十五条的规定，需要调查的事项。"
    "补齐第41条第1.6款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art41_u5]

@[legal_model] def ftcArt41U5Mapping : LegalModel.EnumerationMapping ftcArt41U5Model :=
  ftcArt41U5Model.mapSingleExplicit "为执行本法第十条、第三十二条第二款、第三十四条、第三十五条的规定，需要调查的事项" [.art41_u5]

@[legal_model] def ftcArt41U6Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 41 "1.7"
    "（七）其他影响对外贸易秩序，需要调查的事项。").literalModel
    "第41条第1.7款（项）原文规范内容：其他影响对外贸易秩序，需要调查的事项。"
    "补齐第41条第1.7款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art41_u6]

@[legal_model] def ftcArt41U6Mapping : LegalModel.EnumerationMapping ftcArt41U6Model :=
  ftcArt41U6Model.mapSingleExplicit "其他影响对外贸易秩序，需要调查的事项" [.art41_u6]

@[legal_model] def ftcArt41R0Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 41 "1"
    "为了维护对外贸易秩序，国务院对外贸易主管部门可以自行或者会同国务院其他有关部门，依照法律、行政法规的规定对下列事项进行调查：").literalModel
    "第41条第1款规定：国务院对外贸易主管部门——自行或者会同国务院其他有关部门，依照法律、行政法规的规定对下列事项进行调查。"
    "仅核对第41条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art41_r0]

@[legal_model] def ftcArt41R0Mapping : LegalModel.EnumerationMapping ftcArt41R0Model :=
  ftcArt41R0Model.mapSingleExplicit "为了维护对外贸易秩序，国务院对外贸易主管部门可以自行或者会同国务院其他有关部门，依照法律、行政法规的规定对下列事项进行调查" [.art41_r0]

@[norm_projection] def ftcArt41R0Projection : LegalModel.EnumerationProjection ftcArt41R0Model :=
  ftcArt41R0Mapping.statement .authority "国务院对外贸易主管部门"
    (decode := ftcArt41R0Mapping.decodeExact "自行或者会同国务院其他有关部门，依照法律、行政法规的规定对下列事项进行调查"
      "为了维护对外贸易秩序，国务院对外贸易主管部门可以自行或者会同国务院其他有关部门，依照法律、行政法规的规定对下列事项进行调查")
    (prerequisites := ["为了维护对外贸易秩序"])

@[legal_model] def ftcArt42R0Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 42 "1"
    "启动对外贸易调查，由国务院对外贸易主管部门发布公告。").literalModel
    "第42条第1款规定：国务院对外贸易主管部门——发布公告启动对外贸易调查。"
    "仅核对第42条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art42_r0]

@[legal_model] def ftcArt42R0Mapping : LegalModel.EnumerationMapping ftcArt42R0Model :=
  ftcArt42R0Model.mapSingleExplicit "启动对外贸易调查，由国务院对外贸易主管部门发布公告" [.art42_r0]

@[norm_projection] def ftcArt42R0Projection : LegalModel.EnumerationProjection ftcArt42R0Model :=
  ftcArt42R0Mapping.statement .procedure "国务院对外贸易主管部门"
    (decode := ftcArt42R0Mapping.decodeExact "发布公告启动对外贸易调查"
      "启动对外贸易调查，由国务院对外贸易主管部门发布公告")
    (prerequisites := ["启动对外贸易调查"])

@[legal_model] def ftcArt42R1Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 42 "2"
    "调查可以采取书面问卷、召开听证会、实地调查、委托调查等方式进行。").literalModel
    "第42条第2款规定：调查机关——采取书面问卷、召开听证会、实地调查、委托调查等方式进行调查。"
    "仅核对第42条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art42_r1]

@[legal_model] def ftcArt42R1Mapping : LegalModel.EnumerationMapping ftcArt42R1Model :=
  ftcArt42R1Model.mapSingleExplicit "调查可以采取书面问卷、召开听证会、实地调查、委托调查等方式进行" [.art42_r1]

@[norm_projection] def ftcArt42R1Projection : LegalModel.EnumerationProjection ftcArt42R1Model :=
  ftcArt42R1Mapping.statement .procedure "调查机关"
    (decode := ftcArt42R1Mapping.decodeExact "采取书面问卷、召开听证会、实地调查、委托调查等方式进行调查"
      "调查可以采取书面问卷、召开听证会、实地调查、委托调查等方式进行")
    (prerequisites := ["进行对外贸易调查"])

@[legal_model] def ftcArt42R2Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 42 "3"
    "国务院对外贸易主管部门根据调查结果，提出调查报告或者作出处理裁定，并发布公告。").literalModel
    "第42条第3款规定：国务院对外贸易主管部门——根据调查结果，提出调查报告或者作出处理裁定，并发布公告。"
    "仅核对第42条第3款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art42_r2]

@[legal_model] def ftcArt42R2Mapping : LegalModel.EnumerationMapping ftcArt42R2Model :=
  ftcArt42R2Model.mapSingleExplicit "国务院对外贸易主管部门根据调查结果，提出调查报告或者作出处理裁定，并发布公告" [.art42_r2]

@[norm_projection] def ftcArt42R2Projection : LegalModel.EnumerationProjection ftcArt42R2Model :=
  ftcArt42R2Mapping.statement .procedure "国务院对外贸易主管部门"
    (decode := ftcArt42R2Mapping.decodeExact "根据调查结果，提出调查报告或者作出处理裁定，并发布公告"
      "国务院对外贸易主管部门根据调查结果，提出调查报告或者作出处理裁定，并发布公告")
    (prerequisites := ["根据调查结果"])

@[legal_model] def ftcArt45R0Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 45 "1"
    "其他国家或者地区的产品以低于正常价值的倾销方式进入我国市场，对已建立的国内产业造成实质损害或者产生实质损害威胁，或者对建立国内产业造成实质阻碍的，国家可以采取反倾销措施，消除或者减轻这种损害或者损害的威胁或者阻碍。").literalModel
    "第45条第1款规定：国家——采取反倾销措施，消除或者减轻这种损害或者损害的威胁或者阻碍。"
    "仅核对第45条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art45_r0]

@[legal_model] def ftcArt45R0Mapping : LegalModel.EnumerationMapping ftcArt45R0Model :=
  ftcArt45R0Model.mapSingleExplicit "其他国家或者地区的产品以低于正常价值的倾销方式进入我国市场，对已建立的国内产业造成实质损害或者产生实质损害威胁，或者对建立国内产业造成实质阻碍的，国家可以采取反倾销措施，消除或者减轻这种损害或者损害的威胁或者阻碍"
  [.art45_r0]

@[norm_projection] def ftcArt45R0Projection : LegalModel.EnumerationProjection ftcArt45R0Model :=
  ftcArt45R0Mapping.statement .authority "国家"
    (decode := ftcArt45R0Mapping.decodeExact "采取反倾销措施，消除或者减轻这种损害或者损害的威胁或者阻碍"
      "其他国家或者地区的产品以低于正常价值的倾销方式进入我国市场，对已建立的国内产业造成实质损害或者产生实质损害威胁，或者对建立国内产业造成实质阻碍的，国家可以采取反倾销措施，消除或者减轻这种损害或者损害的威胁或者阻碍")
    (prerequisites := ["其他国家或者地区的产品以低于正常价值的倾销方式进入我国市场，对已建立的国内产业造成实质损害或者产生实质损害威胁，或者对建立国内产业造成实质阻碍"])

@[legal_model] def ftcArt47R0Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 47 "1"
    "进口的产品直接或者间接地接受出口国家或者地区给予的任何形式的专向性补贴，对已建立的国内产业造成实质损害或者产生实质损害威胁，或者对建立国内产业造成实质阻碍的，国家可以采取反补贴措施，消除或者减轻这种损害或者损害的威胁或者阻碍。").literalModel
    "第47条第1款规定：国家——采取反补贴措施，消除或者减轻这种损害或者损害的威胁或者阻碍。"
    "仅核对第47条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art47_r0]

@[legal_model] def ftcArt47R0Mapping : LegalModel.EnumerationMapping ftcArt47R0Model :=
  ftcArt47R0Model.mapSingleExplicit "进口的产品直接或者间接地接受出口国家或者地区给予的任何形式的专向性补贴，对已建立的国内产业造成实质损害或者产生实质损害威胁，或者对建立国内产业造成实质阻碍的，国家可以采取反补贴措施，消除或者减轻这种损害或者损害的威胁或者阻碍"
  [.art47_r0]

@[norm_projection] def ftcArt47R0Projection : LegalModel.EnumerationProjection ftcArt47R0Model :=
  ftcArt47R0Mapping.statement .authority "国家"
    (decode := ftcArt47R0Mapping.decodeExact "采取反补贴措施，消除或者减轻这种损害或者损害的威胁或者阻碍"
      "进口的产品直接或者间接地接受出口国家或者地区给予的任何形式的专向性补贴，对已建立的国内产业造成实质损害或者产生实质损害威胁，或者对建立国内产业造成实质阻碍的，国家可以采取反补贴措施，消除或者减轻这种损害或者损害的威胁或者阻碍")
    (prerequisites := ["进口的产品直接或者间接地接受出口国家或者地区给予的任何形式的专向性补贴，对已建立的国内产业造成实质损害或者产生实质损害威胁，或者对建立国内产业造成实质阻碍"])

@[legal_model] def ftcArt48R0Model : LegalModel (List ForeignTradeControlsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 48 "1"
    "因进口产品数量大量增加，对生产同类产品或者与其直接竞争的产品的国内产业造成严重损害或者严重损害威胁的，国家可以采取必要的保障措施，消除或者减轻这种损害或者损害的威胁，并可以对该产业提供必要的支持。").literalModel
    "第48条第1款规定：国家——采取必要的保障措施，消除或者减轻这种损害或者损害的威胁，并可以对该产业提供必要的支持。"
    "仅核对第48条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art48_r0]

@[legal_model] def ftcArt48R0Mapping : LegalModel.EnumerationMapping ftcArt48R0Model :=
  ftcArt48R0Model.mapSingleExplicit "因进口产品数量大量增加，对生产同类产品或者与其直接竞争的产品的国内产业造成严重损害或者严重损害威胁的，国家可以采取必要的保障措施，消除或者减轻这种损害或者损害的威胁，并可以对该产业提供必要的支持"
  [.art48_r0]

@[norm_projection] def ftcArt48R0Projection : LegalModel.EnumerationProjection ftcArt48R0Model :=
  ftcArt48R0Mapping.statement .authority "国家"
    (decode := ftcArt48R0Mapping.decodeExact "采取必要的保障措施，消除或者减轻这种损害或者损害的威胁，并可以对该产业提供必要的支持"
      "因进口产品数量大量增加，对生产同类产品或者与其直接竞争的产品的国内产业造成严重损害或者严重损害威胁的，国家可以采取必要的保障措施，消除或者减轻这种损害或者损害的威胁，并可以对该产业提供必要的支持")
    (prerequisites := ["因进口产品数量大量增加，对生产同类产品或者与其直接竞争的产品的国内产业造成严重损害或者严重损害威胁"])

end CnLaw.Semantics.Economic.ForeignTrade.ControlsAndRemedies
