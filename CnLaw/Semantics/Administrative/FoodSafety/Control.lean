import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国食品安全法》销售、召回、抽检复检和事故响应
2025年第三次修正，2025-12-01 施行。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202603/t20260325_4565776.html

依次核对第35、63、87、88、103至105条的部分要件。每次核对同一事项。
主体资格包括所述行为与该主体的关联。资格未证实时不作个案结论。
否定只否定所查条件，不能直接推出免责、处罚或复检不予受理。
-/

namespace CnLaw.Semantics.FoodSafety.Control
open CnLaw CnLaw.Organization

-- Art 35
/-- 先看这笔销售的对象，再看经营范围。分别输出许可要求与本款备案触发条件。 -/
@[legal_model] def sale : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 35 "1"
        "国家对食品生产经营实行许可制度。从事食品生产、食品销售、餐饮服务，应当依法取得许可。但是，销售食用农产品和仅销售预包装食品的，不需要取得许可。仅销售预包装食品的，应当报所在地县级以上地方人民政府食品安全监督管理部门备案。"
     methods := [.literal]
     conclusion := "销售食用农产品或仅销售预包装食品均免本款销售许可。备案句只取仅销售预包装食品这一条件。"
     scopeNote := "核对食品销售的一般规则。每个项目分别核定，其他项目、配套规章的另行备案豁免另查。"
     externalFacts := ["食品销售主体、该项是否销售食用农产品、经营范围是否仅销售预包装食品。"] },
   fun seller farm onlyPacked =>
     if seller = .established then ((farm.or onlyPacked).not, onlyPacked)
     else (.undetermined, .undetermined)⟩

theorem sale_split (farm packed : FactStatus) :
    ((sale.expected .established farm packed).1 = .negated ↔
      farm = .established ∨ packed = .established) ∧
    (sale.expected .established farm packed).2 = packed := by
  cases farm <;> cases packed <;> decide

theorem scope_matters (farm : FactStatus) :
    sale.expected .established farm .established = (.negated, .established) ∧
    sale.expected .established .established .undetermined = (.negated, .undetermined) ∧
    sale.expected .established .negated .negated = (.established, .negated) := by
  cases farm <;> decide

-- Art 63
/-- 首项是生产者发现风险后的立即停产条件，次项再限已上市销售的食品。 -/
@[legal_model] def production :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 63 "1"
        "国家建立食品召回制度。食品生产者发现其生产的食品不符合食品安全标准或者有证据证明可能危害人体健康的，应当立即停止生产，召回已经上市销售的食品，通知相关生产经营者和消费者，并记录召回和通知情况。"
     methods := [.literal]
     conclusion := "生产者发现不达标或有证据证明可能危害健康，任一即须立即停产。召回限已上市销售部分。"
     scopeNote := "只核第一款，发现事实分别针对自产食品。"
     externalFacts := ["生产者身份、已发现不达标、已发现危害可能性的证据、已上市销售。"] },
   fun producer substandard danger marketed =>
     if producer = .established then
       let stop := substandard.or danger
       (stop, stop.and marketed)
     else (.undetermined, .undetermined)⟩

theorem market_limit (bad evidence market : FactStatus) :
    (production.expected .established bad evidence market).2 = .established ↔
    (bad = .established ∨ evidence = .established) ∧ market = .established := by
  cases bad <;> cases evidence <;> cases market <;> decide

/-- 同一食品分别查经营者发现、生产者判断和经营者致因。三个事实均指本款完整条件。 -/
@[legal_model] structure Responses where
  stopBusiness : FactStatus
  immediateProducerRecall : FactStatus
  operatorRecall : FactStatus
  deriving DecidableEq

@[legal_model] def distribution :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Responses) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 63 "2"
        "食品经营者发现其经营的食品有前款规定情形的，应当立即停止经营，通知相关生产经营者和消费者，并记录停止经营和通知情况。食品生产者认为应当召回的，应当立即召回。由于食品经营者的原因造成其经营的食品有前款规定情形的，食品经营者应当召回。"
     methods := [.literal, .systematic]
     supporting := [⟨production.reading.source, .relatedProvision, "前款风险指不达标或有证据证明可能危害人体健康。"⟩]
     conclusion := "发现风险触发立即停止经营相关食品的义务，生产者认为应召回即须立即召回，经营者造成风险另触发其召回义务。"
     scopeNote := "停止经营仅针对涉案食品。第二款各句独立判断，不据此消除第一款义务。"
     externalFacts := ["经营者与生产者资格、经营者发现前款情形、生产者认为应召回、经营者导致前款情形。"] },
   fun operator producer discovered believes caused =>
     ⟨if operator = .established then discovered else .undetermined,
      if producer = .established then believes else .undetermined,
      if operator = .established then caused else .undetermined⟩⟩

theorem discovery_without_cause (p b : FactStatus) :
    (distribution.expected .established p .established b .negated).stopBusiness = .established ∧
    (distribution.expected .established p .established b .negated).operatorRecall = .negated ∧
    (distribution.expected .established p .established b .undetermined).operatorRecall = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem concurrent_recall (d : FactStatus) :
    distribution.expected .established .established d .established .established =
      ⟨d, .established, .established⟩ := by rfl

/-- 即使第二款的生产者判断未获证实，第一款的客观路径仍能单独触发。 -/
theorem independent_recall (bad d c : FactStatus) :
    (production.expected .established bad .established .established).2 = .established ∧
    (distribution.expected .established .established d .undetermined c).immediateProducerRecall =
      .undetermined := by
  cases bad <;> exact ⟨rfl, rfl⟩

-- Art 87
/-- 一次抽样检验的购买、委托、支付与收费记录。 -/
@[legal_model] structure Sampling where
  bought : FactStatus
  entrustedQualifiedLab : FactStatus
  paid : FactStatus
  chargedInspection : FactStatus
  chargedOther : FactStatus

@[legal_model] def samplingCheck : LegalModel (FactStatus → Sampling → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 87 "1"
        "县级以上人民政府食品安全监督管理部门应当对食品进行定期或者不定期的抽样检验，并依据有关规定公布检验结果，不得免检。进行抽样检验，应当购买抽取的样品，委托符合本法规定的食品检验机构进行检验，并支付相关费用；不得向食品生产经营者收取检验费和其他费用。"
     methods := [.literal]
     conclusion := "购样、委托合格机构和支付费用均须具备，向生产经营者收取检验费或其他费用都会破坏合规。"
     scopeNote := "限县级以上食品安全监管部门抽样检验的第二句，不评价复检费用。"
     externalFacts := ["实施机关及抽检性质、购样、合格委托、付款与两类收费。"] },
   fun authority s =>
     if authority = .established then
       s.bought.and (s.entrustedQualifiedLab.and
         (s.paid.and (s.chargedInspection.or s.chargedOther).not))
     else .undetermined⟩

theorem sampling_requirements (s : Sampling) :
    samplingCheck.expected .established s = .established ↔
      s.bought = .established ∧ s.entrustedQualifiedLab = .established ∧
      s.paid = .established ∧ s.chargedInspection = .negated ∧ s.chargedOther = .negated := by
  simp only [samplingCheck, ite_true, FactStatus.and_eq_established_iff]
  cases s with
  | mk a b c d e => cases d <;> cases e <;> simp [FactStatus.or, FactStatus.not]

-- Art 88
/-- 自收到检验结论之日起依法计入的工作日数。尚未核准起算或日历时传 none。 -/
@[legal_model] def ordinary : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
    Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 88 "1"
        "对依照本法规定实施的检验结论有异议的，食品生产经营者可以自收到检验结论之日起七个工作日内向实施抽样检验的食品安全监督管理部门或者其上一级食品安全监督管理部门提出复检申请，由受理复检申请的食品安全监督管理部门在公布的复检机构名录中随机确定复检机构进行复检。复检机构出具的复检结论为最终检验结论。复检机构与初检机构不得为同一机构。复检机构名录由国务院认证认可监督管理、食品安全监督管理、卫生行政、农业行政等部门共同公布。"
     methods := [.literal]
     conclusion := "有异议的食品生产经营者须在七个工作日内向抽检部门或其上一级申请。内含第七个工作日。"
     scopeNote := "仅核依法实施的检验所涉申请人、异议、去向和期间，不判受理。"
     externalFacts := ["主体资格、异议、是否向实施部门或其上一级提出、从收悉到申请依法计入的工作日数。"] },
   fun applicant objects samplingDept parent days =>
     if applicant = .established then
       objects.and ((samplingDept.or parent).and (match days with
         | none => .undetermined
         | some d => .ofBool (decide (d ≤ 7))))
     else .undetermined⟩

theorem ordinary_window (d : Nat) (a b : FactStatus) :
    ordinary.expected .established .established a b (some d) = .established ↔
      (a = .established ∨ b = .established) ∧ d < 8 := by
  by_cases h : d ≤ 7
  · have hd : d < 8 := by omega
    cases a <;> cases b <;> simp [ordinary, h, hd, FactStatus.ofBool, FactStatus.or, FactStatus.and]
  · have hd : ¬ d < 8 := by omega
    cases a <;> cases b <;> simp [ordinary, h, hd, FactStatus.ofBool, FactStatus.or, FactStatus.and]

theorem working_day_edges (b : FactStatus) :
    ordinary.expected .established .established .established b (some 0) = .established ∧
    ordinary.expected .established .established b .established (some 6) = .established ∧
    ordinary.expected .established .established b .established (some 7) = .established ∧
    ordinary.expected .established .established b .established (some 8) = .negated ∧
    ordinary.expected .established .established b .established none = .undetermined := by
  cases b <;> decide

example (n : Nat) :
    ordinary.expected .negated .established .established .established (some n) = .undetermined ∧
    ordinary.expected .established .negated .established .established (some n) = .negated :=
  ⟨rfl, rfl⟩

theorem missing_days (who obj a b : FactStatus) :
    ordinary.expected who obj a b none ≠ .established := by
  cases who <;> cases obj <;> cases a <;> cases b <;> decide

/-- 受理后的机构选择独立于申请期限。 -/
@[legal_model] def selection : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ordinary.reading.source
     methods := [.literal]
     conclusion := "受理部门须从公布名录随机确定，且不得与初检机构相同。"
     scopeNote := "核对受理部门的一次选择，其他利害关系另查。"
     externalFacts := ["是否为受理部门、入公布名录、随机确定、与初检机构同一。"] },
   fun accepting listed random same =>
     if accepting = .established then listed.and (random.and same.not) else .undetermined⟩

theorem separation (l r s : FactStatus) :
    (selection.expected .established l r s = .established ↔
      l = .established ∧ r = .established ∧ s = .negated) ∧
    selection.expected .established l r .established = .negated := by
  cases l <;> cases r <;> cases s <;> decide

/-- 收到检测结果与申请的时刻在同一秒轴上。申请早于收悉不能作为正常期间计算。 -/
@[legal_model] def rapid : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
    Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 88 "2"
        "采用国家规定的快速检测方法对食用农产品进行抽查检测，被抽查人对检测结果有异议的，可以自收到检测结果时起四小时内申请复检。复检不得采用快速检测方法。"
     methods := [.literal]
     conclusion := "被抽查人就国家规定方法快检的食用农产品结果提出异议，自收到结果时起四小时内可申请，含届满时刻。"
     scopeNote := "只核本款路径。对象或方法不符不推出普通路径成立。"
     assumptions := ["四小时折合14400秒，时刻须能精确表示，证据不足传空值。"]
     externalFacts := ["被抽查人、食用农产品、国家规定的快速检测方法、异议、收悉及申请时刻。"] },
   fun subject farm method obj times =>
     if subject = .established then
       match times with
       | none => .undetermined
       | some (received, filed) =>
         if filed < received then .undetermined
         else farm.and (method.and (obj.and (.ofBool (decide (filed ≤ received + 14400)))))
     else .undetermined⟩

theorem rapid_window (t u : Nat) :
    rapid.expected .established .established .established .established (some (t,u)) =
      .established ↔ t ≤ u ∧ u < t + 14401 := by
  by_cases h : u < t
  · simp [rapid, h]
    omega
  · by_cases k : u ≤ t + 14400 <;> simp [rapid, h, k, FactStatus.ofBool, FactStatus.and] <;> omega

theorem rapid_edges (t : Nat) :
    let check := rapid.expected .established .established .established .established
    check (some (t,t)) = .established ∧ check (some (t,t+14399)) = .established ∧
    check (some (t,t+14400)) = .established ∧ check (some (t,t+14401)) = .negated := by
  have late (u : Nat) (hu : t + 14400 < u) :
      rapid.expected .established .established .established .established (some (t,u)) = .negated := by
    have h : ¬ u < t := by omega
    have k : ¬ u ≤ t + 14400 := by omega
    simp [rapid, h, k, FactStatus.ofBool, FactStatus.and]
  exact ⟨(rapid_window t t).mpr (by omega), (rapid_window t (t+14399)).mpr (by omega),
    (rapid_window t (t+14400)).mpr (by omega), late (t+14401) (by omega)⟩

theorem unreliable_times (s f m o : FactStatus) :
    rapid.expected s f m o none = .undetermined ∧
    ∀ t u : Nat, u < t → rapid.expected s f m o (some (t,u)) = .undetermined := by
  constructor
  · cases s <;> rfl
  · intro t u h
    cases s <;> simp [rapid, h]

@[legal_model] def repeatMethod : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := rapid.reading.source
     methods := [.literal]
     conclusion := "本款复检排除快速检测方法，不因申请及时而放宽。"
     scopeNote := "只查方法禁令，不评价其他技术条件。"
     externalFacts := ["是否属本款复检、复检是否采用快速检测方法。"] },
   fun covered fast => if covered = .established then fast.not else .undetermined⟩

theorem timely_but_prohibited (t u : Nat) (h : t ≤ u) (k : u ≤ t + 14400) :
    rapid.expected .established .established .established .established (some (t,u)) = .established ∧
    repeatMethod.expected .established .established = .negated := by
  exact ⟨(rapid_window t u).mpr ⟨h, by omega⟩, rfl⟩

example (t : Nat) :
    rapid.expected .established .negated .established .established (some (t,t)) = .negated ∧
    rapid.expected .established .established .undetermined .established (some (t,t)) = .undetermined := by
  simp [rapid, FactStatus.and, FactStatus.ofBool]

-- Art 103
/-- 同一单位可兼有事故单位和收治单位两种身份。 -/
@[legal_model, legal_non_action] inductive Reporter where
  | incidentUnit
  | treatingUnit
  deriving DecidableEq

@[legal_model] def reporters : LegalModel (List Reporter) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 103 "1"
        "发生食品安全事故的单位应当立即采取措施，防止事故扩大。事故单位和接收病人进行治疗的单位应当及时向事故发生地县级人民政府食品安全监督管理、卫生行政部门报告。"
     methods := [.literal]
     conclusion := "事故单位与收治单位各自负报告义务，不要求兼具两种身份。"
     scopeNote := "限第一款第二句，身份针对同一事故核实。" },
   [.incidentUnit, .treatingUnit]⟩

@[legal_model] def reporterTerms : LegalModel.EnumerationMapping reporters :=
  { entries := [("事故单位", [.incidentUnit]), ("接收病人进行治疗的单位", [.treatingUnit])] }

@[legal_model] def firstReport :
    LegalModel ((Reporter → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := reporters.reading.source
     methods := [.literal]
     conclusion := "两类单位均须及时报告事故发生地县级食品安全监管和卫生行政两个部门。"
     scopeNote := "逐一检查该单位的报告，其他单位履行不能替代。"
     externalFacts := ["本次事故中各身份、是否及时报告发生地县级食品安全监管部门及卫生行政部门。"] },
   fun role food health =>
     if ((role .incidentUnit).or (role .treatingUnit)) = .established then food.and health
     else .undetermined⟩

theorem both_destinations (role : Reporter → FactStatus) (f h : FactStatus) :
    firstReport.expected role f h = .established ↔
      (role .incidentUnit = .established ∨ role .treatingUnit = .established) ∧
      f = .established ∧ h = .established := by
  simp only [firstReport]
  cases role .incidentUnit <;> cases role .treatingUnit <;>
    simp [FactStatus.or, FactStatus.and_eq_established_iff]

/-- 前两项核事故和县级监管部门已接报。后两项分别核按预案报送的去向。 -/
@[legal_model] def escalation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
    FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 103 "3"
        "发生食品安全事故，接到报告的县级人民政府食品安全监督管理部门应当按照应急预案的规定向本级人民政府和上级人民政府食品安全监督管理部门报告。县级人民政府和上级人民政府食品安全监督管理部门应当按照应急预案的规定上报。"
     methods := [.literal]
     conclusion := "事故发生且县级食品安全监管部门接报后须按预案报本级政府及上级政府食品安全监管部门。"
     scopeNote := "分别给出触发及触发后的履行。上级不擅限为上一级，不判后续上报。"
     externalFacts := ["事故发生、县级食品安全监管部门接报、按预案报本级政府和上级政府食品安全监管部门。"] },
   fun incident countyReceived localGov higher =>
     let trigger := incident.and countyReceived
     (trigger, if trigger = .established then localGov.and higher else .undetermined)⟩

theorem county_sequence (g h : FactStatus) :
    escalation.expected .established .undetermined g h = (.undetermined, .undetermined) ∧
    ((escalation.expected .established .established g h).2 = .established ↔
      g = .established ∧ h = .established) := by
  cases g <;> cases h <;> decide

-- Art 104
/-- 医疗机构的报告与县级卫生行政部门的通报分别触发。 -/
@[legal_model] def medical :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 104 "1"
        "医疗机构发现其接收的病人属于食源性疾病病人或者疑似病人的，应当按照规定及时将相关信息向所在地县级人民政府卫生行政部门报告。县级人民政府卫生行政部门认为与食品安全有关的，应当及时通报同级食品安全监督管理部门。"
     methods := [.literal]
     conclusion := "发现收治病人为食源性疾病病人或疑似病人即须按规定及时报所在地县级卫生行政部门。该部门认为相关再及时通报同级食品安全监管部门。"
     scopeNote := "后项核对同一信息已到达县级卫生行政部门时的判断，不从医疗机构报告义务推定已通报。"
     externalFacts := ["医疗机构资格、发现确诊或疑似、县级卫生行政部门主体资格、所在地县级卫生行政部门对所获信息的食品安全关联判断。"] },
   fun institution diagnosed suspected authority related =>
     (if institution = .established then diagnosed.or suspected else .undetermined,
      if authority = .established then related else .undetermined)⟩

theorem suspected_case (d : FactStatus) :
    medical.expected .established d .established .established .undetermined = (.established, .undetermined) ∧
    medical.expected .established d .established .established .established = (.established, .established) := by
  cases d <;> decide

example (d s r : FactStatus) :
    medical.expected .negated d s .undetermined r = (.undetermined, .undetermined) :=
  rfl

-- Art 105
/-- 只核接报后对食品和原料采取的两组措施。 -/
@[legal_model] def controls :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 105 "1.2"
        "（二）封存可能导致食品安全事故的食品及其原料，并立即进行检验；对确认属于被污染的食品及其原料，责令食品生产经营者依照本法第六十三条的规定召回或者停止经营；"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_052", "2025-12-01"⟩ 105 "1"
        "县级以上人民政府食品安全监督管理部门接到食品安全事故的报告后，应当立即会同同级卫生行政、农业行政等部门进行调查处理，并采取下列措施，防止或者减轻社会危害：",
       .relatedProvision, "第一款统领句确定接报的机关和程序起点。"⟩,
       ⟨distribution.reading.source, .relatedProvision, "责令召回或者停止经营衔接第六十三条，不替代经营者自身判断。"⟩]
     conclusion := "可能致事故即须封存并立即检验。确认污染另触发责令依第六十三条召回或停止经营。"
     scopeNote := "核对县级以上食品安全监管部门接报后的职责，不把可能致事故等同确认污染。"
     externalFacts := ["机关资格、事故报告已收到、食品或原料可能致事故、已确认污染。"] },
   fun competent received possible confirmed =>
     if competent = .established then (received.and possible, received.and confirmed)
     else (.undetermined, .undetermined)⟩

theorem control_stages (confirmed : FactStatus) :
    controls.expected .established .established .established confirmed = (.established, confirmed) ∧
    controls.expected .established .negated .established confirmed = (.negated, .negated) ∧
    controls.expected .undetermined .established .established confirmed = (.undetermined, .undetermined) := by
  cases confirmed <;> decide

-- 回归检查条款定位。即使计算不变，也不能将普通与快速检测的引文互换，
-- 或把事故处置的第二项、统领句和所转引的召回规定混为同一位置。
example :
    let location := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
    [sale.reading.source, production.reading.source, distribution.reading.source,
     samplingCheck.reading.source, ordinary.reading.source, rapid.reading.source,
     reporters.reading.source, escalation.reading.source, medical.reading.source,
     controls.reading.source].map location ++
       controls.reading.supporting.map (fun x => location x.source) =
    [(35,"1"), (63,"1"), (63,"2"), (87,"1"), (88,"1"), (88,"2"),
     (103,"1"), (103,"3"), (104,"1"), (105,"1.2"), (105,"1"), (63,"2")] := by rfl

end CnLaw.Semantics.FoodSafety.Control
