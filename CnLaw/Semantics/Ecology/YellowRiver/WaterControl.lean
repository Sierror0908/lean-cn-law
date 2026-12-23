import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国黄河保护法（2022-10-30 通过，2023-04-01 施行）
https://www.mee.gov.cn/ywgz/fgbz/fl/202210/t20221030_998324.shtml

第13、46条分开核应急调度和方案报批。第49至51、54条分开核区域指标、
审批分工和新增许可限制。第26条另核岸线建设。版别键取全国目录施行日。
每次核同一流域内事项，三值表示已证实、已否定、未核定（含证据冲突）。
各项否定仅针对所问的条件，不能据此发证或认定项目合法。
-/

namespace CnLaw.Semantics.YellowRiver.WaterControl
open CnLaw CnLaw.Organization

/-- 第13条的明示情形。其他情形另核是否属于“等”的范围。 -/
@[legal_model, legal_non_action] inductive Event where
  | drought | warningFlow | reservoirFailure | pollution
  deriving DecidableEq

@[legal_model] def events : LegalModel (List Event) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2022-10-30"⟩ 13 "3"
        "出现严重干旱、省际或者重要控制断面流量降至预警流量、水库运行故障、重大水污染事故"
     methods := [.literal]
     conclusion := "预警流量限省际或者重要控制断面，干旱和水污染事故各有程度限定。"
     scopeNote := "仅明列部分，不封闭其他情形。" },
   [.drought, .warningFlow, .reservoirFailure, .pollution]⟩

@[legal_model] def eventTerms : LegalModel.EnumerationMapping events :=
  { entries := [("严重干旱", [.drought]), ("省际或者重要控制断面流量降至预警流量", [.warningFlow]),
                ("水库运行故障", [.reservoirFailure]), ("重大水污染事故", [.pollution])] }

/-- 黄河流域管理机构组织实施应急调度的义务。风险须与所查情形相关。 -/
@[legal_model] def emergency :
    LegalModel ((Event → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2022-10-30"⟩ 13 "3"
        "出现严重干旱、省际或者重要控制断面流量降至预警流量、水库运行故障、重大水污染事故等情形，可能造成供水危机、黄河断流时，黄河流域管理机构应当组织实施应急调度。"
     methods := [.literal]
     conclusion := "至少一种情形出现，并可能引起任一所列后果，无须等到实际断流。"
     scopeNote := "仅核组织实施义务，不指定预案批准者。"
     externalFacts := ["明列情形，其他相当情形，可能造成供水危机、可能造成黄河断流。"] },
   fun occurs other crisis dry =>
     ((events.expected.map occurs).foldr FactStatus.or other).and (crisis.or dry)⟩

@[legal_auxiliary "三值析取的通用化简"]
private theorem or_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem emergency_iff (f : Event → FactStatus) (o c d : FactStatus) :
    emergency.expected f o c d = .established ↔
      (f .drought = .established ∨ f .warningFlow = .established ∨
       f .reservoirFailure = .established ∨ f .pollution = .established ∨ o = .established) ∧
      (c = .established ∨ d = .established) := by
  simp [emergency, events, FactStatus.and_eq_established_iff, or_yes]

/-- 第46条第2款两种方案，按所报方案选取核验路径。 -/
@[legal_model, legal_non_action] inductive Plan where
  | river | interprovincial
  deriving DecidableEq

@[legal_model] def plans : LegalModel (List Plan) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2022-10-30"⟩ 46 "2"
        "黄河流域管理机构商黄河流域省级人民政府制定和调整黄河水量分配方案和跨省支流水量分配方案。"
     methods := [.literal]
     conclusion := "流域管理机构商流域省级人民政府制定和调整的两种方案分别报批。"
     scopeNote := "不含省内方案。" }, [.river, .interprovincial]⟩

@[legal_model] def planTerms : LegalModel.EnumerationMapping plans :=
  { entries := [("黄河水量分配方案", [.river]), ("跨省支流水量分配方案", [.interprovincial])] }

/-- 两项审查以本次报送时为界。末两个参数分别核报国务院、报国务院授权的部门。 -/
@[legal_model] def submission :
    LegalModel (Option Plan → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2022-10-30"⟩ 46 "2"
        "黄河流域管理机构商黄河流域省级人民政府制定和调整黄河水量分配方案和跨省支流水量分配方案。黄河水量分配方案经国务院发展改革部门、水行政主管部门审查后，报国务院批准。跨省支流水量分配方案报国务院授权的部门批准。"
     methods := [.literal]
     conclusion := "两种方案均需商省级政府制定或调整。黄河方案须两部门先审再报国务院，跨省支流方案报授权部门。"
     scopeNote := "仅核制定或调整及报批路径，不推定已批准。"
     externalFacts := ["方案类别，流域机构商省级政府制定或调整，报前发展改革、水行政部门各自审查，两个报送去向。"] },
   fun plan consulted development water council authorized =>
     match plan with
     | some .river => FactStatus.all [consulted, development, water, council]
     | some .interprovincial => consulted.and authorized
     | none => .undetermined⟩

theorem plan_routes (c d w g a : FactStatus) :
    (submission.expected (some .river) c d w g a = .established ↔
      c = .established ∧ d = .established ∧ w = .established ∧ g = .established) ∧
    (submission.expected (some .interprovincial) c d w g a = .established ↔
      c = .established ∧ a = .established) ∧
    submission.expected none c d w g a = .undetermined := by
  simp [submission, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第49条第1款地表水部分。可比的区域总量与方案指标用同一精确单位的整数表示。 -/
@[legal_model] def surface :
    LegalModel (Option (Nat × Nat) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2022-10-30"⟩ 49 "1"
        "黄河流域县级以上行政区域的地表水取用水总量不得超过水量分配方案确定的控制指标，并符合生态流量和生态水位的管控指标要求"
     methods := [.literal]
     conclusion := "总量可以等于上限，生态流量和生态水位须分别符合指标。"
     scopeNote := "限流域县级以上行政区域地表水，不据此划分超载地区。"
     externalFacts := ["同期总量及指标，生态流量、生态水位合规性。不能比较时数值对缺失。"] },
   fun amounts flow level =>
     let within := match amounts with
       | some (used, cap) => FactStatus.ofBool (decide (used ≤ cap))
       | none => .undetermined
     within.and (flow.and level)⟩

theorem surface_iff (u k : Nat) (f l : FactStatus) :
    surface.expected (some (u, k)) f l = .established ↔
      u ≤ k ∧ f = .established ∧ l = .established := by
  by_cases h : u ≤ k <;> simp [surface, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

theorem surface_edges (k : Nat) (f l : FactStatus) :
    surface.expected (some (k, k+1)) f l = f.and l ∧
    surface.expected (some (k, k)) f l = f.and l ∧
    surface.expected (some (k+1, k)) f l = .negated := by
  have h : ¬ k+1 ≤ k := by omega
  simp [surface, FactStatus.ofBool, FactStatus.established_and, h]
  rfl

theorem surface_missing (f l : FactStatus) :
    surface.expected none f l = (if f = .negated ∨ l = .negated then .negated else .undetermined) := by
  cases f <;> cases l <;> decide

/-- 第50条第2款。依次返回流域机构审批、地方水行政部门审批、
流域机构须研究取水口所在地省级水行政部门意见。均限依法进入本款的申请。 -/
@[legal_model] def routing :
    LegalModel (FactStatus → FactStatus → Option (Nat × Nat) → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2022-10-30"⟩ 50 "2"
        "黄河干流取水，以及跨省重要支流指定河段限额以上取水，由黄河流域管理机构负责审批取水申请，审批时应当研究取水口所在地的省级人民政府水行政主管部门的意见；其他取水由黄河流域县级以上地方人民政府水行政主管部门负责审批取水申请。指定河段和限额标准由国务院水行政主管部门确定公布、适时调整。"
     methods := [.literal]
     conclusion := "干流不限额。跨省重要支流须位于指定河段且达到限额，以上含本数。研究意见不等于取得同意。"
     scopeNote := "单一取水口。干流和指定支流不能同时成立，冲突时不分派。其他取水归县级以上地方水行政主管部门。"
     externalFacts := ["干流，跨省重要支流指定河段，同单位申请量与适用限额。"] },
   fun main designated amounts =>
     let enough := match amounts with
       | some (amount, limit) => FactStatus.ofBool (decide (limit ≤ amount))
       | none => .undetermined
     let basin := match main, designated with
       | .established, .established => FactStatus.undetermined
       | .established, _ => .established
       | _, .established => enough
       | _, _ => main.or (designated.and enough)
     (basin, basin.not, basin)⟩

theorem main_and_conflict (q : Option (Nat × Nat)) :
    routing.expected .established .negated q = (.established, .negated, .established) ∧
    routing.expected .established .established q = (.undetermined, .undetermined, .undetermined) ∧
    routing.expected .negated .negated q = (.negated, .established, .negated) := by
  cases q <;> simp [routing, FactStatus.and, FactStatus.or, FactStatus.not]

theorem tributary_iff (u k : Nat) :
    routing.expected .negated .established (some (u, k)) =
      if k ≤ u then (.established, .negated, .established)
      else (.negated, .established, .negated) := by
  by_cases h : k ≤ u <;> simp [routing, h, FactStatus.ofBool, FactStatus.not]

theorem tributary_edges (k : Nat) :
    routing.expected .negated .established (some (k, k+1)) = (.negated, .established, .negated) ∧
    routing.expected .negated .established (some (k, k)) = (.established, .negated, .established) ∧
    routing.expected .negated .established (some (k+1, k)) = (.established, .negated, .established) := by
  have h : ¬ k+1 ≤ k := by omega
  simp [tributary_iff, h]

theorem missing_limit (m d : FactStatus) :
    (routing.expected m d none).1 = .undetermined ↔
      (m = .established ∧ d = .established) ∨
      (m ≠ .established ∧ (m = .undetermined ∨ d ≠ .negated)) := by
  cases m <;> cases d <;> decide

/-- 采用核定分区，未查明或证据矛盾用 none。 -/
@[legal_model, legal_non_action] inductive Zone where
  | overloaded | critical | ordinary
  deriving DecidableEq

@[legal_model] def zones : LegalModel (List Zone) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2022-10-30"⟩ 51 "1"
        "评估结果作为划定水资源超载地区、临界超载地区、不超载地区的依据。"
     methods := [.literal]
     conclusion := "评估结果是划区依据，三类区域分列。"
     scopeNote := "不从单项取水量计算承载能力。" }, [.overloaded, .critical, .ordinary]⟩

@[legal_model] def zoneTerms : LegalModel.EnumerationMapping zones :=
  { entries := [("水资源超载地区", [.overloaded]), ("临界超载地区", [.critical]),
                ("不超载地区", [.ordinary])] }

/-- 输入为是否把句首例外延及分号后、分区、新增、民生保障。输出为禁止、严格限制。 -/
@[legal_model] def restrictions :
    LegalModel (Bool → Option Zone → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2022-10-30"⟩ 51 "3"
        "除生活用水等民生保障用水外，黄河流域水资源超载地区不得新增取水许可；水资源临界超载地区应当严格限制新增取水许可。"
     methods := [.literal]
     conclusion := "分号前禁止新增并排除民生用水。分号后另列严格限制，比较独立分句与句首例外统领两句的读法。"
     scopeNote := "仅比较本款两种效果，两种例外范围均待复核。"
     externalFacts := ["依第1款核定的分区、是否新增、是否生活用水等民生保障用水。"] },
   fun extend zone added livelihood =>
     let ordinaryUse := added.and livelihood.not
     let strict := if extend then ordinaryUse else added
     match zone with
     | some .overloaded => (ordinaryUse, .negated)
     | some .critical => (.negated, strict)
     | some .ordinary => (.negated, .negated)
     | none => (FactStatus.undetermined.and ordinaryUse, FactStatus.undetermined.and strict)⟩

theorem overload_bar (r : Bool) (z : Option Zone) (a l : FactStatus) :
    (restrictions.expected r z a l).1 = .established ↔
      z = some .overloaded ∧ a = .established ∧ l = .negated := by
  cases z with
  | none => cases r <;> cases a <;> cases l <;> decide
  | some z => cases r <;> cases z <;> cases a <;> cases l <;> decide

theorem critical_split (z : Option Zone) :
    restrictions.expected false z .established .established ≠
      restrictions.expected true z .established .established ↔
      z = some .critical ∨ z = none := by
  cases z with
  | none => decide
  | some z => cases z <;> decide

/-- 用同一总量等于上限且生态达标的输入，检验是否能推出一律禁止新增。 -/
theorem cap_not_zone (k : Nat) (r : Bool) :
    surface.expected (some (k, k)) .established .established = .established ∧
    restrictions.expected r (some .overloaded) .established .negated = (.established, .negated) ∧
    restrictions.expected r (some .critical) .established .negated = (.negated, .established) ∧
    restrictions.expected r none .established .negated = (.undetermined, .undetermined) := by
  constructor
  · exact (surface_iff _ _ _ _).mpr ⟨Nat.le_refl k, rfl, rfl⟩
  cases r <;> decide

/-- 第54条第1款。同一建设项目分别核准入负面清单和淘汰类目录。
true 按并列列举任一命中，false 按同时列入。 -/
@[legal_model] def refusal : LegalModel (Bool → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2022-10-30"⟩ 54 "1"
        "列入高耗水产业准入负面清单和淘汰类高耗水产业目录的建设项目，取水申请不予批准。"
     methods := [.literal, .systematic]
     conclusion := "比较两种理解。和可连接两种独立制度的对象，也可按列入的累积条件检验。"
     scopeNote := "限黄河流域建设项目取水申请，未命中不等于应批准。"
     externalFacts := ["同一项目分别列入两份适用名单的事实。"] },
   fun eitherList negative phaseOut => if eitherList then negative.or phaseOut else negative.and phaseOut⟩

theorem list_split (n p : FactStatus) :
    (refusal.expected true n p = .established ∧ refusal.expected false n p = .negated) ↔
      (n = .established ∧ p = .negated) ∨ (n = .negated ∧ p = .established) := by
  cases n <;> cases p <;> decide

theorem livelihood_not_clearance (r t : Bool) :
    restrictions.expected r (some .overloaded) .established .established = (.negated, .negated) ∧
    refusal.expected t .established .established = .established := by
  cases r <;> cases t <;> decide

/-- 两组读法只供复核。分别检验临界区严格限制与列名不予批准，不指定优先解释。 -/
@[legal_model] def criticalCandidate :
    LegalModel (Bool → Interpretation.Candidate (FactStatus × FactStatus)) :=
  ⟨{ source := restrictions.reading.source
     methods := [.literal]
     conclusion := "临界区严格限制是否受句首例外约束，按分号作用分别检验。"
     scopeNote := "限已核定的临界区，两个输入为新增与民生属性。" },
   fun extend => {
     id := if extend then "critical.shared" else "critical.separate"
     provisionId := "cn_07_022#art51.3"
     methods := [.literal]
     basis := { kind := .statutoryText, sourceTitle := "中华人民共和国黄河保护法第五十一条第三款"
                scopeNote := "临界超载地区严格限制新增取水许可" }
     status := .unverified
     applies := fun x => (restrictions.expected extend (some .critical) x.1 x.2).2 ≠ .undetermined
     holds := fun x => (restrictions.expected extend (some .critical) x.1 x.2).2 = .established }⟩

@[legal_model] def listCandidate :
    LegalModel (Bool → Interpretation.Candidate (FactStatus × FactStatus)) :=
  ⟨{ source := refusal.reading.source
     methods := [.literal, .systematic]
     conclusion := "分别按制度并列与条件累积检验不予批准。"
     scopeNote := "两输入依次为负面清单与淘汰类目录的列入状态。" },
   fun eitherList => {
     id := if eitherList then "lists.either" else "lists.both"
     provisionId := "cn_07_022#art54.1"
     methods := [.literal, .systematic]
     basis := { kind := .statutoryText, sourceTitle := "中华人民共和国黄河保护法第五十四条第一款"
                scopeNote := "高耗水建设项目的列名条件" }
     status := .unverified
     applies := fun x => refusal.expected eitherList x.1 x.2 ≠ .undetermined
     holds := fun x => refusal.expected eitherList x.1 x.2 = .established }⟩

example (r : Bool) :
    (listCandidate.expected r).isCurrent = false ∧
    (criticalCandidate.expected r).isCurrent = false := by cases r <;> decide

/-- 同一临界区新增民生取水，两候选都有确定答案，只有分句独立读法触发严格限制。 -/
theorem critical_livelihood (extend : Bool) :
    (criticalCandidate.expected extend).applies (.established, .established) ∧
    ((criticalCandidate.expected extend).holds (.established, .established) ↔ extend = false) := by
  cases extend <;> simp [criticalCandidate, restrictions, FactStatus.and, FactStatus.not]

/-- 第26条第2款两句的受控建设对象。 -/
@[legal_model, legal_non_action] inductive Facility where
  | chemicalPark | chemicalProject | tailings
  deriving DecidableEq

@[legal_model] def facilities : LegalModel (List Facility) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2022-10-30"⟩ 26 "2"
        "禁止在黄河干支流岸线管控范围内新建、扩建化工园区和化工项目。禁止在黄河干流岸线和重要支流岸线的管控范围内新建、改建、扩建尾矿库"
     methods := [.literal]
     conclusion := "前句并列化工园区和化工项目，后句另指尾矿库。"
     scopeNote := "这里只列对象，地域和改建例外在禁令中另核。" },
   [.chemicalPark, .chemicalProject, .tailings]⟩

@[legal_model] def facilityTerms : LegalModel.EnumerationMapping facilities :=
  { entries := [("化工园区", [.chemicalPark]), ("化工项目", [.chemicalProject]), ("尾矿库", [.tailings])] }

/-- 第26条第2款。一次核一个建设内容。依次输入各类对象的认定情况、
所在岸线管控区、该处是否干流或重要支流、新建或扩建、改建、法定提升目的。
两种施工性质同时为真须先分清工程内容。 -/
@[legal_model] def shoreline :
    LegalModel ((Facility → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2022-10-30"⟩ 26 "2"
        "禁止在黄河干支流岸线管控范围内新建、扩建化工园区和化工项目。禁止在黄河干流岸线和重要支流岸线的管控范围内新建、改建、扩建尾矿库；但是以提升安全水平、生态环境保护水平为目的的改建除外。"
     methods := [.literal]
     conclusion := "化工禁令及于干支流管控区的新扩建，尾矿库限干流和重要支流管控区，提升目的只可能排除改建。"
     scopeNote := "各返回一项禁令的触发状态。第3款公布范围另核，不设统一距离。"
     externalFacts := ["项目属性，岸线管控范围和河流类别，工程性质，是否符合提升安全水平、生态环境保护水平的目的要求。"] },
   fun kind inside major build rebuild purpose =>
     let chemical := (kind .chemicalPark).or (kind .chemicalProject)
     let tailings := kind .tailings
     match build, rebuild with
     | .established, .established => (.undetermined, .undetermined)
     | _, _ =>
       let covered := build.or (rebuild.and purpose.not)
       ((chemical.and inside).and build, ((tailings.and inside).and major).and covered)⟩

theorem bank_scope (kind : Facility → FactStatus) (i m p : FactStatus) :
    shoreline.expected kind i m .established .negated p =
      (((kind .chemicalPark).or (kind .chemicalProject)).and i,
       ((kind .tailings).and i).and m) := by
  simp [shoreline, FactStatus.or, FactStatus.and_established]

theorem rebuild_exception (i m p : FactStatus) :
    shoreline.expected (fun x => if x = .tailings then .established else .negated)
      i m .negated .established p =
      (.negated, (i.and m).and p.not) ∧
    shoreline.expected (fun x => if x = .tailings then .established else .negated)
      i m .established .established p =
      (.undetermined, .undetermined) := by
  cases i <;> cases m <;> cases p <;> decide

/-- 核对各判断及明列范围的条号，避免移动引句时误改定位。 -/
example :
    [events.reading.source, emergency.reading.source, plans.reading.source, submission.reading.source,
     surface.reading.source, routing.reading.source, zones.reading.source, restrictions.reading.source,
     refusal.reading.source, facilities.reading.source, shoreline.reading.source].map (·.provision.article) =
    [13, 13, 46, 46, 49, 50, 51, 51, 54, 26, 26] := by decide


/-! ## NormVerify 逐条原文—规则机器对照投影（第13、26、46、49、50、51、54条） -/

/-- 第51条第1款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt51p1LeadClause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt51p1LeadScope : LegalModel (List NvArt51p1LeadClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 51) "1"
    "国家在黄河流域实行水资源差别化管理。").literalModel
    "对应第51条第1款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt51p1LeadMapping : LegalModel.EnumerationMapping nvArt51p1LeadScope :=
  nvArt51p1LeadScope.mapSingle "国家在黄河流域实行水资源差别化管理。"

/-- 第54条第1款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt54p1LeadClause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt54p1LeadScope : LegalModel (List NvArt54p1LeadClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 54) "1"
    "国家在黄河流域实行高耗水产业准入负面清单和淘汰类高耗水产业目录制度。").literalModel
    "对应第54条第1款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt54p1LeadMapping : LegalModel.EnumerationMapping nvArt54p1LeadScope :=
  nvArt54p1LeadScope.mapSingle "国家在黄河流域实行高耗水产业准入负面清单和淘汰类高耗水产业目录制度。"

/-- 第13条第1款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt13p1Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt13p1Scope : LegalModel (List NvArt13p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 13) "1"
    "国家加强黄河流域自然灾害的预防与应急准备、监测与预警、应急处置与救援、事后恢复与重建体系建设，维护相关工程和设施安全，控制、减轻和消除自然灾害引起的危害。").literalModel
    "对应第13条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt13p1Mapping : LegalModel.EnumerationMapping nvArt13p1Scope :=
  nvArt13p1Scope.mapSingle "国家加强黄河流域自然灾害的预防与应急准备、监测与预警、应急处置与救援、事后恢复与重建体系建设，维护相关工程和设施安全，控制、减轻和消除自然灾害引起的危害。"

@[norm_projection] def nvArt13p1Projection :
    LegalModel.EnumerationProjection nvArt13p1Scope :=
  nvArt13p1Mapping.statement .duty "国家"
    (decode := nvArt13p1Mapping.decodeExact
      "加强黄河流域自然灾害的预防与应急准备、监测与预警、应急处置与救援、事后恢复与重建体系建设，维护相关工程和设施安全，控制、减轻和消除自然灾害引起的危害"
      "国家加强黄河流域自然灾害的预防与应急准备、监测与预警、应急处置与救援、事后恢复与重建体系建设，维护相关工程和设施安全，控制、减轻和消除自然灾害引起的危害。")
    (territorialScope := some "黄河流域")

/-- 第13条第2款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt13p2Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt13p2Scope : LegalModel (List NvArt13p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 13) "2"
    "国务院生态环境主管部门应当会同国务院有关部门和黄河流域省级人民政府，建立健全黄河流域突发生态环境事件应急联动工作机制，与国家突发事件应急体系相衔接，加强对黄河流域突发生态环境事件的应对管理。").literalModel
    "对应第13条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt13p2Mapping : LegalModel.EnumerationMapping nvArt13p2Scope :=
  nvArt13p2Scope.mapSingle "国务院生态环境主管部门应当会同国务院有关部门和黄河流域省级人民政府，建立健全黄河流域突发生态环境事件应急联动工作机制，与国家突发事件应急体系相衔接，加强对黄河流域突发生态环境事件的应对管理。"

@[norm_projection] def nvArt13p2Projection :
    LegalModel.EnumerationProjection nvArt13p2Scope :=
  nvArt13p2Mapping.statement .duty "国务院生态环境主管部门"
    (decode := nvArt13p2Mapping.decodeExact
      "会同国务院有关部门和黄河流域省级人民政府，建立健全黄河流域突发生态环境事件应急联动工作机制，与国家突发事件应急体系相衔接，加强对黄河流域突发生态环境事件的应对管理"
      "国务院生态环境主管部门应当会同国务院有关部门和黄河流域省级人民政府，建立健全黄河流域突发生态环境事件应急联动工作机制，与国家突发事件应急体系相衔接，加强对黄河流域突发生态环境事件的应对管理。")
    (territorialScope := some "黄河流域")

/-- 第13条第3款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt13p3Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt13p3Scope : LegalModel (List NvArt13p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 13) "3"
    "出现严重干旱、省际或者重要控制断面流量降至预警流量、水库运行故障、重大水污染事故等情形，可能造成供水危机、黄河断流时，黄河流域管理机构应当组织实施应急调度。").literalModel
    "对应第13条第3款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt13p3Mapping : LegalModel.EnumerationMapping nvArt13p3Scope :=
  nvArt13p3Scope.mapSingle "出现严重干旱、省际或者重要控制断面流量降至预警流量、水库运行故障、重大水污染事故等情形，可能造成供水危机、黄河断流时，黄河流域管理机构应当组织实施应急调度。"

@[norm_projection] def nvArt13p3Projection :
    LegalModel.EnumerationProjection nvArt13p3Scope :=
  nvArt13p3Mapping.statement .duty "黄河流域管理机构"
    (decode := nvArt13p3Mapping.decodeExact
      "组织实施应急调度"
      "出现严重干旱、省际或者重要控制断面流量降至预警流量、水库运行故障、重大水污染事故等情形，可能造成供水危机、黄河断流时，黄河流域管理机构应当组织实施应急调度。")
    (prerequisites := ["出现严重干旱、省际或者重要控制断面流量降至预警流量、水库运行故障、重大水污染事故等情形，可能造成供水危机、黄河断流时"])
    (territorialScope := some "黄河流域")

/-- 第26条第1款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt26p1aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt26p1aScope : LegalModel (List NvArt26p1aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 26) "1"
    "黄河流域省级人民政府根据本行政区域的生态环境和资源利用状况，按照生态保护红线、环境质量底线、资源利用上线的要求，制定生态环境分区管控方案和生态环境准入清单，报国务院生态环境主管部门备案后实施。").literalModel
    "对应第26条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt26p1aMapping : LegalModel.EnumerationMapping nvArt26p1aScope :=
  nvArt26p1aScope.mapSingle "黄河流域省级人民政府根据本行政区域的生态环境和资源利用状况，按照生态保护红线、环境质量底线、资源利用上线的要求，制定生态环境分区管控方案和生态环境准入清单，报国务院生态环境主管部门备案后实施。"

@[norm_projection] def nvArt26p1aProjection :
    LegalModel.EnumerationProjection nvArt26p1aScope :=
  nvArt26p1aMapping.statement .duty "黄河流域省级人民政府"
    (decode := nvArt26p1aMapping.decodeExact
      "制定生态环境分区管控方案和生态环境准入清单，报国务院生态环境主管部门备案后实施"
      "黄河流域省级人民政府根据本行政区域的生态环境和资源利用状况，按照生态保护红线、环境质量底线、资源利用上线的要求，制定生态环境分区管控方案和生态环境准入清单，报国务院生态环境主管部门备案后实施。")
    (prerequisites := ["根据本行政区域的生态环境和资源利用状况", "按照生态保护红线、环境质量底线、资源利用上线的要求"])
    (territorialScope := some "本行政区域")

/-- 第26条第1款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt26p1bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt26p1bScope : LegalModel (List NvArt26p1bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 26) "1"
    "生态环境分区管控方案和生态环境准入清单应当与国土空间规划相衔接。").literalModel
    "对应第26条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt26p1bMapping : LegalModel.EnumerationMapping nvArt26p1bScope :=
  nvArt26p1bScope.mapSingle "生态环境分区管控方案和生态环境准入清单应当与国土空间规划相衔接。"

@[norm_projection] def nvArt26p1bProjection :
    LegalModel.EnumerationProjection nvArt26p1bScope :=
  nvArt26p1bMapping.statement .duty "生态环境分区管控方案和生态环境准入清单"
    (decode := nvArt26p1bMapping.decodeExact
      "应当与国土空间规划相衔接"
      "生态环境分区管控方案和生态环境准入清单应当与国土空间规划相衔接。")

/-- 第26条第2款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt26p2aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt26p2aScope : LegalModel (List NvArt26p2aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 26) "2"
    "禁止在黄河干支流岸线管控范围内新建、扩建化工园区和化工项目。").literalModel
    "对应第26条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt26p2aMapping : LegalModel.EnumerationMapping nvArt26p2aScope :=
  nvArt26p2aScope.mapSingle "禁止在黄河干支流岸线管控范围内新建、扩建化工园区和化工项目。"

@[norm_projection] def nvArt26p2aProjection :
    LegalModel.EnumerationProjection nvArt26p2aScope :=
  nvArt26p2aMapping.statement .prohibition "任何单位或个人"
    (decode := nvArt26p2aMapping.decodeExact
      "禁止在黄河干支流岸线管控范围内新建、扩建化工园区和化工项目"
      "禁止在黄河干支流岸线管控范围内新建、扩建化工园区和化工项目。")
    (prerequisites := ["在黄河干支流岸线管控范围内"])
    (territorialScope := some "黄河干支流岸线管控范围内")

/-- 第26条第2款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt26p2bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt26p2bScope : LegalModel (List NvArt26p2bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 26) "2"
    "禁止在黄河干流岸线和重要支流岸线的管控范围内新建、改建、扩建尾矿库；但是以提升安全水平、生态环境保护水平为目的的改建除外。").literalModel
    "对应第26条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt26p2bMapping : LegalModel.EnumerationMapping nvArt26p2bScope :=
  nvArt26p2bScope.mapSingle "禁止在黄河干流岸线和重要支流岸线的管控范围内新建、改建、扩建尾矿库；但是以提升安全水平、生态环境保护水平为目的的改建除外。"

@[norm_projection] def nvArt26p2bProjection :
    LegalModel.EnumerationProjection nvArt26p2bScope :=
  nvArt26p2bMapping.statement .prohibition "任何单位或个人"
    (decode := nvArt26p2bMapping.decodeExact
      "禁止在黄河干流岸线和重要支流岸线的管控范围内新建、改建、扩建尾矿库"
      "禁止在黄河干流岸线和重要支流岸线的管控范围内新建、改建、扩建尾矿库；但是以提升安全水平、生态环境保护水平为目的的改建除外。")
    (prerequisites := ["在黄河干流岸线和重要支流岸线的管控范围内"])
    (exceptions := ["以提升安全水平、生态环境保护水平为目的的改建"])
    (territorialScope := some "黄河干流岸线和重要支流岸线的管控范围内")

/-- 第26条第3款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt26p3Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt26p3Scope : LegalModel (List NvArt26p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 26) "3"
    "干支流目录、岸线管控范围由国务院水行政、自然资源、生态环境主管部门按照职责分工，会同黄河流域省级人民政府确定并公布。").literalModel
    "对应第26条第3款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt26p3Mapping : LegalModel.EnumerationMapping nvArt26p3Scope :=
  nvArt26p3Scope.mapSingle "干支流目录、岸线管控范围由国务院水行政、自然资源、生态环境主管部门按照职责分工，会同黄河流域省级人民政府确定并公布。"

@[norm_projection] def nvArt26p3Projection :
    LegalModel.EnumerationProjection nvArt26p3Scope :=
  nvArt26p3Mapping.statement .authority "国务院水行政、自然资源、生态环境主管部门"
    (decode := nvArt26p3Mapping.decodeExact
      "按照职责分工，会同黄河流域省级人民政府确定并公布干支流目录、岸线管控范围"
      "干支流目录、岸线管控范围由国务院水行政、自然资源、生态环境主管部门按照职责分工，会同黄河流域省级人民政府确定并公布。")

/-- 第46条第1款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt46p1aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt46p1aScope : LegalModel (List NvArt46p1aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 46) "1"
    "国家对黄河水量实行统一配置。").literalModel
    "对应第46条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt46p1aMapping : LegalModel.EnumerationMapping nvArt46p1aScope :=
  nvArt46p1aScope.mapSingle "国家对黄河水量实行统一配置。"

@[norm_projection] def nvArt46p1aProjection :
    LegalModel.EnumerationProjection nvArt46p1aScope :=
  nvArt46p1aMapping.statement .duty "国家"
    (decode := nvArt46p1aMapping.decodeExact
      "对黄河水量实行统一配置"
      "国家对黄河水量实行统一配置。")

/-- 第46条第1款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt46p1bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt46p1bScope : LegalModel (List NvArt46p1bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 46) "1"
    "制定和调整黄河水量分配方案，应当充分考虑黄河流域水资源条件、生态环境状况、区域用水状况、节水水平、洪水资源化利用等，统筹当地水和外调水、常规水和非常规水，科学确定水资源可利用总量和河道输沙入海水量，分配区域地表水取用水总量。").literalModel
    "对应第46条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt46p1bMapping : LegalModel.EnumerationMapping nvArt46p1bScope :=
  nvArt46p1bScope.mapSingle "制定和调整黄河水量分配方案，应当充分考虑黄河流域水资源条件、生态环境状况、区域用水状况、节水水平、洪水资源化利用等，统筹当地水和外调水、常规水和非常规水，科学确定水资源可利用总量和河道输沙入海水量，分配区域地表水取用水总量。"

@[norm_projection] def nvArt46p1bProjection :
    LegalModel.EnumerationProjection nvArt46p1bScope :=
  nvArt46p1bMapping.statement .duty "制定和调整黄河水量分配方案的部门"
    (decode := nvArt46p1bMapping.decodeExact
      "应当充分考虑黄河流域水资源条件、生态环境状况、区域用水状况、节水水平、洪水资源化利用等，统筹当地水和外调水、常规水和非常规水，科学确定水资源可利用总量和河道输沙入海水量，分配区域地表水取用水总量"
      "制定和调整黄河水量分配方案，应当充分考虑黄河流域水资源条件、生态环境状况、区域用水状况、节水水平、洪水资源化利用等，统筹当地水和外调水、常规水和非常规水，科学确定水资源可利用总量和河道输沙入海水量，分配区域地表水取用水总量。")
    (prerequisites := ["制定和调整黄河水量分配方案"])

/-- 第46条第2款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt46p2aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt46p2aScope : LegalModel (List NvArt46p2aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 46) "2"
    "黄河流域管理机构商黄河流域省级人民政府制定和调整黄河水量分配方案和跨省支流水量分配方案。").literalModel
    "对应第46条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt46p2aMapping : LegalModel.EnumerationMapping nvArt46p2aScope :=
  nvArt46p2aScope.mapSingle "黄河流域管理机构商黄河流域省级人民政府制定和调整黄河水量分配方案和跨省支流水量分配方案。"

@[norm_projection] def nvArt46p2aProjection :
    LegalModel.EnumerationProjection nvArt46p2aScope :=
  nvArt46p2aMapping.statement .procedure "黄河流域管理机构"
    (decode := nvArt46p2aMapping.decodeExact
      "商黄河流域省级人民政府制定和调整黄河水量分配方案和跨省支流水量分配方案"
      "黄河流域管理机构商黄河流域省级人民政府制定和调整黄河水量分配方案和跨省支流水量分配方案。")

/-- 第46条第2款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt46p2bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt46p2bScope : LegalModel (List NvArt46p2bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 46) "2"
    "黄河水量分配方案经国务院发展改革部门、水行政主管部门审查后，报国务院批准。").literalModel
    "对应第46条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt46p2bMapping : LegalModel.EnumerationMapping nvArt46p2bScope :=
  nvArt46p2bScope.mapSingle "黄河水量分配方案经国务院发展改革部门、水行政主管部门审查后，报国务院批准。"

@[norm_projection] def nvArt46p2bProjection :
    LegalModel.EnumerationProjection nvArt46p2bScope :=
  nvArt46p2bMapping.statement .procedure "国务院发展改革部门、水行政主管部门"
    (decode := nvArt46p2bMapping.decodeExact
      "审查黄河水量分配方案后报国务院批准"
      "黄河水量分配方案经国务院发展改革部门、水行政主管部门审查后，报国务院批准。")

/-- 第46条第2款第3项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt46p2cClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt46p2cScope : LegalModel (List NvArt46p2cClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 46) "2"
    "跨省支流水量分配方案报国务院授权的部门批准。").literalModel
    "对应第46条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt46p2cMapping : LegalModel.EnumerationMapping nvArt46p2cScope :=
  nvArt46p2cScope.mapSingle "跨省支流水量分配方案报国务院授权的部门批准。"

@[norm_projection] def nvArt46p2cProjection :
    LegalModel.EnumerationProjection nvArt46p2cScope :=
  nvArt46p2cMapping.statement .procedure "国务院授权的部门"
    (decode := nvArt46p2cMapping.decodeExact
      "批准跨省支流水量分配方案"
      "跨省支流水量分配方案报国务院授权的部门批准。")

/-- 第46条第3款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt46p3Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt46p3Scope : LegalModel (List NvArt46p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 46) "3"
    "黄河流域省级人民政府水行政主管部门根据黄河水量分配方案和跨省支流水量分配方案，制定和调整本行政区域水量分配方案，经省级人民政府批准后，报黄河流域管理机构备案。").literalModel
    "对应第46条第3款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt46p3Mapping : LegalModel.EnumerationMapping nvArt46p3Scope :=
  nvArt46p3Scope.mapSingle "黄河流域省级人民政府水行政主管部门根据黄河水量分配方案和跨省支流水量分配方案，制定和调整本行政区域水量分配方案，经省级人民政府批准后，报黄河流域管理机构备案。"

@[norm_projection] def nvArt46p3Projection :
    LegalModel.EnumerationProjection nvArt46p3Scope :=
  nvArt46p3Mapping.statement .duty "黄河流域省级人民政府水行政主管部门"
    (decode := nvArt46p3Mapping.decodeExact
      "根据黄河水量分配方案和跨省支流水量分配方案，制定和调整本行政区域水量分配方案，经省级人民政府批准后，报黄河流域管理机构备案"
      "黄河流域省级人民政府水行政主管部门根据黄河水量分配方案和跨省支流水量分配方案，制定和调整本行政区域水量分配方案，经省级人民政府批准后，报黄河流域管理机构备案。")

/-- 第49条第1款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt49p1Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt49p1Scope : LegalModel (List NvArt49p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 49) "1"
    "黄河流域县级以上行政区域的地表水取用水总量不得超过水量分配方案确定的控制指标，并符合生态流量和生态水位的管控指标要求；地下水取水总量不得超过本行政区域地下水取水总量控制指标，并符合地下水水位控制指标要求。").literalModel
    "对应第49条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt49p1Mapping : LegalModel.EnumerationMapping nvArt49p1Scope :=
  nvArt49p1Scope.mapSingle "黄河流域县级以上行政区域的地表水取用水总量不得超过水量分配方案确定的控制指标，并符合生态流量和生态水位的管控指标要求；地下水取水总量不得超过本行政区域地下水取水总量控制指标，并符合地下水水位控制指标要求。"

@[norm_projection] def nvArt49p1Projection :
    LegalModel.EnumerationProjection nvArt49p1Scope :=
  nvArt49p1Mapping.statement .prohibition "黄河流域县级以上行政区域"
    (decode := nvArt49p1Mapping.decodeExact
      "地表水取用水总量不得超过水量分配方案确定的控制指标，并符合生态流量和生态水位的管控指标要求；地下水取水总量不得超过本行政区域地下水取水总量控制指标，并符合地下水水位控制指标要求"
      "黄河流域县级以上行政区域的地表水取用水总量不得超过水量分配方案确定的控制指标，并符合生态流量和生态水位的管控指标要求；地下水取水总量不得超过本行政区域地下水取水总量控制指标，并符合地下水水位控制指标要求。")
    (territorialScope := some "黄河流域县级以上行政区域")

/-- 第49条第2款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt49p2Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt49p2Scope : LegalModel (List NvArt49p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 49) "2"
    "黄河流域县级以上地方人民政府应当根据本行政区域取用水总量控制指标，统筹考虑经济社会发展用水需求、节水标准和产业政策，制定本行政区域农业、工业、生活及河道外生态等用水量控制指标。").literalModel
    "对应第49条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt49p2Mapping : LegalModel.EnumerationMapping nvArt49p2Scope :=
  nvArt49p2Scope.mapSingle "黄河流域县级以上地方人民政府应当根据本行政区域取用水总量控制指标，统筹考虑经济社会发展用水需求、节水标准和产业政策，制定本行政区域农业、工业、生活及河道外生态等用水量控制指标。"

@[norm_projection] def nvArt49p2Projection :
    LegalModel.EnumerationProjection nvArt49p2Scope :=
  nvArt49p2Mapping.statement .duty "黄河流域县级以上地方人民政府"
    (decode := nvArt49p2Mapping.decodeExact
      "根据本行政区域取用水总量控制指标，统筹考虑经济社会发展用水需求、节水标准和产业政策，制定本行政区域农业、工业、生活及河道外生态等用水量控制指标"
      "黄河流域县级以上地方人民政府应当根据本行政区域取用水总量控制指标，统筹考虑经济社会发展用水需求、节水标准和产业政策，制定本行政区域农业、工业、生活及河道外生态等用水量控制指标。")
    (territorialScope := some "黄河流域县级以上地方人民政府")

/-- 第50条第1款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt50p1Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt50p1Scope : LegalModel (List NvArt50p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 50) "1"
    "在黄河流域取用水资源，应当依法取得取水许可。").literalModel
    "对应第50条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt50p1Mapping : LegalModel.EnumerationMapping nvArt50p1Scope :=
  nvArt50p1Scope.mapSingle "在黄河流域取用水资源，应当依法取得取水许可。"

@[norm_projection] def nvArt50p1Projection :
    LegalModel.EnumerationProjection nvArt50p1Scope :=
  nvArt50p1Mapping.statement .duty "取用水资源的单位或个人"
    (decode := nvArt50p1Mapping.decodeExact
      "依法取得取水许可"
      "在黄河流域取用水资源，应当依法取得取水许可。")
    (prerequisites := ["在黄河流域取用水资源"])
    (territorialScope := some "黄河流域")

/-- 第50条第2款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt50p2aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt50p2aScope : LegalModel (List NvArt50p2aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 50) "2"
    "黄河干流取水，以及跨省重要支流指定河段限额以上取水，由黄河流域管理机构负责审批取水申请，审批时应当研究取水口所在地的省级人民政府水行政主管部门的意见；").literalModel
    "对应第50条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt50p2aMapping : LegalModel.EnumerationMapping nvArt50p2aScope :=
  nvArt50p2aScope.mapSingle "黄河干流取水，以及跨省重要支流指定河段限额以上取水，由黄河流域管理机构负责审批取水申请，审批时应当研究取水口所在地的省级人民政府水行政主管部门的意见；"

@[norm_projection] def nvArt50p2aProjection :
    LegalModel.EnumerationProjection nvArt50p2aScope :=
  nvArt50p2aMapping.statement .authority "黄河流域管理机构"
    (decode := nvArt50p2aMapping.decodeExact
      "负责审批黄河干流取水以及跨省重要支流指定河段限额以上取水的取水申请，审批时应当研究取水口所在地的省级人民政府水行政主管部门的意见"
      "黄河干流取水，以及跨省重要支流指定河段限额以上取水，由黄河流域管理机构负责审批取水申请，审批时应当研究取水口所在地的省级人民政府水行政主管部门的意见；")
    (prerequisites := ["黄河干流取水，以及跨省重要支流指定河段限额以上取水"])
    (territorialScope := some "黄河干流、跨省重要支流指定河段限额以上取水")

/-- 第50条第2款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt50p2bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt50p2bScope : LegalModel (List NvArt50p2bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 50) "2"
    "其他取水由黄河流域县级以上地方人民政府水行政主管部门负责审批取水申请。").literalModel
    "对应第50条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt50p2bMapping : LegalModel.EnumerationMapping nvArt50p2bScope :=
  nvArt50p2bScope.mapSingle "其他取水由黄河流域县级以上地方人民政府水行政主管部门负责审批取水申请。"

@[norm_projection] def nvArt50p2bProjection :
    LegalModel.EnumerationProjection nvArt50p2bScope :=
  nvArt50p2bMapping.statement .authority "黄河流域县级以上地方人民政府水行政主管部门"
    (decode := nvArt50p2bMapping.decodeExact
      "负责审批其他取水申请"
      "其他取水由黄河流域县级以上地方人民政府水行政主管部门负责审批取水申请。")
    (prerequisites := ["其他取水"])
    (territorialScope := some "黄河流域县级以上行政区域")

/-- 第50条第2款第3项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt50p2cClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt50p2cScope : LegalModel (List NvArt50p2cClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 50) "2"
    "指定河段和限额标准由国务院水行政主管部门确定公布、适时调整。").literalModel
    "对应第50条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt50p2cMapping : LegalModel.EnumerationMapping nvArt50p2cScope :=
  nvArt50p2cScope.mapSingle "指定河段和限额标准由国务院水行政主管部门确定公布、适时调整。"

@[norm_projection] def nvArt50p2cProjection :
    LegalModel.EnumerationProjection nvArt50p2cScope :=
  nvArt50p2cMapping.statement .authority "国务院水行政主管部门"
    (decode := nvArt50p2cMapping.decodeExact
      "确定公布、适时调整指定河段和限额标准"
      "指定河段和限额标准由国务院水行政主管部门确定公布、适时调整。")
    (territorialScope := some "黄河流域")
    (proceduralTiming := some "适时")

/-- 第51条第1款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt51p1aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt51p1aScope : LegalModel (List NvArt51p1aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 51) "1"
    "国务院水行政主管部门应当会同国务院自然资源主管部门定期组织开展黄河流域水资源评价和承载能力调查评估。").literalModel
    "对应第51条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt51p1aMapping : LegalModel.EnumerationMapping nvArt51p1aScope :=
  nvArt51p1aScope.mapSingle "国务院水行政主管部门应当会同国务院自然资源主管部门定期组织开展黄河流域水资源评价和承载能力调查评估。"

@[norm_projection] def nvArt51p1aProjection :
    LegalModel.EnumerationProjection nvArt51p1aScope :=
  nvArt51p1aMapping.statement .duty "国务院水行政主管部门会同国务院自然资源主管部门"
    (decode := nvArt51p1aMapping.decodeExact
      "定期组织开展黄河流域水资源评价和承载能力调查评估"
      "国务院水行政主管部门应当会同国务院自然资源主管部门定期组织开展黄河流域水资源评价和承载能力调查评估。")
    (territorialScope := some "黄河流域")
    (proceduralTiming := some "定期")

/-- 第51条第1款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt51p1bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt51p1bScope : LegalModel (List NvArt51p1bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 51) "1"
    "评估结果作为划定水资源超载地区、临界超载地区、不超载地区的依据。").literalModel
    "对应第51条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt51p1bMapping : LegalModel.EnumerationMapping nvArt51p1bScope :=
  nvArt51p1bScope.mapSingle "评估结果作为划定水资源超载地区、临界超载地区、不超载地区的依据。"

@[norm_projection] def nvArt51p1bProjection :
    LegalModel.EnumerationProjection nvArt51p1bScope :=
  nvArt51p1bMapping.statement .other "评估结果"
    (decode := nvArt51p1bMapping.decodeExact
      "作为划定水资源超载地区、临界超载地区、不超载地区的依据"
      "评估结果作为划定水资源超载地区、临界超载地区、不超载地区的依据。")
    (territorialScope := some "黄河流域")

/-- 第51条第2款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt51p2aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt51p2aScope : LegalModel (List NvArt51p2aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 51) "2"
    "水资源超载地区县级以上地方人民政府应当制定水资源超载治理方案，采取产业结构调整、强化节水等措施，实施综合治理。").literalModel
    "对应第51条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt51p2aMapping : LegalModel.EnumerationMapping nvArt51p2aScope :=
  nvArt51p2aScope.mapSingle "水资源超载地区县级以上地方人民政府应当制定水资源超载治理方案，采取产业结构调整、强化节水等措施，实施综合治理。"

@[norm_projection] def nvArt51p2aProjection :
    LegalModel.EnumerationProjection nvArt51p2aScope :=
  nvArt51p2aMapping.statement .duty "水资源超载地区县级以上地方人民政府"
    (decode := nvArt51p2aMapping.decodeExact
      "制定水资源超载治理方案，采取产业结构调整、强化节水等措施，实施综合治理"
      "水资源超载地区县级以上地方人民政府应当制定水资源超载治理方案，采取产业结构调整、强化节水等措施，实施综合治理。")
    (prerequisites := ["水资源超载地区"])
    (territorialScope := some "水资源超载地区")

/-- 第51条第2款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt51p2bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt51p2bScope : LegalModel (List NvArt51p2bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 51) "2"
    "水资源临界超载地区县级以上地方人民政府应当采取限制性措施，防止水资源超载。").literalModel
    "对应第51条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt51p2bMapping : LegalModel.EnumerationMapping nvArt51p2bScope :=
  nvArt51p2bScope.mapSingle "水资源临界超载地区县级以上地方人民政府应当采取限制性措施，防止水资源超载。"

@[norm_projection] def nvArt51p2bProjection :
    LegalModel.EnumerationProjection nvArt51p2bScope :=
  nvArt51p2bMapping.statement .duty "水资源临界超载地区县级以上地方人民政府"
    (decode := nvArt51p2bMapping.decodeExact
      "采取限制性措施，防止水资源超载"
      "水资源临界超载地区县级以上地方人民政府应当采取限制性措施，防止水资源超载。")
    (prerequisites := ["水资源临界超载地区"])
    (territorialScope := some "水资源临界超载地区")

/-- 第51条第3款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt51p3aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt51p3aScope : LegalModel (List NvArt51p3aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 51) "3"
    "除生活用水等民生保障用水外，黄河流域水资源超载地区不得新增取水许可；").literalModel
    "对应第51条第3款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt51p3aMapping : LegalModel.EnumerationMapping nvArt51p3aScope :=
  nvArt51p3aScope.mapSingle "除生活用水等民生保障用水外，黄河流域水资源超载地区不得新增取水许可；"

@[norm_projection] def nvArt51p3aProjection :
    LegalModel.EnumerationProjection nvArt51p3aScope :=
  nvArt51p3aMapping.statement .prohibition "黄河流域水资源超载地区"
    (decode := nvArt51p3aMapping.decodeExact
      "不得新增取水许可"
      "除生活用水等民生保障用水外，黄河流域水资源超载地区不得新增取水许可；")
    (exceptions := ["生活用水等民生保障用水除外"])
    (territorialScope := some "黄河流域水资源超载地区")

/-- 第51条第3款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt51p3bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt51p3bScope : LegalModel (List NvArt51p3bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 51) "3"
    "水资源临界超载地区应当严格限制新增取水许可。").literalModel
    "对应第51条第3款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt51p3bMapping : LegalModel.EnumerationMapping nvArt51p3bScope :=
  nvArt51p3bScope.mapSingle "水资源临界超载地区应当严格限制新增取水许可。"

@[norm_projection] def nvArt51p3bProjection :
    LegalModel.EnumerationProjection nvArt51p3bScope :=
  nvArt51p3bMapping.statement .duty "水资源临界超载地区"
    (decode := nvArt51p3bMapping.decodeExact
      "严格限制新增取水许可"
      "水资源临界超载地区应当严格限制新增取水许可。")
    (territorialScope := some "黄河流域水资源临界超载地区")

/-- 第54条第1款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt54p1aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt54p1aScope : LegalModel (List NvArt54p1aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 54) "1"
    "列入高耗水产业准入负面清单和淘汰类高耗水产业目录的建设项目，取水申请不予批准。").literalModel
    "对应第54条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt54p1aMapping : LegalModel.EnumerationMapping nvArt54p1aScope :=
  nvArt54p1aScope.mapSingle "列入高耗水产业准入负面清单和淘汰类高耗水产业目录的建设项目，取水申请不予批准。"

@[norm_projection] def nvArt54p1aProjection :
    LegalModel.EnumerationProjection nvArt54p1aScope :=
  nvArt54p1aMapping.statement .prohibition "取水申请审批机关"
    (decode := nvArt54p1aMapping.decodeExact
      "对列入高耗水产业准入负面清单和淘汰类高耗水产业目录的建设项目，取水申请不予批准"
      "列入高耗水产业准入负面清单和淘汰类高耗水产业目录的建设项目，取水申请不予批准。")
    (prerequisites := ["建设项目列入高耗水产业准入负面清单和淘汰类高耗水产业目录"])
    (territorialScope := some "黄河流域")

/-- 第54条第1款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt54p1bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt54p1bScope : LegalModel (List NvArt54p1bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 54) "1"
    "高耗水产业准入负面清单和淘汰类高耗水产业目录由国务院发展改革部门会同国务院水行政主管部门制定并发布。").literalModel
    "对应第54条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt54p1bMapping : LegalModel.EnumerationMapping nvArt54p1bScope :=
  nvArt54p1bScope.mapSingle "高耗水产业准入负面清单和淘汰类高耗水产业目录由国务院发展改革部门会同国务院水行政主管部门制定并发布。"

@[norm_projection] def nvArt54p1bProjection :
    LegalModel.EnumerationProjection nvArt54p1bScope :=
  nvArt54p1bMapping.statement .authority "国务院发展改革部门会同国务院水行政主管部门"
    (decode := nvArt54p1bMapping.decodeExact
      "制定并发布高耗水产业准入负面清单和淘汰类高耗水产业目录"
      "高耗水产业准入负面清单和淘汰类高耗水产业目录由国务院发展改革部门会同国务院水行政主管部门制定并发布。")
    (territorialScope := some "全国")

/-- 第54条第2款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt54p2aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt54p2aScope : LegalModel (List NvArt54p2aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 54) "2"
    "严格限制从黄河流域向外流域扩大供水量，严格限制新增引黄灌溉用水量。").literalModel
    "对应第54条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt54p2aMapping : LegalModel.EnumerationMapping nvArt54p2aScope :=
  nvArt54p2aScope.mapSingle "严格限制从黄河流域向外流域扩大供水量，严格限制新增引黄灌溉用水量。"

@[norm_projection] def nvArt54p2aProjection :
    LegalModel.EnumerationProjection nvArt54p2aScope :=
  nvArt54p2aMapping.statement .prohibition "任何单位"
    (decode := nvArt54p2aMapping.decodeExact
      "严格限制从黄河流域向外流域扩大供水量，严格限制新增引黄灌溉用水量"
      "严格限制从黄河流域向外流域扩大供水量，严格限制新增引黄灌溉用水量。")
    (territorialScope := some "黄河流域")

/-- 第54条第2款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt54p2bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt54p2bScope : LegalModel (List NvArt54p2bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 54) "2"
    "因实施国家重大战略确需新增用水量的，应当严格进行水资源论证，并取得黄河流域管理机构批准的取水许可。").literalModel
    "对应第54条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt54p2bMapping : LegalModel.EnumerationMapping nvArt54p2bScope :=
  nvArt54p2bScope.mapSingle "因实施国家重大战略确需新增用水量的，应当严格进行水资源论证，并取得黄河流域管理机构批准的取水许可。"

@[norm_projection] def nvArt54p2bProjection :
    LegalModel.EnumerationProjection nvArt54p2bScope :=
  nvArt54p2bMapping.statement .procedure "因实施国家重大战略确需新增用水量的单位"
    (decode := nvArt54p2bMapping.decodeExact
      "应当严格进行水资源论证，并取得黄河流域管理机构批准的取水许可"
      "因实施国家重大战略确需新增用水量的，应当严格进行水资源论证，并取得黄河流域管理机构批准的取水许可。")
    (prerequisites := ["因实施国家重大战略确需新增用水量"])
    (territorialScope := some "黄河流域")

end CnLaw.Semantics.YellowRiver.WaterControl
