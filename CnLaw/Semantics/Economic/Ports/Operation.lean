import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国港口法》经营许可、理货兼营与违法经营责任
2003年6月28日通过，2004年1月1日起施行。采用2018年12月29日第三次修正、当日生效文本。
商务部 https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=66097

第22条第1、3款与第25条第2、3款区分经营许可、理货备案及禁止兼营；
第49条接续判断停业、没收与通常罚款。每次核对同一经营人、同一组业务。
事实未明保留待定，金额为分。不处理特别港口管理、处罚竞合、减免或违法所得认定。
-/
namespace CnLaw.Semantics.Ports.Operation
open CnLaw CnLaw.Organization

@[legal_source] def permitText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_034", "2018-12-29", 22, "1"⟩
  quotation := "从事港口经营，应当向港口行政管理部门书面申请取得港口经营许可，并依法办理工商登记。"

@[legal_source] def scopeText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_034", "2018-12-29", 22, "3"⟩
  quotation := "港口经营包括码头和其他港口设施的经营，港口旅客运输服务经营，在港区内从事货物的装卸、驳运、仓储的经营和港口拖轮经营等。"

/-- 许可和兼营限制所指的业务类别。同一经营人可以涉及多类。 -/
@[legal_model, legal_non_action] inductive Business where
  | facilities | passengers | handling | lighterage | storage | towage
  deriving DecidableEq

@[legal_model] def listedBusinesses : LegalModel (List Business) :=
  ⟨{ source := scopeText, methods := [.literal]
     conclusion := "设施、客运、港区内三类货物经营及拖轮为明列业务。"
     scopeNote := "码头与其他港口设施合为一类。“等”所及的未列业务另行核定。" },
   [.facilities, .passengers, .handling, .lighterage, .storage, .towage]⟩

@[legal_model] def listedBusinessesMapping : LegalModel.EnumerationMapping listedBusinesses where
  entries := [
      ("码头和其他港口设施的经营", [.facilities]),
      ("港口旅客运输服务经营", [.passengers]),
      ("装卸", [.handling]),
      ("驳运", [.lighterage]),
      ("仓储", [.storage]),
      ("港口拖轮经营", [.towage])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 只取分别采集的港区货物经营事实。其余业务由许可判断的合并输入承接。 -/
@[legal_model] def cargoFacts (businesses : List Business) (h s l : FactStatus) :
    List FactStatus :=
  businesses.filterMap fun
    | .handling => some h
    | .storage => some s
    | .lighterage => some l
    | .facilities | .passengers | .towage => none

/-- 港区内货物装卸、仓储、驳运及其余需许可的港口经营。各业务可并存。 -/
@[legal_model] def permitDue (handling storage lighterage other : FactStatus) : FactStatus :=
  (cargoFacts listedBusinesses.expected handling storage lighterage).foldr FactStatus.or other

@[legal_model] def permitModel : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := permitText, methods := [.literal, .systematic]
     supporting := [⟨scopeText, .relatedProvision, "第三款列举第一款的经营范围。"⟩]
     conclusion := "任一所列经营业务即可触发向港口行政管理部门书面申请取得许可的要求。"
     scopeNote := "限经营许可，未判断工商登记或许可是否应获批准。"
     assumptions := ["前三项均指港区内的货物经营，其他项保留等字的开放范围。"]
     externalFacts := ["业务地点和性质，其他项含设施、客运、拖轮及经另行核定纳入许可范围的其他业务。"] },
   permitDue⟩

theorem permitDue_iff (h s l o : FactStatus) :
    permitDue h s l o = .established ↔
      h = .established ∨ s = .established ∨ l = .established ∨ o = .established := by
  cases h <;> cases s <;> cases l <;> cases o <;> decide

@[legal_source] def filingText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_034", "2018-12-29", 25, "2"⟩
  quotation := "经营港口理货业务，应当按照规定报港口行政管理部门备案。"

@[legal_source] def concurrentText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_034", "2018-12-29", 25, "3"⟩
  quotation := "港口理货业务经营人应当公正、准确地办理理货业务；不得兼营本法第二十二条第三款规定的货物装卸经营业务和仓储经营业务。"

@[legal_model] def prohibitedBusinesses : LegalModel (List Business) :=
  ⟨{ source := concurrentText, methods := [.literal]
     conclusion := "禁止兼营的业务类别为货物装卸和仓储。"
     scopeNote := "仅列本款转引的两类业务，不由许可范围推及驳运。" },
   [.handling, .storage]⟩

@[legal_model] def prohibitedBusinessesMapping : LegalModel.EnumerationMapping prohibitedBusinesses where
  entries := [
      ("货物装卸经营业务", [.handling]),
      ("仓储经营业务", [.storage])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 理货经营人的备案义务违反与禁止兼营违反分别判断。 -/
@[legal_model] def tallyBreaches (tally filed handling storage : FactStatus) :
    FactStatus × FactStatus :=
  let facts := cargoFacts prohibitedBusinesses.expected handling storage .undetermined
  (tally.and filed.not, tally.and (facts.foldr FactStatus.or .negated))

@[legal_source] def sanctionText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_034", "2018-12-29", 49, "1"⟩
  quotation := "未依法取得港口经营许可证从事港口经营，或者港口理货业务经营人兼营货物装卸经营业务、仓储经营业务的，由港口行政管理部门责令停止违法经营，没收违法所得；违法所得十万元以上的，并处违法所得二倍以上五倍以下罚款；违法所得不足十万元的，处五万元以上二十万元以下罚款。"

@[legal_model] def tallyModel : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := concurrentText, methods := [.literal, .systematic]
     supporting := [⟨filingText, .relatedProvision, "第二款另设备案义务。"⟩,
       ⟨scopeText, .relatedProvision, "按明文转引限定港区内的货物经营。"⟩,
       ⟨sanctionText, .relatedProvision, "罚则以顿号并列两类兼营业务。"⟩]
     conclusion := "和连接两个禁止对象，兼营其中任一即触发；按规定备案不能解除禁令。"
     scopeNote := "不评价公正准确义务，驳运本身不列入这两项。"
     externalFacts := ["是否经营理货、是否按规定向港口行政管理部门备案、装卸及仓储经营事实。"] },
   tallyBreaches⟩

theorem filing_iff (t f h s : FactStatus) :
    (tallyBreaches t f h s).1 = .established ↔ t = .established ∧ f = .negated := by
  simp only [tallyBreaches, FactStatus.and_eq_established_iff]
  cases f <;> simp [FactStatus.not]

theorem concurrent_iff (t f h s : FactStatus) :
    (tallyBreaches t f h s).2 = .established ↔
      t = .established ∧ (h = .established ∨ s = .established) := by
  simp only [tallyBreaches, FactStatus.and_eq_established_iff]
  cases h <;> cases s <;> simp [cargoFacts, prohibitedBusinesses, FactStatus.or]

/-- 第49条的两种触发条件，允许同时成立。 -/
@[legal_model, legal_non_action] inductive Ground where
  | unlicensed | concurrent
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := sanctionText, methods := [.literal]
     conclusion := "“或者”连接无证经营与理货违法兼营两个独立条件。"
     scopeNote := "仅指本条共同法律效果的触发条件。" },
   [.unlicensed, .concurrent]⟩

@[legal_model] def groundsMapping : LegalModel.EnumerationMapping grounds where
  entries := [
      ("未依法取得港口经营许可证从事港口经营", [.unlicensed]),
      ("港口理货业务经营人兼营货物装卸经营业务、仓储经营业务", [.concurrent])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 港口行政管理部门责令停止违法经营、没收违法所得的共同触发状态。
licensed 指已依法取得覆盖所查经营的许可证。 -/
@[legal_model] def stopAndConfiscate
    (h s l o licensed tally filed : FactStatus) : FactStatus :=
  let facts := grounds.expected.map fun
    | .unlicensed => (permitDue h s l o).and licensed.not
    | .concurrent => (tallyBreaches tally filed h s).2
  facts.foldr FactStatus.or .negated

@[legal_model] def enforcementModel : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := sanctionText, methods := [.literal, .systematic]
     supporting := [⟨permitText, .relatedProvision, "第一路径要求从事须许可的经营。"⟩,
       ⟨concurrentText, .relatedProvision, "第二路径限理货经营人的禁止兼营。"⟩]
     conclusion := "未依法持证经营或理货违法兼营均触发停止违法经营和没收，单纯漏备案不触发本条。"
     scopeNote := "两路径重合只判触发，不计算处罚次数或推断对其他业务的停业要求。"
     externalFacts := ["四类业务、许可证覆盖、理货及备案事实均按前述口径核定。"] },
   stopAndConfiscate⟩

theorem enforcement_iff (h s l o p t f : FactStatus) :
    stopAndConfiscate h s l o p t f = .established ↔
      ((h = .established ∨ s = .established ∨ l = .established ∨ o = .established) ∧
        p = .negated) ∨ (t = .established ∧ (h = .established ∨ s = .established)) := by
  have orYes (a b : FactStatus) :
      a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  have hn : p.not = .established ↔ p = .negated := by cases p <;> decide
  simp only [stopAndConfiscate, grounds, List.map, List.foldr, orYes,
    FactStatus.and_eq_established_iff, permitDue_iff, hn, concurrent_iff, reduceCtorEq, or_false]

-- 理货漏备案、持证兼营单项、仅驳运及证照缺证。
example :
    tallyBreaches .established .negated .negated .negated = (.established, .negated) ∧
    stopAndConfiscate .negated .negated .negated .negated .negated .established .negated = .negated ∧
    stopAndConfiscate .established .negated .negated .negated .established .established .established = .established ∧
    stopAndConfiscate .negated .established .negated .negated .established .established .established = .established ∧
    stopAndConfiscate .negated .negated .established .negated .established .established .negated = .negated ∧
    stopAndConfiscate .negated .negated .established .negated .negated .negated .undetermined = .established ∧
    stopAndConfiscate .negated .negated .established .negated .undetermined .negated .negated = .undetermined := by
  decide

/-- 已知违法所得（分）对应的罚款闭区间。倍数档保留分位。 -/
@[legal_model] def fineBand (gain : Nat) : Nat × Nat :=
  if gain < 10000000 then (5000000, 20000000) else (2 * gain, 5 * gain)

/-- 给定前述触发状态，核对拟处罚款（分）。未查清所得与核定为零分开。 -/
@[legal_model] def fineFits (trigger : FactStatus) (gain : Option Nat) (proposal : Nat) :
    FactStatus :=
  trigger.and (match gain with
    | none => .undetermined
    | some g => FactStatus.ofBool (decide ((fineBand g).1 ≤ proposal ∧ proposal ≤ (fineBand g).2)))

@[legal_model] def fineModel : LegalModel (FactStatus → Option Nat → Nat → FactStatus) :=
  ⟨{ source := sanctionText, methods := [.literal]
     conclusion := "不足十万元用固定档，十万元整起用所得二至五倍。两档均须处罚款，端点计入。"
     scopeNote := "以停止违法经营与没收的共同触发状态为输入。否定只表示不符合本条通常罚款方案。"
     assumptions := ["金额为非负整数分，核定为零按不足十万元计算。"]
     externalFacts := ["违法行为触发状态、核定违法所得和拟处罚款。"] }, fineFits⟩

theorem fineFits_iff (t : FactStatus) (g n : Nat) :
    fineFits t (some g) n = .established ↔ t = .established ∧
      ((g < 10000000 ∧ 5000000 ≤ n ∧ n ≤ 20000000) ∨
       (10000000 ≤ g ∧ 2 * g ≤ n ∧ n ≤ 5 * g)) := by
  have hb (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp only [fineFits, FactStatus.and_eq_established_iff, hb, fineBand]
  split <;> simp <;> omega

theorem missing_gain (t : FactStatus) (n : Nat) :
    fineFits t none n = if t = .negated then .negated else .undetermined := by
  cases t <;> rfl

/-- 固定档与共享核对器一致，零分不能表示免罚。 -/
theorem fixed_equivalence (g n : Nat) (low : g < 10000000) :
    fineFits .established (some g) n = .established ↔
      FixedFine.accepts (.band false 50000 200000) n = true := by
  rw [fineFits_iff, FixedFine.accepts_band]
  simp [low] <;> omega

/-- 两档均非空，所得增加不会降低任一法定端点。 -/
theorem band_order (g k : Nat) (le : g ≤ k) :
    0 < (fineBand g).1 ∧ (fineBand g).1 ≤ (fineBand g).2 ∧
    (fineBand g).1 ≤ (fineBand k).1 ∧ (fineBand g).2 ≤ (fineBand k).2 := by
  unfold fineBand
  split <;> split <;> simp <;> omega

/-- 跨档可共用的罚款仅为二十万元，且高档所得须恰为十万元。 -/
theorem cross_band_iff (g k n : Nat) (low : g < 10000000) (high : 10000000 ≤ k) :
    (fineFits .established (some g) n = .established ∧
     fineFits .established (some k) n = .established) ↔
    k = 10000000 ∧ n = 20000000 := by
  rw [fineFits_iff, fineFits_iff]
  simp only [true_and] <;> omega

-- 所得跨过一分时，罚款下限跳升十五万元，上限跳升三十万元。
example :
    fineBand 9999999 = (5000000, 20000000) ∧
    fineBand 10000000 = (20000000, 50000000) ∧
    fineBand 10000001 = (20000002, 50000005) := by decide

example :
    fineFits .established (some 0) 5000000 = .established ∧
    fineFits .established (some 1) 4999999 = .negated ∧
    fineFits .established (some 9999999) 20000001 = .negated ∧
    fineFits .established (some 10000000) 19999999 = .negated ∧
    fineFits .established (some 10000000) 50000000 = .established ∧
    fineFits .established (some 10000001) 50000006 = .negated ∧
    fineFits .undetermined (some 1) 5000000 = .undetermined ∧
    fineFits .negated (some 1) 5000000 = .negated := by decide


/-! ## 补齐第22条第2款、第25条第1款实体规则及第22、25、49条 NormVerify 逐条对照投影 -/

/-- 第22条第2款：港口行政管理部门实施港口经营许可须同时遵循公开、公正、公平三项原则。 -/
@[legal_model] def permitPrinciples : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 22 "2"
        "港口行政管理部门实施港口经营许可，应当遵循公开、公正、公平的原则。"
     methods := [.literal]
     conclusion := "港口行政管理部门实施经营许可须同时符合公开、公正、公平三项原则。"
     scopeNote := "仅核实施许可时的法定三原则，不替代实体准入条件。"
     externalFacts := ["许可程序是否公开、审查是否公正、对待申请人是否公平。"] },
   fun openProc impartial fair => openProc.and (impartial.and fair)⟩

theorem permitPrinciples_iff (o i f : FactStatus) :
    permitPrinciples.expected o i f = .established ↔
      o = .established ∧ i = .established ∧ f = .established := by
  simp only [permitPrinciples, FactStatus.and_eq_established_iff]

/-- 第25条第1款：国务院交通主管部门应当制定港口理货服务标准和规范。 -/
@[legal_model] def tallyStandardAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 25 "1"
        "国务院交通主管部门应当制定港口理货服务标准和规范。"
     methods := [.literal]
     conclusion := "制定港口理货服务标准和规范属于国务院交通主管部门的法定职责。"
     scopeNote := "仅核制定主体与规范对象归属，不判断具体技术标准内容。"
     externalFacts := ["主体是否为国务院交通主管部门、制定对象是否为港口理货服务标准和规范。"] },
   fun ministryOfTransport coversTallyStandards => ministryOfTransport.and coversTallyStandards⟩

theorem tallyStandardAuthority_iff (m c : FactStatus) :
    tallyStandardAuthority.expected m c = .established ↔ m = .established ∧ c = .established :=
  FactStatus.and_eq_established_iff m c

/-- 港口法第22、25、49条逐句规范条目分类。 -/
@[legal_model, legal_non_action] inductive PortOperationClause where
  | art22PermitApplication
  | art22LicensingPrinciples
  | art25StandardDuty
  | art25TallyFilingDuty
  | art22BusinessScope
  | art25TallyFairAccurateDuty
  | art25TallyBan
  | art49IllegalOpPenalty
  deriving DecidableEq, Repr

@[legal_model] def art22p1Clause : LegalModel (List PortOperationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 22 "1"
      "从事港口经营，应当向港口行政管理部门书面申请取得港口经营许可，并依法办理工商登记。")
    "第22条第1款：从事港口经营须书面申请取得许可并依法办理工商登记。"
    "对照第22条第1款全文，实体判断见 permitModel。"
    [.art22PermitApplication]

@[legal_model] def art22p1Mapping : LegalModel.EnumerationMapping art22p1Clause :=
  art22p1Clause.mapSingleExplicit "从事港口经营，应当向港口行政管理部门书面申请取得港口经营许可，并依法办理工商登记" [.art22PermitApplication]

@[norm_projection] def art22p1Projection : LegalModel.EnumerationProjection art22p1Clause :=
  art22p1Mapping.statement .duty "从事港口经营的单位或个人"
    (decode := art22p1Mapping.decodeWrapped "从事港口经营，应当")
    (prerequisites := ["从事港口经营"])

@[legal_model] def art22p2Clause : LegalModel (List PortOperationClause) :=
  permitPrinciples.withExpected [.art22LicensingPrinciples]
    (conclusion := "第22条第2款：港口行政管理部门实施港口经营许可应当遵循公开、公正、公平原则。")
    (scopeNote := "对照第22条第2款全文，实体判断见 permitPrinciples。")

@[legal_model] def art22p2Mapping : LegalModel.EnumerationMapping art22p2Clause :=
  art22p2Clause.mapSingleExplicit "港口行政管理部门实施港口经营许可，应当遵循公开、公正、公平的原则" [.art22LicensingPrinciples]

@[norm_projection] def art22p2Projection : LegalModel.EnumerationProjection art22p2Clause :=
  art22p2Mapping.statement .duty "港口行政管理部门"
    (decode := art22p2Mapping.decodeExact
      "实施港口经营许可应当遵循公开、公正、公平的原则"
      "港口行政管理部门实施港口经营许可，应当遵循公开、公正、公平的原则")

@[legal_model] def art22p3Clause : LegalModel (List PortOperationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 22 "3"
      "港口经营包括码头和其他港口设施的经营，港口旅客运输服务经营，在港区内从事货物的装卸、驳运、仓储的经营和港口拖轮经营等。")
    "第22条第3款：明列六类港口经营业务及“等”开放范围。"
    "复用 Business 业务类别集合，与 listedBusinesses 一致。"
    [.art22BusinessScope]

@[legal_model] def art22p3Mapping : LegalModel.EnumerationMapping art22p3Clause :=
  art22p3Clause.mapSingleExplicit "港口经营包括码头和其他港口设施的经营，港口旅客运输服务经营，在港区内从事货物的装卸、驳运、仓储的经营和港口拖轮经营等" [.art22BusinessScope]

@[norm_projection] def art22p3Projection : LegalModel.EnumerationProjection art22p3Clause :=
  art22p3Mapping.statement .composition "港口经营"
    (decode := art22p3Mapping.decodeWrapped "港口经营")

@[legal_model] def art25p1Clause : LegalModel (List PortOperationClause) :=
  tallyStandardAuthority.withExpected [.art25StandardDuty]
    (conclusion := "第25条第1款：国务院交通主管部门应当制定港口理货服务标准和规范。")
    (scopeNote := "对照第25条第1款全文，实体判断见 tallyStandardAuthority。")

@[legal_model] def art25p1Mapping : LegalModel.EnumerationMapping art25p1Clause :=
  art25p1Clause.mapSingleExplicit "国务院交通主管部门应当制定港口理货服务标准和规范" [.art25StandardDuty]

@[norm_projection] def art25p1Projection : LegalModel.EnumerationProjection art25p1Clause :=
  art25p1Mapping.statement .duty "国务院交通主管部门"
    (decode := art25p1Mapping.decodeWrapped "国务院交通主管部门应当")

@[legal_model] def art25p2Clause : LegalModel (List PortOperationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 25 "2"
      "经营港口理货业务，应当按照规定报港口行政管理部门备案。")
    "第25条第2款：经营港口理货业务应当按规定报港口行政管理部门备案。"
    "对照第25条第2款全文，实体判断见 tallyModel。"
    [.art25TallyFilingDuty]

@[legal_model] def art25p2Mapping : LegalModel.EnumerationMapping art25p2Clause :=
  art25p2Clause.mapSingleExplicit "经营港口理货业务，应当按照规定报港口行政管理部门备案" [.art25TallyFilingDuty]

@[norm_projection] def art25p2Projection : LegalModel.EnumerationProjection art25p2Clause :=
  art25p2Mapping.statement .duty "经营港口理货业务者"
    (decode := art25p2Mapping.decodeWrapped "经营港口理货业务，应当")
    (prerequisites := ["经营港口理货业务"])

@[legal_model] def art25p3DutyClause : LegalModel (List PortOperationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 25 "3"
      "港口理货业务经营人应当公正、准确地办理理货业务；")
    "第25条第3款前句：港口理货业务经营人应当公正、准确地办理理货业务。"
    "对照第25条第3款前句执业原则。"
    [.art25TallyFairAccurateDuty]

@[legal_model] def art25p3DutyMapping : LegalModel.EnumerationMapping art25p3DutyClause :=
  art25p3DutyClause.mapSingleExplicit "港口理货业务经营人应当公正、准确地办理理货业务" [.art25TallyFairAccurateDuty]

@[norm_projection] def art25p3DutyProjection : LegalModel.EnumerationProjection art25p3DutyClause :=
  art25p3DutyMapping.statement .duty "港口理货业务经营人"
    (decode := art25p3DutyMapping.decodeWrapped "港口理货业务经营人应当")

@[legal_model] def art25p3BanClause : LegalModel (List PortOperationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 25 "3"
      "不得兼营本法第二十二条第三款规定的货物装卸经营业务和仓储经营业务。")
    "第25条第3款后句：港口理货业务经营人不得兼营货物装卸和仓储经营业务。"
    "直接复用 prohibitedBusinesses 两类禁营业务集合。"
    [.art25TallyBan]

@[legal_model] def art25p3BanMapping : LegalModel.EnumerationMapping art25p3BanClause :=
  art25p3BanClause.mapSingleExplicit "不得兼营本法第二十二条第三款规定的货物装卸经营业务和仓储经营业务" [.art25TallyBan]

@[norm_projection] def art25p3BanProjection : LegalModel.EnumerationProjection art25p3BanClause :=
  art25p3BanMapping.statement .prohibition "港口理货业务经营人"
    (decode := art25p3BanMapping.decodeWrapped "不得")

@[legal_model] def art49Clause : LegalModel (List PortOperationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 49 "1"
      "未依法取得港口经营许可证从事港口经营，或者港口理货业务经营人兼营货物装卸经营业务、仓储经营业务的，由港口行政管理部门责令停止违法经营，没收违法所得；违法所得十万元以上的，并处违法所得二倍以上五倍以下罚款；违法所得不足十万元的，处五万元以上二十万元以下罚款。")
    "第49条：无证经营或理货违法兼营的，责令停业、没收违法所得并按违法所得分档处以罚款。"
    "直接复用 Ground 两种触发条件集合，具体分档罚款计算见 fineModel。"
    [.art49IllegalOpPenalty]

@[legal_model] def art49Mapping : LegalModel.EnumerationMapping art49Clause :=
  art49Clause.mapSingleExplicit
    "未依法取得港口经营许可证从事港口经营，或者港口理货业务经营人兼营货物装卸经营业务、仓储经营业务的，由港口行政管理部门责令停止违法经营，没收违法所得；违法所得十万元以上的，并处违法所得二倍以上五倍以下罚款；违法所得不足十万元的，处五万元以上二十万元以下罚款"
    [.art49IllegalOpPenalty]

@[norm_projection] def art49Projection : LegalModel.EnumerationProjection art49Clause :=
  art49Mapping.statement .penalty "港口行政管理部门"
    (decode := art49Mapping.decodeExact
      "责令停止违法经营，没收违法所得；并处罚款"
      "未依法取得港口经营许可证从事港口经营，或者港口理货业务经营人兼营货物装卸经营业务、仓储经营业务的，由港口行政管理部门责令停止违法经营，没收违法所得；违法所得十万元以上的，并处违法所得二倍以上五倍以下罚款；违法所得不足十万元的，处五万元以上二十万元以下罚款")
    (prerequisites := ["未依法取得港口经营许可证从事港口经营，或者港口理货业务经营人兼营货物装卸经营业务、仓储经营业务"])
    (quantityConstraint := some "违法所得十万元以上的，并处违法所得二倍以上五倍以下罚款；违法所得不足十万元的，处五万元以上二十万元以下罚款")

end CnLaw.Semantics.Ports.Operation
