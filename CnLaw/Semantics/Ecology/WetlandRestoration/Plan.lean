import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国湿地保护法》重要湿地修复与红树林特别要求
2021-12-24 通过，2022-06-01 施行。https://www.forestry.gov.cn/c/www/gkbmgz/300024.jhtml

第14、34、40条分别查同一湿地的等级、列名义务和修复要求。
第42、43条沿同一修复项目查编制、报批、实施和完成后的义务。
湿地范围已依第2条核定。各项事实区分肯定、否定、待核，不推定审批效力。
-/

namespace CnLaw.Semantics.WetlandRestoration.Plan
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的真值表，供不同条件的证明复用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_source] def grading : LawSource.SourceText where
  provision := ⟨.registered "cn_07_020", "2022-06-01", 14, "1"⟩
  quotation := "国家对湿地实行分级管理，按照生态区位、面积以及维护生态功能、生物多样性的重要程度，将湿地分为重要湿地和一般湿地。重要湿地包括国家重要湿地和省级重要湿地，重要湿地以外的湿地为一般湿地。重要湿地依法划入生态保护红线。"

/-- 重要湿地的两种级别。未核定由各级事实状态表达。 -/
@[legal_model, legal_non_action] inductive Grade where
  | national | provincial
  deriving DecidableEq

@[legal_model] def grades : LegalModel (List Grade) :=
  ⟨{ source := grading
     methods := [.literal]
     conclusion := "国家重要湿地与省级重要湿地均属于重要湿地。"
     scopeNote := "一般湿地是重要湿地以外的湿地，不是另一个重要级别。" },
   [.national, .provincial]⟩

@[legal_model] def gradeTerms : LegalModel.EnumerationMapping grades where
  entries := [("国家重要湿地", [.national]), ("省级重要湿地", [.provincial])]

/-- 依次返回重要、一般两种属性。 -/
@[legal_model] def classification : LegalModel ((Grade → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := grading
     methods := [.literal]
     conclusion := "任一级成立即属重要湿地，两级均排除才能按剩余范围确认一般湿地。"
     scopeNote := "不以未查到名录代替否定认定，不判断红线范围。"
     externalFacts := ["分别核定国家、省级重要湿地身份。"] },
   fun g =>
     let important := (grades.expected.map g).foldr FactStatus.or .negated
     (important, important.not)⟩

theorem important_iff (g : Grade → FactStatus) :
    (classification.expected g).1 = .established ↔
      g .national = .established ∨ g .provincial = .established := by
  simp [classification, grades, either]

theorem general_iff (g : Grade → FactStatus) :
    (classification.expected g).2 = .established ↔
      g .national = .negated ∧ g .provincial = .negated := by
  change ((g .national).or ((g .provincial).or .negated)).not = _ ↔ _
  cases g .national <;> cases g .provincial <;> decide

/-- 第一个输出为应列重要湿地名录，第二个为应优先列国家重要湿地名录。 -/
@[legal_model] def listing : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_020", "2022-06-01", 34, "2"⟩,
        "红树林湿地应当列入重要湿地名录；符合国家重要湿地标准的，应当优先列入国家重要湿地名录。"⟩
     methods := [.literal]
     conclusion := "红树林湿地均应列入重要湿地名录，国家标准仅限定优先列入国家名录的义务。"
     scopeNote := "不认定列名程序已完成。"
     externalFacts := ["红树林湿地身份、是否符合国家重要湿地标准。"] },
   fun mangrove standard => (mangrove, mangrove.and standard)⟩

theorem national_priority_iff (m s : FactStatus) :
    (listing.expected m s).2 = .established ↔ m = .established ∧ s = .established :=
  FactStatus.and_eq_established_iff m s

@[legal_source] def mangroves : LawSource.SourceText where
  provision := ⟨.registered "cn_07_020", "2022-06-01", 40, "1"⟩
  quotation := "红树林湿地所在地县级以上地方人民政府应当对生态功能重要区域、海洋灾害风险等级较高地区、濒危物种保护区域或者造林条件较好地区的红树林湿地优先实施修复，对严重退化的红树林湿地进行抢救性修复，修复应当尽量采用本地树种。"

/-- 四类优先修复的区域条件，可同时成立。 -/
@[legal_model, legal_non_action] inductive Area where
  | ecological | marineRisk | endangered | planting
  deriving DecidableEq

@[legal_model] def areas : LegalModel (List Area) :=
  ⟨{ source := mangroves
     methods := [.literal]
     conclusion := "四类区位以或者相连，严重退化另触发抢救性修复。"
     scopeNote := "仅限本条红树林优先修复的区域条件。" },
   [.ecological, .marineRisk, .endangered, .planting]⟩

@[legal_model] def areaTerms : LegalModel.EnumerationMapping areas where
  entries := [("生态功能重要区域", [.ecological]), ("海洋灾害风险等级较高地区", [.marineRisk]),
              ("濒危物种保护区域", [.endangered]), ("造林条件较好地区", [.planting])]

/-- 所在地县级以上地方人民政府的优先修复、抢救性修复两项义务。 -/
@[legal_model] def restoration :
    LegalModel (FactStatus → (Area → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := mangroves
     methods := [.literal]
     conclusion := "任一区位足以触发优先修复，严重退化独立触发抢救性修复，两项可并存。"
     scopeNote := "仅核本条，不排除第37条等其他依据。尽量采用本地树种不作硬性比例。"
     externalFacts := ["红树林湿地身份、各区位和严重退化分别核定。"] },
   fun m a severe => (m.and ((areas.expected.map a).foldr FactStatus.or .negated), m.and severe)⟩

theorem priority_iff (m d : FactStatus) (a : Area → FactStatus) :
    (restoration.expected m a d).1 = .established ↔ m = .established ∧
      (a .ecological = .established ∨ a .marineRisk = .established ∨
       a .endangered = .established ∨ a .planting = .established) := by
  simp [restoration, areas, FactStatus.and_eq_established_iff, either]

theorem rescue_iff (m d : FactStatus) (a : Area → FactStatus) :
    (restoration.expected m a d).2 = .established ↔ m = .established ∧ d = .established :=
  FactStatus.and_eq_established_iff m d

theorem rescue_without_priority (a : Area → FactStatus) (h : ∀ z, a z = .negated) :
    restoration.expected .established a .established = (.negated, .established) := by
  simp [restoration, areas, h, FactStatus.or, FactStatus.and]

/-- 对拟修复的湿地，输出编制义务及确认未编制的情形。 -/
@[legal_model] def plan :
    LegalModel ((Grade → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_020", "2022-06-01", 42, "1"⟩,
        "修复重要湿地应当编制湿地修复方案。"⟩
     supporting := [⟨grading, .relatedProvision, "两级重要湿地均适用。"⟩]
     methods := [.literal, .systematic]
     conclusion := "修复对象的重要等级触发编制要求，缺少编制证据时不径认未编制。"
     scopeNote := "仅查本款，不从名录义务反推等级。"
     externalFacts := ["各级身份及方案是否已编制。"] },
   fun g drafted =>
     let duty := (classification.expected g).1
     (duty, duty.and drafted.not)⟩

theorem missing_plan_iff (g : Grade → FactStatus) (d : FactStatus) :
    (plan.expected g d).2 = .established ↔
      (g .national = .established ∨ g .provincial = .established) ∧ d = .negated := by
  simp only [plan, FactStatus.and_eq_established_iff, important_iff]
  cases d <;> simp [FactStatus.not]

theorem listing_does_not_settle_grade (s d : FactStatus) :
    (listing.expected .established s).1 = .established ∧
    (plan.expected (fun _ => .undetermined) d).1 = .undetermined := by
  exact ⟨rfl, rfl⟩

@[legal_source] def approval : LawSource.SourceText where
  provision := ⟨.registered "cn_07_020", "2022-06-01", 42, "2"⟩
  quotation := "重要湿地的修复方案应当报省级以上人民政府林业草原主管部门批准。林业草原主管部门在批准修复方案前，应当征求同级人民政府自然资源、水行政、住房城乡建设、生态环境、农业农村等有关部门的意见。"

/-- 同级政府内明列的业务领域，不表示某个具体机关的身份。 -/
@[legal_model, legal_non_action] inductive Sector where
  | resources | water | housing | environment | agriculture
  deriving DecidableEq

@[legal_model] def sectors : LegalModel (List Sector) :=
  ⟨{ source := approval
     methods := [.literal]
     conclusion := "逐项核对明列领域，等有关部门的其余范围另核。"
     scopeNote := "只列明示部分，同级机构设置与职责由外部核实。" },
   [.resources, .water, .housing, .environment, .agriculture]⟩

@[legal_model] def sectorTerms : LegalModel.EnumerationMapping sectors where
  entries := [("自然资源", [.resources]), ("水行政", [.water]), ("住房城乡建设", [.housing]),
              ("生态环境", [.environment]), ("农业农村", [.agriculture])]

/-- 已作批准的项目。序位从同一事件序列取得，相同代表确证同时。 -/
@[legal_model] def beforeApproval : LegalModel (FactStatus → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := approval
     methods := [.literal]
     conclusion := "批准前要求严格在先，向相应同级部门征求意见与该部门表示同意分开。"
     scopeNote := "核单个领域的征求行为。未征求即不满足，未核实先后不能推定同步。"
     assumptions := ["序位从零起，仅表达顺序。同日但无法分辨先后时保留空值。"]
     externalFacts := ["是否向同级对应部门征求、首次有效征求和批准的序位。"] },
   fun sought request decision => sought.and (match request, decision with
     | some r, some d => .ofBool (decide (r < d))
     | _, _ => .undetermined)⟩

theorem strictly_before (s : FactStatus) (r d : Nat) :
    beforeApproval.expected s (some r) (some d) = .established ↔
      s = .established ∧ r < d := by
  by_cases h : r < d <;> simp [beforeApproval, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

theorem adjacent_events (n : Nat) :
    beforeApproval.expected .established (some n) (some (n + 1)) = .established ∧
    beforeApproval.expected .established (some n) (some n) = .negated ∧
    beforeApproval.expected .established (some (n + 1)) (some n) = .negated := by
  have hn : ¬ n + 1 < n := by omega
  simp [hn, beforeApproval, FactStatus.ofBool, FactStatus.and]

theorem missing_order (s : FactStatus) (t : Option Nat) :
    beforeApproval.expected s none t = s.and .undetermined ∧
    beforeApproval.expected s t none = s.and .undetermined := by
  cases t <;> exact ⟨rfl, rfl⟩

/-- 重要湿地同一方案的一次报批及批准记录。 -/
@[legal_model] structure Review where
  submittedToCompetent : FactStatus
  approvedByCompetent : FactStatus
  decision : Option Nat
  sought : Sector → FactStatus
  request : Sector → Option Nat
  /-- 其他有关同级部门均已在批准前被征求。确认无其他部门时成立。 -/
  remaining : FactStatus

@[legal_model] def reviewSteps : LegalModel (Review → FactStatus) :=
  ⟨{ source := approval
     methods := [.literal]
     conclusion := "同时核向省级以上人民政府林业草原主管部门报批、该层级主管部门批准和批准前完整征求同级意见。"
     scopeNote := "仅核有批准记录的手续是否齐备，不由程序欠缺推断批准无效。"
     externalFacts := ["报批和批准主体、各同级部门征求记录及其余有关部门范围和征求情况。"] },
   fun x => FactStatus.all [x.submittedToCompetent, x.approvedByCompetent, x.remaining,
     FactStatus.all (sectors.expected.map fun z =>
       beforeApproval.expected (x.sought z) (x.request z) x.decision)]⟩

theorem review_iff (x : Review) :
    reviewSteps.expected x = .established ↔
      x.submittedToCompetent = .established ∧ x.approvedByCompetent = .established ∧
      x.remaining = .established ∧ ∀ z, beforeApproval.expected (x.sought z)
        (x.request z) x.decision = .established := by
  have mem (z : Sector) : z ∈ sectors.expected := by cases z <;> decide
  simp [reviewSteps, FactStatus.all_eq_established_iff, mem]

private theorem failed_sector (x : Review) (z : Sector)
    (h : beforeApproval.expected (x.sought z) (x.request z) x.decision = .negated) :
    reviewSteps.expected x = .negated := by
  have absorb (s : FactStatus) : s.and .negated = .negated := by cases s <;> rfl
  have left (s : FactStatus) : FactStatus.negated.and s = .negated := rfl
  cases z <;> simp only [reviewSteps, sectors, List.map, FactStatus.all, h,
    left, absorb]

theorem omitted_sector (x : Review) (z : Sector) (h : x.sought z = .negated) :
    reviewSteps.expected x = .negated := by
  apply failed_sector x z
  rw [h]
  rfl

/-- 任一明列领域首次有效征求发生在批准当时或之后，其他手续不能弥补该先后条件。 -/
theorem late_consultation (x : Review) (z : Sector) (r d : Nat)
    (hr : x.request z = some r) (hd : x.decision = some d) (late : d ≤ r) :
    reviewSteps.expected x = .negated := by
  apply failed_sector x z
  rw [hr, hd]
  cases x.sought z <;> simp [beforeApproval, Nat.not_lt.mpr late, FactStatus.ofBool, FactStatus.and]

/-- 重要湿地实际修复时，查所依据方案已获批准且施工内容符合该方案。 -/
@[legal_model] def followsPlan : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_020", "2022-06-01", 43, "1"⟩,
        "修复重要湿地应当按照经批准的湿地修复方案进行修复。"⟩
     supporting := [⟨approval, .relatedProvision, "报批去向和征求程序另查，批准状态独立取证。"⟩]
     methods := [.literal, .systematic]
     conclusion := "仅有内容一致或仅有批准均不足以认定按经批准方案修复。"
     scopeNote := "不以报批代替已获批准，不裁断批准效力。"
     externalFacts := ["实施时所依据方案的批准状态、实际修复是否符合该方案。"] },
   FactStatus.and⟩

theorem implementation_iff (approved conforms : FactStatus) :
    followsPlan.expected approved conforms = .established ↔
      approved = .established ∧ conforms = .established :=
  FactStatus.and_eq_established_iff approved conforms

/-- 同一重要湿地修复完成后，分别查验收公开、后期管理监测和评估义务触发。 -/
@[legal_model] def aftercare :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_020", "2022-06-01", 43, "2"⟩,
        "重要湿地修复完成后，应当经省级以上人民政府林业草原主管部门验收合格，依法公开修复情况。省级以上人民政府林业草原主管部门应当加强修复湿地后期管理和动态监测，并根据需要开展修复效果后期评估。"⟩
     methods := [.literal]
     conclusion := "完成后验收合格与依法公开均须满足，管理与动态监测并行，仅后期评估取决于需要。"
     scopeNote := "输出为完成且验收公开齐备、完成且管理监测齐备、应开展后期评估。不设公开与验收间的额外顺序。"
     externalFacts := ["完成、由省级以上人民政府林业草原主管部门验收、合格、依法公开、该主管部门加强管理和动态监测、评估需要。"] },
   fun done competent passed published managed monitored need =>
     (FactStatus.all [done, competent, passed, published],
      FactStatus.all [done, managed, monitored], done.and need)⟩

theorem acceptance_iff (d c p u m t n : FactStatus) :
    (aftercare.expected d c p u m t n).1 = .established ↔
      d = .established ∧ c = .established ∧ p = .established ∧ u = .established := by
  simp [aftercare, FactStatus.all_eq_established_iff]

theorem oversight_and_need (c p u m t n : FactStatus) :
    ((aftercare.expected .established c p u m t n).2.1 = .established ↔
      m = .established ∧ t = .established) ∧
    (aftercare.expected .established c p u m t n).2.2 = n := by
  simp [aftercare, FactStatus.all_eq_established_iff, FactStatus.established_and]

theorem evaluation_iff (d c p u m t n : FactStatus) :
    (aftercare.expected d c p u m t n).2.2 = .established ↔
      d = .established ∧ n = .established :=
  FactStatus.and_eq_established_iff d n

-- 对照分片登记，防止相邻条款误引。顺序为分级、列名、修复、编制、审批、实施、后期。
example :
    [classification.reading.source, listing.reading.source, restoration.reading.source,
     plan.reading.source, reviewSteps.reading.source, followsPlan.reading.source,
     aftercare.reading.source].map (fun src => (src.provision.article, src.provision.paragraph)) =
    [(14, "1"), (34, "2"), (40, "1"), (42, "1"), (42, "2"), (43, "1"), (43, "2")] := by
  decide

example : restoration.expected .established
    (fun z => if z = .marineRisk then .established else .undetermined) .established =
    (.established, .established) := by decide

example : plan.expected (fun z => if z = .provincial then .established else .undetermined)
    .undetermined = (.established, .undetermined) := by decide

example : reviewSteps.expected
    ⟨.established, .established, some 1, fun _ => .established, fun _ => some 0,
     .undetermined⟩ = .undetermined := by decide

end CnLaw.Semantics.WetlandRestoration.Plan
