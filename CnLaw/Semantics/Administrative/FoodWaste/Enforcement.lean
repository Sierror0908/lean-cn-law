import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国反食品浪费法》食堂措施与生产经营中的严重浪费

2021-04-29 通过、公布并施行（第32条）。先查第8条第1、3款的部分义务和
第29条的处理，再查第28条第3款的改正与罚款。每次查询针对一个主体、一项行为
和一个拟执法部门。事实未查明用 undetermined，未触发某一款不排除其他依据。
仅核对本法列明的通常后果，不处理处罚竞合、减免或程序合法性。
-/

namespace CnLaw.Semantics.FoodWaste
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

@[legal_source] def art8p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_074", "2021-04-29", ⟨8, 0⟩, "1"⟩
  quotation := "设有食堂的单位应当建立健全食堂用餐管理制度，制定、实施防止食品浪费措施，加强宣传教育，增强反食品浪费意识。"

/-- 仅查单位是否违反措施义务。制定与实施分别取证，允许仅有其一。 -/
@[legal_model] def measuresBreach (hasCanteen adopted implemented : FactStatus) : FactStatus :=
  hasCanteen.and (adopted.and implemented).not

@[legal_model] def measures : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art8p1
     methods := [.literal]
     conclusion := "制定、实施并列要求，两者均做到才履行这一部分义务。"
     scopeNote := "限设有食堂的单位，不以措施履行推定管理制度或宣传教育达标。"
     externalFacts := ["单位是否设有食堂，措施是否制定、是否实际实施。"] },
   measuresBreach⟩

/-- 一项确定欠缺就足够，即使另一项尚未查清。 -/
theorem measures_breach_iff (u a i : FactStatus) :
    measuresBreach u a i = .established ↔
      u = .established ∧ (a = .negated ∨ i = .negated) := by
  rw [measuresBreach, FactStatus.and_eq_established_iff]
  cases a <;> cases i <;> simp [FactStatus.and, FactStatus.not]

@[legal_source] def art8p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_074", "2021-04-29", ⟨8, 0⟩, "3"⟩
  quotation := "单位食堂应当改进供餐方式，在醒目位置张贴或者摆放反食品浪费标识，引导用餐人员适量点餐、取餐；对有浪费行为的，应当及时予以提醒、纠正。"

/-- 两个分量依次为标识义务违反、针对浪费行为的及时提醒和纠正义务违反。
张贴、摆放各自包含醒目位置要求；提醒与纠正各自包含及时性。 -/
@[legal_model] def canteenBreaches
    (unitCanteen posted displayed wasting reminded corrected : FactStatus) : FactStatus × FactStatus :=
  (unitCanteen.and (posted.or displayed).not,
   unitCanteen.and (wasting.and (reminded.and corrected).not))

@[legal_model] def canteen : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art8p3
     methods := [.literal]
     conclusion := "标识两种方式择一即可；针对浪费行为的提醒和纠正则并列要求。"
     scopeNote := "限单位食堂的标识与现场干预，不评价改进供餐或一般引导。"
     externalFacts := ["食堂属性、标识位置和方式、浪费行为、提醒与纠正是否及时。"] },
   canteenBreaches⟩

/-- 标识缺失与现场干预各有独立条件，不以已经发生浪费作为标识义务前提。 -/
theorem canteen_breaches_iff (c p d w r k : FactStatus) :
    ((canteenBreaches c p d w r k).1 = .established ↔
      c = .established ∧ p = .negated ∧ d = .negated) ∧
    ((canteenBreaches c p d w r k).2 = .established ↔
      c = .established ∧ w = .established ∧ (r = .negated ∨ k = .negated)) := by
  constructor
  · simp only [canteenBreaches, FactStatus.and_eq_established_iff]
    cases p <;> cases d <;> simp [FactStatus.or, FactStatus.not]
  · simp only [canteenBreaches, FactStatus.and_eq_established_iff]
    cases r <;> cases k <;> simp [FactStatus.and, FactStatus.not]

/-- 仅醒目摆放已满足标识要求；发生浪费后只提醒而未纠正，仍违反现场干预义务。 -/
example :
    canteenBreaches .established .negated .established .established .established .negated =
      (.negated, .established) ∧
    canteenBreaches .established .negated .negated .negated .undetermined .undetermined =
      (.established, .negated) := by decide

@[legal_source] def art29 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_074", "2021-04-29", ⟨29, 0⟩, "1"⟩
  quotation := "违反本法规定，设有食堂的单位未制定或者未实施防止食品浪费措施的，由县级以上地方人民政府指定的部门责令改正，给予警告。"

/-- 拟执法部门是否应责令改正并给予警告。指定须来自县级以上地方人民政府。 -/
@[legal_model] def orderAndWarn (hasCanteen adopted implemented designated : FactStatus) : FactStatus :=
  (measuresBreach hasCanteen adopted implemented).and designated

@[legal_model] def warning : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art29
     methods := [.literal, .systematic]
     supporting := [⟨art8p1, .relatedProvision, "同版第8条第1款规定单位的两项措施义务。"⟩]
     conclusion := "未制定或者未实施均触发指定部门的改正命令与警告，无须先有拒不改正。"
     scopeNote := "只查第29条，不从现场单项失误自动推定单位未实施措施。"
     externalFacts := ["单位与措施事实，拟执法部门是否取得本条所指指定。"] },
   orderAndWarn⟩

/-- 第29条的主体、行为和执法机关条件缺一不可。 -/
theorem warning_iff (u a i d : FactStatus) :
    orderAndWarn u a i d = .established ↔
      (u = .established ∧ (a = .negated ∨ i = .negated)) ∧ d = .established := by
  rw [orderAndWarn, FactStatus.and_eq_established_iff, measures_breach_iff]

/-- 已制定但实施待查时保留未定；已确认未实施时制定情况不改变结论。 -/
theorem implementation_boundary (a : FactStatus) :
    orderAndWarn .established .established .undetermined .established = .undetermined ∧
    orderAndWarn .established a .negated .established = .established ∧
    orderAndWarn .established .established .established .established = .negated := by
  cases a <;> decide

@[legal_source] def art28p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_074", "2021-04-29", ⟨28, 0⟩, "3"⟩
  quotation := "违反本法规定，食品生产经营者在食品生产经营过程中造成严重食品浪费的，由县级以上地方人民政府市场监督管理部门或者县级以上地方人民政府指定的部门责令改正，拒不改正的，处五千元以上五万元以下罚款。"

/-- 同一拟执法部门的两条资格路径均以县级以上地方人民政府为限。
严重浪费须由该主体在食品生产经营过程中造成，拒不改正另行认定。 -/
@[legal_model] structure ProductionFacts where
  operator : FactStatus
  causedWasteInProcess : FactStatus
  serious : FactStatus
  marketRegulator : FactStatus
  designated : FactStatus
  refusal : FactStatus

/-- 本款责令改正的条件，不以拒不改正为前提。 -/
@[legal_model] def correction (f : ProductionFacts) : FactStatus :=
  (f.operator.and (f.causedWasteInProcess.and f.serious)).and (f.marketRegulator.or f.designated)

/-- 拟处罚款以整数分计，0 表示不罚。返回改正条件、罚款条件、该款罚款方案是否成立。 -/
@[legal_model] def production (f : ProductionFacts) (fen : Nat) : FactStatus × FactStatus × FactStatus :=
  let order := correction f
  let fine := order.and f.refusal
  (order, fine, fine.and (.ofBool (accepts (.band false 5000 50000) fen)))

@[legal_model] def sanctions : LegalModel (ProductionFacts → Nat → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art28p3
     methods := [.literal]
     conclusion := "两种部门资格择一，严重浪费先触发责令改正，拒不改正才进入含两端的罚款档。"
     scopeNote := "仅本款普通罚款，不套用第2款的明显浪费、警告或金额。"
     assumptions := ["分为最小单位，0 表示省略罚款。"]
     externalFacts := ["生产经营者身份、过程与因果关系、严重性、两种部门资格、拒不改正。"] },
   production⟩

/-- 监管部门与指定部门不要求双重资格。 -/
theorem correction_iff (f : ProductionFacts) :
    correction f = .established ↔
      (f.operator = .established ∧ f.causedWasteInProcess = .established ∧ f.serious = .established) ∧
      (f.marketRegulator = .established ∨ f.designated = .established) := by
  simp only [correction, FactStatus.and_eq_established_iff]
  cases f.marketRegulator <;> cases f.designated <;> simp [FactStatus.or]

/-- 即便金额合法也须核定拒不改正；金额不改变前两项判断。 -/
theorem fine_iff (f : ProductionFacts) (n : Nat) :
    ((production f n).2.1 = .established ↔ correction f = .established ∧ f.refusal = .established) ∧
    ((production f n).2.2 = .established ↔
      (correction f = .established ∧ f.refusal = .established) ∧ 500000 ≤ n ∧ n ≤ 5000000) := by
  have h (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp [production, FactStatus.and_eq_established_iff, h, accepts_band]

/-- 合成事实：市场监管部门无另行指定，拒不改正尚待查明或已否定。 -/
example :
    production ⟨.established, .established, .established, .established, .negated, .undetermined⟩
      500000 = (.established, .undetermined, .undetermined) ∧
    production ⟨.established, .established, .established, .established, .negated, .negated⟩
      500000 = (.established, .negated, .negated) := by decide

/-- 合成事实：仅有指定资格，拒不改正。逐分检验上下限及省略罚款。 -/
theorem fine_edges :
    let f : ProductionFacts := ⟨.established, .established, .established, .negated, .established, .established⟩
    [0, 1, 499999, 500000, 500001, 4999999, 5000000, 5000001].map (fun n => (production f n).2.2) =
      [.negated, .negated, .negated, .established, .established, .established, .established, .negated] := by
  decide

end CnLaw.Semantics.FoodWaste
