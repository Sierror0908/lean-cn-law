import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国海关关衔条例》职务变动与关衔调整
2003年2月28日通过、公布并施行（主席令第八十五号）。
https://www.shanghai.gov.cn/nw9771/20200906/0001-9771_681.html

第七、八条确定衔序和编制幅度，第十五、十九条分别计算应升、应降目标。
适用于已核实持有关衔的海关工作人员，输入为原关衔和新职务，不接受警衔。
职务变动事由可待核。不判断实际授衔、培训合格或批准手续已完成。
-/

namespace CnLaw.Semantics.CustomsRank
open CnLaw CnLaw.Organization

/-- 按第七条列举顺序排列，同一等内一级高于二级。 -/
@[legal_model] inductive Rank where
  | «海关总监» | «海关副总监»
  | «一级关务监督» | «二级关务监督» | «三级关务监督»
  | «一级关务督察» | «二级关务督察» | «三级关务督察»
  | «一级关务督办» | «二级关务督办» | «三级关务督办»
  | «一级关务员» | «二级关务员»
  deriving DecidableEq, Repr

/-- 数值越大衔级越高；数值仅用于比较。 -/
@[legal_model] def level : Rank → Nat
  | .«海关总监» => 13
  | .«海关副总监» => 12
  | .«一级关务监督» => 11
  | .«二级关务监督» => 10
  | .«三级关务监督» => 9
  | .«一级关务督察» => 8
  | .«二级关务督察» => 7
  | .«三级关务督察» => 6
  | .«一级关务督办» => 5
  | .«二级关务督办» => 4
  | .«三级关务督办» => 3
  | .«一级关务员» => 2
  | .«二级关务员» => 1

@[legal_source] def art7 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_041", "2003-02-28", ⟨7, 0⟩, "1"⟩
  quotation := "海关关衔设下列五等十三级：
（一）海关总监、海关副总监；
（二）关务监督：一级、二级、三级；
（三）关务督察：一级、二级、三级；
（四）关务督办：一级、二级、三级；
（五）关务员：一级、二级。"

@[legal_model] def orderModel : LegalModel (Rank → Nat) :=
  ⟨{ source := art7, methods := [.literal]
     conclusion := "依各等和等内列举顺序从高到低比较，海关总监与海关副总监分占两级。"
     assumptions := ["从最低衔起连续编码为1至13。"]
     scopeNote := "仅比较关衔，不能据此确定职务隶属关系。" }, level⟩

theorem level_unique (r s : Rank) : level r = level s ↔ r = s := by
  cases r <;> cases s <;> decide

/-- 无零级、越界或空档。 -/
theorem levels_exact (n : Nat) : (∃ r, level r = n) ↔ 1 ≤ n ∧ n ≤ 13 := by
  constructor
  · rintro ⟨r, rfl⟩
    cases r <;> decide
  · intro h
    have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
        n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by omega
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨.«二级关务员», rfl⟩
    · exact ⟨.«一级关务员», rfl⟩
    · exact ⟨.«三级关务督办», rfl⟩
    · exact ⟨.«二级关务督办», rfl⟩
    · exact ⟨.«一级关务督办», rfl⟩
    · exact ⟨.«三级关务督察», rfl⟩
    · exact ⟨.«二级关务督察», rfl⟩
    · exact ⟨.«一级关务督察», rfl⟩
    · exact ⟨.«三级关务监督», rfl⟩
    · exact ⟨.«二级关务监督», rfl⟩
    · exact ⟨.«一级关务监督», rfl⟩
    · exact ⟨.«海关副总监», rfl⟩
    · exact ⟨.«海关总监», rfl⟩

/-- 第八条的十种职务，保留条例用语。 -/
@[legal_model] inductive Post where
  | «署级正职» | «署级副职» | «局级正职» | «局级副职» | «处级正职» | «处级副职»
  | «科级正职» | «科级副职» | «科员职» | «办事员职»
  deriving DecidableEq, Repr

/-- 每行按最低、最高排列，便于分别取第十五条和第十九条的目标。 -/
@[legal_model] def band : Post → Rank × Rank
  | .«署级正职» => (.«海关总监», .«海关总监»)
  | .«署级副职» => (.«海关副总监», .«海关副总监»)
  | .«局级正职» => (.«二级关务监督», .«一级关务监督»)
  | .«局级副职» => (.«三级关务监督», .«二级关务监督»)
  | .«处级正职» => (.«二级关务督察», .«三级关务监督»)
  | .«处级副职» => (.«三级关务督察», .«一级关务督察»)
  | .«科级正职» => (.«二级关务督办», .«二级关务督察»)
  | .«科级副职» => (.«三级关务督办», .«三级关务督察»)
  | .«科员职» => (.«一级关务员», .«一级关务督办»)
  | .«办事员职» => (.«二级关务员», .«二级关务督办»)

@[legal_source] def art8 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_041", "2003-02-28", ⟨8, 0⟩, "1"⟩
  quotation := "海关工作人员实行下列职务等级编制关衔：
（一）署级正职：海关总监；
（二）署级副职：海关副总监；
（三）局级正职：一级关务监督至二级关务监督；
（四）局级副职：二级关务监督至三级关务监督；
（五）处级正职：三级关务监督至二级关务督察；
（六）处级副职：一级关务督察至三级关务督察；
（七）科级正职：二级关务督察至二级关务督办；
（八）科级副职：三级关务督察至三级关务督办；
（九）科员职：一级关务督办至一级关务员；
（十）办事员职：二级关务督办至二级关务员。"

@[legal_model] def bandModel : LegalModel (Post → Rank × Rank) :=
  ⟨{ source := art8, methods := [.literal, .systematic]
     supporting := [⟨art7, .relatedProvision, "同版第七条给出比较端点的衔序。"⟩]
     conclusion := "至包括两端，单列一衔时上下限相同。"
     scopeNote := "只取编制幅度，不决定幅度内实际授予哪一级。"
     externalFacts := ["新职务对应的条例职务等级。"] }, band⟩

theorem band_ordered (p : Post) : level (band p).1 ≤ level (band p).2 := by
  cases p <;> decide

theorem single_rank_iff (p : Post) :
    (band p).1 = (band p).2 ↔ p = .«署级正职» ∨ p = .«署级副职» := by
  cases p <;> decide

/-- 本条未触发、事由待核、应调整。未触发不排除其他条款的适用。 -/
@[legal_model] inductive Duty (α : Type) where
  | inactive
  | pending
  | required (target : α)
  deriving DecidableEq, Repr

/-- 严格越界才需要核定事由。即便事由未知，未越界也能排除本条义务。 -/
@[legal_model] def assess {α : Type} (outside : Bool) (cause : FactStatus) (target : α) : Duty α :=
  match outside, cause with
  | true, .established => .required target
  | true, .undetermined => .pending
  | _, _ => .inactive

@[legal_model] def raiseToFloor (old : Rank) (p : Post) (promoted : FactStatus) : Duty Rank :=
  assess (level old < level (band p).1) promoted (band p).1

@[legal_source] def art15 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_041", "2003-02-28", ⟨15, 0⟩, "1"⟩
  quotation := "海关工作人员提升职务，其关衔低于新任职务等级编制关衔的最低关衔的，应当晋升至新任职务等级编制关衔的最低关衔。"

@[legal_model] def promotionModel : LegalModel (Rank → Post → FactStatus → Duty Rank) :=
  ⟨{ source := art15, methods := [.literal, .systematic]
     supporting := [⟨art8, .relatedProvision, "同版第八条以新职务确定最低衔。"⟩]
     conclusion := "低于不含相等。提升职务且低于下限才应补至下限，不能一律只升一级。"
     scopeNote := "只计算应达目标，不推定已满足第十六条培训要求或已获批准。"
     externalFacts := ["海关工作人员原关衔、新职务及是否提升职务。"] }, raiseToFloor⟩

theorem raise_iff (r t : Rank) (p : Post) (f : FactStatus) :
    raiseToFloor r p f = .required t ↔
      f = .established ∧ level r < level (band p).1 ∧ t = (band p).1 := by
  cases f <;> by_cases h : level r < level (band p).1 <;>
    simp [raiseToFloor, assess, h, eq_comm]

theorem raise_pending_iff (r : Rank) (p : Post) (f : FactStatus) :
    raiseToFloor r p f = .pending ↔ f = .undetermined ∧ level r < level (band p).1 := by
  cases f <;> by_cases h : level r < level (band p).1 <;> simp [raiseToFloor, assess, h]

/-- 降至新职上限，批准权限按原关衔追溯。保留两者，避免按目标衔重查。 -/
@[legal_model] structure Reduction where
  target : Rank
  approvalBasis : Rank
  deriving DecidableEq, Repr

/-- 第三个参数是因不胜任现任职务被调任下级职务这一完整因果事实。 -/
@[legal_model] def lowerToCeiling (old : Rank) (p : Post) (reassignedForIncompetence : FactStatus) :
    Duty Reduction :=
  assess (level (band p).2 < level old) reassignedForIncompetence ⟨(band p).2, old⟩

@[legal_source] def art19 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_041", "2003-02-28", ⟨19, 0⟩, "1"⟩
  quotation := "海关工作人员因不胜任现任职务被调任下级职务的，其关衔高于新任职务等级编制关衔的最高关衔的，应当降级至新任职务等级编制关衔的最高关衔。关衔降级的批准权限与原关衔的批准权限相同。"

/-- 两种调整共用相同的事实判定，保留各自不同的法律后果。 -/
@[legal_model] def assessmentModel : LegalModel
    ((Bool → FactStatus → Rank → Duty Rank) × (Bool → FactStatus → Reduction → Duty Reduction)) :=
  ⟨{ source := art15, methods := [.literal, .systematic]
     supporting := [⟨art19, .relatedProvision, "同版第十九条也同时要求指定事由与严格越界。"⟩]
     conclusion := "两条的事由与越界条件均为合取，任一否定即排除该条义务。"
     assumptions := ["已知越界而事由不明时，待核表示证据状态。"]
     scopeNote := "仅用于本条例的职务变动调衔，越界方向及目标分别由两条确定。" },
   (assess, assess)⟩

@[legal_model] def reductionModel : LegalModel (Rank → Post → FactStatus → Duty Reduction) :=
  ⟨{ source := art19, methods := [.literal, .systematic]
     supporting := [⟨art8, .relatedProvision, "同版第八条以新职务确定最高衔。"⟩]
     conclusion := "高于不含相等。因不胜任下调且超限时降至上限，原关衔仍是核对批准权限的依据。"
     scopeNote := "不推断具体批准人，不处理第二十条的处分降衔。"
     externalFacts := ["海关工作人员原关衔、新职务、因不胜任被调任下级职务的事实及原批准权限。"] },
   lowerToCeiling⟩

theorem lower_iff (r : Rank) (p : Post) (f : FactStatus) (d : Reduction) :
    lowerToCeiling r p f = .required d ↔
      f = .established ∧ level (band p).2 < level r ∧ d = ⟨(band p).2, r⟩ := by
  cases f <;> by_cases h : level (band p).2 < level r <;>
    simp [lowerToCeiling, assess, h, eq_comm]

theorem lower_pending_iff (r : Rank) (p : Post) (f : FactStatus) :
    lowerToCeiling r p f = .pending ↔ f = .undetermined ∧ level (band p).2 < level r := by
  cases f <;> by_cases h : level (band p).2 < level r <;> simp [lowerToCeiling, assess, h]

/-- 幅度内含两端，任何事由状态均不触发两条的补正义务。 -/
theorem within_band (r : Rank) (p : Post) (up down : FactStatus)
    (lo : level (band p).1 ≤ level r) (hi : level r ≤ level (band p).2) :
    raiseToFloor r p up = .inactive ∧ lowerToCeiling r p down = .inactive := by
  simp [raiseToFloor, lowerToCeiling, assess, Nat.not_lt.mpr lo, Nat.not_lt.mpr hi]

/-- 即使两项事由均报为成立，同一原衔与新职也不会同时要求升降。 -/
theorem exclusive (r t : Rank) (p : Post) (up down : FactStatus) (d : Reduction)
    (h : raiseToFloor r p up = .required t) : lowerToCeiling r p down ≠ .required d := by
  intro hd
  exact Nat.lt_asymm (raise_iff r t p up |>.mp h).2.1
    (Nat.lt_of_le_of_lt (band_ordered p) (lower_iff r p down d |>.mp hd).2.1)

-- 新任科级正职：下限二级关务督办，上限二级关务督察。
example : raiseToFloor .«三级关务督办» .«科级正职» .established = .required .«二级关务督办» ∧
    raiseToFloor .«二级关务督办» .«科级正职» .established = .inactive ∧
    raiseToFloor .«一级关务督办» .«科级正职» .established = .inactive := by decide

example : lowerToCeiling .«三级关务督察» .«科级正职» .established = .inactive ∧
    lowerToCeiling .«二级关务督察» .«科级正职» .established = .inactive ∧
    lowerToCeiling .«一级关务督察» .«科级正职» .established =
      .required ⟨.«二级关务督察», .«一级关务督察»⟩ := by decide

example : lowerToCeiling .«一级关务督察» .«科级正职» .negated = .inactive ∧
    lowerToCeiling .«一级关务督察» .«科级正职» .undetermined = .pending ∧
    raiseToFloor .«一级关务员» .«科级正职» .established = .required .«二级关务督办» := by decide

end CnLaw.Semantics.CustomsRank
