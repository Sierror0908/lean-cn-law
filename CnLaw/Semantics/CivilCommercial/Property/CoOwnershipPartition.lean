import CnLaw.Semantics.CivilCommercial.Property.CoOwnershipPreemption

/-!
# 共有物分割请求与分割方式

《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日施行）
物权编第 303、304 条，见 corpus/civil_code_property.md。
限于一般共有关系中一名共有人提出分割请求的路径。特别规则与合意分割另行判断。
-/

namespace CnLaw.Semantics.CoOwnershipPartition

open CoOwnershipPreemption (CoOwnershipKind)

/-- 仅考察为维持共有关系订立的不得分割约定。效力及适用性由外部确定。 -/
inductive Restriction where
  | absent
  | unclear
  | binding
  deriving Repr, DecidableEq

/-- 在约定起点及以后，按已届满的完整约定年度计。假设届满后无续约或其他约定。 -/
def fixedTerm (years elapsed : Nat) : Restriction :=
  if elapsed < years then .binding else .absent

/-- 第 303 条。重大理由须达到需要分割的程度。 -/
def mayRequest (kind : CoOwnershipKind) (limit : Restriction)
    (basisLost seriousNeed : Bool) : Bool :=
  match limit with
  | .binding => seriousNeed
  | .absent | .unclear =>
    match kind with
    | .byShares => true
    | .joint => basisLost || seriousNeed

/-- 针对分割方式的协商进度。 -/
inductive Negotiation where
  | pending
  | agreed
  | failed
  deriving Repr, DecidableEq

/-- 第 304 条第 1 款的可分性评价，由外部认定。 -/
inductive Divisibility where
  | divisible
  | difficult
  deriving Repr, DecidableEq

inductive Route where
  | blocked
  | pending
  | agreed
  | inKind
  /-- 分割折价或者拍卖、变卖取得的价款，不指定其中一种。 -/
  | proceeds
  deriving Repr, DecidableEq

/-- 两条衔接。blocked 只表示不能沿本次单方请求进入方式判断。 -/
def route (eligible : Bool) (talks : Negotiation) (asset : Divisibility)
    (diminishes : Bool) : Route :=
  if !eligible then .blocked
  else
    match talks with
    | .pending => .pending
    | .agreed => .agreed
    | .failed => if asset == .difficult || diminishes then .proceeds else .inKind

/-- 第 303 条的请求条件。有效限制下，共同共有基础丧失本身不能替代重大理由。 -/
theorem request_iff (k : CoOwnershipKind) (r : Restriction) (lost need : Bool) :
    mayRequest k r lost need = true ↔ need = true ∨
      (r ≠ .binding ∧ (k = .byShares ∨ lost = true)) := by
  cases k <;> cases r <;> simp [mayRequest, or_comm]

theorem binding_iff (k : CoOwnershipKind) (lost need : Bool) :
    mayRequest k .binding lost need = true ↔ need = true := by
  rfl

theorem unclear_eq_absent (k : CoOwnershipKind) (lost need : Bool) :
    mayRequest k .unclear lost need = mayRequest k .absent lost need := by
  rfl

/-- 包括零期限与恰好届满。届满后共同共有人仍须满足一般请求条件。 -/
theorem fixedTerm_request_iff (years elapsed : Nat) (k : CoOwnershipKind) (lost need : Bool) :
    mayRequest k (fixedTerm years elapsed) lost need = true ↔
      need = true ∨ (years ≤ elapsed ∧ (k = .byShares ∨ lost = true)) := by
  rw [request_iff]
  by_cases h : elapsed < years <;> simp [fixedTerm, h, Nat.not_lt.mp, Nat.not_le.mpr]

theorem blocked_iff (e : Bool) (t : Negotiation) (a : Divisibility) (d : Bool) :
    route e t a d = .blocked ↔ e = false := by
  cases e <;> cases t <;> simp [route] <;> split <;> simp

theorem pending_iff (e : Bool) (t : Negotiation) (a : Divisibility) (d : Bool) :
    route e t a d = .pending ↔ e = true ∧ t = .pending := by
  cases e <;> cases t <;> simp [route] <;> split <;> simp

theorem agreed_iff (e : Bool) (t : Negotiation) (a : Divisibility) (d : Bool) :
    route e t a d = .agreed ↔ e = true ∧ t = .agreed := by
  cases e <;> cases t <;> simp [route] <;> split <;> simp

theorem inKind_iff (e : Bool) (t : Negotiation) (a : Divisibility) (d : Bool) :
    route e t a d = .inKind ↔
      e = true ∧ t = .failed ∧ a = .divisible ∧ d = false := by
  cases e <;> cases t <;> cases a <;> cases d <;> decide

theorem proceeds_iff (e : Bool) (t : Negotiation) (a : Divisibility) (d : Bool) :
    route e t a d = .proceeds ↔
      e = true ∧ t = .failed ∧ (a = .difficult ∨ d = true) := by
  cases e <;> cases t <;> cases a <;> cases d <;> decide

/-- 分割方式法定兜底恰在请求成立且协商不成时启动。 -/
theorem fallback_iff (k : CoOwnershipKind) (r : Restriction) (lost need : Bool)
    (t : Negotiation) (a : Divisibility) (d : Bool) :
    let result := route (mayRequest k r lost need) t a d
    (result = .inKind ∨ result = .proceeds) ↔
      (need = true ∨ (r ≠ .binding ∧ (k = .byShares ∨ lost = true))) ∧ t = .failed := by
  dsimp
  rw [inKind_iff, proceeds_iff, request_iff]
  cases a <;> cases d <;> simp

/-- 将约定期限、请求资格和方式要件合并，刻画须实物分割的完整边界。 -/
theorem fixedTerm_inKind_iff (years elapsed : Nat) (k : CoOwnershipKind) (lost need : Bool)
    (t : Negotiation) (a : Divisibility) (d : Bool) :
    route (mayRequest k (fixedTerm years elapsed) lost need) t a d = .inKind ↔
      (need = true ∨ (years ≤ elapsed ∧ (k = .byShares ∨ lost = true))) ∧
        t = .failed ∧ a = .divisible ∧ d = false := by
  rw [inKind_iff, fixedTerm_request_iff]

/-- 期限内因分割会减损价值时，重大理由只打开请求入口，不能导出须实物分割。 -/
theorem duringTerm_diminution (years elapsed : Nat) (h : elapsed < years)
    (k : CoOwnershipKind) (lost need : Bool) (a : Divisibility) :
    route (mayRequest k (fixedTerm years elapsed) lost need) .failed a true =
      if need then .proceeds else .blocked := by
  cases need <;> simp [fixedTerm, h, mayRequest, route]

-- 五年约定的第二年，已满一年。
example : route (mayRequest .byShares (fixedTerm 5 1) false true) .failed .divisible true =
    .proceeds := by decide
example : route (mayRequest .byShares (fixedTerm 5 1) false false) .failed .divisible true =
    .blocked := by decide

/-- 回放同一共有物上有无重大理由及减值的区别。 -/
def demoOutput : IO Unit := do
  let outcome := fun need diminishes =>
    route (mayRequest .byShares (fixedTerm 5 1) false need) .failed .divisible diminishes
  IO.println "《民法典》第303、304条：按份共有，五年不分割约定的第二年，方式协商不成，实物可分"
  IO.println s!"    - 无重大理由且减值：{repr (outcome false true)}"
  IO.println s!"    - 有重大理由需要分割，减值：{repr (outcome true true)}，不减值：{repr (outcome true false)}"

end CnLaw.Semantics.CoOwnershipPartition
