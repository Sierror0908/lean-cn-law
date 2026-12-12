/-!
# 《企业破产法》第十九、二十条（2007-06-01 施行）

同一破产申请，事项按受理时事实分类。只追踪受理与管理人接管债务人财产，
无独立恢复事由。输出法定处理要求，不推断执行单位实际操作时间。
-/
namespace CnLaw.Semantics.BankruptcyProcedure

inductive Event where
  | accept | takeover
  deriving DecidableEq

inductive Phase where
  | before | waiting | taken
  deriving DecidableEq

/-- 受理前误录的接管不预存，重复事件不使阶段倒退。 -/
def step : Phase → Event → Phase
  | .before, .accept => .waiting
  | .waiting, .takeover => .taken
  | p, _ => p

def phase (events : List Event) := events.foldl step .before

inductive Forum where
  | civil | arbitration

inductive Matter where
  | preservation (debtorProperty preExisting : Bool)
  | enforcement (debtorProperty pending : Bool)
  | dispute (forum : Forum) (concernsDebtor started ended specialRule : Bool)

/-- none 表示本模型不给出处理要求，含事实未核实、受理前和范围外。 -/
inductive Effect where
  | lift | suspend | proceed
  deriving DecidableEq

def effect : Phase → Option Matter → Option Effect
  | .before, _ => none
  | _, some (.preservation true true) => some .lift
  | _, some (.enforcement true true) => some .suspend
  | .waiting, some (.dispute _ true true false false) => some .suspend
  | .taken, some (.dispute _ true true false false) => some .proceed
  | _, _ => none

private theorem taken_stable (es : List Event) : es.foldl step .taken = .taken := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> exact ih

private theorem waiting_result (es : List Event) :
    es.foldl step .waiting = if .takeover ∈ es then .taken else .waiting := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [step, taken_stable, ih]

/-- 任意日志中，受理后确有接管才进入接管阶段。 -/
theorem taken_iff (es : List Event) :
    phase es = .taken ↔ ∃ pre post, es = pre ++ Event.accept :: post ∧ .takeover ∈ post := by
  induction es with
  | nil =>
    simp [phase]
  | cons e es ih =>
    constructor
    · intro h
      cases e with
      | accept =>
        refine ⟨[], es, rfl, ?_⟩
        change es.foldl step .waiting = .taken at h
        simpa [waiting_result] using h
      | takeover =>
        obtain ⟨pre, post, rfl, hm⟩ := ih.mp h
        exact ⟨.takeover :: pre, post, rfl, hm⟩
    · rintro ⟨pre, post, eq, hm⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        change es.foldl step .waiting = .taken
        simp [waiting_result, hm]
      | cons a pre =>
        simp only [List.cons_append, List.cons.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        cases e with
        | takeover => exact ih.mpr ⟨pre, post, rfl, hm⟩
        | accept =>
          change List.foldl step .waiting _ = .taken
          rw [waiting_result]
          simp [hm]

/-- 第十九条：受理后任意次重复记录或接管均不改变原保全和执行的处理要求。 -/
theorem property_after_accept (es : List Event) (d active : Bool) :
    effect (phase (.accept :: es)) (some (.preservation d active)) =
      (if d && active then some .lift else none) ∧
    effect (phase (.accept :: es)) (some (.enforcement d active)) =
      (if d && active then some .suspend else none) := by
  change effect (es.foldl step .waiting) _ = _ ∧ effect (es.foldl step .waiting) _ = _
  rw [waiting_result]
  split <;> cases d <;> cases active <;> decide

/-- 包括缺失输入及特别规则分流。 -/
theorem outside_iff (p : Phase) (m : Option Matter) :
    effect p m = none ↔ p = .before ∨
      match m with
      | none => True
      | some (.preservation d a) | some (.enforcement d a) => d = false ∨ a = false
      | some (.dispute _ d s e x) => d = false ∨ s = false ∨ e = true ∨ x = true := by
  cases m with
  | none => cases p <;> simp [effect]
  | some m =>
    cases m with
    | preservation d a | enforcement d a => cases p <;> cases d <;> cases a <;> simp [effect]
    | dispute f d s e x =>
      cases p <;> cases d <;> cases s <;> cases e <;> cases x <;> simp [effect]

/-- 接管改变处理要求当且仅当处于受理后等待接管阶段且该事项属于第二十条的一般未决案件。 -/
theorem takeover_change_iff (es : List Event) (m : Option Matter) :
    effect (phase es) m ≠ effect (phase (es ++ [.takeover])) m ↔
      phase es = .waiting ∧ ∃ f, m = some (.dispute f true true false false) := by
  simp only [phase, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases es.foldl step .before with
  | before | taken => simp [step]
  | waiting =>
    cases m with
    | none => simp [step, effect]
    | some m =>
      cases m with
      | preservation d a | enforcement d a => cases d <;> cases a <;> simp [step, effect]
      | dispute f d s e x =>
        cases d <;> cases s <;> cases e <;> cases x <;> simp [step, effect]

theorem dispute_after_accept (es : List Event) (f : Forum) :
    effect (phase (.accept :: es)) (some (.dispute f true true false false)) =
      some (if .takeover ∈ es then .proceed else .suspend) := by
  change effect (es.foldl step .waiting) _ = _
  rw [waiting_result]
  split <;> rfl

private def docket : List (Option Matter) :=
  [some (.preservation true true), some (.enforcement true true),
   some (.dispute .arbitration true true false false)]

example :
    docket.map (effect (phase [.accept])) = [some .lift, some .suspend, some .suspend] ∧
    docket.map (effect (phase [.accept, .takeover])) =
      [some .lift, some .suspend, some .proceed] := by decide

end CnLaw.Semantics.BankruptcyProcedure
