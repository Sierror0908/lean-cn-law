import Init

/-!
最高人民法院关于民事诉讼证据的若干规定（2019 年修正，2020-05-01 施行）第 3–9 条。
https://www.court.gov.cn/zixun/xiangqing/212721.html

同一项由对方主张、于各人不利的事实，已排除第 8 条情形。每人一个最终意见，
第 5、7、9 条的归属、裁量及撤销审查均在输入前完成。列表位置标识诉讼人。
-/
namespace CnLaw.Semantics.JointAdmission

/-- silence 表示起初既不承认也不否认，至评估时仍未明确表态。
说明询问后改口的，直接输入最终的 acknowledged 或 denied。 -/
inductive Response where
  | acknowledged
  | denied
  | silence (explained questioned : Bool)
  deriving DecidableEq, Repr

inductive Effect where
  | effective
  | blocked
  | pending
  deriving DecidableEq, Repr

/-- 第 3、4 条。blocked 只表示不能据此免证。 -/
def individual : Response → Effect
  | .acknowledged => .effective
  | .denied => .blocked
  | .silence e q => if e && q then .effective else .pending

def ordinary (xs : List Response) : List Effect := xs.map individual

/-- 第 6 条第 2 款。空名单没有判断对象。否认优先于尚待说明询问的沉默。 -/
def necessary (xs : List Response) : Option Effect :=
  if xs.isEmpty then none
  else if xs.contains .denied then some .blocked
  else if xs.all (fun r => individual r == .effective) then some .effective
  else some .pending

theorem individual_iff (r : Response) :
    individual r = .effective ↔ r = .acknowledged ∨ r = .silence true true := by
  cases r with
  | silence e q => cases e <;> cases q <;> decide
  | _ => decide

/-- Changing any other opinions leaves this party's result unchanged. -/
theorem ordinary_at (before after : List Response) (r : Response) :
    (ordinary (before ++ r :: after))[before.length]? = some (individual r) := by
  simp [ordinary]

theorem empty_iff (xs : List Response) : necessary xs = none ↔ xs = [] := by
  simp [necessary] <;> grind

theorem blocked_iff (xs : List Response) :
    necessary xs = some .blocked ↔ Response.denied ∈ xs := by
  cases xs <;> simp [necessary] <;> grind

theorem denial_blocks {xs : List Response} (h : Response.denied ∈ xs) :
    necessary xs ≠ some .effective := by
  rw [(blocked_iff xs).mpr h]
  decide

theorem effective_iff (xs : List Response) :
    necessary xs = some .effective ↔ xs ≠ [] ∧
      ∀ r ∈ xs, r = .acknowledged ∨ r = .silence true true := by
  have noDenial (h : ∀ r ∈ xs, individual r = .effective) : Response.denied ∉ xs := by
    intro hd
    exact Effect.noConfusion (h _ hd)
  simp only [← individual_iff]
  simp [necessary] <;> grind

theorem pending_iff (xs : List Response) :
    necessary xs = some .pending ↔ Response.denied ∉ xs ∧
      ∃ e q, Response.silence e q ∈ xs ∧ (e = false ∨ q = false) := by
  have trichotomy : necessary xs = some .pending ↔ necessary xs ≠ none ∧
      necessary xs ≠ some .blocked ∧ necessary xs ≠ some .effective := by
    cases necessary xs with
    | none => decide
    | some a => cases a <;> decide
  simp only [trichotomy, ne_eq, empty_iff, blocked_iff, effective_iff]
  constructor
  · rintro ⟨hne, hd, hn⟩
    refine ⟨hd, ?_⟩
    apply Classical.byContradiction
    intro h
    apply hn
    refine ⟨hne, ?_⟩
    intro r hr
    cases r with
    | acknowledged => exact .inl rfl
    | denied => exact (hd hr).elim
    | silence e q =>
      have hh : ¬ (e = false ∨ q = false) := fun he => h ⟨e, q, hr, he⟩
      cases e <;> cases q <;> simp_all
  · rintro ⟨hd, e, q, hm, hf⟩
    exact ⟨List.ne_nil_of_mem hm, hd, fun h => by
      have := h.2 _ hm
      simp at this
      grind⟩

/-- One party changes position while all others qualify individually. -/
theorem silence_boundary (before after : List Response) (e q : Bool)
    (h : ∀ r ∈ before ++ after, individual r = .effective) :
    necessary (before ++ .silence e q :: after) =
      some (if e && q then .effective else .pending) := by
  split
  · rw [effective_iff]
    simp only [← individual_iff, List.mem_append, List.mem_cons] at *
    refine ⟨List.ne_nil_of_mem (by simp : Response.silence e q ∈ before ++ _ :: after), ?_⟩
    intro r hr
    rcases hr with hb | he | ha
    · exact h _ (.inl hb)
    · subst r
      simp [individual, *]
    · exact h _ (.inr ha)
  · rw [pending_iff]
    constructor
    · have hd : Response.denied ∉ before ++ after :=
        fun hm => Effect.noConfusion (h _ hm)
      simpa using hd
    · exact ⟨e, q, by simp, by cases e <;> cases q <;> simp_all⟩

theorem pair_examples :
    ordinary [.acknowledged, .denied] = [.effective, .blocked] ∧
    necessary [.acknowledged, .silence true false] = some .pending ∧
    necessary [.acknowledged, .silence true true] = some .effective ∧
    necessary [.acknowledged, .denied] = some .blocked := by decide

end CnLaw.Semantics.JointAdmission
