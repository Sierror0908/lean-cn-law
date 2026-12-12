import CnLaw.Kernel.Organization

/-!
《中华人民共和国行政处罚法》（2021 年修订，2021-07-15 施行）第 22–25 条。
原文见 corpus/administrative_penalty_law/第022条.md 至第025条.md。
同一违法行为、同一时点的完整机关清单。各机关的职权及特别规定适用结果已经外部核定。
-/
namespace CnLaw.Semantics.AdministrativePenaltyJurisdiction

open CnLaw.Organization

/-- 仅第 22 条接受部门规章。布尔值是适用特别规定后该机关是否符合条件。 -/
inductive Venue where
  | occurrence (locality : Bool)
  | law (allows : Bool)
  | administrativeRegulation (allows : Bool)
  | departmentRule (allows : Bool)

def Venue.allows : Venue → Bool
  | .occurrence b | .law b | .administrativeRegulation b | .departmentRule b => b

/-- 第 24 条的承接路径。未公布时本模型不据此确认权限，不推论决定无效。 -/
structure Transfer where
  provincialDecision : Bool
  urgentLocalNeedForCountyPower : Bool
  capableTownshipOrSubdistrict : Bool
  published : Bool
  withinScope : Bool

inductive Power where
  | ordinary (countyOrHigherLocal : Bool) (hasPenaltyPowerInScope : Bool)
  | law (allows : Bool)
  | administrativeRegulation (allows : Bool)
  | transferred (grant : Transfer)

def Power.allows : Power → Bool
  | .ordinary level authority => level && authority
  | .law b | .administrativeRegulation b => b
  | .transferred g => g.provincialDecision && g.urgentLocalNeedForCountyPower &&
      g.capableTownshipOrSubdistrict && g.published && g.withinScope

structure Facts where
  venue : Venue
  power : Power
  /-- 统一精度的立案顺序，none 仅指尚未立案。 -/
  filed : Option Nat

abbrev Record := OrgId → Facts

def competent (r : Record) (a : OrgId) : Bool :=
  (r a).venue.allows && (r a).power.allows

theorem ordinary_power_iff (v : Venue) (level authority : Bool) :
    (v.allows && (Power.ordinary level authority).allows) = true ↔
      v.allows ∧ level ∧ authority := by
  simp [Power.allows]

theorem department_rule_limit (place level authority : Bool) :
    ((Venue.departmentRule place).allows && (Power.ordinary level authority).allows) =
      (place && (level && authority)) := rfl

theorem transfer_iff (v : Venue) (g : Transfer) :
    (v.allows && (Power.transferred g).allows) = true ↔
      v.allows ∧ g.provincialDecision ∧ g.urgentLocalNeedForCountyPower ∧
      g.capableTownshipOrSubdistrict ∧ g.published ∧ g.withinScope := by
  simp [Power.allows, and_assoc]

/-- 第 25 条第二款。指定主体由外部核实，指定内容与协商结果不在本模块裁断。 -/
inductive Procedure where
  | undisputed
  | negotiating
  | agreed
  | failed
  | referred (commonImmediateSuperior : Bool)
  | direct (commonImmediateSuperior : Bool)

inductive Result where
  | noConfirmedAuthority
  | duplicate
  | sole (a : OrgId)
  | awaitingFiling
  | first (a : OrgId)
  | unresolvedOrder
  | negotiate
  | byAgreement
  | requestDesignation
  | designationOnReferral
  | directDesignation
  | unverifiedSuperior
  deriving DecidableEq, Repr

/-- 严格早于所有其他已立案机关，未立案者不能胜出。 -/
def leads (r : Record) (xs : List OrgId) (a : OrgId) : Bool :=
  match (r a).filed with
  | none => false
  | some t => xs.all fun b => decide (b = a) || (r b).filed.all (t < ·)

def ordinary (r : Record) (xs : List OrgId) : Result :=
  if ¬xs.Nodup then .duplicate
  else match xs with
  | [] => .noConfirmedAuthority
  | [a] => .sole a
  | _ :: _ :: _ =>
    if xs.all (fun a => (r a).filed.isNone) then .awaitingFiling
    else match xs.filter (leads r xs) with
      | [a] => .first a
      | _ => .unresolvedOrder

def resolve (r : Record) (ids : List OrgId) : Procedure → Result
  | .undisputed => ordinary r (ids.filter (competent r))
  | .negotiating => .negotiate
  | .agreed => .byAgreement
  | .failed => .requestDesignation
  | .referred ok => if ok then .designationOnReferral else .unverifiedSuperior
  | .direct ok => if ok then .directDesignation else .unverifiedSuperior

theorem dispute_routes (r : Record) (ids : List OrgId) (ok : Bool) :
    resolve r ids .negotiating = .negotiate ∧ resolve r ids .agreed = .byAgreement ∧
    resolve r ids .failed = .requestDesignation ∧
    resolve r ids (.referred ok) = (if ok then .designationOnReferral else .unverifiedSuperior) ∧
    resolve r ids (.direct ok) = (if ok then .directDesignation else .unverifiedSuperior) := by
  simp [resolve]

theorem insert_incompetent (r : Record) (left right : List OrgId) (a : OrgId)
    (h : competent r a = false) :
    resolve r (left ++ a :: right) .undisputed = resolve r (left ++ right) .undisputed := by
  simp [resolve, List.filter_append, h]

theorem no_authority (r : Record) (ids : List OrgId)
    (h : ∀ a ∈ ids, competent r a = false) :
    resolve r ids .undisputed = .noConfirmedAuthority := by
  have e : ids.filter (competent r) = [] := List.filter_eq_nil_iff.mpr (by simpa using h)
  simp [resolve, e, ordinary]

theorem single_authority (r : Record) (a : OrgId) : ordinary r [a] = .sole a := by
  simp [ordinary]

theorem duplicate_rejected (r : Record) (xs : List OrgId) (h : ¬xs.Nodup) :
    ordinary r xs = .duplicate := by simp [ordinary, h]

theorem no_filing (r : Record) (xs : List OrgId) (n : 2 ≤ xs.length) (d : xs.Nodup)
    (h : ∀ a ∈ xs, (r a).filed = none) : ordinary r xs = .awaitingFiling := by
  match xs with
  | [] | [_] => simp at n
  | _ :: _ :: _ =>
    simp only [ordinary, d, not_true, ↓reduceIte, List.all_eq_true, Option.isNone_iff_eq_none]
    rw [ite_eq_left h]

theorem leads_iff (r : Record) (xs : List OrgId) (a : OrgId) :
    leads r xs a = true ↔ ∃ t, (r a).filed = some t ∧
      ∀ b ∈ xs, b ≠ a → ∀ u, (r b).filed = some u → t < u := by
  cases ha : (r a).filed with
  | none => simp [leads, ha]
  | some t =>
    simp only [leads, ha, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Option.some.injEq, exists_eq_left']
    constructor
    · intro h b hb ne u hu
      simpa [hu] using (h b hb).resolve_left ne
    · intro h b hb
      by_cases e : b = a
      · exact .inl e
      right
      cases hu : (r b).filed with
      | none => rfl
      | some u => simpa using h b hb e u hu

private theorem only_leader {r : Record} {xs : List OrgId} {a b : OrgId}
    (ma : a ∈ xs) (mb : b ∈ xs) (ha : leads r xs a) (hb : leads r xs b) : b = a := by
  obtain ⟨t, ht, h⟩ := (leads_iff ..).mp ha
  obtain ⟨u, hu, k⟩ := (leads_iff ..).mp hb
  apply Decidable.byContradiction
  intro ne
  exact Nat.lt_asymm (h b mb ne u hu) (k a ma (Ne.symm ne) t ht)

private theorem singleton_of_unique {ys : List OrgId} {a : OrgId}
    (d : ys.Nodup) (m : a ∈ ys) (h : ∀ b ∈ ys, b = a) : ys = [a] := by
  match ys with
  | [] => simp at m
  | b :: bs =>
    have e := h b (by simp)
    subst b
    have empty : bs = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
      (List.nodup_cons.mp d).1 ((h x (by simp [hx])) ▸ hx)
    rw [empty]

/-- 已过滤的竞合机关中，胜出当且仅当存在该机关的立案且严格早于其余立案。 -/
theorem first_iff (r : Record) (xs : List OrgId) (a : OrgId)
    (n : 2 ≤ xs.length) (d : xs.Nodup) :
    ordinary r xs = .first a ↔ a ∈ xs ∧ ∃ t, (r a).filed = some t ∧
      ∀ b ∈ xs, b ≠ a → ∀ u, (r b).filed = some u → t < u := by
  rw [← leads_iff]
  have aux : ordinary r xs = .first a ↔ xs.filter (leads r xs) = [a] := by
    match xs with
    | [] | [_] => simp at n
    | b :: c :: rest =>
      simp only [ordinary, d, not_true, ↓reduceIte]
      split
      · rename_i h
        have empty : (b :: c :: rest).filter (leads r (b :: c :: rest)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          simp [leads, Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h x hx)]
        simp [empty]
      · split <;> simp_all
  rw [aux, ← List.mem_filter]
  constructor
  · intro e
    simp [e]
  · intro m
    apply singleton_of_unique (d.sublist List.filter_sublist) m
    intro b mb
    exact only_leader (List.mem_filter.mp m).1 (List.mem_filter.mp mb).1
      (List.mem_filter.mp m).2 (List.mem_filter.mp mb).2

/-- 并列最早，机关不同，不能按清单先后决定。 -/
theorem tied_earliest (r : Record) (xs : List OrgId) (a b : OrgId) (t : Nat)
    (n : 2 ≤ xs.length) (d : xs.Nodup) (ma : a ∈ xs) (mb : b ∈ xs) (ne : a ≠ b)
    (ha : (r a).filed = some t) (hb : (r b).filed = some t)
    (earliest : ∀ c ∈ xs, ∀ u, (r c).filed = some u → t ≤ u) :
    ordinary r xs = .unresolvedOrder := by
  have empty : xs.filter (leads r xs) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c mc hc
    obtain ⟨u, hu, h⟩ := (leads_iff ..).mp hc
    apply Nat.not_lt_of_ge (earliest c mc u hu)
    by_cases e : c = a
    · exact h b mb (e.symm ▸ Ne.symm ne) t hb
    · exact h a ma (Ne.symm e) t ha
  have filed : ¬xs.all (fun c => (r c).filed.isNone) = true := by
    intro h
    simpa [ha] using List.all_eq_true.mp h a ma
  match xs with
  | [] | [_] => simp at n
  | _ :: _ :: _ => simp only [ordinary, d, not_true, ↓reduceIte, filed, Bool.false_eq_true, empty]

private def sample (a : OrgId) : Facts :=
  ⟨.occurrence true, .ordinary true (decide (a ≠ ⟨"甲"⟩)),
    some (if a = ⟨"甲"⟩ then 1 else if a = ⟨"乙"⟩ then 2 else 3)⟩

theorem filing_example :
    resolve sample [⟨"甲"⟩, ⟨"乙"⟩, ⟨"丙"⟩] .undisputed = .first ⟨"乙"⟩ := by decide

theorem tie_example :
    let r : Record := fun _ => ⟨.occurrence true, .ordinary true true, some 2⟩
    resolve r [⟨"乙"⟩, ⟨"丙"⟩] .undisputed = .unresolvedOrder ∧
    resolve r [⟨"丙"⟩, ⟨"乙"⟩] .undisputed = .unresolvedOrder := by decide

end CnLaw.Semantics.AdministrativePenaltyJurisdiction
