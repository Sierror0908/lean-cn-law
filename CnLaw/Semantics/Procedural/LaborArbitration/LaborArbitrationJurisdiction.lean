import CnLaw.Kernel.Basic

/-!
《劳动争议调解仲裁法》第21条、《劳动人事争议仲裁办案规则》第8条。
同一争议，地点已按第8条第1款认定并映射到辖区仲裁委。只处理一个已确定的
单位所在地。分别申请指双方分别向履行地与单位所在地申请，方向不限。
-/

namespace CnLaw.Semantics.LaborArbitrationJurisdiction

abbrev Commission := Nat

/-- 已认定不明确与尚未核实不同。已知履行地按管辖委员会去重。 -/
inductive Performance where
  | unclear
  | known (head : Commission) (others : List Commission)

structure Locations where
  employer : Commission
  work : Performance

/-- 申请竞合前的地域连接点。 -/
def eligible (loc : Locations) (c : Commission) : Prop :=
  c = loc.employer ∨ match loc.work with
    | .unclear => False
    | .known w ws => c ∈ w :: ws

theorem eligible_known (e w c : Commission) (ws : List Commission) :
    eligible ⟨e, .known w ws⟩ c ↔ c = e ∨ c ∈ w :: ws := Iff.rfl

theorem unclear_only_employer (e c : Commission) :
    eligible ⟨e, .unclear⟩ c ↔ c = e := by simp [eligible]

/-- 已核实完整的履行地受理记录，时间为同一尺度下的整数时刻。 -/
structure Acceptance where
  venue : Commission
  time : Nat

/-- 检查全部受理者的资格和唯一最早时刻。记录顺序无关，时间并列不推定先后。 -/
def firstAccepted (sites : List Commission) (records : List Acceptance) : Option Commission :=
  if records.all (fun r => decide (r.venue ∈ sites)) then
    match records.filter (fun r => records.all (fun s => decide (r.time ≤ s.time))) with
    | [r] => some r.venue
    | _ => none
  else none

theorem first_accepted_iff (sites : List Commission) (rs : List Acceptance) (c : Commission) :
    firstAccepted sites rs = some c ↔
      (∀ r ∈ rs, r.venue ∈ sites) ∧
      ∃ r, rs.filter (fun a => rs.all (fun b => decide (a.time ≤ b.time))) = [r] ∧
        r.venue = c := by
  unfold firstAccepted
  simp only [List.all_eq_true, decide_eq_true_eq]
  split
  · split <;> simp_all
  · rename_i h
    simp [h]

theorem first_pending_iff (sites : List Commission) (rs : List Acceptance) :
    firstAccepted sites rs = none ↔
      (∃ r ∈ rs, r.venue ∉ sites) ∨
      (rs.filter (fun a => rs.all (fun b => decide (a.time ≤ b.time)))).length ≠ 1 := by
  unfold firstAccepted
  split
  · rename_i h
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    split <;> simp_all [List.length_eq_one_iff]
  · rename_i h
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    simp [show ∃ r ∈ rs, r.venue ∉ sites from by simpa using h]

theorem earlier_wins (sites : List Commission) (a b : Acceptance)
    (ha : a.venue ∈ sites) (hb : b.venue ∈ sites) (h : a.time < b.time) :
    firstAccepted sites [b, a] = some a.venue ∧
    firstAccepted sites [a, b] = some a.venue := by
  simp [firstAccepted, ha, hb, Nat.le_of_lt h, Nat.not_le_of_lt h]

theorem tie_pending (sites : List Commission) (a b : Acceptance) (h : a.time = b.time) :
    firstAccepted sites [a, b] = none := by simp [firstAccepted, h]

/-- 两地均可申请时保留选择，不擅自指定唯一管辖委。 -/
inductive Result where
  | either (work employer : Commission)
  | fixed (venue : Commission)
  deriving DecidableEq

/-- 单履行地只需核实是否分别申请。多履行地只比较履行地仲裁委受理记录。
none 表示相关事实待核。 -/
def resolve (locations : Option Locations) (splitFiling : Option Bool)
    (records : Option (List Acceptance)) : Option Result :=
  match locations with
  | none => none
  | some ⟨e, .unclear⟩ => some (.fixed e)
  | some ⟨e, .known w []⟩ =>
    if w = e then some (.fixed w)
    else splitFiling.map fun split => if split then .fixed w else .either w e
  | some ⟨_, .known w (v :: vs)⟩ =>
    let sites := w :: v :: vs
    if sites.Nodup then (records.bind (firstAccepted sites)).map Result.fixed
    else none

theorem unclear_fallback (e : Commission) (f : Option Bool) (rs : Option (List Acceptance)) :
    resolve (some ⟨e, .unclear⟩) f rs = some (.fixed e) := rfl

theorem both_available (e w : Commission) (rs : Option (List Acceptance)) (h : w ≠ e) :
    resolve (some ⟨e, .known w []⟩) (some false) rs = some (.either w e) := by
  simp [resolve, h]

theorem split_priority (e w : Commission) (rs : Option (List Acceptance)) :
    resolve (some ⟨e, .known w []⟩) (some true) rs = some (.fixed w) := by
  simp [resolve]

theorem multi_priority (e w v : Commission) (vs : List Commission) (f : Option Bool)
    (rs : List Acceptance) (h : (w :: v :: vs).Nodup) :
    resolve (some ⟨e, .known w (v :: vs)⟩) f (some rs) =
      (firstAccepted (w :: v :: vs) rs).map Result.fixed := by
  simp only [resolve, ite_eq_left h, Option.bind_some]

theorem pending_iff (loc : Option Locations) (f : Option Bool) (rs : Option (List Acceptance)) :
    resolve loc f rs = none ↔
      match loc with
      | none => True
      | some ⟨_, .unclear⟩ => False
      | some ⟨e, .known w []⟩ => w ≠ e ∧ f = none
      | some ⟨_, .known w (v :: vs)⟩ =>
        ¬ (w :: v :: vs).Nodup ∨ rs.bind (firstAccepted (w :: v :: vs)) = none := by
  unfold resolve
  split <;> simp
  · split <;> simp_all
  · grind

/-- 仅限已依法确定管辖并受理后发生地点变化，不处理原本无管辖权的移送。 -/
def afterMove (accepted : Commission) (_newLocations : Option Locations) : Commission :=
  accepted

theorem jurisdiction_stable (c : Commission) (before after : Option Locations) :
    afterMove c before = c ∧ afterMove c after = c := ⟨rfl, rfl⟩

/-- 北京注册、上海唯一履行地，双方分别申请。 -/
theorem beijing_shanghai :
    let beijing := 11
    let shanghai := 31
    resolve (some ⟨beijing, .known shanghai []⟩) (some true) none =
      some (.fixed shanghai) := by decide

end CnLaw.Semantics.LaborArbitrationJurisdiction
