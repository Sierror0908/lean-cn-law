import CnLaw.Generated.CivilCommercial.CompanyLaw.Part001

/-! 《中华人民共和国公司法》（2023 年修订，2024-07-01 施行）第八十四、八十五条。
输入为经核定的其他股东名册，按位置一人一项。日数为相应起点后已届满的法定日数。
-/
namespace CnLaw.Semantics.CompanyLaw.Equity

structure Notice where
  written : Bool
  quantity : Bool
  price : Bool
  paymentMethod : Bool
  period : Bool
  otherMaterialTerms : Bool

def Notice.complete (n : Notice) : Bool :=
  n.written && n.quantity && n.price && n.paymentMethod && n.period && n.otherMaterialTerms

/-- 记录截至观察时点的期内事实，期后首次答复不计入。 -/
inductive Reply where
  | silent
  | declined
  | other
  | exercise (equalTerms : Bool)
  deriving DecidableEq

inductive Status where
  | checkNotice
  | openPeriod
  | deemedWaived
  | declined
  | reviewReply
  | qualified
  | unequal
  deriving DecidableEq

structure Member where
  notice : Notice
  daysFromReceipt : Option Nat
  reply : Reply
  contributionAtTransfer : Nat

def ordinary (m : Member) : Status :=
  if !m.notice.complete then .checkNotice else
  match m.daysFromReceipt with
  | none => .checkNotice
  | some days =>
    match m.reply with
    | .silent => if days ≥ 30 then .deemedWaived else .openPeriod
    | .declined => .declined
    | .other => .reviewReply
    | .exercise true => .qualified
    | .exercise false => .unequal

/-- 法院依法强制执行。记录同等条件下的期内行权，单纯答复不计。 -/
def enforcement (company allShareholders : Bool) (daysFromCourtNotice : Option Nat)
    (exercised equalTerms : Bool) : Status :=
  if !(company && allShareholders) then .checkNotice else
  match daysFromCourtNotice with
  | none => .checkNotice
  | some days =>
    if exercised && equalTerms then .qualified
    else if days ≥ 20 then .deemedWaived else .openPeriod

theorem ordinary_waiver_iff (m : Member) :
    ordinary m = .deemedWaived ↔ m.notice.complete = true ∧
      (∃ d, m.daysFromReceipt = some d ∧ 30 ≤ d) ∧ m.reply = .silent := by
  cases h : m.daysFromReceipt <;> cases r : m.reply <;>
    simp [ordinary, h, r] <;> split <;> simp_all <;> split <;> simp_all

theorem qualified_iff (m : Member) :
    ordinary m = .qualified ↔ m.notice.complete = true ∧
      m.daysFromReceipt.isSome ∧ m.reply = .exercise true := by
  cases h : m.daysFromReceipt <;> cases r : m.reply <;>
    simp [ordinary, h, r] <;> split <;> simp_all <;> split <;> simp_all

theorem incomplete_notice (m : Member) (h : m.notice.complete = false ∨ m.daysFromReceipt = none) :
    ordinary m = .checkNotice := by
  rcases h with h | h <;> simp [ordinary, h]

theorem silence_before_expiry (m : Member) (d : Nat) (hn : m.notice.complete)
    (hd : m.daysFromReceipt = some d) (ht : d < 30) (hr : m.reply = .silent) :
    ordinary m = .openPeriod := by
  simp [ordinary, hn, hd, hr, Nat.not_le.mpr ht]

theorem enforcement_waiver_iff (c a x e : Bool) (days : Option Nat) :
    enforcement c a days x e = .deemedWaived ↔ c ∧ a ∧
      (∃ d, days = some d ∧ 20 ≤ d) ∧ ¬(x ∧ e) := by
  cases days <;> cases c <;> cases a <;> cases x <;> cases e <;>
    simp [enforcement] <;> split <;> simp_all

theorem enforcement_open (d : Nat) (ht : d < 20) (e : Bool) :
    enforcement true true (some d) false e = .openPeriod := by
  simp [enforcement, Nat.not_le.mpr ht]

theorem enforcement_timely (d : Nat) :
    enforcement true true (some d) true true = .qualified := by
  simp [enforcement]

inductive Negotiation where
  | pending
  | agreed
  | failed
  deriving DecidableEq

inductive Transfer where
  | internal (charterOverride : Bool)
  | external (charterOverride : Bool) (quantity : Nat) (members : List Member)
      (negotiation : Negotiation)
  | judicial (company allShareholders : Bool) (daysFromCourtNotice : Option Nat)
      (exercised equalTerms : Bool)

inductive Outcome where
  | charter
  | internalAllowed
  | court (status : Status)
  | unresolved
  | noBuyer
  | negotiate
  | followAgreement
  | allocation (shares : List Rat)
  deriving DecidableEq

/-- 未决答复或不符同等条件的尝试仍待核实，不直接认定放弃。 -/
def settled (m : Member) : Bool :=
  match ordinary m with
  | .qualified | .declined | .deemedWaived => true
  | _ => false

def buyers (ms : List Member) := ms.filter fun m => ordinary m == .qualified

/-- 与行权人顺序一致。单人承购全部，多人协商失败才计算出资权重。 -/
private def distribute (q : Nat) (bs : List Member) (n : Negotiation) : Outcome :=
  match bs with
  | [] => .noBuyer
  | [_] => .allocation [q]
  | _ :: _ :: _ =>
    match n with
    | .pending => .negotiate
    | .agreed => .followAgreement
    | .failed =>
      let ws := bs.map fun b => (b.contributionAtTransfer : Rat)
      if ws.contains 0 || ws.sum == 0 then .unresolved
      else .allocation (ws.map fun w => q / ws.sum * w)

def evaluate : Transfer → Outcome
  | .internal true | .external true .. => .charter
  | .internal false => .internalAllowed
  | .judicial c a d x e => .court (enforcement c a d x e)
  | .external false q ms n =>
    if q = 0 ∨ !ms.all settled then .unresolved else distribute q (buyers ms) n

theorem notice_complete_iff (n : Notice) :
    n.complete ↔ n.written ∧ n.quantity ∧ n.price ∧ n.paymentMethod ∧ n.period ∧
      n.otherMaterialTerms := by
  simp [Notice.complete, and_assoc]

theorem court_notice_iff (c a x e : Bool) (days : Option Nat) :
    evaluate (.judicial c a days x e) = .court .checkNotice ↔
      c = false ∨ a = false ∨ days = none := by
  cases days <;> cases c <;> cases a <;> simp [evaluate, enforcement] <;>
    split <;> (try split) <;> simp

theorem court_qualified_iff (c a x e : Bool) (days : Option Nat) :
    evaluate (.judicial c a days x e) = .court .qualified ↔
      c ∧ a ∧ days.isSome ∧ x ∧ e := by
  cases days <;> cases c <;> cases a <;> simp [evaluate, enforcement] <;>
    split <;> simp_all <;> split <;> simp_all

theorem charter_controls (q : Nat) (ms : List Member) (n : Negotiation) :
    evaluate (.internal true) = .charter ∧ evaluate (.external true q ms n) = .charter :=
  ⟨rfl, rfl⟩

theorem blocked (q : Nat) (ms : List Member) (n : Negotiation)
    (h : q = 0 ∨ ∃ m ∈ ms, settled m = false) :
    evaluate (.external false q ms n) = .unresolved := by
  simp [evaluate, List.all_eq_false, h]

theorem nonbuyer_irrelevant (q k : Nat) (xs ys : List Member) (m : Member)
    (n : Negotiation) (h : ordinary m ≠ .qualified) :
    evaluate (.external false q (xs ++ m :: ys) n) =
    evaluate (.external false q (xs ++ {m with contributionAtTransfer := k} :: ys) n) := by
  have he : ordinary {m with contributionAtTransfer := k} = ordinary m := rfl
  simp [evaluate, buyers, settled, he, h]

theorem internal_default : evaluate (.internal false) = .internalAllowed := rfl

theorem single_buyer (q : Nat) (ms : List Member) (n : Negotiation) (b : Member)
    (hq : 0 < q) (hs : ms.all settled) (hb : buyers ms = [b]) :
    evaluate (.external false q ms n) = .allocation [q] := by
  simp [evaluate, Nat.ne_of_gt hq, hs, hb, distribute]

theorem no_buyer (q : Nat) (ms : List Member) (n : Negotiation)
    (hq : 0 < q) (hs : ms.all settled) (hb : buyers ms = []) :
    evaluate (.external false q ms n) = .noBuyer := by
  simp [evaluate, Nat.ne_of_gt hq, hs, hb, distribute]

theorem negotiation_first (q : Nat) (ms : List Member) (a b : Member) (rest : List Member)
    (hq : 0 < q) (hs : ms.all settled) (hb : buyers ms = a :: b :: rest) :
    evaluate (.external false q ms .pending) = .negotiate ∧
    evaluate (.external false q ms .agreed) = .followAgreement := by
  simp [evaluate, Nat.ne_of_gt hq, hs, hb, distribute]

private theorem cast_sum (bs : List Member) :
    (bs.map fun m => (m.contributionAtTransfer : Rat)).sum =
      ((bs.map Member.contributionAtTransfer).sum : Nat) := by
  induction bs with
  | nil => simp
  | cons m ms ih => simp [ih]

theorem proportional (q : Nat) (ms : List Member) (a b : Member) (rest : List Member)
    (hq : 0 < q) (hs : ms.all settled) (hb : buyers ms = a :: b :: rest)
    (hp : ∀ m ∈ buyers ms, 0 < m.contributionAtTransfer) :
    let total := ((buyers ms).map Member.contributionAtTransfer).sum
    0 < total ∧ evaluate (.external false q ms .failed) =
      .allocation ((buyers ms).map fun m => (q : Rat) / total * m.contributionAtTransfer) := by
  have ha := hp a (by simp [hb])
  have ht : 0 < ((buyers ms).map Member.contributionAtTransfer).sum := by
    simp only [hb, List.map_cons, List.sum_cons]
    omega
  have hz : ((buyers ms).map fun m => (m.contributionAtTransfer : Rat)).contains 0 = false := by
    simp
    exact fun m hm => Nat.ne_of_gt (hp m hm)
  refine ⟨ht, ?_⟩
  simp only [evaluate, Nat.ne_of_gt hq, hs, Bool.not_true, Bool.false_eq_true, or_self, ite_false]
  rw [hb] at ht hz ⊢
  simp only [distribute, hz, cast_sum, beq_iff_eq, Rat.natCast_eq_zero_iff,
    Nat.ne_of_gt ht, Bool.false_or, ite_false, List.map_map, Function.comp_def]

theorem zero_weight (q : Nat) (ms : List Member) (a b : Member) (rest : List Member)
    (hb : buyers ms = a :: b :: rest)
    (hz : ∃ m ∈ buyers ms, m.contributionAtTransfer = 0) :
    evaluate (.external false q ms .failed) = .unresolved := by
  have hw : ((buyers ms).map fun m => (m.contributionAtTransfer : Rat)).contains 0 := by
    simpa using hz
  rw [hb] at hw
  simp only [evaluate, hb, distribute, hw, Bool.true_or, ite_true, ite_self]

private theorem scale_sum (r : Rat) (ws : List Rat) :
    (ws.map fun w => r * w).sum = r * ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [ih, Rat.mul_add]

theorem conserved (q : Nat) (ms : List Member) (n : Negotiation) (out : List Rat)
    (h : evaluate (.external false q ms n) = .allocation out) :
    out.sum = (q : Rat) ∧ out.length = (buyers ms).length := by
  simp only [evaluate] at h
  split at h
  · contradiction
  generalize buyers ms = bs at *
  unfold distribute at h
  split at h
  · contradiction
  · cases h
    simp [Rat.add_zero]
  · split at h <;> try contradiction
    simp only at h
    split at h
    · contradiction
    next hz =>
      cases h
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
      rw [scale_sum, Rat.div_mul_cancel hz.2]
      simp

private def participant (k : Nat) (r : Reply) : Member :=
  ⟨⟨true, true, true, true, true, true⟩, some 30, r, k⟩

example : evaluate (.external false 90
    [participant 1 (.exercise true), participant 2 (.exercise true)] .failed) =
    .allocation [30, 60] := by decide +kernel

example : evaluate (.external false 90
    [participant 1 (.exercise true), participant 2 .silent] .failed) =
    .allocation [90] := by decide +kernel

end CnLaw.Semantics.CompanyLaw.Equity
