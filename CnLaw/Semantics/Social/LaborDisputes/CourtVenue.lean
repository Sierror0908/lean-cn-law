import CnLaw.Semantics.Procedural.LaborArbitration.Jurisdiction
import CnLaw.Generated.CorpusDigests
import CnLaw.Generated.Social.LaborDisputeInterp1
import CnLaw.Kernel.TextPosition

/-!
# 双方不服同一劳动仲裁裁决，去哪家法院审理？

劳动争议解释（一）（法释〔2020〕26号，2021-01-01 施行）第3、4条。
仅处理双方均可依法起诉、均已起诉的案件。与仲裁阶段分别核实地域及机构。
-/

namespace CnLaw.Semantics.LaborCourtVenue

theorem provisions_pinned :
    (TextPosition.ofPath? Generated.corpusDigest? Generated.LaborDisputeInterp1.sec_3 [1]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.LaborDisputeInterp1.sec_3 [2]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.LaborDisputeInterp1.sec_3 [3]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.LaborDisputeInterp1.sec_4 [1]).isSome := by
  decide

abbrev Court := Nat

/-- 输入为地域已映射到的基层法院标识。仅处理一个单位所在地和至多一个
履行地。已认定不明确用 unclear，事实待核、法律另有规定或其他情形用 outside。 -/
inductive Basis where
  | known (employer work : Court)
  | unclear (employer : Court)
  | outside

def covered : Basis → Court → Bool
  | .known e w, c => decide (c = e ∨ c = w)
  | .unclear e, c => decide (c = e)
  | .outside, _ => false

structure Suit where
  court : Court
  /-- 同一时间轴上的受理时点，缺失或精度不足时不推定先后。 -/
  acceptedAt : Option Nat

inductive Step where
  /-- 双方互为原被告，两方请求一并裁决。 -/
  | consolidate (court : Court)
  | transfer (later earlier : Court)
  deriving DecidableEq, Repr

/-- 同一法院无需比较受理时间。none 包括本条不足以决定如何处理的情形。 -/
def route (basis : Basis) (sameAward : Bool) (a b : Suit) : Option Step :=
  if sameAward && covered basis a.court && covered basis b.court then
    if a.court = b.court then some (.consolidate a.court)
    else
      match a.acceptedAt, b.acceptedAt with
      | some t, some u =>
        if t < u then some (.transfer b.court a.court)
        else if u < t then some (.transfer a.court b.court)
        else none
      | _, _ => none
  else none

inductive Party where
  | worker
  | employer
  deriving DecidableEq, Repr

/-- 仅限同院并案后恰有一方撤诉，返回继续审理哪一方的请求。 -/
def continueAfter (step : Option Step) (withdrawn : Party) : Option Party :=
  match step with
  | some (.consolidate _) =>
    some (match withdrawn with | .worker => .employer | .employer => .worker)
  | _ => none

theorem ordinary_venues (e w c : Court) :
    (covered (.known e w) c ↔ c = e ∨ c = w) ∧
    (covered (.unclear e) c ↔ c = e) ∧ covered .outside c = false := by
  simp [covered]

theorem uncovered (basis : Basis) (same : Bool) (a b : Suit)
    (h : same = false ∨ covered basis a.court = false ∨ covered basis b.court = false) :
    route basis same a b = none := by
  rcases h with h | h | h <;> simp [route, h]

theorem same_court (basis : Basis) (same : Bool) (c : Court) (x y : Option Nat) :
    route basis same ⟨c, x⟩ ⟨c, y⟩ = some (.consolidate c) ↔
      same ∧ covered basis c := by
  simp [route]

theorem unclear_iff (e : Court) (a b : Suit) :
    route (.unclear e) true a b =
      if a.court = e ∧ b.court = e then some (.consolidate e) else none := by
  by_cases ha : a.court = e <;> by_cases hb : b.court = e <;>
    simp [route, covered, ha, hb]

theorem one_withdraws (basis : Basis) (c : Court) (x y : Option Nat)
    (hc : covered basis c) :
    let step := route basis true ⟨c, x⟩ ⟨c, y⟩
    continueAfter step .worker = some .employer ∧
      continueAfter step .employer = some .worker := by
  simp [route, hc, continueAfter]

theorem earlier_acceptance (basis : Basis) (a b : Court) (t u : Nat)
    (ha : covered basis a) (hb : covered basis b) (hd : a ≠ b) (h : t < u) :
    route basis true ⟨a, some t⟩ ⟨b, some u⟩ = some (.transfer b a) ∧
    route basis true ⟨b, some u⟩ ⟨a, some t⟩ = some (.transfer b a) := by
  simp [route, ha, hb, hd, Ne.symm hd, h, Nat.not_lt.mpr (Nat.le_of_lt h)]

theorem time_pending_iff (basis : Basis) (a b : Court) (x y : Option Nat)
    (ha : covered basis a) (hb : covered basis b) (hd : a ≠ b) :
    route basis true ⟨a, x⟩ ⟨b, y⟩ = none ↔ x = none ∨ y = none ∨ x = y := by
  cases x <;> cases y <;> simp [route, ha, hb, hd]
  split <;> simp_all <;> omega

/-- 排列顺序不代表受理先后。 -/
theorem swap (basis : Basis) (same : Bool) (a b : Suit) :
    route basis same a b = route basis same b a := by
  unfold route
  grind

theorem transfer_only_between_distinct_courts (basis : Basis) (same : Bool)
    (a b : Suit) (later earlier : Court)
    (h : route basis same a b = some (.transfer later earlier)) :
    later ≠ earlier ∧ covered basis later ∧ covered basis earlier := by
  unfold route at h
  grind

/-- 委员会与法院的辖区编号分别传入，不能从仲裁委编号推定法院编号。 -/
theorem different_stage_priorities (unitComm workComm unitCourt workCourt t u : Nat)
    (hd : unitCourt ≠ workCourt) (ht : t < u) :
    LaborArbitrationJurisdiction.resolve (some ⟨unitComm, .known workComm []⟩)
        (some true) none = some (.fixed workComm) ∧
    route (.known unitCourt workCourt) true ⟨unitCourt, some t⟩ ⟨workCourt, some u⟩ =
      some (.transfer workCourt unitCourt) := by
  exact ⟨LaborArbitrationJurisdiction.split_priority _ _ _,
    (earlier_acceptance (.known unitCourt workCourt) _ _ _ _
      (by simp [covered]) (by simp [covered]) hd ht).1⟩

def demoOutput : IO Unit := do
  let arb := LaborArbitrationJurisdiction.resolve (some ⟨1, .known 2 []⟩) (some true) none
  let court := route (.known 11 12) true ⟨11, some 4⟩ ⟨12, some 5⟩
  IO.println s!"劳动争议两地分别申请，履行地仲裁委管辖 {decide (arb = some (.fixed 2))}。同一裁决两地起诉，单位地法院先受理，履行地法院向其移送 {decide (court = some (.transfer 12 11))}"

end CnLaw.Semantics.LaborCourtVenue
