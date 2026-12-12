import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part001
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition
import CnLaw.Semantics.CivilCommercial.Contracts.SuretyshipContract

/-!
# 民法典第551、552条（2021年1月1日起施行）

有效到期金钱债务，单位分。外部已核实意思明确、催告或表示到达、合理期限届满，
无改变沉默效果的特殊约定或交易习惯。仅判断本次行为对债权人的效果。
原文及配套解释见 docs/legal-mapping.md 的债务转移与债务加入专题。
-/

namespace CnLaw.Semantics.DebtAssumption

private def located (sec : Sec) (paragraph : Nat) : Bool :=
  (TextPosition.ofPath? Generated.corpusDigest? sec [paragraph]).isSome

theorem sources_exist :
    located Generated.CivilCodeContracts.sec_551 1 = true ∧
    located Generated.CivilCodeContracts.sec_551 2 = true ∧
    located Generated.CivilCodeContracts.sec_552 1 = true ∧
    located Generated.CivilCodeContracts.sec_518 1 = true ∧
    located Generated.CivilCodeContracts.sec_520 1 = true := by decide

/-- 约定加入分支中，通知须已到达债权人。直接表示不要求另行通知。 -/
inductive Route where
  | transferDemand
  | agreedJoin (notified : Bool)
  | directJoin
  deriving DecidableEq, Repr

/-- 期限内的事实归类。other 指有表示但既未同意也未明确拒绝。 -/
inductive Response where
  | consent
  | silence
  | refusal
  | other
  deriving DecidableEq, Repr

/-- 三个互不重叠的债务部分。shared 只计入未偿本金一次。 -/
structure Balance where
  originalOnly : Nat
  thirdOnly : Nat
  shared : Nat
  deriving DecidableEq, Repr

def Balance.total (b : Balance) := b.originalOnly + b.thirdOnly + b.shared
def Balance.originalClaim (b : Balance) := b.originalOnly + b.shared
def Balance.thirdClaim (b : Balance) := b.thirdOnly + b.shared

/-- 第551条催告人可为债务人或第三人。未通知的内部约定本身不产生第552条的对外请求权。 -/
def allocate (debt scope : Nat) (route : Route) (reply : Response) : Option Balance :=
  if 0 < scope ∧ scope ≤ debt then
    let unchanged : Balance := ⟨debt, 0, 0⟩
    match route with
    | .transferDemand =>
      if reply = .consent then some ⟨debt - scope, scope, 0⟩ else some unchanged
    | .agreedJoin false => some unchanged
    | .agreedJoin true | .directJoin =>
      if reply = .refusal then some unchanged else some ⟨debt - scope, 0, scope⟩
  else none

theorem invalid_iff (d s : Nat) (r : Route) (a : Response) :
    allocate d s r a = none ↔ s = 0 ∨ d < s := by
  unfold allocate
  split
  · cases r with
    | agreedJoin n => cases n <;> cases a <;> simp <;> omega
    | _ => cases a <;> simp <;> omega
  · simp
    omega

theorem transfer_effect {d s : Nat} (hp : 0 < s) (hle : s ≤ d) (a : Response) :
    allocate d s .transferDemand a =
      some (if a = .consent then ⟨d - s, s, 0⟩ else ⟨d, 0, 0⟩) := by
  cases a <;> simp [allocate, hp, hle]

theorem agreement_without_notice {d s : Nat} (hp : 0 < s) (hle : s ≤ d) (a : Response) :
    allocate d s (.agreedJoin false) a = some ⟨d, 0, 0⟩ := by
  simp [allocate, hp, hle]

theorem join_effect {d s : Nat} (hp : 0 < s) (hle : s ≤ d) (a : Response) :
    let result : Balance := if a = .refusal then ⟨d, 0, 0⟩ else ⟨d - s, 0, s⟩
    allocate d s (.agreedJoin true) a = some result ∧
    allocate d s .directJoin a = some result := by
  cases a <;> simp [allocate, hp, hle]

theorem silence_contrast {d s : Nat} (hp : 0 < s) (hle : s ≤ d) :
    ∃ t j : Balance, allocate d s .transferDemand .silence = some t ∧
      allocate d s (.agreedJoin true) .silence = some j ∧
      allocate d s .directJoin .silence = some j ∧
      t.originalClaim = d ∧ j.originalClaim = d ∧
      t.thirdClaim = 0 ∧ j.thirdClaim = s ∧ t.thirdClaim < j.thirdClaim ∧
      j.shared = s ∧ j.total = d := by
  refine ⟨⟨d, 0, 0⟩, ⟨d - s, 0, s⟩, ?_⟩
  simp [allocate, hp, hle, Balance.originalClaim, Balance.thirdClaim, Balance.total,
    Nat.sub_add_cancel hle]

/-- 第518、520条。输入已明确归属连带部分的两笔履行，不推定清偿抵充顺序。 -/
def Balance.payShared (b : Balance) (byOriginal byThird : Nat) : Option Balance :=
  if byOriginal + byThird ≤ b.shared then
    some { b with shared := b.shared - (byOriginal + byThird) }
  else none

theorem payment_accepted_iff (b : Balance) (x y : Nat) :
    (b.payShared x y).isSome = true ↔ x + y ≤ b.shared := by
  simp [Balance.payShared]

theorem shared_discharge {b c : Balance} {x y : Nat} (h : b.payShared x y = some c) :
    c.total + (x + y) = b.total ∧
    c.originalClaim + (x + y) = b.originalClaim ∧
    c.thirdClaim + (x + y) = b.thirdClaim := by
  unfold Balance.payShared at h
  split at h
  · cases h
    simp only [Balance.total, Balance.originalClaim, Balance.thirdClaim]
    omega
  · contradiction

/-- 第697条，仅输入初始分配，主债务内容不变，保证人未书面同意转移且无另约。 -/
def suretyBase (b : Balance) : Nat :=
  SuretyshipContract.evaluateMainContractChange b.total b.total false b.thirdOnly
    false false (decide (0 < b.shared))

theorem surety_tracks_original (b : Balance) : suretyBase b = b.originalClaim := by
  simp [suretyBase, SuretyshipContract.evaluateMainContractChange, Balance.total,
    Balance.originalClaim]
  omega

theorem ten_wan_four_wan :
    allocate 10000000 4000000 .transferDemand .silence = some ⟨10000000, 0, 0⟩ ∧
    (allocate 10000000 4000000 .directJoin .silence >>= fun b => b.payShared 0 4000000)
      = some ⟨6000000, 0, 0⟩ := by decide

end CnLaw.Semantics.DebtAssumption
