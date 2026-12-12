import CnLaw.Semantics.CivilCommercial.Company.ForfeitureLifecycle

/-!
《中华人民共和国公司法》（2023年修订，2024年7月1日起施行）第229、230、232条。
每次输入一个已核定的解散事由。只核验普通股东会的存续条件和解散时的清算事由，
不推断决议最终效力、事由竞合或存续后清算程序的处理。
-/

namespace CnLaw.Semantics.CompanyLaw.Continuation

open ForfeitureLifecycle (CompanyForm)

/-- 第229条第1款。第一项分列期限届满和其他章程事由，第三项须因合并或分立需要解散，
第四项含依法吊销营业执照、责令关闭或撤销，第五项须已有第231条法院解散裁判。 -/
inductive Ground where
  | termExpiry | otherCharter | dissolutionVote | mergerOrDivision | administrative | judicial
  deriving DecidableEq, Repr

inductive Route where
  | amendCharter | resolution
  deriving DecidableEq, Repr

/-- 第232条第1款第一句在解散时的适用范围。 -/
def liquidationAtDissolution : Ground → Bool
  | .mergerOrDivision => false
  | _ => true

theorem liquidation_iff (g : Ground) :
    liquidationAtDissolution g = true ↔
      g = .termExpiry ∨ g = .otherCharter ∨ g = .dissolutionVote ∨
      g = .administrative ∨ g = .judicial := by
  cases g <;> decide

/-- 第230条第1款。distributed 指已向股东分配财产。 -/
def eligible (g : Ground) (distributed : Bool) : Bool :=
  match g with
  | .termExpiry | .otherCharter | .dissolutionVote => !distributed
  | _ => false

theorem eligible_iff (g : Ground) (d : Bool) :
    eligible g d = true ↔
      (g = .termExpiry ∨ g = .otherCharter ∨ g = .dissolutionVote) ∧ d = false := by
  cases g <;> cases d <;> decide

/-- 尚有存续选择的事由仍在解散时的清算事由之列。 -/
theorem eligible_implies_liquidation (g : Ground) (d : Bool) (h : eligible g d = true) :
    liquidationAtDissolution g = true := by
  cases g <;> simp_all [eligible, liquidationAtDissolution]

def denominator (form : CompanyForm) (v : MeetingVotes) : Nat :=
  match form with
  | .llc => v.eligible
  | .jsc => v.present

inductive Result where
  | barred | insufficient | passed (route : Route)
  deriving DecidableEq, Repr

/-- 第230条两款。先核事由和分配事实。仅需计票时，缺失或矛盾记录才返回 none。
复用第66条的正分母三分之二比较，传入核定表决权数。 -/
def assess (g : Ground) (d : Bool) (form : CompanyForm) (route : Route)
    (votes : Option MeetingVotes) : Option Result :=
  if eligible g d then do
    let v ← votes
    if !v.consistent then none
    else if llcSpecialResolutionLiteral v.yes (denominator form v) then some (.passed route)
    else some .insufficient
  else some .barred

theorem barred_iff (g : Ground) (d : Bool) (f : CompanyForm) (r : Route)
    (votes : Option MeetingVotes) :
    assess g d f r votes = some .barred ↔ eligible g d = false := by
  cases votes <;> simp [assess] <;> split <;> simp_all <;> split <;> simp_all

theorem missing_or_invalid_iff (g : Ground) (d : Bool) (f : CompanyForm) (r : Route)
    (votes : Option MeetingVotes) :
    assess g d f r votes = none ↔ eligible g d = true ∧
      ¬ ∃ v, votes = some v ∧ v.yes ≤ v.present ∧ v.present ≤ v.eligible := by
  cases votes <;> simp [assess, MeetingVotes.consistent] <;> split <;> simp_all <;> split <;> simp_all <;> omega

theorem passed_iff (g : Ground) (d : Bool) (f : CompanyForm) (r : Route) (v : MeetingVotes) :
    assess g d f r (some v) = some (.passed r) ↔
      eligible g d = true ∧ (v.yes ≤ v.present ∧ v.present ≤ v.eligible) ∧
      0 < denominator f v ∧ 2 * denominator f v ≤ 3 * v.yes := by
  simp [assess, MeetingVotes.consistent, llcSpecialResolutionLiteral]
  split <;> simp_all <;> omega

theorem insufficient_iff (g : Ground) (d : Bool) (f : CompanyForm) (r : Route)
    (v : MeetingVotes) :
    assess g d f r (some v) = some .insufficient ↔
      eligible g d = true ∧ (v.yes ≤ v.present ∧ v.present ≤ v.eligible) ∧
      (denominator f v = 0 ∨ 3 * v.yes < 2 * denominator f v) := by
  simp [assess, MeetingVotes.consistent, llcSpecialResolutionLiteral]
  split <;> simp_all <;> omega

/-- 出席表决权为零时，两种公司均不能靠零票达标。 -/
theorem zero_present (g : Ground) (d : Bool) (h : eligible g d = true)
    (f : CompanyForm) (r : Route) (total : Nat) :
    assess g d f r (some ⟨total, 0, 0⟩) = some .insufficient := by
  rw [insufficient_iff]
  simp [h]
  omega

/-- 正分母下最少赞成表决权为向上取整值。 -/
theorem minimum_yes (g : Ground) (d : Bool) (h : eligible g d = true)
    (f : CompanyForm) (r : Route) (v : MeetingVotes) (hc : v.consistent = true)
    (hp : 0 < denominator f v) :
    assess g d f r (some v) = some (.passed r) ↔
      (2 * denominator f v + 2) / 3 ≤ v.yes := by
  simp [MeetingVotes.consistent] at hc
  rw [passed_iff]
  simp [h, hc, hp]
  omega

/-- 最低票数在出席者能力范围内时，恰达门槛与少一票分别通过和失败。 -/
theorem one_vote_boundary (g : Ground) (d : Bool) (h : eligible g d = true)
    (f : CompanyForm) (r : Route) (total present : Nat) (hc : present ≤ total)
    (hp : 0 < present) :
    let k := (2 * denominator f ⟨total, present, 0⟩ + 2) / 3
    k ≤ present →
      assess g d f r (some ⟨total, present, k⟩) = some (.passed r) ∧
      assess g d f r (some ⟨total, present, k - 1⟩) = some .insufficient := by
  cases f <;> simp [passed_iff, insufficient_iff, denominator, h] <;> omega

/-- 同一记录按有限公司标准达标，则按股份公司标准也达标。 -/
theorem llc_implies_jsc (g : Ground) (d : Bool) (r : Route) (v : MeetingVotes)
    (h : assess g d .llc r (some v) = some (.passed r)) :
    assess g d .jsc r (some v) = some (.passed r) := by
  simp [passed_iff, denominator] at *
  refine ⟨h.1, ?_⟩
  omega

/-- 股份公司达标而有限公司未达标的全部区间。 -/
theorem divergence_iff (g : Ground) (d : Bool) (r : Route) (v : MeetingVotes) :
    (assess g d .jsc r (some v) = some (.passed r) ∧
     assess g d .llc r (some v) = some .insufficient) ↔
      eligible g d = true ∧ v.yes ≤ v.present ∧ v.present ≤ v.eligible ∧
      0 < v.present ∧ 2 * v.present ≤ 3 * v.yes ∧ 3 * v.yes < 2 * v.eligible := by
  simp [passed_iff, insufficient_iff, denominator]
  constructor
  · rintro ⟨⟨h, _⟩, _⟩
    exact ⟨h, by omega⟩
  · rintro ⟨h, _⟩
    simp [h]
    omega

theorem expiry_example (r : Route) :
    assess .termExpiry false .jsc r (some ⟨100, 60, 40⟩) = some (.passed r) ∧
    assess .termExpiry false .llc r (some ⟨100, 60, 40⟩) = some .insufficient := by
  rw [divergence_iff]
  decide

end CnLaw.Semantics.CompanyLaw.Continuation
