import CnLaw.Kernel.Interpretation

/-!
# 工亡供养亲属抚恤金的地区口径（#171）

仅比较首次核定时，普通配偶与至少两名普通供养子女的初算总额达到或超过本人工资的情形。
经办机构应先核定资格、计发基数及地区规定是否适用。数额使用精确分数，金额单位为分。
-/

namespace CnLaw.Semantics.SurvivorPension

open CnLaw.Interpretation

inductive Province where
  | guangdong
  | shanxi
  | shaanxi
  deriving DecidableEq

/-- Numerators in fen and a common denominator. -/
structure Shares where
  spouse : Nat
  eachChild : Nat
  divisor : Nat

/-- The capped allocation for a spouse and at least two eligible ordinary children. -/
def allocation (province : Province) (baseFen childCount : Nat) : Shares :=
  match province with
  | .guangdong => ⟨baseFen * 40, baseFen * 30, 40 + 30 * childCount⟩
  | .shanxi => ⟨baseFen * (100 + 10 * childCount), baseFen * 90, 100 * (1 + childCount)⟩
  | .shaanxi => ⟨baseFen * (40 * childCount), baseFen * 60, 100 * childCount⟩

theorem exact_shares_conserve_cap (province : Province) (baseFen childCount : Nat)
    (hcount : 2 ≤ childCount) :
    let shares := allocation province baseFen childCount
    0 < shares.divisor ∧ shares.spouse + childCount * shares.eachChild = baseFen * shares.divisor := by
  have factor (a b : Nat) :
      baseFen * a + childCount * (baseFen * b) = baseFen * (a + childCount * b) := by
    rw [Nat.mul_add, Nat.mul_left_comm childCount baseFen b]
  cases province <;> simp only [allocation] <;> constructor
  all_goals first | omega | (rw [factor]; congr 1 <;> omega)

structure Case where
  province : Option Province
  baseFen : Nat
  childCount : Nat
  /-- Eligibility, initial assessment, ordinary rates and local source applicability are confirmed. -/
  inputsConfirmed : Bool
  spouseFen : Nat
  eachChildFen : Nat

private def regionalBasis : Province → AuthorityBasis
  | .guangdong => ⟨.adminNormative, "广东省工伤保险业务规程第152条", "粤人社规〔2025〕21号",
      some 20250701, some 20300701, "广东参保地经办，首核超额按比例缩减"⟩
  | .shanxi => ⟨.adminNormative, "关于规范完善工伤保险省级统筹相关政策的通知第五部分（三）",
      "晋人社厅发〔2022〕88号", some 20230101, none, "山西经办，平均扣减超额"⟩
  | .shaanxi => ⟨.adminNormative, "陕西省工伤保险经办规程（试行）第80条", "陕人社发〔2024〕15号",
      some 20240627, none, "陕西经办，配偶优先。具体案件的版本适用须核实"⟩

/-- One candidate for each local implementing rule, scoped to that province. -/
def regionalCandidate (province : Province) : Candidate Case :=
  { id := (regionalBasis province).documentNumber
    provisionId := "/cn/reg/work_injury_insurance/art39/p1"
    methods := [.systematic]
    basis := regionalBasis province
    status := .activeAuthoritative
    applies := fun c =>
      c.province = some province ∧ c.inputsConfirmed = true ∧ 0 < c.baseFen ∧ 2 ≤ c.childCount
    holds := fun c =>
      let shares := allocation province c.baseFen c.childCount
      shares.spouse = c.spouseFen * shares.divisor ∧
        shares.eachChild = c.eachChildFen * shares.divisor }

def regionalCandidates : List (Candidate Case) :=
  [regionalCandidate .guangdong, regionalCandidate .shanxi, regionalCandidate .shaanxi]

/-- Distinct regional rules have no overlapping case scope, even when amounts differ. -/
theorem different_provinces_no_conflict (first second : Province) (h : first ≠ second) :
    ¬ DisagreeOn (fun c => (regionalCandidate first).applies c ∧ (regionalCandidate second).applies c)
      (regionalCandidate first).holds (regionalCandidate second).holds := by
  apply disjoint_domains_no_disagreement
  intro c ⟨haf, has⟩
  exact h (Option.some.inj (haf.1.symm.trans has.1))

/-- Region selection is a fact about the case. No rule can stand in for an unknown region. -/
theorem unknown_province_open (day : Nat) (c : Case) (outcome : Prop)
    (hprovince : c.province = none) :
    ¬ ConclusionAt regionalCandidates day c outcome := by
  rintro ⟨⟨cand, hmem, helig⟩, _⟩
  simp [regionalCandidates] at hmem
  rcases hmem with rfl | rfl | rfl <;> simp [Candidate.eligibleAt, regionalCandidate, hprovince] at helig

/-- Same base and three children, changing only the local rule and proposed amounts. -/
theorem initial_assessment_13000_yuan :
    ConclusionAt regionalCandidates 20260301 ⟨some .guangdong, 1300000, 3, true, 400000, 300000⟩ True ∧
    ConclusionAt regionalCandidates 20260301 ⟨some .shanxi, 1300000, 3, true, 422500, 292500⟩ True ∧
    ConclusionAt regionalCandidates 20260301 ⟨some .shaanxi, 1300000, 3, true, 520000, 260000⟩ True := by
  simp [ConclusionAt, regionalCandidates, Candidate.eligibleAt, Candidate.isCurrent,
    CandidateStatus.inCurrentRuleSet, AuthorityBasis.activeOn, regionalCandidate, regionalBasis, allocation]

/-- At exactly the cap, the three formulas agree with the unadjusted 40/30/30 allocation. -/
theorem exact_cap_13000_yuan :
    ConclusionAt regionalCandidates 20260301 ⟨some .guangdong, 1300000, 2, true, 520000, 390000⟩ True ∧
    ConclusionAt regionalCandidates 20260301 ⟨some .shanxi, 1300000, 2, true, 520000, 390000⟩ True ∧
    ConclusionAt regionalCandidates 20260301 ⟨some .shaanxi, 1300000, 2, true, 520000, 390000⟩ True := by
  simp [ConclusionAt, regionalCandidates, Candidate.eligibleAt, Candidate.isCurrent,
    CandidateStatus.inCurrentRuleSet, AuthorityBasis.activeOn, regionalCandidate, regionalBasis, allocation]

end CnLaw.Semantics.SurvivorPension
