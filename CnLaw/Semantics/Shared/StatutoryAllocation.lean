import CnLaw.Kernel.Allocation
import CnLaw.Semantics.CivilCommercial.Succession.Basic
import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic
import CnLaw.Semantics.CivilCommercial.Contracts.DebtAllocation
import CnLaw.Semantics.CivilCommercial.Company.ReservesWaterfall

/-!
# CnLaw.Semantics.StatutoryAllocation

Cross-domain semantic bridge proving exact mathematical alignment between the law-agnostic
`CnLaw.Kernel.Allocation` kernel and four existing verified statutory modules (without altering
any existing module's public signatures):
1. **Civil Code Book VI (`Succession.Frac`)**: lossless isomorphism `ExactRat ↔ Succession.Frac`
   preserving `zero`, `one`, `ofNat`, `divNat`, equivalence (`eqv`), `add`, `mul`, and `sum`;
2. **Enterprise Bankruptcy Law Arts. 41–43 & 113 (`Bankruptcy.Basic`)**: verbatim universal
   equalities `Bankruptcy.sumFen = Allocation.sumNat`, `Bankruptcy.waterfall = Allocation.waterfallTiers`,
   `Bankruptcy.liquidate` ↔ 5-tier `waterfallTiers`, and `Bankruptcy.proRataAll` ↔ `payProRataFloor`
   (under `poolFen ≤ sumFen claims`), plus a 5-tier detailed static-priority bankruptcy waterfall
   (`bankruptcyArt43And113Detailed`: Arts. 41–42, Art. 43(2)–(3), Art. 113(1)–(2)) with global exact
   conservation, cross-tier strict priority (direct & contrapositive), within-tier exact rational
   proportionality, and per-creditor cap;
3. **Civil Code Art. 560 (`ContractDebtAllocation`)**: universal exact equivalence between the
   arithmetic core `ContractDebtAllocation.allocate` (across all three `DebtOrder` branches `.first`,
   `.second`, and `.proportional`) and `Allocation.waterfallDetailed` (while statutory gating—
   insufficiency requirement, agreement precedence, and non-spillover on debtor designation—remains
   enforced by `ContractDebtAllocation.allocationFor`);
4. **Company Law Arts. 210(1), 214(2) + 财资〔2025〕101号一（一）, & Art. 225(1)
   (`CompanyLaw.ReservesWaterfall`)**: universal equality for Art. 210(1) ceiling thresholds
   (`halfRegCapitalCeilFen = ceilDiv · 2`, `tenPctCeilFen = ceilDiv · 10`) and exact universal
   equivalence between `coverLossWaterfall` across all three `LossCoverScope` modes and
   `Allocation.waterfallTiers`.
-/

namespace CnLaw.Semantics.StatutoryAllocation

open CnLaw.Allocation
open CnLaw.Semantics.Succession
open CnLaw.Semantics.Bankruptcy
open CnLaw.Semantics.ContractDebtAllocation
open CnLaw.Semantics.CompanyLaw.ReservesWaterfall

/-! ## 1. Lossless Isomorphism with `Succession.Frac` -/

def ofSuccessionFrac (f : Frac) : ExactRat :=
  ⟨f.num, f.den, f.hden⟩

def toSuccessionFrac (r : ExactRat) : Frac :=
  ⟨r.num, r.den, r.denPos⟩

theorem toSuccessionFrac_ofSuccessionFrac (f : Frac) :
    toSuccessionFrac (ofSuccessionFrac f) = f := by
  cases f; rfl

theorem ofSuccessionFrac_toSuccessionFrac (r : ExactRat) :
    ofSuccessionFrac (toSuccessionFrac r) = r := by
  cases r; rfl

theorem ofSuccessionFrac_zero : ofSuccessionFrac Frac.zero = ExactRat.zero := rfl

theorem ofSuccessionFrac_one : ofSuccessionFrac Frac.one = ExactRat.one := rfl

theorem ofSuccessionFrac_ofNat (n : Nat) :
    ofSuccessionFrac (Frac.ofNat n) = ExactRat.ofNat n := rfl

theorem ofSuccessionFrac_divNat (a : Frac) (n : Nat) (hn : 0 < n) :
    ofSuccessionFrac (a.divNat n hn) = (ofSuccessionFrac a).divNat n hn := rfl

theorem ofSuccessionFrac_preserves_eqv (a b : Frac) :
    ExactRat.eqv (ofSuccessionFrac a) (ofSuccessionFrac b) ↔ Frac.eqv a b :=
  Iff.rfl

theorem ofSuccessionFrac_preserves_add (a b : Frac) :
    ofSuccessionFrac (a.add b) = (ofSuccessionFrac a).add (ofSuccessionFrac b) :=
  rfl

theorem ofSuccessionFrac_preserves_mul (a b : Frac) :
    ofSuccessionFrac (a.mul b) = (ofSuccessionFrac a).mul (ofSuccessionFrac b) :=
  rfl

theorem ofSuccessionFrac_preserves_sum (xs : List Frac) :
    ofSuccessionFrac (Frac.sum xs) = ExactRat.sum (xs.map ofSuccessionFrac) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Frac.sum, List.map_cons, ExactRat.sum, ofSuccessionFrac_preserves_add, ih]

/-! ## 2. Enterprise Bankruptcy Law Arts. 41–43 & 113 Bridge -/

/-- `Bankruptcy.sumFen` coincides identically with `Allocation.sumNat`. -/
theorem bankruptcy_sumFen_eq_sumNat (xs : List Nat) :
    Bankruptcy.sumFen xs = Allocation.sumNat xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Bankruptcy.sumFen, Allocation.sumNat, ih]

/-- `Bankruptcy.waterfall` coincides identically with `Allocation.waterfallTiers` for all
available estates and priority-tier demands. -/
theorem bankruptcy_waterfall_eq_allocation_waterfallTiers (assets : Nat) (claims : List Nat) :
    Bankruptcy.waterfall assets claims = Allocation.waterfallTiers assets claims := by
  induction claims generalizing assets with
  | nil => rfl
  | cons c cs ih =>
    simp only [Bankruptcy.waterfall, Allocation.waterfallTiers]
    congr 1
    exact ih (assets - min assets c)

/-- `Bankruptcy.liquidate` coincides identically with 5-tier `Allocation.waterfallTiers`. -/
theorem bankruptcy_liquidate_eq_waterfallTiers (assetsFen : Nat) (c : ClaimClasses) :
    let d := Bankruptcy.liquidate assetsFen c
    Allocation.waterfallTiers assetsFen
      [c.feesFen, c.commonBenefitFen, c.employeeFen, c.taxSocialFen, c.ordinaryFen] =
      [d.feesFen, d.commonBenefitFen, d.employeeFen, d.taxSocialFen, d.ordinaryFen] := by
  rfl

/-- Under `poolFen ≤ sumFen claims` (insufficient tier budget, Arts. 43(3) & 113(2)),
`Bankruptcy.proRataAll` coincides identically with `(Allocation.payProRataFloor poolFen claims).payouts`. -/
theorem bankruptcy_proRataAll_eq_payProRataFloor (poolFen : Nat) (claims : List Nat)
    (hle : poolFen ≤ Bankruptcy.sumFen claims) :
    Bankruptcy.proRataAll poolFen claims = (Allocation.payProRataFloor poolFen claims).payouts := by
  unfold Bankruptcy.proRataAll Bankruptcy.proRataFen Allocation.payProRataFloor
  rw [bankruptcy_sumFen_eq_sumNat] at hle ⊢
  dsimp only
  by_cases hz : Allocation.sumNat claims = 0
  · simp [hz]
  · have hbeq : (Allocation.sumNat claims == 0) = false := by
      cases h : (Allocation.sumNat claims == 0)
      · rfl
      · exact absurd (beq_iff_eq.mp h) hz
    have hmin : min poolFen (Allocation.sumNat claims) = poolFen := Nat.min_eq_left hle
    simp [hbeq, hmin]

/-- Five-tier detailed bankruptcy distribution under the **static insufficiency-priority reading**
of PRC Enterprise Bankruptcy Law Arts. 41–42, Art. 43(2)–(3), and Art. 113(1)–(2):
1. Bankruptcy expenses (破产费用, Art. 41, Art. 43(2));
2. Common-interest debts (共益债务, Art. 42, Art. 43(2));
3. Employee claims (职工债权, Art. 113(1)(1));
4. Other social insurance fees & tax claims (除前项以外的社保费用与税款, Art. 113(1)(2));
5. Ordinary unsecured claims (普通破产债权, Art. 113(1)(3)).

Scope boundaries (consistent with `Bankruptcy.Basic`):
- Art. 43(1) pay-as-you-go (`随时清偿`) is path-dependent and can diverge from static priority
  when common-interest debts fall due and are paid before bankruptcy expenses (see
  `Bankruptcy.art43_pay_as_you_go_path_dependence`);
- When `estateFen < sumNat expenses`, Art. 43(4) requires the administrator to petition the court
  to terminate bankruptcy proceedings (`终结破产程序`) rather than entering Art. 113 distribution;
- Applies to the post-Art. 109 distributable estate (excluding Art. 109 secured-collateral priority,
  Art. 132 historical transitional employee priority, and assuming Art. 113(3) executive-wage
  adjustments are already applied to `employeeClaims`). -/
def bankruptcyArt43And113Detailed (estateFen : Nat)
    (expenses commonDebts employeeClaims taxClaims ordinaryClaims : List Nat) :
    DetailedWaterfallResult :=
  waterfallDetailed estateFen
    [expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims]

/-- Global exact conservation for the 5-tier detailed bankruptcy distribution:
all individual creditor payouts across all five statutory tiers plus residual surplus
equal `estateFen` identically. -/
theorem bankruptcyArt43And113Detailed_conserved (estateFen : Nat)
    (expenses commonDebts employeeClaims taxClaims ordinaryClaims : List Nat) :
    let res := bankruptcyArt43And113Detailed estateFen
      expenses commonDebts employeeClaims taxClaims ordinaryClaims
    ExactRat.eqv ((ExactRat.sum res.tierPayouts.flatten).add (ExactRat.ofNat res.surplus))
      (ExactRat.ofNat estateFen) :=
  waterfallDetailed_conserved estateFen
    [expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims]

/-- Strict priority for Arts. 43(2) & 113(1): if any higher tier `i`'s exact payout sum is
strictly below its total demand, every individual creditor in every lower tier `j > i`
receives strictly `0`. -/
theorem bankruptcyArt43And113Detailed_strict_priority (estateFen : Nat)
    (expenses commonDebts employeeClaims taxClaims ordinaryClaims : List Nat)
    (i j : Nat) (hi : i < 5) (hj : j < 5) (hij : i < j)
    (hshort :
      ExactRat.lt
        (ExactRat.sum ((bankruptcyArt43And113Detailed estateFen
          expenses commonDebts employeeClaims taxClaims ordinaryClaims).tierPayouts[i]'(by
            unfold bankruptcyArt43And113Detailed; rw [waterfallDetailed_length]; exact hi)))
        (ExactRat.ofNat (sumNat ([expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims][i]'hi)))) :
    ∀ x ∈ (bankruptcyArt43And113Detailed estateFen
        expenses commonDebts employeeClaims taxClaims ordinaryClaims).tierPayouts[j]'(by
          unfold bankruptcyArt43And113Detailed; rw [waterfallDetailed_length]; exact hj),
      ExactRat.eqv x ExactRat.zero :=
  waterfallDetailed_strict_priority estateFen
    [expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims]
    i j hi hj hij hshort

/-- Contrapositive strict priority for Arts. 43(2) & 113(1): if any individual creditor in lower
tier `j` receives a strictly positive payout, every individual creditor in every senior tier
`i < j` receives their exact full claim. -/
theorem bankruptcyArt43And113Detailed_paid_implies_senior_full (estateFen : Nat)
    (expenses commonDebts employeeClaims taxClaims ordinaryClaims : List Nat)
    (i j : Nat) (hi : i < 5) (hj : j < 5) (hij : i < j)
    (hpos : ∃ x ∈ (bankruptcyArt43And113Detailed estateFen
        expenses commonDebts employeeClaims taxClaims ordinaryClaims).tierPayouts[j]'(by
          unfold bankruptcyArt43And113Detailed; rw [waterfallDetailed_length]; exact hj),
      ExactRat.lt ExactRat.zero x) :
    ∀ (k : Nat) (hk : k < ([expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims][i]'hi).length),
      ExactRat.eqv
        (((bankruptcyArt43And113Detailed estateFen
            expenses commonDebts employeeClaims taxClaims ordinaryClaims).tierPayouts[i]'(by
              unfold bankruptcyArt43And113Detailed; rw [waterfallDetailed_length]; exact hi))[k]'(by
                unfold bankruptcyArt43And113Detailed; rw [waterfallDetailed_tier_length]; exact hk))
        (ExactRat.ofNat (([expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims][i]'hi)[k]'hk)) :=
  waterfallDetailed_paid_implies_senior_full estateFen
    [expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims]
    i j hi hj hij hpos

/-- Within-tier exact rational proportionality for Arts. 43(3) & 113(2): for any tier `i` and any
two creditors `k₁, k₂` in tier `i`, `payout[k₁] * claim[k₂] ≡ payout[k₂] * claim[k₁]`. -/
theorem bankruptcyArt43And113Detailed_within_tier_proportional (estateFen : Nat)
    (expenses commonDebts employeeClaims taxClaims ordinaryClaims : List Nat)
    (i : Nat) (hi : i < 5)
    (k₁ k₂ : Nat)
    (hk₁ : k₁ < ([expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims][i]'hi).length)
    (hk₂ : k₂ < ([expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims][i]'hi).length) :
    ExactRat.eqv
      ((((bankruptcyArt43And113Detailed estateFen
          expenses commonDebts employeeClaims taxClaims ordinaryClaims).tierPayouts[i]'(by
            unfold bankruptcyArt43And113Detailed; rw [waterfallDetailed_length]; exact hi))[k₁]'(by
              unfold bankruptcyArt43And113Detailed; rw [waterfallDetailed_tier_length]; exact hk₁)).mul
        (ExactRat.ofNat (([expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims][i]'hi)[k₂]'hk₂)))
      ((((bankruptcyArt43And113Detailed estateFen
          expenses commonDebts employeeClaims taxClaims ordinaryClaims).tierPayouts[i]'(by
            unfold bankruptcyArt43And113Detailed; rw [waterfallDetailed_length]; exact hi))[k₂]'(by
              unfold bankruptcyArt43And113Detailed; rw [waterfallDetailed_tier_length]; exact hk₂)).mul
        (ExactRat.ofNat (([expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims][i]'hi)[k₁]'hk₁))) :=
  waterfallDetailed_within_tier_proportional estateFen
    [expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims]
    i hi k₁ k₂ hk₁ hk₂

/-- Per-creditor no-overpayment cap for Arts. 43 & 113: no individual creditor in any tier
receives more than their admitted claim. -/
theorem bankruptcyArt43And113Detailed_claim_capped (estateFen : Nat)
    (expenses commonDebts employeeClaims taxClaims ordinaryClaims : List Nat)
    (i : Nat) (hi : i < 5)
    (k : Nat) (hk : k < ([expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims][i]'hi).length) :
    ExactRat.le
      (((bankruptcyArt43And113Detailed estateFen
          expenses commonDebts employeeClaims taxClaims ordinaryClaims).tierPayouts[i]'(by
            unfold bankruptcyArt43And113Detailed; rw [waterfallDetailed_length]; exact hi))[k]'(by
              unfold bankruptcyArt43And113Detailed; rw [waterfallDetailed_tier_length]; exact hk))
      (ExactRat.ofNat (([expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims][i]'hi)[k]'hk)) :=
  waterfallDetailed_claim_capped estateFen
    [expenses, commonDebts, employeeClaims, taxClaims, ordinaryClaims]
    i hi k hk

/-! ## 3. Civil Code Art. 560 Two-Debt Allocation Bridge -/

private theorem payProRataExact_singleton_eqv (pool d : Nat) :
    ExactRat.eqv (ExactRat.ofNat (min pool d))
      ((payProRataExact (min pool (sumNat [d])) [d]).payouts[0]'(by simp [payProRataExact_length])) := by
  have hsum : sumNat [d] = d := by simp [sumNat]
  unfold payProRataExact
  dsimp only
  split
  · rename_i hpos
    simp only [ExactRat.eqv, ExactRat.ofNat, List.getElem_map, List.getElem_cons_zero, hsum]
    have hmin : min (min pool d) d = min pool d := Nat.min_eq_left (Nat.min_le_right _ _)
    rw [hmin, Nat.mul_one]
  · rename_i hneg
    have hd : d = 0 := by omega
    subst hd
    simp [ExactRat.eqv, ExactRat.ofNat, ExactRat.zero]

private theorem payProRataExact_pair_eqv (pool d1 d2 : Nat)
    (hden : 0 < if d1 + d2 = 0 then 1 else d1 + d2) :
    let paid := min pool (d1 + d2)
    let den := if d1 + d2 = 0 then 1 else d1 + d2
    let p := payProRataExact (min pool (sumNat [d1, d2])) [d1, d2]
    ExactRat.eqv ⟨paid * d1, den, hden⟩ (p.payouts[0]'(by simp [p, payProRataExact_length])) ∧
    ExactRat.eqv ⟨paid * d2, den, hden⟩ (p.payouts[1]'(by simp [p, payProRataExact_length])) := by
  have hsum : sumNat [d1, d2] = d1 + d2 := by simp [sumNat]
  by_cases hzero : d1 + d2 = 0
  · have hd1 : d1 = 0 := by omega
    have hd2 : d2 = 0 := by omega
    subst hd1 hd2
    simp [payProRataExact, sumNat, ExactRat.eqv, ExactRat.zero]
  · have hpos : 0 < d1 + d2 := by omega
    have hmin : min (min pool (d1 + d2)) (d1 + d2) = min pool (d1 + d2) :=
      Nat.min_eq_left (Nat.min_le_right _ _)
    dsimp only
    unfold payProRataExact
    simp only [hsum, hpos, ↓reduceDIte, ExactRat.eqv, List.getElem_map, List.getElem_cons_zero,
      List.getElem_cons_succ, hmin, hzero, ↓reduceIte, and_self]

/-- Exact rational pair extracted from the arithmetic core `ContractDebtAllocation.allocate`
matches `Allocation.waterfallDetailed` across all three `DebtOrder` branches (`.first`, `.second`,
and `.proportional`), together with identical unapplied surplus. Statutory gating under Civil Code
Art. 560 (insufficiency requirement, agreement precedence, and non-spillover on Art. 560(1) debtor
designation) remains enforced by `ContractDebtAllocation.allocationFor`. -/
theorem contractDebtAllocation_agrees_with_waterfallDetailed
    (order : DebtOrder) (paymentFen debt1Fen debt2Fen : Nat) :
    let alloc := ContractDebtAllocation.allocate order paymentFen debt1Fen debt2Fen
    let hdenPos := ContractDebtAllocation.allocation_denominator_positive order paymentFen debt1Fen debt2Fen
    let r1 : ExactRat := ⟨alloc.firstNum, alloc.denominator, hdenPos⟩
    let r2 : ExactRat := ⟨alloc.secondNum, alloc.denominator, hdenPos⟩
    match order with
    | .first =>
      let w := waterfallDetailed paymentFen [[debt1Fen], [debt2Fen]]
      ExactRat.eqv r1 ((w.tierPayouts[0]'(by simp [w, waterfallDetailed_length]))[0]'(by
        simp [w, waterfallDetailed_tier_length])) ∧
      ExactRat.eqv r2 ((w.tierPayouts[1]'(by simp [w, waterfallDetailed_length]))[0]'(by
        simp [w, waterfallDetailed_tier_length])) ∧
      alloc.unappliedFen = w.surplus
    | .second =>
      let w := waterfallDetailed paymentFen [[debt2Fen], [debt1Fen]]
      ExactRat.eqv r2 ((w.tierPayouts[0]'(by simp [w, waterfallDetailed_length]))[0]'(by
        simp [w, waterfallDetailed_tier_length])) ∧
      ExactRat.eqv r1 ((w.tierPayouts[1]'(by simp [w, waterfallDetailed_length]))[0]'(by
        simp [w, waterfallDetailed_tier_length])) ∧
      alloc.unappliedFen = w.surplus
    | .proportional =>
      let w := waterfallDetailed paymentFen [[debt1Fen, debt2Fen]]
      ExactRat.eqv r1 ((w.tierPayouts[0]'(by simp [w, waterfallDetailed_length]))[0]'(by
        simp [w, waterfallDetailed_tier_length])) ∧
      ExactRat.eqv r2 ((w.tierPayouts[0]'(by simp [w, waterfallDetailed_length]))[1]'(by
        simp [w, waterfallDetailed_tier_length])) ∧
      alloc.unappliedFen = w.surplus := by
  cases order with
  | first =>
    have hsum1 : sumNat [debt1Fen] = debt1Fen := by simp [sumNat]
    dsimp only [ContractDebtAllocation.allocate, waterfallDetailed, waterfallDetailedPayouts,
      List.getElem_cons_zero, List.getElem_cons_succ]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [ExactRat.ofNat] using payProRataExact_singleton_eqv paymentFen debt1Fen
    · have h := payProRataExact_singleton_eqv (paymentFen - min paymentFen (sumNat [debt1Fen])) debt2Fen
      simpa only [ExactRat.ofNat, hsum1] using h
    · simp only [sumNat, List.map]
      omega
  | second =>
    have hsum2 : sumNat [debt2Fen] = debt2Fen := by simp [sumNat]
    dsimp only [ContractDebtAllocation.allocate, waterfallDetailed, waterfallDetailedPayouts,
      List.getElem_cons_zero, List.getElem_cons_succ]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [ExactRat.ofNat] using payProRataExact_singleton_eqv paymentFen debt2Fen
    · have h := payProRataExact_singleton_eqv (paymentFen - min paymentFen (sumNat [debt2Fen])) debt1Fen
      simpa only [ExactRat.ofNat, hsum2] using h
    · simp only [sumNat, List.map]
      omega
  | proportional =>
    dsimp only [ContractDebtAllocation.allocate, waterfallDetailed, waterfallDetailedPayouts,
      List.getElem_cons_zero]
    have hden : 0 < if debt1Fen + debt2Fen = 0 then 1 else debt1Fen + debt2Fen := by
      split <;> omega
    have ⟨h1, h2⟩ := payProRataExact_pair_eqv paymentFen debt1Fen debt2Fen hden
    refine ⟨h1, h2, ?_⟩
    simp only [sumNat, List.map]
    omega

/-! ## 4. Company Law Arts. 210(1), 214(2) (+ 财资〔2025〕101号一（一）) & 225(1) Reserves Waterfall Bridge -/

/-- Company Law Art. 210(1) 50% registered-capital ceiling threshold coincides with `ceilDiv · 2`. -/
theorem company_halfRegCapitalCeilFen_eq_ceilDiv (regCap : Nat) :
    halfRegCapitalCeilFen regCap = ceilDiv regCap 2 := by
  unfold halfRegCapitalCeilFen ceilDiv
  simp

/-- Company Law Art. 210(1) 10% statutory-reserve accrual ceiling coincides with `ceilDiv · 10`. -/
theorem company_tenPctCeilFen_eq_ceilDiv (base : Nat) :
    tenPctCeilFen base = ceilDiv base 10 := by
  unfold tenPctCeilFen ceilDiv
  simp

/-- Tier capacities for Company Law Art. 214(2) (strict sequence `任意公积金 → 法定公积金 →
合规资本公积金` per 财政部财资〔2025〕101号一（一）) & Art. 225(1) simple reduction under `scope`. -/
def companyLossCoverTierCaps (inp : LossCoverInput) (scope : LossCoverScope) : List Nat :=
  let capTier := match scope with
    | .surplusReservesOnly => 0
    | .withEligibleCapReserve | .withSimpleReduction => inp.eligibleCapReserveFen
  let redTier := match scope with
    | .withSimpleReduction => inp.regCapitalFen - inp.minRemainingRegCapitalFen
    | .surplusReservesOnly | .withEligibleCapReserve => 0
  [inp.discReserveFen, inp.statReserveFen, capTier, redTier]

/-- Universal exact equivalence between `CompanyLaw.ReservesWaterfall.coverLossWaterfall`
(Art. 214(2) + 财资〔2025〕101号一（一） + Art. 225(1)) and `Allocation.waterfallTiers` across
all valid inputs and all three `LossCoverScope` modes. -/
theorem company_coverLossWaterfall_eq_allocation_waterfallTiers
    (inp : LossCoverInput) (scope : LossCoverScope) (res : LossCoverResult)
    (h : coverLossWaterfall inp scope = some res) :
    waterfallTiers inp.initialLossFen (companyLossCoverTierCaps inp scope) =
      [res.coveredByDisc, res.coveredByStat, res.coveredByCap, res.coveredBySimpleRed] ∧
    res.remLoss = inp.initialLossFen - sumNat (companyLossCoverTierCaps inp scope) := by
  unfold coverLossWaterfall at h
  split at h
  · cases h
  · cases h
    cases scope <;>
    · simp only [companyLossCoverTierCaps, waterfallTiers, sumNat]
      refine ⟨by simp, ?_⟩
      omega

/-! ## 5. Concrete Statutory Regression Suite -/

/-- Concrete multi-tier bankruptcy (with underfunded marginal tier), exact pro-rata, and
integer floor-rounding dust verification:
- Estate = 80,000 fen (800 yuan);
- Expenses = `[20,000]`, Common debts = `[10,000]`, Employee claims = `[30,000]`,
  Tax claims = `[10,000, 30,000]` (total 40,000; remaining budget = 20,000 → 50% pro-rata
  yielding exact `[5,000, 15,000]`), Ordinary claims = `[10,000, 20,000]` (receives exact `[0, 0]`);
- Estate = 100 fen split across three equal claims `[100, 100, 100]`:
  exact shares are `100/3` fen each (sum ≡ 100), while integer floor pays `[33, 33, 33]`
  with `roundingDust = 1 < 3` and `surplus = 0`. -/
theorem statutory_allocation_concrete_regression :
    let b := bankruptcyArt43And113Detailed 80_000 [20_000] [10_000] [30_000] [10_000, 30_000] [10_000, 20_000]
    let f := payProRataFloor 100 [100, 100, 100]
    let e := payProRataExact 100 [100, 100, 100]
    b.surplus = 0 ∧
    ExactRat.eqv (b.tierPayouts[3]![0]!) (ExactRat.ofNat 5_000) ∧
    ExactRat.eqv (b.tierPayouts[3]![1]!) (ExactRat.ofNat 15_000) ∧
    ExactRat.eqv (b.tierPayouts[4]![0]!) ExactRat.zero ∧
    ExactRat.eqv (b.tierPayouts[4]![1]!) ExactRat.zero ∧
    waterfallTiers 80_000 [20_000, 10_000, 30_000, 40_000, 30_000] =
      [20_000, 10_000, 30_000, 20_000, 0] ∧
    f = { payouts := [33, 33, 33], roundingDust := 1, surplus := 0 } ∧
    ExactRat.eqv (ExactRat.sum e.payouts) (ExactRat.ofNat 100) := by
  decide

end CnLaw.Semantics.StatutoryAllocation
