import CnLaw.Generated.Social.SocialInsuranceLaw

/-!
# 《社会保险法》（2018 年修正）第 62 条

同一用人单位、同一漏报期。金额输入均为整数分。补办后由征收机构按规定结算，
仅计算差额方向，不决定退还或抵扣的程序。已核实上月缴费额为零与无可用记录分开。
-/
namespace CnLaw.Semantics.SocialInsuranceAssessment

def source : Loc := ⟨Generated.SocialInsuranceLaw.sec_62, "", none⟩

theorem source_valid : source.valid = true := by decide

structure Case where
  /-- 用人单位未按规定申报应缴社会保险费数额，不能仅凭欠缴推断。 -/
  missedDeclaration : Option Bool := none
  /-- 缴费单位是否已补办该期申报手续。 -/
  refiled : Option Bool := none
  previousFen : Option Nat := none
  paidFen : Option Nat := none
  assessedFen : Option Nat := none

inductive Result where
  | review
  | outside
  /-- 十分之一分为单位，精确保留 11/10，不预设收款舍入规则。 -/
  | provisional (tenthsOfFen : Nat)
  | settled (refundOrCreditFen shortfallFen : Nat)
  deriving DecidableEq, Repr

def assess (c : Case) : Result :=
  match c.missedDeclaration with
  | none => .review
  | some false => .outside
  | some true =>
    match c.refiled with
    | none => .review
    | some false =>
      match c.previousFen with
      | none => .review
      | some p => .provisional (11 * p)
    | some true =>
      match c.paidFen, c.assessedFen with
      | some paid, some due => .settled (paid - due) (due - paid)
      | _, _ => .review

theorem review_iff (c : Case) :
    assess c = .review ↔ c.missedDeclaration = none ∨
      (c.missedDeclaration = some true ∧
        (c.refiled = none ∨ (c.refiled = some false ∧ c.previousFen = none) ∨
         (c.refiled = some true ∧ (c.paidFen = none ∨ c.assessedFen = none)))) := by
  unfold assess
  split <;> simp_all
  split <;> simp_all
  · cases h : c.previousFen <;> simp
  · cases h : c.paidFen <;> cases k : c.assessedFen <;> simp

theorem outside_iff (c : Case) :
    assess c = .outside ↔ c.missedDeclaration = some false := by
  unfold assess
  split <;> simp_all
  split <;> try simp
  all_goals split <;> simp

theorem provisional_exact (c : Case) (p : Nat) :
    assess { c with missedDeclaration := some true, refiled := some false,
                    previousFen := some p } = .provisional (11 * p) := by rfl

theorem zero_and_one_fen (c : Case) :
    let base := { c with missedDeclaration := some true, refiled := some false }
    assess { base with previousFen := some 0 } = .provisional 0 ∧
    assess { base with previousFen := some 1 } = .provisional 11 := by
  exact ⟨rfl, rfl⟩

theorem settlement_exact (c : Case) (paid due : Nat) :
    assess { c with missedDeclaration := some true, refiled := some true,
                    paidFen := some paid, assessedFen := some due } =
      .settled (paid - due) (due - paid) := by rfl

/-- 结算输出必有实缴与核定依据，实缴加补款等于核定额加多缴额，两个方向互斥。 -/
theorem settlement_balance (c : Case) (excess shortfall : Nat)
    (h : assess c = .settled excess shortfall) :
    ∃ paid due, c.paidFen = some paid ∧ c.assessedFen = some due ∧
      paid + shortfall = due + excess ∧ (excess = 0 ∨ shortfall = 0) := by
  unfold assess at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  · split at h <;> contradiction
  · split at h <;> try contradiction
    rename_i paid due hp hd
    injection h with he hs
    exact ⟨paid, due, hp, hd, by omega, by omega⟩

theorem settlement_boundaries (c : Case) (n : Nat) :
    let base := { c with missedDeclaration := some true, refiled := some true }
    assess { base with paidFen := some n, assessedFen := some n } = .settled 0 0 ∧
    assess { base with paidFen := some (n+1), assessedFen := some n } = .settled 1 0 ∧
    assess { base with paidFen := some n, assessedFen := some (n+1) } = .settled 0 1 := by
  simp [assess]

theorem overpaid_500_yuan :
    let c : Case := { missedDeclaration := some true, refiled := some false,
                      previousFen := some 1000000 }
    assess c = .provisional (1100000 * 10) ∧
    assess { c with refiled := some true, paidFen := some 1100000,
                    assessedFen := some 1050000 } = .settled 50000 0 := by decide

end CnLaw.Semantics.SocialInsuranceAssessment
