import CnLaw.Semantics.CivilCommercial.Company.CompanyLaw

/-! 《中华人民共和国公司法》（2023年修订，2024年7月1日起施行）第218–220条。
母公司付费吸收非全资子公司，子公司解散。双方净资产为正，均设股东会和董事会，
无特别制度介入。只检查本次合并的指定程序，不判断交易效力或其他审批。 -/
namespace CnLaw.Semantics.CompanyLaw.Absorption

/-- 母子关系已核实。用同一单位计量持股，类型排除零分母、无持股、全资和超额持股。 -/
structure Stake where
  held : Nat
  total : Nat
  positive : 0 < held
  partialHolding : held < total

/-- 母公司自身净资产与支付价款（分）。章程内容经外部核定，true 表示排除本款简化。 -/
structure Payment where
  assets : Nat
  price : Nat
  charterBars : Bool
  positiveAssets : 0 < assets
  paid : 0 < price

structure Eligibility where
  subsidiary : Bool
  parent : Bool
  deriving Repr, DecidableEq

def eligible (s : Stake) (p : Payment) : Eligibility :=
  ⟨decide (9 * s.total ≤ 10 * s.held), !p.charterBars && decide (10 * p.price ≤ p.assets)⟩

/-- 两笔交易可任意重组持股与付款条件，分别保留对应一方的结果。 -/
theorem recombine (s t : Stake) (p q : Payment) :
    eligible s q = ⟨(eligible s p).subsidiary, (eligible t q).parent⟩ := rfl

theorem all_combinations (sub par : Bool) :
    ∃ s p, eligible s p = ⟨sub, par⟩ := by
  refine ⟨⟨if sub then 9 else 8, 10, by split <;> decide, by split <;> decide⟩,
    ⟨10, if par then 1 else 2, false, by decide, by split <;> decide⟩, ?_⟩
  cases sub <;> cases par <;> decide

/-- 总份额任意时，增加一个单位恰好触发子公司豁免的充要条件。 -/
theorem stake_step (s t : Stake) (p : Payment)
    (same : t.total = s.total) (step : t.held = s.held + 1) :
    ((eligible s p).subsidiary = false ∧ (eligible t p).subsidiary = true) ↔
      10 * s.held < 9 * s.total ∧ 9 * s.total ≤ 10 * s.held + 10 := by
  simp [eligible]
  omega

theorem charter_exception (s : Stake) (p : Payment) :
    eligible s { p with charterBars := true } = ⟨(eligible s p).subsidiary, false⟩ := by
  simp [eligible]

/-- 即使净资产不能被十整除，最后一分也唯一确定。 -/
theorem last_fen (s : Stake) (p : Payment) :
    (eligible s p).parent = true ↔ p.charterBars = false ∧ p.price ≤ p.assets / 10 := by
  simp [eligible]
  omega

theorem one_fen_step (s : Stake) (p q : Payment) (same : q.assets = p.assets)
    (charter : q.charterBars = p.charterBars) (step : q.price = p.price + 1) :
    ((eligible s p).parent = true ∧ (eligible s q).parent = false) ↔
      p.charterBars = false ∧ p.price = p.assets / 10 := by
  rw [← Bool.not_eq_true, last_fen, last_fen, charter, same, step]
  cases p.charterBars <;> simp <;> omega

theorem both_limits (s : Stake) (p : Payment)
    (holding : 10 * s.held = 9 * s.total) (price : 10 * p.price = p.assets) :
    eligible s p = ⟨true, !p.charterBars⟩ := by
  simp [eligible, holding, price]

theorem add_price (s : Stake) (p q : Payment) (same : q.assets = p.assets)
    (limit : 10 * p.price = p.assets) (more : p.price < q.price) :
    eligible s q = ⟨(eligible s p).subsidiary, false⟩ := by
  simp [eligible, show ¬ 10 * q.price ≤ q.assets by omega]

/-- 各方分别以本方合并决议为起点。输入为已核实的履行事实，含法定期间调整。
公告须用报纸或国家企业信用信息公示系统。 -/
structure Procedure where
  shareholderResolution : Bool
  boardResolution : Bool
  notifiedWithin10Days : Bool
  publishedWithin30Days : Bool

def Procedure.passes (a : Procedure) (mayOmit : Bool) : Bool :=
  (a.shareholderResolution || (mayOmit && a.boardResolution)) &&
    a.notifiedWithin10Days && a.publishedWithin30Days

/-- 第219条第1款的两个保护项独立于子公司是否实际省去股东会决议。 -/
structure Protection where
  notifyOtherHolders : Bool
  fairPriceRequest : Bool
  deriving DecidableEq

def protection (s : Stake) (p : Payment) : Protection :=
  let applies := (eligible s p).subsidiary
  ⟨applies, applies⟩

theorem minority_iff (s : Stake) (p : Payment) :
    protection s p = ⟨true, true⟩ ↔ 9 * s.total ≤ 10 * s.held := by
  simp [protection, eligible]

/-- 第219条第3款及第220条通知公告的逐方检查。 -/
def procedures (s : Stake) (p : Payment) (sub par : Procedure) : Bool :=
  sub.passes (eligible s p).subsidiary && par.passes (eligible s p).parent

theorem omission_iff (a : Procedure) (mayOmit : Bool) (skipped : a.shareholderResolution = false) :
    a.passes mayOmit = true ↔ mayOmit = true ∧ a.boardResolution = true ∧
      a.notifiedWithin10Days = true ∧ a.publishedWithin30Days = true := by
  simp [Procedure.passes, skipped, and_assoc]

theorem resolution_taken (a : Procedure) (mayOmit : Bool) (taken : a.shareholderResolution = true) :
    a.passes mayOmit = true ↔ a.notifiedWithin10Days = true ∧ a.publishedWithin30Days = true := by
  simp [Procedure.passes, taken]

theorem creditors_both (s : Stake) (p : Payment) (sub par : Procedure)
    (ok : procedures s p sub par = true) :
    sub.notifiedWithin10Days = true ∧ sub.publishedWithin30Days = true ∧
    par.notifiedWithin10Days = true ∧ par.publishedWithin30Days = true := by
  simp only [procedures, Procedure.passes, Bool.and_eq_true] at ok
  exact ⟨ok.1.1.2, ok.1.2, ok.2.1.2, ok.2.2⟩

theorem both_skipped (s : Stake) (p : Payment) (sub par : Procedure)
    (hs : sub.shareholderResolution = false) (hp : par.shareholderResolution = false)
    (ok : procedures s p sub par = true) :
    sub.boardResolution = true ∧ par.boardResolution = true ∧ protection s p = ⟨true, true⟩ := by
  rw [procedures, Bool.and_eq_true, omission_iff sub _ hs, omission_iff par _ hp] at ok
  exact ⟨ok.1.2.1, ok.2.2.1, by simp [protection, ok.1.1]⟩

private def stake90 : Stake := ⟨9, 10, by decide, by decide⟩
private def atLimit : Payment := ⟨1000000000, 100000000, false, by decide, by decide⟩
private def plusYuan : Payment := ⟨1000000000, 100000100, false, by decide, by decide⟩
private def boardOnly : Procedure := ⟨false, true, true, true⟩

theorem example_yuan :
    eligible stake90 atLimit = ⟨true, true⟩ ∧ eligible stake90 plusYuan = ⟨true, false⟩ ∧
    procedures stake90 atLimit boardOnly boardOnly = true ∧
    procedures stake90 plusYuan boardOnly boardOnly = false := by decide

def demoOutput : IO Unit := do
  for p in [atLimit, plusYuan] do
    IO.println s!"公司法第219条 持股90% 净资产1000万元 支付{p.price / 100}元 豁免资格 {repr (eligible stake90 p)}"

end CnLaw.Semantics.CompanyLaw.Absorption
