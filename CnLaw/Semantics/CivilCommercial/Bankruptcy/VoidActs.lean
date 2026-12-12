import Init.Omega

/-!
# CnLaw.Semantics.BankruptcyVoidActs — 《企业破产法》第 33–34 条破产无效行为与管理人追回权语义建模与守恒证明

本模块对《中华人民共和国企业破产法》（2006 年 8 月 27 日通过，2007 年 6 月 1 日起施行）
第三十三条、第三十四条及第一百二十八条中涉及债务人财产的绝对无效行为、不受受理前追溯期间限制的性质、
管理人财产追回权、破产财产回填守恒以及损害债权人利益时的责任人员赔偿责任进行形式化建模。
计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；日期以日序号自然数表示；
未核定财产数额以 `Option Nat` 表示，不静默归零。

1. **第 33 条绝对无效行为的构成要件与不受追溯期限限制**（第 33 条）：
   行为须涉及债务人财产，且属于“为逃避债务而隐匿、转移财产”或者“虚构债务或者承认不真实的债务”；
   未涉及债务人财产，或者非为逃避债务的正常财产处分，不依第 33 条认定无效。
   与第 31 条（受理前一年）、第 32 条（受理前六个月）可撤销行为不同，第 33 条无效行为自始无效，
   不因行为发生日距离破产申请受理日超过一年或更长时间而豁免。
   具体算例：在破产申请受理日前 1,000 日为逃避债务转移债务人财产 2,000,000 元，仍属第 33 条无效行为且可全额追回 2,000,000 元；
   同一转移行为若并非为逃避债务，则不依第 33 条无效（依第 33 条可追回额为 0 元）。
2. **第 34 条管理人追回权与破产财产回填守恒**（第 34 条）：
   因第 33 条无效行为取得债务人财产的，管理人有权追回；取得财产数额未核定时保持 `none`，不静默归零。
   追回执行后，追回后的债务人财产总额与相对人仍留存数额之和恒等于追回前财产与涉案取得财产之和。
3. **第 128 条责任人员赔偿责任**（第 128 条）：
   债务人实施第 33 条规定的行为且损害债权人利益的，债务人的法定代表人和其他直接责任人员依法承担赔偿责任；
   未损害债权人利益或不构成第 33 条无效行为时，不触发第 128 条针对第 33 条行为的赔偿责任。

建模边界：本模块与既有 `Bankruptcy/Basic.lean`（第 31、32 条可撤销行为）条文正交、分工互补；
不建模“为逃避债务”主观恶意的举证责任与事实认定、虚构债务的会计审计事实、
第 123 条破产程序终结后二年内追加分配以及民事执行回转程序——上述裁量事实由审理者认定。
-/

namespace CnLaw.Semantics.BankruptcyVoidActs

/-! ## 一、第 33 条涉及债务人财产的无效行为分类 -/

/-- 涉及债务人财产的行为类型（第 33 条）：
    “涉及债务人财产的下列行为无效：”
    “（一）为逃避债务而隐匿、转移财产的；”
    “（二）虚构债务或者承认不真实的债务的。” -/
inductive DebtorPropertyActKind where
  | concealOrTransfer (forDebtEvasion : Bool)
  | fabricateDebt
  | acknowledgeUntrueDebt
  | normalDisposition
  deriving Repr, DecidableEq

/-- 涉案行为完整记录（含发生日与破产申请受理日，用于核验第 33 条不受受理前追溯期限制）。 -/
structure VoidActRecord where
  involvesDebtorProperty : Bool
  kind : DebtorPropertyActKind
  actDay : Nat
  acceptanceDay : Nat
  deriving Repr, DecidableEq

/-- 判定行为是否属于《企业破产法》第 33 条规定的无效行为（自始无效，与发生日距受理日长短无关）。 -/
def isVoidAct (r : VoidActRecord) : Bool :=
  if !r.involvesDebtorProperty then
    false
  else
    match r.kind with
    | .concealOrTransfer true => true
    | .concealOrTransfer false => false
    | .fabricateDebt => true
    | .acknowledgeUntrueDebt => true
    | .normalDisposition => false

/-! ## 二、第 34 条管理人追回权与破产财产回填守恒 -/

/-- 第 34 条管理人是否享有因第 33 条无效行为而产生的追回权：
    “因本法第三十一条、第三十二条或者第三十三条规定的行为而取得的债务人的财产，管理人有权追回。” -/
def administratorHasRecoveryRight (r : VoidActRecord) : Bool :=
  isVoidAct r

/-- 核定依第 34 条应追回的债务人财产数额（单位：分）；涉案财产数额未核定时保持 `none`，不静默归零。 -/
def recoverableAmountFen (r : VoidActRecord) (acquiredPropertyFen : Option Nat) : Option Nat :=
  match acquiredPropertyFen with
  | none => none
  | some v => if isVoidAct r then some v else some 0

/-- 追回执行后的破产财产与相对人留存状态（单位：分）。 -/
structure EstateRestoration where
  estateAfterFen : Nat
  transfereeRetainedFen : Nat
  deriving Repr, DecidableEq

/-- 执行追回并计算破产财产回填结果（实际追回额不超过涉案取得财产额）。 -/
def applyRecovery (estateBeforeFen acquiredFen actualRecoveredFen : Nat) : EstateRestoration :=
  let eff := min acquiredFen actualRecoveredFen
  { estateAfterFen := estateBeforeFen + eff
    transfereeRetainedFen := acquiredFen - eff }

/-! ## 三、第 128 条直接责任人员赔偿责任 -/

/-- 第 128 条法定代表人和其他直接责任人员赔偿责任判定：
    “债务人有本法第三十一条、第三十二条、第三十三条规定的行为，损害债权人利益的，债务人的法定代表人和其他直接责任人员依法承担赔偿责任。” -/
def responsiblePersonnelLiable (r : VoidActRecord) (harmsCreditorInterests : Bool) : Bool :=
  isVoidAct r && harmsCreditorInterests

/-! ## 四、公开定理 -/

/-- 第 33 条：不涉及债务人财产的行为，不依第 33 条认定无效。 -/
theorem art33_requires_debtor_property (r : VoidActRecord) (h : r.involvesDebtorProperty = false) :
    isVoidAct r = false := by
  simp [isVoidAct, h]

/-- 第 33 条第 1 项：涉及债务人财产且为逃避债务而隐匿、转移财产的，行为无效。 -/
theorem art33_item1_conceal_transfer_evasion_void (actDay accDay : Nat) :
    isVoidAct ⟨true, .concealOrTransfer true, actDay, accDay⟩ = true := by
  rfl

/-- 第 33 条第 1 项：隐匿或转移行为非为逃避债务的，不依第 33 条认定无效。 -/
theorem art33_item1_without_evasion_not_void (inv : Bool) (actDay accDay : Nat) :
    isVoidAct ⟨inv, .concealOrTransfer false, actDay, accDay⟩ = false := by
  cases inv <;> rfl

/-- 第 33 条第 2 项：涉及债务人财产而虚构债务的，行为无效。 -/
theorem art33_item2_fabricated_debt_void (actDay accDay : Nat) :
    isVoidAct ⟨true, .fabricateDebt, actDay, accDay⟩ = true := by
  rfl

/-- 第 33 条第 2 项：涉及债务人财产而承认不真实债务的，行为无效。 -/
theorem art33_item2_untrue_debt_void (actDay accDay : Nat) :
    isVoidAct ⟨true, .acknowledgeUntrueDebt, actDay, accDay⟩ = true := by
  rfl

/-- 第 33 条时间不变性：第 33 条无效行为不受破产申请受理前一年或六个月期间限制，无论发生日与受理日相距多久结果恒不变。 -/
theorem art33_no_lookback_period_limit
    (inv : Bool) (k : DebtorPropertyActKind) (d1 a1 d2 a2 : Nat) :
    isVoidAct ⟨inv, k, d1, a1⟩ = isVoidAct ⟨inv, k, d2, a2⟩ := by
  cases inv <;> cases k <;> rfl

/-- 第 34 条：构成第 33 条无效行为的，管理人享有追回权。 -/
theorem art34_void_act_triggers_recovery (r : VoidActRecord) (h : isVoidAct r = true) :
    administratorHasRecoveryRight r = true := by
  simp [administratorHasRecoveryRight, h]

/-- 第 34 条：不构成第 33 条无效行为的，不产生基于第 33 条的追回权。 -/
theorem art34_non_void_no_art33_recovery (r : VoidActRecord) (h : isVoidAct r = false) :
    administratorHasRecoveryRight r = false := by
  simp [administratorHasRecoveryRight, h]

/-- 第 34 条：构成第 33 条无效行为且涉案财产数额已核定时，应全额追回该财产。 -/
theorem art34_recovery_amount_exact (r : VoidActRecord) (v : Nat) (h : isVoidAct r = true) :
    recoverableAmountFen r (some v) = some v := by
  simp [recoverableAmountFen, h]

/-- 第 34 条：不构成第 33 条无效行为且涉案财产数额已核定时，依第 33 条可追回额为 0 分。 -/
theorem art34_non_void_recovery_zero (r : VoidActRecord) (v : Nat) (h : isVoidAct r = false) :
    recoverableAmountFen r (some v) = some 0 := by
  simp [recoverableAmountFen, h]

/-- 第 34 条：涉案取得财产数额未核定时，追回结果保持 `none`，不静默归零。 -/
theorem art34_unspecified_property_preserves_none (r : VoidActRecord) :
    recoverableAmountFen r none = none := by
  rfl

/-- 第 34 条财产守恒：追回后债务人财产总额与相对人仍留存数额之和恒等于追回前财产与涉案取得财产之和。 -/
theorem art34_estate_restoration_conservation (estateBefore acquired actualRecovered : Nat) :
    let res := applyRecovery estateBefore acquired actualRecovered
    res.estateAfterFen + res.transfereeRetainedFen = estateBefore + acquired := by
  simp [applyRecovery]
  omega

/-- 第 128 条：法定代表人和其他直接责任人员承担赔偿责任，当且仅当构成第 33 条无效行为且损害债权人利益。 -/
theorem art128_responsible_personnel_liability (r : VoidActRecord) (harms : Bool) :
    responsiblePersonnelLiable r harms = true ↔ isVoidAct r = true ∧ harms = true := by
  simp [responsiblePersonnelLiable]

/-- 第 128 条：未损害债权人利益时，不触发第 128 条直接责任人员赔偿责任。 -/
theorem art128_no_harm_no_personal_liability (r : VoidActRecord) :
    responsiblePersonnelLiable r false = false := by
  simp [responsiblePersonnelLiable]

/-- 具体算例（第 33 条、第 34 条）：受理日前 1,000 日为逃避债务转移财产 2,000,000 元仍无效且可全额追回 200,000,000 分；
    非为逃避债务则依第 33 条不无效（追回 0 分）；虚构与承认不真实债务均无效；未核定财产保持 `none`。 -/
theorem art33_34_evasion_and_no_lookback_concrete :
    let evasionOld : VoidActRecord := ⟨true, .concealOrTransfer true, 100, 1100⟩
    let nonEvasion : VoidActRecord := ⟨true, .concealOrTransfer false, 100, 1100⟩
    let fabricated : VoidActRecord := ⟨true, .fabricateDebt, 50, 2000⟩
    let untrueDebt : VoidActRecord := ⟨true, .acknowledgeUntrueDebt, 50, 2000⟩
    isVoidAct evasionOld = true ∧
    recoverableAmountFen evasionOld (some 200000000) = some 200000000 ∧
    isVoidAct nonEvasion = false ∧
    recoverableAmountFen nonEvasion (some 200000000) = some 0 ∧
    isVoidAct fabricated = true ∧
    isVoidAct untrueDebt = true ∧
    recoverableAmountFen evasionOld none = none := by
  decide

/-- 具体算例（第 34 条、第 128 条）：追回前破产财产 5,000,000 元、全额追回 2,000,000 元后破产财产增至 7,000,000 元且相对人留存 0 元；
    损害债权人利益时直接责任人员须承担赔偿责任，无损害则不触发。 -/
theorem art34_128_restoration_and_liability_concrete :
    let evasionAct : VoidActRecord := ⟨true, .concealOrTransfer true, 100, 1100⟩
    applyRecovery 500000000 200000000 200000000 = ⟨700000000, 0⟩ ∧
    responsiblePersonnelLiable evasionAct true = true ∧
    responsiblePersonnelLiable evasionAct false = false := by
  decide

/-- 演示输出。 -/
def demoOutput : IO Unit := do
  IO.println "=== 企业破产法无效行为与管理人追回权（第 33、34、128 条） ==="
  let r := applyRecovery 500000000 200000000 200000000
  IO.println s!"追回后破产财产（分）: {r.estateAfterFen}, 相对人留存（分）: {r.transfereeRetainedFen}"

end CnLaw.Semantics.BankruptcyVoidActs
