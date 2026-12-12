import Init

/-!
# 《民法典》债权转让通知效力切换、从权利随附、抗辩延续与债务人抵销权核验（第 546–549 条）

本模块基于仓库已收录的 `corpus/civil_code_contracts.md`（合同编第一分编通则第六章"合同的变更和转让"，第 546–549 条），
对债权转让中通知的清偿对象切换效力与不可撤销性（第 546 条）、从权利随主债权转移及其不受未办理转移登记或未转移占有
影响（第 547 条）、债务人对让与人的抗辩向受让人的延续（第 548 条）以及债务人向受让人主张抵销的特别规则与抵销金额
守恒（第 549 条）进行正面核验。

## 模块分工与边界声明
- 同批 `CnLaw/Semantics/StatutoryOffset.lean` 核验《民法典》第 568–569 条的一般法定抵销（互负债务、标的物种类品质相同、
  均届清偿期等一般构成要件）；本模块核验的第 549 条是债权转让场景下债务人对受让人的特别抵销权，成立依据以第 549 条
  两项情形为限，不要求标的物种类相同。两模块条文互不重叠、功能互补。
- 既有 `CnLaw/Semantics/AssignedClaimSetoff.lean` 以"证据待核"接口（各项事实以 `Option` 承载、尚待外部核定）判断第 549 条
  抵销依据在证据核定后是否成立；本模块在转让事实与两笔债权均已核定的前提下建模第 546–549 条完整的转让通知效力链条，
  并对第 549 条给出到期比较悬崖与抵销金额守恒的精确算术刻画。两模块接口不同、法律结论一致（先于或同时到期可抵销、
  基于同一合同产生亦可），互为补充、无重复定义。
- `CnLaw/Semantics/MortgagePriority.lean` 与 `CnLaw/Semantics/SuretyshipContract.lean` 中出现的"债权转让"字样系各自
  未建模范围的负面声明（前者排除最高额抵押所担保债权转让时的处理，后者排除保证债权转让通知效力问题），与本模块无条文重叠。

## 建模口径与未建模范围声明
- 期间以自然整日序数（`Nat`）近似建模（整日算术近似，口径与 `CivilTimeLimits.lean`、`DivorceCoolingOff.lean` 一致）：
  `noticeArrivalDay = some d` 表示转让通知于第 `d` 日到达债务人；`noticeArrivalDay = none` 表示债权人未通知债务人。
- 金额以非负整数元（`Nat`）计量；是否通知、受让人是否同意撤销、从权利是否专属于债权人自身、是否办理转移登记或
  转移占有、抗辩是否存在、两笔债权是否基于同一合同，均以已核定事实（`Bool`）承载，其证明责任属外部核定。
- 本模块将"原债权人"与"让与人"作为同义简称使用（均指转让前的债权人）；"通知到达日"指转让通知到达债务人之日。
- 未建模范围：转让通知的形式与到达时点认定（第 137 条）、债权转让合同自身的效力与可撤销性、部分转让与多重转让的
  顺位处理、第 550 条因债权转让增加的履行费用负担、抵销权的行使方式及抵销通知的效力（第 568 条第 2 款）、
  债务人抗辩的具体类型与举证责任，均属外部核定，不在本模块建模。
-/

namespace CnLaw.Semantics.DebtAssignmentNotice

/-- 第 546 条清偿场景输入：`noticeArrivalDay` 为转让通知到达债务人之日（`none` 表示未通知债务人），
`paymentDay` 为债务人清偿之日，`paymentToOriginalCreditor` 表示清偿对象为原债权人（让与人）而非受让人。 -/
structure NoticePayment where
  noticeArrivalDay : Option Nat
  paymentDay : Nat
  paymentToOriginalCreditor : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 546 条第 1 款：“债权人转让债权，未通知债务人的，该转让对债务人不发生效力。”
据此，未通知债务人时，转让对债务人不发生效力，债务人的清偿对象仍为原债权人（让与人），向原债权人清偿
发生清偿效力；转让通知到达债务人后，债务人应当向受让人清偿，向原债权人清偿不再发生清偿效力。清偿对象
自通知到达之日（含当日）起切换为受让人。本判定针对向原债权人（让与人）的清偿；向受让人的清偿见
`paymentToAssigneeDischarges`。 -/
def paymentToAssignorDischarges (inp : NoticePayment) : Bool :=
  match inp.noticeArrivalDay with
  | none => true
  | some d => inp.paymentDay < d

/-- 《民法典》第 546 条第 1 款反向清偿对象规则：未通知或通知尚未到达时，转让对债务人不发生效力，
向受让人的清偿不发生清偿效力（债务人的清偿对象仍是原债权人）；通知到达后（含到达当日），受让人为清偿对象，
向受让人清偿发生清偿效力。 -/
def paymentToAssigneeDischarges (inp : NoticePayment) : Bool :=
  match inp.noticeArrivalDay with
  | none => false
  | some d => !(inp.paymentDay < d)

/-- 第 546 条第 2 款通知撤销场景：`assigneeConsent` 表示受让人是否同意撤销转让通知。 -/
structure RevocationAttempt where
  assigneeConsent : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 546 条第 2 款：“债权转让的通知不得撤销，但是经受让人同意的除外。”
受让人未同意的，撤销不发生效力；经受让人同意的，撤销发生效力。 -/
def revocationEffective (assigneeConsent : Bool) : Bool := assigneeConsent

/-- 第 547 条从权利取得场景输入：`claimTransferred` 表示主债权转让事实，`exclusiveToCreditor` 表示该从权利
专属于债权人自身，`transferRegistered` 表示已办理转移登记手续，`possessionTransferred` 表示已转移占有。 -/
structure AccessoryRight where
  claimTransferred : Bool
  exclusiveToCreditor : Bool
  transferRegistered : Bool
  possessionTransferred : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 547 条第 1 款：“债权人转让债权的，受让人取得与债权有关的从权利，但是该从权利专属于债权人自身的除外。”
第 2 款：“受让人取得从权利不因该从权利未办理转移登记手续或者未转移占有而受到影响。”据此，主债权转让且该从权利
不专属于债权人自身的，受让人取得该从权利；是否办理转移登记手续或转移占有均不影响取得。 -/
def accessoryAcquired (inp : AccessoryRight) : Bool :=
  inp.claimTransferred && !inp.exclusiveToCreditor

/-- 第 548 条抗辩延续场景输入：`noticeReceived` 表示债务人是否已接到债权转让通知，
`defenseAgainstAssignor` 表示债务人是否对让与人享有抗辩事由。 -/
structure DebtorDefense where
  noticeReceived : Bool
  defenseAgainstAssignor : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 548 条：“债务人接到债权转让通知后，债务人对让与人的抗辩，可以向受让人主张。”
据此，债务人接到转让通知且对让与人有抗辩事由的，该抗辩可以向受让人主张（抗辩事由随债权转移）；
未接到通知或并无对让与人的抗辩事由的，不产生向受让人主张该项抗辩的依据。 -/
def canAssertDefenseAgainstAssignee (inp : DebtorDefense) : Bool :=
  inp.noticeReceived && inp.defenseAgainstAssignor

/-- 第 549 条抵销场景输入：`debtorClaimDueDay` 为债务人对让与人的债权的到期日，`transferredClaimDueDay`
为转让债权的到期日，`sameContract` 表示债务人的债权与转让的债权是否基于同一合同产生。 -/
structure SetoffWindow where
  debtorClaimDueDay : Nat
  transferredClaimDueDay : Nat
  sameContract : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 549 条：“有下列情形之一的，债务人可以向受让人主张抵销：（一）债务人接到债权转让通知时，债务人对让与人享有债权，且债务人的债权先于转让的债权到期或者同时到期；（二）债务人的债权与转让的债权是基于同一合同产生。”
债务人对让与人享有债权这一前提视为已核定事实；本判定刻画两项情形下的到期比较悬崖：
债务人的债权先于或同时于转让债权到期，或两笔债权基于同一合同产生的，债务人可以向受让人主张抵销。 -/
def canAssertSetoffAgainstAssignee (w : SetoffWindow) : Bool :=
  w.debtorClaimDueDay ≤ w.transferredClaimDueDay || w.sameContract

/-- 第 549 条抵销金额：具备第 549 条情形的，抵销额为债务人对让与人的债权额与转让债权额两者中的较小者；
不具备第 549 条任一情形的，不发生抵销，转让债权全额存续。 -/
def setoffExtinguishedAmount (myDebt assignedDebt : Nat) (w : SetoffWindow) : Nat :=
  if canAssertSetoffAgainstAssignee w then min myDebt assignedDebt else 0

/-- 抵销后债务人对让与人的债权余额（未被抵销部分仍按原债权债务关系主张）。 -/
def remainingDebtorClaim (myDebt assignedDebt : Nat) (w : SetoffWindow) : Nat :=
  myDebt - setoffExtinguishedAmount myDebt assignedDebt w

/-- 抵销后债务人尚欠受让人的转让债权余额。 -/
def remainingAssignedDebt (myDebt assignedDebt : Nat) (w : SetoffWindow) : Nat :=
  assignedDebt - setoffExtinguishedAmount myDebt assignedDebt w

/-- 反空洞锚定理（`decide` 数字锚 #1）：第 546 条清偿对象切换悬崖。通知于第 100 日到达：
第 99 日（到达前）向原债权人清偿仍有效、向受让人清偿不发生清偿效力；第 100 日（到达当日）起切换，
向原债权人清偿不再有效、应向受让人清偿；未通知时向原债权人清偿有效。 -/
theorem art546_payment_switch_concrete :
    paymentToAssignorDischarges ⟨some 100, 99, true⟩ = true ∧
    paymentToAssignorDischarges ⟨some 100, 100, true⟩ = false ∧
    paymentToAssignorDischarges ⟨some 100, 101, true⟩ = false ∧
    paymentToAssigneeDischarges ⟨some 100, 99, false⟩ = false ∧
    paymentToAssigneeDischarges ⟨some 100, 100, false⟩ = true ∧
    paymentToAssigneeDischarges ⟨some 100, 101, false⟩ = true ∧
    paymentToAssignorDischarges ⟨none, 99, true⟩ = true ∧
    paymentToAssigneeDischarges ⟨none, 99, true⟩ = false := by
  decide

/-- 规格定理：未通知债务人时转让对债务人不发生效力（显式 `none` 分支）——向原债权人清偿有效，
向受让人清偿不发生清偿效力。 -/
theorem art546_no_notice_payment_to_assignor_effective (pay : Nat) :
    paymentToAssignorDischarges ⟨none, pay, true⟩ = true ∧
    paymentToAssigneeDischarges ⟨none, pay, true⟩ = false := by
  constructor <;> rfl

/-- 规格定理：通知到达前（清偿日早于到达日），债务人向原债权人清偿有效，向受让人清偿不发生清偿效力。 -/
theorem art546_before_arrival_payment_to_assignor_effective (d pay : Nat) (h : pay < d) :
    paymentToAssignorDischarges ⟨some d, pay, true⟩ = true ∧
    paymentToAssigneeDischarges ⟨some d, pay, true⟩ = false := by
  constructor
  · simp only [paymentToAssignorDischarges, decide_eq_true h]
  · simp only [paymentToAssigneeDischarges, decide_eq_true h, Bool.not_true]

/-- 规格定理：通知到达后（含到达当日），债务人应当向受让人清偿——向原债权人清偿不再发生清偿效力，
向受让人清偿发生清偿效力。 -/
theorem art546_on_or_after_arrival_must_pay_assignee (d pay : Nat) (h : d ≤ pay) :
    paymentToAssignorDischarges ⟨some d, pay, true⟩ = false ∧
    paymentToAssigneeDischarges ⟨some d, pay, false⟩ = true := by
  constructor
  · simp only [paymentToAssignorDischarges, decide_eq_false (Nat.not_lt.mpr h)]
  · simp only [paymentToAssigneeDischarges, decide_eq_false (Nat.not_lt.mpr h), Bool.not_false]

/-- 规格定理：第 546 条第 2 款通知不可撤销的充要条件——未经受让人同意的撤销不发生效力，经受让人同意的撤销发生效力。 -/
theorem art546_notice_irrevocable_iff (consent : Bool) :
    revocationEffective consent = true ↔ consent = true := by
  cases consent <;> simp [revocationEffective]

/-- 反空洞锚定理（`decide` 数字锚 #2）：第 546 条第 2 款通知撤销双向分支——受让人不同意则撤销无效，经同意则有效。 -/
theorem art546_notice_irrevocable_concrete :
    revocationEffective false = false ∧ revocationEffective true = true := by
  decide

/-- 规格定理：第 547 条从权利取得的充要条件——主债权转让且该从权利不专属于债权人自身时受让人取得从权利。 -/
theorem art547_accessory_acquired_iff (inp : AccessoryRight) :
    accessoryAcquired inp = true ↔
      inp.claimTransferred = true ∧ inp.exclusiveToCreditor = false := by
  cases inp with
  | mk t e r p =>
      cases t <;> cases e <;> simp [accessoryAcquired]

/-- 反空洞全称锚定理：第 547 条第 2 款登记/占有非阻碍——未办理转移登记手续且未转移占有的，受让人仍取得从权利
（取得与否与两项手续状态无关）。 -/
theorem art547_registration_possession_non_blocking (reg poss : Bool) :
    accessoryAcquired ⟨true, false, reg, poss⟩ = true := by
  cases reg <;> cases poss <;> rfl

/-- 反空洞锚定理（`decide` 数字锚 #3）：第 547 条核心分支——未登记且未占有仍取得从权利（第 547 条第 2 款）、
专属于债权人自身的除外、主债权未转让则无取得。 -/
theorem art547_accessory_concrete :
    accessoryAcquired ⟨true, false, false, false⟩ = true ∧
    accessoryAcquired ⟨true, true, true, true⟩ = false ∧
    accessoryAcquired ⟨false, false, false, false⟩ = false := by
  decide

/-- 规格定理：第 548 条抗辩延续的充要条件——债务人接到通知且对让与人有抗辩事由的，可以向受让人主张；
两者缺一即不产生。 -/
theorem art548_defense_continuation_iff (inp : DebtorDefense) :
    canAssertDefenseAgainstAssignee inp = true ↔
      inp.noticeReceived = true ∧ inp.defenseAgainstAssignor = true := by
  cases inp with
  | mk n d =>
      cases n <;> cases d <;> simp [canAssertDefenseAgainstAssignee]

/-- 反空洞锚定理（`decide` 数字锚 #4）：第 548 条抗辩延续双向分支——接到通知且有抗辩事由的可以向受让人主张；
无抗辩事由或未接到通知的均不能。 -/
theorem art548_defense_concrete :
    canAssertDefenseAgainstAssignee ⟨true, true⟩ = true ∧
    canAssertDefenseAgainstAssignee ⟨true, false⟩ = false ∧
    canAssertDefenseAgainstAssignee ⟨false, true⟩ = false := by
  decide

/-- 规格定理：第 549 条第（一）项——债务人的债权先于或同时于转让债权到期时，可以向受让人主张抵销。 -/
theorem art549_earlier_or_same_due_allows_setoff (w : SetoffWindow)
    (h : w.debtorClaimDueDay ≤ w.transferredClaimDueDay) :
    canAssertSetoffAgainstAssignee w = true := by
  simp only [canAssertSetoffAgainstAssignee, decide_eq_true h, Bool.true_or]

/-- 规格定理：第 549 条第（二）项——两笔债权基于同一合同产生的，即使债务人的债权晚于转让债权到期，
仍可以向受让人主张抵销。 -/
theorem art549_same_contract_allows_later_due_setoff (w : SetoffWindow)
    (h : w.sameContract = true) :
    canAssertSetoffAgainstAssignee w = true := by
  simp only [canAssertSetoffAgainstAssignee, h, Bool.or_true]

/-- 规格定理：债务人的债权晚于转让债权到期且两笔债权并非基于同一合同产生的，不能向受让人主张抵销。 -/
theorem art549_later_due_without_same_contract_bars_setoff (w : SetoffWindow)
    (h : w.transferredClaimDueDay < w.debtorClaimDueDay)
    (hs : w.sameContract = false) :
    canAssertSetoffAgainstAssignee w = false := by
  simp only [canAssertSetoffAgainstAssignee, decide_eq_false (Nat.not_le.mpr h), hs, Bool.or_false]

/-- 规格定理：第 549 条抵销依据的充要刻画。 -/
theorem art549_setoff_gate_iff (w : SetoffWindow) :
    canAssertSetoffAgainstAssignee w = true ↔
      w.debtorClaimDueDay ≤ w.transferredClaimDueDay ∨ w.sameContract = true := by
  simp only [canAssertSetoffAgainstAssignee, Bool.or_eq_true, decide_eq_true_eq]

/-- 反空洞锚定理（`decide` 数字锚 #5）：第 549 条到期比较三态悬崖与同一合同例外——先于到期（第 99 日对
第 100 日）或同时到期（第 100 日对第 100 日）可抵销；晚于到期（第 101 日对第 100 日）且非同一合同不可抵销；
两笔债权基于同一合同产生的，即使晚于到期亦可抵销。 -/
theorem art549_setoff_concrete_threestate :
    canAssertSetoffAgainstAssignee ⟨99, 100, false⟩ = true ∧
    canAssertSetoffAgainstAssignee ⟨100, 100, false⟩ = true ∧
    canAssertSetoffAgainstAssignee ⟨101, 100, false⟩ = false ∧
    canAssertSetoffAgainstAssignee ⟨101, 100, true⟩ = true := by
  decide

/-- 全称守恒定理：第 549 条抵销金额守恒——可以抵销的，抵销额为债务人对让与人的债权额与转让债权额中较小者，
抵销额不超过任一债权额，且债务人对让与人的债权余额与抵销额之和恒等于其对让与人的债权额、欠受让人的转让
债权余额与抵销额之和恒等于转让债权额；不具备第 549 条情形的，抵销额为零。 -/
theorem art549_setoff_amount_conserved (myDebt assignedDebt : Nat) (w : SetoffWindow) :
    setoffExtinguishedAmount myDebt assignedDebt w ≤ myDebt ∧
    setoffExtinguishedAmount myDebt assignedDebt w ≤ assignedDebt ∧
    remainingDebtorClaim myDebt assignedDebt w +
        setoffExtinguishedAmount myDebt assignedDebt w = myDebt ∧
    remainingAssignedDebt myDebt assignedDebt w +
        setoffExtinguishedAmount myDebt assignedDebt w = assignedDebt := by
  simp only [setoffExtinguishedAmount, remainingDebtorClaim, remainingAssignedDebt]
  split
  · exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _, by omega, by omega⟩
  · omega

/-- 规格定理：不具备第 549 条情形的（晚于到期且非同一合同），不发生抵销——转让债权全额存续，
债务人对让与人的债权不受影响。 -/
theorem art549_no_setoff_without_eligibility (myDebt assignedDebt : Nat) (w : SetoffWindow)
    (h : canAssertSetoffAgainstAssignee w = false) :
    setoffExtinguishedAmount myDebt assignedDebt w = 0 ∧
    remainingDebtorClaim myDebt assignedDebt w = myDebt ∧
    remainingAssignedDebt myDebt assignedDebt w = assignedDebt := by
  have hv : setoffExtinguishedAmount myDebt assignedDebt w = 0 := by
    simp only [setoffExtinguishedAmount, h]
    rfl
  exact ⟨hv, by rw [remainingDebtorClaim, hv]; omega,
    by rw [remainingAssignedDebt, hv]; omega⟩

/-- 反空洞锚定理（`decide` 数字锚 #6）：第 549 条抵销金额算例——债务人对让与人享有 400,000 元债权、
转让债权 250,000 元：先于到期（第 99 日对第 100 日）可抵销，抵销 250,000 元，债务人对让与人的债权余
150,000 元、对受让人的债务清零；晚于到期（第 101 日对第 100 日）且非同一合同，不发生抵销，转让债权
250,000 元全额存续。 -/
theorem art549_setoff_amount_concrete :
    setoffExtinguishedAmount 400000 250000 ⟨99, 100, false⟩ = 250000 ∧
    remainingDebtorClaim 400000 250000 ⟨99, 100, false⟩ = 150000 ∧
    remainingAssignedDebt 400000 250000 ⟨99, 100, false⟩ = 0 ∧
    setoffExtinguishedAmount 400000 250000 ⟨101, 100, false⟩ = 0 ∧
    remainingDebtorClaim 400000 250000 ⟨101, 100, false⟩ = 400000 ∧
    remainingAssignedDebt 400000 250000 ⟨101, 100, false⟩ = 250000 := by
  decide

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 546–549 条锚点算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第546-549条债权转让通知效力切换、从权利随附、抗辩延续与债务人抵销"
  IO.println s!"    - 第546条通知第100日到达: 第99/100/101日向原债权人清偿有效为: {CnLaw.Semantics.DebtAssignmentNotice.paymentToAssignorDischarges ⟨some 100, 99, true⟩}/{CnLaw.Semantics.DebtAssignmentNotice.paymentToAssignorDischarges ⟨some 100, 100, true⟩}/{CnLaw.Semantics.DebtAssignmentNotice.paymentToAssignorDischarges ⟨some 100, 101, true⟩} | 未通知时: {CnLaw.Semantics.DebtAssignmentNotice.paymentToAssignorDischarges ⟨none, 99, true⟩}"
  IO.println s!"    - 第546条通知撤销: 未经受让人同意={CnLaw.Semantics.DebtAssignmentNotice.revocationEffective false} 经同意={CnLaw.Semantics.DebtAssignmentNotice.revocationEffective true}"
  IO.println s!"    - 第547条从权利: 未登记未占有仍取得={CnLaw.Semantics.DebtAssignmentNotice.accessoryAcquired ⟨true, false, false, false⟩} 专属性质除外={CnLaw.Semantics.DebtAssignmentNotice.accessoryAcquired ⟨true, true, true, true⟩}"
  IO.println s!"    - 第548条抗辩延续: 接通知且有抗辩={CnLaw.Semantics.DebtAssignmentNotice.canAssertDefenseAgainstAssignee ⟨true, true⟩} 无抗辩事由={CnLaw.Semantics.DebtAssignmentNotice.canAssertDefenseAgainstAssignee ⟨true, false⟩}"
  IO.println s!"    - 第549条抵销: 99对100日可抵={CnLaw.Semantics.DebtAssignmentNotice.canAssertSetoffAgainstAssignee ⟨99, 100, false⟩} 101对100日不可={CnLaw.Semantics.DebtAssignmentNotice.canAssertSetoffAgainstAssignee ⟨101, 100, false⟩} 同一合同可抵={CnLaw.Semantics.DebtAssignmentNotice.canAssertSetoffAgainstAssignee ⟨101, 100, true⟩}; 40万对25万先于到期抵销25万、余15万: {CnLaw.Semantics.DebtAssignmentNotice.setoffExtinguishedAmount 400000 250000 ⟨99, 100, false⟩}/{CnLaw.Semantics.DebtAssignmentNotice.remainingDebtorClaim 400000 250000 ⟨99, 100, false⟩}"

end CnLaw.Semantics.DebtAssignmentNotice
