import Init

/-!
# CnLaw.Semantics.UnauthorizedAgencyTriple — 《民法典》第 171 条无权代理三段悬崖语义建模、追认/撤销竞合守恒证明与漏洞证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）总则编代理节
第一百七十一条（语料 `corpus/civil_code_general.md` 第 629–635 行），对无权代理的效力待定、三十日催告期、
追认前善意撤销以及未被追认时的赔偿责任进行 Lean 4 正面核验。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；日期以日序号自然数表示；期间口径与
`CivilTimeLimits.lean` 一致（次日起算、闭区间）。第 171 条第 2 款的三十日窗口依《民法典》第 201 条第 1 款
“开始的当日不计入，自下一日开始计算”，以收到通知之日加 30 日为最后可追认日（即表达日 e 与收到日 d 满足
e ≤ d + 30），自届满次日起（d + 31）视为拒绝追认；200–204 期间的日历调整（闰年、休假日顺延）已被
`CivilTimeLimits.lean` 参数化为 `Calendar` 输入，本模块不重复建模，个案末日调整须另行核定。

1. **三种无权形态同一规则**（第 171 条第 1 款）：没有代理权、超越代理权或者代理权终止后仍然实施代理行为，
   三种形态在规范适用上完全等同——未经被代理人追认的，对被代理人不发生效力。证明 `unauthorizedAgency`
   对三种构造子恒真（`art171_three_defects_all_unauthorized_concrete`），并以全称定理证明更换无权形态不改变
   终局效力（`art171_three_defects_same_outcome`）。

2. **三十日催告悬崖**（第 171 条第 2 款）：相对人可以催告被代理人自收到通知之日起三十日内予以追认。以
   收到日第 100 日为例，第 129 日、第 130 日（含最后一日）表示追认均有效，第 131 日（第 31 日）表示属窗口
   外，视为拒绝追认（`art171_ratification_window_cliffs_concrete`、`art171_late_ratification_is_refusal`）。
   被代理人未作表示的，视为拒绝追认：第 129 日与第 130 日（窗口最后一日，含）沉默均尚未拟制为拒绝，
   自第 131 日（窗口届满次日）起拟制为拒绝（`art171_silence_deemed_refusal_cliffs_concrete`）；明确拒绝在任何
   时点均不生追认效力（`art171_explicit_refusal_never_effective`）。

3. **追认前善意撤销的竞合**（第 171 条第 2 款后段）：行为人实施的行为被追认前，善意相对人有撤销的权利，
   撤销应当以通知的方式作出。追认与撤销互斥、先到先得：第 120 日追认、第 119 日撤销的，撤销先到而确定不
   生效；第 121 日撤销的，追认先到而对被代理人有效（`art171_revocation_before_ratification_wins_concrete`、
   `art171_ratification_before_revocation_wins_concrete`）；全称证明非善意相对人无撤销权，其效果只能为有效或
   不生效（`art171_bad_faith_no_revocation`），且三种终局效力互斥穷尽（`art171_effect_trichotomy`、
   `art171_ratification_revocation_mutually_exclusive`）。

4. **未被追认时的救济与上限**（第 171 条第 3 款）：行为人实施的行为未被追认的，善意相对人有权请求行为人
   履行债务或者就其受到的损害请求行为人赔偿；但赔偿的范围不得超过被代理人追认时相对人所能获得的利益。
   以履行利益 1,000,000 分（10,000 元）为上限，请求 800,000 分全额支持、1,200,000 分仅支持 1,000,000 分，
   任一输入缺省（`none`）时返回缺省而不静默归零（`art171_damages_cap_concrete`、
   `art171_recoverable_damages_capped`、`art171_recoverable_none_when_expected_none`、
   `art171_recoverable_none_when_claimed_none`）。

5. **非善意相对人的过错分担**（第 171 条第 4 款）：相对人知道或者应当知道行为人无权代理的，相对人和行为人
   按照各自的过错承担责任。给定相对人过错份额即确定行为人份额，二者之和恒等于 100%（`actorFaultShare`、
   `art171_fault_shares_conserved`）；非善意相对人同时丧失第 3 款的履行/赔偿选择资格
   （`art171_bad_faith_bars_good_faith_relief`），且过错分担以相对人非善意且行为未生效为要件
   （`art171_fault_liability_iff`）。

建模边界：本模块不建模相对人善意与否的事实认定、催告通知与撤销通知的形式及到达时点、三十日窗口的闰年与
休假日日历调整（由 `CivilTimeLimits.lean` 的 `Calendar` 输入另行核定）、履行利益与赔偿额的具体事实核算、
以及过错比例的个案裁量。本模块与同批 `self-dealing-agency`（第 168 条自己代理与双方代理的效力规则）分工
互补——本模块处理第 171 条无权代理，不处理自己代理或双方代理；与既有 `Contracts/Termination.lean`
（第 563–566 条合同解除权行使期限与解除后果）条文不重叠——本模块的撤销权是效力待定代理行为中的形成权，
并非合同解除权。
-/

namespace CnLaw.Semantics.UnauthorizedAgencyTriple

/-! ## 一、三种无权形态与效力待定（第 171 条第 1 款） -/

/-- 第 171 条第 1 款：
“行为人没有代理权、超越代理权或者代理权终止后，仍然实施代理行为，未经被代理人追认的，对被代理人不发生效力。”
无权代理的三种形态——没有代理权、超越代理权、代理权终止后。 -/
inductive AuthorityDefect where
  | noAuthority
  | exceedsAuthority
  | authorityTerminated
  deriving Repr, DecidableEq

/-- 第 171 条第 1 款：三种无权形态在规范适用上完全等同，均属无权代理。 -/
def unauthorizedAgency (_ : AuthorityDefect) : Bool := true

/-- 被代理人对催告的回应：明确追认（载明日次）、明确拒绝（载明日次）、未作表示。 -/
inductive PrincipalStance where
  | ratify (day : Nat)
  | refuse (day : Nat)
  | silent
  deriving Repr, DecidableEq

/-! ## 二、三十日催告期与效果切换（第 171 条第 1、2 款） -/

/-- 第 171 条第 2 款：
“相对人可以催告被代理人自收到通知之日起三十日内予以追认。被代理人未作表示的，视为拒绝追认。行为人实施的行为被追认前，善意相对人有撤销的权利。撤销应当以通知的方式作出。”
三十日窗口的最后可追认日为收到催告之日加 30 日（绝对整日口径，含当日）。 -/
def lastRatificationDay (demandDay : Nat) : Nat := demandDay + 30

/-- 第 171 条第 2 款：追认表示位于三十日窗口内（含收到日当日与最后一日）。 -/
def withinRatificationWindow (demandDay expressionDay : Nat) : Bool :=
  expressionDay ≤ lastRatificationDay demandDay

/-- 追认表示的窗口归类：窗口内及时追认、窗口外迟误追认、未作表示。 -/
inductive RatificationTiming where
  | timely (day : Nat)
  | late (day : Nat)
  | none
  deriving Repr, DecidableEq

/-- 第 171 条第 2 款：将回应归类为及时追认、迟误追认或未作表示；拒绝与沉默均归入未作表示。 -/
def classifyRatification (demandDay : Nat) (stance : PrincipalStance) : RatificationTiming :=
  match stance with
  | .ratify day => if withinRatificationWindow demandDay day then .timely day else .late day
  | .refuse _ => .none
  | .silent => .none

/-- 第 171 条第 1 款：未经被代理人追认的，对被代理人不发生效力——唯有窗口内追认使行为对被代理人有效。 -/
def effectiveAgainstPrincipal (demandDay : Nat) (stance : PrincipalStance) : Bool :=
  match classifyRatification demandDay stance with
  | .timely _ => true
  | .late _ => false
  | .none => false

/-- 第 171 条第 2 款：被代理人未作表示的，视为拒绝追认——自三十日窗口届满之次日（收到日加 31 日）起沉默
拟制为拒绝；窗口最后一日（收到日加 30 日）仍可追认，沉默尚不拟制为拒绝。 -/
def silenceDeemedRefusalAt (demandDay nowDay : Nat) : Bool :=
  lastRatificationDay demandDay < nowDay

/-- 第 171 条第 1、2 款：行为对被代理人有效等价于回应为窗口内追认（拒绝与沉默均非追认）。 -/
def timelyRatificationStance (demandDay : Nat) (stance : PrincipalStance) : Bool :=
  match stance with
  | .ratify day => withinRatificationWindow demandDay day
  | .refuse _ => false
  | .silent => false

/-- 第 171 条第 1、2 款：效果切换函数等于回应是否为窗口内追认的布尔判定。 -/
theorem effectiveAgainstPrincipal_eq_timely (demandDay : Nat) (stance : PrincipalStance) :
    effectiveAgainstPrincipal demandDay stance = timelyRatificationStance demandDay stance := by
  cases stance with
  | ratify d =>
    simp only [effectiveAgainstPrincipal, classifyRatification, timelyRatificationStance]
    cases h : withinRatificationWindow demandDay d <;> simp
  | refuse d => rfl
  | silent => rfl

/-! ## 三、追认与撤销的竞合（第 171 条第 2 款后段） -/

/-- 第 171 条案件输入：无权形态、催告收到日、被代理人回应、相对人善意与否、撤销通知日、
追认可得履行利益与主张赔偿额（后三者均可缺省，`none` 表示未提出或无法证明）。 -/
structure AgencyCase where
  defect : AuthorityDefect
  demandDay : Nat
  stance : PrincipalStance
  goodFaith : Bool
  revokeDay : Option Nat
  expectedBenefit : Option Nat
  claimedDamages : Option Nat
  deriving Repr, DecidableEq

/-- 第 171 条第 2 款：唯有窗口内的追认构成有效追认，其日次供与撤销通知排序。 -/
def timelyRatificationDay (c : AgencyCase) : Option Nat :=
  match c.stance with
  | .ratify day => if withinRatificationWindow c.demandDay day then some day else none
  | .refuse _ => none
  | .silent => none

/-- 第 171 条第 2 款：善意相对人的撤销通知日；非善意者无撤销权，记为 `none`。 -/
def validRevocationDay (c : AgencyCase) : Option Nat :=
  if c.goodFaith then c.revokeDay else none

/-- 代理行为的终局效力：经追认对被代理人有效、经善意相对人撤销而确定不生效、未获追认亦不撤销不生效。 -/
inductive AgencyEffect where
  | effectiveOnPrincipal
  | revokedByRelative
  | ineffectiveOnPrincipal
  deriving Repr, DecidableEq

/-- 第 171 条第 2 款：追认与撤销的竞合解决——先到先得，追认先到位则有效，撤销先到位则确定不生效。 -/
def resolveEffect (c : AgencyCase) : AgencyEffect :=
  match timelyRatificationDay c, validRevocationDay c with
  | some rd, some vd => if rd ≤ vd then .effectiveOnPrincipal else .revokedByRelative
  | some _, none => .effectiveOnPrincipal
  | none, some _ => .revokedByRelative
  | none, none => .ineffectiveOnPrincipal

/-- 演示算例基线：第 100 日催告、第 120 日追认、善意相对人、第 119 日撤销、履行利益 1,000,000 分、
主张赔偿 800,000 分。 -/
def sampleCase : AgencyCase :=
  { defect := .noAuthority, demandDay := 100, stance := .ratify 120,
    goodFaith := true, revokeDay := some 119, expectedBenefit := some 1000000,
    claimedDamages := some 800000 }

/-! ## 四、未被追认时的救济与过错分担（第 171 条第 3、4 款） -/

/-- 第 171 条第 3 款：
“行为人实施的行为未被追认的，善意相对人有权请求行为人履行债务或者就其受到的损害请求行为人赔偿。但是，赔偿的范围不得超过被代理人追认时相对人所能获得的利益。”
可支持的赔偿额以履行利益为上限；未提出或无法证明的输入返回 `none`。 -/
def recoverableDamages (expectedBenefit claimedDamages : Option Nat) : Option Nat :=
  match expectedBenefit, claimedDamages with
  | some benefit, some claimed => some (min claimed benefit)
  | _, none => none
  | none, _ => none

/-- 第 171 条第 3 款：善意相对人赔偿请求的资格；非善意者依第 4 款按过错分担。 -/
def goodFaithReliefAvailable (goodFaith : Bool) : Bool := goodFaith

/-- 第 171 条第 4 款：
“相对人知道或者应当知道行为人无权代理的，相对人和行为人按照各自的过错承担责任。”
在相对人非善意时，行为人过错份额为 100% 责任份额减去相对人份额。 -/
def actorFaultShare (relativeFaultShare : Nat) : Nat := 100 - relativeFaultShare

/-- 第 171 条第 4 款：过错分担的适用——相对人知道或者应当知道行为人无权代理（非善意），
且行为未被追认（未生效）时，相对人和行为人按照各自的过错承担责任。 -/
def faultLiabilityApplies (c : AgencyCase) : Bool :=
  ! c.goodFaith && resolveEffect c ≠ .effectiveOnPrincipal

/-! ## 五、规则定理与悬崖锚 -/

/-- 第 171 条第 1 款三种形态枚举锚：没有代理权、超越代理权、代理权终止后均属无权代理。 -/
theorem art171_three_defects_all_unauthorized_concrete :
    unauthorizedAgency .noAuthority = true ∧
    unauthorizedAgency .exceedsAuthority = true ∧
    unauthorizedAgency .authorityTerminated = true := by
  decide

/-- 第 171 条第 1 款全称同一规则：更换无权形态不改变终局效力，三种形态适用同一条款。 -/
theorem art171_three_defects_same_outcome (c : AgencyCase) :
    resolveEffect { c with defect := .noAuthority } =
        resolveEffect { c with defect := .exceedsAuthority } ∧
    resolveEffect { c with defect := .noAuthority } =
        resolveEffect { c with defect := .authorityTerminated } := by
  refine ⟨?_, ?_⟩ <;> rfl

/-- 第 171 条第 2 款三十日窗口悬崖锚：收到日第 100 日时，第 129 日、第 130 日（含最后一日）表示追认有效，
第 131 日（第 31 日）表示无效；沉默与明确拒绝均不生追认效力。 -/
theorem art171_ratification_window_cliffs_concrete :
    effectiveAgainstPrincipal 100 (.ratify 129) = true ∧
    effectiveAgainstPrincipal 100 (.ratify 130) = true ∧
    effectiveAgainstPrincipal 100 (.ratify 131) = false ∧
    effectiveAgainstPrincipal 100 (.silent) = false ∧
    effectiveAgainstPrincipal 100 (.refuse 90) = false := by
  decide

/-- 第 171 条第 2 款窗口充要条件：追认表示位于三十日窗口内，当且仅当表示日不晚于收到日加 30 日。 -/
theorem art171_within_window_iff (demandDay expressionDay : Nat) :
    withinRatificationWindow demandDay expressionDay = true ↔
      expressionDay ≤ demandDay + 30 := by
  rw [withinRatificationWindow, lastRatificationDay, decide_eq_true_iff]

/-- 第 171 条第 1、2 款效果切换充要条件：行为对被代理人有效，当且仅当存在窗口内的追认表示。 -/
theorem art171_effective_iff_timely_ratification (demandDay : Nat) (stance : PrincipalStance) :
    effectiveAgainstPrincipal demandDay stance = true ↔
      ∃ day, stance = .ratify day ∧ withinRatificationWindow demandDay day = true := by
  rw [effectiveAgainstPrincipal_eq_timely]
  cases stance with
  | ratify d =>
    constructor
    · intro h
      exact ⟨d, rfl, h⟩
    · rintro ⟨e, he, hw⟩
      cases he
      exact hw
  | refuse d => simp [timelyRatificationStance]
  | silent => simp [timelyRatificationStance]

/-- 第 171 条第 2 款沉默拟制悬崖锚：收到日第 100 日时，第 129 日与第 130 日（窗口最后一日，含）
沉默均尚未拟制为拒绝，自第 131 日（窗口届满次日）起视为拒绝追认。 -/
theorem art171_silence_deemed_refusal_cliffs_concrete :
    silenceDeemedRefusalAt 100 129 = false ∧
    silenceDeemedRefusalAt 100 130 = false ∧
    silenceDeemedRefusalAt 100 131 = true := by
  decide

/-- 第 171 条第 2 款全称边界：明确拒绝在任何时点均不生追认效力。 -/
theorem art171_explicit_refusal_never_effective (demandDay day : Nat) :
    effectiveAgainstPrincipal demandDay (.refuse day) = false := by
  rfl

/-- 第 171 条第 2 款窗口外追认全称边界：表示日晚于最后可追认日的，视为拒绝追认，对被代理人不发生效力。 -/
theorem art171_late_ratification_is_refusal (demandDay day : Nat)
    (h : lastRatificationDay demandDay < day) :
    effectiveAgainstPrincipal demandDay (.ratify day) = false := by
  have hw : withinRatificationWindow demandDay day = false := by
    rw [withinRatificationWindow, lastRatificationDay]
    exact decide_eq_false_iff_not.mpr (by
      have h' : demandDay + 30 < day := by simpa [lastRatificationDay] using h
      omega)
  simp [effectiveAgainstPrincipal, classifyRatification, hw]

/-- 第 171 条第 2 款撤销先到锚：第 100 日催告、第 120 日追认、第 119 日撤销的，撤销先到，行为确定不生效。 -/
theorem art171_revocation_before_ratification_wins_concrete :
    resolveEffect sampleCase = .revokedByRelative := by
  decide

/-- 第 171 条第 2 款追认先到锚：同一案件将撤销通知移至第 121 日的，追认先到，行为对被代理人有效。 -/
theorem art171_ratification_before_revocation_wins_concrete :
    resolveEffect { sampleCase with revokeDay := some 121 } = .effectiveOnPrincipal := by
  decide

/-- 第 171 条第 2 款未撤销锚：同一案件无撤销通知（`none`）的，追认有效，行为对被代理人有效。 -/
theorem art171_no_revocation_means_effective_concrete :
    resolveEffect { sampleCase with revokeDay := none } = .effectiveOnPrincipal := by
  decide

/-- 第 171 条第 2 款追认与撤销互斥全称定理：任一案件不可能同时经追认有效且经撤销不生效，先到者唯一决定效力。 -/
theorem art171_ratification_revocation_mutually_exclusive (c : AgencyCase) :
    resolveEffect c ≠ .effectiveOnPrincipal ∨ resolveEffect c ≠ .revokedByRelative := by
  cases resolveEffect c <;> simp

/-- 第 171 条第 2 款效力穷尽定理：任一案件的终局效力必为有效、撤销不生效或不生效三者之一。 -/
theorem art171_effect_trichotomy (c : AgencyCase) :
    resolveEffect c = .effectiveOnPrincipal ∨ resolveEffect c = .revokedByRelative ∨
      resolveEffect c = .ineffectiveOnPrincipal := by
  cases resolveEffect c
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- 第 171 条第 2 款非善意无撤销权全称定理：相对人非善意时，效果只能为有效或不生效，绝不因撤销而确定不生效。 -/
theorem art171_bad_faith_no_revocation (c : AgencyCase) (h : c.goodFaith = false) :
    resolveEffect c = .effectiveOnPrincipal ∨ resolveEffect c = .ineffectiveOnPrincipal := by
  have hv : validRevocationDay c = none := by simp [validRevocationDay, h]
  cases tr : timelyRatificationDay c <;> simp [resolveEffect, hv, tr]

/-- 第 171 条第 3 款赔偿上限悬崖锚：履行利益 1,000,000 分时，请求 800,000 分全额支持，
1,200,000 分仅支持 1,000,000 分；任一输入缺省返回 `none`，不静默归零。 -/
theorem art171_damages_cap_concrete :
    recoverableDamages (some 1000000) (some 800000) = some 800000 ∧
    recoverableDamages (some 1000000) (some 1000000) = some 1000000 ∧
    recoverableDamages (some 1000000) (some 1200000) = some 1000000 ∧
    recoverableDamages none (some 800000) = none ∧
    recoverableDamages (some 1000000) none = none := by
  decide

/-- 第 171 条第 3 款赔偿上限全称定理：可支持赔偿额恒不超过被代理人追认时相对人所能获得的利益。 -/
theorem art171_recoverable_damages_capped (benefit claimed : Nat) :
    ∃ r, recoverableDamages (some benefit) (some claimed) = some r ∧ r ≤ benefit := by
  refine ⟨min claimed benefit, rfl, Nat.min_le_right _ _⟩

/-- 第 171 条第 3 款缺省显式定理：履行利益缺省（`none`）时，可支持赔偿额缺省，不以零充抵。 -/
theorem art171_recoverable_none_when_expected_none (claimedDamages : Option Nat) :
    recoverableDamages none claimedDamages = none := by
  cases claimedDamages <;> rfl

/-- 第 171 条第 3 款缺省显式定理：主张赔偿缺省（`none`）时，可支持赔偿额缺省，不以零充抵。 -/
theorem art171_recoverable_none_when_claimed_none (expectedBenefit : Option Nat) :
    recoverableDamages expectedBenefit none = none := by
  cases expectedBenefit <;> rfl

/-- 第 171 条第 4 款过错份额守恒定理：相对人过错份额与行为人过错份额之和恒等于 100% 责任份额。 -/
theorem art171_fault_shares_conserved (relativeFaultShare : Nat) (h : relativeFaultShare ≤ 100) :
    relativeFaultShare + actorFaultShare relativeFaultShare = 100 := by
  simp [actorFaultShare]
  omega

/-- 第 171 条第 3、4 款衔接定理：相对人非善意的，丧失第 3 款的履行/赔偿选择资格。 -/
theorem art171_bad_faith_bars_good_faith_relief (c : AgencyCase) (h : c.goodFaith = false) :
    goodFaithReliefAvailable c.goodFaith = false := by
  simp [goodFaithReliefAvailable, h]

/-- 第 171 条第 4 款过错担责充要条件：产生过错分担，当且仅当相对人知道或者应当知道行为人无权代理
（非善意）且行为确定不生效。非善意相对人依第 2 款不享有撤销权，故其未生效形态仅为确定不生效；
善意相对人则适用第 3 款救济，不发生第 4 款过错分担。 -/
theorem art171_fault_liability_iff (c : AgencyCase) :
    faultLiabilityApplies c = true ↔
      c.goodFaith = false ∧ resolveEffect c = .ineffectiveOnPrincipal := by
  unfold faultLiabilityApplies
  cases hc : c.goodFaith with
  | true => simp
  | false =>
      simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq]
      simp
      have hv : validRevocationDay c = none := by simp [validRevocationDay, hc]
      have hcases : resolveEffect c = .effectiveOnPrincipal ∨
          resolveEffect c = .ineffectiveOnPrincipal := by
        cases tr : timelyRatificationDay c <;> simp [resolveEffect, hv, tr]
      constructor
      · intro hne
        rcases hcases with h | h
        · exact absurd h hne
        · exact h
      · intro he
        simp [he]

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 171 条三段悬崖锚点算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第171条无权代理三段悬崖：三十日催告期、追认/撤销竞合与赔偿上限"
  IO.println s!"    - 第2款三十日窗口(收到第100日; 第129/130/131日表示): {repr (CnLaw.Semantics.UnauthorizedAgencyTriple.effectiveAgainstPrincipal 100 (.ratify 129))} / {repr (CnLaw.Semantics.UnauthorizedAgencyTriple.effectiveAgainstPrincipal 100 (.ratify 130))} / {repr (CnLaw.Semantics.UnauthorizedAgencyTriple.effectiveAgainstPrincipal 100 (.ratify 131))}"
  IO.println s!"    - 第2款沉默拟制(第129/130/131日): {repr (CnLaw.Semantics.UnauthorizedAgencyTriple.silenceDeemedRefusalAt 100 129)} / {repr (CnLaw.Semantics.UnauthorizedAgencyTriple.silenceDeemedRefusalAt 100 130)} / {repr (CnLaw.Semantics.UnauthorizedAgencyTriple.silenceDeemedRefusalAt 100 131)}"
  IO.println s!"    - 第2款追认/撤销竞合(第120日追认; 第119日撤销 vs 第121日撤销 vs 无撤销): {repr (CnLaw.Semantics.UnauthorizedAgencyTriple.resolveEffect CnLaw.Semantics.UnauthorizedAgencyTriple.sampleCase)} / {repr (CnLaw.Semantics.UnauthorizedAgencyTriple.resolveEffect { CnLaw.Semantics.UnauthorizedAgencyTriple.sampleCase with revokeDay := some 121 })} / {repr (CnLaw.Semantics.UnauthorizedAgencyTriple.resolveEffect { CnLaw.Semantics.UnauthorizedAgencyTriple.sampleCase with revokeDay := none })}"
  IO.println s!"    - 第3款赔偿上限(履行利益100万分; 请求80万/100万/120万): {repr (CnLaw.Semantics.UnauthorizedAgencyTriple.recoverableDamages (some 1000000) (some 800000))} / {repr (CnLaw.Semantics.UnauthorizedAgencyTriple.recoverableDamages (some 1000000) (some 1000000))} / {repr (CnLaw.Semantics.UnauthorizedAgencyTriple.recoverableDamages (some 1000000) (some 1200000))}"
  IO.println s!"    - 第4款过错份额守恒(相对人40% vs 60%; 行为人份额): {repr (CnLaw.Semantics.UnauthorizedAgencyTriple.actorFaultShare 40)} + 40 = 100 / {repr (CnLaw.Semantics.UnauthorizedAgencyTriple.actorFaultShare 60)} + 60 = 100"

end CnLaw.Semantics.UnauthorizedAgencyTriple
