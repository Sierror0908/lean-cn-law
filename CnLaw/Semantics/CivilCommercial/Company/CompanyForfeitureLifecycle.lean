import CnLaw.Semantics.CivilCommercial.Company.CompanyLaw
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilTimeLimits

/-!
# CnLaw.Semantics.CompanyForfeitureLifecycle — 《中华人民共和国公司法》第47、51、52、98、107、224条第2款催缴失权生命周期状态机与期限链核验

基于国家法律法规数据库现行逐字文本（2023年12月29日修订，2024年7月1日起施行），在既有
`CnLaw/Semantics/CivilCommercial/Company/CompanyLaw.lean`（第52条第2款+第66条第3款失权减资表决权分母多解释复核及
按分最大余数法补缴分摊）与 `CnLaw/Semantics/CivilCommercial/Company/CompanyTransactions.lean`（第266条第2款存量公司
认缴过渡）之外，独立核验股东出资催缴失权程序的状态机约束与跨条文期限链：

1. **第47条第1款、第98条第1款与第107条（认缴与实缴制度基线）**：
   - 适用第47条一般期限的新设有限责任公司认缴出资期限不得超过经日历核定的成立满 5 年截止日（第47条第1款）；
   - 股份有限公司发起人设立时须于成立前全额缴纳股款（第98条第1款）；
   - 依第107条，第51条、第52条催缴失权规则同时适用于有限责任公司与股份有限公司（如存量股份公司过渡期、增资新股认购或未足额实缴情形）。
2. **第51条第1款与第52条第1–2款（确定性催缴失权状态机）**：
   - 严格区分已实缴份额（`paidFen`）与未缴份额（`unpaidFen`），证明任意缴款与失权迁移均保持总认缴额守恒，且失权仅丧失“未缴纳出资的股权”、已实缴股权恒不受剥夺；
   - 第51条书面催缴义务以存在逾期未缴出资为前提。进入第52条失权路径还要求书面催缴载明不少于60日宽限期；
   - 失权迁移须同时满足：处于已催缴状态、核定的宽限期已届满（依《民法典》第201–203条核定最后一日及适用截止时刻）、书面失权通知及合法董事会决议（第73/124条）或小规模公司单名董事决定（第75/128条）；
   - 失权通知一经发出即生效，此后不可借普通缴款直接恢复；失权后经日历核定的 6 个月处置期内（`[noticeSentDay, disposalDeadlineDay]`）的转让/减资注销，与逾期后已经查明两种合法处置均未按期完成才触发的其他股东补缴责任有不同前提。
3. **第52条第1款与第3款（发信生效 vs 到达起算异议期）及第52条第2款 × 第224条第2款（45 日债权人异议窗口挤压）**：
   - 证明邮寄送达存在在途耗时（`noticeSentDay < noticeReceivedDay`）时，失权生效日严格早于 30 日异议起诉期起算日，且股东异议窗口可能跨过公司早期股权处置节点；
   - 失权后减资注销未缴出资不符合第225条第1款“不得免除股东缴纳出资义务”的简易减资条件，须适用第224条第2款一般减资债权人保护程序（10 日内通知、30 日内公告，债权人有 30 日或 45 日请求清偿或担保）；证明即使决议当日立即公告，决议日滞后于 `disposalDeadlineDay - 45` 即不可能在 6 个月处置期内走完债权人异议程序（若用满 30 日公告宽限，则滞后于 `disposalDeadlineDay - 75` 即溢出）。

方法论与适用边界：
- 所有金额采用整数“分”（`1 元 = 100 分`），日序采用递增整数日，法定届满日由调用方依《民法典》第201–203条核定后传入；
- 在证据不足或参数矛盾时，相应评估保留为 `none`；
- 本模块核验法定状态迁移、期限链与资本守恒；董事会召集通知程序、失权股东兼任董事时的表决回避争议、非货币出资评估与财产转移认定、异议诉讼实体裁判以及第49条第3款/第50条/第51条第2款赔偿责任均由外部法学与审判程序核定。
-/

namespace CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle

/-! ## 一、第47条第1款、第98条第1款与第107条：出资期限基线与适用范围 -/

/-- 公司组织形式（依第107条，第51、52条催缴失权同时适用于有限责任公司与股份有限公司）。 -/
inductive CompanyForm where
  | llc
  | jsc
  deriving DecidableEq, Repr

/-- 第107条明确规定第51条、第52条适用于股份有限公司，故两类公司均适用催缴失权规则。 -/
def art51Art52AppliesTo : CompanyForm → Bool
  | .llc => true
  | .jsc => true

/-- 检验新设有限责任公司章程认缴出资日是否在成立后 5 年内（《公司法》第47条第1款）。
`fiveYearDeadlineDay` 为调用方依历法核定的成立满 5 年截止日；若 `fiveYearDeadlineDay ≤ incorporationDay`，返回 `none`。 -/
def llcFiveYearDueDayValid (incorporationDay fiveYearDeadlineDay subscribedDueDay : Nat) :
    Option Bool :=
  if fiveYearDeadlineDay ≤ incorporationDay then
    none
  else
    some (decide (incorporationDay ≤ subscribedDueDay ∧ subscribedDueDay ≤ fiveYearDeadlineDay))

/-- 检验股份有限公司发起人是否在公司成立前全额缴纳所认购股款（《公司法》第98条第1款，单位：分）。
若认购额为 0 或实缴额超过认购额，返回 `none`。 -/
def jscPromoterPaidUpfrontValid (subscribedFen paidAtIncorporationFen : Nat) : Option Bool :=
  if subscribedFen = 0 ∨ subscribedFen < paidAtIncorporationFen then
    none
  else
    some (decide (paidAtIncorporationFen = subscribedFen))

/-- 定理 1.1（第47条第1款输入防御校验）：
5 年历法截止日不晚于成立日时返回 `none`。 -/
theorem art47_llc_due_day_none_iff (incDay deadlineDay dueDay : Nat) :
    llcFiveYearDueDayValid incDay deadlineDay dueDay = none ↔ deadlineDay ≤ incDay := by
  unfold llcFiveYearDueDayValid
  by_cases h : deadlineDay ≤ incDay
  · simp [h]
  · simp [h]

/-- 定理 1.2（第47条第1款 5 年期限充要条件）：
认缴出资日合规，当且仅当历法截止日严格晚于成立日且认缴日落于 `[incDay, deadlineDay]`。 -/
theorem art47_llc_due_day_valid_iff (incDay deadlineDay dueDay : Nat) :
    llcFiveYearDueDayValid incDay deadlineDay dueDay = some true ↔
      incDay < deadlineDay ∧ incDay ≤ dueDay ∧ dueDay ≤ deadlineDay := by
  unfold llcFiveYearDueDayValid
  by_cases h : deadlineDay ≤ incDay
  · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
    omega
  · simp only [h, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]
    omega

/-- 定理 1.3（第47条第1款精确端点边界）：
恰好等于 5 年截止日合规（`some true`），晚一天即违规（`some false`）。 -/
theorem art47_llc_five_year_exact_boundary (incDay deadlineDay : Nat) (h : incDay < deadlineDay) :
    llcFiveYearDueDayValid incDay deadlineDay deadlineDay = some true ∧
    llcFiveYearDueDayValid incDay deadlineDay (deadlineDay + 1) = some false := by
  unfold llcFiveYearDueDayValid
  have hnot : ¬ (deadlineDay ≤ incDay) := by omega
  simp only [hnot, ↓reduceIte, Option.some.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor <;> omega

/-- 定理 1.4（第98条第1款输入防御校验）：
认购股款为 0 或实缴超过认购额时返回 `none`。 -/
theorem art98_jsc_upfront_none_iff (subscribedFen paidFen : Nat) :
    jscPromoterPaidUpfrontValid subscribedFen paidFen = none ↔
      subscribedFen = 0 ∨ subscribedFen < paidFen := by
  unfold jscPromoterPaidUpfrontValid
  by_cases h : subscribedFen = 0 ∨ subscribedFen < paidFen
  · simp [h]
  · simp [h]

/-- 定理 1.5（第98条第1款与第107条：全额实缴充要条件与跨形式适用）：
发起人成立前出资合规，当且仅当认购额为正且全额缴足（1 分未缴即不合规）；同时第51、52条适用于两类公司。 -/
theorem art98_jsc_upfront_valid_iff (subscribedFen paidFen : Nat) :
    (jscPromoterPaidUpfrontValid subscribedFen paidFen = some true ↔
      0 < subscribedFen ∧ paidFen = subscribedFen) ∧
    (∀ form : CompanyForm, art51Art52AppliesTo form = true) := by
  constructor
  · unfold jscPromoterPaidUpfrontValid
    by_cases h : subscribedFen = 0 ∨ subscribedFen < paidFen
    · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
      omega
    · simp only [h, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]
      omega
  · intro form
    cases form <;> rfl

/-! ## 二、第51条第1款与第52条第1–2款：催缴失权确定性状态机与资本守恒 -/

/-- 第52条第1款失权决议审批机关：
- `multiDirectorBoard`：设三人以上董事会，依第73/124条需过半数董事出席且全体董事过半数通过；
- `singleDirectorSmallCompany`：依第75/128条规模较小或股东人数较少的公司不设董事会，由单名董事依法行使董事会职权。 -/
inductive BoardApproval where
  | multiDirectorBoard (yesDirectors attendingDirectors totalDirectors : Nat)
  | singleDirectorSmallCompany (approved : Bool)
  deriving DecidableEq, Repr

/-- 核验失权审批是否有效。
多人董事会下，董事总数少于 3 人、出席超总数或赞成超出席时返回 `none`。 -/
def boardApprovalValid : BoardApproval → Option Bool
  | .multiDirectorBoard yes attending total =>
      if total < 3 ∨ attending > total ∨ yes > attending then
        none
      else
        some (decide (2 * attending > total ∧ 2 * yes > total))
  | .singleDirectorSmallCompany approved =>
      some approved

/-- 股东出资与催缴失权生命周期状态机（《公司法》第51、52条，依第107条亦适用于股份有限公司；金额单位：分）。
全过程分别追踪已实缴部分 `paidFen` 与未实缴/失权部分 `unpaidFen` / `forfeitedUnpaidFen`。 -/
inductive EquityState where
  /-- 已认缴：章程约定出资日 `dueDay`，已实缴 `paidFen`，尚未缴纳 `unpaidFen`。 -/
  | subscribed (dueDay paidFen unpaidFen : Nat)
  /-- 已足额缴纳全部认缴出资 `totalPaidFen`。 -/
  | paidInFull (totalPaidFen : Nat)
  /-- 已发书面催缴书：发出日 `callSentDay`、宽限期 `graceDays`（≥ 60 日）、已实缴 `paidFen`、未缴 `unpaidFen`。 -/
  | called (callSentDay graceDays paidFen unpaidFen : Nat)
  /-- 已发书面失权通知：发信生效日 `noticeSentDay`、经历法核定的 6 个月处置截止日 `disposalDeadlineDay`、
  保留的已实缴股权 `paidFen`、丧失的未缴纳出资股权 `forfeitedUnpaidFen`。 -/
  | forfeited (noticeSentDay disposalDeadlineDay paidFen forfeitedUnpaidFen : Nat)
  /-- 6 个月内已依法转让失权股权。 -/
  | disposedByTransfer (paidFen transferredUnpaidFen : Nat)
  /-- 6 个月内已相应减少注册资本并注销失权股权。 -/
  | disposedByCapReduction (paidFen cancelledUnpaidFen : Nat)
  /-- 逾 6 个月未转让或注销，触发其他股东按出资比例足额缴纳相应出资（按分分摊算法另见 `CompanyLaw.lean`）。 -/
  | otherShareholdersLiable (paidFen backfillFen : Nat)
  deriving DecidableEq, Repr

/-- 对应股权记录的认缴资本总额（已实缴部分 + 未缴/失权部分）。 -/
def EquityState.totalSubscribedFen : EquityState → Nat
  | .subscribed _ p u => p + u
  | .paidInFull t => t
  | .called _ _ p u => p + u
  | .forfeited _ _ p u => p + u
  | .disposedByTransfer p u => p + u
  | .disposedByCapReduction p u => p + u
  | .otherShareholdersLiable p u => p + u

/-- 该股权记录处置后仍计入的资本。注销金额保留在原始追踪额中。 -/
def EquityState.trackedCapitalStillInCompany (st : EquityState) : Nat :=
  match st with
  | .disposedByCapReduction paidFen _ => paidFen
  | _ => st.totalSubscribedFen

/-- 转让继续保留已跟踪资本，减资注销从存续资本中扣除已经注销的金额。 -/
theorem disposal_capital_distinguishes_cancellation (paidFen disposedFen : Nat) :
    (EquityState.disposedByTransfer paidFen disposedFen).trackedCapitalStillInCompany =
      paidFen + disposedFen ∧
    (EquityState.disposedByCapReduction paidFen disposedFen).trackedCapitalStillInCompany =
      paidFen := by constructor <;> rfl

/-- 状态迁移 1：失权通知发出前，股东缴纳部分或全部未缴出资 `amountFen`（须满足 `0 < amountFen ≤ unpaidFen`）。
若本次恰缴足全部剩余未缴出资，则转入 `paidInFull`；若为部分缴纳，则相应增加已实缴额并扣减未缴额。
一旦发出失权通知或进入后续状态，不可再借普通缴款直接恢复。 -/
def stepPay (st : EquityState) (amountFen : Nat) : Option EquityState :=
  match st with
  | .subscribed dueDay paidFen unpaidFen =>
      if 0 < amountFen ∧ amountFen ≤ unpaidFen then
        if amountFen = unpaidFen then
          some (.paidInFull (paidFen + unpaidFen))
        else
          some (.subscribed dueDay (paidFen + amountFen) (unpaidFen - amountFen))
      else
        none
  | .called callSentDay graceDays paidFen unpaidFen =>
      if 0 < amountFen ∧ amountFen ≤ unpaidFen then
        if amountFen = unpaidFen then
          some (.paidInFull (paidFen + unpaidFen))
        else
          some (.called callSentDay graceDays (paidFen + amountFen) (unpaidFen - amountFen))
      else
        none
  | .paidInFull _ => none
  | .forfeited _ _ _ _ => none
  | .disposedByTransfer _ _ => none
  | .disposedByCapReduction _ _ => none
  | .otherShareholdersLiable _ _ => none

/-- 第51条书面催缴义务按到期未缴判断。宽限期是此后的第52条失权路径条件。 -/
def art51CallRequired (dueDay assessedDay unpaidFen : Nat) : Bool :=
  decide (0 < unpaidFen ∧ dueDay < assessedDay)

/-- 状态迁移 2：董事会核查股东未按期足额缴纳出资后，以公司名义发出书面催缴书（第51条第1款、第52条第1款）。
进入第52条第1款失权路径的法定前置条件：
1. 处于 `subscribed` 状态且仍有未缴出资（`0 < unpaidFen`）；
2. 已逾章程出资日期（依《民法典》第203条第2款，`dueDay < callSentDay`）；
3. 采用书面形式（`isWritten = true`）；
4. 载明宽限期且自发出催缴书之日起不少于 60 日（`graceDays = some g` 且 `60 ≤ g`）。 -/
def stepSendCallNotice (st : EquityState) (callSentDay : Nat) (isWritten : Bool)
    (graceDays : Option Nat) : Option EquityState :=
  match st with
  | .subscribed dueDay paidFen unpaidFen =>
      match graceDays with
      | some g =>
          if art51CallRequired dueDay callSentDay unpaidFen ∧ isWritten = true ∧ 60 ≤ g then
            some (.called callSentDay g paidFen unpaidFen)
          else
            none
      | none => none
  | _ => none

/-- 经核定的宽限期最后一日。同日发出通知时，还需相对适用截止时刻的证据。 -/
structure GraceCutoff where
  lastDay : Nat
  sentAfterClosing : Option Bool
  deriving DecidableEq, Repr

/-- 状态迁移 3：宽限期届满仍未履行出资义务，经合法董事会决议（或小规模公司单名董事决定）发出书面失权通知（第52条第1款）。
强制条件：
1. 处于 `called` 状态、仍有未缴出资（`0 < unpaidFen`），且重新核验宽限期不少于 60 日；
2. 经核定的宽限期不短于载明的日数，且发出通知时已过适用截止时刻（《民法典》第201–203条）；
3. 经历法核定的 6 个月处置截止日严格晚于发信日（`noticeSentDay < disposalDeadlineDay`）；
4. 失权通知采用书面形式（`isWritten = true`）且审批有效（`boardApprovalValid approval = some true`）。 -/
def stepSendForfeitureNotice (st : EquityState) (noticeSentDay disposalDeadlineDay : Nat)
    (isWritten : Bool) (approval : BoardApproval) (cutoff : GraceCutoff) : Option EquityState :=
  match st with
  | .called callSentDay graceDays paidFen unpaidFen =>
      if 0 < unpaidFen ∧ 60 ≤ graceDays ∧
         callSentDay + graceDays ≤ cutoff.lastDay ∧
         CivilTimeLimits.afterCutoff callSentDay cutoff.lastDay noticeSentDay cutoff.sentAfterClosing = some true ∧
         noticeSentDay < disposalDeadlineDay ∧
         isWritten = true ∧
         boardApprovalValid approval = some true then
        some (.forfeited noticeSentDay disposalDeadlineDay paidFen unpaidFen)
      else
        none
  | _ => none

/-- 状态迁移 4：自失权通知发出之日起 6 个月内依法完成转让或减资注销（第52条第2款）。
`disposeDay` 是已核实的依法完成日。`byTransfer` 区分两种处置方式。 -/
def stepDisposeWithin6Months (st : EquityState) (disposeDay : Nat) (byTransfer : Bool) :
    Option EquityState :=
  match st with
  | .forfeited noticeSentDay disposalDeadlineDay paidFen forfeitedUnpaidFen =>
      if noticeSentDay ≤ disposeDay ∧ disposeDay ≤ disposalDeadlineDay then
        some (if byTransfer
          then .disposedByTransfer paidFen forfeitedUnpaidFen
          else .disposedByCapReduction paidFen forfeitedUnpaidFen)
      else
        none
  | _ => none

/-- 状态迁移 5：逾 6 个月未转让或者注销的，触发其他股东按出资比例足额缴纳相应出资（第52条第2款）。
`some true` 表示已查明法定期限内未完成合法转让或减资注销，缺少查证材料时不作肯定判断。 -/
def stepTriggerOtherShareholdersLiability (st : EquityState) (currentDay : Nat)
    (noTimelyDisposition : Option Bool) : Option EquityState :=
  match st with
  | .forfeited _noticeSentDay disposalDeadlineDay paidFen forfeitedUnpaidFen =>
      if disposalDeadlineDay < currentDay ∧ noTimelyDisposition = some true then
        some (.otherShareholdersLiable paidFen forfeitedUnpaidFen)
      else
        none
  | _ => none

/-- 定理 2.1（多人董事会审批输入防御校验）。 -/
theorem boardApproval_multi_none_iff (yes attending total : Nat) :
    boardApprovalValid (.multiDirectorBoard yes attending total) = none ↔
      total < 3 ∨ attending > total ∨ yes > attending := by
  unfold boardApprovalValid
  by_cases h : total < 3 ∨ attending > total ∨ yes > attending
  · simp [h]
  · simp [h]

/-- 定理 2.2（多人董事会审批通过充要条件）。 -/
theorem boardApproval_multi_pass_iff (yes attending total : Nat) :
    boardApprovalValid (.multiDirectorBoard yes attending total) = some true ↔
      3 ≤ total ∧ attending ≤ total ∧ yes ≤ attending ∧
      2 * attending > total ∧ 2 * yes > total := by
  unfold boardApprovalValid
  by_cases h : total < 3 ∨ attending > total ∨ yes > attending
  · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
    omega
  · simp only [h, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]
    omega

/-- 定理 2.3（缴款迁移的认缴资本严格守恒）：
对任意状态与缴款金额，凡 `stepPay` 成功迁移，迁移前后该股权记录的认缴资本总额恒保持不变。 -/
theorem art52_stepPay_conserves_capital (st st' : EquityState) (amountFen : Nat)
    (h : stepPay st amountFen = some st') :
    st'.totalSubscribedFen = st.totalSubscribedFen := by
  cases st with
  | subscribed dueDay paidFen unpaidFen =>
      unfold stepPay at h
      by_cases hrange : 0 < amountFen ∧ amountFen ≤ unpaidFen
      · by_cases heq : amountFen = unpaidFen
        · simp [heq] at h
          rw [← h.2]
          rfl
        · simp [hrange, heq] at h
          subst h
          simp only [EquityState.totalSubscribedFen]
          omega
      · simp [hrange] at h
  | called callSentDay graceDays paidFen unpaidFen =>
      unfold stepPay at h
      by_cases hrange : 0 < amountFen ∧ amountFen ≤ unpaidFen
      · by_cases heq : amountFen = unpaidFen
        · simp [heq] at h
          rw [← h.2]
          rfl
        · simp [hrange, heq] at h
          subst h
          simp only [EquityState.totalSubscribedFen]
          omega
      · simp [hrange] at h
  | paidInFull _ | forfeited _ _ _ _ | disposedByTransfer _ _
  | disposedByCapReduction _ _ | otherShareholdersLiable _ _ =>
      simp [stepPay] at h

/-- 定理 2.4（失权前全额缴款即转入足额实缴状态）：
无论在普通认缴期还是催缴宽限期内，只要缴清全部剩余未缴出资（`unpaidFen > 0`），即直接进入 `paidInFull`。 -/
theorem art52_stepPay_full_clears_debt (dueDay callSentDay graceDays paidFen unpaidFen : Nat)
    (hpos : 0 < unpaidFen) :
    stepPay (.subscribed dueDay paidFen unpaidFen) unpaidFen =
      some (.paidInFull (paidFen + unpaidFen)) ∧
    stepPay (.called callSentDay graceDays paidFen unpaidFen) unpaidFen =
      some (.paidInFull (paidFen + unpaidFen)) := by
  unfold stepPay
  have hrange : 0 < unpaidFen ∧ unpaidFen ≤ unpaidFen := ⟨hpos, Nat.le_refl _⟩
  simp [hrange]

/-- 定理 2.5（宽限期内部分缴款仅缩减后续失权基数并锁定已实缴股权）：
在已催缴状态下部分缴款 `0 < amountFen < unpaidFen` 后，已实缴份额增加 `amountFen`，
待失权基数缩减为 `unpaidFen - amountFen`。 -/
theorem art52_stepPay_partial_reduces_unpaid_only
    (callSentDay graceDays paidFen unpaidFen amountFen : Nat)
    (hpos : 0 < amountFen) (hlt : amountFen < unpaidFen) :
    stepPay (.called callSentDay graceDays paidFen unpaidFen) amountFen =
      some (.called callSentDay graceDays (paidFen + amountFen) (unpaidFen - amountFen)) := by
  unfold stepPay
  have hrange : 0 < amountFen ∧ amountFen ≤ unpaidFen := ⟨hpos, by omega⟩
  have hne : amountFen ≠ unpaidFen := by omega
  simp [hrange, hne]

/-- 定理 2.6（失权通知一经发出即不可借普通缴款直接恢复）：
处于 `forfeited`、`disposedByTransfer`、`disposedByCapReduction`、`otherShareholdersLiable`
或 `paidInFull` 状态时，对任意金额调用 `stepPay` 均返回 `none`。 -/
theorem art52_pay_after_forfeiture_none (noticeSentDay disposalDeadlineDay paidFen unpaidFen amt : Nat) :
    stepPay (.forfeited noticeSentDay disposalDeadlineDay paidFen unpaidFen) amt = none ∧
    stepPay (.disposedByTransfer paidFen unpaidFen) amt = none ∧
    stepPay (.disposedByCapReduction paidFen unpaidFen) amt = none ∧
    stepPay (.otherShareholdersLiable paidFen unpaidFen) amt = none ∧
    stepPay (.paidInFull (paidFen + unpaidFen)) amt = none := by
  simp [stepPay]

/-- 定理 2.7（第51条第1款、第52条第1款书面催缴充要条件）：
对第52条失权程序，发出催缴书成功进入 `called` 状态，当且仅当存在未缴出资、已逾出资日、
采用书面形式、载明宽限期且宽限期不少于 60 日。 -/
theorem art52_call_some_iff (dueDay paidFen unpaidFen callSentDay g : Nat)
    (isWritten : Bool) (graceDays : Option Nat) :
    stepSendCallNotice (.subscribed dueDay paidFen unpaidFen) callSentDay isWritten graceDays =
      some (.called callSentDay g paidFen unpaidFen) ↔
      0 < unpaidFen ∧ dueDay < callSentDay ∧ isWritten = true ∧ graceDays = some g ∧ 60 ≤ g := by
  unfold stepSendCallNotice art51CallRequired
  simp only [decide_eq_true_eq, and_assoc]
  cases graceDays with
  | none =>
      simp
  | some g' =>
      by_cases hcond : 0 < unpaidFen ∧ dueDay < callSentDay ∧ isWritten = true ∧ 60 ≤ g'
      · simp [hcond]
        rintro rfl
        exact hcond.2.2.2
      · simp [hcond]
        intro h1 h2 h3 hg
        subst hg
        exact Nat.lt_of_not_ge fun hge => hcond ⟨h1, h2, h3, hge⟩

/-- 定理 2.8（第51–52条瑕疵催缴一律拒否）：
凡存在无未缴出资、未逾出资日、非书面催缴、未载明宽限期或宽限期不足 60 日中任一情形，
`stepSendCallNotice` 均返回 `none`。 -/
theorem art52_call_rejects_defects (dueDay paidFen unpaidFen callSentDay : Nat)
    (isWritten : Bool) (graceDays : Option Nat)
    (hbad : unpaidFen = 0 ∨ callSentDay ≤ dueDay ∨ isWritten = false ∨
      graceDays = none ∨ ∃ g, graceDays = some g ∧ g < 60) :
    stepSendCallNotice (.subscribed dueDay paidFen unpaidFen) callSentDay isWritten graceDays = none := by
  unfold stepSendCallNotice art51CallRequired
  simp only [decide_eq_true_eq, and_assoc]
  cases graceDays with
  | none => rfl
  | some g =>
      have hfail : ¬ (0 < unpaidFen ∧ dueDay < callSentDay ∧ isWritten = true ∧ 60 ≤ g) := by
        rcases hbad with h0 | hpre | horal | hnone | ⟨g', hsome, hlt⟩
        · omega
        · omega
        · simp [horal]
        · cases hnone
        · cases hsome
          omega
      simp [hfail]

/-- 定理 2.9（跳过前置催缴程序不得直接发出失权通知）：
处于 `subscribed` 或 `paidInFull` 状态时直接调用 `stepSendForfeitureNotice` 一律返回 `none`。 -/
theorem art52_forfeiture_requires_prior_call
    (dueDay paidFen unpaidFen noticeSentDay disposalDeadlineDay : Nat)
    (isWritten : Bool) (approval : BoardApproval) (cutoff : GraceCutoff) :
    stepSendForfeitureNotice (.subscribed dueDay paidFen unpaidFen)
      noticeSentDay disposalDeadlineDay isWritten approval cutoff = none ∧
    stepSendForfeitureNotice (.paidInFull (paidFen + unpaidFen))
      noticeSentDay disposalDeadlineDay isWritten approval cutoff = none := by
  simp [stepSendForfeitureNotice]

/-- 定理 2.10（第52条第1款发出失权通知充要条件）。 -/
theorem art52_forfeiture_some_iff
    (callSentDay graceDays paidFen unpaidFen noticeSentDay disposalDeadlineDay : Nat)
    (isWritten : Bool) (approval : BoardApproval) (cutoff : GraceCutoff) :
    stepSendForfeitureNotice (.called callSentDay graceDays paidFen unpaidFen)
      noticeSentDay disposalDeadlineDay isWritten approval cutoff =
      some (.forfeited noticeSentDay disposalDeadlineDay paidFen unpaidFen) ↔
      0 < unpaidFen ∧ 60 ≤ graceDays ∧
      callSentDay + graceDays ≤ cutoff.lastDay ∧
      CivilTimeLimits.afterCutoff callSentDay cutoff.lastDay noticeSentDay cutoff.sentAfterClosing = some true ∧
      noticeSentDay < disposalDeadlineDay ∧
      isWritten = true ∧
      boardApprovalValid approval = some true := by
  unfold stepSendForfeitureNotice
  by_cases h :
      0 < unpaidFen ∧ 60 ≤ graceDays ∧
      callSentDay + graceDays ≤ cutoff.lastDay ∧
      CivilTimeLimits.afterCutoff callSentDay cutoff.lastDay noticeSentDay cutoff.sentAfterClosing = some true ∧
      noticeSentDay < disposalDeadlineDay ∧
      isWritten = true ∧
      boardApprovalValid approval = some true
  · simp [h]
  · simp [h]

/-- 定理 2.11（《民法典》第203条第2款宽限期届满边界）。
最后一日在截止时刻前发出通知或缺少截止时刻证据时，失权判断返回 `none`。 -/
theorem art52_forfeiture_rejects_last_day_of_grace
    (callSentDay graceDays paidFen unpaidFen disposalDeadlineDay : Nat)
    (isWritten : Bool) (approval : BoardApproval) (clock : Option Bool)
    (notAfterClosing : clock ≠ some true) :
    stepSendForfeitureNotice (.called callSentDay graceDays paidFen unpaidFen)
      (callSentDay + graceDays) disposalDeadlineDay isWritten approval
      ⟨callSentDay + graceDays, clock⟩ = none := by
  unfold stepSendForfeitureNotice CivilTimeLimits.afterCutoff
  simp [notAfterClosing]

/-- 定理 2.12（非书面通知或董事会决议未通过均阻断失权）。 -/
theorem art52_forfeiture_rejects_oral_or_invalid_board
    (callSentDay graceDays paidFen unpaidFen noticeSentDay disposalDeadlineDay : Nat)
    (isWritten : Bool) (approval : BoardApproval) (cutoff : GraceCutoff)
    (hbad : isWritten = false ∨ boardApprovalValid approval ≠ some true) :
    stepSendForfeitureNotice (.called callSentDay graceDays paidFen unpaidFen)
      noticeSentDay disposalDeadlineDay isWritten approval cutoff = none := by
  unfold stepSendForfeitureNotice
  have hfail : ¬ (0 < unpaidFen ∧ 60 ≤ graceDays ∧ callSentDay + graceDays ≤ cutoff.lastDay ∧
      CivilTimeLimits.afterCutoff callSentDay cutoff.lastDay noticeSentDay cutoff.sentAfterClosing = some true ∧
      noticeSentDay < disposalDeadlineDay ∧ isWritten = true ∧
      boardApprovalValid approval = some true) := by
    rcases hbad with horal | hboard
    · simp [horal]
    · intro h
      exact hboard h.2.2.2.2.2.2
  simp [hfail]

/-- 定理 2.13（第52条第1款仅丧失未缴纳出资的股权，已实缴股权恒受保护且总额守恒）：
任意合规失权迁移均保留原 `paidFen` 不变，仅将 `unpaidFen` 记入失权份额，认缴总额严格守恒。 -/
theorem art52_forfeiture_preserves_paid_equity
    (callSentDay graceDays paidFen unpaidFen noticeSentDay disposalDeadlineDay : Nat)
    (isWritten : Bool) (approval : BoardApproval) (cutoff : GraceCutoff) (st' : EquityState)
    (h : stepSendForfeitureNotice (.called callSentDay graceDays paidFen unpaidFen)
      noticeSentDay disposalDeadlineDay isWritten approval cutoff = some st') :
    st' = .forfeited noticeSentDay disposalDeadlineDay paidFen unpaidFen ∧
    st'.totalSubscribedFen = paidFen + unpaidFen := by
  unfold stepSendForfeitureNotice at h
  by_cases hcond :
      0 < unpaidFen ∧ 60 ≤ graceDays ∧ callSentDay + graceDays ≤ cutoff.lastDay ∧
      CivilTimeLimits.afterCutoff callSentDay cutoff.lastDay noticeSentDay cutoff.sentAfterClosing = some true ∧
      noticeSentDay < disposalDeadlineDay ∧ isWritten = true ∧
      boardApprovalValid approval = some true
  · simp [hcond] at h
    subst h
    exact ⟨rfl, rfl⟩
  · simp [hcond] at h

/-- 定理 2.14（第52条第2款 6 个月处置期与逾期补缴责任严格互斥）：
对任意失权状态与任意日期 `day`：
1. 6 个月处置期内（含截止日 `day ≤ disposalDeadlineDay`），不得提前触发其他股东补缴责任；
2. 早于失权发信日或超过 6 个月截止日，不得归类为 6 个月内合法处置；
3. 任意同一日内，6 个月内处置与逾期触发其他股东补缴责任绝不同时成立。 -/
theorem art52_disposal_and_liability_exclusive
    (noticeSentDay disposalDeadlineDay paidFen unpaidFen day : Nat) (byTransfer : Bool)
    (noTimelyDisposition : Option Bool) :
    (day ≤ disposalDeadlineDay →
      stepTriggerOtherShareholdersLiability
        (.forfeited noticeSentDay disposalDeadlineDay paidFen unpaidFen) day noTimelyDisposition = none) ∧
    ((day < noticeSentDay ∨ disposalDeadlineDay < day) →
      stepDisposeWithin6Months
        (.forfeited noticeSentDay disposalDeadlineDay paidFen unpaidFen) day byTransfer = none) ∧
    ¬ ((stepDisposeWithin6Months
          (.forfeited noticeSentDay disposalDeadlineDay paidFen unpaidFen) day byTransfer).isSome ∧
       (stepTriggerOtherShareholdersLiability
          (.forfeited noticeSentDay disposalDeadlineDay paidFen unpaidFen) day noTimelyDisposition).isSome) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    unfold stepTriggerOtherShareholdersLiability
    have hnot : ¬ (disposalDeadlineDay < day) := by omega
    simp [hnot]
  · intro hout
    unfold stepDisposeWithin6Months
    have hnot : ¬ (noticeSentDay ≤ day ∧ day ≤ disposalDeadlineDay) := by omega
    simp [hnot]
  · unfold stepDisposeWithin6Months stepTriggerOtherShareholdersLiability
    by_cases hle : day ≤ disposalDeadlineDay
    · have hnot : ¬ (disposalDeadlineDay < day) := by omega
      simp [hnot]
    · have hnot : ¬ (noticeSentDay ≤ day ∧ day ≤ disposalDeadlineDay) := by omega
      simp [hnot]

/-- 定理 2.15（失权后处置与补缴触发的认缴资本守恒）：
无论是 6 个月内转让、减资注销还是逾期触发其他股东按比例补缴，已实缴额与失权未缴额均严格守恒。 -/
theorem art52_post_forfeiture_preserves_capital
    (noticeSentDay disposalDeadlineDay paidFen unpaidFen day : Nat) (byTransfer : Bool)
    (noTimelyDisposition : Option Bool) :
    (∀ st', stepDisposeWithin6Months
        (.forfeited noticeSentDay disposalDeadlineDay paidFen unpaidFen) day byTransfer = some st' →
      st'.totalSubscribedFen = paidFen + unpaidFen) ∧
    (∀ st', stepTriggerOtherShareholdersLiability
        (.forfeited noticeSentDay disposalDeadlineDay paidFen unpaidFen) day noTimelyDisposition = some st' →
      st'.totalSubscribedFen = paidFen + unpaidFen) := by
  constructor
  · intro st' h
    unfold stepDisposeWithin6Months at h
    by_cases hcond : noticeSentDay ≤ day ∧ day ≤ disposalDeadlineDay
    · simp [hcond] at h
      subst h
      cases byTransfer <;> rfl
    · simp [hcond] at h
  · intro st' h
    unfold stepTriggerOtherShareholdersLiability at h
    by_cases hcond : disposalDeadlineDay < day ∧ noTimelyDisposition = some true
    · simp [hcond] at h
      subst h
      rfl
    · simp [hcond] at h

/-! ## 三、第52条第1、3款发信/到达时间差与第52条第2款 × 第224条第2款减资窗口挤压 -/

/-- 只有期限已过且两种处置均已查明未按期完成，才触发补缴。 -/
theorem art52_backfill_requires_verified_noncompletion
    (sent deadline paid unpaid day : Nat) (evidence : Option Bool) :
    stepTriggerOtherShareholdersLiability (.forfeited sent deadline paid unpaid) day evidence =
      some (.otherShareholdersLiable paid unpaid) ↔
      deadline < day ∧ evidence = some true := by
  simp [stepTriggerOtherShareholdersLiability]

/-- 第52条第3款失权异议起诉截止日（自**接到**失权通知之日起 30 日内）。 -/
def art52ObjectionDeadline (noticeReceivedDay : Nat) : Nat :=
  noticeReceivedDay + 30

/-- 第52条第3款从已核实的收到通知之日起算。最后一日须按适用时刻核验。 -/
def art52ObjectionFilingTimely (noticeSentDay filingDay : Nat) (receivedDay : Option Nat)
    (certifiedLastDay : Nat) (filedAfterClosing : Option Bool) : Option Bool := do
  let received ← receivedDay
  if received < noticeSentDay ∨ certifiedLastDay < art52ObjectionDeadline received then none
  else
    let late ← CivilTimeLimits.afterCutoff received certifiedLastDay filingDay filedAfterClosing
    return !late

/-- 缺少实际收件日时，即使已知发件日，也无法从送达计算异议期限。 -/
theorem art52_objection_missing_receipt (sent filing last : Nat) (clock : Option Bool) :
    art52ObjectionFilingTimely sent filing none last clock = none := rfl

inductive CreditorNotice where
  | noneKnown
  | latestVerifiedReceipt (receiptDay : Nat)
  | unknown
  deriving DecidableEq, Repr

/-- 第52条第2款失权减资衔接第224条第2款一般减资债权人保护程序的排期输入。
注：失权减资注销未缴出资实质涉及出资义务清理，不符合第225条第1款简易减资（不得免除股东缴纳出资义务）的适用条件，
故须遵循第224条第2款：决议后 10 日内通知债权人（接到通知起 30 日异议期）、30 日内公告（公告起 45 日异议期）。 -/
structure Art224ReductionSchedule where
  /-- 失权通知发出日（6 个月处置期起算点）。 -/
  noticeSentDay : Nat
  /-- 经历法核定的 6 个月处置截止日。 -/
  disposalDeadlineDay : Nat
  /-- 股东会作出减资注销决议日。 -/
  resolutionDay : Nat
  /-- 决议后发出债权人个别通知所经天数（第224条第2款要求 `≤ 10`）。 -/
  creditorNotifyDelayDays : Nat
  /-- 已核实全体已知债权人收件后的最晚收件日，或已查明没有已知债权人。 -/
  creditorNotice : CreditorNotice
  /-- 决议后在报纸或国家企业信用信息公示系统发布公告所经天数（第224条第2款要求 `≤ 30`）。 -/
  announceDelayDays : Nat
  deriving DecidableEq, Repr

/-- 核验无日期顺延时的第224条第2款减资名义排期。 -/
def art224NominalScheduleValid (s : Art224ReductionSchedule) : Bool :=
  let noticesValid := match s.creditorNotice with
    | .noneKnown => true
    | .latestVerifiedReceipt day =>
      decide (s.creditorNotifyDelayDays ≤ 10 ∧ s.resolutionDay + s.creditorNotifyDelayDays ≤ day)
    | .unknown => false
  noticesValid && decide (s.noticeSentDay < s.disposalDeadlineDay ∧
    s.noticeSentDay ≤ s.resolutionDay ∧ s.announceDelayDays ≤ 30)

/-- 第224条第2款请求清偿或担保期限的名义届满日（未考虑法定休假日顺延）：
同时覆盖未接到通知债权人的公告 45 日异议期与已接到通知债权人的 30 日异议期。 -/
def art224NominalCreditorWindowEnd (s : Art224ReductionSchedule) : Nat :=
  let announcementEnd := s.resolutionDay + s.announceDelayDays + 45
  match s.creditorNotice with
  | .latestVerifiedReceipt day => max announcementEnd (day + 30)
  | _ => announcementEnd

/-- 比较一般减资债权人请求期的名义届满日与六个月处置期限。
名义排期不满足固定 10 日通知或 30 日公告条件时返回 `none`。法定顺延用核定口径判断。 -/
def art224NominalCreditorWindowFits (s : Art224ReductionSchedule) : Option Bool :=
  if art224NominalScheduleValid s then
    some (decide (art224NominalCreditorWindowEnd s ≤ s.disposalDeadlineDay))
  else
    none

/-- The 2026 ordinary LLC registration rule requires filing after the public
notice has run for 45 days. This checks that clock alone, with an already
verified lawful announcement. Actual completion is a separate event. -/
def art224CanApplyInDisposalWindow (s : Art224ReductionSchedule) (filingDate : Nat)
    (ordinaryLlc : Bool) : Option Bool :=
  if !ordinaryLlc ∨ filingDate < samr2026EffectiveDate ∨
      s.resolutionDay < s.noticeSentDay ∨ s.disposalDeadlineDay ≤ s.noticeSentDay then none
  else some (decide (s.resolutionDay + s.announceDelayDays + 45 < s.disposalDeadlineDay))

/-- Assess the creditor protection clock using the legally adjusted last day.
The supplied cutoff attests to lawful publication and notice, and includes
applicable holiday extensions. It does not certify that creditors' individual
payment or security demands have actually been resolved. -/
def art224CreditorProtectionEndsByDeadline (s : Art224ReductionSchedule)
    (verifiedCutoff : Option Nat) : Option Bool := do
  let creditorEnd ← verifiedCutoff
  let receiptVerified := match s.creditorNotice with
    | .noneKnown => true
    | .latestVerifiedReceipt receipt =>
      decide (s.resolutionDay + s.creditorNotifyDelayDays ≤ receipt)
    | .unknown => false
  if !receiptVerified ∨ s.resolutionDay < s.noticeSentDay ∨
      s.disposalDeadlineDay ≤ s.noticeSentDay ∨
      creditorEnd < art224NominalCreditorWindowEnd s then none
  else return decide (creditorEnd ≤ s.disposalDeadlineDay)

/-- If day 45 of the announcement is already the disposal deadline, that
announcement leaves no filing day under the 2026 ordinary LLC rules. -/
theorem art224_announcement_window_requires_later_day
    (s : Art224ReductionSchedule) (filingDate : Nat)
    (active : samr2026EffectiveDate ≤ filingDate) (ordered : s.noticeSentDay ≤ s.resolutionDay)
    (window : s.noticeSentDay < s.disposalDeadlineDay)
    (exactEnd : s.resolutionDay + s.announceDelayDays + 45 = s.disposalDeadlineDay) :
    art224CanApplyInDisposalWindow s filingDate true = some false := by
  simp [art224CanApplyInDisposalWindow, Nat.not_lt.mpr active, Nat.not_lt.mpr ordered,
    Nat.not_le.mpr window, exactEnd]

/-- 定理 3.1（第52条第3款收件日期核验）。 -/
theorem art52_objection_rejects_impossible_receipt (sent received filing last : Nat)
    (clock : Option Bool) (early : received < sent) :
    art52ObjectionFilingTimely sent filing (some received) last clock = none := by
  simp [art52ObjectionFilingTimely, early]

/-- 定理 3.2（第52条第3款在已核定最后一日下的整日边界，不含截止时刻之后的提交）。 -/
theorem art52_objection_timely_iff (sent received filing : Nat) :
    art52ObjectionFilingTimely sent filing (some received) (received + 30) (some false) = some true ↔
      sent ≤ received ∧ received ≤ filing ∧ filing ≤ received + 30 := by
  have period : received < received + 30 := by omega
  by_cases h : received < sent
  · simp [art52ObjectionFilingTimely, h, Nat.not_le.mpr h]
  · by_cases early : filing < received
    · simp [art52ObjectionFilingTimely, art52ObjectionDeadline, h, CivilTimeLimits.afterCutoff,
        early, Nat.not_le.mpr early]
    · by_cases exactDay : filing = received + 30
      · simp [art52ObjectionFilingTimely, art52ObjectionDeadline, h, CivilTimeLimits.afterCutoff,
          exactDay, Nat.le_of_not_gt h, Nat.not_lt.mpr (Nat.le_of_lt period), Nat.not_le.mpr period]
      · simp [art52ObjectionFilingTimely, art52ObjectionDeadline, h, CivilTimeLimits.afterCutoff,
          early, exactDay, Nat.le_of_not_gt h, Nat.le_of_not_gt early, Nat.not_le.mpr period]

/-- 定理 3.3（第52条第1款“发信生效”与第3款“到达起算”时间差）：
只要书面失权通知存在正的送达在途耗时（`sentDay < receivedDay`），则失权生效日严格早于异议期起算日，
且对任意满足 `receivedDay ≤ filingDay`、`sentDay + 30 < filingDay` 与 `filingDay ≤ receivedDay + 30`
的起诉日（特别地含 `filingDay = receivedDay + 30`），尽管距离失权生效日已超过 30 日，
股东向法院起诉仍严格在法定 30 日异议期内（`some true`）。 -/
theorem art52_dispatch_vs_receipt_asymmetry (sentDay receivedDay filingDay : Nat)
    (htransit : sentDay < receivedDay)
    (hrec : receivedDay ≤ filingDay)
    (hlateFromSent : sentDay + 30 < filingDay)
    (hwithinReceipt : filingDay ≤ receivedDay + 30) :
    sentDay < receivedDay ∧
    sentDay + 30 < filingDay ∧
    sentDay + 30 < art52ObjectionDeadline receivedDay ∧
    art52ObjectionFilingTimely sentDay filingDay (some receivedDay) (receivedDay + 30) (some false) = some true := by
  refine ⟨htransit, hlateFromSent, ?_, ?_⟩
  · unfold art52ObjectionDeadline
    omega
  · exact (art52_objection_timely_iff sentDay receivedDay filingDay).mpr
      ⟨by omega, hrec, hwithinReceipt⟩

/-- 定理 3.4（失权异议期可跨过公司早期股权处置节点）：
因第52条第1款采发信生效且第52条第2款未规定公司须待 30 日异议期届满后方可转让失权股权，
当公司于 `disposeDay < receivedDay + 30` 即完成股权转让后，在 `receivedDay + 30` 这一日，
失权股权虽已转让完成，股东的失权异议起诉权依然在法定有效期内（`some true`）。 -/
theorem art52_objection_window_can_outlive_early_disposal
    (sentDay receivedDay disposalDeadlineDay disposeDay paidFen unpaidFen : Nat)
    (hrec : sentDay ≤ receivedDay)
    (hdisp : sentDay ≤ disposeDay ∧ disposeDay ≤ disposalDeadlineDay)
    (hearly : disposeDay < receivedDay + 30) :
    stepDisposeWithin6Months (.forfeited sentDay disposalDeadlineDay paidFen unpaidFen) disposeDay true =
      some (.disposedByTransfer paidFen unpaidFen) ∧
    disposeDay < art52ObjectionDeadline receivedDay ∧
    art52ObjectionFilingTimely sentDay (art52ObjectionDeadline receivedDay) (some receivedDay)
      (art52ObjectionDeadline receivedDay) (some false) = some true := by
  refine ⟨?_, ?_, ?_⟩
  · unfold stepDisposeWithin6Months
    simp [hdisp]
  · unfold art52ObjectionDeadline
    omega
  · unfold art52ObjectionDeadline
    exact (art52_objection_timely_iff sentDay receivedDay (receivedDay + 30)).mpr
      ⟨hrec, by omega, by omega⟩

/-- 定理 3.5（第224条第2款减资窗口核验输入防御校验）。 -/
theorem art224_fits_none_iff (s : Art224ReductionSchedule) :
    art224NominalCreditorWindowFits s = none ↔ art224NominalScheduleValid s = false := by
  unfold art224NominalCreditorWindowFits
  cases h : art224NominalScheduleValid s <;> simp

/-- 定理 3.6（第52条第2款 × 第224条第2款 45 日公告窗口全称挤压定理）：
对任意合规一般减资排期 `s`，只要 `s.resolutionDay + s.announceDelayDays + 45 > s.disposalDeadlineDay`
（特别地，即便决议当日立即公告 `announceDelayDays = 0`，只要决议日滞后于 `disposalDeadlineDay - 45`），
第224条第2款 45 日公告债权人异议期必不可能在失权 6 个月处置期内届满（返回 `some false`）。 -/
theorem art52_art224_window_squeeze_universal (s : Art224ReductionSchedule)
    (hvalid : art224NominalScheduleValid s = true)
    (hoverflow : s.disposalDeadlineDay < s.resolutionDay + s.announceDelayDays + 45) :
    art224NominalCreditorWindowFits s = some false := by
  unfold art224NominalCreditorWindowFits art224NominalCreditorWindowEnd
  cases s.creditorNotice <;>
    (simp only [hvalid, ↓reduceIte, Option.some.injEq, decide_eq_false_iff_not] <;> omega)

/-- 定理 3.7（用满 30 日公告期时的 75 日窗口挤压推论）：
若公司在股东会决议后第 30 日发布公告（`announceDelayDays = 30`），则只要决议日满足
`s.resolutionDay + 75 > s.disposalDeadlineDay`，债权人公告异议期即必然溢出 6 个月处置期。 -/
theorem art52_art224_max_announce_delay_squeeze (s : Art224ReductionSchedule)
    (hvalid : art224NominalScheduleValid s = true)
    (hdelay : s.announceDelayDays = 30)
    (hoverflow : s.disposalDeadlineDay < s.resolutionDay + 75) :
    art224NominalCreditorWindowFits s = some false := by
  apply art52_art224_window_squeeze_universal s hvalid
  omega

/-- 定理 3.8（全生命周期具体算例：第47、51、52、224条第2款串联）：
- 设某有限责任公司第 0 日成立、5 年截止日为第 1826 日，章程出资日为第 1800 日（合规，1827 日则违规）；
- 股东认缴 100 万元（已实缴 40 万元、未缴 60 万元），逾期后于第 1810 日发出书面催缴书（59 日宽限期被拒，60 日宽限期通过）；
- 宽限期内股东部分补缴 10 万元（已实缴升至 50 万元、未缴降至 50 万元）；
- 第 1870 日（宽限期最后一日 24 时前）发失权通知被拒，第 1871 日经 5 人董事会 4 人出席 3 票赞成发出书面失权通知（设 6 个月历法截止日如 2026-01-01 至 2026-07-01 跨 181 日，即第 2052 日），失权后仅丧失未缴 50 万元、保留已实缴 50 万元，且此后普通缴款均返回 `none`；
- 通知在途 5 日（第 1876 日送达），即使公司于第 1891 日（发信后 20 日）即转让股权，股东于第 1906 日（发信后 35 日、送达后 30 日）起诉仍属及时；
- 若走一般减资注销（181 日处置期）：决议当日公告最迟第 `1871 + 136 = 2007` 日可满足窗口、第 `2008` 日溢出；第 30 日公告最迟第 `1871 + 106 = 1977` 日可满足、第 `1978` 日溢出。 -/
theorem art52_full_lifecycle_concrete :
    let s0 : EquityState := .subscribed 1800 40_000_000 60_000_000
    let sCalled : EquityState := .called 1810 60 40_000_000 60_000_000
    let sPartial : EquityState := .called 1810 60 50_000_000 50_000_000
    let sForfeited : EquityState := .forfeited 1871 2052 50_000_000 50_000_000
    let boardOk : BoardApproval := .multiDirectorBoard 3 4 5
    let sched0Ok : Art224ReductionSchedule := ⟨1871, 2052, 2007, 10, .latestVerifiedReceipt 2017, 0⟩
    let sched0Late : Art224ReductionSchedule := ⟨1871, 2052, 2008, 10, .latestVerifiedReceipt 2018, 0⟩
    let sched30Ok : Art224ReductionSchedule := ⟨1871, 2052, 1977, 10, .latestVerifiedReceipt 1987, 30⟩
    let sched30Late : Art224ReductionSchedule := ⟨1871, 2052, 1978, 10, .latestVerifiedReceipt 1988, 30⟩
    llcFiveYearDueDayValid 0 1826 1800 = some true ∧
    llcFiveYearDueDayValid 0 1826 1827 = some false ∧
    stepSendCallNotice s0 1810 true (some 59) = none ∧
    stepSendCallNotice s0 1810 true (some 60) = some sCalled ∧
    stepPay sCalled 10_000_000 = some sPartial ∧
    stepSendForfeitureNotice (.called 1810 59 50_000_000 50_000_000)
      1871 2052 true boardOk ⟨1870, none⟩ = none ∧
    stepSendForfeitureNotice sPartial 1870 2052 true boardOk ⟨1870, some false⟩ = none ∧
    stepSendForfeitureNotice sPartial 1871 2052 true boardOk ⟨1871, none⟩ = none ∧
    stepSendForfeitureNotice sPartial 1871 2052 true boardOk ⟨1870, none⟩ = some sForfeited ∧
    stepPay sForfeited 50_000_000 = none ∧
    stepDisposeWithin6Months sForfeited 1891 true = some (.disposedByTransfer 50_000_000 50_000_000) ∧
    art52ObjectionFilingTimely 1871 1906 (some 1876) 1906 (some false) = some true ∧
    art52ObjectionFilingTimely 1871 1906 (some 1876) 1906 none = none ∧
    art51CallRequired 1800 1810 60_000_000 = true ∧
    stepTriggerOtherShareholdersLiability sForfeited 2052 (some true) = none ∧
    stepTriggerOtherShareholdersLiability sForfeited 2053 none = none ∧
    stepTriggerOtherShareholdersLiability sForfeited 2053 (some false) = none ∧
    stepTriggerOtherShareholdersLiability sForfeited 2053 (some true) = some (.otherShareholdersLiable 50_000_000 50_000_000) ∧
    art224NominalCreditorWindowFits sched0Ok = some true ∧
    art224CanApplyInDisposalWindow sched0Ok 20260501 true = some false ∧
    art224CreditorProtectionEndsByDeadline sched0Ok (some 2052) = some true ∧
    art224CanApplyInDisposalWindow { sched0Ok with resolutionDay := 2006 } 20260501 true = some true ∧
    art224CreditorProtectionEndsByDeadline
      { sched0Ok with resolutionDay := 2006, creditorNotice := .noneKnown } (some 2053) = some false ∧
    art224CreditorProtectionEndsByDeadline
      { sched0Ok with creditorNotice := .unknown } (some 2052) = none ∧
    art224CreditorProtectionEndsByDeadline
      { sched0Ok with creditorNotice := .latestVerifiedReceipt 2016 } (some 2052) = none ∧
    art224CanApplyInDisposalWindow sched0Ok 20260430 true = none ∧
    art224NominalCreditorWindowFits sched0Late = some false ∧
    art224NominalCreditorWindowFits sched30Ok = some true ∧
    art224NominalCreditorWindowFits sched30Late = some false := by
  decide

end CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle
