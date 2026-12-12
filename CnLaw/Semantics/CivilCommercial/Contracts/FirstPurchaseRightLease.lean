import Init

/-!
# CnLaw.Semantics.FirstPurchaseRightLease — 《民法典》房屋承租人优先购买权语义建模与核验

本模块依据《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）合同编
第十四章租赁合同第七百二十六条、第七百二十七条、第七百二十八条（逐字语料见
`corpus/civil_code_contracts.md` 第 951–957 行；注释中阿拉伯数字条号对应语料汉字条号）进行
Lean 4 正面核验。

口径与计量单位：日期以自然数表示日序号；期间计算口径与 `CivilTimeLimits.lean` 一致，依《民法典》
第二百零一条第一款次日起算、闭区间计日（通知之日为 `notifyDay` 时，十五日答复期间为闭区间
`[notifyDay + 1, notifyDay + 15]`，通知当日不计入）。未通知或未答复等缺省时点统一以
`Option Nat` 承载（`none` 表示缺省，不静默归零）。

## 核心规则与核验内容

1. **房屋承租人优先购买权及两项法定除外情形**（第 726 条第 1 款）：出租人出卖租赁房屋时，承租人享有以同等条件优先购买的权利；但房屋按份共有人行使优先购买权或者出租人将房屋出卖给近亲属的除外。经证明，非租赁房屋、按份共有人行使优先购买权或出卖给近亲属任一情形成立时，承租人不享有优先购买权（`art726_preemption_iff`、`art726_coowner_excludes_preemption`、`art726_close_relative_excludes_preemption`、`art726_non_house_excludes_preemption`）。
2. **十五日答复期间与视为放弃**（第 726 条第 2 款）：出租人履行通知义务后，承租人在十五日内未明确表示购买的，视为承租人放弃优先购买权。经证明，未履行通知义务（`notifyDay = none`）时不发生十五日内未答复视为放弃的效果（`art726_no_notice_never_waived`）；履行通知义务后，承租人具备优先购买权且符合同等条件时，有效行使优先购买权与视为放弃互斥且穷尽（`art726_notified_exercise_waiver_partition`）。具体算例（`art726_fifteen_day_window_concrete`）：第 100 日通知承租人，通知当日第 100 日不计入答复期间，次日第 101 日至第 115 日明确表示购买的可以行使优先购买权，第 116 日（仅逾 1 日）答复或未答复则视为放弃。
3. **委托拍卖的五日前通知与未参加拍卖视为放弃**（第 727 条）：出租人委托拍卖人拍卖租赁房屋的，应当在拍卖五日前通知承租人；承租人未参加拍卖的，视为放弃优先购买权。经证明，未通知（`notifyDay = none`）或距拍卖日不足五日通知的，均不满足五日前通知要件，不发生未参加拍卖视为放弃的后果（`art727_no_notice_untimely`、`art727_timely_notice_iff`、`art727_unattended_timely_waived`、`art727_attended_never_waived`）。具体算例（`art727_five_day_auction_concrete`）：第 100 日拍卖，第 95 日通知符合五日前要求（未参加视为放弃、参加不视为放弃），第 96 日通知（仅迟 1 日）即不符合五日前要求。
4. **侵害优先购买权的赔偿责任与第三人买卖合同效力不受影响**（第 728 条）：出租人未通知承租人或者有其他妨害承租人行使优先购买权情形的，承租人可以请求出租人承担赔偿责任；但出租人与第三人订立的房屋买卖合同的效力不受影响。经证明，赔偿请求权与第三人买卖合同效力相分离，侵害优先购买权本身不改变第三人房屋买卖合同的效力状态（`art728_damages_iff`、`art728_third_party_sale_validity_invariant`、`art728_infringement_concrete`）。

## 边界声明与建模边界

- **与既有 `CnLaw/Semantics/CivilCommercial/Contracts/LeaseTerms.lean` 分工**：既有模块建模《民法典》第 705 条（二十年最长租期）、第 707 条（六个月以上书面形式）与第 716–718 条（转租规则）；本模块建模第 726–728 条房屋承租人优先购买权，条文不重叠、功能互补。
- **与既有 `CnLaw/Semantics/CivilCommercial/Property/CoOwnershipPreemption.lean` 分工**：既有模块建模物权编第 301、305、306 条按份共有人优先购买权及份额比例分配；本模块仅将按份共有人行使优先购买权作为第 726 条第 1 款但书的除外输入参数，不重复建模共有人优先购买权的内部行使规则。
- **建模边界**：本模块不建模“合理期限内通知”之合理性裁量、“同等条件”之价格与履行方式综合认定、近亲属范围之身份核定、其他妨害情形之个案事实认定、损害赔偿具体数额核算，以及第 203 条法定休假日顺延之个案日历调整（个案适用的末日调整须另行核定）；上述裁量与事实问题由审理者认定。
-/

namespace CnLaw.Semantics.FirstPurchaseRightLease

/-! ## 一、承租人优先购买权与十五日答复期间（第 726 条） -/

/-- 法定答复期间长度（第 726 条第 2 款）：十五日。 -/
def replyWindowDays : Nat := 15

/-- 第 726 条房屋出卖通知与答复案件输入。
未履行通知义务时 `notifyDay = none`，未明确表示购买时 `replyDay = none`。 -/
structure SaleNoticeCase where
  /-- 租赁物是否为房屋。 -/
  isHouseLease : Bool
  /-- 房屋按份共有人是否行使优先购买权。 -/
  coOwnerPreempts : Bool
  /-- 出租人是否将房屋出卖给近亲属。 -/
  soldToCloseRelative : Bool
  /-- 承租人主张购买的条件是否符合同等条件（外部事实认定输入）。 -/
  matchesEquivalentTerms : Bool
  /-- 出租人履行通知义务之日序号；`none` 表示未通知。 -/
  notifyDay : Option Nat
  /-- 承租人明确表示购买之日序号；`none` 表示未明确表示购买。 -/
  replyDay : Option Nat
  deriving Repr, DecidableEq

/-- 承租人优先购买权资格判定（第 726 条第 1 款）：
“出租人出卖租赁房屋的，应当在出卖之前的合理期限内通知承租人，承租人享有以同等条件优先购买的权利；但是，房屋按份共有人行使优先购买权或者出租人将房屋出卖给近亲属的除外。”
未建模范围：合理期限与近亲属身份之个案认定。 -/
def hasPreemptionRight (c : SaleNoticeCase) : Bool :=
  c.isHouseLease && !c.coOwnerPreempts && !c.soldToCloseRelative

/-- 十五日答复期间判定（第 726 条第 2 款，结合第 201 条第 1 款次日起算）：
“出租人履行通知义务后，承租人在十五日内未明确表示购买的，视为承租人放弃优先购买权。”
按次日起算的闭区间 `[notifyDay + 1, notifyDay + 15]` 判定。 -/
def withinReplyWindow (notifyDay replyDay : Nat) : Bool :=
  decide (notifyDay < replyDay ∧ replyDay ≤ notifyDay + replyWindowDays)

/-- 逾期未答复视为放弃优先购买权判定（第 726 条第 2 款）：
出租人未履行通知义务（`notifyDay = none`）时不触发视为放弃；履行通知义务后，未明确表示购买（`replyDay = none`）
或不在十五日闭区间内明确表示购买的，视为放弃优先购买权。 -/
def deemedWaivedBySilence (c : SaleNoticeCase) : Bool :=
  match c.notifyDay with
  | none => false
  | some nd =>
    match c.replyDay with
    | none => true
    | some rd => !(withinReplyWindow nd rd)

/-- 承租人有效行使优先购买权判定（第 726 条）：
须同时具备租赁房屋优先购买权资格（无两项除外情形）、符合同等条件、出租人已通知且承租人在十五日闭区间内明确表示购买。 -/
def canExercisePreemption (c : SaleNoticeCase) : Bool :=
  hasPreemptionRight c && c.matchesEquivalentTerms &&
    match c.notifyDay, c.replyDay with
    | some nd, some rd => withinReplyWindow nd rd
    | _, _ => false

/-- 第 726 条第 1 款但书：房屋按份共有人行使优先购买权时，承租人不享有优先购买权。 -/
theorem art726_coowner_excludes_preemption (c : SaleNoticeCase)
    (h : c.coOwnerPreempts = true) :
    hasPreemptionRight c = false ∧ canExercisePreemption c = false := by
  simp [hasPreemptionRight, canExercisePreemption, h]

/-- 第 726 条第 1 款但书：出租人将房屋出卖给近亲属时，承租人不享有优先购买权。 -/
theorem art726_close_relative_excludes_preemption (c : SaleNoticeCase)
    (h : c.soldToCloseRelative = true) :
    hasPreemptionRight c = false ∧ canExercisePreemption c = false := by
  simp [hasPreemptionRight, canExercisePreemption, h]

/-- 第 726 条第 1 款主体客体要件：非租赁房屋不适用房屋承租人优先购买权。 -/
theorem art726_non_house_excludes_preemption (c : SaleNoticeCase)
    (h : c.isHouseLease = false) :
    hasPreemptionRight c = false ∧ canExercisePreemption c = false := by
  simp [hasPreemptionRight, canExercisePreemption, h]

/-- 第 726 条第 1 款全称充要条件：承租人享有优先购买权，当且仅当系租赁房屋、按份共有人未行使优先购买权且非出卖给近亲属。 -/
theorem art726_preemption_iff (c : SaleNoticeCase) :
    hasPreemptionRight c = true ↔
      c.isHouseLease = true ∧ c.coOwnerPreempts = false ∧ c.soldToCloseRelative = false := by
  cases h1 : c.isHouseLease <;> cases h2 : c.coOwnerPreempts <;> cases h3 : c.soldToCloseRelative <;>
    simp [hasPreemptionRight, h1, h2, h3]

/-- 第 726 条第 2 款未通知分支：出租人未履行通知义务（`notifyDay = none`）的，不视为承租人放弃优先购买权。 -/
theorem art726_no_notice_never_waived (c : SaleNoticeCase)
    (h : c.notifyDay = none) :
    deemedWaivedBySilence c = false := by
  simp [deemedWaivedBySilence, h]

/-- 第 726 条第 2 款未答复分支：出租人履行通知义务后，承租人未明确表示购买（`replyDay = none`）的，视为放弃优先购买权。 -/
theorem art726_no_reply_after_notice_waived (c : SaleNoticeCase) (nd : Nat)
    (hN : c.notifyDay = some nd) (hR : c.replyDay = none) :
    deemedWaivedBySilence c = true := by
  simp [deemedWaivedBySilence, hN, hR]

/-- 第 726 条第 2 款期间充要条件：答复日落入十五日内，当且仅当位于次日起算的闭区间 `[nd + 1, nd + 15]`。 -/
theorem art726_reply_window_iff (nd rd : Nat) :
    withinReplyWindow nd rd = true ↔ nd < rd ∧ rd ≤ nd + 15 := by
  unfold withinReplyWindow replyWindowDays
  exact decide_eq_true_iff

/-- 第 726 条互斥穷尽不变量（守恒）：承租人具备优先购买权、符合同等条件且出租人已通知时，
有效行使优先购买权与视为放弃优先购买权二者严格互斥且穷尽。 -/
theorem art726_notified_exercise_waiver_partition (c : SaleNoticeCase) (nd : Nat)
    (hRight : hasPreemptionRight c = true)
    (hEq : c.matchesEquivalentTerms = true)
    (hN : c.notifyDay = some nd) :
    canExercisePreemption c = !(deemedWaivedBySilence c) := by
  cases hR : c.replyDay with
  | none =>
    simp [canExercisePreemption, deemedWaivedBySilence, hRight, hEq, hN, hR]
  | some rd =>
    cases hW : withinReplyWindow nd rd <;>
      simp [canExercisePreemption, deemedWaivedBySilence, hRight, hEq, hN, hR, hW]

/-- 第 726 条具体算例：第 100 日通知承租人，通知当日第 100 日不计入期间，第 101 日与第 115 日答复可以行使，
第 116 日答复（逾 1 日）与未答复均视为放弃；未通知时不视为放弃；按份共有人行使优先购买权或出卖给近亲属时承租人无权行使。 -/
theorem art726_fifteen_day_window_concrete :
    let mk (co rel eq : Bool) (n r : Option Nat) : SaleNoticeCase :=
      { isHouseLease := true, coOwnerPreempts := co, soldToCloseRelative := rel,
        matchesEquivalentTerms := eq, notifyDay := n, replyDay := r }
    canExercisePreemption (mk false false true (some 100) (some 100)) = false ∧
    canExercisePreemption (mk false false true (some 100) (some 101)) = true ∧
    canExercisePreemption (mk false false true (some 100) (some 115)) = true ∧
    canExercisePreemption (mk false false true (some 100) (some 116)) = false ∧
    deemedWaivedBySilence (mk false false true (some 100) (some 116)) = true ∧
    deemedWaivedBySilence (mk false false true (some 100) none) = true ∧
    deemedWaivedBySilence (mk false false true none none) = false ∧
    canExercisePreemption (mk true false true (some 100) (some 105)) = false ∧
    canExercisePreemption (mk false true true (some 100) (some 105)) = false := by
  decide

/-! ## 二、委托拍卖五日前通知与未参加拍卖视为放弃（第 727 条） -/

/-- 拍卖前法定通知提前日数（第 727 条）：五日。 -/
def auctionNoticeMinDays : Nat := 5

/-- 第 727 条委托拍卖通知案件输入。未通知时 `notifyDay = none`。 -/
structure AuctionNoticeCase where
  /-- 拍卖实施之日序号。 -/
  auctionDay : Nat
  /-- 出租人通知承租人之日序号；`none` 表示未通知。 -/
  notifyDay : Option Nat
  /-- 承租人是否参加拍卖。 -/
  attendedAuction : Bool
  deriving Repr, DecidableEq

/-- 拍卖五日前通知要件判定（第 727 条）：
“出租人委托拍卖人拍卖租赁房屋的，应当在拍卖五日前通知承租人。承租人未参加拍卖的，视为放弃优先购买权。”
已通知且满足 `notifyDay + 5 ≤ auctionDay` 时符合五日前通知要求。 -/
def auctionNoticeTimely (c : AuctionNoticeCase) : Bool :=
  match c.notifyDay with
  | none => false
  | some nd => decide (nd + auctionNoticeMinDays ≤ c.auctionDay)

/-- 拍卖情形视为放弃优先购买权判定（第 727 条）：
出租人已在拍卖五日前通知承租人，且承租人未参加拍卖的，视为放弃优先购买权。 -/
def auctionDeemedWaived (c : AuctionNoticeCase) : Bool :=
  auctionNoticeTimely c && !c.attendedAuction

/-- 第 727 条未通知分支：未通知承租人（`notifyDay = none`）的，不符合五日前通知要求，亦不视为放弃。 -/
theorem art727_no_notice_untimely (c : AuctionNoticeCase)
    (h : c.notifyDay = none) :
    auctionNoticeTimely c = false ∧ auctionDeemedWaived c = false := by
  simp [auctionNoticeTimely, auctionDeemedWaived, h]

/-- 第 727 条通知期限充要条件：符合拍卖五日前通知要求，当且仅当存在通知日 `nd` 且 `nd + 5 ≤ auctionDay`。 -/
theorem art727_timely_notice_iff (c : AuctionNoticeCase) :
    auctionNoticeTimely c = true ↔ ∃ nd, c.notifyDay = some nd ∧ nd + 5 ≤ c.auctionDay := by
  cases h : c.notifyDay with
  | none =>
    simp [auctionNoticeTimely, h]
  | some nd =>
    simp [auctionNoticeTimely, auctionNoticeMinDays, h]
    exact decide_eq_true_iff

/-- 第 727 条未参加拍卖后果：出租人已在拍卖五日前通知且承租人未参加拍卖的，视为放弃优先购买权。 -/
theorem art727_unattended_timely_waived (c : AuctionNoticeCase)
    (hT : auctionNoticeTimely c = true) (hA : c.attendedAuction = false) :
    auctionDeemedWaived c = true := by
  simp [auctionDeemedWaived, hT, hA]

/-- 第 727 条参加拍卖情形：承租人参加拍卖的，不视为放弃优先购买权。 -/
theorem art727_attended_never_waived (c : AuctionNoticeCase)
    (hA : c.attendedAuction = true) :
    auctionDeemedWaived c = false := by
  simp [auctionDeemedWaived, hA]

/-- 第 727 条具体算例：第 100 日拍卖，第 95 日通知符合五日前要求（未参加视为放弃、参加不视为放弃），
第 96 日通知（仅迟 1 日）与未通知（`none`）均不符合要求且不视为放弃。 -/
theorem art727_five_day_auction_concrete :
    auctionNoticeTimely { auctionDay := 100, notifyDay := some 95, attendedAuction := false } = true ∧
    auctionDeemedWaived { auctionDay := 100, notifyDay := some 95, attendedAuction := false } = true ∧
    auctionDeemedWaived { auctionDay := 100, notifyDay := some 95, attendedAuction := true } = false ∧
    auctionNoticeTimely { auctionDay := 100, notifyDay := some 96, attendedAuction := false } = false ∧
    auctionDeemedWaived { auctionDay := 100, notifyDay := some 96, attendedAuction := false } = false ∧
    auctionNoticeTimely { auctionDay := 100, notifyDay := none, attendedAuction := false } = false := by
  decide

/-! ## 三、侵害优先购买权的赔偿责任与第三人买卖合同效力（第 728 条） -/

/-- 第 728 条侵害优先购买权与第三人买卖合同效力案件输入。 -/
structure InfringementCase where
  /-- 承租人是否享有优先购买权。 -/
  hasRight : Bool
  /-- 出租人是否依法履行通知义务。 -/
  notifiedTimely : Bool
  /-- 是否存在其他妨害承租人行使优先购买权的情形（外部事实认定输入）。 -/
  otherObstruction : Bool
  /-- 出租人与第三人订立的房屋买卖合同本身是否具备有效要件（外部效力审查输入）。 -/
  thirdPartyContractValid : Bool
  deriving Repr, DecidableEq

/-- 赔偿请求权判定（第 728 条第 1 句）：
“出租人未通知承租人或者有其他妨害承租人行使优先购买权情形的，承租人可以请求出租人承担赔偿责任。” -/
def canClaimDamages (c : InfringementCase) : Bool :=
  c.hasRight && (!c.notifiedTimely || c.otherObstruction)

/-- 第三人房屋买卖合同效力判定（第 728 条第 2 句）：
“但是，出租人与第三人订立的房屋买卖合同的效力不受影响。” -/
def thirdPartySaleEffective (c : InfringementCase) : Bool :=
  c.thirdPartyContractValid

/-- 第 728 条赔偿请求权充要条件：承租人可以请求出租人承担赔偿责任，当且仅当享有优先购买权且出租人未通知或有其他妨害情形。 -/
theorem art728_damages_iff (c : InfringementCase) :
    canClaimDamages c = true ↔
      c.hasRight = true ∧ (c.notifiedTimely = false ∨ c.otherObstruction = true) := by
  cases h1 : c.hasRight <;> cases h2 : c.notifiedTimely <;> cases h3 : c.otherObstruction <;>
    simp [canClaimDamages, h1, h2, h3]

/-- 第 728 条合同效力不变性定理（守恒）：出租人是否通知或是否存在其他妨害优先购买权的情形，
均不改变出租人与第三人订立的房屋买卖合同的效力状态。 -/
theorem art728_third_party_sale_validity_invariant (c : InfringementCase)
    (notified' obstruction' : Bool) :
    thirdPartySaleEffective { c with notifiedTimely := notified', otherObstruction := obstruction' } =
      thirdPartySaleEffective c := by
  rfl

/-- 第 728 条具体算例：未通知或有其他妨害时承租人可请求赔偿且第三人买卖合同仍有效；
依法通知且无妨害时无赔偿请求权；不享有优先购买权时亦无赔偿请求权。 -/
theorem art728_infringement_concrete :
    let unnotified : InfringementCase :=
      { hasRight := true, notifiedTimely := false, otherObstruction := false, thirdPartyContractValid := true }
    let obstructed : InfringementCase :=
      { hasRight := true, notifiedTimely := true, otherObstruction := true, thirdPartyContractValid := true }
    let lawful : InfringementCase :=
      { hasRight := true, notifiedTimely := true, otherObstruction := false, thirdPartyContractValid := true }
    let noRight : InfringementCase :=
      { hasRight := false, notifiedTimely := false, otherObstruction := true, thirdPartyContractValid := true }
    canClaimDamages unnotified = true ∧ thirdPartySaleEffective unnotified = true ∧
    canClaimDamages obstructed = true ∧ thirdPartySaleEffective obstructed = true ∧
    canClaimDamages lawful = false ∧ thirdPartySaleEffective lawful = true ∧
    canClaimDamages noRight = false := by
  decide

/-- Main.lean 演示输出入口：第 726–728 条房屋承租人优先购买权十五日答复、拍卖五日前通知与赔偿/合同效力分离算例。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第726-728条房屋承租人优先购买权"
  let base (n r : Option Nat) : SaleNoticeCase :=
    { isHouseLease := true, coOwnerPreempts := false, soldToCloseRelative := false,
      matchesEquivalentTerms := true, notifyDay := n, replyDay := r }
  IO.println s!"    - 第726条15日答复(第100日通知; 第100/101/115/116日行使): {repr (canExercisePreemption (base (some 100) (some 100)))} / {repr (canExercisePreemption (base (some 100) (some 101)))} / {repr (canExercisePreemption (base (some 100) (some 115)))} / {repr (canExercisePreemption (base (some 100) (some 116)))}"
  IO.println s!"    - 第727条拍卖5日前通知(第100日拍卖; 第95日/第96日/未通知): {repr (auctionNoticeTimely { auctionDay := 100, notifyDay := some 95, attendedAuction := false })} / {repr (auctionNoticeTimely { auctionDay := 100, notifyDay := some 96, attendedAuction := false })} / {repr (auctionNoticeTimely { auctionDay := 100, notifyDay := none, attendedAuction := false })}"
  let infr : InfringementCase :=
    { hasRight := true, notifiedTimely := false, otherObstruction := false, thirdPartyContractValid := true }
  IO.println s!"    - 第728条未通知侵害(可请求赔偿 / 第三人买卖合同仍有效): {repr (canClaimDamages infr)} / {repr (thirdPartySaleEffective infr)}"

end CnLaw.Semantics.FirstPurchaseRightLease
