/-!
# 《民法典》物权编动产善意取得、遗失物二年回复权与一年归国家规则

基于 `corpus/civil_code_property.md` 第三百一十一、三百一十二、三百一十四、三百一十七、三百一十八条及
`corpus/civil_code_property_interp1.md` 第十四、十六、二十条，形式化以下核心规则：
1. 委托物无权处分在满足合同有效、善意（无知情且无重大过失）、合理价格与交付要件时，受让人即时善意取得所有权（第 311 条）；
2. 遗失物原则上不适用即时善意取得，权利人自知道或应当知道受让人之日起二年内（以 730 日建模）享有原物返还请求权，超期后返还请求权消灭、受让人确定取得所有权（第 312 条）；
3. 受让人通过拍卖或向具有经营资格的经营者购得遗失物的，权利人回复原物时须支付受让人所付费用，并就该笔费用享有对无处分权人的全额追偿权；私下非经营渠道购得则无须支付该费用（第 312 条但书）；
4. 拾得人侵占遗失物的，丧失必要保管费用与悬赏报酬请求权（第 317 条）；
5. 遗失物自发布招领公告之日起一年内（以 365 日建模）无人认领的，归国家所有（第 318 条）。

## 建模边界（未建模范围）
- “合理的价格”（解释第 18 条）及交易对象/场所/时机是否符合交易习惯（解释第 16 条）由外部布尔前提传入；
- “二年”与“一年”按平年整日 730 日 / 365 日建模，闰年 366 日及自然月日历换算属外部日历边界；
- 动产上原有担保物权消灭例外（第 313 条）、拾得人故意或重大过失毁损赔偿（第 316 条）及赃物/漂流物/埋藏物特别规则（第 319 条）不在本模块内。
-/

namespace CnLaw.Semantics.LostPropertyAcquisition

/-- 动产脱离原所有权人占有的来源类型。 -/
inductive MovableOrigin where
  /-- 委托占有物（如保管、租赁、借用等）。 -/
  | entrusted
  /-- 遗失物（非基于权利人意思丧失占有）。 -/
  | lost
  deriving Repr, DecidableEq

/-- 动产无权处分流转与遗失物追回审查输入（金额以分为单位，时间以日为单位）。 -/
structure MovableTransferCase where
  origin : MovableOrigin
  /-- 转让合同是否有效（解释第 20 条）。 -/
  contractValid : Bool
  /-- 受让人受让时是否善意且无重大过失（解释第 14、16 条）。 -/
  goodFaith : Bool
  /-- 是否以合理价格转让（第 311 条第 1 款第 2 项）。 -/
  reasonablePrice : Bool
  /-- 是否已完成法定交付（第 311 条第 1 款第 3 项）。 -/
  delivered : Bool
  /-- 是否通过拍卖或向具有经营资格的经营者购得（第 312 条但书）。 -/
  viaAuctionOrLicensedDealer : Bool
  /-- 受让人实际支付的价款（分）。 -/
  pricePaidFen : Nat
  /-- 权利人知道或应当知道受让人之日，`none` 表示尚未知道（2 年回复期尚未起算）。 -/
  knownTransfereeDay : Option Nat
  /-- 权利人向受让人请求返还原物之日，`none` 表示未提出返还请求。 -/
  recoveryClaimDay : Option Nat
  deriving Repr, DecidableEq

/-- 动产无权处分后的物权归属与回复结算结果。 -/
inductive TransferOutcome where
  /-- 受让人依法确定取得所有权（含委托物善意取得或遗失物超 2 年回复期未追回）。 -/
  | transfereeOwns
  /-- 权利人可追回原物，并列明须向受让人支付的费用（分）及可向无处分权人追偿的金额（分）。 -/
  | ownerRecovers (reimburseTransfereeFen : Nat) (recourseAgainstTransferorFen : Nat)
  deriving Repr, DecidableEq

/-- 《民法典》第三百一十一条与第三百一十二条核心判定（2 年按 730 日计）：
"第三百一十二条 所有权人或者其他权利人有权追回遗失物。该遗失物通过转让被他人占有的，
权利人有权向无处分权人请求损害赔偿，或者自知道或者应当知道受让人之日起二年内向受让人请求返还原物；
但是，受让人通过拍卖或者向具有经营资格的经营者购得该遗失物的，权利人请求返还原物时应当支付受让人所付的费用。
权利人向受让人支付所付费用后，有权向无处分权人追偿。" -/
def evaluateMovableTransfer (c : MovableTransferCase) : TransferOutcome :=
  let qualifiesArt311 : Bool :=
    c.contractValid && c.goodFaith && c.reasonablePrice && c.delivered
  match c.origin with
  | .entrusted =>
      if qualifiesArt311 then .transfereeOwns else .ownerRecovers 0 0
  | .lost =>
      let expiredTwoYearBar : Bool :=
        match c.knownTransfereeDay, c.recoveryClaimDay with
        | some k, some claim => decide (claim > k + 730)
        | _, _ => false
      if qualifiesArt311 && expiredTwoYearBar then
        .transfereeOwns
      else
        if c.viaAuctionOrLicensedDealer then
          .ownerRecovers c.pricePaidFen c.pricePaidFen
        else
          .ownerRecovers 0 0

/-- 《民法典》第三百一十七条：
"权利人领取遗失物时，应当向拾得人或者有关部门支付保管遗失物等支出的必要费用。
权利人悬赏寻找遗失物的，领取遗失物时应当按照承诺履行义务。
拾得人侵占遗失物的，无权请求保管遗失物等支出的费用，也无权请求权利人按照承诺履行义务。"

返回 `(payableCustodyExpenseFen, payableRewardFen)`。 -/
def evaluateFinderClaim
    (custodyExpenseFen rewardFen : Nat) (finderEmbezzled : Bool) : Nat × Nat :=
  if finderEmbezzled then (0, 0) else (custodyExpenseFen, rewardFen)

/-- 招领公告后遗失物归属状态。 -/
inductive NoticeOutcome where
  | noticeNotPublished
  | ownerCanStillClaim
  | escheatedToState
  deriving Repr, DecidableEq

/-- 《民法典》第三百一十八条：
"遗失物自发布招领公告之日起一年内无人认领的，归国家所有。"（1 年按 365 日计） -/
def evaluatePublicNoticeEscheat
    (noticePublishedDay : Option Nat) (queryDay : Nat) (claimedByOwner : Bool) : NoticeOutcome :=
  match noticePublishedDay with
  | none => .noticeNotPublished
  | some pubDay =>
      if claimedByOwner || queryDay ≤ pubDay + 365 then
        .ownerCanStillClaim
      else
        .escheatedToState

/-! ### 核心核验定理 -/

/-- 定理 1（第 311 条委托物善意取得与第 312 条遗失物 2 年断崖具体算例）：
同一善意买受人以 50,000 元（5,000,000 分）在拍卖行购得无权处分动产：
- 若为委托物 → 即时取得所有权；
- 若为遗失物，权利人第 100 日知情、第 830 日（恰满 730 日）追回 → 权利人追回并须支付 50,000 元、可向无权处分人追偿 50,000 元；
- 若晚 1 天至第 831 日追回 → 超过 2 年回复期，受让人确定取得所有权；
- 若系私下非经营渠道购得且在第 830 日追回 → 权利人无须支付价款即可追回。 -/
theorem art311_art312_cliff_and_reimbursement_concrete :
    let base : MovableTransferCase :=
      { origin := .lost, contractValid := true, goodFaith := true,
        reasonablePrice := true, delivered := true,
        viaAuctionOrLicensedDealer := true, pricePaidFen := 5_000_000,
        knownTransfereeDay := some 100, recoveryClaimDay := some 830 }
    evaluateMovableTransfer { base with origin := .entrusted } = .transfereeOwns ∧
    evaluateMovableTransfer base = .ownerRecovers 5_000_000 5_000_000 ∧
    evaluateMovableTransfer { base with recoveryClaimDay := some 831 } = .transfereeOwns ∧
    evaluateMovableTransfer { base with viaAuctionOrLicensedDealer := false } = .ownerRecovers 0 0 := by
  decide

/-- 定理 2（第 312 条遗失物 2 年内不受善意取得剥夺）：遗失物在知情之日起 730 日内追回的，
无论受让人是否善意、是否高价购得，权利人恒享有原物返还请求权。 -/
theorem art312_lost_property_recoverable_within_2_years
    (c : MovableTransferCase) (k claim : Nat)
    (hLost : c.origin = .lost)
    (hK : c.knownTransfereeDay = some k)
    (hClaim : c.recoveryClaimDay = some claim)
    (hWithin : claim ≤ k + 730) :
    evaluateMovableTransfer c =
      if c.viaAuctionOrLicensedDealer then
        .ownerRecovers c.pricePaidFen c.pricePaidFen
      else
        .ownerRecovers 0 0 := by
  have hNotGt : ¬ (claim > k + 730) := by omega
  simp [evaluateMovableTransfer, hLost, hK, hClaim, hNotGt]

/-- 定理 3（`Option.none` 未知情分支）：权利人尚未知道受让人（`knownTransfereeDay = none`）时，
2 年回复期尚未起算，遗失物绝不会因超期丧失回复权。 -/
theorem art312_unknown_transferee_never_expires
    (c : MovableTransferCase)
    (hLost : c.origin = .lost)
    (hNone : c.knownTransfereeDay = none) :
    evaluateMovableTransfer c ≠ .transfereeOwns := by
  simp [evaluateMovableTransfer, hLost, hNone]
  split <;> simp

/-- 定理 4（第 312 条但书费用补偿与追偿额精确守恒）：凡权利人依第 312 条追回遗失物，
向受让人支付的费用与可向无处分权人追偿的金额恒相等，且私下渠道购得时均为 0。 -/
theorem art312_reimbursement_equals_recourse
    (c : MovableTransferCase) (reimb recourse : Nat)
    (hOut : evaluateMovableTransfer c = .ownerRecovers reimb recourse) :
    reimb = recourse ∧
    (c.viaAuctionOrLicensedDealer = false → reimb = 0) := by
  unfold evaluateMovableTransfer at hOut
  cases hOrig : c.origin with
  | entrusted =>
      simp only [hOrig] at hOut
      by_cases hQ : (c.contractValid && c.goodFaith && c.reasonablePrice && c.delivered) = true
      · simp [hQ] at hOut
      · simp [hQ] at hOut; rcases hOut with ⟨rfl, rfl⟩; exact ⟨rfl, fun _ => rfl⟩
  | lost =>
      simp only [hOrig] at hOut
      by_cases hE : ((c.contractValid && c.goodFaith && c.reasonablePrice && c.delivered) &&
          match c.knownTransfereeDay, c.recoveryClaimDay with
          | some k, some claim => decide (claim > k + 730)
          | _, _ => false) = true
      · simp [hE] at hOut
      · simp only [hE] at hOut
        cases hAuc : c.viaAuctionOrLicensedDealer <;> simp [hAuc] at hOut
        · rcases hOut with ⟨rfl, rfl⟩; exact ⟨rfl, fun _ => rfl⟩
        · rcases hOut with ⟨rfl, rfl⟩; exact ⟨rfl, fun hF => by contradiction⟩

/-- 定理 5（非善意或合同无效时即便超 2 年亦不得取得）：欠缺第 311 条要件（如恶意受让或合同无效）时，
即使超过 2 年回复期，受让人仍不得主张善意取得。 -/
theorem art311_missing_good_faith_blocks_acquisition
    (c : MovableTransferCase) (hBad : c.goodFaith = false) :
    evaluateMovableTransfer c ≠ .transfereeOwns := by
  unfold evaluateMovableTransfer
  cases c.origin <;> simp [hBad]
  split <;> simp

/-- 定理 6（第 317 条第 3 款侵占失权）：拾得人侵占遗失物的，保管必要费用与悬赏报酬请求权恒全部归零。 -/
theorem art317_embezzlement_forfeits_all_claims (expense reward : Nat) :
    evaluateFinderClaim expense reward true = (0, 0) := by
  rfl

/-- 定理 7（第 317 条正常拾得保管费与悬赏保护）：未侵占时，拾得人依法全额享有必要保管费与悬赏报酬。 -/
theorem art317_honest_finder_preserves_claims (expense reward : Nat) :
    evaluateFinderClaim expense reward false = (expense, reward) := by
  rfl

/-- 定理 8（第 318 条招领公告 1 年归国家断崖具体算例）：
第 100 日发布招领公告，第 465 日（恰满 365 日）仍可认领；第 466 日无人认领则归国家所有；
未发布公告（`none`）绝不触发归国家。 -/
theorem art318_one_year_escheat_cliff_concrete :
    evaluatePublicNoticeEscheat (some 100) 465 false = .ownerCanStillClaim ∧
    evaluatePublicNoticeEscheat (some 100) 466 false = .escheatedToState ∧
    evaluatePublicNoticeEscheat (some 100) 999 true = .ownerCanStillClaim ∧
    evaluatePublicNoticeEscheat none 999 false = .noticeNotPublished := by
  decide

/-- 定理 9（第 318 条 `none` 未公告分支）：未发布招领公告（`noticePublishedDay = none`）时，
无论经过多长时间，遗失物恒不归国家所有。 -/
theorem art318_no_notice_never_escheats (q : Nat) (claimed : Bool) :
    evaluatePublicNoticeEscheat none q claimed = .noticeNotPublished := by
  rfl

/-- 定理 10（第 318 条 1 年内认领全称保护）：在公告发布日起 365 日内，遗失物恒不归国家所有。 -/
theorem art318_within_365_days_never_escheats (pub q : Nat) (claimed : Bool) (hle : q ≤ pub + 365) :
    evaluatePublicNoticeEscheat (some pub) q claimed = .ownerCanStillClaim := by
  simp [evaluatePublicNoticeEscheat, hle]

end CnLaw.Semantics.LostPropertyAcquisition
