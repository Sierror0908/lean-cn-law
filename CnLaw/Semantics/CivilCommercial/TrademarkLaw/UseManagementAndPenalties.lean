import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions
import CnLaw.Semantics.CivilCommercial.TrademarkLaw.AgencyAndFiling

/-!
# 《中华人民共和国商标法》第六章 商标使用的管理（第 48 条、第 50–54 条）

法源：《中华人民共和国商标法》（2019 年第四次修正，2019-11-01 施行，编号 `cn_03_002`）
第 48、50、51、52、53、54 条（第 49、55 条已由 `TrademarkCancellation` 建模）；
配套核对《中华人民共和国商标法实施条例》（2014-05-01 施行）第 12 条第 1 款。

## 本模块覆盖内容与核心定理
- 第 48 条：商标使用的法定定义——商业载体使用 **且** 用于识别商品来源（双要件合取，非来源识别性使用不构成商标使用）；
- 第 50 条：注册商标被撤销、被宣告无效或期满不再续展后，自撤销/无效/注销之日起 **1 个自然年**内不予核准相同或近似申请
  （`TimePeriod.PeriodSpec.years 1` 精确公历年边界）；
- 第 51 条：违反第 6 条强制注册商品销售禁令的行政处罚（责令限期申请注册 + 两档罚款上限：
  违法经营额 `≥ 5 万元` 处 `20%` 以下；无违法经营额或不足 5 万元处 `1 万元` 以下）——
  **全称证明 50,000 元临界点处严格连续且单调不减（无断崖）**；
- 第 52 条：未注册商标冒充注册商标或违反第 10 条禁用规定使用的行政处罚（制止、限期改正、可通报 + 同口径连续两档罚款）；
- 第 53 条：违反第 14 条第 5 款商业使用“驰名商标”字样的责令改正与 10 万元定额罚款；
- 第 54 条：对第 49 条撤销/不予撤销决定的 15 日复审 → 9+3 个自然月商评委决定 → 30 日行政起诉时限。
-/

namespace CnLaw.Semantics.CivilCommercial.TrademarkLaw.UseManagementAndPenalties

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions
open CnLaw.Semantics.CivilCommercial.TrademarkLaw.AgencyAndFiling

/-! ## 第 48 条：商标使用的法定定义 -/

/-- 第 48 条明列的商标商业使用载体形态。 -/
@[legal_model, legal_non_action] inductive TrademarkUseMedium where
  | goodsPackagingOrContainer
  | commercialTransactionDocument
  | advertisingExhibitionOrOtherCommerce
  deriving DecidableEq, Repr

@[legal_model] def trademarkUseMedia : LegalModel (List TrademarkUseMedium) :=
  ⟨{ source := family.source .v2019 48 "1"
       "本法所称商标的使用，是指将商标用于商品、商品包装或者容器以及商品交易文书上，或者将商标用于广告宣传、展览以及其他商业活动中，用于识别商品来源的行为。"
     methods := [.literal]
     conclusion := "第48条明列将商标用于商品/包装/容器、商品交易文书、以及广告宣传/展览/其他商业活动三组载体，但均须服务于识别商品来源。"
     scopeNote := "仅在具有识别商品来源功能时构成商标法意义上的商标使用。"
     externalFacts := ["行为人在何种载体上展示标志，以及该展示在客观上是否起到识别商品来源的作用。"] },
   [.goodsPackagingOrContainer, .commercialTransactionDocument, .advertisingExhibitionOrOtherCommerce]⟩

@[legal_model] def trademarkUseMediaMapping :
    LegalModel.EnumerationMapping trademarkUseMedia :=
  { entries := [
      ("将商标用于商品、商品包装或者容器", [.goodsPackagingOrContainer]),
      ("商品交易文书上", [.commercialTransactionDocument]),
      ("将商标用于广告宣传、展览以及其他商业活动中", [.advertisingExhibitionOrOtherCommerce])] }

/-- 第 48 条：构成商标法意义上的“商标的使用”须同时满足商业载体使用且用于识别商品来源。 -/
@[legal_model] def art48IsTrademarkUse :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 48 "1"
       "本法所称商标的使用，是指将商标用于商品、商品包装或者容器以及商品交易文书上，或者将商标用于广告宣传、展览以及其他商业活动中，用于识别商品来源的行为。"
     methods := [.literal]
     conclusion := "商业载体使用与识别商品来源功能二者缺一不可；纯粹装饰性、说明性或仅停留在内部未面向市场识别来源的使用不构成第48条商标使用。"
     scopeNote := "本定义统领第49条连续三年不使用撤销、第57条侵权使用与第64条三年未使用免赔抗辩中的“使用”判断。"
     externalFacts := ["是否将标志用于法定商业载体或商业活动，以及是否用于识别商品来源。"] },
   fun placedInCommerce identifiesSource => placedInCommerce.and identifiesSource⟩

theorem art48_non_source_identifying_not_trademark_use (c : FactStatus) :
    art48IsTrademarkUse.expected c .negated = .negated := by
  cases c <;> rfl

theorem art48_trademark_use_iff (c s : FactStatus) :
    (art48IsTrademarkUse.expected c s = .established ↔
      c = .established ∧ s = .established) ∧
    (art48IsTrademarkUse.expected c s = .negated ↔
      c = .negated ∨ s = .negated) :=
  ⟨FactStatus.and_eq_established_iff c s, FactStatus.and_eq_negated_iff c s⟩

/-! ## 第 50 条：撤销、宣告无效或注销后一年隔离期 -/

/-- 第 50 条：注册商标被撤销、被宣告无效或期满不再续展注销后，自该之日起 1 个自然年内，
商标局对与该商标相同或者近似的商标注册申请不予核准。 -/
@[legal_model] def art50OneYearCoolingOffBar :
    LegalModel (DaySchedule → Ymd → Ymd → Option (Nat × Nat) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 50 "1"
       "注册商标被撤销、被宣告无效或者期满不再续展的，自撤销、宣告无效或者注销之日起一年内，商标局对与该商标相同或者近似的商标注册申请，不予核准。"
     supporting := [
       ⟨{ provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例", "2014-05-01", 12, "1"⟩
          quotation := "除本条第二款规定的情形外，商标法和本条例规定的各种期限开始的当日不计算在期限内。期限以年或者月计算的，以期限最后一月的相应日为期限届满日；该月无相应日的，以该月最后一日为期限届满日；期限届满日是节假日的，以节假日后的第一个工作日为期限届满日。" }, .companionNorm, "按实施条例第12条第1款以公历1年计算一年隔离期及节假日顺延。"⟩]
     methods := [.literal, .systematic]
     conclusion := "前商标发生撤销、宣告无效或期满注销，新申请标志与其相同或近似，且申请日落入自撤销/宣告无效/注销之日起1个自然年内的，商标局不予核准。"
     scopeNote := "采用 TimePeriod 精确公历一年（闰年含 366 天），绝不以 365 天近似；司法解释对部分绝对事由无效或原注册人重新申请的限缩适用另核。"
     externalFacts := ["法定工作日历、撤销/宣告无效/注销之日、新申请日、是否发生法定终止情形及新旧商标是否相同或近似。"] },
   fun sched terminationDay newFilingDay clock terminatedByListedGround sameOrSimilar =>
     let withinOneYear := withinCalendarPeriod sched terminationDay newFilingDay (.years 1) clock
     terminatedByListedGround.and (sameOrSimilar.and withinOneYear)⟩

theorem art50_leap_year_exact_boundary :
    let allWork : DaySchedule := fun _ => .workday
    art50OneYearCoolingOffBar.expected allWork ⟨2024, 1, 15⟩ ⟨2025, 1, 15⟩ (some (720, 1440))
      .established .established = .established ∧
    art50OneYearCoolingOffBar.expected allWork ⟨2024, 1, 15⟩ ⟨2025, 1, 16⟩ (some (720, 1440))
      .established .established = .negated := by
  decide

/-! ## 第 51、52、53 条：两档罚款（连续性证明）与驰名商标违规宣传 10 万元定额罚款 -/

/-- 金额单位为整数“分”（1 元 = 100 分；5 万元 = 5,000,000 分；1 万元 = 1,000,000 分；10 万元 = 10,000,000 分）。
第 51 条与第 52 条共享同一两档行政罚款上限公式：
- 违法经营额 `≥ 5,000,000` 分：上限为违法经营额的 `20%`（即 `turnoverFen / 5`）；
- 无违法经营额或违法经营额 `< 5,000,000` 分：上限为 `1,000,000` 分（1 万元）。 -/
@[legal_model] def art51FineCeilingFen : LegalModel (Option Nat → Nat) :=
  ⟨{ source := family.source .v2019 51 "1"
       "违反本法第六条规定的，由地方工商行政管理部门责令限期申请注册，违法经营额五万元以上的，可以处违法经营额百分之二十以下的罚款，没有违法经营额或者违法经营额不足五万元的，可以处一万元以下的罚款。"
     methods := [.literal]
     conclusion := "以整数分计算第51条法定罚款上限：违法经营额满50000元（5000000分）时为违法经营额的20%，无违法经营额或不足50000元时为10000元（1000000分）。"
     scopeNote := "仅计算罚款法定最高限额（“可以处……以下”），是否并处及幅度内裁量由执法机关依法决定。"
     assumptions := ["全部金额以人民币“分”为整数单位，`none` 表示没有违法经营额，`some t` 表示查明的违法经营额（分），20% 精确表示为整除 `t / 5`（即 `≤ t / 5` 分）。"]
     externalFacts := ["是否违反第6条、查明的违法经营额（分）。"] },
   fun
     | none => 1000000
     | some turnoverFen =>
       if 5000000 ≤ turnoverFen then turnoverFen / 5 else 1000000⟩

/-- **无断崖连续性与单调性全称定理（第 51 条）**：
在临界点 `50,000 元`（`5,000,000 分`）处左右极限精确相等（均为 `10,000 元 = 1,000,000 分`），
且对任意违法经营额 `t₁ ≤ t₂`，罚款上限严格单调不减，不存在逆向断崖。 -/
theorem art51_continuous_at_threshold_and_monotone :
    art51FineCeilingFen.expected (some 4999999) = 1000000 ∧
    art51FineCeilingFen.expected (some 5000000) = 1000000 ∧
    (∀ t₁ t₂ : Nat, t₁ ≤ t₂ →
      art51FineCeilingFen.expected (some t₁) ≤ art51FineCeilingFen.expected (some t₂)) := by
  refine ⟨rfl, rfl, ?_⟩
  intro t₁ t₂ hle
  unfold art51FineCeilingFen
  dsimp only
  split <;> split <;> omega

/-- **第 51 条两档罚款上限精确公式全称定理**：
对任意违法经营额精确锁定无经营额（`none`）与低于 50,000 元（`t < 5_000_000` 分）时固定上限 `1_000_000` 分（1 万元），
以及 `t ≥ 5_000_000` 分时精确等于 `t / 5`（20% 上限）。 -/
theorem art51_fine_ceiling_exact (t : Nat) :
    art51FineCeilingFen.expected none = 1000000 ∧
    (t < 5000000 → art51FineCeilingFen.expected (some t) = 1000000) ∧
    (5000000 ≤ t → art51FineCeilingFen.expected (some t) = t / 5) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro hlt
    have hnot : ¬ (5000000 ≤ t) := by omega
    simp [art51FineCeilingFen, hnot]
  · intro hge
    simp [art51FineCeilingFen, hge]

/-- 第 52 条违规类型与行政措施（制止、限期改正、可通报 + 同口径罚款上限）。 -/
@[legal_model] structure Art52SanctionResult where
  violationEstablished : FactStatus
  stopAndRectifyOrdered : FactStatus
  publicNoticePermitted : FactStatus
  fineCeilingFen : Nat
  deriving DecidableEq, Repr

/-- 第 52 条：将未注册商标冒充注册商标使用，或者使用未注册商标违反第 10 条规定的，
予以制止、限期改正、可通报，并适用与第 51 条相同的两档连续罚款上限。 -/
@[legal_model] def art52UnregisteredMisuseSanction :
    LegalModel (FactStatus → FactStatus → Option Nat → Art52SanctionResult) :=
  ⟨{ source := family.source .v2019 52 "1"
       "将未注册商标冒充注册商标使用的，或者使用未注册商标违反本法第十条规定的，由地方工商行政管理部门予以制止，限期改正，并可以予以通报，违法经营额五万元以上的，可以处违法经营额百分之二十以下的罚款，没有违法经营额或者违法经营额不足五万元的，可以处一万元以下的罚款。"
     methods := [.literal]
     conclusion := "冒充注册商标使用或未注册商标违反第10条禁用规定任一成立，即触发制止、限期改正、可通报及连续两档罚款上限（5万元以上20%以下；不足5万元或无经营额1万元以下）。"
     scopeNote := "未违规时罚款上限归零；已违规时复用精确整数分两档计算。"
     assumptions := ["金额以整数“分”计；5万元 = 5000000分，1万元 = 1000000分。"]
     externalFacts := ["是否将未注册商标冒充注册商标使用、是否使用未注册商标违反第10条、查明的违法经营额。"] },
   fun passedOffAsRegistered violatesArt10 turnoverOpt =>
     let viol := passedOffAsRegistered.or violatesArt10
     let ceiling := match viol with
       | .established =>
         match turnoverOpt with
         | none => 1000000
         | some t => if 5000000 ≤ t then t / 5 else 1000000
       | _ => 0
     ⟨viol, viol, viol, ceiling⟩⟩

theorem art52_continuous_and_monotone_when_violated (t₁ t₂ : Nat) (hle : t₁ ≤ t₂) :
    (art52UnregisteredMisuseSanction.expected .established .negated (some t₁)).fineCeilingFen ≤
    (art52UnregisteredMisuseSanction.expected .established .negated (some t₂)).fineCeilingFen := by
  unfold art52UnregisteredMisuseSanction
  dsimp only
  simp only [FactStatus.or]
  split <;> split <;> omega

theorem art52_no_violation_zero_fine (t : Option Nat) :
    (art52UnregisteredMisuseSanction.expected .negated .negated t).fineCeilingFen = 0 := rfl

/-- **第 52 条四分量及精确罚款上限全称定理**：
对任意冒充注册商标、违反第 10 条及违法经营额输入，锁定全部四项输出及违规成立时的精确两档上限（无经营额或低于 5 万元为 1 万元；`t ≥ 5_000_000` 分为 `t / 5`）与未成立归零。 -/
theorem art52_unregistered_misuse_exact (p v : FactStatus) (turnoverOpt : Option Nat) :
    let viol := p.or v
    let res := art52UnregisteredMisuseSanction.expected p v turnoverOpt
    res.violationEstablished = viol ∧
    res.stopAndRectifyOrdered = viol ∧
    res.publicNoticePermitted = viol ∧
    (viol = .established → turnoverOpt = none → res.fineCeilingFen = 1000000) ∧
    (viol = .established → ∀ t : Nat, turnoverOpt = some t → t < 5000000 → res.fineCeilingFen = 1000000) ∧
    (viol = .established → ∀ t : Nat, turnoverOpt = some t → 5000000 ≤ t → res.fineCeilingFen = t / 5) ∧
    (viol ≠ .established → res.fineCeilingFen = 0) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro hv hNone
    unfold art52UnregisteredMisuseSanction
    dsimp only
    rw [hv, hNone]
  · intro hv t hSome hlt
    have hnot : ¬ (5000000 ≤ t) := by omega
    unfold art52UnregisteredMisuseSanction
    dsimp only
    rw [hv, hSome]
    simp [hnot]
  · intro hv t hSome hge
    unfold art52UnregisteredMisuseSanction
    dsimp only
    rw [hv, hSome]
    simp [hge]
  · intro hNe
    unfold art52UnregisteredMisuseSanction
    dsimp only
    cases h : p.or v
    · exact False.elim (hNe h)
    · rfl
    · rfl

/-- 第 53 条：违反第 14 条第 5 款商业使用“驰名商标”字样的，由地方执法部门责令改正，处 10 万元定额罚款。 -/
@[legal_model] def art53WellKnownAdPenaltyFen : LegalModel (FactStatus → FactStatus × Nat) :=
  ⟨{ source := family.source .v2019 53 "1"
       "违反本法第十四条第五款规定的，由地方工商行政管理部门责令改正，处十万元罚款。"
     methods := [.literal]
     conclusion := "违反第14条第5款将“驰名商标”字样用于商品包装或商业宣传时，触发责令改正并处10万元（10000000分）定额罚款（区别于第51/52条弹性区间罚款）。"
     scopeNote := "法条原文表述为固定数额“处十万元罚款”，行政处罚法一般减免规则（如首违不罚/减轻处罚）属跨法总则裁量，另行核验。"
     assumptions := ["金额以人民币“分”为单位，10万元 = 10000000分。"]
     externalFacts := ["是否违反第14条第5款将“驰名商标”字样用于商品、包装、容器、广告、展览或其他商业活动。"] },
   fun violatedArt14_5 =>
     match violatedArt14_5 with
     | .established => (.established, 10000000)
     | .negated => (.negated, 0)
     | .undetermined => (.undetermined, 0)⟩

theorem art53_violation_fixed_100k_yuan :
    art53WellKnownAdPenaltyFen.expected .established = (.established, 10000000) := rfl

theorem art53_compliant_zero_fine :
    art53WellKnownAdPenaltyFen.expected .negated = (.negated, 0) := rfl

/-- 第 53 条三态全称等式：补充锁定违规状态未明（`.undetermined`）时返回 `(.undetermined, 0)`。 -/
theorem art53_well_known_ad_penalty_eq :
    art53WellKnownAdPenaltyFen.expected .established = (.established, 10000000) ∧
    art53WellKnownAdPenaltyFen.expected .negated = (.negated, 0) ∧
    art53WellKnownAdPenaltyFen.expected .undetermined = (.undetermined, 0) :=
  ⟨rfl, rfl, rfl⟩

/-! ## 第 54 条：撤销或不予撤销决定的 15 日复审、9+3 个月决定与 30 日诉讼 -/

/-- 第 54 条救济时限评估结果。 -/
@[legal_model] structure Art54TimelineStatus where
  reviewRequestTimely : FactStatus
  boardDecisionTimely : FactStatus
  lawsuitTimely : FactStatus
  deriving DecidableEq, Repr

/-- 第 54 条：对商标局撤销或者不予撤销注册商标的决定不服，15 日内向商评委申请复审；
商评委 9 个自然月内（经批准可延长 3 个月）作出决定；收到通知起 30 日内向人民法院起诉。 -/
@[legal_model] def art54RevocationReviewTimeline :
    LegalModel (DaySchedule → Ymd → Ymd → Ymd → Ymd → Ymd → Bool →
      Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat) → Art54TimelineStatus) :=
  ⟨{ source := family.source .v2019 54 "1"
       "对商标局撤销或者不予撤销注册商标的决定，当事人不服的，可以自收到通知之日起十五日内向商标评审委员会申请复审。商标评审委员会应当自收到申请之日起九个月内做出决定，并书面通知当事人。有特殊情况需要延长的，经国务院工商行政管理部门批准，可以延长三个月。当事人对商标评审委员会的决定不服的，可以自收到通知之日起三十日内向人民法院起诉。"
     supporting := [
       ⟨{ provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例", "2014-05-01", 12, "1"⟩
          quotation := "除本条第二款规定的情形外，商标法和本条例规定的各种期限开始的当日不计算在期限内。期限以年或者月计算的，以期限最后一月的相应日为期限届满日；该月无相应日的，以该月最后一日为期限届满日；期限届满日是节假日的，以节假日后的第一个工作日为期限届满日。" }, .companionNorm, "按实施条例第12条第1款精确计算15日、9/12个自然月及30日并顺延节假日。"⟩]
     methods := [.literal, .systematic]
     conclusion := "分别核验15日复审申请、9个自然月（经批准可延3个月）复审决定以及30日行政诉讼起诉三段法定期间。"
     scopeNote := "撤销决定与复审决定的生效及公告终止日另见第55条（TrademarkCancellation模块）。"
     externalFacts := ["法定工作日历、撤销或不予撤销通知收到日、复审申请日、复审决定日、决定收到日、起诉日及是否获准延长3个月。"] },
   fun sched noticeReceived reviewFiled boardDecided boardReceived suitFiled extApproved c1 c2 c3 =>
     let revTimely := withinCalendarPeriod sched noticeReceived reviewFiled (.days 15) c1
     let revMonths := if extApproved then 12 else 9
     let decTimely := withinCalendarPeriod sched reviewFiled boardDecided (.months revMonths) c2
     let suitTimely := withinCalendarPeriod sched boardReceived suitFiled (.days 30) c3
     ⟨revTimely, decTimely, suitTimely⟩⟩

theorem art54_day_15_timely_day_16_late :
    let allWork : DaySchedule := fun _ => .workday
    let onDay15 := art54RevocationReviewTimeline.expected allWork
      ⟨2024, 6, 1⟩ ⟨2024, 6, 16⟩ ⟨2025, 3, 16⟩ ⟨2025, 3, 20⟩ ⟨2025, 4, 19⟩
      false (some (600, 1440)) (some (600, 1440)) (some (600, 1440))
    let onDay16 := art54RevocationReviewTimeline.expected allWork
      ⟨2024, 6, 1⟩ ⟨2024, 6, 17⟩ ⟨2025, 3, 16⟩ ⟨2025, 3, 20⟩ ⟨2025, 4, 19⟩
      false (some (600, 1440)) (some (600, 1440)) (some (600, 1440))
    onDay15.reviewRequestTimely = .established ∧
    onDay15.boardDecisionTimely = .established ∧
    onDay15.lawsuitTimely = .established ∧
    onDay16.reviewRequestTimely = .negated := by
  decide

end CnLaw.Semantics.CivilCommercial.TrademarkLaw.UseManagementAndPenalties
