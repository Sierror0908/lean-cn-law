import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions
import CnLaw.Semantics.CivilCommercial.TrademarkLaw.AgencyAndFiling

/-!
# 《中华人民共和国商标法》第四章、第五章 有效期、续展、变更与无效宣告（第 39–41 条、第 44–46 条）

法源：《中华人民共和国商标法》（2019 年第四次修正，2019-11-01 施行，编号 `cn_03_002`）
第 39、40、41、44、45、46 条（第 42、43 条已由 `TrademarkTransactions` 建模，第 47 条已由 `TrademarkCancellation` 建模）；
配套核对《中华人民共和国商标法实施条例》（2014-05-01 施行）第 12 条第 1、2 款。

## 本模块覆盖内容与核心定理
- 第 39 条 + 实施条例第 12 条第 2 款：10 个自然年有效期自核准注册日起算（含起算日当日，无节假日顺延）；
  **跨条对照定理（第 36 条第 2 款 vs 第 39 条）**：异议不成立而延迟核准注册时，
  自初步审定公告 3 个月期满取得专用权之日至第 39 条十年有效期届满之日的跨度严格大于十年
  （体现避免异议拖延侵蚀十年有效期的立法有意设计，同时受第 36 条第 2 款非恶意使用无追溯力平衡）；
- 第 40 条：期满前 12 个月续展窗口、期满后 6 个月宽展期、续展后自上一届满次日起算 10 年及逾期注销；
- 第 41 条：注册人名义、地址或其他注册事项变更申请（与第 23、24 条另行/重新申请注册区分）；
- 第 44 条：绝对事由无效宣告（第 4/10/11/12/19(4) 条及欺骗/其他不正当手段）——无 5 年时间限制，
  区分商标局依职权宣告（15 日复审 → 9+3 个月 → 30 日起诉）与其他单位个人请求商评委裁定（9+3 个月 → 30 日起诉）；
- 第 45 条：相对事由无效宣告（第 13(2)/(3)、15、16(1)、30、31、32 条）——自注册日起 5 个自然年除斥期间，
  **显性证出第 45 条第 1 款“恶意注册不受五年限制”仅限于驰名商标所有人的文本不对称定理**
  （普通在先权利人遭遇第 15 条代理人抢注或第 32 条恶意抢注满五年后仍受五年期间限制）；
- 第 46 条：无效宣告决定及复审决定/裁定经法定期限届满未救济即生效。
-/

namespace CnLaw.Semantics.CivilCommercial.TrademarkLaw.TermRenewalAndInvalidation

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions
open CnLaw.Semantics.CivilCommercial.TrademarkLaw.AgencyAndFiling

/-! ## 第 39 条与第 40 条：10 年有效期、续展与宽展期及跨第 36 条存续对照 -/

/-- 第 39 条：注册商标自核准注册之日起 10 个自然年有效期届满日（含起算日、无节假日顺延）。 -/
@[legal_model] def art39ValidityEnd : LegalModel (Ymd → TimeOutcome Ymd) :=
  ⟨{ source := family.source .v2019 39 "1"
       "注册商标的有效期为十年，自核准注册之日起计算。"
     supporting := [
       ⟨{ provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例", "2014-05-01", 12, "2"⟩
          quotation := "商标法第三十九条、第四十条规定的注册商标有效期从法定日开始起算，期限最后一月相应日的前一日为期限届满日，该月无相应日的，以该月最后一日为期限届满日。" }, .companionNorm, "按实施条例第12条第2款从核准注册日当日算起，末月相应日前一日届满，无相应日取月末日，不作节假日顺延。"⟩]
     methods := [.literal, .systematic]
     conclusion := "以核准注册日为含首日起算日，调用 TimePeriod 精确计算 10 个自然年有效期届满日（闰年 2 月 29 日自动收束至 2 月 28 日）。"
     scopeNote := "禁止以 3650 天固定天数近似；续展后的下一届有效期起算日见第 40 条。"
     externalFacts := ["商标核准注册之日（有效公历日期）。"] },
   fun approvalDate =>
     computePeriodEnd approvalDate (.years 10) .includeStartDay .noRollover (fun _ => .workday)⟩

theorem art39_standard_ten_year_end :
    art39ValidityEnd.expected ⟨2020, 5, 1⟩ = .determined ⟨2030, 4, 30⟩ := by
  decide

theorem art39_leap_day_clamps_to_feb_28 :
    art39ValidityEnd.expected ⟨2020, 2, 29⟩ = .determined ⟨2030, 2, 28⟩ := by
  decide

/-- **跨条存续跨度对照定理（第 36 条第 2 款 vs 第 39 条）**：
若初步审定公告 3 个月期满日为 2020-05-01，经异议审理延迟至 2021-05-01 方核准注册，
则依第 36 条第 2 款专用权取得日起算于 2020-05-01，而依第 39 条十年有效期自 2021-05-01 起算至 2031-04-30，
总时间跨度严格超过 2020-05-01 起算的普通十年届满日 2030-04-30（期间非恶意使用由第 36 条第 2 款排除追溯力）。 -/
theorem art36_art39_opposition_delay_extends_calendar_horizon :
    let pubEnd : Ymd := ⟨2020, 5, 1⟩
    let delayedApproval : Ymd := ⟨2021, 5, 1⟩
    art39ValidityEnd.expected pubEnd = .determined ⟨2030, 4, 30⟩ ∧
    art39ValidityEnd.expected delayedApproval = .determined ⟨2031, 4, 30⟩ ∧
    (⟨2030, 4, 30⟩ : Ymd).lt ⟨2031, 4, 30⟩ = true := by
  decide

/-- 第 40 条续展窗口、6 个月宽展期、续展有效期与逾期注销评估结果。 -/
@[legal_model] structure Art40RenewalOutcome where
  inRegularTwelveMonthWindow : FactStatus
  inSixMonthGracePeriod : FactStatus
  deregistrationRequired : FactStatus
  nextTermEnd : TimeOutcome Ymd
  deriving DecidableEq, Repr

/-- O(1) 公历次日计算，避免内核规约时展开年份序数循环。 -/
@[legal_auxiliary "O(1)公历次日计算，与TimePeriod公历日历一致"]
def nextCalendarDay (d : Ymd) : Option Ymd :=
  if !d.valid then none
  else if d.day < daysInMonth d.year d.month then some ⟨d.year, d.month, d.day + 1⟩
  else if d.month < 12 then some ⟨d.year, d.month + 1, 1⟩
  else some ⟨d.year + 1, 1, 1⟩

/-- 第 40 条第 1、2 款：有效期满前 12 个月内办理续展；期满后给 6 个月宽展期；
每次续展自上一届有效期满次日起算 10 年并予公告；宽展期满仍未办理则注销。 -/
@[legal_model] def art40RenewalAndGrace :
    LegalModel (DaySchedule → Ymd → Option Ymd → Option (Nat × Nat) → Art40RenewalOutcome) :=
  ⟨{ source := family.source .v2019 40 "1"
       "注册商标有效期满，需要继续使用的，商标注册人应当在期满前十二个月内按照规定办理续展手续；在此期间未能办理的，可以给予六个月的宽展期。每次续展注册的有效期为十年，自该商标上一届有效期满次日起计算。期满未办理续展手续的，注销其注册商标。"
     supporting := [
       ⟨family.source .v2019 40 "2"
         "商标局应当对续展注册的商标予以公告。",
        .relatedProvision, "第40条第2款规定商标局对续展注册予以公告。"⟩,
       ⟨{ provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例", "2014-05-01", 12, "1"⟩
          quotation := "除本条第二款规定的情形外，商标法和本条例规定的各种期限开始的当日不计算在期限内。期限以年或者月计算的，以期限最后一月的相应日为期限届满日；该月无相应日的，以该月最后一日为期限届满日；期限届满日是节假日的，以节假日后的第一个工作日为期限届满日。" }, .companionNorm, "6个月宽展期按实施条例第12条第1款自有效期满日起算并顺延节假日。"⟩,
       ⟨{ provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例", "2014-05-01", 12, "2"⟩
          quotation := "商标法第三十九条、第四十条规定的注册商标有效期从法定日开始起算，期限最后一月相应日的前一日为期限届满日，该月无相应日的，以该月最后一日为期限届满日。" }, .companionNorm, "续展后十年有效期自上一届满次日起含首日计算。"⟩]
     methods := [.literal, .systematic]
     conclusion := "分别检验：是否落入期满前12个自然月常规续展窗、是否落入期满后6个自然月宽展期、宽展期满未办是否触发注销，以及自上一届满次日起算的新一届10年届满日。"
     scopeNote := "所有月/年期间均由 TimePeriod 精确计算，绝不采用 180 天或 365 天近似。"
     externalFacts := ["法定工作日历、上一届有效期届满日、续展申请提交日（none表示至宽展期满未办理）及末日时钟。"] },
   fun sched expiryDay filingOpt clock =>
     let nextTerm := match nextCalendarDay expiryDay with
       | some nextStart => art39ValidityEnd.expected nextStart
       | none => .unknown .invalidDate
     if !expiryDay.valid then ⟨.undetermined, .undetermined, .undetermined, nextTerm⟩
     else
       match expiryDay.subMonthsClamped? 12,
             computePeriodEnd expiryDay (.months 6) .excludeStartDay .rolloverToNextWorkday sched with
       | some regOpen, .determined graceEnd =>
         match filingOpt with
         | none => ⟨.negated, .negated, .established, nextTerm⟩
         | some fDay =>
           if !fDay.valid then ⟨.undetermined, .undetermined, .undetermined, nextTerm⟩
           else
             let inReg := FactStatus.ofBool (regOpen.le fDay && fDay.le expiryDay)
             let inGrace :=
               if expiryDay.lt fDay then
                 deadlineToFactStatus (checkDeadline expiryDay graceEnd fDay clock)
               else .negated
             let dereg := (inReg.or inGrace).not
             ⟨inReg, inGrace, dereg, nextTerm⟩
       | _, _ => ⟨.undetermined, .undetermined, .undetermined, nextTerm⟩⟩

theorem art40_grace_period_avoids_deregistration :
    let allWork : DaySchedule := fun _ => .workday
    let res := art40RenewalAndGrace.expected allWork ⟨2030, 4, 30⟩ (some ⟨2030, 10, 30⟩) (some (720, 1440))
    res.inRegularTwelveMonthWindow = .negated ∧
    res.inSixMonthGracePeriod = .established ∧
    res.deregistrationRequired = .negated ∧
    res.nextTermEnd = .determined ⟨2040, 4, 30⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem art40_no_renewal_triggers_deregistration :
    let allWork : DaySchedule := fun _ => .workday
    (art40RenewalAndGrace.expected allWork ⟨2030, 4, 30⟩ none none).deregistrationRequired = .established :=
  rfl

/-! ## 第 41 条：注册人名义、地址或其他注册事项变更申请 -/

/-- 第 41 条：注册商标变更注册人名义、地址或其他非标志/非增项注册事项，应当提出变更申请。 -/
@[legal_model] def art41ChangeApplicationRequired :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 41 "1"
       "注册商标需要变更注册人的名义、地址或者其他注册事项的，应当提出变更申请。"
     methods := [.literal]
     conclusion := "已注册商标需变更注册人名义、地址或其他可变更注册事项时，应当向商标局提出变更申请。"
     scopeNote := "改变标志本身或扩展核定商品范围适用第23、24条另行/重新申请注册，不适用第41条变更程序。"
     externalFacts := ["是否系已注册商标，以及是否变更注册人名义、地址或其他注册事项。"] },
   fun isRegistered changeName changeAddress changeOtherMatter =>
     isRegistered.and (changeName.or (changeAddress.or changeOtherMatter))⟩

theorem art41_name_change_requires_application (a o : FactStatus) :
    art41ChangeApplicationRequired.expected .established .established a o = .established := by
  cases a <;> cases o <;> rfl

/-! ## 第 44 条：绝对事由及欺骗/不正当手段无效宣告（无 5 年限制） -/

/-- 第 44 条第 1 款两类绝对无效事由与两类程序启动主体。 -/
@[legal_model] structure Art44InvalidationFacts where
  /-- 违反第 4、10、11、12、19 条第 4 款规定。 -/
  violatesAbsoluteProvision : FactStatus
  /-- 以欺骗手段或者其他不正当手段取得注册。 -/
  obtainedByFraudOrImproperMeans : FactStatus
  /-- 是否由商标局依职权宣告（否表示其他单位或个人向商评委提出请求）。 -/
  initiatedByTrademarkOffice : FactStatus
  /-- 自注册日起已经过多年（用于证明第 44 条不受 5 年限制）。 -/
  yearsSinceRegistration : Nat
  deriving DecidableEq, Repr

/-- 第 44 条结果：绝对无效事由是否成立、是否允许启动（不受年数限制）、是否触发 15 日复审环节。 -/
@[legal_model] structure Art44Outcome where
  groundEstablished : FactStatus
  timelyWithoutFiveYearBar : FactStatus
  officeDecisionHas15DayReview : FactStatus
  deriving DecidableEq, Repr

/-- 第 44 条第 1–3 款：绝对事由或以欺骗/其他不正当手段取得注册的，不受 5 年时间限制；
商标局依职权宣告适用 15 日复审 → 9+3 个月复审决定 → 30 日起诉，其他单位个人请求适用商评委 9+3 个月裁定 → 30 日起诉。 -/
@[legal_model] def art44AbsoluteInvalidation :
    LegalModel (Art44InvalidationFacts → Art44Outcome) :=
  ⟨{ source := family.source .v2019 44 "1"
       "已经注册的商标，违反本法第四条、第十条、第十一条、第十二条、第十九条第四款规定的，或者是以欺骗手段或者其他不正当手段取得注册的，由商标局宣告该注册商标无效；其他单位或者个人可以请求商标评审委员会宣告该注册商标无效。"
     supporting := [
       ⟨family.source .v2019 44 "2"
         "商标局做出宣告注册商标无效的决定，应当书面通知当事人。当事人对商标局的决定不服的，可以自收到通知之日起十五日内向商标评审委员会申请复审。商标评审委员会应当自收到申请之日起九个月内做出决定，并书面通知当事人。有特殊情况需要延长的，经国务院工商行政管理部门批准，可以延长三个月。当事人对商标评审委员会的决定不服的，可以自收到通知之日起三十日内向人民法院起诉。",
        .relatedProvision, "第44条第2款规定商标局依职权宣告无效后的15日复审与30日起诉程序。"⟩,
       ⟨family.source .v2019 44 "3"
         "其他单位或者个人请求商标评审委员会宣告注册商标无效的，商标评审委员会收到申请后，应当书面通知有关当事人，并限期提出答辩。商标评审委员会应当自收到申请之日起九个月内做出维持注册商标或者宣告注册商标无效的裁定，并书面通知当事人。有特殊情况需要延长的，经国务院工商行政管理部门批准，可以延长三个月。当事人对商标评审委员会的裁定不服的，可以自收到通知之日起三十日内向人民法院起诉。人民法院应当通知商标裁定程序的对方当事人作为第三人参加诉讼。",
        .relatedProvision, "第44条第3款规定其他单位个人请求宣告无效的9+3个月裁定与30日起诉程序。"⟩]
     methods := [.literal, .systematic]
     conclusion := "凡违反第4/10/11/12/19(4)条或以欺骗及其他不正当手段取得注册的，无论注册经过多少年均不受五年限制；商标局依职权宣告须经15日复审后起诉，他人请求由商评委直接裁定后30日内起诉。"
     scopeNote := "公告及自始不存在溯及力效果见第47条（TrademarkCancellation模块）。"
     externalFacts := ["是否违反上述绝对条款或以欺骗/不正当手段获注、启动程序轨道及具体程序日期。"] },
   fun f =>
     let ground := f.violatesAbsoluteProvision.or f.obtainedByFraudOrImproperMeans
     ⟨ground, ground, ground.and f.initiatedByTrademarkOffice⟩⟩

theorem art44_no_five_year_limit_even_after_ten_years (y : Nat) :
    (art44AbsoluteInvalidation.expected ⟨.established, .negated, .negated, y⟩).timelyWithoutFiveYearBar =
      .established := rfl

/-! ## 第 45 条与第 46 条：相对事由 5 年无效期、恶意注册豁免不对称与决定生效 -/

/-- 第 45 条相对无效宣告审查输入。 -/
@[legal_model] structure Art45RelativeInvalidationFacts where
  registrationDate : Ymd
  petitionDate : Ymd
  petitionClock : Option (Nat × Nat)
  isPriorRightHolderOrInterested : FactStatus
  /-- 违反第 13 条第 2/3 款、第 15 条、第 16 条第 1 款、第 30、31、32 条之一。 -/
  assertsRelativeGround : FactStatus
  /-- 请求人系驰名商标所有人。 -/
  isWellKnownMarkOwner : FactStatus
  /-- 系恶意注册。 -/
  isMaliciousRegistration : FactStatus
  deriving Repr

/-- 第 45 条第 1–3 款：相对事由限自商标注册之日起 5 个自然年内由在先权利人或利害关系人提出；
仅驰名商标所有人对恶意注册不受 5 年限制；商评委 12+6 个月内裁定，30 日内起诉，涉在先权利待决案可中止审查。 -/
@[legal_model] def art45RelativeInvalidationAdmissible :
    LegalModel (DaySchedule → Art45RelativeInvalidationFacts → FactStatus) :=
  ⟨{ source := family.source .v2019 45 "1"
       "已经注册的商标，违反本法第十三条第二款和第三款、第十五条、第十六条第一款、第三十条、第三十一条、第三十二条规定的，自商标注册之日起五年内，在先权利人或者利害关系人可以请求商标评审委员会宣告该注册商标无效。对恶意注册的，驰名商标所有人不受五年的时间限制。"
     supporting := [
       ⟨family.source .v2019 45 "2"
         "商标评审委员会收到宣告注册商标无效的申请后，应当书面通知有关当事人，并限期提出答辩。商标评审委员会应当自收到申请之日起十二个月内做出维持注册商标或者宣告注册商标无效的裁定，并书面通知当事人。有特殊情况需要延长的，经国务院工商行政管理部门批准，可以延长六个月。当事人对商标评审委员会的裁定不服的，可以自收到通知之日起三十日内向人民法院起诉。人民法院应当通知商标裁定程序的对方当事人作为第三人参加诉讼。",
        .relatedProvision, "第45条第2款规定12+6个月审查期限及30日起诉权。"⟩,
       ⟨family.source .v2019 45 "3"
         "商标评审委员会在依照前款规定对无效宣告请求进行审查的过程中，所涉及的在先权利的确定必须以人民法院正在审理或者行政机关正在处理的另一案件的结果为依据的，可以中止审查。中止原因消除后，应当恢复审查程序。",
        .relatedProvision, "第45条第3款规定涉在先权利待决案中止与恢复审查。"⟩,
       ⟨{ provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例", "2014-05-01", 12, "1"⟩
          quotation := "除本条第二款规定的情形外，商标法和本条例规定的各种期限开始的当日不计算在期限内。期限以年或者月计算的，以期限最后一月的相应日为期限届满日；该月无相应日的，以该月最后一日为期限届满日；期限届满日是节假日的，以节假日后的第一个工作日为期限届满日。" }, .companionNorm, "按实施条例第12条第1款以公历5年精确计算五年除斥期间及节假日顺延。"⟩]
     methods := [.literal, .systematic]
     conclusion := "相对事由无效宣告须同时具备主体资格、法定相对事由，且要么在自注册日起5个自然年内提出，要么满足“恶意注册且请求人为驰名商标所有人”之豁免。"
     scopeNote := "严格按文本建模：对非驰名商标的恶意抢注（如第15条代理人抢注或第32条恶意抢注），满5年后依第45条第1款仍受5年限制（须另查是否构成第44条第1款“其他不正当手段”）。"
     externalFacts := ["法定工作日历、注册日、请求日、请求人身份、相对事由、驰名商标身份及恶意注册事实。"] },
   fun sched f =>
     let withinFiveYears := withinCalendarPeriod sched f.registrationDate f.petitionDate
       (.years 5) f.petitionClock
     let wellKnownMaliciousExempt := f.isWellKnownMarkOwner.and f.isMaliciousRegistration
     let timePermitted := withinFiveYears.or wellKnownMaliciousExempt
     f.isPriorRightHolderOrInterested.and (f.assertsRelativeGround.and timePermitted)⟩

@[legal_auxiliary "三值逻辑合取否定的等价展开，供第45条三态刻画复用"]
private theorem art45_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取成立的等价展开，供第45条三态刻画复用"]
private theorem art45_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑未定与非成立且非否定的等价刻画，供第45条三态刻画复用"]
private theorem art45_eq_undetermined_iff (a : FactStatus) :
    a = .undetermined ↔ a ≠ .established ∧ a ≠ .negated := by
  cases a <;> decide

/-- **第 45 条第 1 款完整三态全称入口定理**：
对任意法定工作日历 `sched : DaySchedule` 与任意案件事实 `f : Art45RelativeInvalidationFacts`，
独立锁定请求人主体资格、法定相对事由、五年公历除斥期间与“驰名商标所有人 ∧ 恶意注册”双条件豁免，
精确刻画 `.established`、`.negated` 与 `.undetermined` 三种入口输出。 -/
theorem art45_relative_invalidation_tristate_iff (sched : DaySchedule)
    (f : Art45RelativeInvalidationFacts) :
    let w5 := withinCalendarPeriod sched f.registrationDate f.petitionDate (.years 5) f.petitionClock
    let estCond :=
      f.isPriorRightHolderOrInterested = .established ∧
      f.assertsRelativeGround = .established ∧
      (w5 = .established ∨
        (f.isWellKnownMarkOwner = .established ∧ f.isMaliciousRegistration = .established))
    let negCond :=
      f.isPriorRightHolderOrInterested = .negated ∨
      f.assertsRelativeGround = .negated ∨
      (w5 = .negated ∧
        (f.isWellKnownMarkOwner = .negated ∨ f.isMaliciousRegistration = .negated))
    (art45RelativeInvalidationAdmissible.expected sched f = .established ↔ estCond) ∧
    (art45RelativeInvalidationAdmissible.expected sched f = .negated ↔ negCond) ∧
    (art45RelativeInvalidationAdmissible.expected sched f = .undetermined ↔
      ¬ estCond ∧ ¬ negCond) := by
  dsimp only
  have hEst :
      art45RelativeInvalidationAdmissible.expected sched f = .established ↔
        f.isPriorRightHolderOrInterested = .established ∧
        f.assertsRelativeGround = .established ∧
        (withinCalendarPeriod sched f.registrationDate f.petitionDate (.years 5) f.petitionClock = .established ∨
          (f.isWellKnownMarkOwner = .established ∧ f.isMaliciousRegistration = .established)) := by
    simp only [art45RelativeInvalidationAdmissible, FactStatus.and_eq_established_iff,
      art45_or_eq_established_iff]
  have hNeg :
      art45RelativeInvalidationAdmissible.expected sched f = .negated ↔
        f.isPriorRightHolderOrInterested = .negated ∨
        f.assertsRelativeGround = .negated ∨
        (withinCalendarPeriod sched f.registrationDate f.petitionDate (.years 5) f.petitionClock = .negated ∧
          (f.isWellKnownMarkOwner = .negated ∨ f.isMaliciousRegistration = .negated)) := by
    simp only [art45RelativeInvalidationAdmissible, art45_and_eq_negated_iff,
      FactStatus.or_eq_negated_iff]
  refine ⟨hEst, hNeg, ?_⟩
  rw [art45_eq_undetermined_iff, ← hEst, ← hNeg]

/-- **第 45 条第 1 款期内无需恶意全称定理**：
对任意工作日历与案件，只要主体适格、具备相对事由且在五年公历期间内提出，
无论是否为驰名商标所有人、无论是否存在恶意注册（否定或待查），均满足入口受理条件。 -/
theorem art45_within_five_years_no_malice_needed (sched : DaySchedule)
    (f : Art45RelativeInvalidationFacts)
    (hStanding : f.isPriorRightHolderOrInterested = .established)
    (hGround : f.assertsRelativeGround = .established)
    (hTimely : withinCalendarPeriod sched f.registrationDate f.petitionDate (.years 5) f.petitionClock = .established) :
    art45RelativeInvalidationAdmissible.expected sched f = .established := by
  exact (art45_relative_invalidation_tristate_iff sched f).1.mpr ⟨hStanding, hGround, Or.inl hTimely⟩

/-- **第 45 条第 1 款逾期驰名商标双条件豁免全称定理**：
对任意工作日历与案件，若主体适格、具备相对事由、已逾五年期间且请求人为驰名商标所有人，
则入口结果精确等于 `f.isMaliciousRegistration`（恶意成立→成立、恶意否定→否定、恶意待查→未定）。 -/
theorem art45_overdue_wellKnown_tracks_malice (sched : DaySchedule)
    (f : Art45RelativeInvalidationFacts)
    (hStanding : f.isPriorRightHolderOrInterested = .established)
    (hGround : f.assertsRelativeGround = .established)
    (hOverdue : withinCalendarPeriod sched f.registrationDate f.petitionDate (.years 5) f.petitionClock = .negated)
    (hWellKnown : f.isWellKnownMarkOwner = .established) :
    art45RelativeInvalidationAdmissible.expected sched f = f.isMaliciousRegistration := by
  simp only [art45RelativeInvalidationAdmissible, hStanding, hGround, hOverdue, hWellKnown]
  cases f.isMaliciousRegistration <;> rfl

/-- **非平凡五年除斥期间不对称与双条件豁免复验定理（第 45 条第 1 款）**：
在全工作日历、2019-11-01 注册、主体适格且相对事由成立的对照下：
1. 2025-01-10（逾期）：驰名商标所有人 + 恶意注册 → `.established`；
2. 2025-01-10（逾期）：普通在先权利人 + 恶意注册 → `.negated`；
3. 2025-01-10（逾期）：驰名商标所有人 + 恶意否定 → `.negated`；
4. 2025-01-10（逾期）：驰名商标所有人 + 恶意待查 → `.undetermined`；
5. 2024-10-15（五年期内）：普通在先权利人且恶意否定或待查 → 均 `.established`（期内无需恶意）。 -/
theorem art45_five_year_bar_asymmetry_for_malicious_registration :
    let allWork : DaySchedule := fun _ => .workday
    let wellKnownCase : Art45RelativeInvalidationFacts :=
      { registrationDate := ⟨2019, 11, 1⟩
        petitionDate := ⟨2025, 1, 10⟩
        petitionClock := some (600, 1440)
        isPriorRightHolderOrInterested := .established
        assertsRelativeGround := .established
        isWellKnownMarkOwner := .established
        isMaliciousRegistration := .established }
    let ordinaryVictimCase : Art45RelativeInvalidationFacts :=
      { wellKnownCase with isWellKnownMarkOwner := .negated }
    let wellKnownNoMaliceCase : Art45RelativeInvalidationFacts :=
      { wellKnownCase with isMaliciousRegistration := .negated }
    let wellKnownUnknownMaliceCase : Art45RelativeInvalidationFacts :=
      { wellKnownCase with isMaliciousRegistration := .undetermined }
    let timelyNoMaliceCase : Art45RelativeInvalidationFacts :=
      { wellKnownCase with
        petitionDate := ⟨2024, 10, 15⟩
        isWellKnownMarkOwner := .negated
        isMaliciousRegistration := .negated }
    let timelyUnknownMaliceCase : Art45RelativeInvalidationFacts :=
      { timelyNoMaliceCase with isMaliciousRegistration := .undetermined }
    art45RelativeInvalidationAdmissible.expected allWork wellKnownCase = .established ∧
    art45RelativeInvalidationAdmissible.expected allWork ordinaryVictimCase = .negated ∧
    art45RelativeInvalidationAdmissible.expected allWork wellKnownNoMaliceCase = .negated ∧
    art45RelativeInvalidationAdmissible.expected allWork wellKnownUnknownMaliceCase = .undetermined ∧
    art45RelativeInvalidationAdmissible.expected allWork timelyNoMaliceCase = .established ∧
    art45RelativeInvalidationAdmissible.expected allWork timelyUnknownMaliceCase = .established := by
  decide

/-- 第 46 条：法定期限届满，当事人对商标局无效决定不申请复审或对商评委复审决定/裁定不起诉的，决定或裁定生效。 -/
@[legal_model] def art46InvalidationFinality :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 46 "1"
       "法定期限届满，当事人对商标局宣告注册商标无效的决定不申请复审或者对商标评审委员会的复审决定、维持注册商标或者宣告注册商标无效的裁定不向人民法院起诉的，商标局的决定或者商标评审委员会的复审决定、裁定生效。"
     methods := [.literal]
     conclusion := "相应救济期限届满且当事人未依法提出复审或行政诉讼时，商标局宣告无效决定或商评委复审决定、维持/宣告无效裁定生效。"
     scopeNote := "仅判定无救济期满生效路径；经复审或诉讼后的终局生效另依裁判结果认定。"
     externalFacts := ["相应法定期限（15日或30日）是否届满，以及当事人是否依法申请复审或向法院起诉。"] },
   fun statutoryPeriodExpired remedyFiled =>
     statutoryPeriodExpired.and remedyFiled.not⟩

theorem art46_finality_iff (e r : FactStatus) :
    art46InvalidationFinality.expected e r = .established ↔
      e = .established ∧ r = .negated := by
  cases e <;> cases r <;> decide

end CnLaw.Semantics.CivilCommercial.TrademarkLaw.TermRenewalAndInvalidation
