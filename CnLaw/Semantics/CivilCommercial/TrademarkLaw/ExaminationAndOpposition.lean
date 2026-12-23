import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions
import CnLaw.Semantics.CivilCommercial.TrademarkLaw.AgencyAndFiling

/-!
# 《中华人民共和国商标法》第三章 商标注册的审查和核准（第 28 条至第 38 条）

法源：《中华人民共和国商标法》（2019 年第四次修正，2019-11-01 施行，编号 `cn_03_002`）第 28 条至第 38 条；
配套核对《中华人民共和国商标法实施条例》（2014-05-01 施行）第 12 条第 1 款与第 19 条。

## 本模块覆盖内容与核心定理
- 第 28 条：商标局 9 个自然月审查完毕与初步审定公告规则（`TimePeriod.PeriodSpec.months 9`）；
- 第 29 条：审查意见书（说明或者修正）及申请人未回复不影响审查决定；
- 第 30 条：不符合本法规定或与在先注册/初步审定商标冲突时驳回申请、不予公告；
- 第 31 条 + 实施条例第 19 条：**同日申请且均未使用或同日使用时的单法真空与配套补足证明**——
  先严格证明仅据《商标法》第 31 条原文在同日申请且无在先使用差序时必然返回 `.undetermined`（无唯一胜出者），
  再证明引入《商标法实施条例》第 19 条（30 日举证 → 30 日协商 → 抽签 + 未到场视为放弃）后完成全分支闭合；
- 第 32 条：禁止损害他人现有在先权利，且禁止以不正当手段抢注他人已经使用并有一定影响的商标；
- 第 33 条：初步审定公告起 3 个自然月异议期、双轨异议主体资格矩阵（相对事由限在先权利人/利害关系人；
  绝对事由第 4/10/11/12/19(4) 条允许任何人）及期满无异议核准注册；
- 第 34 条：驳回通知、15 日复审、9 个月（可延 3 个月）复审决定与 30 日行政起诉；
- 第 35 条：异议调查核实 12 个月（可延 6 个月）、**准予注册与不予注册救济程序不对称定理**
  （准予注册时异议人无复审权，须改走第 44/45 条无效宣告；不予注册时被异议人享有 15 日复审与 30 日起诉），
  以及涉在先权利待决案件时可中止审查、原因消除后应当恢复审查；
- 第 36 条：期满未救济决定生效（第 1 款）；异议不成立准予注册的专用权追溯至初步审定公告 3 个月期满之日，
  但公告期满至准予注册决定作出前对他人非恶意使用不具追溯力、恶意致损须赔偿（第 2 款）；
- 第 37 条：注册申请与复审申请及时审查义务；
- 第 38 条：明显错误更正程序，严格限于非实质性内容。
-/

namespace CnLaw.Semantics.CivilCommercial.TrademarkLaw.ExaminationAndOpposition

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions
open CnLaw.Semantics.CivilCommercial.TrademarkLaw.AgencyAndFiling

/-! ## 第 28、29、30 条：9 个月审查、说明修正与驳回申请 -/

/-- 第 28 条：商标局自收到申请文件之日起 9 个自然月内审查完毕；符合本法有关规定的，予以初步审定公告。 -/
@[legal_model] def art28ExaminationAndPublication :
    LegalModel (DaySchedule → Ymd → Ymd → Option (Nat × Nat) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := family.source .v2019 28 "1"
       "对申请注册的商标，商标局应当自收到商标注册申请文件之日起九个月内审查完毕，符合本法有关规定的，予以初步审定公告。"
     supporting := [
       ⟨{ provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例", "2014-05-01", 12, "1"⟩
          quotation := "除本条第二款规定的情形外，商标法和本条例规定的各种期限开始的当日不计算在期限内。期限以年或者月计算的，以期限最后一月的相应日为期限届满日；该月无相应日的，以该月最后一日为期限届满日；期限届满日是节假日的，以节假日后的第一个工作日为期限届满日。" }, .companionNorm, "按实施条例第12条第1款计算9个自然月审查期限。"⟩]
     methods := [.literal, .systematic]
     conclusion := "返回（是否在9个自然月法定审限内完毕, 是否予以初步审定公告）；符合本法有关规定即予初步审定公告。"
     scopeNote := "不自动折算固定天数；审查过程中依法扣除的补正、说明或中止期间另核。"
     externalFacts := ["法定工作日历、申请文件收到日、审查完毕日及是否符合本法有关规定。"] },
   fun sched receiptDay decisionDay clock compliant =>
     (withinCalendarPeriod sched receiptDay decisionDay (.months 9) clock, compliant)⟩

theorem art28_compliant_published (sched : DaySchedule) (r d : Ymd) (c : Option (Nat × Nat)) :
    (art28ExaminationAndPublication.expected sched r d c .established).2 = .established := rfl

/-- 第 29 条：商标局要求说明或修正时，申请人未作说明或修正不影响商标局作出审查决定。 -/
@[legal_model] def art29OfficeActionDecisionAuthority :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 29 "1"
       "在审查过程中，商标局认为商标注册申请内容需要说明或者修正的，可以要求申请人做出说明或者修正。申请人未做出说明或者修正的，不影响商标局做出审查决定。"
     methods := [.literal]
     conclusion := "即使商标局发出了说明或修正要求且申请人未予答复，商标局仍可依法作出审查决定。"
     scopeNote := "仅刻画未回复不阻断审查决定权，不替代对实体是否应核准或驳回的判断。"
     externalFacts := ["审查是否处于进行中、申请人是否已作出说明或修正。"] },
   fun examinationUnderway _applicantResponded => examinationUnderway⟩

theorem art29_nonresponse_does_not_block_decision (r : FactStatus) :
    art29OfficeActionDecisionAuthority.expected .established r = .established := rfl

/-- 第 30 条：不符合本法有关规定，或与他人在同一种或类似商品上已注册或已初步审定商标相同或近似的，驳回申请、不予公告。 -/
@[legal_model] structure Art30Facts where
  violatesStatutoryProvision : FactStatus
  sameOrSimilarGoods : FactStatus
  sameOrSimilarToPriorRegOrPrelim : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30RefusalRequired : LegalModel (Art30Facts → FactStatus) :=
  ⟨{ source := family.source .v2019 30 "1"
       "申请注册的商标，凡不符合本法有关规定或者同他人在同一种商品或者类似商品上已经注册的或者初步审定的商标相同或者近似的，由商标局驳回申请，不予公告。"
     methods := [.literal]
     conclusion := "不符合本法规定，或者在同一种/类似商品上与他人已注册或初步审定商标相同/近似的，应当驳回申请、不予公告。"
     scopeNote := "部分指定商品冲突时的部分驳回程序另见实施条例第21条。"
     externalFacts := ["申请是否违反本法其他条款、商品是否相同或类似、标志是否与他人已注册或初步审定商标相同或近似。"] },
   fun f => f.violatesStatutoryProvision.or (f.sameOrSimilarGoods.and f.sameOrSimilarToPriorRegOrPrelim)⟩

theorem art30_conflict_refuses (v : FactStatus) :
    art30RefusalRequired.expected ⟨v, .established, .established⟩ = .established := by
  cases v <;> rfl

/-! ## 第 31 条 + 实施条例第 19 条：申请在先、同日使用在先与单法并列真空/条例补足证明 -/

/-- 两申请人就相同/类似商品申请相同/近似商标时的比较事实（日期用有效 `Ymd` 比较）。 -/
@[legal_model] structure CompetingApplications where
  filingA : Ymd
  filingB : Ymd
  firstUseA : Option Ymd
  firstUseB : Option Ymd
  deriving DecidableEq, Repr

/-- 优先权裁决胜出者（用于比较单法第 31 条与含条例第 19 条规则）。 -/
@[legal_model, legal_non_action] inductive PriorityWinner where
  | applicantA
  | applicantB
  | unresolved
  deriving DecidableEq, Repr

@[legal_model] def priorityWinners : LegalModel (List PriorityWinner) :=
  ⟨{ source := family.source .v2019 31 "1"
       "两个或者两个以上的商标注册申请人，在同一种商品或者类似商品上，以相同或者近似的商标申请注册的，初步审定并公告申请在先的商标；同一天申请的，初步审定并公告使用在先的商标，驳回其他人的申请，不予公告。"
     methods := [.literal]
     conclusion := "两个竞争申请人比较结果为：先方胜出、后方胜出，或依单一法条文本尚无法确定胜出者（unresolved）。"
     scopeNote := "仅在两人竞争模型下区分三类结果；多于两人可逐对归纳。"
     externalFacts := ["双方申请日及申请前在先使用日期。"] },
   [.applicantA, .applicantB, .unresolved]⟩

@[legal_model] def priorityWinnersMapping :
    LegalModel.EnumerationMapping priorityWinners :=
  { entries := [
      ("初步审定并公告申请在先的商标", [.applicantA]),
      ("初步审定并公告使用在先的商标", [.applicantB]),
      ("同一天申请的", [.unresolved])] }

/-- 仅据《商标法》第 31 条原文的优先顺序规则（忠实不擅自添设抽签或协商规则）。 -/
@[legal_model] def art31StatuteOnlyWinner : LegalModel (CompetingApplications → PriorityWinner) :=
  ⟨{ source := family.source .v2019 31 "1"
       "两个或者两个以上的商标注册申请人，在同一种商品或者类似商品上，以相同或者近似的商标申请注册的，初步审定并公告申请在先的商标；同一天申请的，初步审定并公告使用在先的商标，驳回其他人的申请，不予公告。"
     methods := [.literal]
     conclusion := "申请日不同时初步审定申请在先者；同一天申请时初步审定使用在先者；若同日申请且均未使用或同日开始使用，仅凭本条原文无法确定公告对象（返回 unresolved）。"
     scopeNote := "严格遵守反隐藏冲突原则：第31条单法对同日申请无先用差序留白，实务由《商标法实施条例》第19条（协商与抽签）补足，见 art31WithImplReg19Winner。"
     externalFacts := ["双方经核验的申请日与在先使用日。"] },
   fun c =>
     if !c.filingA.valid || !c.filingB.valid then .unresolved
     else if c.filingA.lt c.filingB then .applicantA
     else if c.filingB.lt c.filingA then .applicantB
     else
       match c.firstUseA, c.firstUseB with
       | some ua, none => if ua.valid then .applicantA else .unresolved
       | none, some ub => if ub.valid then .applicantB else .unresolved
       | some ua, some ub =>
         if !ua.valid || !ub.valid then .unresolved
         else if ua.lt ub then .applicantA
         else if ub.lt ua then .applicantB
         else .unresolved
       | none, none => .unresolved⟩

/-- **单法真空证明（第 31 条）**：同日申请且均未在先使用，或同日申请且同日开始使用时，
仅依据《商标法》第 31 条原文必然输出 `unresolved`，无法单靠本条决定公告对象。 -/
theorem art31_statute_only_same_day_tie_unresolved (d u : Ymd)
    (hd : d.valid = true) (hu : u.valid = true) :
    art31StatuteOnlyWinner.expected ⟨d, d, none, none⟩ = .unresolved ∧
    art31StatuteOnlyWinner.expected ⟨d, d, some u, some u⟩ = .unresolved := by
  have hnd : d.lt d = false := by
    cases d; simp [Ymd.lt]
  have hnu : u.lt u = false := by
    cases u; simp [Ymd.lt]
  simp [art31StatuteOnlyWinner, hd, hu, hnd, hnu]

/-- 《商标法实施条例》第 19 条同日补足裁决输入（协商协议或抽签结果）。 -/
@[legal_model] structure ImplReg19TieBreak where
  negotiationPicked : Option Bool  -- some true => A, some false => B, none => 协商不成
  lotteryPicked : Option Bool      -- some true => A, some false => B, none => 尚未抽签
  deriving DecidableEq, Repr

/-- 第 31 条 + 《商标法实施条例》第 19 条联合规则：同日均未使用或同日使用时，
依次通过 30 日内协商协议与商标局抽签闭合决定唯一初步审定对象。 -/
@[legal_model] def art31WithImplReg19Winner :
    LegalModel (CompetingApplications → ImplReg19TieBreak → PriorityWinner) :=
  ⟨{ source := family.source .v2019 31 "1"
       "两个或者两个以上的商标注册申请人，在同一种商品或者类似商品上，以相同或者近似的商标申请注册的，初步审定并公告申请在先的商标；同一天申请的，初步审定并公告使用在先的商标，驳回其他人的申请，不予公告。"
     supporting := [
       ⟨{ provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例",
                        "2014-05-01", 19, "1"⟩
          quotation := "两个或者两个以上的申请人，在同一种商品或者类似商品上，分别以相同或者近似的商标在同一天申请注册的，各申请人应当自收到商标局通知之日起30日内提交其申请注册前在先使用该商标的证据。同日使用或者均未使用的，各申请人可以自收到商标局通知之日起30日内自行协商，并将书面协议报送商标局；不愿协商或者协商不成的，商标局通知各申请人以抽签的方式确定一个申请人，驳回其他人的注册申请。商标局已经通知但申请人未参加抽签的，视为放弃申请，商标局应当书面通知未参加抽签的申请人。" },
        .companionNorm, "实施条例第19条补足同日申请均未使用或同日使用时的协商与抽签裁决规则。"⟩]
     methods := [.literal, .systematic]
     conclusion := "先依第31条按申请在先与使用在先判定；同日且无使用差序时，依实施条例第19条先采书面协商协议，不成则依抽签确定唯一胜出申请人。"
     scopeNote := "明确区分“单法留白”与“行政法规补足”，防止将已有配套行政法规兜底的条款误判为未补立法漏洞。"
     externalFacts := ["双方申请日、30日内提交的在先使用证据、30日内书面协商协议或抽签结果。"] },
   fun c tb =>
     match art31StatuteOnlyWinner.expected c with
     | .applicantA => .applicantA
     | .applicantB => .applicantB
     | .unresolved =>
       if !c.filingA.valid || !c.filingB.valid then .unresolved
       else match tb.negotiationPicked with
       | some true => .applicantA
       | some false => .applicantB
       | none =>
         match tb.lotteryPicked with
         | some true => .applicantA
         | some false => .applicantB
         | none => .unresolved⟩

theorem art31_impl_reg19_resolves_tie_via_lottery (d : Ymd) (hd : d.valid = true) :
    art31WithImplReg19Winner.expected ⟨d, d, none, none⟩ ⟨none, some true⟩ = .applicantA ∧
    art31WithImplReg19Winner.expected ⟨d, d, none, none⟩ ⟨none, some false⟩ = .applicantB := by
  have hnd : d.lt d = false := by cases d; simp [Ymd.lt]
  simp [art31WithImplReg19Winner, art31StatuteOnlyWinner, hd, hnd]

/-! ## 第 32 条：不得损害在先权利与禁止抢注他人已有一定影响的未注册商标 -/

/-- 第 32 条：损害他人现有在先权利，或以不正当手段抢先注册他人已经使用并有一定影响的商标，均构成禁止注册事由。 -/
@[legal_model] def art32PriorRightsBar :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 32 "1"
       "申请商标注册不得损害他人现有的在先权利，也不得以不正当手段抢先注册他人已经使用并有一定影响的商标。"
     methods := [.literal]
     conclusion := "损害他人现有在先权利（如著作权、姓名权、字号权等），或以不正当手段抢注他人已在先使用并有一定影响的商标，均违反第32条。"
     scopeNote := "仅判定违反第32条之构成；据此提出异议或五年内请求无效宣告另见第33、45条。"
     externalFacts := ["是否损害他人现有在先权利、是否系不正当手段抢注、他人商标是否已经使用并具有一定影响。"] },
   fun harmsExistingPriorRight improperMeans priorUsedWithInfluence sameOrSimilarContext =>
     harmsExistingPriorRight.or
       (improperMeans.and (priorUsedWithInfluence.and sameOrSimilarContext))⟩

theorem art32_prior_right_harm_alone_bars (i p s : FactStatus) :
    art32PriorRightsBar.expected .established i p s = .established := rfl

/-! ## 第 33 条：3 个月异议期与双轨主体资格矩阵 -/

/-- 第 33 条异议审查事实：严格区分相对事由（第 13(2)/(3)、15、16(1)、30、31、32 条）
与绝对事由（第 4、10、11、12、19(4) 条）对应的异议人主体资格。 -/
@[legal_model] structure Art33OppositionFacts where
  publicationDate : Ymd
  filingDate : Ymd
  filingClock : Option (Nat × Nat)
  isPriorRightHolderOrInterested : FactStatus
  assertsRelativeGround : FactStatus   -- 13(2), 13(3), 15, 16(1), 30, 31, 32
  assertsAbsoluteGround : FactStatus   -- 4, 10, 11, 12, 19(4)
  deriving Repr

/-- 第 33 条：判定异议是否在 3 个自然月公告期内且具备法定主体资格。 -/
@[legal_model] def art33OppositionStandingAndWindow :
    LegalModel (DaySchedule → Art33OppositionFacts → FactStatus) :=
  ⟨{ source := family.source .v2019 33 "1"
       "对初步审定公告的商标，自公告之日起三个月内，在先权利人、利害关系人认为违反本法第十三条第二款和第三款、第十五条、第十六条第一款、第三十条、第三十一条、第三十二条规定的，或者任何人认为违反本法第四条、第十条、第十一条、第十二条、第十九条第四款规定的，可以向商标局提出异议。公告期满无异议的，予以核准注册，发给商标注册证，并予公告。"
     supporting := [
       ⟨{ provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例", "2014-05-01", 12, "1"⟩
          quotation := "除本条第二款规定的情形外，商标法和本条例规定的各种期限开始的当日不计算在期限内。期限以年或者月计算的，以期限最后一月的相应日为期限届满日；该月无相应日的，以该月最后一日为期限届满日；期限届满日是节假日的，以节假日后的第一个工作日为期限届满日。" }, .companionNorm, "按实施条例第12条第1款以公历3个月计算异议期及节假日顺延。"⟩]
     methods := [.literal, .systematic]
     conclusion := "须在初步审定公告日起3个自然月内提出；主张相对事由须系在先权利人或利害关系人，主张第4/10/11/12/19(4)条绝对事由则任何人均具主体资格。"
     scopeNote := "采用 TimePeriod 公历3个月精确计算，不用90天固定天数近似。"
     externalFacts := ["法定工作日历、初步审定公告日、异议提出日、异议人身份及所援引法定事由类别。"] },
   fun sched f =>
     let timely := withinCalendarPeriod sched f.publicationDate f.filingDate (.months 3) f.filingClock
     let standing := (f.isPriorRightHolderOrInterested.and f.assertsRelativeGround).or
       f.assertsAbsoluteGround
     timely.and standing⟩

theorem art33_outsider_cannot_oppose_relative_ground_only (sched : DaySchedule)
    (f : Art33OppositionFacts)
    (hOut : f.isPriorRightHolderOrInterested = .negated)
    (hNoAbs : f.assertsAbsoluteGround = .negated) :
    art33OppositionStandingAndWindow.expected sched f = .negated := by
  unfold art33OppositionStandingAndWindow
  dsimp only
  simp [hOut, hNoAbs, fact_negated_and, fact_and_negated, fact_or_negated]

theorem art33_anyone_can_oppose_absolute_ground_within_three_months :
    let allWork : DaySchedule := fun _ => .workday
    let f : Art33OppositionFacts :=
      { publicationDate := ⟨2024, 5, 10⟩
        filingDate := ⟨2024, 8, 10⟩
        filingClock := some (720, 1440)
        isPriorRightHolderOrInterested := .negated
        assertsRelativeGround := .negated
        assertsAbsoluteGround := .established }
    art33OppositionStandingAndWindow.expected allWork f = .established := by
  decide

/-! ## 第 34 条：驳回复审（15 日）、9+3 个月复审审限与 30 日行政诉讼 -/

/-- 第 34 条程序及时性核验结果。 -/
@[legal_model] structure Art34TimelineStatus where
  reviewRequestTimely : FactStatus
  boardDecisionTimely : FactStatus
  lawsuitTimely : FactStatus
  deriving DecidableEq, Repr

/-- 第 34 条：驳回通知送达起 15 日内申请复审；商标评审委员会 9 个自然月内（经批准可延长 3 个月，共 12 个月）作决定；收到复审决定通知起 30 日内向人民法院起诉。 -/
@[legal_model] def art34RefusalReviewTimeline :
    LegalModel (DaySchedule → Ymd → Ymd → Ymd → Ymd → Ymd → Bool →
      Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat) → Art34TimelineStatus) :=
  ⟨{ source := family.source .v2019 34 "1"
       "对驳回申请、不予公告的商标，商标局应当书面通知商标注册申请人。商标注册申请人不服的，可以自收到通知之日起十五日内向商标评审委员会申请复审。商标评审委员会应当自收到申请之日起九个月内做出决定，并书面通知申请人。有特殊情况需要延长的，经国务院工商行政管理部门批准，可以延长三个月。当事人对商标评审委员会的决定不服的，可以自收到通知之日起三十日内向人民法院起诉。"
     supporting := [
       ⟨{ provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例", "2014-05-01", 12, "1"⟩
          quotation := "除本条第二款规定的情形外，商标法和本条例规定的各种期限开始的当日不计算在期限内。期限以年或者月计算的，以期限最后一月的相应日为期限届满日；该月无相应日的，以该月最后一日为期限届满日；期限届满日是节假日的，以节假日后的第一个工作日为期限届满日。" }, .companionNorm, "按实施条例第12条第1款计算15日、9/12个月及30日法定期间与节假日顺延。"⟩]
     methods := [.literal, .systematic]
     conclusion := "分别检验15日复审申请期、9个自然月（经批准延长3个月为12个自然月）复审决定期、30日起诉期。"
     scopeNote := "仅核验三段期间及时性；起诉条件及行政诉讼管辖另依行政诉讼法核验。"
     externalFacts := ["法定工作日历、驳回通知收到日、复审申请日、复审决定日、复审决定收到日、起诉日及是否获批准延长3个月。"] },
   fun sched refusalReceived reviewFiled boardDecided boardReceived suitFiled extApproved c1 c2 c3 =>
     let revTimely := withinCalendarPeriod sched refusalReceived reviewFiled (.days 15) c1
     let revMonths := if extApproved then 12 else 9
     let decTimely := withinCalendarPeriod sched reviewFiled boardDecided (.months revMonths) c2
     let suitTimely := withinCalendarPeriod sched boardReceived suitFiled (.days 30) c3
     ⟨revTimely, decTimely, suitTimely⟩⟩

theorem art34_extension_allows_month_12 :
    let allWork : DaySchedule := fun _ => .workday
    let stNoExt := art34RefusalReviewTimeline.expected allWork
      ⟨2024, 1, 1⟩ ⟨2024, 1, 16⟩ ⟨2024, 12, 16⟩ ⟨2024, 12, 20⟩ ⟨2025, 1, 19⟩
      false (some (600, 1440)) (some (600, 1440)) (some (600, 1440))
    let stExt := art34RefusalReviewTimeline.expected allWork
      ⟨2024, 1, 1⟩ ⟨2024, 1, 16⟩ ⟨2024, 12, 16⟩ ⟨2024, 12, 20⟩ ⟨2025, 1, 19⟩
      true (some (600, 1440)) (some (600, 1440)) (some (600, 1440))
    stNoExt.boardDecisionTimely = .negated ∧ stExt.boardDecisionTimely = .established := by
  decide

/-! ## 第 35 条：异议决定（12+6 个月）、不对称救济与中止审查 -/

/-- 第 35 条第 2、3 款异议决定后的法定救济路径输出。 -/
@[legal_model] structure Art35RemedyPaths where
  opponentCanRequestReview : FactStatus
  opponentMustUseInvalidation : FactStatus
  applicantCanRequestReview : FactStatus
  applicantCanSueWithOpponentAsThirdParty : FactStatus
  boardMaySuspendForPendingPriorRight : FactStatus
  boardMustResumeAfterCauseCleared : FactStatus
  deriving DecidableEq, Repr

/-- 第 35 条第 1–4 款：精确建模商标局准予注册与不予注册两种决定下双方救济路径的法定不对称，
以及涉在先权利待决案时的中止与恢复规则。 -/
@[legal_model] def art35OppositionRemedies :
    LegalModel (FactStatus → FactStatus → FactStatus → Art35RemedyPaths) :=
  ⟨{ source := family.source .v2019 35 "2"
       "商标局做出准予注册决定的，发给商标注册证，并予公告。异议人不服的，可以依照本法第四十四条、第四十五条的规定向商标评审委员会请求宣告该注册商标无效。"
     supporting := [
       ⟨family.source .v2019 35 "1"
         "对初步审定公告的商标提出异议的，商标局应当听取异议人和被异议人陈述事实和理由，经调查核实后，自公告期满之日起十二个月内做出是否准予注册的决定，并书面通知异议人和被异议人。有特殊情况需要延长的，经国务院工商行政管理部门批准，可以延长六个月。",
        .relatedProvision, "第35条第1款规定12个月+6个月异议审查决定期限。"⟩,
       ⟨family.source .v2019 35 "3"
         "商标局做出不予注册决定，被异议人不服的，可以自收到通知之日起十五日内向商标评审委员会申请复审。商标评审委员会应当自收到申请之日起十二个月内做出复审决定，并书面通知异议人和被异议人。有特殊情况需要延长的，经国务院工商行政管理部门批准，可以延长六个月。被异议人对商标评审委员会的决定不服的，可以自收到通知之日起三十日内向人民法院起诉。人民法院应当通知异议人作为第三人参加诉讼。",
        .relatedProvision, "第35条第3款赋予被异议人15日复审与30日起诉权并通知异议人为第三人。"⟩,
       ⟨family.source .v2019 35 "4"
         "商标评审委员会在依照前款规定进行复审的过程中，所涉及的在先权利的确定必须以人民法院正在审理或者行政机关正在处理的另一案件的结果为依据的，可以中止审查。中止原因消除后，应当恢复审查程序。",
        .relatedProvision, "第35条第4款规定涉在先权利待决案的中止与恢复审查。"⟩]
     methods := [.literal, .systematic]
     conclusion := "准予注册时异议人无权申请复审，仅可依第44、45条请求宣告无效；不予注册时被异议人享有15日复审与30日起诉救济（异议人作为第三人参加诉讼）；复审涉在先权利待决案可中止，原因消除后应当恢复。"
     scopeNote := "此救济不对称系2013年修法为遏制恶意异议拖延注册所作有意制度设计（constructiveLeave），模型如实刻画。"
     externalFacts := ["商标局是否作出准予注册决定（否定表示不予注册决定）、是否存在必以另一待决案结果为依据的在先权利、中止原因是否已消除。"] },
   fun approvedRegistration dependsOnPendingCase suspensionCauseCleared =>
     ⟨.negated,
      approvedRegistration,
      approvedRegistration.not,
      approvedRegistration.not,
      approvedRegistration.not.and dependsOnPendingCase,
      approvedRegistration.not.and (dependsOnPendingCase.and suspensionCauseCleared)⟩⟩

/-- **非平凡救济不对称定理（第 35 条第 2 款 vs 第 3 款）**：
无论商标局作准予注册决定还是不予注册决定，异议人均不享有复审权；
准予注册时异议人只能走无效宣告程序，不予注册时被异议人则享有复审及诉讼权。 -/
theorem art35_remedy_asymmetry :
    let onApprove := art35OppositionRemedies.expected .established .negated .negated
    let onRefuse := art35OppositionRemedies.expected .negated .established .established
    onApprove.opponentCanRequestReview = .negated ∧
    onApprove.opponentMustUseInvalidation = .established ∧
    onApprove.applicantCanRequestReview = .negated ∧
    onRefuse.opponentCanRequestReview = .negated ∧
    onRefuse.applicantCanRequestReview = .established ∧
    onRefuse.applicantCanSueWithOpponentAsThirdParty = .established ∧
    onRefuse.boardMaySuspendForPendingPriorRight = .established ∧
    onRefuse.boardMustResumeAfterCauseCleared = .established := by
  decide

/-! ## 第 36 条：决定生效与异议期满至准予注册决定间的非追溯力与恶意赔偿 -/

/-- 第 36 条第 1、2 款输出：决定生效、查询日是否已取得专用权、他人使用是否受追溯力阻却、恶意致损是否须赔偿。 -/
@[legal_model] structure Art36Outcome where
  decisionEffective : FactStatus
  exclusiveRightAcquiredOnQueryDay : FactStatus
  interimUseRetroactivelyShielded : FactStatus
  maliciousInterimDamagesDue : FactStatus
  deriving DecidableEq, Repr

/-- 第 36 条第 1、2 款：期满未救济则决定生效；异议不成立准予注册的专用权自初步审定公告 3 个月期满日起算，
但公告期满至准予注册决定作出前对他人使用不具追溯力，唯恶意致损仍须赔偿。 -/
@[legal_model] def art36FinalityAndInterimUse :
    LegalModel (FactStatus → FactStatus → Ymd → Ymd → Ymd → FactStatus → FactStatus → Art36Outcome) :=
  ⟨{ source := family.source .v2019 36 "2"
       "经审查异议不成立而准予注册的商标，商标注册申请人取得商标专用权的时间自初步审定公告三个月期满之日起计算。自该商标公告期满之日起至准予注册决定做出前，对他人在同一种或者类似商品上使用与该商标相同或者近似的标志的行为不具有追溯力；但是，因该使用人的恶意给商标注册人造成的损失，应当给予赔偿。"
     supporting := [
       ⟨family.source .v2019 36 "1"
         "法定期限届满，当事人对商标局做出的驳回申请决定、不予注册决定不申请复审或者对商标评审委员会做出的复审决定不向人民法院起诉的，驳回申请决定、不予注册决定或者复审决定生效。",
        .relatedProvision, "第36条第1款规定驳回、不予注册及复审决定期满未救济即生效。"⟩]
     methods := [.literal, .systematic]
     conclusion := "异议不成立准予注册后，专用权自初步审定公告3个月期满日起算；但在[公告期满日, 准予注册决定日)区间内的他人使用不受侵权追溯，唯有恶意使用给注册人造成损失的须予赔偿。"
     scopeNote := "与第39条十年有效期自核准注册日起算的跨期存续比较见 TermRenewalAndInvalidation 模块。"
     externalFacts := ["救济期限是否届满、是否提出复审或诉讼、公告期满日、准予注册决定日、查询日、使用人恶意及损失事实。"] },
   fun deadlineExpired challenged pubPeriodEnd approvalDay queryDay userMalicious causedLoss =>
     let eff := deadlineExpired.and challenged.not
     let datesValid := pubPeriodEnd.valid && approvalDay.valid && queryDay.valid && pubPeriodEnd.le approvalDay
     if !datesValid then ⟨eff, .undetermined, .undetermined, .undetermined⟩
     else
       let acquired := FactStatus.ofBool (pubPeriodEnd.le queryDay)
       let inInterimGap := FactStatus.ofBool (pubPeriodEnd.le queryDay && queryDay.lt approvalDay)
       let shielded := inInterimGap.and userMalicious.not
       let damages := inInterimGap.and (userMalicious.and causedLoss)
       ⟨eff, acquired, shielded, damages⟩⟩

theorem art36_interim_good_faith_shielded_malicious_liable :
    let pubEnd : Ymd := ⟨2024, 4, 1⟩
    let approval : Ymd := ⟨2025, 4, 1⟩
    let mid : Ymd := ⟨2024, 10, 1⟩
    let gf := art36FinalityAndInterimUse.expected .established .negated pubEnd approval mid .negated .established
    let bad := art36FinalityAndInterimUse.expected .established .negated pubEnd approval mid .established .established
    gf.exclusiveRightAcquiredOnQueryDay = .established ∧
    gf.interimUseRetroactivelyShielded = .established ∧
    gf.maliciousInterimDamagesDue = .negated ∧
    bad.interimUseRetroactivelyShielded = .negated ∧
    bad.maliciousInterimDamagesDue = .established := by
  decide

/-! ## 第 37 条与第 38 条：及时审查义务与非实质明显错误更正 -/

/-- 第 37 条：对商标注册申请和商标复审申请均应当及时进行审查。 -/
@[legal_model] def art37TimelyExaminationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 37 "1"
       "对商标注册申请和商标复审申请应当及时进行审查。"
     methods := [.literal]
     conclusion := "凡属商标注册申请或商标复审申请，审查机关均负有及时审查之法定义务。"
     scopeNote := "第37条为总体及时性义务条款，具体法定审限见第28、34、35、44、45、49、54条。"
     externalFacts := ["案件是否属于商标注册申请或商标复审申请。"] },
   fun isRegApp isReviewApp => isRegApp.or isReviewApp⟩

theorem art37_either_application_triggers_timely_duty (a b : FactStatus) :
    (art37TimelyExaminationDuty.expected a b = .established ↔
      a = .established ∨ b = .established) ∧
    (art37TimelyExaminationDuty.expected a b = .negated ↔
      a = .negated ∧ b = .negated) :=
  ⟨FactStatus.or_eq_established_iff a b, FactStatus.or_eq_negated_iff a b⟩

/-- 第 38 条第 1、2 款：明显错误更正须同时满足“存在明显错误”且“不涉及申请或注册文件的实质性内容”。 -/
@[legal_model] def art38ObviousErrorCorrectionAllowed :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 38 "1"
       "商标注册申请人或者注册人发现商标申请文件或者注册文件有明显错误的，可以申请更正。商标局依法在其职权范围内作出更正，并通知当事人。"
     supporting := [
       ⟨family.source .v2019 38 "2"
         "前款所称更正错误不涉及商标申请文件或者注册文件的实质性内容。",
        .relatedProvision, "第38条第2款严格排除涉及实质性内容的更正。"⟩]
     methods := [.literal]
     conclusion := "仅当存在明显错误、处于商标局职权范围内且不涉及文件实质性内容时，方可依第38条更正；涉及实质性内容（如改变标志或扩大商品）不得适用更正程序。"
     scopeNote := "改变标志或核定商品范围外增项须按第23、24条重新或另行申请。"
     externalFacts := ["是否存在明显错误、是否在商标局职权范围内、更正是否涉及实质性内容。"] },
   fun hasObviousError withinAuthority affectsSubstantiveContent =>
     hasObviousError.and (withinAuthority.and affectsSubstantiveContent.not)⟩

theorem art38_substantive_change_barred (e a : FactStatus) :
    art38ObviousErrorCorrectionAllowed.expected e a .established = .negated := by
  cases e <;> cases a <;> rfl

end CnLaw.Semantics.CivilCommercial.TrademarkLaw.ExaminationAndOpposition
