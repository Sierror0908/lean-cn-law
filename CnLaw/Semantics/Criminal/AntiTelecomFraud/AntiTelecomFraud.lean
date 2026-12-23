import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 形式化范围：《中华人民共和国反电信网络诈骗法》（2022 年制定，2022-12-01 起施行）

本模块面向全国性法律目录中尚未覆盖的《中华人民共和国反电信网络诈骗法》（`cn_08_004`，
2022 年 9 月 2 日第十三届全国人民代表大会常务委员会第三十六次会议通过，2022 年 12 月 1 日起施行），
对其第 36、38、39、40、41、42、43、44、46、48、50 条的核心出境限制期限、三组违法所得倍数与兜底罚则、
四类机构“情节较轻/严重”双罚阶梯、民行刑责任并行及行政救济路径进行纯 Lean 4 形式化建模与性质证明。

## 计量口径与建模约束
- **金额单位**：统一采用整数“分”（`Nat`，1 元 = 100 分），杜绝浮点误差；
- **日期与期限**：施行日期采用 `YYYYMMDD` 整数（`20221201`）；第 36 条第 2 款不准出境期限以整月（`Nat`）表达，
  闭区间 `[6, 36]` 个月对应“六个月至三年以内”；
- **三值认识状态**：第 36 条机关层级、是否受过刑事处罚、是否处罚完毕等外部事实采用 `CnLaw.Organization.FactStatus`
  与 `Option` 承载，缺证保持 `.undetermined`，绝不静默归入授权成立或否定。

## 建模边界（未建模事项）
- 第 38 条与第 42、44 条竞合时的特别法优先或《行政处罚法》第 29 条罚款择高适用选择由外部法教义判断决定，
  本模块分别忠实建模各自条文的法定罚则与拘留门槛，不强行合并；
- “情节较轻”“情节严重”“重大涉电信网络诈骗活动嫌疑”“犯罪情况和预防再犯罪的需要”等开放裁量认定作为外部输入；
- 具体民事侵权构成要件、损害赔偿数额及行政复议/行政诉讼的具体受案期限与管辖分别依《民法典》《行政复议法》《行政诉讼法》另行核验。
-/

namespace CnLaw.Semantics.AntiTelecomFraud
open CnLaw CnLaw.Organization

/-! ## 一、施行时间边界（第 50 条） -/

/-- 法定施行日期：2022 年 12 月 1 日（`YYYYMMDD`）。 -/
@[legal_model] def effectiveDate : Nat := 20221201

/-- 按公历 `YYYYMMDD` 判断《反电信网络诈骗法》当日是否已施行。 -/
@[legal_model] def inForceOn (ymd : Nat) : Bool :=
  decide (effectiveDate ≤ ymd)

@[legal_source] def sourceArt50p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-09-02", .ordinary 50, "1"⟩
  quotation := "本法自2022年12月1日起施行。"

@[legal_model] def effectiveDateBinding : LegalModel (Nat × (Nat → Bool)) :=
  ⟨{ source := sourceArt50p1
     methods := [.literal]
     conclusion := "本法自 2022 年 12 月 1 日起施行，施行日前尚未生效，施行日当日及之后处于现行施行状态。"
     scopeNote := "仅刻画本法整法施行起点，不涉及个案溯及力或后续修法。"
     assumptions := ["日期以公历 YYYYMMDD 整数在单一时间轴上比较。"] },
   (effectiveDate, inForceOn)⟩

/-- 第 50 条充要定理：本法于指定日期已施行，当且仅当该日期不早于 20221201。 -/
theorem art50_in_force_iff (ymd : Nat) :
    inForceOn ymd = true ↔ 20221201 ≤ ymd := by
  unfold inForceOn effectiveDate
  exact decide_eq_true_iff

/-- 第 50 条临界日期具体锚：2022-11-30 未施行，2022-12-01 施行。 -/
theorem art50_effective_cliff_concrete :
    inForceOn 20221130 = false ∧ inForceOn 20221201 = true := by
  decide

/-! ## 二、涉诈不准出境双轨权限与 6–36 个月闭区间门控（第 36 条） -/

/-- 第 36 条两款对应的不准出境决定机关层级区分。 -/
@[legal_model, legal_non_action] inductive PublicSecurityLevel where
  /-- 县级及以下公安机关（不具备第 36 条第 2 款决定权）。 -/
  | belowPrefecture
  /-- 设区的市级以上公安机关（具备第 36 条第 2 款法定决定权）。 -/
  | prefectureOrHigher
  deriving DecidableEq, Repr

attribute [legal_auxiliary "县级及以下公安机关不在第36条第2款‘设区的市级以上公安机关’明列范围内，用作层级越权边界反例"]
  PublicSecurityLevel.belowPrefecture

/-- 第 36 条第 1 款与第 2 款分别对应的决定机关类别。 -/
@[legal_model, legal_non_action] inductive ExitBanAuthorityKind where
  /-- 移民管理机构（第 36 条第 1 款决定机关，亦为第 2 款执行机关）。 -/
  | immigrationAuthority
  /-- 设区的市级以上公安机关（第 36 条第 2 款决定机关）。 -/
  | prefectureOrHigherPublicSecurity
  deriving DecidableEq, Repr

/-- 第 36 条第 1 款：前往涉诈严重地区且出境活动存在重大涉诈嫌疑时，移民管理机构可以决定不准出境。 -/
@[legal_model] def art36p1ExitBanEligible (authority : Option ExitBanAuthorityKind)
    (toSevereFraudRegion majorFraudSuspicion : FactStatus) : FactStatus :=
  let authStatus : FactStatus :=
    match authority with
    | none => .undetermined
    | some .immigrationAuthority => .established
    | some .prefectureOrHigherPublicSecurity => .negated
  FactStatus.all [authStatus, toSevereFraudRegion, majorFraudSuspicion]

/-- 第 36 条第 2 款法定不准出境月数范围校验：“六个月至三年以内”对应整月闭区间 `[6, 36]`。 -/
@[legal_model] def exitBanDurationValid (months : Nat) : Bool :=
  decide (6 ≤ months ∧ months ≤ 36)

/-- 第 36 条第 2 款：设区的市级以上公安机关对因从事电信网络诈骗活动受过刑事处罚的人员，
决定自处罚完毕之日起 6 个月至 3 年以内不准其出境。缺证要素保持 `.undetermined`。 -/
@[legal_model] def art36p2ExitBanAuthorized (level : Option PublicSecurityLevel)
    (convictedOfTelecomFraud penaltyCompleted : FactStatus)
    (banMonths : Option Nat) : FactStatus :=
  let levelStatus : FactStatus :=
    match level with
    | none => .undetermined
    | some .prefectureOrHigher => .established
    | some .belowPrefecture => .negated
  let durationStatus : FactStatus :=
    match banMonths with
    | none => .undetermined
    | some m => FactStatus.ofBool (exitBanDurationValid m)
  FactStatus.all [levelStatus, convictedOfTelecomFraud, penaltyCompleted, durationStatus]

@[legal_source] def sourceArt36p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-09-02", .ordinary 36, "1"⟩
  quotation := "对前往电信网络诈骗活动严重地区的人员，出境活动存在重大涉电信网络诈骗活动嫌疑的，移民管理机构可以决定不准其出境。"

@[legal_source] def sourceArt36p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-09-02", .ordinary 36, "2"⟩
  quotation := "因从事电信网络诈骗活动受过刑事处罚的人员，设区的市级以上公安机关可以根据犯罪情况和预防再犯罪的需要，决定自处罚完毕之日起六个月至三年以内不准其出境，并通知移民管理机构执行。"

@[legal_model] def art36p1Binding :
    LegalModel (Option ExitBanAuthorityKind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt36p1
     methods := [.literal]
     conclusion := "第 36 条第 1 款授予移民管理机构对前往涉诈严重地区且存在重大涉诈嫌疑人员决定不准出境之权，区别于第 2 款的公安机关决定权。"
     scopeNote := "仅判定主体、目的地与嫌疑前提是否齐备，不替代移民管理机构关于‘重大嫌疑’与是否决定不准出境的个案裁量。"
     externalFacts := ["目的地是否属涉诈严重地区、是否存在重大涉诈嫌疑及决定机关身份。"] },
   art36p1ExitBanEligible⟩

@[legal_model] def art36p2Binding :
    LegalModel ((Nat → Bool) × (Option PublicSecurityLevel → FactStatus → FactStatus → Option Nat → FactStatus)) :=
  ⟨{ source := sourceArt36p2
     methods := [.literal]
     conclusion := "第 36 条第 2 款要求决定机关为设区的市级以上公安机关、对象因从事电信网络诈骗活动受过刑事处罚、期限自处罚完毕之日起算且落在 6 至 36 个月闭区间内。"
     scopeNote := "仅核验法定主体层级、起算前提与期限区间，不判断‘犯罪情况和预防再犯罪的需要’之个案裁量，亦不代替通知移民管理机构执行的程序核验。"
     assumptions := ["三年按 36 个整月计量；不准出境期限为包含端点的闭区间 [6, 36]。"]
     externalFacts := ["公安机关行政层级、涉诈刑事处罚生效记录、处罚完毕事实及拟定不准出境月数。"] },
   (exitBanDurationValid, art36p2ExitBanAuthorized)⟩

/-- 第 36 条第 2 款明列具有决定权的公安机关层级集合。 -/
@[legal_model] def publicSecurityLevelScope : LegalModel (List PublicSecurityLevel) :=
  ⟨art36p2Binding.reading, [.prefectureOrHigher]⟩

/-- 第 36 条第 2 款公安机关层级明列词项与构造子映射。 -/
@[legal_model] def publicSecurityLevelMapping : LegalModel.EnumerationMapping publicSecurityLevelScope :=
  { entries := [("设区的市级以上公安机关", [.prefectureOrHigher])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 36 条两款明列的两类不准出境决定机关集合。 -/
@[legal_model] def exitBanAuthorityScope : LegalModel (List ExitBanAuthorityKind) :=
  ⟨{ source := sourceArt36p1
     methods := [.literal, .systematic]
     conclusion := "第 36 条第 1 款与第 2 款分别列明移民管理机构与设区的市级以上公安机关两类不准出境决定机关。"
     scopeNote := "两款决定机关各自对应独立事由，不得互换。"
     supporting := [⟨sourceArt36p2, .relatedProvision, "第 36 条第 2 款规定设区的市级以上公安机关的限制出境决定权。"⟩] },
   [.immigrationAuthority, .prefectureOrHigherPublicSecurity]⟩

/-- 第 36 条两类不准出境决定机关明列词项与构造子映射。 -/
@[legal_model] def exitBanAuthorityMapping : LegalModel.EnumerationMapping exitBanAuthorityScope :=
  { entries := [("移民管理机构", [.immigrationAuthority]),
      ("设区的市级以上公安机关", [.prefectureOrHigherPublicSecurity])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 36 条第 1 款充要定理：移民管理机构依本款取得不准出境决定前提，当且仅当决定机关为移民管理机构且两项实质前提均已查明。 -/
theorem art36p1_eligible_iff (auth : Option ExitBanAuthorityKind) (r s : FactStatus) :
    art36p1ExitBanEligible auth r s = .established ↔
      auth = some .immigrationAuthority ∧ r = .established ∧ s = .established := by
  cases auth with
  | none => cases r <;> cases s <;> decide
  | some a => cases a <;> cases r <;> cases s <;> decide

/-- 第 36 条第 2 款期限闭区间充要定理：整月期限合法当且仅当 `6 ≤ m ∧ m ≤ 36`。 -/
theorem art36p2_duration_valid_iff (m : Nat) :
    exitBanDurationValid m = true ↔ 6 ≤ m ∧ m ≤ 36 := by
  simp [exitBanDurationValid, decide_eq_true_eq]

/-- 第 36 条第 2 款充要定理：授权前提成立，当且仅当系设区的市级以上公安机关、受过涉诈刑事处罚、处罚已完毕且期限在 6 至 36 个月之间。 -/
theorem art36p2_authorized_iff (lvl : Option PublicSecurityLevel)
    (conv comp : FactStatus) (months : Option Nat) :
    art36p2ExitBanAuthorized lvl conv comp months = .established ↔
      lvl = some .prefectureOrHigher ∧ conv = .established ∧ comp = .established ∧
      ∃ m, months = some m ∧ 6 ≤ m ∧ m ≤ 36 := by
  unfold art36p2ExitBanAuthorized
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]
  cases lvl with
  | none => simp
  | some l =>
    cases l with
    | belowPrefecture => simp
    | prefectureOrHigher =>
      cases months with
      | none => simp
      | some m =>
        simp only [Option.some.injEq, exists_eq_left', true_and]
        cases h : exitBanDurationValid m
        · have hnot : ¬ (6 ≤ m ∧ m ≤ 36) := by
            intro hm
            have ht : exitBanDurationValid m = true := (art36p2_duration_valid_iff m).2 hm
            rw [h] at ht
            contradiction
          simp [FactStatus.ofBool, hnot]
        · have hm : 6 ≤ m ∧ m ≤ 36 := (art36p2_duration_valid_iff m).1 h
          simp [FactStatus.ofBool, hm]

/-- 第 36 条第 2 款层级防越权定理：县级及以下公安机关无论其余条件是否满足，均无本款决定权（恒为 `.negated`）。 -/
theorem art36p2_below_prefecture_negated (conv comp : FactStatus) (months : Option Nat) :
    art36p2ExitBanAuthorized (some .belowPrefecture) conv comp months = .negated := by
  simp [art36p2ExitBanAuthorized, FactStatus.all, FactStatus.and]

/-- 第 36 条第 2 款起算前置定理：刑事处罚尚未完毕时，不准出境授权前提恒被否定。 -/
theorem art36p2_incomplete_penalty_negated (lvl : Option PublicSecurityLevel)
    (conv : FactStatus) (months : Option Nat) :
    art36p2ExitBanAuthorized lvl conv .negated months = .negated := by
  cases lvl with
  | none =>
    cases months with
    | none => cases conv <;> rfl
    | some m => cases conv <;> simp [art36p2ExitBanAuthorized, FactStatus.all, FactStatus.and]
  | some l =>
    cases l <;> cases months with
    | none => cases conv <;> rfl
    | some m => cases conv <;> simp [art36p2ExitBanAuthorized, FactStatus.all, FactStatus.and]

/-- 第 36 条具体边界锚：5/6/36/37 月端点、县级否决、未知层级保留待定与第 1 款机关隔离。 -/
theorem art36_cliffs_concrete :
    art36p2ExitBanAuthorized (some .prefectureOrHigher) .established .established (some 5) = .negated ∧
    art36p2ExitBanAuthorized (some .prefectureOrHigher) .established .established (some 6) = .established ∧
    art36p2ExitBanAuthorized (some .prefectureOrHigher) .established .established (some 36) = .established ∧
    art36p2ExitBanAuthorized (some .prefectureOrHigher) .established .established (some 37) = .negated ∧
    art36p2ExitBanAuthorized (some .belowPrefecture) .established .established (some 12) = .negated ∧
    art36p2ExitBanAuthorized none .established .established (some 12) = .undetermined ∧
    art36p1ExitBanEligible (some .immigrationAuthority) .established .established = .established ∧
    art36p1ExitBanEligible (some .prefectureOrHigherPublicSecurity) .established .established = .negated := by
  decide

/-! ## 三、三组“违法所得 1–10 倍 + 定额兜底”罚则与拘留分流（第 38 条第 2 款、第 42 条、第 44 条） -/

/-- 第 38 条第 2 款、第 42 条、第 44 条三组“违法所得倍数 + 定额兜底”罚则轨道。 -/
@[legal_model, legal_non_action] inductive GainPenaltyTrack where
  /-- 第 38 条第 2 款：涉诈活动或提供帮助尚不构成犯罪（阈值 1 万元，兜底 10 万元，强制拘留 10–15 日）。 -/
  | art38p2GeneralHelp
  /-- 第 42 条：违反第 14 条、第 25 条第 1 款（阈值 5 万元，兜底 50 万元，情节严重并处 15 日以下拘留）。 -/
  | art42DeviceOrSupport
  /-- 第 44 条：违反第 31 条第 1 款非法买卖出租出借两卡账户（阈值 2 万元，兜底 20 万元，情节严重并处 15 日以下拘留）。 -/
  | art44AccountTrade
  deriving DecidableEq, Repr

/-- 整数闭区间 `[min, max]`，用于精确表达罚款上下限（分）或拘留日数上下限（日）。 -/
@[legal_model] structure NatRange where
  minVal : Nat
  maxVal : Nat
  deriving DecidableEq, Repr

/-- 各轨道兜底门槛违法所得（单位：分，1 元 = 100 分）：第 38(2) 条 1 万元、第 42 条 5 万元、第 44 条 2 万元。 -/
@[legal_model] def gainThresholdFen : GainPenaltyTrack → Nat
  | .art38p2GeneralHelp => 1_000_000
  | .art42DeviceOrSupport => 5_000_000
  | .art44AccountTrade => 2_000_000

/-- 各轨道“无违法所得或者不足门槛”时的法定定额罚款上限（单位：分）：第 38(2) 条 10 万元、第 42 条 50 万元、第 44 条 20 万元。 -/
@[legal_model] def fallbackFineCapFen : GainPenaltyTrack → Nat
  | .art38p2GeneralHelp => 10_000_000
  | .art42DeviceOrSupport => 50_000_000
  | .art44AccountTrade => 20_000_000

/-- 按第 38 条第 2 款、第 42 条、第 44 条计算法定罚款上下限区间（单位：分）：
- 违法所得不足门槛（含 0）时，处定额上限以下罚款（`[0, fallbackFineCapFen]`）；
- 违法所得达到或超过门槛时，处违法所得 1 倍以上 10 倍以下罚款（`[gainFen, 10 * gainFen]`）。 -/
@[legal_model] def gainFineRangeFen (track : GainPenaltyTrack) (gainFen : Nat) : NatRange :=
  if gainFen < gainThresholdFen track then
    ⟨0, fallbackFineCapFen track⟩
  else
    ⟨gainFen, 10 * gainFen⟩

/-- 三条罚则对应的法定拘留区间（单位：日；`none` 表示该情形下条文未规定拘留）：
- 第 38 条第 2 款：尚不构成犯罪即强制处 10 日以上 15 日以下拘留（不以“情节严重”为限）；
- 第 42、44 条：仅在“情节严重”时并处 15 日以下拘留（`[1, 15]` 日区间由个案裁量，非情节严重为 `none`）。 -/
@[legal_model] def gainDetentionDays (track : GainPenaltyTrack) (seriousCircumstances : Bool) :
    Option NatRange :=
  match track with
  | .art38p2GeneralHelp => some ⟨10, 15⟩
  | .art42DeviceOrSupport | .art44AccountTrade =>
    if seriousCircumstances then some ⟨1, 15⟩ else none

@[legal_source] def sourceArt38p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-09-02", .ordinary 38, "2"⟩
  quotation := "前款行为尚不构成犯罪的，由公安机关处十日以上十五日以下拘留；没收违法所得，处违法所得一倍以上十倍以下罚款，没有违法所得或者违法所得不足一万元的，处十万元以下罚款。"

@[legal_source] def sourceArt42p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-09-02", .ordinary 42, "1"⟩
  quotation := "违反本法第十四条、第二十五条第一款规定的，没收违法所得，由公安机关或者有关主管部门处违法所得一倍以上十倍以下罚款，没有违法所得或者违法所得不足五万元的，处五十万元以下罚款；情节严重的，由公安机关并处十五日以下拘留。"

@[legal_source] def sourceArt44p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-09-02", .ordinary 44, "1"⟩
  quotation := "违反本法第三十一条第一款规定的，没收违法所得，由公安机关处违法所得一倍以上十倍以下罚款，没有违法所得或者违法所得不足二万元的，处二十万元以下罚款；情节严重的，并处十五日以下拘留。"

@[legal_model] def gainPenaltyBinding :
    LegalModel ((GainPenaltyTrack → Nat) × (GainPenaltyTrack → Nat) ×
      (GainPenaltyTrack → Nat → NatRange) × (GainPenaltyTrack → Bool → Option NatRange)) :=
  ⟨{ source := sourceArt38p2
     methods := [.literal, .systematic]
     conclusion := "第 38 条第 2 款、第 42 条、第 44 条均采用‘违法所得 1–10 倍，不足门槛 T 处 10×T 以下罚款’结构，上限在门槛处精确连续无倒挂；但下限在门槛处由 0 跳升至 T，且第 38(2) 条强制拘留 10–15 日而第 42、44 条仅情节严重并处 15 日以下拘留。"
     scopeNote := "分别建模三条原文罚则，不替代竞合时的特别法优先或《行政处罚法》第 29 条罚款择高适用选择；‘情节严重’与是否构成犯罪属外部事实认定。"
     supporting :=
       [⟨sourceArt42p1, .relatedProvision, "第 42 条采用 5 万元门槛、50 万元兜底上限与情节严重并处 15 日以下拘留。"⟩,
        ⟨sourceArt44p1, .relatedProvision, "第 44 条采用 2 万元门槛、20 万元兜底上限与情节严重并处 15 日以下拘留。"⟩]
     assumptions := ["金额以整数分计量；‘十五日以下拘留’最小正日数为 1 日（[1, 15]）。"]
     externalFacts := ["行为尚不构成犯罪的定性、查明之违法所得金额及是否属于情节严重。"] },
   (gainThresholdFen, fallbackFineCapFen, gainFineRangeFen, gainDetentionDays)⟩

/-- 第 38 条第 2 款、第 42 条、第 44 条三组违法所得倍数罚则轨道集合。 -/
@[legal_model] def gainPenaltyTrackScope : LegalModel (List GainPenaltyTrack) :=
  ⟨gainPenaltyBinding.reading, [.art38p2GeneralHelp, .art42DeviceOrSupport, .art44AccountTrade]⟩

/-- 三组违法所得倍数罚则原文词项与构造子映射。 -/
@[legal_model] def gainPenaltyTrackMapping : LegalModel.EnumerationMapping gainPenaltyTrackScope :=
  { entries := [("违法所得不足一万元", [.art38p2GeneralHelp]),
      ("违反本法第十四条、第二十五条第一款规定", [.art42DeviceOrSupport]),
      ("违反本法第三十一条第一款规定", [.art44AccountTrade])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 结构恒等式：三条罚则的定额兜底上限恒等于门槛违法所得的精确 10 倍。 -/
theorem gainPenalty_fallback_eq_ten_threshold (track : GainPenaltyTrack) :
    fallbackFineCapFen track = 10 * gainThresholdFen track := by
  cases track <;> decide

/-- 全称无倒挂定理：对三条轨道任意违法所得 `g1 ≤ g2`，法定罚款上限严格单调不降（零上限倒挂）。 -/
theorem gainPenalty_max_monotone (track : GainPenaltyTrack) (g1 g2 : Nat) (h : g1 ≤ g2) :
    (gainFineRangeFen track g1).maxVal ≤ (gainFineRangeFen track g2).maxVal := by
  have hrel := gainPenalty_fallback_eq_ten_threshold track
  unfold gainFineRangeFen
  by_cases h1 : g1 < gainThresholdFen track <;> by_cases h2 : g2 < gainThresholdFen track
  · simp [h1, h2]
  · simp [h1, h2]
    omega
  · omega
  · simp [h1, h2]
    omega

/-- 临界点上限连续定理：在门槛少 1 分（`T - 1`）与恰达门槛（`T`）两侧，法定罚款上限完全相等。 -/
theorem gainPenalty_max_continuous_at_threshold (track : GainPenaltyTrack) :
    (gainFineRangeFen track (gainThresholdFen track - 1)).maxVal =
      (gainFineRangeFen track (gainThresholdFen track)).maxVal := by
  cases track <;> decide

/-- 临界点下限阶跃定理（如实刻画非连续下限）：少 1 分时条文未设正数下限（`0`），恰达门槛时法定最低罚款跳升至 `T`（1 倍门槛）。 -/
theorem gainPenalty_min_step_at_threshold (track : GainPenaltyTrack) :
    (gainFineRangeFen track (gainThresholdFen track - 1)).minVal = 0 ∧
    (gainFineRangeFen track (gainThresholdFen track)).minVal = gainThresholdFen track := by
  cases track <;> decide

/-- 罚款区间合法性守恒：任意违法所得下，法定罚款下限恒不超过上限。 -/
theorem gainPenalty_range_well_formed (track : GainPenaltyTrack) (g : Nat) :
    (gainFineRangeFen track g).minVal ≤ (gainFineRangeFen track g).maxVal := by
  unfold gainFineRangeFen
  by_cases h : g < gainThresholdFen track
  · simp [h]
  · simp [h]
    omega

/-- 拘留门槛分流定理：非情节严重时，第 38 条第 2 款仍强制适用 10–15 日拘留，而第 42、44 条不适用拘留。 -/
theorem gainPenalty_detention_non_serious_split :
    gainDetentionDays .art38p2GeneralHelp false = some ⟨10, 15⟩ ∧
    gainDetentionDays .art42DeviceOrSupport false = none ∧
    gainDetentionDays .art44AccountTrade false = none := by
  decide

/-- 拘留门槛充要定理（第 42、44 条）：并处 15 日以下拘留当且仅当构成情节严重。 -/
theorem art42_art44_detention_iff (serious : Bool) :
    (gainDetentionDays .art42DeviceOrSupport serious = some ⟨1, 15⟩ ↔ serious = true) ∧
    (gainDetentionDays .art44AccountTrade serious = some ⟨1, 15⟩ ↔ serious = true) := by
  cases serious <;> decide

/-- 三条罚则具体临界锚：1 万 / 5 万 / 2 万元临界点少 1 分、恰达与多 1 分精确对照。 -/
theorem gainPenalty_cliffs_concrete :
    gainFineRangeFen .art38p2GeneralHelp 999_999 = ⟨0, 10_000_000⟩ ∧
    gainFineRangeFen .art38p2GeneralHelp 1_000_000 = ⟨1_000_000, 10_000_000⟩ ∧
    gainFineRangeFen .art38p2GeneralHelp 1_000_001 = ⟨1_000_001, 10_000_010⟩ ∧
    gainFineRangeFen .art42DeviceOrSupport 4_999_999 = ⟨0, 50_000_000⟩ ∧
    gainFineRangeFen .art42DeviceOrSupport 5_000_000 = ⟨5_000_000, 50_000_000⟩ ∧
    gainFineRangeFen .art44AccountTrade 1_999_999 = ⟨0, 20_000_000⟩ ∧
    gainFineRangeFen .art44AccountTrade 2_000_000 = ⟨2_000_000, 20_000_000⟩ := by
  decide

/-! ## 四、四类机构双层罚则阶梯、双罚隔离与专属处置权限差异（第 39、40、41、43 条） -/

/-- 第 39、40、41、43 条分别对应的机构违规条款轨道。 -/
@[legal_model, legal_non_action] inductive EntityPenaltyArticle where
  /-- 第 39 条：电信业务经营者违反本法列举规定。 -/
  | art39Telecom
  /-- 第 40 条：银行业金融机构、非银行支付机构违反本法列举规定。 -/
  | art40FinancialPayment
  /-- 第 41 条：电信业务经营者、互联网服务提供者违反本法列举规定。 -/
  | art41TelecomInternet
  /-- 第 43 条：违反第 25 条第 2 款涉诈监测识别处置义务。 -/
  | art43MonitorDuty
  deriving DecidableEq, Repr

/-- 第 39、40、41、43 条共同采用的违法情节两档划分。 -/
@[legal_model, legal_non_action] inductive EntityViolationSeverity where
  | minor
  | serious
  deriving DecidableEq, Repr

/-- 情节严重时，有关主管部门可另行责令采取的机构资格/业务处置措施。 -/
@[legal_model] structure SevereEntityMeasures where
  /-- 责令暂停相关业务、停业整顿（第 39、40、41、43 条共有）。 -/
  canSuspendOrRectify : Bool
  /-- 责令停止新增业务、缩减业务类型或者业务范围（第 40 条金融支付机构独有）。 -/
  canHaltNewOrShrinkBusiness : Bool
  /-- 关闭网站或者应用程序（第 41、43 条独有）。 -/
  canShutdownSiteOrApp : Bool
  /-- 吊销相关业务许可证或者吊销营业执照（第 39、40、41 条具备，第 43 条原文未授予）。 -/
  canRevokeLicenseOrCharter : Bool
  deriving DecidableEq, Repr

/-- 第 39、40、41、43 条机构违法综合处罚结果。 -/
@[legal_model] structure EntityPenaltySpec where
  /-- 责令改正为两档前置必经措施。 -/
  orderRectification : Bool
  /-- 情节较轻时可单处或选择给予警告、通报批评。 -/
  warningOrReprimandOption : Bool
  /-- 机构罚款上下限区间（单位：分）：较轻 5–50 万元，严重 50–500 万元。 -/
  entityFineFen : NatRange
  /-- 直接负责的主管人员和其他直接责任人员罚款区间（单位：分）：仅情节严重时触发 1–20 万元双罚。 -/
  responsiblePersonFineFen : Option NatRange
  /-- 情节严重时各条专属可并处的机构业务/资格处置权限。 -/
  severeMeasures : Option SevereEntityMeasures
  deriving DecidableEq, Repr

/-- 按第 39、40、41、43 条逐字计算机构罚则、个人双罚与专属资格处置权限。 -/
@[legal_model] def entityPenaltySpec (art : EntityPenaltyArticle)
    (sev : EntityViolationSeverity) : EntityPenaltySpec :=
  match sev with
  | .minor =>
    { orderRectification := true
      warningOrReprimandOption := true
      entityFineFen := ⟨5_000_000, 50_000_000⟩
      responsiblePersonFineFen := none
      severeMeasures := none }
  | .serious =>
    let measures : SevereEntityMeasures :=
      match art with
      | .art39Telecom => ⟨true, false, false, true⟩
      | .art40FinancialPayment => ⟨true, true, false, true⟩
      | .art41TelecomInternet => ⟨true, false, true, true⟩
      | .art43MonitorDuty => ⟨true, false, true, false⟩
    { orderRectification := true
      warningOrReprimandOption := false
      entityFineFen := ⟨50_000_000, 500_000_000⟩
      responsiblePersonFineFen := some ⟨1_000_000, 20_000_000⟩
      severeMeasures := some measures }

@[legal_source] def sourceArt39p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-09-02", .ordinary 39, "1"⟩
  quotation := "电信业务经营者违反本法规定，有下列情形之一的，由有关主管部门责令改正，情节较轻的，给予警告、通报批评，或者处五万元以上五十万元以下罚款；情节严重的，处五十万元以上五百万元以下罚款，并可以由有关主管部门责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对其直接负责的主管人员和其他直接责任人员，处一万元以上二十万元以下罚款：\n（一）未落实国家有关规定确定的反电信网络诈骗内部控制机制的；\n（二）未履行电话卡、物联网卡实名制登记职责的；\n（三）未履行对电话卡、物联网卡的监测识别、监测预警和相关处置职责的；\n（四）未对物联网卡用户进行风险评估，或者未限定物联网卡的开通功能、使用场景和适用设备的；\n（五）未采取措施对改号电话、虚假主叫或者具有相应功能的非法设备进行监测处置的。"

@[legal_source] def sourceArt40p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-09-02", .ordinary 40, "1"⟩
  quotation := "银行业金融机构、非银行支付机构违反本法规定，有下列情形之一的，由有关主管部门责令改正，情节较轻的，给予警告、通报批评，或者处五万元以上五十万元以下罚款；情节严重的，处五十万元以上五百万元以下罚款，并可以由有关主管部门责令停止新增业务、缩减业务类型或者业务范围、暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对其直接负责的主管人员和其他直接责任人员，处一万元以上二十万元以下罚款：\n（一）未落实国家有关规定确定的反电信网络诈骗内部控制机制的；\n（二）未履行尽职调查义务和有关风险管理措施的；\n（三）未履行对异常账户、可疑交易的风险监测和相关处置义务的；\n（四）未按照规定完整、准确传输有关交易信息的。"

@[legal_source] def sourceArt41p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-09-02", .ordinary 41, "1"⟩
  quotation := "电信业务经营者、互联网服务提供者违反本法规定，有下列情形之一的，由有关主管部门责令改正，情节较轻的，给予警告、通报批评，或者处五万元以上五十万元以下罚款；情节严重的，处五十万元以上五百万元以下罚款，并可以由有关主管部门责令暂停相关业务、停业整顿、关闭网站或者应用程序、吊销相关业务许可证或者吊销营业执照，对其直接负责的主管人员和其他直接责任人员，处一万元以上二十万元以下罚款：\n（一）未落实国家有关规定确定的反电信网络诈骗内部控制机制的；\n（二）未履行网络服务实名制职责，或者未对涉案、涉诈电话卡关联注册互联网账号进行核验的；\n（三）未按照国家有关规定，核验域名注册、解析信息和互联网协议地址的真实性、准确性，规范域名跳转，或者记录并留存所提供相应服务的日志信息的；\n（四）未登记核验移动互联网应用程序开发运营者的真实身份信息或者未核验应用程序的功能、用途，为其提供应用程序封装、分发服务的；\n（五）未履行对涉诈互联网账号和应用程序，以及其他电信网络诈骗信息、活动的监测识别和处置义务的；\n（六）拒不依法为查处电信网络诈骗犯罪提供技术支持和协助，或者未按规定移送有关违法犯罪线索、风险信息的。"

@[legal_source] def sourceArt43p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-09-02", .ordinary 43, "1"⟩
  quotation := "违反本法第二十五条第二款规定，由有关主管部门责令改正，情节较轻的，给予警告、通报批评，或者处五万元以上五十万元以下罚款；情节严重的，处五十万元以上五百万元以下罚款，并可以由有关主管部门责令暂停相关业务、停业整顿、关闭网站或者应用程序，对其直接负责的主管人员和其他直接责任人员，处一万元以上二十万元以下罚款。"

@[legal_model] def entityPenaltyBinding :
    LegalModel (EntityPenaltyArticle → EntityViolationSeverity → EntityPenaltySpec) :=
  ⟨{ source := sourceArt39p1
     methods := [.literal, .systematic]
     conclusion := "第 39、40、41、43 条均设‘较轻 5–50 万元 / 严重 50–500 万元 + 直接责任人 1–20 万元双罚’两档且在 50 万元处无缝衔接；情节严重时的机构处置权限按条分殊：第 40 条独有停止新增或缩减业务，第 41、43 条独有关闭网站或应用程序，第 43 条未授予吊销许可证或营业执照权限。"
     scopeNote := "仅刻画四条罚则阶梯与可并处措施清单，不判断具体违规列举项的事实认定，亦不排除其他法律的吊销依据。"
     supporting :=
       [⟨sourceArt40p1, .relatedProvision, "第 40 条针对银行业金融机构、非银行支付机构增设停止新增业务与缩减业务范围措施。"⟩,
        ⟨sourceArt41p1, .relatedProvision, "第 41 条针对电信业务经营者、互联网服务提供者增设关闭网站或者应用程序措施。"⟩,
        ⟨sourceArt43p1, .relatedProvision, "第 43 条针对违反第 25 条第 2 款义务，未列吊销相关业务许可证或者吊销营业执照。"⟩]
     externalFacts := ["违规主体类别、是否命中对应条款列举情形及情节较轻/严重的裁量定性。"] },
   entityPenaltySpec⟩

/-- 第 39、40、41、43 条四类机构罚则条款集合。 -/
@[legal_model] def entityPenaltyArticleScope : LegalModel (List EntityPenaltyArticle) :=
  ⟨entityPenaltyBinding.reading, [.art39Telecom, .art40FinancialPayment, .art41TelecomInternet, .art43MonitorDuty]⟩

/-- 四类机构罚则条款原文词项与构造子映射。 -/
@[legal_model] def entityPenaltyArticleMapping : LegalModel.EnumerationMapping entityPenaltyArticleScope :=
  { entries := [("电信业务经营者违反本法规定", [.art39Telecom]),
      ("银行业金融机构、非银行支付机构违反本法规定", [.art40FinancialPayment]),
      ("电信业务经营者、互联网服务提供者违反本法规定", [.art41TelecomInternet]),
      ("违反本法第二十五条第二款规定", [.art43MonitorDuty])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 39、40、41、43 条两档违法情节集合。 -/
@[legal_model] def entityViolationSeverityScope : LegalModel (List EntityViolationSeverity) :=
  ⟨entityPenaltyBinding.reading, [.minor, .serious]⟩

/-- 两档违法情节原文词项与构造子映射。 -/
@[legal_model] def entityViolationSeverityMapping : LegalModel.EnumerationMapping entityViolationSeverityScope :=
  { entries := [("情节较轻的", [.minor]), ("情节严重的", [.serious])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 机构罚款 50 万元无缝衔接定理：四条罚则中，情节较轻上限与情节严重下限均精确等于 50 万元（50,000,000 分）。 -/
theorem entityPenalty_fifty_wan_seam (art : EntityPenaltyArticle) :
    (entityPenaltySpec art .minor).entityFineFen.maxVal = 50_000_000 ∧
    (entityPenaltySpec art .serious).entityFineFen.minVal = 50_000_000 := by
  cases art <;> decide

/-- 个人双罚触发充要定理：直接负责的主管人员和其他直接责任人员 1–20 万元罚款，当且仅当构成情节严重时触发。 -/
theorem entityPenalty_responsible_person_fine_iff (art : EntityPenaltyArticle)
    (sev : EntityViolationSeverity) :
    (entityPenaltySpec art sev).responsiblePersonFineFen = some ⟨1_000_000, 20_000_000⟩ ↔
      sev = .serious := by
  cases art <;> cases sev <;> decide

/-- 第 43 条权限边界定理：第 39、40、41 条情节严重时均可吊销相关业务许可证或营业执照，而第 43 条原文未授予吊销权限。 -/
theorem art43_no_license_revocation_vs_arts39_41 :
    ((entityPenaltySpec .art39Telecom .serious).severeMeasures.map (·.canRevokeLicenseOrCharter)) = some true ∧
    ((entityPenaltySpec .art40FinancialPayment .serious).severeMeasures.map (·.canRevokeLicenseOrCharter)) = some true ∧
    ((entityPenaltySpec .art41TelecomInternet .serious).severeMeasures.map (·.canRevokeLicenseOrCharter)) = some true ∧
    ((entityPenaltySpec .art43MonitorDuty .serious).severeMeasures.map (·.canRevokeLicenseOrCharter)) = some false := by
  decide

/-- 第 40 条专属金融业务限制措施与第 41、43 条关闭网站/应用措施差异定理。 -/
theorem art40_vs_art41_art43_measures_split :
    ((entityPenaltySpec .art40FinancialPayment .serious).severeMeasures.map (·.canHaltNewOrShrinkBusiness)) = some true ∧
    ((entityPenaltySpec .art39Telecom .serious).severeMeasures.map (·.canHaltNewOrShrinkBusiness)) = some false ∧
    ((entityPenaltySpec .art41TelecomInternet .serious).severeMeasures.map (·.canShutdownSiteOrApp)) = some true ∧
    ((entityPenaltySpec .art43MonitorDuty .serious).severeMeasures.map (·.canShutdownSiteOrApp)) = some true ∧
    ((entityPenaltySpec .art40FinancialPayment .serious).severeMeasures.map (·.canShutdownSiteOrApp)) = some false := by
  decide

/-! ## 五、民行刑责任并行（第 46 条）与行政救济双路径（第 48 条） -/

/-- 第 46 条两款民事责任判定：无论行为人是否已承担刑事或行政责任，造成他人损害的，依法承担民事责任。 -/
@[legal_model] def art46CivilLiabilityAttached (_criminalSanction _adminSanction : Bool)
    (unlawfulAct causedHarmToAnother : FactStatus) : FactStatus :=
  FactStatus.all [unlawfulAct, causedHarmToAnother]

@[legal_source] def sourceArt46p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-09-02", .ordinary 46, "1"⟩
  quotation := "组织、策划、实施、参与电信网络诈骗活动或者为电信网络诈骗活动提供相关帮助的违法犯罪人员，除依法承担刑事责任、行政责任以外，造成他人损害的，依照《中华人民共和国民法典》等法律的规定承担民事责任。"

@[legal_source] def sourceArt46p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-09-02", .ordinary 46, "2"⟩
  quotation := "电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者等违反本法规定，造成他人损害的，依照《中华人民共和国民法典》等法律的规定承担民事责任。"

@[legal_model] def art46Binding :
    LegalModel (Bool → Bool → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt46p1
     methods := [.literal, .systematic]
     conclusion := "涉诈行为人及违反本法规定的持牌/平台机构，造成他人损害的，依法承担民事责任，不因已受刑事或行政处罚而免除。"
     scopeNote := "仅刻画民事责任与刑行责任的独立并行性，具体过错、因果关系与赔偿范围依《民法典》另行核定。"
     supporting := [⟨sourceArt46p2, .relatedProvision, "第 46 条第 2 款将民事责任并行规则延伸至违反本法规定的电信、金融支付与互联网主体。"⟩]
     externalFacts := ["涉诈或违反本法行为事实及造成他人损害的事实认定。"] },
   art46CivilLiabilityAttached⟩

/-- 第 46 条独立性定理：已受刑事或行政制裁不改变民事责任成立状态。 -/
theorem art46_civil_independent_of_public_sanctions (c1 a1 c2 a2 : Bool)
    (act harm : FactStatus) :
    art46CivilLiabilityAttached c1 a1 act harm = art46CivilLiabilityAttached c2 a2 act harm := by
  rfl

/-- 第 46 条充要定理：民事责任成立前提满足，当且仅当违法行为与造成他人损害两项事实均已查明。 -/
theorem art46_civil_liability_iff (c a : Bool) (act harm : FactStatus) :
    art46CivilLiabilityAttached c a act harm = .established ↔
      act = .established ∧ harm = .established := by
  cases act <;> cases harm <;> simp [art46CivilLiabilityAttached, FactStatus.all, FactStatus.and]

/-- 第 48 条涉案决定类别。 -/
@[legal_model, legal_non_action] inductive ChallengedDecisionKind where
  /-- 依照本法作出的行政处罚决定。 -/
  | administrativePenalty
  /-- 依照本法作出的行政强制措施决定。 -/
  | administrativeCompulsoryMeasure
  /-- 非本法第 48 条所指的两类决定（如民事争议或刑事侦查措施）。 -/
  | otherDecision
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非本法第48条明列的两类行政决定，用作救济范围外边界反例"]
  ChallengedDecisionKind.otherDecision

/-- 第 48 条：对依照本法作出的行政处罚或行政强制措施决定不服的，可依法申请行政复议或提起行政诉讼。 -/
@[legal_model] def art48AdminRemedyEligible (kind : ChallengedDecisionKind)
    (underThisLaw partyObjects : FactStatus) : FactStatus :=
  let kindStatus : FactStatus :=
    match kind with
    | .administrativePenalty | .administrativeCompulsoryMeasure => .established
    | .otherDecision => .negated
  FactStatus.all [kindStatus, underThisLaw, partyObjects]

@[legal_source] def sourceArt48p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-09-02", .ordinary 48, "1"⟩
  quotation := "有关单位和个人对依照本法作出的行政处罚和行政强制措施决定不服的，可以依法申请行政复议或者提起行政诉讼。"

@[legal_model] def art48Binding :
    LegalModel (ChallengedDecisionKind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt48p1
     methods := [.literal]
     conclusion := "对依照本法作出的行政处罚决定或行政强制措施决定不服的，具备申请行政复议或提起行政诉讼的法定救济前提。"
     scopeNote := "仅刻画本条救济触发范围，不判断复议前置、起诉期限或法院管辖等程序条件。"
     externalFacts := ["被诉决定是否系依照本法作出及当事人是否不服。"] },
   art48AdminRemedyEligible⟩

/-- 第 48 条明列可申请复议或提起行政诉讼的两类行政决定集合。 -/
@[legal_model] def challengedDecisionKindScope : LegalModel (List ChallengedDecisionKind) :=
  ⟨art48Binding.reading, [.administrativePenalty, .administrativeCompulsoryMeasure]⟩

/-- 第 48 条两类可诉行政决定原文词项与构造子映射。 -/
@[legal_model] def challengedDecisionKindMapping : LegalModel.EnumerationMapping challengedDecisionKindScope :=
  { entries := [("行政处罚", [.administrativePenalty]), ("行政强制措施", [.administrativeCompulsoryMeasure])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 48 条充要定理：行政复议或行政诉讼救济前提成立，当且仅当系依照本法作出的行政处罚或行政强制措施且当事人不服。 -/
theorem art48_remedy_eligible_iff (k : ChallengedDecisionKind) (u o : FactStatus) :
    art48AdminRemedyEligible k u o = .established ↔
      (k = .administrativePenalty ∨ k = .administrativeCompulsoryMeasure) ∧
      u = .established ∧ o = .established := by
  cases k <;> cases u <;> cases o <;> decide

/-- 第 48 条与第 46 条具体算例锚。 -/
theorem art46_art48_concrete :
    art46CivilLiabilityAttached true true .established .established = .established ∧
    art46CivilLiabilityAttached false false .established .negated = .negated ∧
    art48AdminRemedyEligible .administrativePenalty .established .established = .established ∧
    art48AdminRemedyEligible .administrativeCompulsoryMeasure .established .established = .established ∧
    art48AdminRemedyEligible .otherDecision .established .established = .negated ∧
    art48AdminRemedyEligible .administrativePenalty .undetermined .established = .undetermined := by
  decide

section NormVerifyProjections

@[legal_model, legal_non_action] inductive AntiTelecomFraudNormClause where
  | nvArt36P1R1
  | nvArt36P2R1
  | nvArt38P1R1
  | nvArt38P2R1
  | nvArt39P1R1
  | nvArt46P1R1
  | nvArt46P2R1
  | nvArt48P1R1
  | nvArt50P1R1
  | nvArt39Map39i1
  | nvArt39Map39i2
  | nvArt39Map39i3
  | nvArt39Map39i4
  | nvArt39Map39i5
  | nvArt39P1FullItem1
  | nvArt39P1FullItem2
  | nvArt39P1FullItem3
  | nvArt39P1FullItem4
  | nvArt39P1FullItem5
  deriving DecidableEq

@[legal_model] def nvArt36P1R1Model : LegalModel (List AntiTelecomFraudNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_08_004", "2022-09-02"⟩ 36 "1"
    "对前往电信网络诈骗活动严重地区的人员，出境活动存在重大涉电信网络诈骗活动嫌疑的，移民管理机构可以决定不准其出境。").literalModel
    "第36条（1）条文规范语义映射。"
    "仅承接第36条（1）对应条文原文。"
    [.nvArt36P1R1]
@[legal_model] def nvArt36P1R1Map : LegalModel.EnumerationMapping nvArt36P1R1Model :=
  nvArt36P1R1Model.mapSingleExplicit "对前往电信网络诈骗活动严重地区的人员，出境活动存在重大涉电信网络诈骗活动嫌疑的，移民管理机构可以决定不准其出境" [.nvArt36P1R1]
@[norm_projection] def nvArt36P1R1Projection : LegalModel.EnumerationProjection nvArt36P1R1Model :=
  nvArt36P1R1Map.statement .authority "移民管理机构"
    (decode := nvArt36P1R1Map.decodeExact "决定不准其出境" "对前往电信网络诈骗活动严重地区的人员，出境活动存在重大涉电信网络诈骗活动嫌疑的，移民管理机构可以决定不准其出境")
    (prerequisites := ["对前往电信网络诈骗活动严重地区的人员，出境活动存在重大涉电信网络诈骗活动嫌疑"])

@[legal_model] def nvArt36P2R1Model : LegalModel (List AntiTelecomFraudNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_08_004", "2022-09-02"⟩ 36 "2"
    "因从事电信网络诈骗活动受过刑事处罚的人员，设区的市级以上公安机关可以根据犯罪情况和预防再犯罪的需要，决定自处罚完毕之日起六个月至三年以内不准其出境，并通知移民管理机构执行。").literalModel
    "第36条（2）条文规范语义映射。"
    "仅承接第36条（2）对应条文原文。"
    [.nvArt36P2R1]
@[legal_model] def nvArt36P2R1Map : LegalModel.EnumerationMapping nvArt36P2R1Model :=
  nvArt36P2R1Model.mapSingleExplicit "因从事电信网络诈骗活动受过刑事处罚的人员，设区的市级以上公安机关可以根据犯罪情况和预防再犯罪的需要，决定自处罚完毕之日起六个月至三年以内不准其出境，并通知移民管理机构执行"
  [.nvArt36P2R1]
@[norm_projection] def nvArt36P2R1Projection : LegalModel.EnumerationProjection nvArt36P2R1Model :=
  nvArt36P2R1Map.statement .authority "设区的市级以上公安机关"
    (decode := nvArt36P2R1Map.decodeExact "决定自处罚完毕之日起六个月至三年以内不准其出境，并通知移民管理机构执行" "因从事电信网络诈骗活动受过刑事处罚的人员，设区的市级以上公安机关可以根据犯罪情况和预防再犯罪的需要，决定自处罚完毕之日起六个月至三年以内不准其出境，并通知移民管理机构执行")
    (prerequisites := ["因从事电信网络诈骗活动受过刑事处罚的人员"])
    (proceduralTiming := some "自处罚完毕之日起六个月至三年以内")
    (quantityConstraint := some "六个月至三年")

@[legal_model] def nvArt38P1R1Model : LegalModel (List AntiTelecomFraudNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_08_004", "2022-09-02"⟩ 38 "1"
    "组织、策划、实施、参与电信网络诈骗活动或者为电信网络诈骗活动提供帮助，构成犯罪的，依法追究刑事责任。").literalModel
    "第38条（1）条文规范语义映射。"
    "仅承接第38条（1）对应条文原文。"
    [.nvArt38P1R1]
@[legal_model] def nvArt38P1R1Map : LegalModel.EnumerationMapping nvArt38P1R1Model :=
  nvArt38P1R1Model.mapSingleExplicit "组织、策划、实施、参与电信网络诈骗活动或者为电信网络诈骗活动提供帮助，构成犯罪的，依法追究刑事责任" [.nvArt38P1R1]
@[norm_projection] def nvArt38P1R1Projection : LegalModel.EnumerationProjection nvArt38P1R1Model :=
  nvArt38P1R1Map.statement .penalty "组织、策划、实施、参与电信网络诈骗活动或者为电信网络诈骗活动提供帮助的行为人"
    (decode := nvArt38P1R1Map.decodeExact "依法追究刑事责任" "组织、策划、实施、参与电信网络诈骗活动或者为电信网络诈骗活动提供帮助，构成犯罪的，依法追究刑事责任")
    (prerequisites := ["组织、策划、实施、参与电信网络诈骗活动或者为电信网络诈骗活动提供帮助", "构成犯罪"])

@[legal_model] def nvArt38P2R1Model : LegalModel (List AntiTelecomFraudNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_08_004", "2022-09-02"⟩ 38 "2"
    "前款行为尚不构成犯罪的，由公安机关处十日以上十五日以下拘留；没收违法所得，处违法所得一倍以上十倍以下罚款，没有违法所得或者违法所得不足一万元的，处十万元以下罚款。").literalModel
    "第38条（2）条文规范语义映射。"
    "仅承接第38条（2）对应条文原文。"
    [.nvArt38P2R1]
@[legal_model] def nvArt38P2R1Map : LegalModel.EnumerationMapping nvArt38P2R1Model :=
  nvArt38P2R1Model.mapSingleExplicit "前款行为尚不构成犯罪的，由公安机关处十日以上十五日以下拘留；没收违法所得，处违法所得一倍以上十倍以下罚款，没有违法所得或者违法所得不足一万元的，处十万元以下罚款"
  [.nvArt38P2R1]
@[norm_projection] def nvArt38P2R1Projection : LegalModel.EnumerationProjection nvArt38P2R1Model :=
  nvArt38P2R1Map.statement .penalty "公安机关"
    (decode := nvArt38P2R1Map.decodeExact "处十日以上十五日以下拘留；没收违法所得，处违法所得一倍以上十倍以下罚款，没有违法所得或者违法所得不足一万元的，处十万元以下罚款" "前款行为尚不构成犯罪的，由公安机关处十日以上十五日以下拘留；没收违法所得，处违法所得一倍以上十倍以下罚款，没有违法所得或者违法所得不足一万元的，处十万元以下罚款")
    (prerequisites := ["前款行为尚不构成犯罪"])
    (quantityConstraint := some "拘留十日以上十五日以下；罚款违法所得一倍以上十倍以下；没有违法所得或者违法所得不足一万元的，处十万元以下罚款")

@[legal_model] def nvArt39P1R1Model : LegalModel (List AntiTelecomFraudNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_08_004", "2022-09-02"⟩ 39 "1"
    "电信业务经营者违反本法规定，有下列情形之一的，由有关主管部门责令改正，情节较轻的，给予警告、通报批评，或者处五万元以上五十万元以下罚款；情节严重的，处五十万元以上五百万元以下罚款，并可以由有关主管部门责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对其直接负责的主管人员和其他直接责任人员，处一万元以上二十万元以下罚款：").literalModel
    "第39条（1）条文规范语义映射。"
    "仅承接第39条（1）对应条文原文。"
    [.nvArt39P1R1]
@[legal_model] def nvArt39P1R1Map : LegalModel.EnumerationMapping nvArt39P1R1Model :=
  nvArt39P1R1Model.mapSingleExplicit "电信业务经营者违反本法规定，有下列情形之一的，由有关主管部门责令改正，情节较轻的，给予警告、通报批评，或者处五万元以上五十万元以下罚款；情节严重的，处五十万元以上五百万元以下罚款，并可以由有关主管部门责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对其直接负责的主管人员和其他直接责任人员，处一万元以上二十万元以下罚款"
  [.nvArt39P1R1]
@[norm_projection] def nvArt39P1R1Projection : LegalModel.EnumerationProjection nvArt39P1R1Model :=
  nvArt39P1R1Map.statement .penalty "有关主管部门"
    (decode := nvArt39P1R1Map.decodeExact "责令改正，情节较轻的，给予警告、通报批评，或者处五万元以上五十万元以下罚款；情节严重的，处五十万元以上五百万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对其直接负责的主管人员和其他直接责任人员，处一万元以上二十万元以下罚款" "电信业务经营者违反本法规定，有下列情形之一的，由有关主管部门责令改正，情节较轻的，给予警告、通报批评，或者处五万元以上五十万元以下罚款；情节严重的，处五十万元以上五百万元以下罚款，并可以由有关主管部门责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对其直接负责的主管人员和其他直接责任人员，处一万元以上二十万元以下罚款")
    (prerequisites := ["电信业务经营者违反本法规定，有下列情形之一"])
    (quantityConstraint := some "情节较轻：五万元以上五十万元以下罚款；情节严重：五十万元以上五百万元以下罚款；直接负责的主管人员和其他直接责任人员：一万元以上二十万元以下罚款")

@[legal_model] def nvArt46P1R1Model : LegalModel (List AntiTelecomFraudNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_08_004", "2022-09-02"⟩ 46 "1"
    "组织、策划、实施、参与电信网络诈骗活动或者为电信网络诈骗活动提供相关帮助的违法犯罪人员，除依法承担刑事责任、行政责任以外，造成他人损害的，依照《中华人民共和国民法典》等法律的规定承担民事责任。").literalModel
    "第46条（1）条文规范语义映射。"
    "仅承接第46条（1）对应条文原文。"
    [.nvArt46P1R1]
@[legal_model] def nvArt46P1R1Map : LegalModel.EnumerationMapping nvArt46P1R1Model :=
  nvArt46P1R1Model.mapSingleExplicit "组织、策划、实施、参与电信网络诈骗活动或者为电信网络诈骗活动提供相关帮助的违法犯罪人员，除依法承担刑事责任、行政责任以外，造成他人损害的，依照《中华人民共和国民法典》等法律的规定承担民事责任"
  [.nvArt46P1R1]
@[norm_projection] def nvArt46P1R1Projection : LegalModel.EnumerationProjection nvArt46P1R1Model :=
  nvArt46P1R1Map.statement .penalty "组织、策划、实施、参与电信网络诈骗活动或者为电信网络诈骗活动提供相关帮助的违法犯罪人员"
    (decode := nvArt46P1R1Map.decodeExact "除依法承担刑事责任、行政责任以外，造成他人损害的，依照《中华人民共和国民法典》等法律的规定承担民事责任" "组织、策划、实施、参与电信网络诈骗活动或者为电信网络诈骗活动提供相关帮助的违法犯罪人员，除依法承担刑事责任、行政责任以外，造成他人损害的，依照《中华人民共和国民法典》等法律的规定承担民事责任")
    (prerequisites := ["造成他人损害"])

@[legal_model] def nvArt46P2R1Model : LegalModel (List AntiTelecomFraudNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_08_004", "2022-09-02"⟩ 46 "2"
    "电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者等违反本法规定，造成他人损害的，依照《中华人民共和国民法典》等法律的规定承担民事责任。").literalModel
    "第46条（2）条文规范语义映射。"
    "仅承接第46条（2）对应条文原文。"
    [.nvArt46P2R1]
@[legal_model] def nvArt46P2R1Map : LegalModel.EnumerationMapping nvArt46P2R1Model :=
  nvArt46P2R1Model.mapSingleExplicit "电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者等违反本法规定，造成他人损害的，依照《中华人民共和国民法典》等法律的规定承担民事责任"
  [.nvArt46P2R1]
@[norm_projection] def nvArt46P2R1Projection : LegalModel.EnumerationProjection nvArt46P2R1Model :=
  nvArt46P2R1Map.statement .penalty "电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者等"
    (decode := nvArt46P2R1Map.decodeExact "依照《中华人民共和国民法典》等法律的规定承担民事责任" "电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者等违反本法规定，造成他人损害的，依照《中华人民共和国民法典》等法律的规定承担民事责任")
    (prerequisites := ["违反本法规定", "造成他人损害"])

@[legal_model] def nvArt48P1R1Model : LegalModel (List AntiTelecomFraudNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_08_004", "2022-09-02"⟩ 48 "1"
    "有关单位和个人对依照本法作出的行政处罚和行政强制措施决定不服的，可以依法申请行政复议或者提起行政诉讼。").literalModel
    "第48条（1）条文规范语义映射。"
    "仅承接第48条（1）对应条文原文。"
    [.nvArt48P1R1]
@[legal_model] def nvArt48P1R1Map : LegalModel.EnumerationMapping nvArt48P1R1Model :=
  nvArt48P1R1Model.mapSingleExplicit "有关单位和个人对依照本法作出的行政处罚和行政强制措施决定不服的，可以依法申请行政复议或者提起行政诉讼" [.nvArt48P1R1]
@[norm_projection] def nvArt48P1R1Projection : LegalModel.EnumerationProjection nvArt48P1R1Model :=
  nvArt48P1R1Map.statement .right "有关单位和个人"
    (decode := nvArt48P1R1Map.decodeExact "可以依法申请行政复议或者提起行政诉讼" "有关单位和个人对依照本法作出的行政处罚和行政强制措施决定不服的，可以依法申请行政复议或者提起行政诉讼")
    (prerequisites := ["对依照本法作出的行政处罚和行政强制措施决定不服"])

@[legal_model] def nvArt50P1R1Model : LegalModel (List AntiTelecomFraudNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_08_004", "2022-09-02"⟩ 50 "1"
    "本法自2022年12月1日起施行。").literalModel
    "第50条（1）条文规范语义映射。"
    "仅承接第50条（1）对应条文原文。"
    [.nvArt50P1R1]
@[legal_model] def nvArt50P1R1Map : LegalModel.EnumerationMapping nvArt50P1R1Model :=
  nvArt50P1R1Model.mapSingleExplicit "本法自2022年12月1日起施行" [.nvArt50P1R1]
@[norm_projection] def nvArt50P1R1Projection : LegalModel.EnumerationProjection nvArt50P1R1Model :=
  nvArt50P1R1Map.statement .effect "本法"
    (decode := nvArt50P1R1Map.decodeExact "自2022年12月1日起施行" "本法自2022年12月1日起施行")
    (proceduralTiming := some "2022年12月1日")

@[legal_model] def nvArt39Map39i1Model : LegalModel (List AntiTelecomFraudNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_08_004", "2022-09-02"⟩ 39 "1.1"
    "（一）未落实国家有关规定确定的反电信网络诈骗内部控制机制的；").literalModel
    "第39条（1.1）条文规范语义映射。"
    "仅承接第39条（1.1）对应条文原文。"
    [.nvArt39Map39i1]
@[legal_model] def nvArt39Map39i1Map : LegalModel.EnumerationMapping nvArt39Map39i1Model :=
  nvArt39Map39i1Model.mapSingleExplicit "未落实国家有关规定确定的反电信网络诈骗内部控制机制的" [.nvArt39Map39i1]

@[legal_model] def nvArt39Map39i2Model : LegalModel (List AntiTelecomFraudNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_08_004", "2022-09-02"⟩ 39 "1.2"
    "（二）未履行电话卡、物联网卡实名制登记职责的；").literalModel
    "第39条（1.2）条文规范语义映射。"
    "仅承接第39条（1.2）对应条文原文。"
    [.nvArt39Map39i2]
@[legal_model] def nvArt39Map39i2Map : LegalModel.EnumerationMapping nvArt39Map39i2Model :=
  nvArt39Map39i2Model.mapSingleExplicit "未履行电话卡、物联网卡实名制登记职责的" [.nvArt39Map39i2]

@[legal_model] def nvArt39Map39i3Model : LegalModel (List AntiTelecomFraudNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_08_004", "2022-09-02"⟩ 39 "1.3"
    "（三）未履行对电话卡、物联网卡的监测识别、监测预警和相关处置职责的；").literalModel
    "第39条（1.3）条文规范语义映射。"
    "仅承接第39条（1.3）对应条文原文。"
    [.nvArt39Map39i3]
@[legal_model] def nvArt39Map39i3Map : LegalModel.EnumerationMapping nvArt39Map39i3Model :=
  nvArt39Map39i3Model.mapSingleExplicit "未履行对电话卡、物联网卡的监测识别、监测预警和相关处置职责的" [.nvArt39Map39i3]

@[legal_model] def nvArt39Map39i4Model : LegalModel (List AntiTelecomFraudNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_08_004", "2022-09-02"⟩ 39 "1.4"
    "（四）未对物联网卡用户进行风险评估，或者未限定物联网卡的开通功能、使用场景和适用设备的；").literalModel
    "第39条（1.4）条文规范语义映射。"
    "仅承接第39条（1.4）对应条文原文。"
    [.nvArt39Map39i4]
@[legal_model] def nvArt39Map39i4Map : LegalModel.EnumerationMapping nvArt39Map39i4Model :=
  nvArt39Map39i4Model.mapSingleExplicit "未对物联网卡用户进行风险评估，或者未限定物联网卡的开通功能、使用场景和适用设备的" [.nvArt39Map39i4]

@[legal_model] def nvArt39Map39i5Model : LegalModel (List AntiTelecomFraudNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_08_004", "2022-09-02"⟩ 39 "1.5"
    "（五）未采取措施对改号电话、虚假主叫或者具有相应功能的非法设备进行监测处置的。").literalModel
    "第39条（1.5）条文规范语义映射。"
    "仅承接第39条（1.5）对应条文原文。"
    [.nvArt39Map39i5]
@[legal_model] def nvArt39Map39i5Map : LegalModel.EnumerationMapping nvArt39Map39i5Model :=
  nvArt39Map39i5Model.mapSingleExplicit "未采取措施对改号电话、虚假主叫或者具有相应功能的非法设备进行监测处置的" [.nvArt39Map39i5]

@[legal_model] def nvArt39P1FullItemsModel : LegalModel (List AntiTelecomFraudNormClause) :=
  sourceArt39p1.literalModel
    "第39条第1款五项列举情形完整映射。"
    "仅承接第39条第1款全段五项列举情形原文映射。"
    [.nvArt39P1FullItem1, .nvArt39P1FullItem2, .nvArt39P1FullItem3, .nvArt39P1FullItem4, .nvArt39P1FullItem5]
@[legal_model] def nvArt39P1FullItemsMap : LegalModel.EnumerationMapping nvArt39P1FullItemsModel :=
  nvArt39P1FullItemsModel.mapAtoms [
    ("（一）未落实国家有关规定确定的反电信网络诈骗内部控制机制的", .nvArt39P1FullItem1),
    ("（二）未履行电话卡、物联网卡实名制登记职责的", .nvArt39P1FullItem2),
    ("（三）未履行对电话卡、物联网卡的监测识别、监测预警和相关处置职责的", .nvArt39P1FullItem3),
    ("（四）未对物联网卡用户进行风险评估，或者未限定物联网卡的开通功能、使用场景和适用设备的", .nvArt39P1FullItem4),
    ("（五）未采取措施对改号电话、虚假主叫或者具有相应功能的非法设备进行监测处置的", .nvArt39P1FullItem5)
  ]

end NormVerifyProjections

end CnLaw.Semantics.AntiTelecomFraud
