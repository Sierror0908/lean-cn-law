import Init

/-!
# CnLaw.Semantics.LiquidationCommitteeDuties — 《公司法》清算义务人、清算组职权与债权申报期间语义建模与守恒证明

版本与口径：本模块依据《中华人民共和国公司法》（2023 年 12 月 29 日第十四届全国人民代表大会常务委员会
第七次会议第二次修订，2024 年 7 月 1 日起施行）第二百三十二条第一款、第二款、第二百三十四条、
第二百三十五条（语料 `corpus/company_law.md` 第 1247–1275 行），对董事作为清算义务人并在解散事由出现之日
起十五日内组成清算组、清算组法定七项职权（官本第二百三十四条列明（一）至（七）项）以及通知债权人十日、
公告六十日、债权人申报债权三十日与四十五日及申报期间不得清偿规则进行 Lean 4 正面核验。语料汉字条号在
本模块注释中以阿拉伯数字第 229 条、第 232 条、第 234 条、第 235 条简称指代。

计量口径：本模块不涉货币金额；日期以日序号自然数表示，各法定期间起算日与行为日均以 `Option Nat` 承载
（`none` 表示尚未发生或未核定，不静默归零）。期间计算严格遵循《民法典》第二百零一条第一款次日起算、
闭区间口径（`startDay < d ∧ d ≤ startDay + N`），与既有 `CivilTimeLimits.lean` 口径一致；个案适用的
末日休假日顺延须结合 `Calendar` 参数另行核定。

1. **清算义务人、清算组组成与十五日期间**（第 232 条第 1、2 款）：“公司因本法第二百二十九条第一款第一项、第二项、第四项、第五项规定而解散的，应当清算。董事为公司清算义务人，应当在解散事由出现之日起十五日内组成清算组进行清算。”“清算组由董事组成，但是公司章程另有规定或者股东会决议另选他人的除外。”经证明：
   除因公司合并或者分立解散外，其余四项法定解散事由均应当清算（`art232_requires_liquidation_iff_not_merger`）；
   无章程另行规定且无股东会另选决议时，清算组默认由董事组成（`art232_default_committee_is_directors`）；
   解散日或成立日缺失（`none`）时返回 `none`（`art232_formation_missing_date_none`）；十五日内组成清算组
   当且仅当成立日处于次日起至第 15 日闭区间（`art232_formation_within_15_days_iff`），解散事由出现当日不计入
   次日起算窗口（`art232_formation_start_day_excluded`）。

2. **清算组七项法定职权守恒**（第 234 条）：“清算组在清算期间行使下列职权：”涵盖清理公司财产并编制资产负债表
   和财产清单、通知公告债权人、处理未了结业务、清缴税款、清理债权债务、分配剩余财产、代表公司参与民事诉讼活动
   共七项明文职权。以 `LiquidationPower` 枚举全部七项，证明总数为 7 且编号覆盖 1 至 7、彼此互斥
   （`art234_seven_powers_conserved`、`art234_power_number_injective`），任意组合中已行使职权项数与
   未行使职权项数之和恒等于 7（`art234_power_partition_conserved`）。

3. **通知公告与债权申报期间及禁止清偿规则**（第 235 条）：“清算组应当自成立之日起十日内通知债权人，并于六十日内在报纸上或者国家企业信用信息公示系统公告。债权人应当自接到通知之日起三十日内，未接到通知的自公告之日起四十五日内，向清算组申报其债权。”“在申报债权期间，清算组不得对债权人进行清偿。”经证明：十日通知期、
   六十日公告期、接到通知债权人三十日申报期及未接到通知债权人四十五日申报期均按次日起算闭区间成立充要关系
   （`art235_notice_within_10_days_iff`、`art235_announcement_within_60_days_iff`、
   `art235_notified_creditor_30_days_iff`、`art235_unnotified_creditor_45_days_iff`）；满足十日通知期必然
   未逾六十日公告届满日（`art235_notice_deadline_before_announcement`）；关键日期为 `none` 时返回 `none`
   （`art235_declaration_missing_date_none`）；在申报债权期间内清算组不得对债权人清偿
   （`art235_no_payment_during_declaration_period`）。

4. **具体算例**（第 232 条、第 235 条）：设解散事由出现于第 100 日，15 日成立期自第 101 日起至第 115 日届满
   （第 100 日与第 116 日不命中，第 101 日与第 115 日命中）；设清算组于第 110 日成立，10 日通知期为第 111–120 日
   （第 110/121 日不命中），60 日公告期为第 111–170 日（第 110/171 日不命中）
   （`art232_art235_committee_periods_concrete`）。设债权人于第 115 日接到通知，30 日申报期为第 116–145 日；
   设公告日为第 120 日，未接到通知债权人 45 日申报期为第 121–165 日；第 130 日处于申报期间内禁止清偿，
   第 166 日申报期届满后解除该禁止（`art235_creditor_declaration_and_payment_bar_concrete`）。

建模边界：本模块不建模清算方案的股东会或法院确认表决程序、清算义务人未及时清算之赔偿责任数额裁量、
指定清算程序细节，亦不重复建模第 236–237 条清算分配顺位与资不抵债转破产规则（见既有 `Company/Basic.lean`）；
个案适用的期间末日休假日顺延须另行核定。
-/

namespace CnLaw.Semantics.LiquidationCommitteeDuties

/-! ## 一、通用次日起算闭区间与解散清算义务定义（第 229 条、第 232 条） -/

/-- 法定整日期间判定（《民法典》第 201 条第 1 款口径）：起算当日不计入，自次日起算至第 `n` 日届满（闭区间）。 -/
def withinPeriodAfter (startDay n targetDay : Nat) : Bool :=
  decide (startDay < targetDay ∧ targetDay ≤ startDay + n)

/-- 可选日期版本的法定整日期间判定：起算日或行为日为 `none` 时返回 `none`，不静默归零。 -/
def withinPeriodAfterOpt (startDay targetDay : Option Nat) (n : Nat) : Option Bool :=
  match startDay, targetDay with
  | some s, some d => some (withinPeriodAfter s n d)
  | _, _ => none

/-- 公司解散事由（第 229 条第 1 款第一至五项）。 -/
inductive DissolutionCause where
  /-- 第一项：公司章程规定的营业期限届满或者公司章程规定的其他解散事由出现 -/
  | charterExpiryOrEvent
  /-- 第二项：股东会决议解散 -/
  | shareholderResolution
  /-- 第三项：因公司合并或者分立需要解散 -/
  | mergerOrDivision
  /-- 第四项：依法被吊销营业执照、责令关闭或者被撤销 -/
  | licenseRevokedOrOrderedClosed
  /-- 第五项：人民法院依照本法第二百三十一条的规定予以解散 -/
  | judicialDissolution
  deriving Repr, DecidableEq

/-- 是否应当清算（第 232 条第 1 款）：除第三项合并或分立外，其余四项解散事由均应当清算。 -/
def requiresLiquidation (cause : DissolutionCause) : Bool :=
  match cause with
  | .mergerOrDivision => false
  | _ => true

/-- 清算组成员来源判定（第 232 条第 2 款）。 -/
inductive CommitteeCompositionSource where
  /-- 默认由董事组成 -/
  | directors
  /-- 公司章程另有规定 -/
  | charterSpecified
  /-- 股东会决议另选他人 -/
  | shareholderResolutionAppointed
  deriving Repr, DecidableEq

/-- 清算组成员确定函数（第 232 条第 2 款）：无章程另行规定且无股东会另选决议时，由董事组成。 -/
def determineCommitteeSource (hasCharterOverride hasResolutionOverride : Bool) :
    CommitteeCompositionSource :=
  if hasCharterOverride then
    .charterSpecified
  else if hasResolutionOverride then
    .shareholderResolutionAppointed
  else
    .directors

/-- 清算组十五日内成立核验（第 232 条第 1 款）：自解散事由出现之日起十五日内组成清算组。 -/
def isCommitteeTimelyFormed (dissolutionDay formedDay : Option Nat) : Option Bool :=
  withinPeriodAfterOpt dissolutionDay formedDay 15

/-! ## 二、清算组七项法定职权（第 234 条） -/

/-- 清算组在清算期间行使的七项法定职权（第 234 条（一）至（七）项）。 -/
inductive LiquidationPower where
  /-- （一）清理公司财产，分别编制资产负债表和财产清单 -/
  | inventoryAndBalanceSheet
  /-- （二）通知、公告债权人 -/
  | notifyAndAnnounceCreditors
  /-- （三）处理与清算有关的公司未了结的业务 -/
  | handleUnfinishedBusiness
  /-- （四）清缴所欠税款以及清算过程中产生的税款 -/
  | settleTaxes
  /-- （五）清理债权、债务 -/
  | clearClaimsAndDebts
  /-- （六）分配公司清偿债务后的剩余财产 -/
  | distributeResidualAssets
  /-- （七）代表公司参与民事诉讼活动 -/
  | representInCivilLitigation
  deriving Repr, DecidableEq

/-- 第 234 条七项法定职权的法定序号（1 至 7）。 -/
def powerNumber (p : LiquidationPower) : Nat :=
  match p with
  | .inventoryAndBalanceSheet => 1
  | .notifyAndAnnounceCreditors => 2
  | .handleUnfinishedBusiness => 3
  | .settleTaxes => 4
  | .clearClaimsAndDebts => 5
  | .distributeResidualAssets => 6
  | .representInCivilLitigation => 7

/-- 第 234 条全部七项法定职权规范清单。 -/
def allLiquidationPowers : List LiquidationPower :=
  [ .inventoryAndBalanceSheet
  , .notifyAndAnnounceCreditors
  , .handleUnfinishedBusiness
  , .settleTaxes
  , .clearClaimsAndDebts
  , .distributeResidualAssets
  , .representInCivilLitigation
  ]

/-- 清算组职权行使记录（对应第 234 条七项职权）。 -/
structure PowerExerciseProfile where
  /-- 是否已行使第（一）项职权 -/
  inventoryDone : Bool
  /-- 是否已行使第（二）项职权 -/
  noticeAnnouncementDone : Bool
  /-- 是否已行使第（三）项职权 -/
  unfinishedBusinessDone : Bool
  /-- 是否已行使第（四）项职权 -/
  taxesDone : Bool
  /-- 是否已行使第（五）项职权 -/
  claimsDebtsDone : Bool
  /-- 是否已行使第（六）项职权 -/
  residualDistributionDone : Bool
  /-- 是否已行使第（七）项职权 -/
  civilLitigationDone : Bool
  deriving Repr, DecidableEq

/-- 查询某项法定职权是否已行使。 -/
def isPowerExercised (prof : PowerExerciseProfile) (p : LiquidationPower) : Bool :=
  match p with
  | .inventoryAndBalanceSheet => prof.inventoryDone
  | .notifyAndAnnounceCreditors => prof.noticeAnnouncementDone
  | .handleUnfinishedBusiness => prof.unfinishedBusinessDone
  | .settleTaxes => prof.taxesDone
  | .clearClaimsAndDebts => prof.claimsDebtsDone
  | .distributeResidualAssets => prof.residualDistributionDone
  | .representInCivilLitigation => prof.civilLitigationDone

/-- 已行使法定职权项数。 -/
def exercisedPowerCount (prof : PowerExerciseProfile) : Nat :=
  (allLiquidationPowers.filter (fun p => isPowerExercised prof p)).length

/-- 未行使法定职权项数。 -/
def unexercisedPowerCount (prof : PowerExerciseProfile) : Nat :=
  (allLiquidationPowers.filter (fun p => !isPowerExercised prof p)).length

/-! ## 三、通知公告、债权申报期间与禁止清偿规则（第 235 条） -/

/-- 十日内通知债权人核验（第 235 条第 1 款）：自清算组成立之日起十日内。 -/
def isNoticeTimely (formedDay noticeDay : Option Nat) : Option Bool :=
  withinPeriodAfterOpt formedDay noticeDay 10

/-- 六十日内公告核验（第 235 条第 1 款）：自清算组成立之日起六十日内。 -/
def isAnnouncementTimely (formedDay announcementDay : Option Nat) : Option Bool :=
  withinPeriodAfterOpt formedDay announcementDay 60

/-- 接到通知债权人三十日内申报债权核验（第 235 条第 1 款）。 -/
def isNotifiedDeclarationTimely (noticeReceivedDay declarationDay : Option Nat) : Option Bool :=
  withinPeriodAfterOpt noticeReceivedDay declarationDay 30

/-- 未接到通知债权人四十五日内申报债权核验（第 235 条第 1 款）。 -/
def isUnnotifiedDeclarationTimely (announcementDay declarationDay : Option Nat) : Option Bool :=
  withinPeriodAfterOpt announcementDay declarationDay 45

/-- 申报债权期间禁止清偿判定（第 235 条第 3 款）：在申报债权期间，清算组不得对债权人进行清偿。 -/
def isPaymentPermitted (inDeclarationPeriod : Bool) : Bool :=
  !inDeclarationPeriod

/-! ## 四、规则定理、职权守恒与具体算例 -/

/-- 应当清算充要定理（第 232 条第 1 款）：除合并或分立外，其余四项解散事由均应当清算。 -/
theorem art232_requires_liquidation_iff_not_merger (c : DissolutionCause) :
    requiresLiquidation c = true ↔ c ≠ .mergerOrDivision := by
  cases c <;> simp [requiresLiquidation]

/-- 默认清算组由董事组成定理（第 232 条第 2 款）。 -/
theorem art232_default_committee_is_directors :
    determineCommitteeSource false false = .directors := by
  decide

/-- 成立期间日期缺失保留定理（第 232 条第 1 款）：解散日或成立日为 `none` 时返回 `none`。 -/
theorem art232_formation_missing_date_none (d f : Option Nat)
    (h : d = none ∨ f = none) :
    isCommitteeTimelyFormed d f = none := by
  rcases h with rfl | rfl
  · simp [isCommitteeTimelyFormed, withinPeriodAfterOpt]
  · cases d <;> simp [isCommitteeTimelyFormed, withinPeriodAfterOpt]

/-- 十五日内成立清算组充要定理（第 232 条第 1 款）：次日起算至第 15 日届满。 -/
theorem art232_formation_within_15_days_iff (d f : Nat) :
    isCommitteeTimelyFormed (some d) (some f) = some true ↔ d < f ∧ f ≤ d + 15 := by
  simp [isCommitteeTimelyFormed, withinPeriodAfterOpt, withinPeriodAfter]

/-- 解散当日不计入次日起算窗口定理（第 232 条第 1 款、《民法典》第 201 条第 1 款）。 -/
theorem art232_formation_start_day_excluded (d : Nat) :
    isCommitteeTimelyFormed (some d) (some d) = some false := by
  simp [isCommitteeTimelyFormed, withinPeriodAfterOpt, withinPeriodAfter]

/-- 七项法定职权总数与序号守恒定理（第 234 条）。 -/
theorem art234_seven_powers_conserved :
    allLiquidationPowers.length = 7 ∧
    allLiquidationPowers.map powerNumber = [1, 2, 3, 4, 5, 6, 7] := by
  decide

/-- 七项法定职权编号单射互斥定理（第 234 条）。 -/
theorem art234_power_number_injective (p q : LiquidationPower) :
    powerNumber p = powerNumber q → p = q := by
  cases p <;> cases q <;> decide

/-- 七项职权已行使与未行使计数守恒定理（第 234 条）：任意组合中两者之和恒等于 7。 -/
theorem art234_power_partition_conserved (prof : PowerExerciseProfile) :
    exercisedPowerCount prof + unexercisedPowerCount prof = 7 := by
  cases prof with
  | mk b1 b2 b3 b4 b5 b6 b7 =>
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
      cases b5 <;> cases b6 <;> cases b7 <;> decide

/-- 十日内通知债权人充要定理（第 235 条第 1 款）。 -/
theorem art235_notice_within_10_days_iff (formed notice : Nat) :
    isNoticeTimely (some formed) (some notice) = some true ↔
      formed < notice ∧ notice ≤ formed + 10 := by
  simp [isNoticeTimely, withinPeriodAfterOpt, withinPeriodAfter]

/-- 六十日内公告充要定理（第 235 条第 1 款）。 -/
theorem art235_announcement_within_60_days_iff (formed ann : Nat) :
    isAnnouncementTimely (some formed) (some ann) = some true ↔
      formed < ann ∧ ann ≤ formed + 60 := by
  simp [isAnnouncementTimely, withinPeriodAfterOpt, withinPeriodAfter]

/-- 十日通知期涵摄于六十日公告期定理（第 235 条第 1 款）：满足十日通知期则必未逾六十日届满日。 -/
theorem art235_notice_deadline_before_announcement (formed d : Nat)
    (h : isNoticeTimely (some formed) (some d) = some true) :
    isAnnouncementTimely (some formed) (some d) = some true := by
  rw [art235_notice_within_10_days_iff] at h
  rw [art235_announcement_within_60_days_iff]
  omega

/-- 接到通知债权人三十日申报期充要定理（第 235 条第 1 款）。 -/
theorem art235_notified_creditor_30_days_iff (recv decl : Nat) :
    isNotifiedDeclarationTimely (some recv) (some decl) = some true ↔
      recv < decl ∧ decl ≤ recv + 30 := by
  simp [isNotifiedDeclarationTimely, withinPeriodAfterOpt, withinPeriodAfter]

/-- 未接到通知债权人四十五日申报期充要定理（第 235 条第 1 款）。 -/
theorem art235_unnotified_creditor_45_days_iff (ann decl : Nat) :
    isUnnotifiedDeclarationTimely (some ann) (some decl) = some true ↔
      ann < decl ∧ decl ≤ ann + 45 := by
  simp [isUnnotifiedDeclarationTimely, withinPeriodAfterOpt, withinPeriodAfter]

/-- 债权申报期间日期缺失保留定理（第 235 条第 1 款）：起算日或申报日为 `none` 时返回 `none`。 -/
theorem art235_declaration_missing_date_none (s d : Option Nat)
    (h : s = none ∨ d = none) :
    isNotifiedDeclarationTimely s d = none ∧ isUnnotifiedDeclarationTimely s d = none := by
  rcases h with rfl | rfl
  · simp [isNotifiedDeclarationTimely, isUnnotifiedDeclarationTimely, withinPeriodAfterOpt]
  · cases s <;>
      simp [isNotifiedDeclarationTimely, isUnnotifiedDeclarationTimely, withinPeriodAfterOpt]

/-- 申报债权期间禁止清偿定理（第 235 条第 3 款）：在申报债权期间内不得对债权人清偿。 -/
theorem art235_no_payment_during_declaration_period :
    isPaymentPermitted true = false ∧ isPaymentPermitted false = true := by
  decide

/-- 具体算例一（第 232 条、第 235 条）：解散日第 100 日之 15 日成立期（第 100/101/115/116 日）；
清算组第 110 日成立之 10 日通知期（第 110/111/120/121 日）与 60 日公告期（第 110/111/170/171 日）；含 `none` 分支。 -/
theorem art232_art235_committee_periods_concrete :
    isCommitteeTimelyFormed (some 100) (some 100) = some false ∧
    isCommitteeTimelyFormed (some 100) (some 101) = some true ∧
    isCommitteeTimelyFormed (some 100) (some 115) = some true ∧
    isCommitteeTimelyFormed (some 100) (some 116) = some false ∧
    isCommitteeTimelyFormed none (some 110) = none ∧
    isNoticeTimely (some 110) (some 110) = some false ∧
    isNoticeTimely (some 110) (some 111) = some true ∧
    isNoticeTimely (some 110) (some 120) = some true ∧
    isNoticeTimely (some 110) (some 121) = some false ∧
    isAnnouncementTimely (some 110) (some 110) = some false ∧
    isAnnouncementTimely (some 110) (some 111) = some true ∧
    isAnnouncementTimely (some 110) (some 170) = some true ∧
    isAnnouncementTimely (some 110) (some 171) = some false := by
  decide

/-- 具体算例二（第 235 条）：第 115 日接到通知之 30 日申报期（第 115/116/145/146 日），
第 120 日公告之 45 日申报期（第 120/121/165/166 日），以及申报期内禁止清偿、届满后解除禁止。 -/
theorem art235_creditor_declaration_and_payment_bar_concrete :
    isNotifiedDeclarationTimely (some 115) (some 115) = some false ∧
    isNotifiedDeclarationTimely (some 115) (some 116) = some true ∧
    isNotifiedDeclarationTimely (some 115) (some 145) = some true ∧
    isNotifiedDeclarationTimely (some 115) (some 146) = some false ∧
    isUnnotifiedDeclarationTimely (some 120) (some 120) = some false ∧
    isUnnotifiedDeclarationTimely (some 120) (some 121) = some true ∧
    isUnnotifiedDeclarationTimely (some 120) (some 165) = some true ∧
    isUnnotifiedDeclarationTimely (some 120) (some 166) = some false ∧
    isUnnotifiedDeclarationTimely (some 120) none = none ∧
    isPaymentPermitted (withinPeriodAfter 120 45 130) = false ∧
    isPaymentPermitted (withinPeriodAfter 120 45 166) = true := by
  decide

/-- Main.lean 演示输出入口：展示第 232 条、第 234 条、第 235 条清算义务人、职权与期间算例。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《公司法》第232、234、235条清算义务人、清算组职权与债权申报期间"
  IO.println s!"    - 第234条清算组法定职权项数: {allLiquidationPowers.length}"
  IO.println s!"    - 解散第100日、第115日/第116日成立清算组: {repr (isCommitteeTimelyFormed (some 100) (some 115))} / {repr (isCommitteeTimelyFormed (some 100) (some 116))}"
  IO.println s!"    - 成立第110日、第120日通知 / 第170日公告: {repr (isNoticeTimely (some 110) (some 120))} / {repr (isAnnouncementTimely (some 110) (some 170))}"
  IO.println s!"    - 第115日接通知于第145日申报 / 第120日公告于第165日申报: {repr (isNotifiedDeclarationTimely (some 115) (some 145))} / {repr (isUnnotifiedDeclarationTimely (some 120) (some 165))}"

end CnLaw.Semantics.LiquidationCommitteeDuties
