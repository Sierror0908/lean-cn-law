import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国公司法》第157至161条、第163至177条：股份转让与国家出资公司组织机构特别规定

本模块对《中华人民共和国公司法》（2023年12月29日第二次修订，2024年7月1日起施行，`cn_03_007`）
第六章第二节（股份转让，第157至161条、第163至167条；第162条已由既有模块 `ReductionRepurchase` 覆盖）
与第七章（国家出资公司组织机构的特别规定，第168至177条）共 20 条条款建立纯内核三态语义模型与全称性质证明。

## 阅读导航与核心边界
1. **股份转让规则（第157至161条、第163至167条）**：自由转让与章程限制、依法设立证券交易场所、背书转让与股东名册
   变更（会前20日与分红基准日前5日冻结窗及上市公司特别规定）、公开发行前股份上市1年及董监高在职25%/离职半年限售
   （精确公历 `Ymd.addYearsClamped?` / `Ymd.addMonthsClamped?` 并就“一年内/半年内”周年届满日是否含当日并列登记两个
   `.unverified` `Interpretation.Candidate` 证出 `DisagreeOn`）、异议股东回购请求权（非公开发行公司、60日协商/90日起诉/
   6个月精确公历转让注销）、财务资助原则禁止与员工持股计划/公司利益10%累计上限且全体董事三分之二例外、股票灭失公示催告、
   上市交易与信息披露、自然人股东资格继承及受限股份章程例外。
2. **国家出资公司特别规定（第168至177条）**：特别法优先与国家出资公司双类型涵盖、出资人职责与履行出资人职责的机构、
   党组织领导作用、国有独资公司章程制定、不设股东会与7项不可授权董事会事项、外部董事过半数与
   职工代表民主选举、经理聘任及兼任审批、外部兼职禁止、审计委员会替代监事会及内部合规风控制度。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawPart2.ShareTransferAndStateInvested

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.TimePeriod

/-! ## 三值逻辑通用充要引理 -/

@[legal_auxiliary "三值逻辑合取否定充要条件，不涉及具体法律判断"]
private theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取成立充要条件，不涉及具体法律判断"]
private theorem fs_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立与否定充要条件，不涉及具体法律判断"]
private theorem fs_not_iff (a : FactStatus) :
    (a.not = .established ↔ a = .negated) ∧ (a.not = .negated ↔ a = .established) := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑列表全合取否定充要条件，不涉及具体法律判断"]
private theorem fs_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, fs_and_eq_negated_iff, List.mem_cons, exists_eq_or_imp,
      fs_all_eq_negated_iff]

@[legal_auxiliary "三值逻辑条件蕴含组合子，不涉及具体法律判断"]
private def fsImplies (cond req : FactStatus) : FactStatus :=
  cond.not.or req

@[legal_auxiliary "三值逻辑条件蕴含成立与否定充要条件，不涉及具体法律判断"]
private theorem fsImplies_iff (cond req : FactStatus) :
    (fsImplies cond req = .established ↔ cond = .negated ∨ req = .established) ∧
    (fsImplies cond req = .negated ↔ cond = .established ∧ req = .negated) := by
  cases cond <;> cases req <;> decide

@[legal_auxiliary "布尔转三值逻辑的成立与否定充要条件，不涉及具体法律判断"]
private theorem fs_ofBool_iff (b : Bool) :
    (FactStatus.ofBool b = .established ↔ b = true) ∧
    (FactStatus.ofBool b = .negated ↔ b = false) := by
  cases b <;> decide

/-! ## 第157条：股份有限公司股份自由转让与章程限制 -/

/-- 第157条股份转让自由及章程限制事实输入。 -/
@[legal_model] structure Art157ShareTransferFacts where
  isJscShareholder : FactStatus
  charterRestrictsTransfer : FactStatus
  compliesWithCharterRestriction : FactStatus
  deriving DecidableEq, Repr

/-- 第157条股份转让合规三态判定。 -/
@[legal_model] def art157TransferPermitted (f : Art157ShareTransferFacts) : FactStatus :=
  f.isJscShareholder.and (fsImplies f.charterRestrictsTransfer f.compliesWithCharterRestriction)

@[legal_model] def art157Model : LegalModel (Art157ShareTransferFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 157, "1"⟩,
     "股份有限公司的股东持有的股份可以向其他股东转让，也可以向股东以外的人转让；公司章程对股份转让有限制的，其转让按照公司章程的规定进行。"⟩
    "股份有限公司股东所持股份原则上可自由向内外部转让；公司章程设有转让限制的，须依章程规定进行。"
    "同时须遵守第158至160条的交易场所、登记及限售期规则。"
    art157TransferPermitted
    (externalFacts := ["股东身份、章程是否存在有效转让限制及转让是否符合该限制。"])

theorem art157_share_transfer_iff (f : Art157ShareTransferFacts) :
    (art157TransferPermitted f = .established ↔
      f.isJscShareholder = .established ∧
      (f.charterRestrictsTransfer = .negated ∨ f.compliesWithCharterRestriction = .established)) ∧
    (art157TransferPermitted f = .negated ↔
      f.isJscShareholder = .negated ∨
      (f.charterRestrictsTransfer = .established ∧ f.compliesWithCharterRestriction = .negated)) := by
  unfold art157TransferPermitted
  constructor
  · rw [FactStatus.and_eq_established_iff, (fsImplies_iff _ _).1]
  · rw [fs_and_eq_negated_iff, (fsImplies_iff _ _).2]

/-! ## 第158条：股份转让场所与国务院规定方式 -/

/-- 第158条股份转让场所与方式事实输入。 -/
@[legal_model] structure Art158TransferVenueFacts where
  viaLawfulSecuritiesTradingVenue : FactStatus
  viaStateCouncilPrescribedOtherWay : FactStatus
  deriving DecidableEq, Repr

/-- 第158条合规三态判定。 -/
@[legal_model] def art158VenueCompliant (f : Art158TransferVenueFacts) : FactStatus :=
  f.viaLawfulSecuritiesTradingVenue.or f.viaStateCouncilPrescribedOtherWay

@[legal_model] def art158Model : LegalModel (Art158TransferVenueFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 158, "1"⟩,
     "股东转让其股份，应当在依法设立的证券交易场所进行或者按照国务院规定的其他方式进行。"⟩
    "股东转让股份须在依法设立的证券交易场所进行或按国务院规定的其他方式进行。"
    "非上市股份公司场外协议转让是否属于“国务院规定的其他方式”或现行登记实践由外部规范核定。"
    art158VenueCompliant
    (externalFacts := ["转让是否在依法设立的证券交易场所完成或符合国务院规定的其他方式。"])

theorem art158_transfer_venue_iff (f : Art158TransferVenueFacts) :
    (art158VenueCompliant f = .established ↔
      f.viaLawfulSecuritiesTradingVenue = .established ∨
      f.viaStateCouncilPrescribedOtherWay = .established) ∧
    (art158VenueCompliant f = .negated ↔
      f.viaLawfulSecuritiesTradingVenue = .negated ∧
      f.viaStateCouncilPrescribedOtherWay = .negated) := by
  unfold art158VenueCompliant
  exact ⟨fs_or_eq_established_iff _ _, FactStatus.or_eq_negated_iff _ _⟩

/-! ## 第159条：背书转让、股东名册变更及20日/5日冻结期 -/

/-- 第159条股票转让与股东名册变更事实输入。 -/
@[legal_model] structure Art159RegisterChangeFacts where
  transferredByEndorsementOrStatutoryWay : FactStatus
  transfereeRecordedInRegister : FactStatus
  daysBeforeShareholderMeeting : Option Nat
  daysBeforeDividendRecordDate : Option Nat
  hasListedCompanySpecialOverride : FactStatus
  deriving DecidableEq, Repr

/-- 第159条第2款股东名册是否处于法定禁止变更冻结窗口（会前20日内或分红基准日前5日内，且无上市公司特别规定例外）。 -/
@[legal_model] def art159RegisterChangeBlocked (f : Art159RegisterChangeFacts) : FactStatus :=
  let inMeetingFreeze : FactStatus :=
    match f.daysBeforeShareholderMeeting with
    | none => .negated
    | some d => FactStatus.ofBool (decide (d ≤ 20))
  let inDividendFreeze : FactStatus :=
    match f.daysBeforeDividendRecordDate with
    | none => .negated
    | some d => FactStatus.ofBool (decide (d ≤ 5))
  (inMeetingFreeze.or inDividendFreeze).and f.hasListedCompanySpecialOverride.not

/-- 第159条股票转让登记合规结果。 -/
@[legal_model] structure Art159Outcome where
  transferAndRecordingValid : FactStatus
  registerChangeBlocked : FactStatus
  deriving DecidableEq, Repr

/-- 第159条完整三态评估。 -/
@[legal_model] def art159Evaluate (f : Art159RegisterChangeFacts) : Art159Outcome :=
  let blocked := art159RegisterChangeBlocked f
  { transferAndRecordingValid :=
      FactStatus.all
        [f.transferredByEndorsementOrStatutoryWay,
         f.transfereeRecordedInRegister,
         blocked.not]
    registerChangeBlocked := blocked }

@[legal_model] def art159Model : LegalModel (Art159RegisterChangeFacts → Art159Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 159, "1"⟩,
     "股票的转让，由股东以背书方式或者法律、行政法规规定的其他方式进行；转让后由公司将受让人的姓名或者名称及住所记载于股东名册。"⟩
    "股票须以背书或法定其他方式转让并记载受让人姓名/名称及住所于股东名册；股东会召开前20日内或分配股利基准日前5日内原则上不得变更股东名册，但法律、行政法规或证监会对上市公司另有规定的从其规定。"
    "`daysBeforeShareholderMeeting = none` / `daysBeforeDividendRecordDate = none` 表示当前不存在待召开股东会或待分红基准日。"
    art159Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 159, "2"⟩,
        "股东会会议召开前二十日内或者公司决定分配股利的基准日前五日内，不得变更股东名册。法律、行政法规或者国务院证券监督管理机构对上市公司股东名册变更另有规定的，从其规定。"⟩
        "第159条第2款规定股东名册冻结窗口与上市公司特别规定例外。"])
    (externalFacts := ["转让方式、股东名册记载状态、距股东会召开日或分红基准日天数及上市公司特别规定适用情况。"])

theorem art159_register_change_full_iff (f : Art159RegisterChangeFacts) :
    ((art159Evaluate f).registerChangeBlocked = .established ↔
      ((∃ d, f.daysBeforeShareholderMeeting = some d ∧ d ≤ 20) ∨
       (∃ d, f.daysBeforeDividendRecordDate = some d ∧ d ≤ 5)) ∧
      f.hasListedCompanySpecialOverride = .negated) ∧
    ((art159Evaluate f).registerChangeBlocked = .negated ↔
      ((∀ d, f.daysBeforeShareholderMeeting = some d → 20 < d) ∧
       (∀ d, f.daysBeforeDividendRecordDate = some d → 5 < d)) ∨
      f.hasListedCompanySpecialOverride = .established) ∧
    ((art159Evaluate f).transferAndRecordingValid = .established ↔
      f.transferredByEndorsementOrStatutoryWay = .established ∧
      f.transfereeRecordedInRegister = .established ∧
      (art159Evaluate f).registerChangeBlocked = .negated) ∧
    ((art159Evaluate f).transferAndRecordingValid = .negated ↔
      f.transferredByEndorsementOrStatutoryWay = .negated ∨
      f.transfereeRecordedInRegister = .negated ∨
      (art159Evaluate f).registerChangeBlocked = .established) := by
  have hBlk :
      (art159RegisterChangeBlocked f = .established ↔
        ((∃ d, f.daysBeforeShareholderMeeting = some d ∧ d ≤ 20) ∨
         (∃ d, f.daysBeforeDividendRecordDate = some d ∧ d ≤ 5)) ∧
        f.hasListedCompanySpecialOverride = .negated) ∧
      (art159RegisterChangeBlocked f = .negated ↔
        ((∀ d, f.daysBeforeShareholderMeeting = some d → 20 < d) ∧
         (∀ d, f.daysBeforeDividendRecordDate = some d → 5 < d)) ∨
        f.hasListedCompanySpecialOverride = .established) := by
    unfold art159RegisterChangeBlocked
    constructor
    · rw [FactStatus.and_eq_established_iff, fs_or_eq_established_iff, (fs_not_iff _).1]
      cases hm : f.daysBeforeShareholderMeeting <;> cases hd : f.daysBeforeDividendRecordDate <;>
        simp [fs_ofBool_iff]
    · rw [fs_and_eq_negated_iff, FactStatus.or_eq_negated_iff, (fs_not_iff _).2]
      cases hm : f.daysBeforeShareholderMeeting <;> cases hd : f.daysBeforeDividendRecordDate <;>
        simp [fs_ofBool_iff, Nat.not_le]
  refine ⟨hBlk.1, hBlk.2, ?_, ?_⟩
  · unfold art159Evaluate
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_not_iff _).1]
  · unfold art159Evaluate
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_not_iff _).2]

/-! ## 第160条：公开发行前1年、董监高25%与离职半年限售及质权行使限制（含周年届满日双候选分歧） -/

/-- 第160条“自公司股票上市交易之日起一年内”与“离职后半年内”在周年/半年届满当日是否仍受限售的两种法学读法：
- `inclusiveAnniversaryDay`：按《民法典》第201–202条对应日届满规则，届满当日（`transferDate = endDate`）仍属“一年内/半年内”，次日起方可转让；
- `exclusiveAnniversaryDay`：按周满对应日次零时起满期口语口径，届满当日（`transferDate = endDate`）即解除限售（`transferDate < endDate` 才受限）。 -/
@[legal_auxiliary "用于并列对照第160条“一年内/半年内”届满对应日是否含当日的两种法学读法"]
inductive Art160LockupBoundaryReading where
  | inclusiveAnniversaryDay
  | exclusiveAnniversaryDay
  deriving DecidableEq, Repr

/-- 精确公历限售期间检查（`n` 个自然月，非法日期返回 `.undetermined`）。 -/
@[legal_model] def art160InCalendarLockup (r : Art160LockupBoundaryReading)
    (anchorDate transferDate : Ymd) (months : Nat) : FactStatus :=
  if !anchorDate.valid || !transferDate.valid then .undetermined
  else
    match anchorDate.addMonthsClamped? months with
    | none => .undetermined
    | some endDate =>
        match r with
        | .inclusiveAnniversaryDay =>
            FactStatus.ofBool (anchorDate.le transferDate && transferDate.le endDate)
        | .exclusiveAnniversaryDay =>
            FactStatus.ofBool (anchorDate.le transferDate && transferDate.lt endDate)

/-- 第160条股份限售与质权行使限制事实输入。 -/
@[legal_model] structure Art160LockupFacts where
  isPreIpoShare : FactStatus
  isDirectorSupervisorOrOfficer : FactStatus
  hasStatutoryOrCsrcOverride : FactStatus
  listingDate : Ymd
  transferDate : Ymd
  hasDepartedOffice : FactStatus
  departureDate : Ymd
  heldTotalShares : Nat
  transferredSharesThisYear : Nat
  declaredShareholdingToCompany : FactStatus
  charterExtraRestrictionViolated : FactStatus
  isPledgeEnforcementDuringLockup : FactStatus
  deriving DecidableEq, Repr

/-- 第160条综合判定：在给定界限读法 `r` 下，判定是否触犯任一限售禁令（返回 `.established` 表示转让/质权行使被禁止，`.negated` 表示不触发本条禁令）。 -/
@[legal_model] def art160TransferProhibited (r : Art160LockupBoundaryReading)
    (f : Art160LockupFacts) : FactStatus :=
  let oneYearLock := art160InCalendarLockup r f.listingDate f.transferDate 12
  let sixMonthDepartureLock := art160InCalendarLockup r f.departureDate f.transferDate 6
  let preIpoBlocked :=
    FactStatus.all [f.isPreIpoShare, oneYearLock, f.hasStatutoryOrCsrcOverride.not]
  let annualCapExceeded :=
    FactStatus.ofBool (decide (f.heldTotalShares < 4 * f.transferredSharesThisYear))
  let doBlocked :=
    f.isDirectorSupervisorOrOfficer.and
      ((oneYearLock.or
        (f.hasDepartedOffice.and sixMonthDepartureLock)).or
       ((f.hasDepartedOffice.not.and annualCapExceeded).or
        (f.declaredShareholdingToCompany.not.or f.charterExtraRestrictionViolated)))
  (preIpoBlocked.or doBlocked).or f.isPledgeEnforcementDuringLockup

@[legal_model] def art160Model :
    LegalModel (Art160LockupBoundaryReading → Art160LockupFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 160, "1"⟩,
     "公司公开发行股份前已发行的股份，自公司股票在证券交易所上市交易之日起一年内不得转让。法律、行政法规或者国务院证券监督管理机构对上市公司的股东、实际控制人转让其所持有的本公司股份另有规定的，从其规定。"⟩
    "第160条设立公开发行前股份上市1年限售、董监高在职期间每年25%限额、上市1年及离职后半年限售、章程额外限制，以及限售期内出质不得在限售期内行使质权五重限制；“一年内/半年内”周年届满日采用精确公历并并列登记含当日与不含当日两种候选读法。"
    "均标为 `.unverified` 候选解释，具体周年届满日口径交由法学专家结合《民法典》第201–202条与交易所结算规则复核。"
    art160TransferProhibited
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 160, "2"⟩,
        "公司董事、监事、高级管理人员应当向公司申报所持有的本公司的股份及其变动情况，在就任时确定的任职期间每年转让的股份不得超过其所持有本公司股份总数的百分之二十五；所持本公司股份自公司股票上市交易之日起一年内不得转让。上述人员离职后半年内，不得转让其所持有的本公司股份。公司章程可以对公司董事、监事、高级管理人员转让其所持有的本公司股份作出其他限制性规定。"⟩
        "第160条第2款规定董监高申报、25%年度上限、1年与半年限售及章程限制。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 160, "3"⟩,
        "股份在法律、行政法规规定的限制转让期限内出质的，质权人不得在限制转让期限内行使质权。"⟩
        "第160条第3款禁止质权人在限售期内行使质权。"])
    (externalFacts := ["上市日期、离职日期、拟转让日期、持股总数与年度累计拟转让股数、申报及质权行使状态。"])

/-- 第160条周年届满日双候选解释登记（均标为 `.unverified`）。 -/
@[legal_model] def art160BoundaryCandidate (r : Art160LockupBoundaryReading) :
    Interpretation.Candidate Art160LockupFacts where
  id := match r with
    | .inclusiveAnniversaryDay => "company_law.art160.inclusiveAnniversaryDay"
    | .exclusiveAnniversaryDay => "company_law.art160.exclusiveAnniversaryDay"
  provisionId := "cn_03_007#160.1"
  methods := match r with
    | .inclusiveAnniversaryDay => [.systematic]
    | .exclusiveAnniversaryDay => [.literal]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《公司法》第160条“一年内/半年内”届满对应日含当日与不含当日口径对照（待法学复核）"
    scopeNote := "检验公开发行前股份或离职董监高在满1年/满6个月对应日当日转让时的合法性分歧"
  }
  status := .unverified
  applies := fun f => f.listingDate.valid = true ∧ f.transferDate.valid = true
  holds := fun f => art160TransferProhibited r f = .established

@[legal_model] def art160CandidateModel :
    LegalModel (Art160LockupBoundaryReading → Interpretation.Candidate Art160LockupFacts) :=
  art160Model.withExpected art160BoundaryCandidate
    "将第160条周年/半年对应日含当日与不含当日两种口径登记为未核验候选解释。"
    "不预设任一口径为有权解释。"

/-- 第160条精确公历限售窗全称刻画与双读法精确分歧域定理：完整刻画两读法的成立、否定与未决充要条件，并证明两读法成立结论一致，当且仅当不存在日期有效且恰落在对应周年/半年届满当日（`transfer.le e = true ∧ transfer.lt e = false`）的情形。 -/
theorem art160_calendar_lockup_full_and_disagreement (anchor transfer : Ymd) (months : Nat) :
    (art160InCalendarLockup .inclusiveAnniversaryDay anchor transfer months = .established ↔
      anchor.valid = true ∧ transfer.valid = true ∧
      ∃ e, anchor.addMonthsClamped? months = some e ∧ anchor.le transfer = true ∧ transfer.le e = true) ∧
    (art160InCalendarLockup .inclusiveAnniversaryDay anchor transfer months = .negated ↔
      anchor.valid = true ∧ transfer.valid = true ∧
      ∃ e, anchor.addMonthsClamped? months = some e ∧ ¬ (anchor.le transfer = true ∧ transfer.le e = true)) ∧
    (art160InCalendarLockup .exclusiveAnniversaryDay anchor transfer months = .established ↔
      anchor.valid = true ∧ transfer.valid = true ∧
      ∃ e, anchor.addMonthsClamped? months = some e ∧ anchor.le transfer = true ∧ transfer.lt e = true) ∧
    (art160InCalendarLockup .exclusiveAnniversaryDay anchor transfer months = .negated ↔
      anchor.valid = true ∧ transfer.valid = true ∧
      ∃ e, anchor.addMonthsClamped? months = some e ∧ ¬ (anchor.le transfer = true ∧ transfer.lt e = true)) ∧
    (art160InCalendarLockup .inclusiveAnniversaryDay anchor transfer months = .undetermined ↔
      anchor.valid = false ∨ transfer.valid = false ∨ anchor.addMonthsClamped? months = none) ∧
    (art160InCalendarLockup .exclusiveAnniversaryDay anchor transfer months = .undetermined ↔
      anchor.valid = false ∨ transfer.valid = false ∨ anchor.addMonthsClamped? months = none) ∧
    ((art160InCalendarLockup .inclusiveAnniversaryDay anchor transfer months = .established ↔
      art160InCalendarLockup .exclusiveAnniversaryDay anchor transfer months = .established) ↔
      ¬ (anchor.valid = true ∧ transfer.valid = true ∧
         ∃ e, anchor.addMonthsClamped? months = some e ∧
           anchor.le transfer = true ∧ transfer.le e = true ∧ transfer.lt e = false)) := by
  unfold art160InCalendarLockup
  cases ha : anchor.valid <;> cases ht : transfer.valid
  · simp
  · simp
  · simp
  · simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, true_and]
    cases he : anchor.addMonthsClamped? months with
    | none => simp
    | some e =>
      cases h1 : anchor.le transfer <;> cases h2 : transfer.le e <;> cases h3 : transfer.lt e
      all_goals
        first
        | (simp [FactStatus.ofBool, h2, h3]; done)
        | (exfalso; simp [Ymd.le, h3] at h2)

theorem art160_transfer_prohibited_iff (r : Art160LockupBoundaryReading) (f : Art160LockupFacts) :
    (art160TransferProhibited r f = .established ↔
      (f.isPreIpoShare = .established ∧
       art160InCalendarLockup r f.listingDate f.transferDate 12 = .established ∧
       f.hasStatutoryOrCsrcOverride = .negated) ∨
      (f.isDirectorSupervisorOrOfficer = .established ∧
       (art160InCalendarLockup r f.listingDate f.transferDate 12 = .established ∨
        (f.hasDepartedOffice = .established ∧
         art160InCalendarLockup r f.departureDate f.transferDate 6 = .established) ∨
        (f.hasDepartedOffice = .negated ∧ f.heldTotalShares < 4 * f.transferredSharesThisYear) ∨
        f.declaredShareholdingToCompany = .negated ∨
        f.charterExtraRestrictionViolated = .established)) ∨
      f.isPledgeEnforcementDuringLockup = .established) ∧
    (art160TransferProhibited r f = .negated ↔
      (f.isPreIpoShare = .negated ∨
       art160InCalendarLockup r f.listingDate f.transferDate 12 = .negated ∨
       f.hasStatutoryOrCsrcOverride = .established) ∧
      (f.isDirectorSupervisorOrOfficer = .negated ∨
       (art160InCalendarLockup r f.listingDate f.transferDate 12 = .negated ∧
        (f.hasDepartedOffice = .negated ∨
         art160InCalendarLockup r f.departureDate f.transferDate 6 = .negated) ∧
        (f.hasDepartedOffice = .established ∨ ¬ (f.heldTotalShares < 4 * f.transferredSharesThisYear)) ∧
        f.declaredShareholdingToCompany = .established ∧
        f.charterExtraRestrictionViolated = .negated)) ∧
      f.isPledgeEnforcementDuringLockup = .negated) := by
  unfold art160TransferProhibited
  constructor
  · simp only [fs_or_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_not_iff _).1, (fs_ofBool_iff _).1, decide_eq_true_eq,
      or_assoc]
  · simp only [FactStatus.or_eq_negated_iff, fs_and_eq_negated_iff,
      fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_not_iff _).2, (fs_ofBool_iff _).2,
      decide_eq_false_iff_not, and_assoc]

/-- 第160条周年届满日非空真分歧见证：2024-07-01 上市的公开发行前股份于 2025-07-01 周年当日转让，含当日口径禁止转让、不含当日口径允许转让。 -/
theorem art160_anniversary_boundary_disagree :
    Interpretation.DisagreeOn
      (fun f : Art160LockupFacts => f.listingDate.valid = true ∧ f.transferDate.valid = true)
      (art160BoundaryCandidate .inclusiveAnniversaryDay).holds
      (art160BoundaryCandidate .exclusiveAnniversaryDay).holds := by
  refine ⟨⟨.established, .negated, .negated, ⟨2024, 7, 1⟩, ⟨2025, 7, 1⟩,
           .negated, ⟨2024, 7, 1⟩, 100, 0, .established, .negated, .negated⟩,
          by decide, Or.inl ⟨?_, ?_⟩⟩
  · simp only [art160BoundaryCandidate]; decide
  · simp only [art160BoundaryCandidate]; decide

/-! ## 第161条：非公开发行股份公司异议股东回购请求权与60日/90日/6个月期限 -/

/-- 第161条异议股东回购请求权与公司处置期限事实输入。 -/
@[legal_model] structure Art161AppraisalFacts where
  isPublicOfferingCompany : FactStatus
  votedAgainstResolution : FactStatus
  fiveYearsNoDividendThoughProfitable : FactStatus
  transferMajorProperty : FactStatus
  charterAmendedToContinuePastDissolution : FactStatus
  noAgreementWithin60Days : FactStatus
  daysSinceResolutionForSuit : Nat
  acquisitionDate : Ymd
  disposalOrCancellationDate : Ymd
  deriving DecidableEq, Repr

/-- 第161条第3款收购股份6个月精确公历处置/注销期限检查。 -/
@[legal_model] def art161DisposedWithinSixMonths (acqDate dispDate : Ymd) : FactStatus :=
  if !acqDate.valid || !dispDate.valid then .undetermined
  else
    match acqDate.addMonthsClamped? 6 with
    | none => .undetermined
    | some deadline =>
        FactStatus.ofBool (acqDate.le dispDate && dispDate.le deadline)

/-- 第161条异议股东回购权、起诉权与公司6个月处置合规结果。 -/
@[legal_model] structure Art161Outcome where
  appraisalRightEstablished : FactStatus
  courtSuitTimely : FactStatus
  disposalTimely : FactStatus
  deriving DecidableEq, Repr

/-- 第161条综合三态评估。 -/
@[legal_model] def art161Evaluate (f : Art161AppraisalFacts) : Art161Outcome :=
  let trigger :=
    (f.fiveYearsNoDividendThoughProfitable.or f.transferMajorProperty).or
      f.charterAmendedToContinuePastDissolution
  let appraisal :=
    FactStatus.all [f.isPublicOfferingCompany.not, f.votedAgainstResolution, trigger]
  let suit :=
    FactStatus.all
      [appraisal,
       f.noAgreementWithin60Days,
       FactStatus.ofBool (decide (f.daysSinceResolutionForSuit ≤ 90))]
  { appraisalRightEstablished := appraisal
    courtSuitTimely := suit
    disposalTimely := art161DisposedWithinSixMonths f.acquisitionDate f.disposalOrCancellationDate }

@[legal_model] def art161Model : LegalModel (Art161AppraisalFacts → Art161Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 161, "1"⟩,
     "有下列情形之一的，对股东会该项决议投反对票的股东可以请求公司按照合理的价格收购其股份，公开发行股份的公司除外："⟩
    "非公开发行股份公司在三项法定事由下，对股东会决议投反对票的股东享有合理价格回购请求权；自决议起60日内未达成协议的，可自决议起90日内起诉；公司收购后须在6个月精确公历期内转让或注销。"
    "公开发行股份的公司明文排除适用本条异议股东回购权。"
    art161Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 161, "2"⟩,
        "自股东会决议作出之日起六十日内，股东与公司不能达成股份收购协议的，股东可以自股东会决议作出之日起九十日内向人民法院提起诉讼。"⟩
        "第161条第2款规定60日协商期与90日起诉除斥期间。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 161, "3"⟩,
        "公司因本条第一款规定的情形收购的本公司股份，应当在六个月内依法转让或者注销。"⟩
        "第161条第3款规定收购股份6个月处置期限。"])
    (externalFacts := ["是否公开发行股份公司、反对票记录、三项事由、协商及起诉天数、收购日与处置注销日。"])

theorem art161_six_month_disposal_full_characterization (a d : Ymd) :
    (art161DisposedWithinSixMonths a d = .established ↔
      a.valid = true ∧ d.valid = true ∧
      ∃ e, a.addMonthsClamped? 6 = some e ∧ a.le d = true ∧ d.le e = true) ∧
    (art161DisposedWithinSixMonths a d = .negated ↔
      a.valid = true ∧ d.valid = true ∧
      ∃ e, a.addMonthsClamped? 6 = some e ∧ ¬ (a.le d = true ∧ d.le e = true)) ∧
    (art161DisposedWithinSixMonths a d = .undetermined ↔
      a.valid = false ∨ d.valid = false ∨ a.addMonthsClamped? 6 = none) := by
  unfold art161DisposedWithinSixMonths
  cases ha : a.valid <;> cases hd : d.valid
  · simp
  · simp
  · simp
  · simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, true_and]
    cases he : a.addMonthsClamped? 6 with
    | none => simp
    | some e =>
      cases h1 : a.le d <;> cases h2 : d.le e <;> simp [FactStatus.ofBool, h2]

theorem art161_appraisal_full_iff (f : Art161AppraisalFacts) :
    ((art161Evaluate f).appraisalRightEstablished = .established ↔
      f.isPublicOfferingCompany = .negated ∧
      f.votedAgainstResolution = .established ∧
      (f.fiveYearsNoDividendThoughProfitable = .established ∨
       f.transferMajorProperty = .established ∨
       f.charterAmendedToContinuePastDissolution = .established)) ∧
    ((art161Evaluate f).appraisalRightEstablished = .negated ↔
      f.isPublicOfferingCompany = .established ∨
      f.votedAgainstResolution = .negated ∨
      (f.fiveYearsNoDividendThoughProfitable = .negated ∧
       f.transferMajorProperty = .negated ∧
       f.charterAmendedToContinuePastDissolution = .negated)) ∧
    ((art161Evaluate f).courtSuitTimely = .established ↔
      (art161Evaluate f).appraisalRightEstablished = .established ∧
      f.noAgreementWithin60Days = .established ∧
      f.daysSinceResolutionForSuit ≤ 90) ∧
    ((art161Evaluate f).courtSuitTimely = .negated ↔
      (art161Evaluate f).appraisalRightEstablished = .negated ∨
      f.noAgreementWithin60Days = .negated ∨
      90 < f.daysSinceResolutionForSuit) ∧
    (art161Evaluate f).disposalTimely =
      art161DisposedWithinSixMonths f.acquisitionDate f.disposalOrCancellationDate := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · unfold art161Evaluate
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_not_iff _).1, fs_or_eq_established_iff, or_assoc]
  · unfold art161Evaluate
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_not_iff _).2, FactStatus.or_eq_negated_iff, and_assoc]
  · unfold art161Evaluate
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · unfold art161Evaluate
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2, decide_eq_false_iff_not, Nat.not_le]

/-! ## 第163条：财务资助禁止、员工持股计划与公司利益10%累计上限及赔偿责任 -/

/-- 第163条财务资助事实输入（金额单位：分）。 -/
@[legal_model] structure Art163FinancialAssistanceFacts where
  providesFinancialAssistanceForCompanyOrParentShares : FactStatus
  isEmployeeStockOwnershipPlan : FactStatus
  forCompanyInterest : FactStatus
  approvedByShareholderMeeting : FactStatus
  authorizedForBoardByCharterOrShareholders : FactStatus
  totalDirectors : Nat
  affirmativeDirectors : Nat
  issuedShareCapitalFen : Nat
  cumulativeAssistanceFen : Nat
  causedLossToCompany : FactStatus
  deriving DecidableEq, Repr

/-- 第163条财务资助合法性与赔偿责任综合结果。 -/
@[legal_model] structure Art163Outcome where
  assistanceLawful : FactStatus
  responsibleDoLiable : FactStatus
  deriving DecidableEq, Repr

/-- 第163条全分支评估：
- 原则禁止；
- 例外1：公司实施员工持股计划；
- 例外2：为公司利益，经股东会决议或授权董事会全体董事2/3以上通过，且累计总额不超过已发行股本总额10%（`10 * cum ≤ cap` 且 `0 < cap`）；
- 违反前两款给公司造成损失的，负有责任的董监高承担赔偿责任。 -/
@[legal_model] def art163Evaluate (f : Art163FinancialAssistanceFacts) : Art163Outcome :=
  let boardTwoThirds :=
    FactStatus.ofBool
      (decide (0 < f.totalDirectors ∧
               f.affirmativeDirectors ≤ f.totalDirectors ∧
               2 * f.totalDirectors ≤ 3 * f.affirmativeDirectors))
  let approvalMet :=
    f.approvedByShareholderMeeting.or
      (f.authorizedForBoardByCharterOrShareholders.and boardTwoThirds)
  let capMet :=
    FactStatus.ofBool
      (decide (0 < f.issuedShareCapitalFen ∧
               10 * f.cumulativeAssistanceFen ≤ f.issuedShareCapitalFen))
  let interestException :=
    FactStatus.all [f.forCompanyInterest, approvalMet, capMet]
  let lawful :=
    fsImplies f.providesFinancialAssistanceForCompanyOrParentShares
      (f.isEmployeeStockOwnershipPlan.or interestException)
  { assistanceLawful := lawful
    responsibleDoLiable := lawful.not.and f.causedLossToCompany }

@[legal_model] def art163Model : LegalModel (Art163FinancialAssistanceFacts → Art163Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 163, "1"⟩,
     "公司不得为他人取得本公司或者其母公司的股份提供赠与、借款、担保以及其他财务资助，公司实施员工持股计划的除外。"⟩
    "原则禁止为他人取得本公司或母公司股份提供财务资助，仅员工持股计划或为公司利益经合法决议且累计不超过已发行股本总额10%时例外允许；违法造成损失的负有责任的董监高承担赔偿责任。"
    "第162条股份回购已由既有模块 `ReductionRepurchase` 覆盖；本条准确建模第163条全部三款。"
    art163Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 163, "2"⟩,
        "为公司利益，经股东会决议，或者董事会按照公司章程或者股东会的授权作出决议，公司可以为他人取得本公司或者其母公司的股份提供财务资助，但财务资助的累计总额不得超过已发行股本总额的百分之十。董事会作出决议应当经全体董事的三分之二以上通过。"⟩
        "第163条第2款规定为公司利益例外及10%累计上限与全体董事三分之二门槛。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 163, "3"⟩,
        "违反前两款规定，给公司造成损失的，负有责任的董事、监事、高级管理人员应当承担赔偿责任。"⟩
        "第163条第3款规定违法财务资助的董监高赔偿责任。"])
    (externalFacts := ["是否提供财务资助、是否员工持股计划、公司利益认定、决议票数、累计资助额与股本总额及损失事实。"])

theorem art163_financial_assistance_full_iff (f : Art163FinancialAssistanceFacts) :
    ((art163Evaluate f).assistanceLawful = .established ↔
      f.providesFinancialAssistanceForCompanyOrParentShares = .negated ∨
      f.isEmployeeStockOwnershipPlan = .established ∨
      (f.forCompanyInterest = .established ∧
       (f.approvedByShareholderMeeting = .established ∨
        (f.authorizedForBoardByCharterOrShareholders = .established ∧
         0 < f.totalDirectors ∧
         f.affirmativeDirectors ≤ f.totalDirectors ∧
         2 * f.totalDirectors ≤ 3 * f.affirmativeDirectors)) ∧
       0 < f.issuedShareCapitalFen ∧
       10 * f.cumulativeAssistanceFen ≤ f.issuedShareCapitalFen)) ∧
    ((art163Evaluate f).assistanceLawful = .negated ↔
      f.providesFinancialAssistanceForCompanyOrParentShares = .established ∧
      f.isEmployeeStockOwnershipPlan = .negated ∧
      (f.forCompanyInterest = .negated ∨
       (f.approvedByShareholderMeeting = .negated ∧
        (f.authorizedForBoardByCharterOrShareholders = .negated ∨
         ¬ (0 < f.totalDirectors ∧
            f.affirmativeDirectors ≤ f.totalDirectors ∧
            2 * f.totalDirectors ≤ 3 * f.affirmativeDirectors))) ∨
       ¬ (0 < f.issuedShareCapitalFen ∧
          10 * f.cumulativeAssistanceFen ≤ f.issuedShareCapitalFen))) ∧
    ((art163Evaluate f).responsibleDoLiable = .established ↔
      (art163Evaluate f).assistanceLawful = .negated ∧ f.causedLossToCompany = .established) ∧
    ((art163Evaluate f).responsibleDoLiable = .negated ↔
      (art163Evaluate f).assistanceLawful = .established ∨ f.causedLossToCompany = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold art163Evaluate
    simp only [(fsImplies_iff _ _).1, fs_or_eq_established_iff,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, FactStatus.and_eq_established_iff,
      (fs_ofBool_iff _).1, decide_eq_true_eq]
  · unfold art163Evaluate
    simp only [(fsImplies_iff _ _).2, FactStatus.or_eq_negated_iff,
      fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, fs_and_eq_negated_iff,
      (fs_ofBool_iff _).2, decide_eq_false_iff_not]
  · unfold art163Evaluate
    simp only [FactStatus.and_eq_established_iff, (fs_not_iff _).1]
  · unfold art163Evaluate
    simp only [fs_and_eq_negated_iff, (fs_not_iff _).2]

/-! ## 第164条：股票被盗、遗失或灭失的公示催告与补发 -/

/-- 第164条股票公示催告与补发事实输入。 -/
@[legal_model] structure Art164LostStockFacts where
  stockStolenLostOrDestroyed : FactStatus
  courtDeclaredInvalidByPublicNotice : FactStatus
  deriving DecidableEq, Repr

/-- 第164条申请补发股票要件三态判定。 -/
@[legal_model] def art164CanApplyForReissue (f : Art164LostStockFacts) : FactStatus :=
  f.stockStolenLostOrDestroyed.and f.courtDeclaredInvalidByPublicNotice

@[legal_model] def art164Model : LegalModel (Art164LostStockFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 164, "1"⟩,
     "股票被盗、遗失或者灭失，股东可以依照《中华人民共和国民事诉讼法》规定的公示催告程序，请求人民法院宣告该股票失效。人民法院宣告该股票失效后，股东可以向公司申请补发股票。"⟩
    "股票被盗、遗失或灭失后，须先经人民法院依《民事诉讼法》公示催告程序宣告该股票失效，股东方可向公司申请补发。"
    "公示催告具体期限与除权判决程序适用《民事诉讼法》。"
    art164CanApplyForReissue
    (externalFacts := ["股票是否被盗/遗失/灭失、人民法院是否已作出宣告失效判决。"])

theorem art164_lost_stock_reissue_iff (f : Art164LostStockFacts) :
    (art164CanApplyForReissue f = .established ↔
      f.stockStolenLostOrDestroyed = .established ∧
      f.courtDeclaredInvalidByPublicNotice = .established) ∧
    (art164CanApplyForReissue f = .negated ↔
      f.stockStolenLostOrDestroyed = .negated ∨
      f.courtDeclaredInvalidByPublicNotice = .negated) := by
  unfold art164CanApplyForReissue
  exact ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-! ## 第165条：上市公司股票依法上市交易 -/

/-- 第165条上市股票交易合规事实输入。 -/
@[legal_model] structure Art165ListedTradingFacts where
  isListedCompanyStock : FactStatus
  compliesWithLawsAndAdminRegs : FactStatus
  compliesWithExchangeTradingRules : FactStatus
  deriving DecidableEq, Repr

/-- 第165条合规三态判定。 -/
@[legal_model] def art165TradingCompliant (f : Art165ListedTradingFacts) : FactStatus :=
  fsImplies f.isListedCompanyStock
    (f.compliesWithLawsAndAdminRegs.and f.compliesWithExchangeTradingRules)

@[legal_model] def art165Model : LegalModel (Art165ListedTradingFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 165, "1"⟩,
     "上市公司的股票，依照有关法律、行政法规及证券交易所交易规则上市交易。"⟩
    "上市公司股票上市交易须同时遵守有关法律、行政法规及证券交易所交易规则。"
    "属于引致性规则，具体交易制度由《证券法》及各证券交易所规则细化。"
    art165TradingCompliant
    (externalFacts := ["是否上市公司股票、是否符合法律行政法规及交易所规则。"])

theorem art165_listed_trading_iff (f : Art165ListedTradingFacts) :
    (art165TradingCompliant f = .established ↔
      f.isListedCompanyStock = .negated ∨
      (f.compliesWithLawsAndAdminRegs = .established ∧
       f.compliesWithExchangeTradingRules = .established)) ∧
    (art165TradingCompliant f = .negated ↔
      f.isListedCompanyStock = .established ∧
      (f.compliesWithLawsAndAdminRegs = .negated ∨
       f.compliesWithExchangeTradingRules = .negated)) := by
  unfold art165TradingCompliant
  constructor
  · rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff]
  · rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff]

/-! ## 第166条：上市公司依法信息披露义务 -/

/-- 第166条上市公司信息披露事实输入。 -/
@[legal_model] structure Art166ListedDisclosureFacts where
  isListedCompany : FactStatus
  disclosedPerLawAndAdminRegs : FactStatus
  deriving DecidableEq, Repr

/-- 第166条合规三态判定。 -/
@[legal_model] def art166DisclosureCompliant (f : Art166ListedDisclosureFacts) : FactStatus :=
  fsImplies f.isListedCompany f.disclosedPerLawAndAdminRegs

@[legal_model] def art166Model : LegalModel (Art166ListedDisclosureFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 166, "1"⟩,
     "上市公司应当依照法律、行政法规的规定披露相关信息。"⟩
    "上市公司负有依照法律、行政法规规定披露相关信息的法定义务。"
    "定期报告、临时报告及重大事件披露标准由《证券法》等规定细化。"
    art166DisclosureCompliant
    (externalFacts := ["是否上市公司及是否依法履行信息披露义务。"])

theorem art166_listed_disclosure_iff (f : Art166ListedDisclosureFacts) :
    (art166DisclosureCompliant f = .established ↔
      f.isListedCompany = .negated ∨ f.disclosedPerLawAndAdminRegs = .established) ∧
    (art166DisclosureCompliant f = .negated ↔
      f.isListedCompany = .established ∧ f.disclosedPerLawAndAdminRegs = .negated) := by
  unfold art166DisclosureCompliant
  exact fsImplies_iff _ _

/-! ## 第167条：自然人股东资格继承及受限股份公司章程例外 -/

/-- 第167条自然人股东资格继承事实输入。 -/
@[legal_model] structure Art167ShareholderInheritanceFacts where
  naturalPersonShareholderDeceased : FactStatus
  isLawfulHeir : FactStatus
  isTransferRestrictedJsc : FactStatus
  charterProvidesOtherwise : FactStatus
  deriving DecidableEq, Repr

/-- 第167条合法继承人可继承股东资格三态判定：仅当公司为“股份转让受限的股份有限公司”且章程另有规定时排除继承。 -/
@[legal_model] def art167HeirCanInheritQualification (f : Art167ShareholderInheritanceFacts) :
    FactStatus :=
  FactStatus.all
    [f.naturalPersonShareholderDeceased,
     f.isLawfulHeir,
     (f.isTransferRestrictedJsc.and f.charterProvidesOtherwise).not]

@[legal_model] def art167Model : LegalModel (Art167ShareholderInheritanceFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 167, "1"⟩,
     "自然人股东死亡后，其合法继承人可以继承股东资格；但是，股份转让受限的股份有限公司的章程另有规定的除外。"⟩
    "股份有限公司自然人股东死亡后合法继承人原则上可继承股东资格，仅股份转让受限的股份有限公司章程另有规定时例外排除。"
    "非股份转让受限的股份有限公司即使章程尝试限制继承亦不落入本条但书例外范围。"
    art167HeirCanInheritQualification
    (externalFacts := ["自然人股东死亡事实、合法继承人身份、公司是否属股份转让受限股份公司及章程规定。"])

theorem art167_shareholder_inheritance_iff (f : Art167ShareholderInheritanceFacts) :
    (art167HeirCanInheritQualification f = .established ↔
      f.naturalPersonShareholderDeceased = .established ∧
      f.isLawfulHeir = .established ∧
      (f.isTransferRestrictedJsc = .negated ∨ f.charterProvidesOtherwise = .negated)) ∧
    (art167HeirCanInheritQualification f = .negated ↔
      f.naturalPersonShareholderDeceased = .negated ∨
      f.isLawfulHeir = .negated ∨
      (f.isTransferRestrictedJsc = .established ∧ f.charterProvidesOtherwise = .established)) := by
  unfold art167HeirCanInheritQualification
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_not_iff _).1, fs_and_eq_negated_iff]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_not_iff _).2, FactStatus.and_eq_established_iff]

/-! ## 第168条：国家出资公司定义与第七章特别法优先适用 -/

/-- 第168条国家出资公司界定与适用顺位事实输入。 -/
@[legal_model] structure Art168StateInvestedFacts where
  isWhollyStateOwned : FactStatus
  isStateCapitalControlled : FactStatus
  isLlcOrJsc : FactStatus
  chapter7HasSpecificProvision : FactStatus
  deriving DecidableEq, Repr

/-- 第168条国家出资公司身份与适用规则结果。 -/
@[legal_model] structure Art168Outcome where
  isStateInvestedCompany : FactStatus
  applyChapter7Directly : FactStatus
  fallbackToGeneralProvisions : FactStatus
  deriving DecidableEq, Repr

/-- 第168条三态评估。 -/
@[legal_model] def art168Evaluate (f : Art168StateInvestedFacts) : Art168Outcome :=
  let stateInvested := (f.isWhollyStateOwned.or f.isStateCapitalControlled).and f.isLlcOrJsc
  { isStateInvestedCompany := stateInvested
    applyChapter7Directly := stateInvested.and f.chapter7HasSpecificProvision
    fallbackToGeneralProvisions := stateInvested.and f.chapter7HasSpecificProvision.not }

@[legal_model] def art168Model : LegalModel (Art168StateInvestedFacts → Art168Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 168, "1"⟩,
     "国家出资公司的组织机构，适用本章规定；本章没有规定的，适用本法其他规定。"⟩
    "国家出资公司涵盖国家出资的国有独资公司与国有资本控股公司（均含有限责任公司和股份有限公司），其组织机构优先适用第七章，无规定时兜底适用本法其他规定。"
    "不包括仅国有参股而非控股的公司。"
    art168Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 168, "2"⟩,
        "本法所称国家出资公司，是指国家出资的国有独资公司、国有资本控股公司，包括国家出资的有限责任公司、股份有限公司。"⟩
        "第168条第2款界定国家出资公司的外延。"])
    (externalFacts := ["是否国有独资或国有资本控股、组织形式及第七章是否就该组织机构事项有特别规定。"])

theorem art168_state_invested_full_iff (f : Art168StateInvestedFacts) :
    ((art168Evaluate f).isStateInvestedCompany = .established ↔
      (f.isWhollyStateOwned = .established ∨ f.isStateCapitalControlled = .established) ∧
      f.isLlcOrJsc = .established) ∧
    ((art168Evaluate f).isStateInvestedCompany = .negated ↔
      (f.isWhollyStateOwned = .negated ∧ f.isStateCapitalControlled = .negated) ∨
      f.isLlcOrJsc = .negated) ∧
    ((art168Evaluate f).applyChapter7Directly = .established ↔
      (art168Evaluate f).isStateInvestedCompany = .established ∧
      f.chapter7HasSpecificProvision = .established) ∧
    ((art168Evaluate f).applyChapter7Directly = .negated ↔
      (art168Evaluate f).isStateInvestedCompany = .negated ∨
      f.chapter7HasSpecificProvision = .negated) ∧
    ((art168Evaluate f).fallbackToGeneralProvisions = .established ↔
      (art168Evaluate f).isStateInvestedCompany = .established ∧
      f.chapter7HasSpecificProvision = .negated) ∧
    ((art168Evaluate f).fallbackToGeneralProvisions = .negated ↔
      (art168Evaluate f).isStateInvestedCompany = .negated ∨
      f.chapter7HasSpecificProvision = .established) := by
  unfold art168Evaluate
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [FactStatus.and_eq_established_iff, fs_or_eq_established_iff]
  · rw [fs_and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  · rw [FactStatus.and_eq_established_iff]
  · rw [fs_and_eq_negated_iff]
  · rw [FactStatus.and_eq_established_iff, (fs_not_iff _).1]
  · rw [fs_and_eq_negated_iff, (fs_not_iff _).2]

/-! ## 第169条：履行出资人职责的机构与授权 -/

/-- 第169条出资人职责主体事实输入。 -/
@[legal_model] structure Art169ContributorAgencyFacts where
  isStateInvestedCompany : FactStatus
  isStateCouncilOrLocalGovDirectly : FactStatus
  authorizedBySameLevelGovToSasacOrOtherAgency : FactStatus
  deriving DecidableEq, Repr

/-- 第169条具备履行出资人职责合法主体资格三态判定。 -/
@[legal_model] def art169HasContributorAuthority (f : Art169ContributorAgencyFacts) : FactStatus :=
  f.isStateInvestedCompany.and
    (f.isStateCouncilOrLocalGovDirectly.or f.authorizedBySameLevelGovToSasacOrOtherAgency)

@[legal_model] def art169Model : LegalModel (Art169ContributorAgencyFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 169, "1"⟩,
     "国家出资公司，由国务院或者地方人民政府分别代表国家依法履行出资人职责，享有出资人权益。国务院或者地方人民政府可以授权国有资产监督管理机构或者其他部门、机构代表本级人民政府对国家出资公司履行出资人职责。"⟩
    "国家出资公司由国务院或地方人民政府直接履职，或由其授权国资监管机构及其他部门、机构代表本级政府履行出资人职责。"
    "具体分级履职划分与授权范围还须结合《企业国有资产法》核定。"
    art169HasContributorAuthority
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 169, "2"⟩,
        "代表本级人民政府履行出资人职责的机构、部门，以下统称为履行出资人职责的机构。"⟩
        "第169条第2款界定“履行出资人职责的机构”简称。"])
    (externalFacts := ["是否国家出资公司、履职主体是否本级政府或经其合法授权的机构部门。"])

theorem art169_contributor_authority_iff (f : Art169ContributorAgencyFacts) :
    (art169HasContributorAuthority f = .established ↔
      f.isStateInvestedCompany = .established ∧
      (f.isStateCouncilOrLocalGovDirectly = .established ∨
       f.authorizedBySameLevelGovToSasacOrOtherAgency = .established)) ∧
    (art169HasContributorAuthority f = .negated ↔
      f.isStateInvestedCompany = .negated ∨
      (f.isStateCouncilOrLocalGovDirectly = .negated ∧
       f.authorizedBySameLevelGovToSasacOrOtherAgency = .negated)) := by
  unfold art169HasContributorAuthority
  constructor
  · rw [FactStatus.and_eq_established_iff, fs_or_eq_established_iff]
  · rw [fs_and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-! ## 第170条：国家出资公司中中国共产党组织的领导作用 -/

/-- 第170条国家出资公司党组织治理衔接事实输入。 -/
@[legal_model] structure Art170PartyOrgGovernanceFacts where
  isStateInvestedCompany : FactStatus
  actsPerPartyConstitution : FactStatus
  studiesAndDiscussesMajorManagementMatters : FactStatus
  supportsCorporateOrgansLawfulExercise : FactStatus
  deriving DecidableEq, Repr

/-- 第170条合规三态判定。 -/
@[legal_model] def art170Compliant (f : Art170PartyOrgGovernanceFacts) : FactStatus :=
  fsImplies f.isStateInvestedCompany
    (FactStatus.all
      [f.actsPerPartyConstitution,
       f.studiesAndDiscussesMajorManagementMatters,
       f.supportsCorporateOrgansLawfulExercise])

@[legal_model] def art170Model : LegalModel (Art170PartyOrgGovernanceFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 170, "1"⟩,
     "国家出资公司中中国共产党的组织，按照中国共产党章程的规定发挥领导作用，研究讨论公司重大经营管理事项，支持公司的组织机构依法行使职权。"⟩
    "国家出资公司党组织按党章发挥领导作用，前置研究讨论重大经营管理事项，并支持董事会等法定组织机构依法行使职权。"
    "具体重大经营管理事项清单由企业章程及党内法规另行细化。"
    art170Compliant
    (externalFacts := ["国家出资公司身份、党组织依党章前置研究讨论及支持法定组织机构行权情况。"])

theorem art170_party_org_governance_iff (f : Art170PartyOrgGovernanceFacts) :
    (art170Compliant f = .established ↔
      f.isStateInvestedCompany = .negated ∨
      (f.actsPerPartyConstitution = .established ∧
       f.studiesAndDiscussesMajorManagementMatters = .established ∧
       f.supportsCorporateOrgansLawfulExercise = .established)) ∧
    (art170Compliant f = .negated ↔
      f.isStateInvestedCompany = .established ∧
      (f.actsPerPartyConstitution = .negated ∨
       f.studiesAndDiscussesMajorManagementMatters = .negated ∨
       f.supportsCorporateOrgansLawfulExercise = .negated)) := by
  unfold art170Compliant
  constructor
  · rw [(fsImplies_iff _ _).1]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · rw [(fsImplies_iff _ _).2]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-! ## 第171条：国有独资公司章程制定权 -/

/-- 第171条国有独资公司章程制定事实输入。 -/
@[legal_model] structure Art171WhollyStateCharterFacts where
  isWhollyStateOwnedCompany : FactStatus
  formulatedByContributorAgency : FactStatus
  deriving DecidableEq, Repr

/-- 第171条合规三态判定（2023年修订删除旧法“或由董事会制订报批”路径，统一由履行出资人职责的机构制定）。 -/
@[legal_model] def art171CharterValid (f : Art171WhollyStateCharterFacts) : FactStatus :=
  fsImplies f.isWhollyStateOwnedCompany f.formulatedByContributorAgency

@[legal_model] def art171Model : LegalModel (Art171WhollyStateCharterFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 171, "1"⟩,
     "国有独资公司章程由履行出资人职责的机构制定。"⟩
    "国有独资公司章程专由履行出资人职责的机构制定。"
    "国有资本控股公司（非国有独资）不适用本条。"
    art171CharterValid
    (externalFacts := ["是否国有独资公司及章程是否由履行出资人职责的机构制定。"])

theorem art171_wholly_state_charter_iff (f : Art171WhollyStateCharterFacts) :
    (art171CharterValid f = .established ↔
      f.isWhollyStateOwnedCompany = .negated ∨ f.formulatedByContributorAgency = .established) ∧
    (art171CharterValid f = .negated ↔
      f.isWhollyStateOwnedCompany = .established ∧ f.formulatedByContributorAgency = .negated) := by
  unfold art171CharterValid
  exact fsImplies_iff _ _

/-! ## 第172条：国有独资公司不设股东会与七项不可授权事项 -/

/-- 第172条国有独资公司股东会职权与七项不可授权保留事项事实输入。 -/
@[legal_model] structure Art172DelegationFacts where
  isWhollyStateOwnedCompany : FactStatus
  isCharterFormulationOrAmendment : FactStatus
  isMergerOrDivision : FactStatus
  isDissolutionOrBankruptcyFiling : FactStatus
  isCapitalIncreaseOrDecrease : FactStatus
  isProfitDistribution : FactStatus
  decidedByContributorAgency : FactStatus
  delegatedToBoardByAgency : FactStatus
  decidedByBoard : FactStatus
  deriving DecidableEq, Repr

/-- 第172条是否属于七类不可授权董事会决定的股东会保留事项。 -/
@[legal_model] def art172IsReservedMatter (f : Art172DelegationFacts) : FactStatus :=
  (((f.isCharterFormulationOrAmendment.or f.isMergerOrDivision).or
    f.isDissolutionOrBankruptcyFiling).or
   f.isCapitalIncreaseOrDecrease).or
  f.isProfitDistribution

/-- 第172条职权行使合法性三态判定：凡落入七项保留事项者必须由履行出资人职责的机构直接决定，董事会不得代决；非保留事项可由机构决定或经机构授权后由董事会决定。 -/
@[legal_model] def art172DecisionLawful (f : Art172DelegationFacts) : FactStatus :=
  let reserved := art172IsReservedMatter f
  let boardPath := (reserved.not.and f.delegatedToBoardByAgency).and f.decidedByBoard
  fsImplies f.isWhollyStateOwnedCompany (f.decidedByContributorAgency.or boardPath)

@[legal_model] def art172Model : LegalModel (Art172DelegationFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 172, "1"⟩,
     "国有独资公司不设股东会，由履行出资人职责的机构行使股东会职权。履行出资人职责的机构可以授权公司董事会行使股东会的部分职权，但公司章程的制定和修改，公司的合并、分立、解散、申请破产，增加或者减少注册资本，分配利润，应当由履行出资人职责的机构决定。"⟩
    "国有独资公司不设股东会；章程制定修改、合并、分立、解散、申请破产、增减注册资本、分配利润七项保留事项须专由履行出资人职责的机构决定，其余股东会职权可由机构直接行使或授权董事会行使。"
    "较2018年旧法新增章程制定修改、申请破产、分配利润三项不可授权事项，删除发行公司债券。"
    art172DecisionLawful
    (externalFacts := ["是否国有独资公司、争议事项是否属七项保留事项、机构决定与董事会授权及决议情况。"])

theorem art172_delegation_boundary_iff (f : Art172DelegationFacts) :
    (art172IsReservedMatter f = .established ↔
      f.isCharterFormulationOrAmendment = .established ∨
      f.isMergerOrDivision = .established ∨
      f.isDissolutionOrBankruptcyFiling = .established ∨
      f.isCapitalIncreaseOrDecrease = .established ∨
      f.isProfitDistribution = .established) ∧
    (art172IsReservedMatter f = .negated ↔
      f.isCharterFormulationOrAmendment = .negated ∧
      f.isMergerOrDivision = .negated ∧
      f.isDissolutionOrBankruptcyFiling = .negated ∧
      f.isCapitalIncreaseOrDecrease = .negated ∧
      f.isProfitDistribution = .negated) ∧
    (art172DecisionLawful f = .established ↔
      f.isWhollyStateOwnedCompany = .negated ∨
      f.decidedByContributorAgency = .established ∨
      (art172IsReservedMatter f = .negated ∧
       f.delegatedToBoardByAgency = .established ∧
       f.decidedByBoard = .established)) ∧
    (art172DecisionLawful f = .negated ↔
      f.isWhollyStateOwnedCompany = .established ∧
      f.decidedByContributorAgency = .negated ∧
      (art172IsReservedMatter f = .established ∨
       f.delegatedToBoardByAgency = .negated ∨
       f.decidedByBoard = .negated)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold art172IsReservedMatter
    simp only [fs_or_eq_established_iff, or_assoc]
  · unfold art172IsReservedMatter
    simp only [FactStatus.or_eq_negated_iff, and_assoc]
  · unfold art172DecisionLawful
    simp only [(fsImplies_iff _ _).1, fs_or_eq_established_iff, FactStatus.and_eq_established_iff,
      (fs_not_iff _).1, and_assoc]
  · unfold art172DecisionLawful
    simp only [(fsImplies_iff _ _).2, FactStatus.or_eq_negated_iff, fs_and_eq_negated_iff,
      (fs_not_iff _).2, or_assoc]

/-! ## 第173条：国有独资公司董事会组成（外部董事过半数、职工代表民主选举与董事长指定） -/

/-- 第173条国有独资公司董事会组成事实输入。 -/
@[legal_model] structure Art173WhollyStateBoardFacts where
  isWhollyStateOwnedCompany : FactStatus
  totalBoardMembers : Nat
  externalBoardMembers : Nat
  hasEmployeeRepresentative : FactStatus
  employeeRepElectedByEmployeeCongress : FactStatus
  nonEmployeeMembersAppointedByAgency : FactStatus
  hasSingleChairDesignatedByAgencyFromBoard : FactStatus
  viceChairIfAnyDesignatedByAgencyFromBoard : FactStatus
  deriving DecidableEq, Repr

/-- 第173条国有独资公司董事会组成合规三态判定。 -/
@[legal_model] def art173BoardCompliant (f : Art173WhollyStateBoardFacts) : FactStatus :=
  let externalMajority :=
    FactStatus.ofBool
      (decide (f.externalBoardMembers ≤ f.totalBoardMembers ∧
               f.totalBoardMembers < 2 * f.externalBoardMembers))
  fsImplies f.isWhollyStateOwnedCompany
    (FactStatus.all
      [externalMajority,
       f.hasEmployeeRepresentative,
       f.employeeRepElectedByEmployeeCongress,
       f.nonEmployeeMembersAppointedByAgency,
       f.hasSingleChairDesignatedByAgencyFromBoard,
       f.viceChairIfAnyDesignatedByAgencyFromBoard])

@[legal_model] def art173Model : LegalModel (Art173WhollyStateBoardFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 173, "2"⟩,
     "国有独资公司的董事会成员中，应当过半数为外部董事，并应当有公司职工代表。"⟩
    "国有独资公司董事会成员须严格过半数为外部董事并包含公司职工代表；非职工董事由履行出资人职责的机构委派，职工董事由职工代表大会选举产生；设董事长一人（可设副董事长）由机构从董事会成员中指定。"
    "2023年修订新增“应当过半数为外部董事”强制比例要求，恰好半数不满足过半数。"
    art173BoardCompliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 173, "1"⟩,
        "国有独资公司的董事会依照本法规定行使职权。"⟩ "第173条第1款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 173, "3"⟩,
        "董事会成员由履行出资人职责的机构委派；但是，董事会成员中的职工代表由公司职工代表大会选举产生。"⟩
        "第173条第3款规定委派与职工代表大会选举双轨产生方式。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 173, "4"⟩,
        "董事会设董事长一人，可以设副董事长。董事长、副董事长由履行出资人职责的机构从董事会成员中指定。"⟩
        "第173条第4款规定董事长及副董事长指定方式。"])
    (externalFacts := ["董事会总人数、外部董事人数、职工代表选举程序、委派及董事长指定记录。"])

theorem art173_wholly_state_board_iff (f : Art173WhollyStateBoardFacts) :
    (art173BoardCompliant f = .established ↔
      f.isWhollyStateOwnedCompany = .negated ∨
      (f.externalBoardMembers ≤ f.totalBoardMembers ∧
       f.totalBoardMembers < 2 * f.externalBoardMembers ∧
       f.hasEmployeeRepresentative = .established ∧
       f.employeeRepElectedByEmployeeCongress = .established ∧
       f.nonEmployeeMembersAppointedByAgency = .established ∧
       f.hasSingleChairDesignatedByAgencyFromBoard = .established ∧
       f.viceChairIfAnyDesignatedByAgencyFromBoard = .established)) ∧
    (art173BoardCompliant f = .negated ↔
      f.isWhollyStateOwnedCompany = .established ∧
      (¬ (f.externalBoardMembers ≤ f.totalBoardMembers ∧
          f.totalBoardMembers < 2 * f.externalBoardMembers) ∨
       f.hasEmployeeRepresentative = .negated ∨
       f.employeeRepElectedByEmployeeCongress = .negated ∨
       f.nonEmployeeMembersAppointedByAgency = .negated ∨
       f.hasSingleChairDesignatedByAgencyFromBoard = .negated ∨
       f.viceChairIfAnyDesignatedByAgencyFromBoard = .negated)) := by
  unfold art173BoardCompliant
  constructor
  · rw [(fsImplies_iff _ _).1]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1, decide_eq_true_eq, and_assoc]
  · rw [(fsImplies_iff _ _).2]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2, decide_eq_false_iff_not]

/-! ## 第174条：国有独资公司经理聘任与董事兼任经理审批 -/

/-- 第174条国有独资公司经理聘任与兼任事实输入。 -/
@[legal_model] structure Art174ManagerAppointmentFacts where
  isWhollyStateOwnedCompany : FactStatus
  hiredOrDismissedByBoard : FactStatus
  boardMemberConcurrentlyServesAsManager : FactStatus
  contributorAgencyConsented : FactStatus
  deriving DecidableEq, Repr

/-- 第174条合规三态判定。 -/
@[legal_model] def art174Compliant (f : Art174ManagerAppointmentFacts) : FactStatus :=
  fsImplies f.isWhollyStateOwnedCompany
    (f.hiredOrDismissedByBoard.and
      (fsImplies f.boardMemberConcurrentlyServesAsManager f.contributorAgencyConsented))

@[legal_model] def art174Model : LegalModel (Art174ManagerAppointmentFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 174, "1"⟩,
     "国有独资公司的经理由董事会聘任或者解聘。"⟩
    "国有独资公司经理由董事会聘任或解聘；董事会成员兼任经理须经履行出资人职责的机构同意。"
    "不排除第173条下外部董事身份对兼任经理的独立性限制。"
    art174Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 174, "2"⟩,
        "经履行出资人职责的机构同意，董事会成员可以兼任经理。"⟩
        "第174条第2款规定董事兼任经理须经履行出资人职责的机构同意。"])
    (externalFacts := ["经理任免主体、是否存在董事兼任经理及出资人机构同意记录。"])

theorem art174_manager_appointment_iff (f : Art174ManagerAppointmentFacts) :
    (art174Compliant f = .established ↔
      f.isWhollyStateOwnedCompany = .negated ∨
      (f.hiredOrDismissedByBoard = .established ∧
       (f.boardMemberConcurrentlyServesAsManager = .negated ∨
        f.contributorAgencyConsented = .established))) ∧
    (art174Compliant f = .negated ↔
      f.isWhollyStateOwnedCompany = .established ∧
      (f.hiredOrDismissedByBoard = .negated ∨
       (f.boardMemberConcurrentlyServesAsManager = .established ∧
        f.contributorAgencyConsented = .negated))) := by
  unfold art174Compliant
  constructor
  · rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff, (fsImplies_iff _ _).1]
  · rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff, (fsImplies_iff _ _).2]

/-! ## 第175条：国有独资公司董事、高管外部兼职禁止与同意例外 -/

/-- 第175条国有独资公司董事高管外部兼职事实输入。 -/
@[legal_model] structure Art175ConcurrentOfficeFacts where
  isWhollyStateOwnedDirectorOrOfficer : FactStatus
  holdsConcurrentOfficeInOtherEntity : FactStatus
  contributorAgencyConsented : FactStatus
  deriving DecidableEq, Repr

/-- 第175条合规三态判定。 -/
@[legal_model] def art175Compliant (f : Art175ConcurrentOfficeFacts) : FactStatus :=
  fsImplies (f.isWhollyStateOwnedDirectorOrOfficer.and f.holdsConcurrentOfficeInOtherEntity)
    f.contributorAgencyConsented

@[legal_model] def art175Model : LegalModel (Art175ConcurrentOfficeFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 175, "1"⟩,
     "国有独资公司的董事、高级管理人员，未经履行出资人职责的机构同意，不得在其他有限责任公司、股份有限公司或者其他经济组织兼职。"⟩
    "国有独资公司董事、高级管理人员未经履行出资人职责的机构同意，不得在其他公司或其他经济组织兼职。"
    "本条仅列明董事、高级管理人员，不含非董事/高管人员及非经济组织兼职。"
    art175Compliant
    (externalFacts := ["任职身份、是否存在外部公司或经济组织兼职及履行出资人职责机构同意情况。"])

theorem art175_concurrent_office_iff (f : Art175ConcurrentOfficeFacts) :
    (art175Compliant f = .established ↔
      (f.isWhollyStateOwnedDirectorOrOfficer = .negated ∨
       f.holdsConcurrentOfficeInOtherEntity = .negated) ∨
      f.contributorAgencyConsented = .established) ∧
    (art175Compliant f = .negated ↔
      f.isWhollyStateOwnedDirectorOrOfficer = .established ∧
      f.holdsConcurrentOfficeInOtherEntity = .established ∧
      f.contributorAgencyConsented = .negated) := by
  unfold art175Compliant
  constructor
  · rw [(fsImplies_iff _ _).1, fs_and_eq_negated_iff]
  · rw [(fsImplies_iff _ _).2, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 第176条：国有独资公司审计委员会行使监事会职权免设监事会/监事 -/

/-- 第176条国有独资公司审计委员会替代监事会事实输入。 -/
@[legal_model] structure Art176AuditCommitteeReplacementFacts where
  isWhollyStateOwnedCompany : FactStatus
  hasBoardAuditCommitteeOfDirectors : FactStatus
  auditCommitteeExercisesSupervisoryPowers : FactStatus
  deriving DecidableEq, Repr

/-- 第176条可不设监事会或者监事的三态判定。 -/
@[legal_model] def art176NoSupervisoryBoardRequired (f : Art176AuditCommitteeReplacementFacts) :
    FactStatus :=
  FactStatus.all
    [f.isWhollyStateOwnedCompany,
     f.hasBoardAuditCommitteeOfDirectors,
     f.auditCommitteeExercisesSupervisoryPowers]

@[legal_model] def art176Model : LegalModel (Art176AuditCommitteeReplacementFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 176, "1"⟩,
     "国有独资公司在董事会中设置由董事组成的审计委员会行使本法规定的监事会职权的，不设监事会或者监事。"⟩
    "国有独资公司在董事会中设置由董事组成的审计委员会行使法定监事会职权时，不设监事会或监事。"
    "属于2023年修订建立的单层监督架构选项。"
    art176NoSupervisoryBoardRequired
    (externalFacts := ["是否国有独资公司、是否设置由董事组成的审计委员会及其是否行使法定监事会职权。"])

theorem art176_audit_committee_replacement_iff (f : Art176AuditCommitteeReplacementFacts) :
    (art176NoSupervisoryBoardRequired f = .established ↔
      f.isWhollyStateOwnedCompany = .established ∧
      f.hasBoardAuditCommitteeOfDirectors = .established ∧
      f.auditCommitteeExercisesSupervisoryPowers = .established) ∧
    (art176NoSupervisoryBoardRequired f = .negated ↔
      f.isWhollyStateOwnedCompany = .negated ∨
      f.hasBoardAuditCommitteeOfDirectors = .negated ∨
      f.auditCommitteeExercisesSupervisoryPowers = .negated) := by
  unfold art176NoSupervisoryBoardRequired
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-! ## 第177条：国家出资公司内部监督管理、风险控制与合规管理制度 -/

/-- 第177条国家出资公司内控合规制度事实输入。 -/
@[legal_model] structure Art177InternalComplianceFacts where
  isStateInvestedCompany : FactStatus
  hasInternalSupervisionAndRiskControl : FactStatus
  strengthenedInternalComplianceManagement : FactStatus
  deriving DecidableEq, Repr

/-- 第177条合规三态判定。 -/
@[legal_model] def art177Compliant (f : Art177InternalComplianceFacts) : FactStatus :=
  fsImplies f.isStateInvestedCompany
    (f.hasInternalSupervisionAndRiskControl.and f.strengthenedInternalComplianceManagement)

@[legal_model] def art177Model : LegalModel (Art177InternalComplianceFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 177, "1"⟩,
     "国家出资公司应当依法建立健全内部监督管理和风险控制制度，加强内部合规管理。"⟩
    "全部国家出资公司（含国有独资与国有资本控股公司）均负有建立健全内部监督管理与风险控制制度并加强内部合规管理的法定义务。"
    "具体国企合规体系建设标准由国资委等部门规章细化。"
    art177Compliant
    (externalFacts := ["是否国家出资公司以及内控、风控与合规管理制度建设和运行情况。"])

theorem art177_internal_compliance_iff (f : Art177InternalComplianceFacts) :
    (art177Compliant f = .established ↔
      f.isStateInvestedCompany = .negated ∨
      (f.hasInternalSupervisionAndRiskControl = .established ∧
       f.strengthenedInternalComplianceManagement = .established)) ∧
    (art177Compliant f = .negated ↔
      f.isStateInvestedCompany = .established ∧
      (f.hasInternalSupervisionAndRiskControl = .negated ∨
       f.strengthenedInternalComplianceManagement = .negated)) := by
  unfold art177Compliant
  constructor
  · rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff]
  · rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff]

end CnLaw.Semantics.CivilCommercial.CompanyLawPart2.ShareTransferAndStateInvested
