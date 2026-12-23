import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 中华人民共和国渔业法（2025-12-27 修订，2026-05-01 施行）· 捕捞、船检、工程环保与涉外法律责任

官方法源：全国人大常委会 2025-12-27 修订通过、2026-05-01 施行文本
（生态环境部公布版 https://www.mee.gov.cn/ywgz/fgbz/fl/202609/t20260908_1165306.shtml，
与仓库固定镜像 `lexifina/china-law@8cfb75cf` `法律/渔业法` 逐字核对一致）。

## 建模范围与阅读导航
本模块覆盖《渔业法》第六章其余全部13条未覆盖罚则条款（第68—75、77、79—82条），
与既有 `FixedFines/Ecology.lean`（第76条）、`Fisheries/Catch.lean`（第78、84条）及本专题前序模块（第65—67、83、85—86条）
共同实现第六章22条及整部《渔业法》90条100%完整语义建模：
1. **第68条造船指标违法的承建方/委托方程序不对称与零值塌缩**：
   - 第1款（无指标制造改造）：承建方没收船舶材料（情节严重另并处船舶价值2倍以下），委托方直接处船舶价值1倍以下；
   - 第2款（不按指标核定内容制造改造）：承建方享“限期改正、逾期不改方没收并处1倍以下罚款”缓冲期，而**委托方无缓冲期直接处船舶价值50%以下罚款**（用整数交叉乘 `2 * fineFen ≤ vesselValueFen` 精确表达，杜绝浮点误差！）；且船价为0时倍数上限塌缩至0；
2. **第69条无证/越证捕捞与精确公历“暂扣捕捞许可证六个月以下”**：
   - 调用 `CnLaw.Kernel.TimePeriod` 精确验证6个自然月暂扣期（含跨大小月与2月28/29日，拒绝180天硬编码近似）；
   - 精确刻画第1款（0—20万元 vs 20万—200万元，共闭端点20万元）与第2款（0—10万元 vs 10万—100万元，共闭端点10万元）临界端点；
3. **第70—75条**：买卖伪造转让许可证（7行为，1—10万元必处）、他国管辖海域未经批准捕捞及**在他国已受罚可以减轻或免除处罚**（第71条）、**第72条第1款三无船舶严格三合取（`且`）没收边界**与未检合格下水（第72条第2款）、**第73条第1项无主观要件与第2—3项须“明知”的要件不对称**、第74条日志/标识/报港（1—10万元必处）、第75条安全设备/船员/越航区/篡改AIS（0—5万 vs 5万—20万，共闭端点5万元）；
4. **第77、79—82条**：炸毒电鱼（0—20万 vs 20万—200万）与仅携带装置进渔业水域（0—10万裁量）、涉渔水工程三部门双罚与拒不改正升级（5万—100万 vs 100万—200万共闭端点100万元、责任人5万—20万、代为治理）、第80条跨法转致、第81条向开放水域投放外来种（0—5万裁量 + 代履行）、**第82条涉外违法两款没收船舶配置不对称与第3款专属经济区担保释放规则**。

## 术语作用域与建模边界
- 所有金额统一以整数“分”（`Nat`，1元 = 100分）精确建模；自然月期间采用 `CnLaw.TimePeriod.computePeriodEnd` 精确计算。
-/

namespace CnLaw.Semantics.Ecology.Fisheries.FisheriesLiability
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-! ## 第一部分：造船指标违法、无证/越证捕捞与许可证转让（第68—71条） -/

/-- 第68条承建方（制造/改造者）与委托方（委托制造/改造者）角色区分。 -/
@[legal_model, legal_non_action] inductive Art68PartyRole where
  | builderOrModifier
  | entrustingParty
  deriving DecidableEq, Repr

@[legal_model] def art68Parties : LegalModel (List Art68PartyRole) :=
  ⟨{ source := .inEdition ⟨"cn_07_004", "2026-05-01"⟩ (.ordinary 68) "1"
        "制造、改造应当取得而未取得渔业船网工具指标的渔业船舶的，责令停止违法行为，没收违法所得，没收制造、改造的渔业船舶及其设备、部件和材料；情节严重的，并处船舶价值二倍以下的罚款。对委托制造、改造者，处船舶价值一倍以下的罚款。"
     supporting :=
       [⟨.inEdition ⟨"cn_07_004", "2026-05-01"⟩ (.ordinary 68) "2"
          "未按照渔业船网工具指标核定的内容制造、改造渔业船舶的，责令停止违法行为，限期改正，没收违法所得；逾期不改正的，没收制造、改造的渔业船舶及其设备、部件和材料，并处船舶价值一倍以下的罚款。对委托制造、改造者，处船舶价值百分之五十以下的罚款。",
          .relatedProvision, "第68条第2款偏离指标核定内容制造改造的承建方缓冲期与委托方直接罚款。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第68条区分制造改造者与委托制造改造者两类责任主体，且第2款仅对制造改造者设“逾期不改正”前置罚款条件，对委托方直接设船舶价值50%以下罚款。"
     scopeNote := "50%上限以精确整数交叉乘 `2 * fineFen ≤ vesselValueFen` 表达，避免整数除法截断误差。" },
   [.builderOrModifier, .entrustingParty]⟩

@[legal_model] def art68PartyMapping : LegalModel.EnumerationMapping art68Parties where
  entries :=
    [("制造、改造", [.builderOrModifier]),
     ("委托制造、改造者", [.entrustingParty])]

/-- 第68条罚款是否触发及给定金额（分）是否合法（精确无浮点）。
`noQuotaAtAll = true` 为第1款（无指标），`false` 为第2款（未按核定内容）。 -/
@[legal_model] def art68FineCheck (noQuotaAtAll : Bool) (role : Art68PartyRole)
    (seriousOrOverdue : Bool) (vesselValueFen fineFen : Nat) : Bool × Bool :=
  match noQuotaAtAll, role with
  | true, .builderOrModifier =>
    (seriousOrOverdue, decide (0 < fineFen ∧ fineFen ≤ 2 * vesselValueFen))
  | true, .entrustingParty =>
    (true, decide (0 < fineFen ∧ fineFen ≤ vesselValueFen))
  | false, .builderOrModifier =>
    (seriousOrOverdue, decide (0 < fineFen ∧ fineFen ≤ vesselValueFen))
  | false, .entrustingParty =>
    (true, decide (0 < fineFen ∧ 2 * fineFen ≤ vesselValueFen))

@[legal_model] def art68Model :
    LegalModel (Bool → Art68PartyRole → Bool → Nat → Nat → Bool × Bool) :=
  ⟨{ source := art68Parties.reading.source
     supporting := art68Parties.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "首项为是否直接触发罚款（不计逾期与否），次项为正额罚款是否落入船舶价值对应倍数/百分比上限；当船舶价值为0分时，两款四档均无合法正额罚款。"
     scopeNote := "显性揭示第68条第2款承建方有“限期改正”缓冲期而委托方无缓冲期的结构不对称，以及未建成/零估值情形的倍数上限塌缩边界，交由法学复核。"
     assumptions := ["金额统一以整数分计，50%以 `2 * fineFen ≤ vesselValueFen` 精确判定。"] },
   art68FineCheck⟩

/-- 反隐藏不对称、全四档全称判定与零值塌缩定理（第68条）：
1. 全称锁定两款×两主体×严重/逾期布尔值×任意船价与罚款分值的完整触发条件与上下限；
2. 第2款未逾期时承建方不触发罚款而委托方直接触发；50%边界在船价101分时容50分、拒51分；
3. 船舶价值为0分时，两款全部四档对任意正额罚款（含无指标委托方与偏离逾期承建方）均非法。 -/
theorem art68_cure_asymmetry_and_zero_value_collapse :
    (art68Model.expected false .builderOrModifier false 10_000_000 1_000_000).1 = false ∧
    (art68Model.expected false .entrustingParty false 10_000_000 1_000_000).1 = true ∧
    (art68Model.expected false .entrustingParty false 101 50).2 = true ∧
    (art68Model.expected false .entrustingParty false 101 51).2 = false ∧
    (∀ (noQuota : Bool) (role : Art68PartyRole) (ser : Bool) (v f : Nat),
      ((art68Model.expected noQuota role ser v f).1 = true ↔
        role = .entrustingParty ∨ ser = true) ∧
      ((art68Model.expected noQuota role ser v f).2 = true ↔
        match noQuota, role with
        | true, .builderOrModifier => 0 < f ∧ f ≤ 2 * v
        | true, .entrustingParty => 0 < f ∧ f ≤ v
        | false, .builderOrModifier => 0 < f ∧ f ≤ v
        | false, .entrustingParty => 0 < f ∧ 2 * f ≤ v)) ∧
    (∀ (noQuota : Bool) (role : Art68PartyRole) (ser : Bool) (f : Nat),
      0 < f → (art68Model.expected noQuota role ser 0 f).2 = false) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro noQuota role ser v f
    cases noQuota <;> cases role <;> cases ser <;> simp [art68Model, art68FineCheck]
  · intro noQuota role ser f hPos
    cases noQuota <;> cases role <;>
      simp only [art68Model, art68FineCheck, Nat.mul_zero, decide_eq_false_iff_not] <;> omega

/-- 第69条第2款“可以暂扣捕捞许可证六个月以下”的精确公历六个月上限日期（调用 `Kernel.TimePeriod`，拒绝180天近似）。 -/
@[legal_model] def art69MaxSuspensionEndDate (suspendStart : Ymd) : TimeOutcome Ymd :=
  computePeriodEnd suspendStart (.months 6) .excludeStartDay .noRollover (fun _ => .workday)

/-- 第69条两款罚款档次（第1款无证捕捞、第2款违证捕捞，各分普通档与情节严重档）。 -/
@[legal_model, legal_non_action] inductive Art69Tier where
  | unlicensedOrdinary
  | unlicensedSerious
  | breachTermsOrdinary
  | breachTermsSerious
  deriving DecidableEq, Repr

@[legal_model] def art69Tiers : LegalModel (List Art69Tier) :=
  ⟨{ source := art68Parties.reading.source.atPosition (.ordinary 69) "1"
        "未依法取得捕捞许可证擅自进行捕捞的，没收渔获物和违法所得，并处二十万元以下的罚款；情节严重的，并处二十万元以上二百万元以下的罚款，可以没收渔具、船舶。"
     supporting :=
       [⟨art68Parties.reading.source.atPosition (.ordinary 69) "2"
          "违反捕捞许可证关于作业类型、场所、时限、渔具数量和捕捞限额等规定进行捕捞的，没收渔获物和违法所得，并处十万元以下的罚款，可以暂扣捕捞许可证六个月以下；情节严重的，并处十万元以上一百万元以下的罚款，可以没收渔具、吊销捕捞许可证。",
          .relatedProvision, "第69条第2款违证捕捞罚款及六个月以下暂扣许可证。"⟩]
     methods := [.literal]
     conclusion := "第69条设无证普通（正额—20万）、无证严重（20万—200万）、违证普通（正额—10万+暂扣≤6个自然月）与违证严重（10万—100万）四档。"
     scopeNote := "20万元、10万元分别为两款普通档与严重档的共同闭端点。" },
   [.unlicensedOrdinary, .unlicensedSerious, .breachTermsOrdinary, .breachTermsSerious]⟩

@[legal_model] def art69TierMapping : LegalModel.EnumerationMapping art69Tiers where
  entries :=
    [("并处二十万元以下的罚款", [.unlicensedOrdinary]),
     ("并处二十万元以上二百万元以下的罚款", [.unlicensedSerious]),
     ("并处十万元以下的罚款", [.breachTermsOrdinary]),
     ("并处十万元以上一百万元以下的罚款", [.breachTermsSerious])]

@[legal_model] def art69FineAndSuspensionCheck (tier : Art69Tier) (fineFen : Nat)
    (suspendStart suspendEnd : Ymd) : Bool × FactStatus :=
  let fineOk := match tier with
    | .unlicensedOrdinary => decide (0 < fineFen ∧ fineFen ≤ 20_000_000)
    | .unlicensedSerious => decide (20_000_000 ≤ fineFen ∧ fineFen ≤ 200_000_000)
    | .breachTermsOrdinary => decide (0 < fineFen ∧ fineFen ≤ 10_000_000)
    | .breachTermsSerious => decide (10_000_000 ≤ fineFen ∧ fineFen ≤ 100_000_000)
  let suspOk : FactStatus :=
    match tier with
    | .breachTermsOrdinary =>
      match art69MaxSuspensionEndDate suspendStart with
      | .unknown _ => .undetermined
      | .determined maxEnd =>
        if !suspendEnd.valid then .undetermined
        else FactStatus.ofBool (suspendStart.le suspendEnd && suspendEnd.le maxEnd)
    | _ => .established
  (fineOk, suspOk)

@[legal_model] def art69Model : LegalModel (Art69Tier → Nat → Ymd → Ymd → Bool × FactStatus) :=
  ⟨{ source := art69Tiers.reading.source
     supporting := art69Tiers.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "四档罚款均为必处（排除0分）；第2款普通档暂扣许可证期限按精确公历六个月（PeriodSpec.months 6）封顶，不得以180天近似截断或超期。"
     scopeNote := "不替代行政处罚法减轻或不予处罚事由。"
     assumptions := ["金额以整数分计；六个月暂扣期采用 Kernel.TimePeriod 精确公历月计算。"] },
   art69FineAndSuspensionCheck⟩

/-- 第69条临界端点与精确公历六个月（非180天近似）全称定理：
1. 全称锁定四档罚款区间与任意起止日期下第2款普通档暂扣六个月届满日（连接独立 `computePeriodEnd s (.months 6)`、倒序与无效日期分支）；
2. 2026-05-01 起至 2026-11-01 合法（184天）、11-02 超限；2026-06-01 起至 2026-12-01 合法、12-02 超限；无效日期返回 `.undetermined`。 -/
theorem art69_bounds_and_six_calendar_months :
    (art69Model.expected .unlicensedOrdinary 0 ⟨2026, 5, 1⟩ ⟨2026, 5, 1⟩).1 = false ∧
    (art69Model.expected .unlicensedOrdinary 20_000_000 ⟨2026, 5, 1⟩ ⟨2026, 5, 1⟩).1 = true ∧
    (art69Model.expected .unlicensedSerious 20_000_000 ⟨2026, 5, 1⟩ ⟨2026, 5, 1⟩).1 = true ∧
    (art69Model.expected .unlicensedSerious 200_000_001 ⟨2026, 5, 1⟩ ⟨2026, 5, 1⟩).1 = false ∧
    (art69Model.expected .breachTermsOrdinary 10_000_000 ⟨2026, 5, 1⟩ ⟨2026, 11, 1⟩) = (true, .established) ∧
    (art69Model.expected .breachTermsOrdinary 10_000_000 ⟨2026, 5, 1⟩ ⟨2026, 11, 2⟩) = (true, .negated) ∧
    (art69Model.expected .breachTermsOrdinary 10_000_000 ⟨2026, 6, 1⟩ ⟨2026, 12, 1⟩) = (true, .established) ∧
    (art69Model.expected .breachTermsOrdinary 10_000_000 ⟨2026, 6, 1⟩ ⟨2026, 12, 2⟩) = (true, .negated) ∧
    (art69Model.expected .breachTermsOrdinary 10_000_000 ⟨2026, 2, 30⟩ ⟨2026, 12, 1⟩).2 = .undetermined ∧
    (art69Model.expected .breachTermsOrdinary 10_000_000 ⟨2026, 6, 1⟩ ⟨2026, 2, 30⟩).2 = .undetermined ∧
    (art69Model.expected .breachTermsSerious 10_000_000 ⟨2026, 5, 1⟩ ⟨2026, 5, 1⟩).1 = true ∧
    (art69Model.expected .breachTermsSerious 100_000_000 ⟨2026, 5, 1⟩ ⟨2026, 5, 1⟩).1 = true ∧
    (∀ (t : Art69Tier) (f : Nat) (s e : Ymd),
      ((art69Model.expected t f s e).1 = true ↔
        match t with
        | .unlicensedOrdinary => 0 < f ∧ f ≤ 20_000_000
        | .unlicensedSerious => 20_000_000 ≤ f ∧ f ≤ 200_000_000
        | .breachTermsOrdinary => 0 < f ∧ f ≤ 10_000_000
        | .breachTermsSerious => 10_000_000 ≤ f ∧ f ≤ 100_000_000) ∧
      (art69Model.expected t f s e).2 =
        (match t with
         | .breachTermsOrdinary =>
           match computePeriodEnd s (.months 6) .excludeStartDay .noRollover (fun _ => .workday) with
           | .unknown _ => .undetermined
           | .determined maxEnd =>
             if !e.valid then .undetermined
             else FactStatus.ofBool (s.le e && e.le maxEnd)
         | _ => .established)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro t f s e
  cases t <;> simp [art69Model, art69FineAndSuspensionCheck, art69MaxSuspensionEndDate]

/-- 第70条：涂改、伪造、变造、买卖、出租、出借或者以其他形式转让捕捞许可证（7类行为，必处1—10万元）。 -/
@[legal_model, legal_non_action] inductive Art70LicenseAbuse where
  | alter
  | forge
  | counterfeitModify
  | buyOrSell
  | lease
  | lend
  | otherTransfer
  deriving DecidableEq, Repr

@[legal_model] def art70Abuses : LegalModel (List Art70LicenseAbuse) :=
  ⟨{ source := art68Parties.reading.source.atPosition (.ordinary 70) "1"
        "涂改、伪造、变造、买卖、出租、出借或者以其他形式转让捕捞许可证的，没收违法所得，吊销捕捞许可证，并处一万元以上十万元以下的罚款。"
     methods := [.literal]
     conclusion := "第70条明列涂改、伪造、变造、买卖、出租、出借及其他形式转让七类违法行为，均须没收违法所得、吊销许可证并处1万—10万元罚款。"
     scopeNote := "对应第32条第5款禁令。" },
   [.alter, .forge, .counterfeitModify, .buyOrSell, .lease, .lend, .otherTransfer]⟩

@[legal_model] def art70AbuseMapping : LegalModel.EnumerationMapping art70Abuses where
  entries :=
    [("涂改", [.alter]),
     ("伪造", [.forge]),
     ("变造", [.counterfeitModify]),
     ("买卖", [.buyOrSell]),
     ("出租", [.lease]),
     ("出借", [.lend]),
     ("以其他形式转让", [.otherTransfer])]

@[legal_model] def art70Model : LegalModel (Option Art70LicenseAbuse → Nat → FactStatus × Bool) :=
  ⟨{ source := art70Abuses.reading.source
     methods := [.literal]
     conclusion := "实施七类行为之一即触发没收违法所得、吊销许可证及1000000至10000000分必处罚款。"
     scopeNote := "必处罚款排除0分及低于1万元之数额。"
     assumptions := ["金额以整数分（Nat）计。"] },
   fun abuse fineFen =>
     (match abuse with | some _ => .established | none => .negated,
      decide (1_000_000 ≤ fineFen ∧ fineFen ≤ 10_000_000))⟩

theorem art70_fine_band_iff (a : Option Art70LicenseAbuse) (n : Nat) :
    ((art70Model.expected a n).1 = .established ↔ a.isSome = true) ∧
    (art70Model.expected none n).1 = .negated ∧
    ((art70Model.expected a n).2 = true ↔ 1_000_000 ≤ n ∧ n ≤ 10_000_000) := by
  cases a <;> simp [art70Model]

/-- 第71条：未经批准到他国管辖海域捕捞——普通档不罚款（批评教育+没收），情节严重并处200万元以下，且“在他国已经受过处罚的，可以减轻或者免除处罚”。 -/
@[legal_model] structure Art71Outcome where
  confiscateCatchAndProceeds : FactStatus
  fineTriggered : FactStatus
  fineAdmissible : Bool
  foreignPenaltyMitigationOrExemptionAvailable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art71Model :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat → Art71Outcome) :=
  ⟨{ source := art68Parties.reading.source.atPosition (.ordinary 71) "1"
        "违反本法第三十二条第四款规定，未经国务院渔业渔政主管部门批准从事捕捞作业的，予以批评教育，没收渔获物和违法所得；情节严重的，并处二百万元以下的罚款，可以没收渔具。在他国已经受过处罚的，可以减轻或者免除处罚。"
     methods := [.literal]
     conclusion := "普通档仅予批评教育并没收渔获物与违法所得（不处罚款）；情节严重方触发0<n≤200000000分罚款及可选没收渔具；在他国已受过处罚的触发可以减轻或免除处罚裁量权。"
     scopeNote := "不自动免除或替代他国司法/行政追责。"
     assumptions := ["金额以整数分计，情节严重档并处罚款为正额至200000000分。"]
     externalFacts := ["是否违反第32条第4款未经批准作业、是否情节严重、是否在他国已受过处罚。"] },
   fun breach serious penalizedAbroad fineFen =>
     { confiscateCatchAndProceeds := breach
       fineTriggered := breach.and serious
       fineAdmissible := decide (0 < fineFen ∧ fineFen ≤ 200_000_000)
       foreignPenaltyMitigationOrExemptionAvailable := breach.and penalizedAbroad }⟩

theorem art71_foreign_waters_tiers_iff (b s abr : FactStatus) (n : Nat) :
    ((art71Model.expected b s abr n).fineTriggered = .established ↔ b = .established ∧ s = .established) ∧
    ((art71Model.expected b s abr n).foreignPenaltyMitigationOrExemptionAvailable = .established ↔
      b = .established ∧ abr = .established) :=
  ⟨FactStatus.and_eq_established_iff b s, FactStatus.and_eq_established_iff b abr⟩

/-! ## 第二部分：三无船舶严格合取边界、明知要件不对称与船检安全罚则（第72—75条） -/

/-- 第72条：第1款三无船舶严格三合取（`且`）强制没收船舶+2倍船价裁量罚款；第2款未经检验合格下水作业。 -/
@[legal_model] structure Art72Outcome where
  p1MandatoryVesselConfiscation : FactStatus
  p1DiscretionaryFineAdmissible : Bool
  p2CureAndFineTriggered : FactStatus
  p2DiscretionaryFineAdmissible : Bool
  p2OverdueVesselConfiscation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72Model :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Nat → Nat →
      FactStatus → FactStatus → Nat → Art72Outcome) :=
  ⟨{ source := art68Parties.reading.source.atPosition (.ordinary 72) "1"
        "无渔业船舶证书、无船籍港且无船名船号的船舶从事捕捞作业的，没收渔获物、违法所得、渔具和船舶，可以并处船舶价值二倍以下的罚款。"
     supporting :=
       [⟨art68Parties.reading.source.atPosition (.ordinary 72) "2"
          "渔业船舶未经检验合格下水、作业的，责令限期检验，可以处二万元以上二十万元以下的罚款；逾期未检验的，可以没收船舶。",
          .relatedProvision, "第72条第2款未经检验合格下水作业罚则。"⟩]
     methods := [.literal]
     conclusion := "第1款明文以“且”连接无证书、无船籍港、无船名船号三项条件，三者齐备捕捞方触发强制没收船舶与0至2倍船价裁量罚款；第2款对未检下水作业设责令限期检验与裁量罚款（不罚即0分，罚则须在2万—20万元区间），逾期方可没收船舶。"
     scopeNote := "第1款仅缺其中一项或二项（如虽无证书、无船籍港但有船名船号）时不直接触发本款自动没收船舶，须转依第69条或第74条核处。"
     assumptions := ["“可以并处船舶价值二倍以下”含0分；第2款“可以处二万元以上二十万元以下”不罚为0分、拟罚须落入[2000000, 20000000]分。"]
     externalFacts := ["无渔业船舶证书、无船籍港、无船名船号、是否捕捞、是否未检合格下水作业、是否逾期未检验。"] },
   fun noCert noPort noName fishing vesselValFen p1FineFen uninspectedLaunch overdueInspect p2FineFen =>
     let p1Hit := FactStatus.all [noCert, noPort, noName, fishing]
     { p1MandatoryVesselConfiscation := p1Hit
       p1DiscretionaryFineAdmissible := decide (p1FineFen ≤ 2 * vesselValFen)
       p2CureAndFineTriggered := uninspectedLaunch
       p2DiscretionaryFineAdmissible := decide (p2FineFen = 0 ∨ (2_000_000 ≤ p2FineFen ∧ p2FineFen ≤ 20_000_000))
       p2OverdueVesselConfiscation := uninspectedLaunch.and overdueInspect }⟩

/-- 反隐藏三合取全称边界与第2款独立罚则定理（第72条）：
1. 第1款强制没收船舶严格充要等价于无证书、无船籍港、无船名船号与从事捕捞四项齐备（正否两支全称刻画），第1款裁量罚款充要等价于 `f1 ≤ 2 * v`；
2. 第2款限期检验触发恒等于未检下水状态，裁量罚款对任意分值充要等价于不罚（`0`）或落入 `[2_000_000, 20_000_000]` 分闭区间；
3. 第2款逾期可没收船舶独立按未检下水且逾期未检三态约束，与第1款三无强制没收互不混淆。 -/
theorem art72_three_no_strict_conjunction_and_p2_bounds
    (noCert noPort noName fishing : FactStatus) (v f1 : Nat)
    (uninspected overdue : FactStatus) (f2 : Nat) :
    ((art72Model.expected noCert noPort noName fishing v f1 uninspected overdue f2).p1MandatoryVesselConfiscation = .established ↔
      noCert = .established ∧ noPort = .established ∧ noName = .established ∧ fishing = .established) ∧
    ((art72Model.expected noCert noPort noName fishing v f1 uninspected overdue f2).p1MandatoryVesselConfiscation = .negated ↔
      noCert = .negated ∨ noPort = .negated ∨ noName = .negated ∨ fishing = .negated) ∧
    ((art72Model.expected noCert noPort noName fishing v f1 uninspected overdue f2).p1DiscretionaryFineAdmissible = true ↔
      f1 ≤ 2 * v) ∧
    ((art72Model.expected noCert noPort noName fishing v f1 uninspected overdue f2).p2CureAndFineTriggered = uninspected) ∧
    ((art72Model.expected noCert noPort noName fishing v f1 uninspected overdue f2).p2DiscretionaryFineAdmissible = true ↔
      f2 = 0 ∨ (2_000_000 ≤ f2 ∧ f2 ≤ 20_000_000)) ∧
    ((art72Model.expected noCert noPort noName fishing v f1 uninspected overdue f2).p2OverdueVesselConfiscation = .established ↔
      uninspected = .established ∧ overdue = .established) ∧
    ((art72Model.expected noCert noPort noName fishing v f1 uninspected overdue f2).p2OverdueVesselConfiscation = .negated ↔
      uninspected = .negated ∨ overdue = .negated) := by
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [art72Model, FactStatus.all, FactStatus.and_eq_established_iff, and_true]
  · cases noCert <;> cases noPort <;> cases noName <;> cases fishing <;>
      simp [art72Model, FactStatus.all, FactStatus.and]
  · simp [art72Model]
  · simp [art72Model]
  · exact FactStatus.and_eq_established_iff uninspected overdue
  · cases uninspected <;> cases overdue <;> simp [art72Model, FactStatus.and]

/-- 第73条三项事由：第1项制造销售禁用渔具无需“明知”，第2、3项辅助三无船或禁渔违章船均明文要求“明知”。 -/
@[legal_model, legal_non_action] inductive Art73OffenseKind where
  | makeOrSellBannedGear
  | facilitateThreeNoVessel
  | facilitateClosureBreachVessel
  deriving DecidableEq, Repr

@[legal_model] def art73Offenses : LegalModel (List Art73OffenseKind) :=
  ⟨{ source := art68Parties.reading.source.atPosition (.ordinary 73) "1"
        "违反本法规定，有下列情形之一的，没收渔获物、违法所得和渔具，并处一万元以上十万元以下的罚款：\n（一）制造、销售禁用的渔具；\n（二）明知是无渔业船舶证书、无船籍港且无船名船号从事捕捞作业的船舶，仍向其提供供油、供水、供冰等服务，或者代冻、转载、运输、收购、加工、销售其非法捕捞的渔获物；\n（三）明知是违反禁渔区、禁渔期规定的渔业船舶，仍向其提供供油、供水、供冰等服务，或者代冻、转载、运输、收购、加工、销售其非法捕捞的渔获物。"
     methods := [.literal]
     conclusion := "第73条三项共用没收渔获物/违法所得/渔具及1万—10万元必处罚款，但第2、3项均以“明知”为主观构成要件，第1项无主观明知限定。"
     scopeNote := "第2、3项若行为人确实不知情（`knowing = .negated`），不落入第73条罚款。" },
   [.makeOrSellBannedGear, .facilitateThreeNoVessel, .facilitateClosureBreachVessel]⟩

@[legal_model] def art73OffenseMapping : LegalModel.EnumerationMapping art73Offenses where
  entries :=
    [("制造、销售禁用的渔具", [.makeOrSellBannedGear]),
     ("明知是无渔业船舶证书、无船籍港且无船名船号从事捕捞作业的船舶", [.facilitateThreeNoVessel]),
     ("明知是违反禁渔区、禁渔期规定的渔业船舶", [.facilitateClosureBreachVessel])]

@[legal_model] def art73Model :
    LegalModel (Art73OffenseKind → FactStatus → FactStatus → Nat → FactStatus × Bool) :=
  ⟨{ source := art73Offenses.reading.source
     methods := [.literal]
     conclusion := "第1项仅核行为成立；第2、3项须行为成立且“明知”成立方触发1000000至10000000分必处罚款。"
     scopeNote := "“明知”的推定或举证标准须结合行政执法实务核定。"
     assumptions := ["金额以整数分计。"]
     externalFacts := ["对应违法行为事实、第2/3项下行为人是否明知。"] },
   fun kind act knowing fineFen =>
     let trig := match kind with
       | .makeOrSellBannedGear => act
       | .facilitateThreeNoVessel | .facilitateClosureBreachVessel => act.and knowing
     (trig, decide (1_000_000 ≤ fineFen ∧ fineFen ≤ 10_000_000))⟩

theorem art73_scienter_asymmetry_iff (act know : FactStatus) (n : Nat) :
    ((art73Model.expected .makeOrSellBannedGear act know n).1 = .established ↔ act = .established) ∧
    ((art73Model.expected .facilitateThreeNoVessel act know n).1 = .established ↔
      act = .established ∧ know = .established) ∧
    ((art73Model.expected .facilitateClosureBreachVessel act know n).1 = .established ↔
      act = .established ∧ know = .established) :=
  ⟨Iff.rfl, FactStatus.and_eq_established_iff act know, FactStatus.and_eq_established_iff act know⟩

/-- 第74条三项违法情形（作业日志、船舶标识、进出渔港报告调度），责令改正并处1—10万元必处罚款。 -/
@[legal_model, legal_non_action] inductive Art74OffenseKind where
  | logbookBreach
  | vesselMarkingBreach
  | portReportOrDispatchBreach
  deriving DecidableEq, Repr

@[legal_model] def art74Offenses : LegalModel (List Art74OffenseKind) :=
  ⟨{ source := art68Parties.reading.source.atPosition (.ordinary 74) "1"
        "违反本法规定，有下列情形之一的，责令改正，处一万元以上十万元以下的罚款：\n（一）海洋大中型渔业船舶未按照规定如实填写、保存作业日志；\n（二）渔业船舶未按照规定进行标识或者擅自涂改、遮盖、损毁、伪造、变造、冒用、借用标识；\n（三）船舶进出渔港未按照规定报告或者拒不服从调度。"
     methods := [.literal]
     conclusion := "第74条涵盖海洋大中型渔船作业日志、渔船标识及进出渔港报告调度三类违法，统一责令改正并处1万—10万元必处罚款。"
     scopeNote := "小型及内陆渔船不落入第1项“海洋大中型渔业船舶”范围。" },
   [.logbookBreach, .vesselMarkingBreach, .portReportOrDispatchBreach]⟩

@[legal_model] def art74OffenseMapping : LegalModel.EnumerationMapping art74Offenses where
  entries :=
    [("海洋大中型渔业船舶未按照规定如实填写、保存作业日志", [.logbookBreach]),
     ("渔业船舶未按照规定进行标识", [.vesselMarkingBreach]),
     ("船舶进出渔港未按照规定报告或者拒不服从调度", [.portReportOrDispatchBreach])]

@[legal_model] def art74Model : LegalModel ((Art74OffenseKind → FactStatus) → Nat → FactStatus × Bool) :=
  ⟨{ source := art74Offenses.reading.source
     methods := [.literal]
     conclusion := "三项情形择一成立即触发责令改正与1000000至10000000分必处罚款。"
     scopeNote := "不按命中项数自动叠加。"
     assumptions := ["金额以整数分计。"]
     externalFacts := ["三项违规情形各自事实。"] },
   fun g fineFen =>
     (((g .logbookBreach).or (g .vesselMarkingBreach)).or (g .portReportOrDispatchBreach),
      decide (1_000_000 ≤ fineFen ∧ fineFen ≤ 10_000_000))⟩

theorem art74_offense_and_fine_iff (g : Art74OffenseKind → FactStatus) (n : Nat) :
    ((art74Model.expected g n).1 = .established ↔
      g .logbookBreach = .established ∨ g .vesselMarkingBreach = .established ∨
      g .portReportOrDispatchBreach = .established) ∧
    ((art74Model.expected g n).2 = true ↔ 1_000_000 ≤ n ∧ n ≤ 10_000_000) := by
  constructor
  · change ((g .logbookBreach).or (g .vesselMarkingBreach)).or (g .portReportOrDispatchBreach) = .established ↔ _
    cases g .logbookBreach <;> cases g .vesselMarkingBreach <;> cases g .portReportOrDispatchBreach <;> decide
  · simp [art74Model]

/-- 第75条四项航行安全违法情形（安全通信设备、船员配备、超越航区、篡改通信导航数据），两档必处罚款（0—5万 vs 5万—20万，共闭端点5万元）。 -/
@[legal_model, legal_non_action] inductive Art75OffenseKind where
  | safetyEquipmentDeficient
  | insufficientQualifiedCrew
  | exceededCertifiedZone
  | tamperedNavData
  deriving DecidableEq, Repr

@[legal_model] def art75Offenses : LegalModel (List Art75OffenseKind) :=
  ⟨{ source := art68Parties.reading.source.atPosition (.ordinary 75) "1"
        "违反本法规定，有下列情形之一的，责令改正，处五万元以下的罚款；情节严重的，处五万元以上二十万元以下的罚款：\n（一）渔业船舶未按照规定安装安全通信导航、船位监测、消防、救生、污染防治等设施设备，或者相关设施设备未处于良好运行状态；\n（二）未足额配备符合条件的渔业船员；\n（三）渔业船舶超越船舶检验证书核定的航区航行或者作业；\n（四）篡改、隐瞒、销毁渔业船舶安全通信导航信息数据。"
     methods := [.literal]
     conclusion := "第75条四项安全违法共用两档必处罚款：普通档正额至5000000分，情节严重档5000000至20000000分，5000000分（5万元）为共同闭端点。"
     scopeNote := "第3项与既已建模之第35条第2款越航区禁令直接衔接。" },
   [.safetyEquipmentDeficient, .insufficientQualifiedCrew, .exceededCertifiedZone, .tamperedNavData]⟩

@[legal_model] def art75OffenseMapping : LegalModel.EnumerationMapping art75Offenses where
  entries :=
    [("未按照规定安装安全通信导航、船位监测、消防、救生、污染防治等设施设备", [.safetyEquipmentDeficient]),
     ("未足额配备符合条件的渔业船员", [.insufficientQualifiedCrew]),
     ("超越船舶检验证书核定的航区航行或者作业", [.exceededCertifiedZone]),
     ("篡改、隐瞒、销毁渔业船舶安全通信导航信息数据", [.tamperedNavData])]

@[legal_model] def art75Model :
    LegalModel ((Art75OffenseKind → FactStatus) → Bool → Nat → FactStatus × Bool) :=
  ⟨{ source := art75Offenses.reading.source
     methods := [.literal]
     conclusion := "四项择一触发，普通档 `(0, 5000000]` 分，情节严重档 `[5000000, 20000000]` 分。"
     scopeNote := "两档均为必处罚款，不含0分。"
     assumptions := ["金额以整数分计。"]
     externalFacts := ["四项安全违法事实及是否情节严重。"] },
   fun g serious fineFen =>
     ((((g .safetyEquipmentDeficient).or (g .insufficientQualifiedCrew)).or
       (g .exceededCertifiedZone)).or (g .tamperedNavData),
      if serious then decide (5_000_000 ≤ fineFen ∧ fineFen ≤ 20_000_000)
      else decide (0 < fineFen ∧ fineFen ≤ 5_000_000))⟩

theorem art75_shared_endpoint_and_bounds (g : Art75OffenseKind → FactStatus) :
    (art75Model.expected g false 0).2 = false ∧
    (art75Model.expected g false 5_000_000).2 = true ∧
    (art75Model.expected g true 5_000_000).2 = true ∧
    (art75Model.expected g false 5_000_001).2 = false ∧
    (art75Model.expected g true 4_999_999).2 = false ∧
    (art75Model.expected g true 20_000_000).2 = true ∧
    (art75Model.expected g true 20_000_001).2 = false ∧
    (∀ (serious : Bool) (f : Nat),
      ((art75Model.expected g serious f).1 = .established ↔
        g .safetyEquipmentDeficient = .established ∨ g .insufficientQualifiedCrew = .established ∨
        g .exceededCertifiedZone = .established ∨ g .tamperedNavData = .established) ∧
      ((art75Model.expected g serious f).2 = true ↔
        if serious then 5_000_000 ≤ f ∧ f ≤ 20_000_000 else 0 < f ∧ f ≤ 5_000_000)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro serious f
  constructor
  · change (((g .safetyEquipmentDeficient).or (g .insufficientQualifiedCrew)).or
      (g .exceededCertifiedZone)).or (g .tamperedNavData) = .established ↔ _
    cases g .safetyEquipmentDeficient <;> cases g .insufficientQualifiedCrew <;>
      cases g .exceededCertifiedZone <;> cases g .tamperedNavData <;> decide
  · cases serious <;> simp [art75Model]

/-! ## 第三部分：炸毒电鱼、涉渔水工程双罚、开放水域放生与涉外违法（第77、79—82条） -/

/-- 第77条：使用炸鱼/毒鱼/电鱼等破坏性方法（第1款：0—20万 vs 20万—200万+吊销+可选没船）与仅携带装置进入渔业水域（第2款：没收+0—10万裁量）。 -/
@[legal_model, legal_non_action] inductive Art77Tier where
  | useOrdinary
  | useSerious
  | carryDevicesOnly
  deriving DecidableEq, Repr

@[legal_model] def art77Tiers : LegalModel (List Art77Tier) :=
  ⟨{ source := art68Parties.reading.source.atPosition (.ordinary 77) "1"
        "使用炸鱼、毒鱼、电鱼等破坏渔业资源和渔业水域生态环境的方法进行捕捞的，没收装置、器具、有毒物质、渔获物和违法所得，并处二十万元以下的罚款；情节严重的，并处二十万元以上二百万元以下的罚款，吊销捕捞许可证，可以没收船舶。"
     supporting :=
       [⟨art68Parties.reading.source.atPosition (.ordinary 77) "2"
          "携带炸鱼、毒鱼、电鱼等破坏渔业资源和渔业水域生态环境的装置、器具等进入渔业水域的，没收装置、器具等，可以处十万元以下的罚款。",
          .relatedProvision, "第77条第2款携带装置进入渔业水域裁量罚款。"⟩]
     methods := [.literal]
     conclusion := "使用炸毒电鱼方法两档均必处罚款（共闭端点20万元）；仅携带装置器具进入渔业水域须没收装置器具且罚款属裁量（含0分至10万元）。"
     scopeNote := "对应第45条第1款禁令。" },
   [.useOrdinary, .useSerious, .carryDevicesOnly]⟩

@[legal_model] def art77TierMapping : LegalModel.EnumerationMapping art77Tiers where
  entries :=
    [("并处二十万元以下的罚款", [.useOrdinary]),
     ("并处二十万元以上二百万元以下的罚款", [.useSerious]),
     ("可以处十万元以下的罚款", [.carryDevicesOnly])]

@[legal_model] def art77FineAdmissible (tier : Art77Tier) (fineFen : Nat) : Bool :=
  match tier with
  | .useOrdinary => decide (0 < fineFen ∧ fineFen ≤ 20_000_000)
  | .useSerious => decide (20_000_000 ≤ fineFen ∧ fineFen ≤ 200_000_000)
  | .carryDevicesOnly => decide (fineFen ≤ 10_000_000)

@[legal_model] def art77Model : LegalModel (Art77Tier → Nat → Bool) :=
  ⟨{ source := art77Tiers.reading.source
     supporting := art77Tiers.reading.supporting
     methods := [.literal]
     conclusion := "仅第2款携带装置“可以处十万元以下”允许0分；第1款两档均排斥0分且在20000000分（20万元）闭合衔接。"
     scopeNote := "不替代刑法非法捕捞水产品罪追责。"
     assumptions := ["金额以整数分计。"] },
   art77FineAdmissible⟩

theorem art77_zero_and_tier_endpoints :
    art77Model.expected .useOrdinary 0 = false ∧
    art77Model.expected .useOrdinary 20_000_000 = true ∧
    art77Model.expected .useSerious 20_000_000 = true ∧
    art77Model.expected .useSerious 200_000_000 = true ∧
    art77Model.expected .carryDevicesOnly 0 = true ∧
    art77Model.expected .carryDevicesOnly 10_000_000 = true ∧
    art77Model.expected .carryDevicesOnly 10_000_001 = false ∧
    (∀ (t : Art77Tier) (f : Nat),
      art77Model.expected t f = true ↔
        match t with
        | .useOrdinary => 0 < f ∧ f ≤ 20_000_000
        | .useSerious => 20_000_000 ≤ f ∧ f ≤ 200_000_000
        | .carryDevicesOnly => f ≤ 10_000_000) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro t f; cases t <;> simp [art77Model, art77FineAdmissible]

/-- 第79条：重要渔业水域工程未落实保护设施（双罚制：单位5万—100万、直接责任人员5万—20万；拒不改正单位升级100万—200万+报批停产停业；逾期代为治理）。 -/
@[legal_model] structure Art79PenaltyCheck where
  unitFineAdmissible : Bool
  personFineAdmissible : Bool
  canProposeShutdown : Bool
  substituteRemediationAvailable : Bool
  deriving DecidableEq, Repr

@[legal_model] def art79Model :
    LegalModel (Bool → Bool → Nat → Nat → Art79PenaltyCheck) :=
  ⟨{ source := art68Parties.reading.source.atPosition (.ordinary 79) "2"
        "在重要渔业水域开展建闸、筑坝、航道建设、港口建设等工程建设，未按照生态环境影响评价文件要求落实渔业资源保护设施以及其他渔业资源保护措施的，由渔业执法机构、生态环境主管部门和海警机构按照职责分工责令限期改正，处五万元以上一百万元以下的罚款，对直接负责的主管人员和其他直接责任人员处五万元以上二十万元以下的罚款；拒不改正的，处一百万元以上二百万元以下的罚款，并可以报经有批准权的人民政府批准，责令停产停业。"
     supporting :=
       [⟨art68Parties.reading.source.atPosition (.ordinary 79) "1"
          "在重要渔业水域开展建闸、筑坝、航道建设、港口建设等工程建设，未按照要求开展生态环境影响评价，擅自开工建设的，依照有关生态环境保护的法律、法规的规定处理、处罚。",
          .relatedProvision, "第79条第1款未开展环评擅自开工转致环保法。"⟩,
        ⟨art68Parties.reading.source.atPosition (.ordinary 79) "3"
          "违法行为逾期未改正的，渔业执法机构、生态环境主管部门和海警机构可以委托有治理能力的单位代为治理，所需费用由违法者承担。",
          .relatedProvision, "第79条第3款逾期委托第三方代为治理并由违法者担费。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第79条第2款实行单位与责任人员双罚制，单位初罚5万—100万元、拒不改正升级100万—200万元（共同闭端点100万元）并可报批停产停业；责任人员罚5万—20万元；逾期未改正可委托有治理能力单位代为治理。"
     scopeNote := "未开展环评擅自开工依第1款转致生态环境保护法规。"
     assumptions := ["金额以整数分计。"] },
   fun refusedToRectify overdueUnrectified unitFineFen personFineFen =>
     { unitFineAdmissible :=
         if refusedToRectify then decide (100_000_000 ≤ unitFineFen ∧ unitFineFen ≤ 200_000_000)
         else decide (5_000_000 ≤ unitFineFen ∧ unitFineFen ≤ 100_000_000)
       personFineAdmissible := decide (5_000_000 ≤ personFineFen ∧ personFineFen ≤ 20_000_000)
       canProposeShutdown := refusedToRectify
       substituteRemediationAvailable := overdueUnrectified }⟩

theorem art79_dual_fine_and_escalation_endpoints :
    (art79Model.expected false false 5_000_000 5_000_000).unitFineAdmissible = true ∧
    (art79Model.expected false false 100_000_000 20_000_000).unitFineAdmissible = true ∧
    (art79Model.expected true true 100_000_000 5_000_000).unitFineAdmissible = true ∧
    (art79Model.expected false false 100_000_001 5_000_000).unitFineAdmissible = false ∧
    (art79Model.expected true true 99_999_999 5_000_000).unitFineAdmissible = false ∧
    (art79Model.expected true true 200_000_000 20_000_001).personFineAdmissible = false ∧
    (art79Model.expected true true 200_000_000 20_000_000).canProposeShutdown = true ∧
    (∀ (refused overdue : Bool) (uFine pFine : Nat),
      ((art79Model.expected refused overdue uFine pFine).unitFineAdmissible = true ↔
        if refused then 100_000_000 ≤ uFine ∧ uFine ≤ 200_000_000
        else 5_000_000 ≤ uFine ∧ uFine ≤ 100_000_000) ∧
      ((art79Model.expected refused overdue uFine pFine).personFineAdmissible = true ↔
        5_000_000 ≤ pFine ∧ pFine ≤ 20_000_000) ∧
      (art79Model.expected refused overdue uFine pFine).canProposeShutdown = refused ∧
      (art79Model.expected refused overdue uFine pFine).substituteRemediationAvailable = overdue) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro refused overdue uFine pFine
  cases refused <;> simp [art79Model]

/-- 第80条：禁用投入品、保护区新建扩建排污口或造成生态破坏/渔业污染事故的跨法转致。 -/
@[legal_model] def art80CrossLawRedirectModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art68Parties.reading.source.atPosition (.ordinary 80) "1"
        "从事养殖生产、运输、销售等活动中使用国家禁止使用的饵料、饲料、饲料添加剂、药物或者其他有毒有害物质，在水产种质资源保护区内新建、扩建排污口或者造成渔业水域生态环境破坏、渔业污染事故的，依照有关农产品质量安全、食品安全、生态环境保护等法律、行政法规的规定处理、处罚。"
     methods := [.literal]
     conclusion := "使用禁用投入品、在保护区新建扩建排污口或造成渔业生态破坏/污染事故任一成立，即转致农产品质量安全、食品安全或生态环境保护法律法规处罚。"
     scopeNote := "仅核第80条转致触发入口。"
     externalFacts := ["三类违法行为各自事实。"] },
   fun bannedInputs reserveOutfall ecoOrPollutionAccident =>
     (bannedInputs.or reserveOutfall).or ecoOrPollutionAccident⟩

theorem art80_redirect_iff (b o p : FactStatus) :
    art80CrossLawRedirectModel.expected b o p = .established ↔
      b = .established ∨ o = .established ∨ p = .established := by
  change (b.or o).or p = .established ↔ _
  cases b <;> cases o <;> cases p <;> decide

/-- 第81条：向开放水域投放水生外来种、杂交种等不符合生态要求的水生生物（0—5万元裁量罚款 + 逾期代采取补救措施）。 -/
@[legal_model] def art81Model :
    LegalModel (FactStatus → FactStatus → Nat → FactStatus × Bool × FactStatus) :=
  ⟨{ source := art68Parties.reading.source.atPosition (.ordinary 81) "1"
        "向开放水域投放水生外来种、杂交种等不符合生态要求的水生生物的，责令停止投放、限期采取补救措施，没收用于投放的水生生物，对投放者可以并处五万元以下的罚款；逾期未采取补救措施的，由渔业执法机构代为采取补救措施，所需费用由违法者承担。"
     methods := [.literal]
     conclusion := "违法向开放水域投放即触发停止、限期补救、没收水生生物及0—5000000分裁量罚款；逾期未补救触发渔业执法机构代为补救并由违法者担费。"
     scopeNote := "开放水域定义见第87条第5项。"
     assumptions := ["“可以并处五万元以下”含0分与5000000分。"]
     externalFacts := ["是否实施向开放水域投放不符合生态要求水生生物行为、是否逾期未采取补救措施。"] },
   fun released overdueRemediation fineFen =>
     (released, decide (fineFen ≤ 5_000_000), released.and overdueRemediation)⟩

theorem art81_bounds_and_substitute_iff (r ov : FactStatus) :
    (art81Model.expected r ov 0).2.1 = true ∧
    (art81Model.expected r ov 5_000_000).2.1 = true ∧
    (art81Model.expected r ov 5_000_001).2.1 = false ∧
    ((art81Model.expected r ov 0).2.2 = .established ↔ r = .established ∧ ov = .established) :=
  ⟨rfl, rfl, rfl, FactStatus.and_eq_established_iff r ov⟩

/-- 第82条涉外违法两类情形（第1款擅入管辖水域捕捞/调查 vs 第2款条约认定IUU外籍船进港）及第3款专属经济区担保释放。 -/
@[legal_model, legal_non_action] inductive Art82ForeignOffense where
  | unauthorizedWatersEntryOrdinary
  | unauthorizedWatersEntrySerious
  | unauthorizedWatersEntryEspeciallySerious
  | designatedIuuPortEntry
  deriving DecidableEq, Repr

@[legal_model] def art82Offenses : LegalModel (List Art82ForeignOffense) :=
  ⟨{ source := art68Parties.reading.source.atPosition (.ordinary 82) "1"
        "外国人、外国籍渔业船舶违反本法规定，擅自进入中华人民共和国管辖水域从事渔业生产或者渔业资源调查活动的，没收渔获物、违法所得、渔具、渔业资源调查资料和设施设备，责令其离开或者将其驱逐；情节严重的，并处二十万元以上二百万元以下的罚款；情节特别严重的，并没收船舶。"
     supporting :=
       [⟨art68Parties.reading.source.atPosition (.ordinary 82) "2"
          "依照中华人民共和国缔结或者参加的条约、协定的规定，被认定为从事非法捕捞活动的外国籍渔业船舶进入中华人民共和国港口的，没收渔获物、违法所得和渔具，并处二十万元以上二百万元以下的罚款，责令其离开或者将其驱逐。",
          .relatedProvision, "第82条第2款IUU外籍船进港罚则。"⟩,
        ⟨art68Parties.reading.source.atPosition (.ordinary 82) "3"
          "在中华人民共和国专属经济区内违反本法规定，被依法采取强制措施的外国籍渔业船舶及其船员，依照中华人民共和国缔结或者参加的条约、协定提供相应担保的，有关机关可以依法解除或者变更强制措施。",
          .relatedProvision, "第82条第3款专属经济区依条约担保解除或变更强制措施。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1款按普通/严重/特别严重三级递进，仅特别严重档设并没收船舶；第2款对条约认定IUU外籍船进港直接必处20万—200万元罚款及没收渔获物/违法所得/渔具并驱逐，未设没收船舶档次。"
     scopeNote := "第3款体现专属经济区涉外渔船担保迅速释放规则。" },
   [.unauthorizedWatersEntryOrdinary, .unauthorizedWatersEntrySerious,
    .unauthorizedWatersEntryEspeciallySerious, .designatedIuuPortEntry]⟩

@[legal_model] def art82OffenseMapping : LegalModel.EnumerationMapping art82Offenses where
  entries :=
    [("擅自进入中华人民共和国管辖水域从事渔业生产或者渔业资源调查活动", [.unauthorizedWatersEntryOrdinary]),
     ("情节严重的，并处二十万元以上二百万元以下的罚款", [.unauthorizedWatersEntrySerious]),
     ("情节特别严重的，并没收船舶", [.unauthorizedWatersEntryEspeciallySerious]),
     ("被认定为从事非法捕捞活动的外国籍渔业船舶进入中华人民共和国港口", [.designatedIuuPortEntry])]

@[legal_model] structure Art82Outcome where
  fineRequired : Bool
  fineAdmissible : Bool
  confiscateVessel : Bool
  eezBondReleaseEligible : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art82Model :
    LegalModel (Art82ForeignOffense → Nat → FactStatus → FactStatus → Art82Outcome) :=
  ⟨{ source := art82Offenses.reading.source
     supporting := art82Offenses.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "精准刻画涉外四档的罚款触发、20万—200万元区间、没收船舶配置差异，以及专属经济区内依条约提供相应担保可解除或变更强制措施。"
     scopeNote := "第1款普通档无罚款，严重与特别严重及第2款均适用20000000至200000000分必处罚款。"
     assumptions := ["金额以整数分计。"]
     externalFacts := ["案件是否发生在专属经济区且被依法采取强制措施、是否依条约协定提供相应担保。"] },
   fun off fineFen inEezCoerced treatyBondProvided =>
     match off with
     | .unauthorizedWatersEntryOrdinary =>
       ⟨false, decide (fineFen = 0), false, inEezCoerced.and treatyBondProvided⟩
     | .unauthorizedWatersEntrySerious =>
       ⟨true, decide (20_000_000 ≤ fineFen ∧ fineFen ≤ 200_000_000), false, inEezCoerced.and treatyBondProvided⟩
     | .unauthorizedWatersEntryEspeciallySerious =>
       ⟨true, decide (20_000_000 ≤ fineFen ∧ fineFen ≤ 200_000_000), true, inEezCoerced.and treatyBondProvided⟩
     | .designatedIuuPortEntry =>
       ⟨true, decide (20_000_000 ≤ fineFen ∧ fineFen ≤ 200_000_000), false, inEezCoerced.and treatyBondProvided⟩⟩

theorem art82_foreign_vessel_asymmetry_and_eez_bond
    (off : Art82ForeignOffense) (fineFen : Nat) (inEez bond : FactStatus) :
    ((art82Model.expected off fineFen inEez bond).fineRequired =
      match off with
      | .unauthorizedWatersEntryOrdinary => false
      | .unauthorizedWatersEntrySerious => true
      | .unauthorizedWatersEntryEspeciallySerious => true
      | .designatedIuuPortEntry => true) ∧
    ((art82Model.expected off fineFen inEez bond).fineAdmissible = true ↔
      match off with
      | .unauthorizedWatersEntryOrdinary => fineFen = 0
      | .unauthorizedWatersEntrySerious => 20_000_000 ≤ fineFen ∧ fineFen ≤ 200_000_000
      | .unauthorizedWatersEntryEspeciallySerious => 20_000_000 ≤ fineFen ∧ fineFen ≤ 200_000_000
      | .designatedIuuPortEntry => 20_000_000 ≤ fineFen ∧ fineFen ≤ 200_000_000) ∧
    ((art82Model.expected off fineFen inEez bond).confiscateVessel =
      match off with
      | .unauthorizedWatersEntryEspeciallySerious => true
      | _ => false) ∧
    ((art82Model.expected off fineFen inEez bond).eezBondReleaseEligible = .established ↔
      inEez = .established ∧ bond = .established) ∧
    ((art82Model.expected off fineFen inEez bond).eezBondReleaseEligible = .negated ↔
      inEez = .negated ∨ bond = .negated) := by
  cases off <;>
    refine ⟨rfl, by simp [art82Model], rfl, FactStatus.and_eq_established_iff inEez bond,
      by cases inEez <;> cases bond <;> simp [art82Model, FactStatus.and]⟩

end CnLaw.Semantics.Ecology.Fisheries.FisheriesLiability
