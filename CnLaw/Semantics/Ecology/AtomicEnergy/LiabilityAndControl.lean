import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国原子能法》核燃料许可、核安保整改、核进口承诺处罚与放射性物质管制界限
（第23、41、50、52、54–56、61条）

## 法源与版本
- 官方法名：《中华人民共和国原子能法》
- 法源编号：`cn_07_025`（全国人大常委会 2025 年 9 月 12 日通过，中华人民共和国主席令第五十一号，自 2026 年 1 月 15 日起施行）
- 适用版本标识：`"2026-01-15"`（生效日）
- 文本核对说明：官方文本与固定镜像 `lexifina/china-law@8cfb75cf` 在第 41 条第 2 款均作半角逗号，本模块照录原文，其余条文两版逐字一致。

## 阅读导航与已建模条款
1. **核燃料生产经营许可与无证处罚（第 23 条、第 54 条）**：分别判断准入、未经批准经营与处罚。对确认未经批准经营的单位，列出没收与责令停止、违法核燃料市场价值二倍至十倍罚款、责任人员十万至五十万元罚款；显性证成市场价值为零时的倍数罚款归零与低货值时两类罚额倒挂。
2. **核安保两阶段前置责令整改与逾期处罚（第 41 条第 2 款、第 55 条）**：四类对象的持有或营运单位、两阶段程序前置（第一阶段仅责令限期整改，拒不整改或逾期仍不达标才触发百万元至五百万元罚款及暂扣/吊销许可证）与措施动作适配。
3. **核进口承诺义务违反与直接并处罚款（第 50 条第 1 款、第 56 条第 1 款）**：单阶段直接并处二百万元至一千万元罚款及个人罚款，并与第 55 条作程序前置与罚额档次对照。
4. **法定术语界限与跨境禁止例外（第 61 条第 1、9、10 项，第 52 条）**：核材料明列与铀（钍）矿石及其初级制品排除；放射性物品「活度且比活度均高于豁免值」的严格合取门槛；放射性废物「浓度或比活度大于清洁解控水平」的严格析取门槛；放射性废物及被污染物品入境/过境禁止与「法律、行政法规另有规定」的上位法例外边界。

## 共用计算口径与模型边界
- 金额统一以人民币整数「分」（`Nat`）表达（1 万元 = `1_000_000` 分，10 万元 = `10_000_000` 分，50 万元 = `50_000_000` 分，100 万元 = `100_000_000` 分，200 万元 = `200_000_000` 分，500 万元 = `500_000_000` 分，1000 万元 = `1_000_000_000` 分）。
- 放射性活度、比活度与浓度在各自国家规定豁免值或清洁解控水平的同一正整数计量单位下比较，不做浮点近似；具体核素豁免值、清洁解控水平以及核燃料市场价值评估方法须由外部国家标准或评估事实输入。
- 本模块仅建模上述条文的现行静态规则与临界边界，不替代《行政处罚法》从轻/减轻/不予处罚裁量、刑事责任（第 58 条转致）或国防军工领域另行制定办法（第 59 条）。
-/

namespace CnLaw.Semantics.Ecology.AtomicEnergy.LiabilityAndControl

open CnLaw CnLaw.LawSource CnLaw.Interpretation

/-! ## 共用闭区间结构与通用辅助判定 -/

/-- 法定罚款闭区间 `[minFen, maxFen]`（单位：人民币分，含两端点，对应「以上」「以下」）。 -/
@[legal_model] structure FineRange where
  minFen : Nat
  maxFen : Nat
  deriving DecidableEq, Repr

/-- 闭区间包含判定辅助函数；仅执行整数端点比较，不单独设定法定数额。 -/
@[legal_auxiliary "闭区间整数端点包含判定工具，法定数额由各条绑定模型确定"]
def FineRange.contains (r : FineRange) (amountFen : Nat) : Bool :=
  decide (r.minFen ≤ amountFen ∧ amountFen ≤ r.maxFen)

/-- 第 54、55、56 条第 1 款共用的责任人员罚款区间：十万元以上五十万元以下（分）。 -/
@[legal_model] def individualFineRange : FineRange :=
  ⟨10_000_000, 50_000_000⟩

/-! ## 一、核燃料生产经营许可与无证处罚（第 23 条、第 54 条） -/

@[legal_source] def art23Source : SourceText where
  provision := ⟨.registered "cn_07_025", "2026-01-15", 23, "1"⟩
  quotation := "经国家批准的单位方可从事核燃料生产经营活动。"

@[legal_source] def art54Source : SourceText where
  provision := ⟨.registered "cn_07_025", "2026-01-15", 54, "1"⟩
  quotation := "违反本法规定，未经批准，擅自从事核燃料生产经营活动的，由国务院核工业主管部门责令停止生产经营活动，没收核燃料及违法所得，处违法生产经营的核燃料市场价值二倍以上十倍以下的罚款；对负有责任的领导人员和直接责任人员处十万元以上五十万元以下的罚款，并依法给予处分。"

open CnLaw.Organization (FactStatus)

/-- 区分已核定适用、已排除和事实或法律适用未决，避免用空结果表示两种不同判断。 -/
@[legal_auxiliary "通用三态结果容器，不设定法律要件"]
inductive Assessment (α : Type) where
  | applies (value : α)
  | excluded
  | undetermined
  deriving DecidableEq, Repr

/-- 两条共用批准效力认定。仅有形式文件而效力待核时填未决。 -/
@[legal_model] structure NuclearFuelActivityFact where
  isUnit : FactStatus
  hasStateApproval : FactStatus
  engagedInNuclearFuelBusiness : FactStatus
  marketValueFen : Nat
  deriving DecidableEq, Repr

/-- 第 23 条任一要件已否定即可排除；其余事实不足时保留未决。 -/
@[legal_model] def nuclearFuelPermitted (f : NuclearFuelActivityFact) : FactStatus :=
  f.isUnit.and f.hasStateApproval

@[legal_model] def art23Binding : LegalModel (NuclearFuelActivityFact → FactStatus) :=
  ⟨{ source := art23Source
     methods := [.literal]
     conclusion := "从事核燃料生产经营须为经国家批准的单位。"
     scopeNote := "仅判断本条准入要件，不据此推定第54条所称未经批准。"
     externalFacts := ["单位身份、国家批准文件的效力及其覆盖范围。"] },
   nuclearFuelPermitted⟩

/-- 第 54 条法定行政处罚与处分后果。 -/
@[legal_model] structure Art54Sanction where
  /-- 责令停止生产经营活动。 -/
  orderStop : Bool
  /-- 没收核燃料及违法所得。 -/
  confiscateFuelAndGains : Bool
  /-- 倍数罚款区间：市场价值二倍以上十倍以下（含本数）。 -/
  entityFine : FineRange
  /-- 负有责任的领导人员和直接责任人员罚款区间：十万元以上五十万元以下（含本数）。 -/
  individualFine : FineRange
  /-- 依法给予处分。 -/
  disciplinarySanction : Bool
  deriving DecidableEq, Repr

/-- 第 54 条文义条件只核对实际经营与未经批准，不判断处罚。 -/
@[legal_model] def art54LiteralCondition (f : NuclearFuelActivityFact) : FactStatus :=
  f.engagedInNuclearFuelBusiness.and f.hasStateApproval.not

/-- 确认未经营时一律排除。只有确认是单位，才能据批准状态排除或列出全部措施。
非单位或身份未核定时，除确认未经营外均待复核。倍数罚款不设定额兜底。 -/
@[legal_model] def evalArt54 (f : NuclearFuelActivityFact) : Assessment Art54Sanction :=
  match f.engagedInNuclearFuelBusiness, f.isUnit, art54LiteralCondition f with
  | .negated, _, _ | _, .established, .negated => .excluded
  | _, .established, .established =>
    .applies
      { orderStop := true
        confiscateFuelAndGains := true
        entityFine := ⟨2 * f.marketValueFen, 10 * f.marketValueFen⟩
        individualFine := individualFineRange
        disciplinarySanction := true }
  | _, _, _ => .undetermined

@[legal_model] def art54Binding : LegalModel (NuclearFuelActivityFact → Assessment Art54Sanction) :=
  ⟨{ source := art54Source
     methods := [.literal, .systematic]
     conclusion := "单位未经国家批准擅自从事核燃料生产经营活动的，并处责令停止、没收核燃料及违法所得、市场价值二倍至十倍罚款、十万至五十万元个人罚款及处分；条文未设市场价值为零或极低时的定额兜底罚款。"
     scopeNote := "实际经营且未经批准这一文义条件与单位身份无关。确认未经营即排除，已获批准的单位也排除。非单位或身份未核定者只要未排除经营，处罚整体未决，保留形式批准文件效力及倍数罚款适用问题。仅列法定措施和算式，不替代《行政处罚法》量罚裁量或第58条刑事责任转致。"
     supporting := [⟨art23Source, .relatedProvision, "第23条确立单位身份与国家批准两项准入前提。"⟩]
     assumptions := ["“二倍以上十倍以下”“十万元以上五十万元以下”均按闭区间含两端点建模，金额以整数分计。"]
     externalFacts := ["单位身份、实际经营及批准效力的认定。", "违法生产经营核燃料的市场价值核定结果；负有责任的领导人员与直接责任人员认定。"] },
   evalArt54⟩

/-- 第 23 条准入充要条件。 -/
theorem art23_permitted_iff (f : NuclearFuelActivityFact) :
    art23Binding.expected f = .established ↔
      f.isUnit = .established ∧ f.hasStateApproval = .established :=
  FactStatus.and_eq_established_iff _ _

theorem art23_non_unit_excluded (f : NuclearFuelActivityFact) (h : f.isUnit = .negated) :
    art23Binding.expected f = .negated := by
  simp [art23Binding, nuclearFuelPermitted, h, FactStatus.and]

theorem art23_undetermined_iff (f : NuclearFuelActivityFact) :
    art23Binding.expected f = .undetermined ↔
      (f.isUnit = .undetermined ∧ f.hasStateApproval ≠ .negated) ∨
      (f.hasStateApproval = .undetermined ∧ f.isUnit ≠ .negated) := by
  cases f with
  | mk u a _ _ => cases u <;> cases a <;> simp [art23Binding, nuclearFuelPermitted, FactStatus.and]

theorem art54_literal_iff (f : NuclearFuelActivityFact) :
    art54LiteralCondition f = .established ↔
      f.engagedInNuclearFuelBusiness = .established ∧ f.hasStateApproval = .negated := by
  rw [art54LiteralCondition, FactStatus.and_eq_established_iff]
  cases f.hasStateApproval <;> simp [FactStatus.not]

theorem art54_literal_independent_of_unit (f : NuclearFuelActivityFact) (u : FactStatus) :
    art54LiteralCondition { f with isUnit := u } = art54LiteralCondition f := rfl

/-- 全部措施的适用条件，区别于仅判断未经批准经营的文义条件。 -/
theorem art54_triggered_iff (f : NuclearFuelActivityFact) :
    (∃ s, art54Binding.expected f = .applies s) ↔
      f.isUnit = .established ∧ f.engagedInNuclearFuelBusiness = .established ∧
      f.hasStateApproval = .negated := by
  cases hu : f.isUnit <;> cases hb : f.engagedInNuclearFuelBusiness <;> cases ha : f.hasStateApproval <;>
    simp [art54Binding, evalArt54, art54LiteralCondition, hu, hb, ha, FactStatus.and, FactStatus.not]

theorem art54_excluded_iff (f : NuclearFuelActivityFact) :
    art54Binding.expected f = .excluded ↔
      f.engagedInNuclearFuelBusiness = .negated ∨
      (f.isUnit = .established ∧ f.hasStateApproval = .established) := by
  cases hu : f.isUnit <;> cases hb : f.engagedInNuclearFuelBusiness <;> cases ha : f.hasStateApproval <;>
    simp [art54Binding, evalArt54, art54LiteralCondition, hu, hb, ha, FactStatus.and, FactStatus.not]

/-- 非单位实际经营时，无论批准栏如何填写，均不确定处罚或免责。 -/
theorem art54_non_unit_undetermined (f : NuclearFuelActivityFact) (h : f.isUnit = .negated)
    (hb : f.engagedInNuclearFuelBusiness = .established) :
    art54Binding.expected f = .undetermined := by
  simp [art54Binding, evalArt54, hb, h]

theorem art23_non_unit_art54_review (f : NuclearFuelActivityFact) (h : f.isUnit = .negated)
    (hb : f.engagedInNuclearFuelBusiness = .established) :
    art23Binding.expected f = .negated ∧ art54Binding.expected f = .undetermined ∧
      (art54LiteralCondition f = .established ↔ f.hasStateApproval = .negated) := by
  refine ⟨art23_non_unit_excluded f h, art54_non_unit_undetermined f h hb, ?_⟩
  rw [art54_literal_iff, and_iff_right hb]

/-- 身份未核定时，只有确认未经营才能排除。 -/
theorem art54_unit_unresolved (f : NuclearFuelActivityFact) (hu : f.isUnit = .undetermined) :
    art54Binding.expected f = .undetermined ↔ f.engagedInNuclearFuelBusiness ≠ .negated := by
  cases hb : f.engagedInNuclearFuelBusiness <;> simp [art54Binding, evalArt54, hu, hb]

theorem art54_approval_unresolved (f : NuclearFuelActivityFact)
    (hb : f.engagedInNuclearFuelBusiness ≠ .negated) (ha : f.hasStateApproval = .undetermined) :
    art54Binding.expected f = .undetermined := by
  cases hu : f.isUnit <;> cases he : f.engagedInNuclearFuelBusiness <;>
    simp_all [art54Binding, evalArt54, art54LiteralCondition, FactStatus.and, FactStatus.not]

/-- 第 54 条倍数罚款计算区间刻画（含二倍与十倍两端点）。 -/
theorem art54_entity_fine_bounds (f : NuclearFuelActivityFact) (s : Art54Sanction) (amountFen : Nat)
    (hs : art54Binding.expected f = .applies s) :
    s.entityFine.contains amountFen = true ↔
      2 * f.marketValueFen ≤ amountFen ∧ amountFen ≤ 10 * f.marketValueFen := by
  obtain ⟨hu, hb, ha⟩ := (art54_triggered_iff f).mp ⟨s, hs⟩
  simp [art54Binding, evalArt54, art54LiteralCondition, hu, hb, ha, FactStatus.and, FactStatus.not] at hs
  subst hs
  simp [FineRange.contains]

/-- 第 54 条责任人员罚款合法区间刻画：10 万元至 50 万元（分）。 -/
theorem art54_individual_fine_bounds (f : NuclearFuelActivityFact) (s : Art54Sanction) (amountFen : Nat)
    (hs : art54Binding.expected f = .applies s) :
    s.individualFine.contains amountFen = true ↔
      10_000_000 ≤ amountFen ∧ amountFen ≤ 50_000_000 := by
  obtain ⟨hu, hb, ha⟩ := (art54_triggered_iff f).mp ⟨s, hs⟩
  simp [art54Binding, evalArt54, art54LiteralCondition, hu, hb, ha, FactStatus.and, FactStatus.not] at hs
  subst hs
  simp only [FineRange.contains, individualFineRange]
  exact decide_eq_true_iff

/-- 反隐藏冲突证明（1）：第 54 条在核燃料市场价值为 0 时未设定额兜底，
倍数罚款区间坍缩为 `[0, 0]`，而责任人员仍面临 10 万元至 50 万元罚款。 -/
theorem art54_zero_market_value_collapse (f : NuclearFuelActivityFact)
    (hu : f.isUnit = .established) (hBiz : f.engagedInNuclearFuelBusiness = .established)
    (hNoApp : f.hasStateApproval = .negated)
    (hZero : f.marketValueFen = 0) :
    ∃ s, art54Binding.expected f = .applies s ∧
      s.entityFine.minFen = 0 ∧ s.entityFine.maxFen = 0 ∧
      s.individualFine.minFen = 10_000_000 := by
  refine ⟨{ orderStop := true
            confiscateFuelAndGains := true
            entityFine := ⟨0, 0⟩
            individualFine := individualFineRange
            disciplinarySanction := true }, ?_, rfl, rfl, rfl⟩
  simp [art54Binding, evalArt54, art54LiteralCondition, hu, hBiz, hNoApp, hZero, FactStatus.and, FactStatus.not]

/-- 反隐藏冲突证明（2）：当违法核燃料市场价值严格低于 1 万元（`1_000_000` 分）时，
倍数罚款上限（10 倍市场价值）严格低于责任人员法定最低罚款（10 万元）。 -/
theorem art54_entity_max_below_individual_min (f : NuclearFuelActivityFact) (s : Art54Sanction)
    (hs : art54Binding.expected f = .applies s)
    (hLow : f.marketValueFen < 1_000_000) :
    s.entityFine.maxFen < s.individualFine.minFen := by
  obtain ⟨hu, hb, ha⟩ := (art54_triggered_iff f).mp ⟨s, hs⟩
  simp [art54Binding, evalArt54, art54LiteralCondition, hu, hb, ha, FactStatus.and, FactStatus.not] at hs
  subst hs
  simp only [individualFineRange]
  omega

/-- 第 54 条临界点恢复：市场价值恰满 1 万元（`1_000_000` 分）时，
倍数罚款上限恰等于责任人员法定最低罚款（10 万元）。 -/
theorem art54_entity_max_reaches_individual_min_at_ten_thousand (f : NuclearFuelActivityFact)
    (s : Art54Sanction) (hs : art54Binding.expected f = .applies s)
    (hExact : f.marketValueFen = 1_000_000) :
    s.entityFine.maxFen = s.individualFine.minFen := by
  obtain ⟨hu, hb, ha⟩ := (art54_triggered_iff f).mp ⟨s, hs⟩
  simp [art54Binding, evalArt54, art54LiteralCondition, hu, hb, ha, FactStatus.and, FactStatus.not] at hs
  subst hs
  simp [individualFineRange, hExact]

/-! ## 二、核安保两阶段前置责令整改与逾期处罚（第 41 条第 2 款、第 55 条） -/

@[legal_source] def art41p2Source : SourceText where
  provision := ⟨.registered "cn_07_025", "2026-01-15", 41, "2"⟩
  quotation := "核材料、核设施、其他放射性物质及相关设施的持有或者营运单位应当依法开展安全保卫工作,防范相关盗窃、破坏、擅自接触、非法转移或者其他危害安全的行为，防范核恐怖主义行为。"

@[legal_source] def art55Source : SourceText where
  provision := ⟨.registered "cn_07_025", "2026-01-15", 55, "1"⟩
  quotation := "核材料、核设施、其他放射性物质及相关设施的持有或者营运单位未按照有关法律、行政法规要求开展安全保卫工作的，由国务院核工业主管部门会同有关部门责令限期整改；拒不整改或者经限期整改仍不符合要求的，处一百万元以上五百万元以下的罚款，暂扣或者吊销相关许可证，对负有责任的领导人员和直接责任人员处十万元以上五十万元以下的罚款，并依法给予处分。"

/-- 第 41 条第 2 款与第 55 条明列的四类核安保义务对应物项/设施类别。 -/
@[legal_model, legal_non_action] inductive SecuritySubject where
  | nuclearMaterial
  | nuclearFacility
  | otherRadioactiveSubstance
  | relatedFacility
  deriving DecidableEq, Repr

/-- 第 41 条第 2 款明列的四类核安保对象列表。 -/
@[legal_model] def art41p2SecuritySubjects : List SecuritySubject :=
  [.nuclearMaterial, .nuclearFacility, .otherRadioactiveSubstance, .relatedFacility]

@[legal_model] def art41p2SecuritySubjectsBinding : LegalModel (List SecuritySubject) :=
  ⟨{ source := art41p2Source
     methods := [.literal]
     conclusion := "第41条第2款明列核材料、核设施、其他放射性物质及相关设施四类对象的持有或者营运单位负有安全保卫义务。"
     scopeNote := "仅对象类别明列；“其他放射性物质及相关设施”的具体外延须结合相关法律、行政法规核定。"
     supporting := [⟨art55Source, .relatedProvision, "第55条沿用完全相同的四类对象表述设定罚则。"⟩] },
   art41p2SecuritySubjects⟩

@[legal_model] def art41p2SecuritySubjectsMapping :
    LegalModel.EnumerationMapping art41p2SecuritySubjectsBinding :=
  { entries :=
      [("核材料", [.nuclearMaterial]),
       ("核设施", [.nuclearFacility]),
       ("其他放射性物质", [.otherRadioactiveSubstance]),
       ("相关设施", [.relatedFacility])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 41 条第 2 款安保对象完备性定理：四类法定对象均落入第 41 条第 2 款明列清单。 -/
theorem art41p2_security_subjects_complete (s : SecuritySubject) :
    s ∈ art41p2SecuritySubjectsBinding.expected := by
  cases s <;> decide

/-- 一次判断针对同一对象。已查明不属四类填 excluded，分类尚待核实填 undetermined。 -/
@[legal_model] structure SecurityFact where
  subject : Assessment SecuritySubject
  isUnit : FactStatus
  holds : FactStatus
  operates : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def securityDuty (f : SecurityFact) : FactStatus :=
  let listed : FactStatus := match f.subject with
    | .applies s => .ofBool (decide (s ∈ art41p2SecuritySubjects))
    | .excluded => .negated
    | .undetermined => .undetermined
  listed.and (f.isUnit.and (f.holds.or f.operates))

@[legal_model] def art41p2Binding : LegalModel (SecurityFact → FactStatus) :=
  ⟨{ source := art41p2Source
     methods := [.literal]
     conclusion := "四类对象的持有单位或营运单位负有安全保卫义务。"
     scopeNote := "任一必要条件确定不成立即排除，持有与营运有其一即可，其余事实不足时未决。"
     externalFacts := ["对象类别、单位身份及对该对象的持有和营运事实。"] },
   securityDuty⟩

theorem art41p2_duty_iff (f : SecurityFact) :
    art41p2Binding.expected f = .established ↔
      (∃ s ∈ art41p2SecuritySubjects, f.subject = .applies s) ∧ f.isUnit = .established ∧
        (f.holds = .established ∨ f.operates = .established) := by
  have hor : (f.holds.or f.operates = .established) ↔
      (f.holds = .established ∨ f.operates = .established) := by
    cases f.holds <;> cases f.operates <;> decide
  have listed (s : SecuritySubject) : s ∈ art41p2SecuritySubjects :=
    art41p2_security_subjects_complete s
  cases h : f.subject <;>
    simp [art41p2Binding, securityDuty, h, FactStatus.and_eq_established_iff, hor,
      listed, FactStatus.ofBool]

theorem art41p2_duty_excluded (f : SecurityFact)
    (h : f.subject = .excluded ∨ f.isUnit = .negated ∨
      (f.holds = .negated ∧ f.operates = .negated)) :
    art41p2Binding.expected f = .negated := by
  have hn (a : FactStatus) : a.and .negated = .negated := by cases a <;> rfl
  rcases h with h | h | ⟨hh, ho⟩
  · simp [art41p2Binding, securityDuty, h, FactStatus.and]
  · simp [art41p2Binding, securityDuty, h, show ∀ a, FactStatus.negated.and a = .negated from fun _ => rfl, hn]
  · simp [art41p2Binding, securityDuty, hh, ho, FactStatus.or, hn]

/-- 第 55 条两阶段程序中的整改状态。 -/
@[legal_model, legal_non_action] inductive RectificationStatus where
  /-- 已依法开展安全保卫工作（未触发违规）。 -/
  | compliant
  /-- 存在违规且处于责令限期整改阶段（尚未拒不整改，也未发生逾期仍不符合要求）。 -/
  | orderedPending
  /-- 已受责令且限期内整改合格。 -/
  | rectifiedInTime
  /-- 拒不整改（触发第二阶段加重处罚）。 -/
  | refusedRectification
  /-- 经限期整改仍不符合要求（触发第二阶段加重处罚）。 -/
  | failedAfterDeadline
  deriving DecidableEq, Repr

attribute [legal_auxiliary "合规对照状态，非第55条第二阶段处罚触发情形的法条明列词项"]
  RectificationStatus.compliant

attribute [legal_auxiliary "第一阶段责令限期整改未触发罚款的中间状态，用于刻画两阶段程序边界"]
  RectificationStatus.orderedPending

attribute [legal_auxiliary "已受责令且按期整改合格的对照状态，不属于第二阶段明列事由"]
  RectificationStatus.rectifiedInTime

/-- 第 55 条第二阶段触发罚款与吊证的两项明列事由。 -/
@[legal_model] def art55EscalationTriggers : List RectificationStatus :=
  [.refusedRectification, .failedAfterDeadline]

@[legal_model] def art55EscalationTriggersBinding : LegalModel (List RectificationStatus) :=
  ⟨{ source := art55Source
     methods := [.literal]
     conclusion := "第55条明列“拒不整改”与“经限期整改仍不符合要求”两项触发第二阶段罚款与许可证处罚的法定事由。"
     scopeNote := "两项事由为析取关系，任一成立即进入第二阶段处罚。" },
   art55EscalationTriggers⟩

@[legal_model] def art55EscalationTriggersMapping :
    LegalModel.EnumerationMapping art55EscalationTriggersBinding :=
  { entries :=
      [("拒不整改", [.refusedRectification]),
       ("经限期整改仍不符合要求", [.failedAfterDeadline])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 55 条明列的六类监管与处罚措施动作。 -/
@[legal_model, legal_action] inductive SecurityMeasure where
  | orderRectification
  | fineEntity
  | fineIndividual
  | suspendLicense
  | revokeLicense
  | disciplinarySanction
  deriving DecidableEq, Repr

/-- 第 55 条明列的全部监管与处罚措施清单。 -/
@[legal_model] def art55Measures : List SecurityMeasure :=
  [.orderRectification, .fineEntity, .fineIndividual, .suspendLicense, .revokeLicense, .disciplinarySanction]

@[legal_model] def art55MeasuresBinding : LegalModel (List SecurityMeasure) :=
  ⟨{ source := art55Source
     methods := [.literal]
     conclusion := "第55条分两阶段规定责令限期整改、单位罚款、个人罚款、暂扣或吊销相关许可证及依法给予处分六类措施。"
     scopeNote := "仅列明本条法定措施类别；暂扣与吊销为择一适用，具体选择由执法机关裁量。" },
   art55Measures⟩

@[legal_model] def art55MeasuresMapping :
    LegalModel.EnumerationMapping art55MeasuresBinding :=
  { entries :=
      [("责令限期整改", [.orderRectification]),
       ("处一百万元以上五百万元以下的罚款", [.fineEntity]),
       ("处十万元以上五十万元以下的罚款", [.fineIndividual]),
       ("暂扣", [.suspendLicense]),
       ("吊销", [.revokeLicense]),
       ("处分", [.disciplinarySanction])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 55 条措施动作到跨专题抽象动作词汇的本条解释适配。 -/
@[legal_model] def securityMeasureActionAdapter :
    LegalModel (SecurityMeasure → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨art55MeasuresBinding.reading,
   fun
     | .orderRectification => [.takeMeasure, .supervise]
     | .fineEntity | .fineIndividual => [.takeMeasure]
     | .suspendLicense => [.takeMeasure]
     | .revokeLicense => [.revoke]
     | .disciplinarySanction => [.discipline]⟩

/-- 第 55 条两阶段处置结果。 -/
@[legal_model] structure Art55Outcome where
  /-- 记录第一阶段已作出责令，不表示当前需再次责令。 -/
  orderRectification : Bool
  /-- 已按期整改合格。 -/
  rectifiedInTime : Bool
  entityFine : Option FineRange
  licenseMeasureAllowed : Bool
  individualFine : Option FineRange
  disciplinarySanction : Bool
  deriving DecidableEq, Repr

/-- 已合规且未曾违规者无措施。已受责令者保留该记录，按期合格不进入第二阶段。 -/
@[legal_model] def evalArt55 (f : SecurityFact) (status : RectificationStatus) :
    Assessment Art55Outcome :=
  match art41p2Binding.expected f, status with
  | .negated, _ | _, .compliant => .excluded
  | .undetermined, _ => .undetermined
  | .established, .orderedPending | .established, .rectifiedInTime =>
      .applies
        { orderRectification := true
          rectifiedInTime := decide (status = .rectifiedInTime)
          entityFine := none
          licenseMeasureAllowed := false
          individualFine := none
          disciplinarySanction := false }
  | .established, .refusedRectification | .established, .failedAfterDeadline =>
      .applies
        { orderRectification := true
          rectifiedInTime := false
          entityFine := some ⟨100_000_000, 500_000_000⟩
          licenseMeasureAllowed := true
          individualFine := some individualFineRange
          disciplinarySanction := true }

@[legal_model] def art55Binding : LegalModel (SecurityFact → RectificationStatus → Assessment Art55Outcome) :=
  ⟨{ source := art55Source
     methods := [.literal, .systematic]
     conclusion := "第55条采取“责令限期整改前置 + 逾期/拒不整改后处罚”的两阶段结构，第一阶段不得直接并处罚款或暂扣/吊销许可证。"
     scopeNote := "仅刻画第55条程序阶段与法定罚额上下限；责令限期整改具体期限及暂扣/吊销择一裁量须由外部行政决定确定。"
     supporting := [⟨art41p2Source, .relatedProvision, "第41条第2款规定安全保卫法定义务及四类对象的持有或营运单位范围。"⟩]
     assumptions := ["“一百万元以上五百万元以下”“十万元以上五十万元以下”均按闭区间（分）建模。"]
     externalFacts := ["对象分类、单位身份、持有或营运关系；是否已获责令限期整改及整改验收结果。"] },
   evalArt55⟩

/-- 第 55 条第一阶段不并处罚款、许可证处罚或个人罚款。 -/
theorem art55_first_stage_no_fine (f : SecurityFact) (h : art41p2Binding.expected f = .established) :
    art55Binding.expected f .orderedPending = .applies ⟨true, false, none, false, none, false⟩ := by
  simp [art55Binding, evalArt55, h]

theorem art55_rectified_in_time (f : SecurityFact) (h : art41p2Binding.expected f = .established) :
    art55Binding.expected f .rectifiedInTime = .applies ⟨true, true, none, false, none, false⟩ := by
  simp [art55Binding, evalArt55, h]

theorem art55_excluded (f : SecurityFact) (h : art41p2Binding.expected f = .negated)
    (status : RectificationStatus) : art55Binding.expected f status = .excluded := by
  simp [art55Binding, evalArt55, h]

/-- 单位罚款的触发条件。 -/
theorem art55_fine_triggered_iff (f : SecurityFact) (status : RectificationStatus) :
    (∃ s, art55Binding.expected f status = .applies s ∧
      s.entityFine = some ⟨100_000_000, 500_000_000⟩) ↔
      art41p2Binding.expected f = .established ∧
        (status = .refusedRectification ∨ status = .failedAfterDeadline) := by
  cases h : art41p2Binding.expected f <;> cases status <;> simp [art55Binding, evalArt55, h]

/-- 第二阶段的单位罚款与责任人员罚款同时出现。 -/
theorem art55_fines_together (f : SecurityFact) (status : RectificationStatus) (s : Art55Outcome)
    (hs : art55Binding.expected f status = .applies s) :
    s.entityFine = some ⟨100_000_000, 500_000_000⟩ ↔ s.individualFine = some individualFineRange := by
  cases h : art41p2Binding.expected f <;> cases status <;>
    simp [art55Binding, evalArt55, h] at hs <;> subst s <;> decide

/-! ## 三、核进口承诺义务违反与直接并处罚款（第 50 条第 1 款、第 56 条第 1 款） -/

@[legal_source] def art50p1Source : SourceText where
  provision := ⟨.registered "cn_07_025", "2026-01-15", 50, "1"⟩
  quotation := "核进口单位应当严格执行国家关于核进口的法律、行政法规和其他有关规定，履行核进口承诺义务。"

@[legal_source] def art56p1Source : SourceText where
  provision := ⟨.registered "cn_07_025", "2026-01-15", 56, "1"⟩
  quotation := "核进口单位未按照有关规定履行核进口承诺义务的，由国务院核工业主管部门责令改正，处二百万元以上一千万元以下的罚款；对负有责任的领导人员和直接责任人员处十万元以上五十万元以下的罚款，并依法给予处分。"

/-- 第 56 条第 1 款单阶段直接并处后果。 -/
@[legal_model] structure Art56p1Sanction where
  orderCorrection : Bool
  entityFine : FineRange
  individualFine : FineRange
  disciplinarySanction : Bool
  deriving DecidableEq, Repr

/-- 第 56 条第 1 款处罚规则：核进口单位违反核进口承诺义务的，直接责令改正并处罚款，
无第 55 条式的限期整改免罚前置期。 -/
@[legal_model] def evalArt56p1 (isNuclearImporter : Bool) (breachedCommitment : Bool) :
    Option Art56p1Sanction :=
  if isNuclearImporter && breachedCommitment then
    some
      { orderCorrection := true
        entityFine := ⟨200_000_000, 1_000_000_000⟩
        individualFine := individualFineRange
        disciplinarySanction := true }
  else
    none

@[legal_model] def art56p1Binding : LegalModel (Bool → Bool → Option Art56p1Sanction) :=
  ⟨{ source := art56p1Source
     methods := [.literal, .systematic]
     conclusion := "核进口单位未按规定履行核进口承诺义务时，直接责令改正并处二百万元至一千万元单位罚款、十万元至五十万元个人罚款及处分。"
     scopeNote := "仅适用于第56条第1款核进口承诺义务违反；核出口违规适用第56条第2款转致的其他法律、行政法规。"
     supporting := [⟨art50p1Source, .relatedProvision, "第50条第1款确立核进口单位履行核进口承诺义务的法定要求。"⟩]
     assumptions := ["“二百万元以上一千万元以下”“十万元以上五十万元以下”均按闭区间（分）建模。"]
     externalFacts := ["主体是否为核进口单位；是否未按有关规定履行核进口承诺义务。"] },
   evalArt56p1⟩

/-- 第 56 条第 1 款触发的充要条件。 -/
theorem art56p1_triggered_iff (isNuclearImporter breachedCommitment : Bool) :
    (art56p1Binding.expected isNuclearImporter breachedCommitment).isSome ↔
      isNuclearImporter = true ∧ breachedCommitment = true := by
  cases isNuclearImporter <;> cases breachedCommitment <;> simp [art56p1Binding, evalArt56p1]

/-- 第 56 条第 1 款单位罚款合法区间刻画：200 万元至 1000 万元（分）。 -/
theorem art56p1_entity_fine_bounds (isNuclearImporter breachedCommitment : Bool)
    (s : Art56p1Sanction) (amountFen : Nat)
    (hs : art56p1Binding.expected isNuclearImporter breachedCommitment = some s) :
    s.entityFine.contains amountFen = true ↔
      200_000_000 ≤ amountFen ∧ amountFen ≤ 1_000_000_000 := by
  cases isNuclearImporter <;> cases breachedCommitment <;>
    simp [art56p1Binding, evalArt56p1] at hs
  subst hs
  simp [FineRange.contains]

/-- 体系对照定理：第 55 条第一阶段不罚款，第 56 条第 1 款一经违约即并处罚款；
且第 56 条第 1 款单位罚额上下限严格高于第 55 条第二阶段，而个人罚额区间完全一致。 -/
theorem art55_vs_art56p1_structural_contrast (f : SecurityFact)
    (h : art41p2Binding.expected f = .established) :
    art55Binding.expected f .orderedPending = .applies ⟨true, false, none, false, none, false⟩ ∧
    ∃ s55 s56,
      art55Binding.expected f .refusedRectification = .applies s55 ∧
      art56p1Binding.expected true true = some s56 ∧
      s55.entityFine = some ⟨100_000_000, 500_000_000⟩ ∧
      100_000_000 < s56.entityFine.minFen ∧
      500_000_000 < s56.entityFine.maxFen ∧
      s55.individualFine = some s56.individualFine := by
  refine ⟨art55_first_stage_no_fine f h,
    { orderRectification := true
      rectifiedInTime := false
      entityFine := some ⟨100_000_000, 500_000_000⟩
      licenseMeasureAllowed := true
      individualFine := some individualFineRange
      disciplinarySanction := true },
    { orderCorrection := true
      entityFine := ⟨200_000_000, 1_000_000_000⟩
      individualFine := individualFineRange
      disciplinarySanction := true },
    ?_, rfl, rfl, by decide, by decide, rfl⟩
  simp [art55Binding, evalArt55, h]

/-! ## 四、法定术语界限与跨境禁止例外（第 61 条第 1、9、10 项，第 52 条） -/

@[legal_source] def art61p1Source : SourceText where
  provision := ⟨.registered "cn_07_025", "2026-01-15", 61, "1.1"⟩
  quotation := "（一）核材料，是指需要管制的核材料，包括铀-235及含铀-235的材料和制品，铀-233及含铀-233的材料和制品，钚-239及含钚-239的材料和制品，法律、行政法规规定的其他需要管制的核材料，不包括铀（钍）矿石及其初级制品。"

@[legal_source] def art61p9Source : SourceText where
  provision := ⟨.registered "cn_07_025", "2026-01-15", 61, "1.9"⟩
  quotation := "（九）放射性物品，是指放射性物质中放射性活度和比活度均高于国家规定的豁免值的物质。"

@[legal_source] def art61p10Source : SourceText where
  provision := ⟨.registered "cn_07_025", "2026-01-15", 61, "1.10"⟩
  quotation := "（十）放射性废物，是指含有放射性核素或者被放射性核素污染，其浓度或者比活度大于国家确定的清洁解控水平，预期不再使用的废弃物。"

@[legal_source] def art52Source : SourceText where
  provision := ⟨.registered "cn_07_025", "2026-01-15", 52, "1"⟩
  quotation := "禁止将放射性废物和被放射性污染的物品输入中华人民共和国境内或者经中华人民共和国境内转移，法律、行政法规另有规定的除外。"

/-- 第 61 条第 1 项明列的核材料范围与明确排除项（限定于《原子能法》作用域，遵守法律术语相对性）。 -/
@[legal_model, legal_non_action] inductive NuclearMaterialCategory where
  | u235
  | u233
  | pu239
  | otherRegulated
  | uraniumThoriumOreOrPrimary
  deriving DecidableEq, Repr

@[legal_model] def art61p1IncludedCategories : List NuclearMaterialCategory :=
  [.u235, .u233, .pu239, .otherRegulated]

@[legal_model] def art61p1IncludedListBinding : LegalModel (List NuclearMaterialCategory) :=
  ⟨{ source := art61p1Source
     methods := [.literal]
     conclusion := "核材料包括铀-235、铀-233、钚-239及其相关材料制品，以及法律、行政法规规定的其他需要管制的核材料。"
     scopeNote := "仅限本法第61条第1项的正面列举与法定兜底；不含部门规章单方新增情形。" },
   art61p1IncludedCategories⟩

@[legal_model] def art61p1IncludedListMapping :
    LegalModel.EnumerationMapping art61p1IncludedListBinding :=
  { entries :=
      [("铀-235及含铀-235的材料和制品", [.u235]),
       ("铀-233及含铀-233的材料和制品", [.u233]),
       ("钚-239及含钚-239的材料和制品", [.pu239]),
       ("法律、行政法规规定的其他需要管制的核材料", [.otherRegulated])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art61p1ExcludedCategories : List NuclearMaterialCategory :=
  [.uraniumThoriumOreOrPrimary]

@[legal_model] def art61p1ExcludedListBinding : LegalModel (List NuclearMaterialCategory) :=
  ⟨{ source := art61p1Source
     methods := [.literal]
     conclusion := "第61条第1项明文将铀（钍）矿石及其初级制品排除在核材料之外。"
     scopeNote := "排除项优先于含微量铀-235等物理成分特征。" },
   art61p1ExcludedCategories⟩

@[legal_model] def art61p1ExcludedListMapping :
    LegalModel.EnumerationMapping art61p1ExcludedListBinding :=
  { entries := [("铀（钍）矿石及其初级制品", [.uraniumThoriumOreOrPrimary])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 61 条第 1 项核材料认定：即使物理上含铀-235，只要属于铀（钍）矿石及其初级制品，即依法排除。 -/
@[legal_model] def isNuclearMaterial (cat : NuclearMaterialCategory) (isOreOrPrimary : Bool) : Bool :=
  if isOreOrPrimary then
    false
  else
    match cat with
    | .uraniumThoriumOreOrPrimary => false
    | .u235 | .u233 | .pu239 | .otherRegulated => true

@[legal_model] def art61p1Binding : LegalModel (NuclearMaterialCategory → Bool → Bool) :=
  ⟨{ source := art61p1Source
     methods := [.literal]
     conclusion := "核材料认定须同时落入四类管制范围且不属于被明文排除的铀（钍）矿石及其初级制品。"
     scopeNote := "仅限本法定义；不替代核材料管制条例对具体克数、丰度或豁免量的细化规则。"
     externalFacts := ["物质化学与同位素成分以及是否属于矿石或其初级制品的技术鉴定。"] },
   isNuclearMaterial⟩

/-- 第 61 条第 1 项明文排除优先定理：含铀-235 的铀（钍）矿石或其初级制品不构成本法所称核材料。 -/
theorem art61p1_ore_exclusion_overrides (cat : NuclearMaterialCategory) :
    art61p1Binding.expected cat true = false := by
  rfl

/-- 第 61 条第 9 项放射性物品的精确数值输入（活度与比活度均按各自国家规定豁免值的同一整数单位计）。 -/
@[legal_model] structure RadioactiveItemMeasurement where
  isRadioactiveSubstance : Bool
  activity : Nat
  activityExemption : Nat
  specificActivity : Nat
  specificActivityExemption : Nat
  deriving DecidableEq, Repr

/-- 第 61 条第 9 项：放射性物质中放射性活度和比活度「均高于」（严格大于且合取）国家规定豁免值。 -/
@[legal_model] def isRadioactiveItem (m : RadioactiveItemMeasurement) : Bool :=
  m.isRadioactiveSubstance &&
    decide (m.activity > m.activityExemption) &&
    decide (m.specificActivity > m.specificActivityExemption)

@[legal_model] def art61p9Binding : LegalModel (RadioactiveItemMeasurement → Bool) :=
  ⟨{ source := art61p9Source
     methods := [.literal]
     conclusion := "放射性物品要求同时满足（1）属于放射性物质、（2）活度严格大于豁免值、（3）比活度严格大于豁免值。"
     scopeNote := "仅表达“均高于”的严格合取结构；具体豁免数值由国家规定确定。"
     assumptions := ["“高于”解释为严格大于（`>`），恰好等于豁免值不计入放射性物品。"]
     externalFacts := ["实测放射性活度、比活度及适用国家标准给出的对应核素有效豁免值。"] },
   isRadioactiveItem⟩

/-- 第 61 条第 9 项放射性物品认定的充要条件。 -/
theorem art61p9_iff (m : RadioactiveItemMeasurement) :
    art61p9Binding.expected m = true ↔
      m.isRadioactiveSubstance = true ∧
      m.activity > m.activityExemption ∧
      m.specificActivity > m.specificActivityExemption := by
  cases hSub : m.isRadioactiveSubstance <;>
    simp [art61p9Binding, isRadioactiveItem, hSub]

/-- 第 61 条第 9 项临界等值排除：任一项恰好等于豁免值即不构成放射性物品。 -/
theorem art61p9_boundary_equality_excluded (m : RadioactiveItemMeasurement)
    (hEq : m.activity = m.activityExemption ∨ m.specificActivity = m.specificActivityExemption) :
    art61p9Binding.expected m = false := by
  cases hSub : m.isRadioactiveSubstance
  · simp [art61p9Binding, isRadioactiveItem, hSub]
  · rcases hEq with hA | hS
    · simp [art61p9Binding, isRadioactiveItem, hSub, hA]
    · simp [art61p9Binding, isRadioactiveItem, hSub, hS]

/-- 第 61 条第 10 项放射性废物的精确数值与用途输入。 -/
@[legal_model] structure RadioactiveWasteMeasurement where
  containsRadionuclide : Bool
  contaminatedByRadionuclide : Bool
  concentration : Nat
  clearanceConcentration : Nat
  specificActivity : Nat
  clearanceSpecificActivity : Nat
  noLongerExpectedToUse : Bool
  deriving DecidableEq, Repr

/-- 第 61 条第 10 项：含有或被污染 + 浓度或比活度「大于」（严格大于且析取）清洁解控水平 + 预期不再使用。 -/
@[legal_model] def isRadioactiveWaste (m : RadioactiveWasteMeasurement) : Bool :=
  (m.containsRadionuclide || m.contaminatedByRadionuclide) &&
    (decide (m.concentration > m.clearanceConcentration) ||
     decide (m.specificActivity > m.clearanceSpecificActivity)) &&
    m.noLongerExpectedToUse

@[legal_model] def art61p10Binding : LegalModel (RadioactiveWasteMeasurement → Bool) :=
  ⟨{ source := art61p10Source
     methods := [.literal]
     conclusion := "放射性废物要求满足（1）含有放射性核素或被其污染、（2）浓度或比活度至少一项严格大于清洁解控水平、（3）预期不再使用。"
     scopeNote := "仅表达法定逻辑结构；清洁解控水平数值与“预期不再使用”的事实认定须由外部标准及证据提供。"
     assumptions := ["“大于”解释为严格大于（`>`），恰好等于清洁解控水平不计入放射性废物。"]
     externalFacts := ["核素污染检测、浓度与比活度实测值、适用国家标准给出的有效清洁解控水平及后续使用预期。"] },
   isRadioactiveWaste⟩

/-- 第 61 条第 10 项放射性废物认定的充要条件。 -/
theorem art61p10_iff (m : RadioactiveWasteMeasurement) :
    art61p10Binding.expected m = true ↔
      (m.containsRadionuclide = true ∨ m.contaminatedByRadionuclide = true) ∧
      (m.concentration > m.clearanceConcentration ∨ m.specificActivity > m.clearanceSpecificActivity) ∧
      m.noLongerExpectedToUse = true := by
  cases h1 : m.containsRadionuclide <;>
    cases h2 : m.contaminatedByRadionuclide <;>
    cases h3 : m.noLongerExpectedToUse <;>
    simp [art61p10Binding, isRadioactiveWaste, h1, h2, h3]

/-- 第 61 条第 10 项临界等值排除：浓度与比活度均未严格超过清洁解控水平时，不构成放射性废物。 -/
theorem art61p10_boundary_equality_excluded (m : RadioactiveWasteMeasurement)
    (hC : m.concentration ≤ m.clearanceConcentration)
    (hS : m.specificActivity ≤ m.clearanceSpecificActivity) :
    art61p10Binding.expected m = false := by
  have h1 : ¬(m.concentration > m.clearanceConcentration) := by omega
  have h2 : ¬(m.specificActivity > m.clearanceSpecificActivity) := by omega
  cases m.containsRadionuclide <;> cases m.contaminatedByRadionuclide <;>
    cases m.noLongerExpectedToUse <;>
    simp [art61p10Binding, isRadioactiveWaste, h1, h2]

/-- 第 61 条第 9 项与第 10 项结构不对称定理：当第一项指标严格超标而比活度恰好等于限值时，
第 9 项（合取「均高于」）返回 `false`，第 10 项（析取「浓度或者比活度大于」）在满足其余条件时返回 `true`。 -/
theorem art61p9_vs_art61p10_asymmetry (exAct exSpec clConc clSpec : Nat) :
    art61p9Binding.expected
      { isRadioactiveSubstance := true
        activity := exAct + 1
        activityExemption := exAct
        specificActivity := exSpec
        specificActivityExemption := exSpec } = false ∧
    art61p10Binding.expected
      { containsRadionuclide := true
        contaminatedByRadionuclide := false
        concentration := clConc + 1
        clearanceConcentration := clConc
        specificActivity := clSpec
        clearanceSpecificActivity := clSpec
        noLongerExpectedToUse := true } = true := by
  constructor
  · simp [art61p9Binding, isRadioactiveItem]
  · simp [art61p10Binding, isRadioactiveWaste]

/-- 第 52 条禁止的两类跨境流向。 -/
@[legal_model, legal_non_action] inductive CrossBorderMovement where
  | importIntoPRC
  | transitThroughPRC
  deriving DecidableEq, Repr

@[legal_model] def art52Movements : List CrossBorderMovement :=
  [.importIntoPRC, .transitThroughPRC]

@[legal_model] def art52MovementsBinding : LegalModel (List CrossBorderMovement) :=
  ⟨{ source := art52Source
     methods := [.literal]
     conclusion := "第52条同时禁止输入中华人民共和国境内与经中华人民共和国境内转移两类跨境流向。"
     scopeNote := "仅限跨境输入与过境转移流向识别。" },
   art52Movements⟩

@[legal_model] def art52MovementsMapping :
    LegalModel.EnumerationMapping art52MovementsBinding :=
  { entries :=
      [("输入中华人民共和国境内", [.importIntoPRC]),
       ("经中华人民共和国境内转移", [.transitThroughPRC])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 52 条但书例外所允许的规范位阶（法律、行政法规）及对照状态。 -/
@[legal_model, legal_non_action] inductive ExceptionBasis where
  | none
  | law
  | adminRegulation
  | lowerNorm
  deriving DecidableEq, Repr

attribute [legal_auxiliary "无特别规定时的常态，非第52条但书明列的规范位阶"]
  ExceptionBasis.none

attribute [legal_auxiliary "用于检验部门规章或地方性法规等下位规范不得触发第52条但书例外的对照状态"]
  ExceptionBasis.lowerNorm

@[legal_model] def art52ExceptionBases : List ExceptionBasis :=
  [.law, .adminRegulation]

@[legal_model] def art52ExceptionBasesBinding : LegalModel (List ExceptionBasis) :=
  ⟨{ source := art52Source
     methods := [.literal]
     conclusion := "第52条但书仅承认法律或行政法规另有规定的例外。"
     scopeNote := "部门规章、地方性法规及规范性文件不属于本条明列但书位阶。" },
   art52ExceptionBases⟩

@[legal_model] def art52ExceptionBasesMapping :
    LegalModel.EnumerationMapping art52ExceptionBasesBinding :=
  { entries := [("法律", [.law]), ("行政法规", [.adminRegulation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 52 条跨境禁止判定：放射性废物（衔接第 61 条第 10 项）或被放射性污染的物品输入或过境中国境内，
原则上禁止；仅当存在法律或行政法规另有规定时解除禁止。 -/
@[legal_model] def isArt52Prohibited (waste : RadioactiveWasteMeasurement)
    (isContaminatedItem : Bool) (movement : CrossBorderMovement)
    (exception : ExceptionBasis) : Bool :=
  let coveredObject := isRadioactiveWaste waste || isContaminatedItem
  let coveredMovement :=
    match movement with
    | .importIntoPRC | .transitThroughPRC => true
  let exempted :=
    match exception with
    | .law | .adminRegulation => true
    | .none | .lowerNorm => false
  coveredObject && coveredMovement && !exempted

@[legal_model] def art52Binding :
    LegalModel (RadioactiveWasteMeasurement → Bool → CrossBorderMovement → ExceptionBasis → Bool) :=
  ⟨{ source := art52Source
     methods := [.literal, .systematic]
     conclusion := "将放射性废物或被放射性污染的物品输入或经中国境内转移原则禁止，仅法律、行政法规另有规定时除外；本法第七章未对违反本条设专门行政罚则，须依第58条转致其他法律、行政法规。"
     scopeNote := "不替代海关或生态环境部门对“被放射性污染的物品”具体检测标准的认定。"
     supporting := [⟨art61p10Source, .relatedProvision, "第61条第10项界定“放射性废物”的法定构成要件。"⟩]
     externalFacts := ["是否属于被放射性污染的物品；是否存在现行有效法律或行政法规的特别除外规定。"] },
   isArt52Prohibited⟩

/-- 第 52 条跨境禁止充要条件。 -/
theorem art52_prohibited_iff (waste : RadioactiveWasteMeasurement)
    (isContaminatedItem : Bool) (movement : CrossBorderMovement)
    (exception : ExceptionBasis) :
    art52Binding.expected waste isContaminatedItem movement exception = true ↔
      (art61p10Binding.expected waste = true ∨ isContaminatedItem = true) ∧
      (exception = .none ∨ exception = .lowerNorm) := by
  cases movement <;> cases exception <;> cases hW : isRadioactiveWaste waste <;>
    cases isContaminatedItem <;>
    simp [art52Binding, isArt52Prohibited, art61p10Binding, hW]

/-- 第 52 条位阶隔离定理：下位规范（部门规章、地方性法规等）不能解除第 52 条禁止，
而法律或行政法规另有规定时解除禁止。 -/
theorem art52_hierarchy_carveout (waste : RadioactiveWasteMeasurement)
    (movement : CrossBorderMovement) :
    art52Binding.expected waste true movement .lowerNorm = true ∧
    art52Binding.expected waste true movement .law = false ∧
    art52Binding.expected waste true movement .adminRegulation = false := by
  cases movement <;> simp [art52Binding, isArt52Prohibited]

/-! ## 匿名边界与反例回归（不计为独立法定规则） -/

-- 第 23、54 条：非单位即使主张获批也不满足准入条件，形式文件效力未决时不推定未经批准。
example : art23Binding.expected ⟨.negated, .established, .established, 0⟩ = .negated ∧
    art23Binding.expected ⟨.undetermined, .established, .established, 0⟩ = .undetermined ∧
    art54Binding.expected ⟨.negated, .undetermined, .established, 0⟩ = .undetermined ∧
    art54Binding.expected ⟨.established, .established, .established, 50_000_000⟩ = .excluded := by decide

-- 非单位的两种批准记录导致文义条件不同，整体处罚均未决。
example :
    let f : NuclearFuelActivityFact := ⟨.negated, .established, .established, 100_000_000⟩
    let g : NuclearFuelActivityFact := ⟨.negated, .negated, .established, 999_999⟩
    art54LiteralCondition f = .negated ∧ art54Binding.expected f = .undetermined ∧
    art54LiteralCondition g = .established ∧ art54Binding.expected g = .undetermined := by decide

example : art54Binding.expected ⟨.undetermined, .established, .established, 0⟩ = .undetermined ∧
    art54Binding.expected ⟨.undetermined, .negated, .established, 0⟩ = .undetermined ∧
    art54Binding.expected ⟨.undetermined, .undetermined, .negated, 0⟩ = .excluded ∧
    art54Binding.expected ⟨.established, .established, .undetermined, 0⟩ = .excluded := by decide

example : art54Binding.expected ⟨.established, .negated, .established, 999_999⟩ =
    .applies ⟨true, true, ⟨1_999_998, 9_999_990⟩, individualFineRange, true⟩ ∧
    9_999_990 < individualFineRange.minFen := by decide

example :
    (match art54Binding.expected ⟨.established, .negated, .established, 1_000_000⟩ with
    | .applies s => s.entityFine.contains 1_999_999 == false &&
        s.entityFine.contains 2_000_000 == true && s.entityFine.contains 10_000_000 == true &&
        s.entityFine.contains 10_000_001 == false
    | _ => false) = true := by decide

-- 第 41、55 条：对象、身份和角色各自可排除，未核定与已排除有别。
example :
    let f : SecurityFact := ⟨.applies .relatedFacility, .established, .negated, .established⟩
    evalArt55 { f with subject := .excluded } .refusedRectification = .excluded ∧
    evalArt55 { f with isUnit := .negated } .refusedRectification = .excluded ∧
    evalArt55 { f with operates := .negated } .refusedRectification = .excluded ∧
    evalArt55 { f with operates := .undetermined } .refusedRectification = .undetermined ∧
    evalArt55 f .orderedPending = .applies ⟨true, false, none, false, none, false⟩ ∧
    evalArt55 f .rectifiedInTime = .applies ⟨true, true, none, false, none, false⟩ := by decide

-- 单独持有即足够。两端点和各自相邻一分均按实际输出检验。
example :
    (match evalArt55 ⟨.applies .nuclearMaterial, .established, .established, .negated⟩
        .failedAfterDeadline with
    | .applies ⟨true, false, some r, true, some i, true⟩ =>
        r.contains 99_999_999 == false && r.contains 100_000_000 == true &&
        r.contains 100_000_001 == true && r.contains 499_999_999 == true &&
        r.contains 500_000_000 == true && r.contains 500_000_001 == false && i == individualFineRange
    | _ => false) = true := by decide

-- 第 56 条第 1 款：200 万元差 1 分不合法，恰 200 万元与恰 1000 万元合法，1000 万元超 1 分不合法。
example :
    (art56p1Binding.expected true true).map (fun s =>
      !s.entityFine.contains 199_999_999 &&
      s.entityFine.contains 200_000_000 &&
      s.entityFine.contains 1_000_000_000 &&
      !s.entityFine.contains 1_000_000_001) = some true := by
  decide

-- 第 61 条第 1 项：铀-235 制品属核材料，但铀（钍）矿石及其初级制品排除。
example :
    art61p1Binding.expected .u235 false = true ∧
    art61p1Binding.expected .u235 true = false ∧
    art61p1Binding.expected .uraniumThoriumOreOrPrimary false = false := by
  decide

-- 第 61 条第 9 项：活度与比活度均严格大于豁免值才构成放射性物品，任一项等值即排除。
example :
    art61p9Binding.expected
      { isRadioactiveSubstance := true, activity := 101, activityExemption := 100,
        specificActivity := 51, specificActivityExemption := 50 } = true ∧
    art61p9Binding.expected
      { isRadioactiveSubstance := true, activity := 100, activityExemption := 100,
        specificActivity := 51, specificActivityExemption := 50 } = false := by
  decide

-- 第 52 条：放射性废物过境在无上位法例外或仅有下位规范时禁止，行政法规另有规定时放行。
example :
    let w : RadioactiveWasteMeasurement :=
      { containsRadionuclide := true, contaminatedByRadionuclide := false,
        concentration := 11, clearanceConcentration := 10,
        specificActivity := 5, clearanceSpecificActivity := 10,
        noLongerExpectedToUse := true }
    art52Binding.expected w false .transitThroughPRC .none = true ∧
    art52Binding.expected w false .transitThroughPRC .lowerNorm = true ∧
    art52Binding.expected w false .transitThroughPRC .adminRegulation = false := by
  decide

end CnLaw.Semantics.Ecology.AtomicEnergy.LiabilityAndControl
