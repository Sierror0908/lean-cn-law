import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Allocation

/-!
# 中华人民共和国煤炭法：资源回采、安全开采与矿区保护责任

法源：1996 年 8 月 29 日通过，1996 年 12 月 1 日起施行；采用 2016 年 11 月 7 日
第四次修正施行文本（全国目录 `cn_07_010`，《全国人民代表大会常务委员会公报》
2016 年第 6 号第 1025–1029 页；修改决定见民航局转载文本
http://www.caac.gov.cn/XXGK/XXGK/FLFG/201611/t20161117_40678.html）。
生态环境部网页版（https://www.mee.gov.cn/ywgz/fgbz/fl/200802/t20080202_117973.shtml）
第 57–62 条保留了 2016 年删去第 18、19 条前的旧援引条号（+2），本模块逐字采用
全国人大常委会公报标准文本（与仓库固定镜像 `lexifina/china-law@8cfb75cf` 一致）。

## 阅读导航
1. 第 22 条第 1–2 款 × 第 57 条：煤炭资源回采率义务与“责令限期改正 → 逾期停产”两阶段责任。
2. 第 24 条第 1–2 款 × 第 58 条：越界越层开采、擅自开采保安煤柱、可能危及与危及相邻煤矿安全的
   危险方法（含第 24 条第 1 款与第 58 条衔接缺口、违法所得 1 至 5 倍罚款区间及零所得退化边界）。
3. 第 50 条 × 第 60 条：煤矿依法取得土地使用权有效期内的四类禁止行为与“动员拆除 → 责令拆除”
   两阶段处置（含种植、养殖、取土未纳入第 60 条拆除程序的范围边界）。
4. 第 51 条 × 第 61 条：煤矿六类专用设施封闭明列保护、“责令限期改正 → 逾期强制清除并可处
   五万元以下罚款”两阶段处置及独立民事赔偿责任。

## 共用计算口径与模型边界
- 事实状态统一采用 `Organization.FactStatus`（`established` / `negated` / `undetermined`），
  缺证保持未定，不将未知塌缩为否定或肯定。
- 回采率采用 `Allocation.ExactRat`（正分母有理数交叉相乘精确比较），不硬编码部门规章具体数值门槛。
- 金额统一采用整数“分”（`Nat`），杜绝浮点误差。
- 本模块仅建模上述条文的法定构成要件与法律效果，不推定执法管辖机构改革后的具体承继主体、
  行政裁量具体数额、刑事立案标准或其他单行法（如《矿产资源法》《安全生产法》）的并行责任。
- 第 52 条第 1 款与第 62 条既有证明见 `CnLaw.Findings.NationalAudit.Ecological`（PR #1718）
  及 `CnLaw.Semantics.Administrative.FixedFines.Ecology`（PR #1771），本模块不重复建模。
-/

namespace CnLaw.Semantics.CoalLaw
open CnLaw CnLaw.Organization CnLaw.Allocation

/-! ## 一、煤炭资源回采率与逾期停产责任（第 22 条第 1、2 款 × 第 57 条） -/

@[legal_source] def art22p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_010", "2016-11-07", 22, "1"⟩
  quotation := "开采煤炭资源必须符合煤矿开采规程，遵守合理的开采顺序，达到规定的煤炭资源回采率。"

@[legal_source] def art22p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_010", "2016-11-07", 22, "2"⟩
  quotation := "煤炭资源回采率由国务院煤炭管理部门根据不同的资源和开采条件确定。"

@[legal_source] def art57 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_010", "2016-11-07", 57, "1"⟩
  quotation := "违反本法第二十二条的规定，开采煤炭资源未达到国务院煤炭管理部门规定的煤炭资源回采率的，由煤炭管理部门责令限期改正；逾期仍达不到规定的回采率的，责令停止生产。"

/-- 第 57 条两阶段行政处置结果：第一阶段由煤炭管理部门责令限期改正，
第二阶段仅在逾期仍未达标时责令停止生产。 -/
@[legal_model] structure RecoverySanction where
  orderCorrection : FactStatus
  orderStopProduction : FactStatus
  deriving DecidableEq, Repr

/-- 用精确有理数判断实际回采率是否低于规定回采率；任一比率未核定时保留未定。 -/
@[legal_model] def belowPrescribedRate (actual prescribed : Option ExactRat) : FactStatus :=
  match actual, prescribed with
  | some a, some p => FactStatus.ofBool (decide (ExactRat.lt a p))
  | _, _ => .undetermined

/-- 第 57 条两阶段处置判断：
- `miningCoal`：是否从事开采煤炭资源；
- `prescribed`：国务院煤炭管理部门依资源和开采条件确定的适用回采率（`none` 表示尚未核定）；
- `initialActual`：初次核查时的实际回采率；
- `deadlineExpired`：责令限期改正的期限是否已届满；
- `afterDeadlineActual`：期限届满后的实际回采率。
达到（含恰好等于）规定回采率即不触发处置；逾期后已达标的，不触发责令停止生产。 -/
@[legal_model] def evalRecoverySanction
    (miningCoal : FactStatus)
    (prescribed initialActual : Option ExactRat)
    (deadlineExpired : FactStatus)
    (afterDeadlineActual : Option ExactRat) : RecoverySanction :=
  let stage1 := miningCoal.and (belowPrescribedRate initialActual prescribed)
  let stage2 := stage1.and (deadlineExpired.and (belowPrescribedRate afterDeadlineActual prescribed))
  ⟨stage1, stage2⟩

@[legal_model] def recoveryRateModel :
    LegalModel (FactStatus → Option ExactRat → Option ExactRat → FactStatus → Option ExactRat → RecoverySanction) :=
  ⟨{ source := art57
     methods := [.literal, .systematic]
     conclusion := "开采煤炭资源且实际回采率严格低于规定回采率时触发责令限期改正；仅在此基础上逾期仍严格低于规定回采率时触发责令停止生产。"
     scopeNote := "仅建模第 22 条第 1 款三项义务中的回采率要件及第 57 条两阶段处置，不判断开采规程、开采顺序违规或部门规章具体数值分档。"
     supporting :=
       [⟨art22p1, .relatedProvision, "第 22 条第 1 款设定达到规定煤炭资源回采率的法定义务。"⟩,
        ⟨art22p2, .relatedProvision, "第 22 条第 2 款明确回采率由国务院煤炭管理部门依资源和开采条件确定。"⟩]
     assumptions := ["回采率以 ExactRat 正分母有理数交叉相乘精确比较，等值分数（如 3/4 与 75/100）结果一致。"]
     externalFacts := ["从事煤炭开采的事实、适用资源与开采条件对应的规定回采率、初查及逾期后的实测回采率与整改期限届满状态。"] },
   evalRecoverySanction⟩

/-- 第一阶段责令限期改正触发的充要条件：正在开采煤炭资源且初查回采率严格低于规定回采率。 -/
theorem recovery_orderCorrection_iff
    (m : FactStatus) (p a : ExactRat) (d : FactStatus) (a2 : Option ExactRat) :
    (recoveryRateModel.expected m (some p) (some a) d a2).orderCorrection = .established ↔
      m = .established ∧ ExactRat.lt a p := by
  change (evalRecoverySanction m (some p) (some a) d a2).orderCorrection = .established ↔ _
  unfold evalRecoverySanction belowPrescribedRate
  cases m <;> by_cases h : ExactRat.lt a p <;> simp [FactStatus.and, FactStatus.ofBool, h]

/-- 第二阶段责令停止生产触发的充要条件：第一阶段已触发、整改期限届满且届满后实测回采率仍严格低于规定值。 -/
theorem recovery_orderStopProduction_iff
    (m : FactStatus) (p a : ExactRat) (d : FactStatus) (a2 : ExactRat) :
    (recoveryRateModel.expected m (some p) (some a) d (some a2)).orderStopProduction = .established ↔
      m = .established ∧ ExactRat.lt a p ∧ d = .established ∧ ExactRat.lt a2 p := by
  change (evalRecoverySanction m (some p) (some a) d (some a2)).orderStopProduction = .established ↔ _
  unfold evalRecoverySanction belowPrescribedRate
  cases m <;> cases d <;> by_cases h1 : ExactRat.lt a p <;> by_cases h2 : ExactRat.lt a2 p <;>
    simp [FactStatus.and, FactStatus.ofBool, h1, h2]

/-- 临界等价边界：实际回采率与规定回采率数学等价（包括不同分数表示）时，两阶段处置均被否定。 -/
theorem recovery_eqv_compliant
    (m : FactStatus) (p a : ExactRat) (heqv : ExactRat.eqv a p)
    (d : FactStatus) (a2 : Option ExactRat) :
    (recoveryRateModel.expected m (some p) (some a) d a2).orderCorrection = .negated ∧
    (recoveryRateModel.expected m (some p) (some a) d a2).orderStopProduction = .negated := by
  have hnotlt : ¬ ExactRat.lt a p := by
    unfold ExactRat.lt
    unfold ExactRat.eqv at heqv
    omega
  change (evalRecoverySanction m (some p) (some a) d a2).orderCorrection = .negated ∧
    (evalRecoverySanction m (some p) (some a) d a2).orderStopProduction = .negated
  unfold evalRecoverySanction belowPrescribedRate
  cases m <;> simp [FactStatus.and, FactStatus.ofBool, hnotlt]

/-- 限期内整改达标边界：初查不达标但期限届满时已达到规定回采率，仍触发第一阶段责令改正，但不触发责令停产。 -/
theorem recovery_corrected_in_time_no_stop
    (p a a2 : ExactRat) (h1 : ExactRat.lt a p) (h2 : ExactRat.le p a2) :
    (recoveryRateModel.expected .established (some p) (some a) .established (some a2)).orderCorrection = .established ∧
    (recoveryRateModel.expected .established (some p) (some a) .established (some a2)).orderStopProduction = .negated := by
  have hnotlt2 : ¬ ExactRat.lt a2 p := by
    unfold ExactRat.lt
    unfold ExactRat.le at h2
    omega
  change (evalRecoverySanction .established (some p) (some a) .established (some a2)).orderCorrection = .established ∧
    (evalRecoverySanction .established (some p) (some a) .established (some a2)).orderStopProduction = .negated
  unfold evalRecoverySanction belowPrescribedRate
  simp [FactStatus.and, FactStatus.ofBool, h1, hnotlt2]

/-- 规定回采率未核定时，不推定违规亦不推定合规，保持未定。 -/
theorem recovery_unknown_prescribed_undetermined
    (a : Option ExactRat) (d : FactStatus) (a2 : Option ExactRat) :
    (recoveryRateModel.expected .established none a d a2).orderCorrection = .undetermined := by
  change (evalRecoverySanction .established none a d a2).orderCorrection = .undetermined
  unfold evalRecoverySanction belowPrescribedRate
  cases a <;> rfl

-- 回归：75% 基准（3/4 与 75/100 等价）、74.9% 不达标及逾期是否整改达标。
example :
    let r75 : ExactRat := ⟨75, 100, by decide⟩
    let r34 : ExactRat := ⟨3, 4, by decide⟩
    let r749 : ExactRat := ⟨749, 1000, by decide⟩
    (evalRecoverySanction .established (some r75) (some r34) .established (some r749)) =
      ⟨.negated, .negated⟩ ∧
    (evalRecoverySanction .established (some r75) (some r749) .negated (some r749)) =
      ⟨.established, .negated⟩ ∧
    (evalRecoverySanction .established (some r75) (some r749) .established (some r34)) =
      ⟨.established, .negated⟩ ∧
    (evalRecoverySanction .established (some r75) (some r749) .established (some r749)) =
      ⟨.established, .established⟩ := by decide

/-! ## 二、越界越层、保安煤柱与危险采矿作业责任（第 24 条第 1、2 款 × 第 58 条） -/

@[legal_source] def art24p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_010", "2016-11-07", 24, "1"⟩
  quotation := "煤炭生产应当依法在批准的开采范围内进行，不得超越批准的开采范围越界、越层开采。"

@[legal_source] def art24p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_010", "2016-11-07", 24, "2"⟩
  quotation := "采矿作业不得擅自开采保安煤柱，不得采用可能危及相邻煤矿生产安全的决水、爆破、贯通巷道等危险方法。"

@[legal_source] def art58 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_010", "2016-11-07", 58, "1"⟩
  quotation := "违反本法第二十四条的规定，擅自开采保安煤柱或者采用危及相邻煤矿生产安全的危险方法进行采矿作业的，由劳动行政主管部门会同煤炭管理部门责令停止作业；由煤炭管理部门没收违法所得，并处违法所得一倍以上五倍以下的罚款；构成犯罪的，由司法机关依法追究刑事责任；造成损失的，依法承担赔偿责任。"

/-- 第 24 条第 2 款明列的三类危险采矿方法及“等”字开放兜底项。
采用任何方法是否触发禁令，仍须另行核定是否（可能）危及相邻煤矿生产安全。 -/
@[legal_model, legal_non_action] inductive DangerousMethod where
  | flooding
  | blasting
  | breakthroughTunnel
  | other
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第 24 条第 2 款‘等’字开放列举中未明列的危险方法，须另行核定是否可能危及相邻煤矿生产安全"]
  DangerousMethod.other

@[legal_model] def listedDangerousMethods : LegalModel (List DangerousMethod) :=
  ⟨{ source := art24p2
     methods := [.literal]
     conclusion := "第 24 条第 2 款明列决水、爆破、贯通巷道三类危险方法示例，后附‘等’字开放兜底。"
     scopeNote := "仅识别明列示例；采用上述方法须结合‘可能危及相邻煤矿生产安全’要件判断是否违法。" },
   [.flooding, .blasting, .breakthroughTunnel]⟩

@[legal_model] def listedDangerousMethodsMapping :
    LegalModel.EnumerationMapping listedDangerousMethods :=
  { entries := [("决水", [.flooding]), ("爆破", [.blasting]), ("贯通巷道", [.breakthroughTunnel])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 24 条两款所涉采矿作业事实输入。
- `crossBoundary` / `crossSeam`：第 24 条第 1 款超越批准开采范围的越界、越层开采；
- `unauthorizedPillar`：第 24 条第 2 款擅自开采保安煤柱；
- `usedDangerousMethod`：是否采用危险方法；`method` 仅记录类别，`none` 表示无分类信息，不推翻已有认定；
- `mayEndangerAdjacent` / `endangersAdjacent`：分别外部核定第 24 条第 2 款的“可能危及”与第 58 条的“危及”。 -/
@[legal_model] structure MiningOperationFacts where
  crossBoundary : FactStatus
  crossSeam : FactStatus
  unauthorizedPillar : FactStatus
  usedDangerousMethod : FactStatus
  method : Option DangerousMethod
  mayEndangerAdjacent : FactStatus
  endangersAdjacent : FactStatus
  deriving DecidableEq, Repr

/-- 第 24 条第 1 款禁止的越界或越层开采。 -/
@[legal_model] def art24p1Violated (f : MiningOperationFacts) : FactStatus :=
  f.crossBoundary.or f.crossSeam

/-- 第 24 条第 2 款禁止擅自开采保安煤柱或采用可能危及相邻煤矿生产安全的危险方法。
方法列举开放，分类缺失不额外阻断认定。采用行为或可能危险任一已否定即排除方法分支。 -/
@[legal_model] def art24p2Violated (f : MiningOperationFacts) : FactStatus :=
  f.unauthorizedPillar.or (f.usedDangerousMethod.and f.mayEndangerAdjacent)

/-- 第 58 条区分读法：方法分支独立核定“危及”，不从“可能危及”推定。 -/
@[legal_model] def art58Trigger (f : MiningOperationFacts) : FactStatus :=
  f.unauthorizedPillar.or (f.usedDangerousMethod.and f.endangersAdjacent)

/-- 第 24 条整体禁止性规范（第 1 款或第 2 款任一成立即触及）。 -/
@[legal_model] def art24Prohibited (f : MiningOperationFacts) : FactStatus :=
  (art24p1Violated f).or (art24p2Violated f)

@[legal_model] def art24Model : LegalModel (MiningOperationFacts → FactStatus) :=
  ⟨{ source := art24p1
     methods := [.literal, .systematic]
     conclusion := "越界开采、越层开采、擅自开采保安煤柱或采用可能危及相邻煤矿安全的危险方法，任一成立即违反第 24 条。"
     scopeNote := "第 24 条第 1 款与第 2 款分列不同禁止行为，不将第 24 条违反自动等同于第 58 条行政处罚触发。"
     supporting := [⟨art24p2, .relatedProvision, "第 24 条第 2 款禁止擅自开采保安煤柱及可能危及相邻煤矿安全的危险方法。"⟩]
     externalFacts := ["批准开采范围边界、是否擅自开采保安煤柱、是否采用危险方法及其是否可能危及相邻煤矿生产安全。"] },
   art24Prohibited⟩

/-- 第 58 条法律责任分项触发状态（区分双机关分工与民刑并列责任）：
- `stopOperations`：劳动行政主管部门会同煤炭管理部门责令停止作业；
- `confiscateAndFine`：煤炭管理部门没收违法所得，并处违法所得 1 倍以上 5 倍以下罚款；
- `criminalReferral`：构成犯罪的，由司法机关依法追究刑事责任；
- `civilCompensation`：造成损失的，依法承担赔偿责任。 -/
@[legal_model] structure Art58Liability where
  stopOperations : FactStatus
  confiscateAndFine : FactStatus
  criminalReferral : FactStatus
  civilCompensation : FactStatus
  deriving DecidableEq, Repr

/-- 忠实按第 58 条原文构造触发条件：仅针对擅自开采保安煤柱或采用危及相邻煤矿生产安全的危险方法，
未将第 24 条第 1 款的单纯越界、越层开采纳入本条行政责任构成要件。 -/
@[legal_model] def evalArt58Liability
    (f : MiningOperationFacts)
    (constitutesCrime causedLoss : FactStatus) : Art58Liability :=
  let trigger := art58Trigger f
  ⟨trigger, trigger, trigger.and constitutesCrime, trigger.and causedLoss⟩

@[legal_model] def art58LiabilityModel :
    LegalModel (MiningOperationFacts → FactStatus → FactStatus → Art58Liability) :=
  ⟨{ source := art58
     methods := [.literal, .systematic]
     conclusion := "第 58 条虽以‘违反本法第二十四条的规定’起首，但其明文处罚要件限于擅自开采保安煤柱与危及相邻煤矿安全的危险方法；单纯越界、越层开采不直接落入本条字面触发条件。"
     scopeNote := "不替代《矿产资源法》等单行法对越界开采的独立责任；机构改革后‘劳动行政主管部门’职权承继另核。"
     supporting :=
       [⟨art24p1, .relatedProvision, "第 24 条第 1 款禁止越界、越层开采。"⟩,
        ⟨art24p2, .relatedProvision, "第 24 条第 2 款使用‘可能危及’，此处按区分读法另核‘危及’。"⟩]
     externalFacts := ["是否擅自开采保安煤柱、是否采用危险方法、是否危及相邻煤矿生产安全、是否构成犯罪、是否造成损失。"] },
   evalArt58Liability⟩

/-- 第 58 条“违法所得一倍以上五倍以下的罚款”闭区间验算（金额单位：整数分）。
两端均含（中国立法用语“以上”“以下”均含本数）。 -/
@[legal_model] def art58FineWithin (proceedsFen fineFen : Nat) : Bool :=
  decide (proceedsFen ≤ fineFen ∧ fineFen ≤ 5 * proceedsFen)

@[legal_model] def art58FineModel : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := art58
     methods := [.literal]
     conclusion := "违法所得 1 倍至 5 倍罚款区间两端均含；当违法所得为 0 分时，字面区间退化为仅含 0 分。"
     scopeNote := "仅在已触发第 58 条处罚时验算罚款数额；零违法所得时的执法处理留待法学复核。"
     assumptions := ["违法所得与拟罚款均以整数分计量。"]
     externalFacts := ["经核定的违法所得金额与拟处行政罚款金额。"] },
   art58FineWithin⟩

/-- 反隐藏冲突定理（第 24 条第 1 款 × 第 58 条）：单纯越界或越层开采（未擅自开采保安煤柱且未采用
危及相邻煤矿安全的危险方法）明确违反第 24 条第 1 款，但第 58 条字面责任均不触发。 -/
theorem art24p1_art58_obligation_sanction_gap
    (f : MiningOperationFacts)
    (hp1 : f.crossBoundary = .established ∨ f.crossSeam = .established)
    (hpillar : f.unauthorizedPillar = .negated)
    (hmethod : f.usedDangerousMethod = .negated)
    (c l : FactStatus) :
    art24Model.expected f = .established ∧
    (art58LiabilityModel.expected f c l).stopOperations = .negated ∧
    (art58LiabilityModel.expected f c l).confiscateAndFine = .negated := by
  change art24Prohibited f = _ ∧ (evalArt58Liability f c l).stopOperations = _ ∧
    (evalArt58Liability f c l).confiscateAndFine = _
  unfold art24Prohibited evalArt58Liability art24p1Violated art58Trigger
  rw [hpillar, hmethod]
  rcases hp1 with h | h
  · rw [h]; exact ⟨rfl, rfl, rfl⟩
  · rw [h]; cases f.crossBoundary <;> exact ⟨rfl, rfl, rfl⟩

/-- 第 58 条触发的充要条件对所有分类成立，包括方法类别未记录的情形。 -/
theorem art58_stopOperations_iff (f : MiningOperationFacts) (c l : FactStatus) :
    (art58LiabilityModel.expected f c l).stopOperations = .established ↔
      f.unauthorizedPillar = .established ∨
      (f.usedDangerousMethod = .established ∧ f.endangersAdjacent = .established) := by
  change art58Trigger f = .established ↔ _
  unfold art58Trigger
  cases f.unauthorizedPillar <;> cases f.usedDangerousMethod <;> cases f.endangersAdjacent <;>
    decide

/-- 第 58 条 1–5 倍罚款区间全称刻画与边界端点（含 1 倍、5 倍，排斥 1 倍减 1 分与 5 倍加 1 分）。 -/
theorem art58Fine_iff_and_endpoints (proceeds fine : Nat) :
    (art58FineModel.expected proceeds fine = true ↔ proceeds ≤ fine ∧ fine ≤ 5 * proceeds) ∧
    art58FineModel.expected proceeds proceeds = true ∧
    art58FineModel.expected proceeds (5 * proceeds) = true ∧
    art58FineModel.expected proceeds (5 * proceeds + 1) = false ∧
    (0 < proceeds → art58FineModel.expected proceeds (proceeds - 1) = false) := by
  change (art58FineWithin proceeds fine = true ↔ proceeds ≤ fine ∧ fine ≤ 5 * proceeds) ∧
    art58FineWithin proceeds proceeds = true ∧
    art58FineWithin proceeds (5 * proceeds) = true ∧
    art58FineWithin proceeds (5 * proceeds + 1) = false ∧
    (0 < proceeds → art58FineWithin proceeds (proceeds - 1) = false)
  unfold art58FineWithin
  refine ⟨decide_eq_true_iff, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega

/-- 反隐藏冲突定理（第 58 条零违法所得退化边界）：当违法所得为 0 分时，字面 1–5 倍罚款区间
仅允许 0 分，任何正数罚款（哪怕 1 分）均落于区间之外。 -/
theorem art58Fine_zero_proceeds_collapse (fine : Nat) :
    (art58FineModel.expected 0 fine = true ↔ fine = 0) ∧
    (0 < fine → art58FineModel.expected 0 fine = false) := by
  change (art58FineWithin 0 fine = true ↔ fine = 0) ∧ (0 < fine → art58FineWithin 0 fine = false)
  unfold art58FineWithin
  constructor
  · simp
  · intro hpos; simp; omega

-- 回归：越界开采缺口、保安煤柱/爆破触发及 1–5 倍与零所得边界。
example :
    let crossOnly : MiningOperationFacts :=
      ⟨.established, .negated, .negated, .negated, none, .negated, .negated⟩
    let blastingDanger : MiningOperationFacts :=
      ⟨.negated, .negated, .negated, .established, some .blasting, .established, .established⟩
    art24Prohibited crossOnly = .established ∧
    (evalArt58Liability crossOnly .negated .negated).stopOperations = .negated ∧
    (evalArt58Liability blastingDanger .negated .established) =
      ⟨.established, .established, .negated, .established⟩ ∧
    art58FineWithin 10000 9999 = false ∧
    art58FineWithin 10000 10000 = true ∧
    art58FineWithin 10000 50000 = true ∧
    art58FineWithin 10000 50001 = false ∧
    art58FineWithin 0 1 = false := by decide

/-- 同义候选读法沿用第 24 条第 2 款作为第 58 条触发条件，供与区分读法并列复核。 -/
@[legal_model] def evalArt58Synonymous
    (f : MiningOperationFacts) (c l : FactStatus) : Art58Liability :=
  evalArt58Liability { f with endangersAdjacent := f.mayEndangerAdjacent } c l

@[legal_model] def art58SynonymousModel :
    LegalModel (MiningOperationFacts → FactStatus → FactStatus → Art58Liability) :=
  ⟨{ source := art58
     methods := [.systematic]
     conclusion := "同义读法下，第 24 条第 2 款禁令成立即触发第 58 条责令停止作业、没收违法所得并处罚款。"
     scopeNote := "仅供与独立核定‘危及’的区分读法对照，读法取舍待法学复核。"
     supporting := [⟨art24p2, .relatedProvision, "第 58 条转引第 24 条，此读法沿用第 2 款的危险程度。"⟩]
     assumptions := ["将两条中的‘可能危及’与‘危及’视为同一标准。"]
     externalFacts := ["是否擅自开采保安煤柱、是否采用危险方法、是否可能危及相邻煤矿生产安全、是否构成犯罪、是否造成损失。"] },
   evalArt58Synonymous⟩

/-- 排除其他事由后，仅“可能危及”成立而“危及”未核定，同一作业在两种读法下处罚状态不同。 -/
theorem art24_art58_risk_divergence (m : Option DangerousMethod) (c l : FactStatus) :
    let f : MiningOperationFacts :=
      ⟨.negated, .negated, .negated, .established, m, .established, .undetermined⟩
    art24Model.expected f = .established ∧
    (art58SynonymousModel.expected f c l).stopOperations = .established ∧
    (art58SynonymousModel.expected f c l).confiscateAndFine = .established ∧
    (art58LiabilityModel.expected f c l).stopOperations = .undetermined ∧
    (art58LiabilityModel.expected f c l).confiscateAndFine = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 无分类与有分类在两条下结论一致，是否采用危险方法及两种危险程度均以各自认定为准。 -/
theorem art24_art58_method_none (f : MiningOperationFacts) (c l : FactStatus) :
    art24Model.expected { f with method := none } = art24Model.expected f ∧
    art58LiabilityModel.expected { f with method := none } c l =
      art58LiabilityModel.expected f c l := by
  exact ⟨rfl, rfl⟩

example :
    let f : MiningOperationFacts :=
      ⟨.negated, .negated, .negated, .established, none, .established, .undetermined⟩
    art24p2Violated f = .established ∧
    (evalArt58Synonymous f .negated .negated).stopOperations = .established ∧
    evalArt58Liability f .negated .negated =
      ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    art58Trigger { f with endangersAdjacent := .established } = .established ∧
    art58Trigger { f with usedDangerousMethod := .negated } = .negated ∧
    art58Trigger { f with usedDangerousMethod := .undetermined, endangersAdjacent := .established } =
      .undetermined := by decide

/-! ## 三、煤矿土地使用权保护与两阶段拆除（第 50 条 × 第 60 条） -/

@[legal_source] def art50 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_010", "2016-11-07", 50, "1"⟩
  quotation := "未经煤矿企业同意，任何单位或者个人不得在煤矿企业依法取得土地使用权的有效期间内在该土地上种植、养殖、取土或者修建建筑物、构筑物。"

@[legal_source] def art60 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_010", "2016-11-07", 60, "1"⟩
  quotation := "违反本法第五十条的规定，未经煤矿企业同意，在煤矿企业依法取得土地使用权的有效期间内在该土地上修建建筑物、构筑物的，由当地人民政府动员拆除；拒不拆除的，责令拆除。"

/-- 第 50 条与第 60 条土地使用权保护事实输入。
用独立 `FactStatus` 字段刻画四类活动，可同时表达复合行为与单项待核状态。 -/
@[legal_model] structure MineLandFacts where
  withinValidTerm : FactStatus
  coalMineConsent : FactStatus
  planting : FactStatus
  breeding : FactStatus
  soilExtraction : FactStatus
  buildingOrStructure : FactStatus
  deriving DecidableEq, Repr

/-- 第 50 条禁止性规则：在煤矿依法取得土地使用权的有效期间内、未经煤矿企业同意，
从事种植、养殖、取土或者修建建筑物、构筑物任一行为即构成违反。 -/
@[legal_model] def art50Prohibited (f : MineLandFacts) : FactStatus :=
  let anyActivity := ((f.planting.or f.breeding).or f.soilExtraction).or f.buildingOrStructure
  (f.withinValidTerm.and f.coalMineConsent.not).and anyActivity

@[legal_model] def art50Model : LegalModel (MineLandFacts → FactStatus) :=
  ⟨{ source := art50
     methods := [.literal]
     conclusion := "有效土地使用权期间内且未经煤矿企业同意时，四类土地行为任一成立即违反第 50 条；经同意或不在有效期间内则不触及。"
     scopeNote := "不判断土地使用权取得本身是否合法，该项作为外部事实输入。"
     externalFacts := ["煤矿企业依法取得土地使用权及有效期间、是否经煤矿企业同意、四类土地行为的实际实施情况。"] },
   art50Prohibited⟩

/-- 第 60 条两阶段行政处置：当地人民政府先动员拆除；仅在拒不拆除时责令拆除。 -/
@[legal_model] structure Art60Demolition where
  mobilizeDemolition : FactStatus
  orderDemolition : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def evalArt60Demolition
    (f : MineLandFacts) (refusedDemolition : FactStatus) : Art60Demolition :=
  let stage1 := (f.withinValidTerm.and f.coalMineConsent.not).and f.buildingOrStructure
  ⟨stage1, stage1.and refusedDemolition⟩

@[legal_model] def art60Model : LegalModel (MineLandFacts → FactStatus → Art60Demolition) :=
  ⟨{ source := art60
     methods := [.literal, .systematic]
     conclusion := "第 60 条仅针对未经同意在有效土地使用权期间内修建建筑物、构筑物设定动员拆除与拒不拆除时责令拆除两阶段程序；单纯种植、养殖、取土不落入本条拆除处置范围。"
     scopeNote := "未排除民事侵权救济、土地管理法或危及煤矿安全时第 52/62 条的并行适用。"
     supporting := [⟨art50, .relatedProvision, "第 50 条列举种植、养殖、取土与修建建筑物、构筑物四类禁止行为。"⟩]
     externalFacts := ["土地使用权有效期间、煤矿企业同意、修建建筑物/构筑物事实及是否拒不拆除。"] },
   evalArt60Demolition⟩

/-- 第 60 条动员拆除与责令拆除的充要条件。 -/
theorem art60_demolition_iff (f : MineLandFacts) (refused : FactStatus) :
    ((art60Model.expected f refused).mobilizeDemolition = .established ↔
      f.withinValidTerm = .established ∧ f.coalMineConsent = .negated ∧
      f.buildingOrStructure = .established) ∧
    ((art60Model.expected f refused).orderDemolition = .established ↔
      f.withinValidTerm = .established ∧ f.coalMineConsent = .negated ∧
      f.buildingOrStructure = .established ∧ refused = .established) := by
  change ((evalArt60Demolition f refused).mobilizeDemolition = .established ↔
      f.withinValidTerm = .established ∧ f.coalMineConsent = .negated ∧
      f.buildingOrStructure = .established) ∧
    ((evalArt60Demolition f refused).orderDemolition = .established ↔
      f.withinValidTerm = .established ∧ f.coalMineConsent = .negated ∧
      f.buildingOrStructure = .established ∧ refused = .established)
  unfold evalArt60Demolition
  dsimp only
  cases f.withinValidTerm <;> cases f.coalMineConsent <;>
    cases f.buildingOrStructure <;> cases refused <;> decide

/-- 同意与期限外排除边界：经煤矿企业同意，或已不在土地使用权有效期间内时，第 50 条与第 60 条均被否定。 -/
theorem art50_art60_consent_or_outside_term_negated (f : MineLandFacts) (refused : FactStatus)
    (h : f.coalMineConsent = .established ∨ f.withinValidTerm = .negated) :
    art50Model.expected f = .negated ∧
    (art60Model.expected f refused).mobilizeDemolition = .negated ∧
    (art60Model.expected f refused).orderDemolition = .negated := by
  change art50Prohibited f = .negated ∧
    (evalArt60Demolition f refused).mobilizeDemolition = .negated ∧
    (evalArt60Demolition f refused).orderDemolition = .negated
  unfold art50Prohibited evalArt60Demolition
  rcases h with hc | ht
  · cases f.withinValidTerm <;> simp [hc, FactStatus.not, FactStatus.and]
  · simp [ht, FactStatus.and]

/-- 反隐藏冲突/范围边界定理（第 50 条 × 第 60 条）：有效期间内未经同意从事种植、养殖或取土
且未修建建筑物、构筑物时，违反第 50 条成立，但第 60 条两阶段拆除处置均不触发。 -/
theorem art50_art60_nonStructure_scope_gap
    (f : MineLandFacts) (refused : FactStatus)
    (hterm : f.withinValidTerm = .established)
    (hconsent : f.coalMineConsent = .negated)
    (hact : f.planting = .established ∨ f.breeding = .established ∨ f.soilExtraction = .established)
    (hnobuild : f.buildingOrStructure = .negated) :
    art50Model.expected f = .established ∧
    (art60Model.expected f refused).mobilizeDemolition = .negated ∧
    (art60Model.expected f refused).orderDemolition = .negated := by
  cases f with
  | mk wt cc pl br se bs =>
    dsimp only at hterm hconsent hact hnobuild
    subst hterm; subst hconsent; subst hnobuild
    change art50Prohibited ⟨.established, .negated, pl, br, se, .negated⟩ = .established ∧
      (evalArt60Demolition ⟨.established, .negated, pl, br, se, .negated⟩ refused).mobilizeDemolition = .negated ∧
      (evalArt60Demolition ⟨.established, .negated, pl, br, se, .negated⟩ refused).orderDemolition = .negated
    unfold art50Prohibited evalArt60Demolition
    cases pl <;> cases br <;> cases se <;> rcases hact with h | h | h <;>
      simp_all [FactStatus.not, FactStatus.and, FactStatus.or]

-- 回归：取土违反第 50 条不触发第 60 条；修建构筑物先动员后责令；同意是否未知保持未定。
example :
    let soilOnly : MineLandFacts :=
      ⟨.established, .negated, .negated, .negated, .established, .negated⟩
    let built : MineLandFacts :=
      ⟨.established, .negated, .negated, .negated, .negated, .established⟩
    let unknownConsent : MineLandFacts :=
      ⟨.established, .undetermined, .negated, .negated, .negated, .established⟩
    art50Prohibited soilOnly = .established ∧
    evalArt60Demolition soilOnly .established = ⟨.negated, .negated⟩ ∧
    evalArt60Demolition built .negated = ⟨.established, .negated⟩ ∧
    evalArt60Demolition built .established = ⟨.established, .established⟩ ∧
    (evalArt60Demolition unknownConsent .established).mobilizeDemolition = .undetermined := by decide

/-! ## 四、煤矿六类专用设施保护与限期改正—强制清除—并处罚款（第 51 条 × 第 61 条） -/

@[legal_source] def art51 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_010", "2016-11-07", 51, "1"⟩
  quotation := "未经煤矿企业同意，任何单位或者个人不得占用煤矿企业的铁路专用线、专用道路、专用航道、专用码头、电力专用线、专用供水管路。"

@[legal_source] def art61 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_010", "2016-11-07", 61, "1"⟩
  quotation := "违反本法第五十一条的规定，未经煤矿企业同意，占用煤矿企业的铁路专用线、专用道路、专用航道、专用码头、电力专用线、专用供水管路的，由县级以上地方人民政府责令限期改正；逾期不改正的，强制清除，可以并处五万元以下的罚款；造成损失的，依法承担赔偿责任。"

/-- 第 51 条与第 61 条封闭明列的煤矿企业六类专用设施。 -/
@[legal_model, legal_non_action] inductive DedicatedFacility where
  | railwayLine
  | road
  | waterway
  | wharf
  | powerLine
  | waterPipeline
  deriving DecidableEq, Repr

@[legal_model] def protectedFacilities : LegalModel (List DedicatedFacility) :=
  ⟨{ source := art51
     methods := [.literal]
     conclusion := "第 51 条封闭列举六类煤矿企业专用设施，不含兜底‘等’字；第 61 条逐项对应相同六类设施。"
     scopeNote := "仅识别法定六类专用设施；设施是否归属于煤矿企业由外部事实核定。"
     supporting := [⟨art61, .relatedProvision, "第 61 条对应同一六类专用设施的行政责任与民事赔偿责任。"⟩] },
   [.railwayLine, .road, .waterway, .wharf, .powerLine, .waterPipeline]⟩

@[legal_model] def protectedFacilitiesMapping :
    LegalModel.EnumerationMapping protectedFacilities :=
  { entries :=
      [("铁路专用线", [.railwayLine]),
       ("专用道路", [.road]),
       ("专用航道", [.waterway]),
       ("专用码头", [.wharf]),
       ("电力专用线", [.powerLine]),
       ("专用供水管路", [.waterPipeline])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 51 条禁止性规则：未经煤矿企业同意占用所列任一煤矿企业专用设施即构成违反。 -/
@[legal_model] def art51Violation
    (_facility : DedicatedFacility)
    (belongsToCoalMine occupied coalMineConsent : FactStatus) : FactStatus :=
  (belongsToCoalMine.and occupied).and coalMineConsent.not

@[legal_model] def art51Model :
    LegalModel (DedicatedFacility → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art51
     methods := [.literal]
     conclusion := "所列六类专用设施属于煤矿企业、存在占用行为且未经煤矿企业同意时，违反第 51 条成立。"
     scopeNote := "仅限六类明列专用设施；矿区其他设施损害另见第 48 条与第 63 条。"
     externalFacts := ["专用设施权属归属煤矿企业、实际占用行为及是否取得煤矿企业同意。"] },
   art51Violation⟩

/-- 第 61 条法律责任分项触发状态：
- `orderCorrection`：县级以上地方人民政府责令限期改正；
- `compulsoryRemoval`：逾期不改正时强制清除；
- `fineEligible`：逾期不改正时可以并处五万元以下罚款；
- `civilCompensation`：造成损失时依法承担赔偿责任（不以逾期不改正为前提）。 -/
@[legal_model] structure Art61Liability where
  orderCorrection : FactStatus
  compulsoryRemoval : FactStatus
  fineEligible : FactStatus
  civilCompensation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def evalArt61Liability
    (facility : DedicatedFacility)
    (belongsToCoalMine occupied coalMineConsent overdueUncorrected causedLoss : FactStatus) :
    Art61Liability :=
  let v := art51Violation facility belongsToCoalMine occupied coalMineConsent
  let overdue := v.and overdueUncorrected
  ⟨v, overdue, overdue, v.and causedLoss⟩

@[legal_model] def art61LiabilityModel :
    LegalModel (DedicatedFacility → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art61Liability) :=
  ⟨{ source := art61
     methods := [.literal, .systematic]
     conclusion := "未经同意占用六类专用设施触发责令限期改正；仅在逾期不改正时触发强制清除与裁量性罚款资格；造成损失的民事赔偿直接依违规占用与损害结果触发，不因限期内改正而免除。"
     scopeNote := "‘可以并处’保留不罚款裁量空间；具体清除执行程序与赔偿数额另核。"
     supporting := [⟨art51, .relatedProvision, "第 51 条设定未经同意不得占用六类专用设施的禁令。"⟩]
     externalFacts := ["设施归属煤矿企业、占用行为、是否同意、是否逾期不改正及是否造成损失。"] },
   evalArt61Liability⟩

/-- 第 61 条“可以并处五万元以下的罚款”金额合法性验算（单位：整数分）。
50,000 元 = 5,000,000 分；“可以并处”允许 0 分（裁量不罚款），“以下”含 5,000,000 分本数。 -/
@[legal_model] def art61FineWithin (fineFen : Nat) : Bool :=
  decide (fineFen ≤ 5000000)

@[legal_model] def art61FineModel : LegalModel (Nat → Bool) :=
  ⟨{ source := art61
     methods := [.literal]
     conclusion := "逾期不改正并选择并处罚款时，罚款上限为五万元（5,000,000 分，含本数），且‘可以’允许 0 分不罚款。"
     scopeNote := "仅在 fineEligible = established 时适用；未逾期不改正时不得依本条罚款。"
     assumptions := ["金额以整数分计量，1 元 = 100 分。"]
     externalFacts := ["拟处行政罚款金额。"] },
   art61FineWithin⟩

/-- 第 51 条违规占用的充要条件：设施归属煤矿企业、存在占用事实且未经煤矿企业同意。 -/
theorem art51_violation_iff
    (fac : DedicatedFacility) (own occ cons : FactStatus) :
    art51Model.expected fac own occ cons = .established ↔
      own = .established ∧ occ = .established ∧ cons = .negated := by
  change art51Violation fac own occ cons = .established ↔ _
  unfold art51Violation
  cases own <;> cases occ <;> cases cons <;> decide

/-- 第 61 条两阶段行政责任充要条件。 -/
theorem art61_administrative_iff
    (fac : DedicatedFacility) (own occ cons overdue loss : FactStatus) :
    ((art61LiabilityModel.expected fac own occ cons overdue loss).orderCorrection = .established ↔
      own = .established ∧ occ = .established ∧ cons = .negated) ∧
    ((art61LiabilityModel.expected fac own occ cons overdue loss).compulsoryRemoval = .established ↔
      own = .established ∧ occ = .established ∧ cons = .negated ∧ overdue = .established) ∧
    ((art61LiabilityModel.expected fac own occ cons overdue loss).fineEligible =
      (art61LiabilityModel.expected fac own occ cons overdue loss).compulsoryRemoval) := by
  change ((evalArt61Liability fac own occ cons overdue loss).orderCorrection = .established ↔
      own = .established ∧ occ = .established ∧ cons = .negated) ∧
    ((evalArt61Liability fac own occ cons overdue loss).compulsoryRemoval = .established ↔
      own = .established ∧ occ = .established ∧ cons = .negated ∧ overdue = .established) ∧
    ((evalArt61Liability fac own occ cons overdue loss).fineEligible =
      (evalArt61Liability fac own occ cons overdue loss).compulsoryRemoval)
  unfold evalArt61Liability art51Violation
  dsimp only
  cases own <;> cases occ <;> cases cons <;> cases overdue <;> decide

/-- 限期内改正的行政与民事分流边界：在限期内改正（`overdueUncorrected = .negated`）时，
强制清除与罚款资格均被否定；但若违规占用已造成损失，民事赔偿责任仍成立。 -/
theorem art61_timely_correction_preserves_civil_liability
    (fac : DedicatedFacility) :
    let res := art61LiabilityModel.expected fac .established .established .negated .negated .established
    res.orderCorrection = .established ∧
    res.compulsoryRemoval = .negated ∧
    res.fineEligible = .negated ∧
    res.civilCompensation = .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第 61 条五万元以下罚款区间全称刻画与四点临界边界（0 分、1 分、5,000,000 分、5,000,001 分）。 -/
theorem art61Fine_iff_and_edges (fine : Nat) :
    (art61FineModel.expected fine = true ↔ fine ≤ 5000000) ∧
    art61FineModel.expected 0 = true ∧
    art61FineModel.expected 1 = true ∧
    art61FineModel.expected 5000000 = true ∧
    art61FineModel.expected 5000001 = false := by
  change (art61FineWithin fine = true ↔ fine ≤ 5000000) ∧ _
  unfold art61FineWithin
  refine ⟨decide_eq_true_iff, by decide, by decide, by decide, by decide⟩

-- 回归：六类设施逐一经由第 51/61 条核验、同意免疫与未知同意保留未定。
example :
    protectedFacilities.expected.all (fun fac =>
      art51Violation fac .established .established .negated == .established &&
      art51Violation fac .established .established .established == .negated &&
      art51Violation fac .established .established .undetermined == .undetermined) = true ∧
    (evalArt61Liability .railwayLine .established .established .negated .established .negated) =
      ⟨.established, .established, .established, .negated⟩ ∧
    (evalArt61Liability .waterPipeline .established .established .negated .undetermined .established).fineEligible =
      .undetermined := by decide

/-! ## 五、NormVerify 逐条核验投影（第 22、24、50、51、57、58、60、61 条） -/

/-- 第22条回采率义务、确定权与复采鼓励。 -/
@[legal_model, legal_non_action] inductive Art22RecoveryRule where
  | complyMiningRulesAndRate
  | determineRecoveryRate
  | encourageSecondaryMining
  deriving DecidableEq, Repr

@[legal_model] def art22p1Scope : LegalModel (List Art22RecoveryRule) :=
  (art22p1.atPosition 22 "1" art22p1.quotation).literalModel
    "开采煤炭资源须符合规程、遵守合理开采顺序并达到规定回采率。" "对应第22条第1款。" [.complyMiningRulesAndRate]
@[legal_model] def art22p1Mapping : LegalModel.EnumerationMapping art22p1Scope :=
  art22p1Scope.mapSingleExplicit "开采煤炭资源必须符合煤矿开采规程，遵守合理的开采顺序，达到规定的煤炭资源回采率" [.complyMiningRulesAndRate]
@[norm_projection] def art22p1Projection : LegalModel.EnumerationProjection art22p1Scope :=
  art22p1Mapping.statement .duty "开采煤炭资源者"
    (decode := art22p1Mapping.decodeWrapped "开采煤炭资源")

@[legal_model] def art22p2Scope : LegalModel (List Art22RecoveryRule) :=
  (art22p2.atPosition 22 "2" art22p2.quotation).literalModel
    "煤炭资源回采率由国务院煤炭管理部门确定。" "对应第22条第2款。" [.determineRecoveryRate]
@[legal_model] def art22p2Mapping : LegalModel.EnumerationMapping art22p2Scope :=
  art22p2Scope.mapSingleExplicit "煤炭资源回采率由国务院煤炭管理部门根据不同的资源和开采条件确定" [.determineRecoveryRate]
@[norm_projection] def art22p2Projection : LegalModel.EnumerationProjection art22p2Scope :=
  art22p2Mapping.statement .authority "国务院煤炭管理部门"
    (decode := art22p2Mapping.decodeExact "根据不同的资源和开采条件确定煤炭资源回采率" "煤炭资源回采率由国务院煤炭管理部门根据不同的资源和开采条件确定")

@[legal_model] def art22p3Scope : LegalModel (List Art22RecoveryRule) :=
  (art22p1.atPosition 22 "3" "国家鼓励煤矿企业进行复采或者开采边角残煤和极薄煤。").literalModel
    "国家鼓励煤矿企业复采或开采边角残煤和极薄煤。" "对应第22条第3款。" [.encourageSecondaryMining]
@[legal_model] def art22p3Mapping : LegalModel.EnumerationMapping art22p3Scope :=
  art22p3Scope.mapSingleExplicit "国家鼓励煤矿企业进行复采或者开采边角残煤和极薄煤" [.encourageSecondaryMining]
@[norm_projection] def art22p3Projection : LegalModel.EnumerationProjection art22p3Scope :=
  art22p3Mapping.statement .purpose "国家"
    (decode := art22p3Mapping.decodeWrapped "国家")

/-- 第24条批准范围开采、禁止越界越层、禁止擅采保安煤柱及危险方法。 -/
@[legal_model, legal_non_action] inductive Art24MiningSafetyRule where
  | mineWithinApprovedScope
  | noCrossBoundaryOrSeam
  | noPillarOrDangerousMethod
  deriving DecidableEq, Repr

@[legal_model] def art24p1DutyScope : LegalModel (List Art24MiningSafetyRule) :=
  art24Model.withExpected [.mineWithinApprovedScope]
@[legal_model] def art24p1DutyMapping : LegalModel.EnumerationMapping art24p1DutyScope :=
  art24p1DutyScope.mapSingleExplicit "煤炭生产应当依法在批准的开采范围内进行，不得超越批准的开采范围越界、越层开采" [.mineWithinApprovedScope]
@[norm_projection] def art24p1DutyProjection : LegalModel.EnumerationProjection art24p1DutyScope :=
  art24p1DutyMapping.statement .duty "煤炭生产单位"
    (decode := art24p1DutyMapping.decodeExact "依法在批准的开采范围内进行" "煤炭生产应当依法在批准的开采范围内进行，不得超越批准的开采范围越界、越层开采")

@[legal_model] def art24p1BanScope : LegalModel (List Art24MiningSafetyRule) :=
  (art24p1.atPosition 24 "1" "不得超越批准的开采范围越界、越层开采。").literalModel
    "不得超越批准开采范围越界越层开采。" "对应第24条第1款后段。" [.noCrossBoundaryOrSeam]
@[legal_model] def art24p1BanMapping : LegalModel.EnumerationMapping art24p1BanScope :=
  art24p1BanScope.mapSingleExplicit "不得超越批准的开采范围越界、越层开采" [.noCrossBoundaryOrSeam]
@[norm_projection] def art24p1BanProjection : LegalModel.EnumerationProjection art24p1BanScope :=
  art24p1BanMapping.statement .prohibition "煤炭生产单位"

@[legal_model] def art24p2Scope : LegalModel (List Art24MiningSafetyRule) :=
  (art24p2.atPosition 24 "2" art24p2.quotation).literalModel
    "采矿作业不得擅自开采保安煤柱或采用可能危及相邻煤矿安全的危险方法。" "对应第24条第2款。" [.noPillarOrDangerousMethod]
@[legal_model] def art24p2Mapping : LegalModel.EnumerationMapping art24p2Scope :=
  art24p2Scope.mapSingleExplicit "采矿作业不得擅自开采保安煤柱，不得采用可能危及相邻煤矿生产安全的决水、爆破、贯通巷道等危险方法" [.noPillarOrDangerousMethod]
@[norm_projection] def art24p2Projection : LegalModel.EnumerationProjection art24p2Scope :=
  art24p2Mapping.statement .prohibition "采矿作业者"
    (decode := art24p2Mapping.decodeWrapped "采矿作业")

/-- 第50条禁止未经同意在煤矿土地使用权有效期内种植养殖取土建房。 -/
@[legal_model, legal_non_action] inductive Art50MineLandBan where
  | noUnauthorizedLandActivities
  deriving DecidableEq, Repr

@[legal_model] def art50Scope : LegalModel (List Art50MineLandBan) :=
  art50Model.withExpected [.noUnauthorizedLandActivities]
@[legal_model] def art50Mapping : LegalModel.EnumerationMapping art50Scope :=
  art50Scope.mapSingle "未经煤矿企业同意，任何单位或者个人不得在煤矿企业依法取得土地使用权的有效期间内在该土地上种植、养殖、取土或者修建建筑物、构筑物"
@[norm_projection] def art50Projection : LegalModel.EnumerationProjection art50Scope :=
  art50Mapping.statement .prohibition "任何单位或者个人"
    (decode := art50Mapping.decodeWrapped "未经煤矿企业同意，任何单位或者个人")
    (prerequisites := ["未经煤矿企业同意", "在煤矿企业依法取得土地使用权的有效期间内"])

/-- 第51条禁止未经同意占用煤矿六类专用设施。 -/
@[legal_model, legal_non_action] inductive Art51FacilityBan where
  | noUnauthorizedFacilityOccupation
  deriving DecidableEq, Repr

@[legal_model] def art51Scope : LegalModel (List Art51FacilityBan) :=
  art51Model.withExpected [.noUnauthorizedFacilityOccupation]
@[legal_model] def art51Mapping : LegalModel.EnumerationMapping art51Scope :=
  art51Scope.mapSingle "未经煤矿企业同意，任何单位或者个人不得占用煤矿企业的铁路专用线、专用道路、专用航道、专用码头、电力专用线、专用供水管路"
@[norm_projection] def art51Projection : LegalModel.EnumerationProjection art51Scope :=
  art51Mapping.statement .prohibition "任何单位或者个人"
    (decode := art51Mapping.decodeWrapped "未经煤矿企业同意，任何单位或者个人")
    (prerequisites := ["未经煤矿企业同意"])

/-- 第57条未达规定回采率两阶段行政处罚。 -/
@[legal_model, legal_non_action] inductive Art57RecoveryPenalty where
  | correctOrStopProduction
  deriving DecidableEq, Repr

@[legal_model] def art57Scope : LegalModel (List Art57RecoveryPenalty) :=
  recoveryRateModel.withExpected [.correctOrStopProduction]
@[legal_model] def art57Mapping : LegalModel.EnumerationMapping art57Scope :=
  art57Scope.mapSingle "违反本法第二十二条的规定，开采煤炭资源未达到国务院煤炭管理部门规定的煤炭资源回采率的，由煤炭管理部门责令限期改正；逾期仍达不到规定的回采率的，责令停止生产"
@[norm_projection] def art57Projection : LegalModel.EnumerationProjection art57Scope :=
  art57Mapping.statement .penalty "煤炭管理部门"
    (decode := art57Mapping.decodeWrapped "违反本法第二十二条的规定，开采煤炭资源未达到国务院煤炭管理部门规定的煤炭资源回采率的，由煤炭管理部门")
    (prerequisites := ["违反本法第二十二条的规定，开采煤炭资源未达到国务院煤炭管理部门规定的煤炭资源回采率的"])
    (proceduralTiming := some "限期；逾期")

/-- 第58条擅采保安煤柱或采用危险方法采矿综合法律责任。 -/
@[legal_model, legal_non_action] inductive Art58DangerPenalty where
  | stopFineCriminalAndCivil
  deriving DecidableEq, Repr

@[legal_model] def art58Scope : LegalModel (List Art58DangerPenalty) :=
  art58LiabilityModel.withExpected [.stopFineCriminalAndCivil]
@[legal_model] def art58Mapping : LegalModel.EnumerationMapping art58Scope :=
  art58Scope.mapSingle "违反本法第二十四条的规定，擅自开采保安煤柱或者采用危及相邻煤矿生产安全的危险方法进行采矿作业的，由劳动行政主管部门会同煤炭管理部门责令停止作业；由煤炭管理部门没收违法所得，并处违法所得一倍以上五倍以下的罚款；构成犯罪的，由司法机关依法追究刑事责任；造成损失的，依法承担赔偿责任"
@[norm_projection] def art58Projection : LegalModel.EnumerationProjection art58Scope :=
  art58Mapping.statement .penalty "劳动行政主管部门会同煤炭管理部门；煤炭管理部门；司法机关"
    (decode := art58Mapping.decodeExact
      "责令停止作业；没收违法所得，并处违法所得一倍以上五倍以下的罚款；构成犯罪的，依法追究刑事责任；造成损失的，依法承担赔偿责任"
      "违反本法第二十四条的规定，擅自开采保安煤柱或者采用危及相邻煤矿生产安全的危险方法进行采矿作业的，由劳动行政主管部门会同煤炭管理部门责令停止作业；由煤炭管理部门没收违法所得，并处违法所得一倍以上五倍以下的罚款；构成犯罪的，由司法机关依法追究刑事责任；造成损失的，依法承担赔偿责任")
    (prerequisites := ["违反本法第二十四条的规定，擅自开采保安煤柱或者采用危及相邻煤矿生产安全的危险方法进行采矿作业的"])
    (quantityConstraint := some "违法所得一倍以上五倍以下的罚款")

/-- 第60条擅建建筑物构筑物动员拆除与责令拆除。 -/
@[legal_model, legal_non_action] inductive Art60DemolitionPenalty where
  | mobilizeOrOrderDemolition
  deriving DecidableEq, Repr

@[legal_model] def art60Scope : LegalModel (List Art60DemolitionPenalty) :=
  art60Model.withExpected [.mobilizeOrOrderDemolition]
@[legal_model] def art60Mapping : LegalModel.EnumerationMapping art60Scope :=
  art60Scope.mapSingle "违反本法第五十条的规定，未经煤矿企业同意，在煤矿企业依法取得土地使用权的有效期间内在该土地上修建建筑物、构筑物的，由当地人民政府动员拆除；拒不拆除的，责令拆除"
@[norm_projection] def art60Projection : LegalModel.EnumerationProjection art60Scope :=
  art60Mapping.statement .penalty "当地人民政府"
    (decode := art60Mapping.decodeWrapped "违反本法第五十条的规定，未经煤矿企业同意，在煤矿企业依法取得土地使用权的有效期间内在该土地上修建建筑物、构筑物的，由当地人民政府")
    (prerequisites := ["违反本法第五十条的规定，未经煤矿企业同意，在煤矿企业依法取得土地使用权的有效期间内在该土地上修建建筑物、构筑物的"])

/-- 第61条擅占专用设施责改、强制清除、罚款及民事赔偿。 -/
@[legal_model, legal_non_action] inductive Art61FacilityPenalty where
  | correctRemoveFineAndCompensate
  deriving DecidableEq, Repr

@[legal_model] def art61Scope : LegalModel (List Art61FacilityPenalty) :=
  art61LiabilityModel.withExpected [.correctRemoveFineAndCompensate]
@[legal_model] def art61Mapping : LegalModel.EnumerationMapping art61Scope :=
  art61Scope.mapSingle "违反本法第五十一条的规定，未经煤矿企业同意，占用煤矿企业的铁路专用线、专用道路、专用航道、专用码头、电力专用线、专用供水管路的，由县级以上地方人民政府责令限期改正；逾期不改正的，强制清除，可以并处五万元以下的罚款；造成损失的，依法承担赔偿责任"
@[norm_projection] def art61Projection : LegalModel.EnumerationProjection art61Scope :=
  art61Mapping.statement .penalty "违反本法第五十一条规定的单位或个人"
    (decode := art61Mapping.decodeWrapped "违反本法第五十一条的规定，未经煤矿企业同意，占用煤矿企业的铁路专用线、专用道路、专用航道、专用码头、电力专用线、专用供水管路的，")
    (prerequisites := ["未经煤矿企业同意，占用煤矿企业的铁路专用线、专用道路、专用航道、专用码头、电力专用线、专用供水管路"])
    (proceduralTiming := some "逾期不改正时强制清除")
    (quantityConstraint := some "五万元以下的罚款")

end CnLaw.Semantics.CoalLaw
