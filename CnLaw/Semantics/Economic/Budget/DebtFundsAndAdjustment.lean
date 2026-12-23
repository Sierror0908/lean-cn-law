import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国预算法》第34条第2款、第41条、第42条第1款、
第64条、第65条、第68条、第70条 · 中央债务余额限额、预算周转金
与预算稳定调节基金、结转资金转结余、预备费动用、周转金管理、
执行中新政策安排与预算调整决定

1994-03-22 通过，2014-08-31 修正，2018-12-29 修正的决定公布，
全法共101条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S019，施行日期标注2018-12-29）。

本专题只核七处：第34条第2款中央一般公共预算举借债务余额
不得超过全国人民代表大会批准的限额；第41条预算周转金用于
调剂预算年度内季节性收支差额、预算稳定调节基金用于弥补
以后年度预算资金的不足；第42条第1款连续两年未用完的结转
资金应当作为结余资金管理；第64条预备费动用方案由本级政府
财政部门提出、报本级政府决定；第65条预算周转金由本级政府
财政部门管理、不得挪作他用；第68条预算执行中必须作出并
需要进行预算调整的新政策应当在预算调整方案中作出安排；
第70条未经第六十九条规定的程序不得作出预算调整决定，
违反前款的决定应当被责令改变或者撤销。

既有登记第35、40、44、52、66、67、69、71、80条不重证；
第69条调整程序仅作第70条的转致前提，不重证其内容。

全国人民代表大会批准的债务限额属外部配置：配置键含年度，
条文不保证各年度限额恒同。债务余额、限额与剩余空间一律
以整数分计，恰达限额与限额两侧一分之差均可核对；负余额、
负限额属非法输入，不产生确定结论。「连续两年」按连续未用
完的预算年度个数计数，不转成流逝时长。资格或者事实未定时按
强克莱尼三值语义传播：未定只在可能影响结果时使结果未定，
已有分支确立或者已有合取项被否定而恒定结果时不污染结果。
条文不适用的情形返回无结果或者未定，不编码为零金额或者
结论否定。
-/

namespace CnLaw.Semantics.Economic.Budget.DebtFundsAndAdjustment
open CnLaw CnLaw.Organization

/-- 第34条第2款中央债务余额限额：限额由全国人民代表大会
批准，属按年度给出的外部配置。批准确立、余额与限额均
非负且余额不超过限额时，给出限额与余额之差（剩余限额
空间，金额量纲）；余额超过限额、限额未获批准或者批准
未定、配置缺失、余额或者限额为负时均不产生结果，
不编码为零空间。 -/
@[legal_model] def debtHeadroom :
    LegalModel ((Nat → Option Int) → Nat → Int → FactStatus →
      Option Int) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 34, "2"⟩,
        "对中央一般公共预算中举借的债务实行余额管理，余额的规模不得超过全国人民代表大会批准的限额"⟩
     methods := [.literal]
     conclusion := "中央一般公共预算举借债务的余额规模不得超过全国人民代表大会批准的限额，剩余限额空间为限额减余额。"
     scopeNote := "只核第34条第2款余额上限与剩余空间；余额、限额与剩余空间一律以整数分计；限额数值由全国人民代表大会按年度批准，属外部配置，条文不保证各年度限额恒同；举借方式与债务结构不在本模型内。"
     externalFacts := ["该年度全国人民代表大会批准的中央债务余额限额（分）",
       "中央一般公共预算举借债务的余额规模（分）",
       "该限额是否已经全国人民代表大会批准"] },
   fun limitOf year balance approved =>
     match approved with
     | .established =>
       match limitOf year with
       | some limit =>
         if 0 ≤ balance ∧ 0 ≤ limit ∧ balance ≤ limit then
           some (limit - balance)
         else none
       | none => none
     | .negated => none
     | .undetermined => none⟩

theorem debtHeadroom_formula (limitOf : Nat → Option Int)
    (year : Nat) (balance limit : Int)
    (hlimit : limitOf year = some limit)
    (hbalance : 0 ≤ balance) (hlimitNonneg : 0 ≤ limit)
    (hcap : balance ≤ limit) :
    debtHeadroom.expected limitOf year balance .established =
      some (limit - balance) := by
  simp [debtHeadroom, hlimit, hbalance, hlimitNonneg, hcap]

theorem debtHeadroom_at_limit_zero (limitOf : Nat → Option Int)
    (year : Nat) (limit : Int)
    (hlimit : limitOf year = some limit) (hlimitNonneg : 0 ≤ limit) :
    debtHeadroom.expected limitOf year limit .established =
      some 0 := by
  simp only [debtHeadroom, hlimit]
  rw [ite_eq_left ⟨hlimitNonneg, hlimitNonneg, by grind⟩]
  congr 1
  grind

theorem debtHeadroom_over_limit_none (limitOf : Nat → Option Int)
    (year : Nat) (balance limit : Int)
    (hlimit : limitOf year = some limit) (hover : limit < balance) :
    debtHeadroom.expected limitOf year balance .established =
      none := by
  simp only [debtHeadroom, hlimit]
  rw [ite_eq_right]
  grind

theorem debtHeadroom_boundary_fen :
    debtHeadroom.expected (fun _ => some 10000) 2026 9999
        .established = some 1 ∧
      debtHeadroom.expected (fun _ => some 10000) 2026 10001
        .established = none := by
  constructor <;> simp [debtHeadroom] <;> grind

theorem debtHeadroom_invalid_or_unapproved_none
    (limitOf : Nat → Option Int) (year : Nat) (balance : Int)
    (hbalance : balance < 0) :
    debtHeadroom.expected limitOf year balance .established = none ∧
      debtHeadroom.expected limitOf year 0 .undetermined = none ∧
      debtHeadroom.expected limitOf year 0 .negated = none := by
  refine ⟨?_, rfl, rfl⟩
  simp only [debtHeadroom]
  split
  · rw [ite_eq_right]; grind
  · rfl

theorem debtHeadroom_unapproved_missing_or_invalid_none
    (limitOf : Nat → Option Int) (year : Nat) (balance : Int)
    (approved : FactStatus)
    (h : approved ≠ .established ∨ limitOf year = none ∨
      balance < 0 ∨
      ∃ limit, limitOf year = some limit ∧ limit < 0) :
    debtHeadroom.expected limitOf year balance approved = none := by
  cases approved with
  | negated => rfl
  | undetermined => rfl
  | established =>
    cases hlim : limitOf year with
    | none => simp [debtHeadroom, hlim]
    | some limit =>
      simp only [debtHeadroom, hlim]
      rw [ite_eq_right]
      rcases h with h | h | h | ⟨limit', hlimit', hneg⟩
      · exact absurd rfl h
      · rw [hlim] at h; exact absurd h (by simp)
      · grind
      · rw [hlim] at hlimit'
        injection hlimit' with hlimit''
        grind

theorem debtHeadroom_configured_but_unapproved_none :
    debtHeadroom.expected (fun _ => some 100) 2026 40
        .undetermined = none ∧
      debtHeadroom.expected (fun _ => some 100) 2026 40
        .negated = none ∧
      debtHeadroom.expected (fun _ => some 100) 2026 40
        .established = some 60 := by
  exact ⟨rfl, rfl, by simp [debtHeadroom]⟩

theorem debtHeadroom_years_may_differ :
    ∃ limitOf : Nat → Option Int,
      debtHeadroom.expected limitOf 2025 90 .established = some 10 ∧
        debtHeadroom.expected limitOf 2026 90 .established = some 30 := by
  refine ⟨fun year => if year = 2025 then some 100 else some 120,
    ?_, ?_⟩ <;> simp only [debtHeadroom] <;> grind

theorem debtHeadroom_monotone_balance (limitOf : Nat → Option Int)
    (year : Nat) (balanceA balanceB headroomA headroomB : Int)
    (hA : debtHeadroom.expected limitOf year balanceA .established =
      some headroomA)
    (hB : debtHeadroom.expected limitOf year balanceB .established =
      some headroomB)
    (hle : balanceA ≤ balanceB) :
    headroomB ≤ headroomA := by
  simp only [debtHeadroom] at hA hB
  split at hA <;> split at hB
  · split at hA <;> split at hB
    · injection hA with hA'; injection hB with hB'
      rw [← hA', ← hB']; grind
    · simp at hB
    · simp at hA
    · simp at hA
  · simp at hB
  · simp at hA
  · simp at hA

/-- 第41条两种基金的用途区分：预算周转金用于调剂预算
年度内季节性收支差额，预算稳定调节基金用于弥补以后
年度预算资金的不足。两种用途分别核对，年度内季节性
差额不构成稳定调节基金的法定用途，以后年度不足亦不
构成周转金的法定用途；两基金各有独立的「按照国务院的
规定可以设置」事实，一基金已设置不代替另一基金的设置。 -/
@[legal_model] structure FundPurposeResult where
  workingCapitalUse : FactStatus
  stabilizationUse : FactStatus

@[legal_model] def fundPurpose :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FundPurposeResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 41, "1"⟩,
        "各级一般公共预算按照国务院的规定可以设置预算周转金，用于本级政府调剂预算年度内季节性收支差额"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_019", "2018-12-29", 41, "2"⟩,
       "各级一般公共预算按照国务院的规定可以设置预算稳定调节基金，用于弥补以后年度预算资金的不足"⟩,
       .relatedProvision, "预算稳定调节基金的用途是弥补以后年度预算资金的不足，与周转金调剂年度内季节性差额相区分。"⟩]
     conclusion := "预算周转金用于调剂预算年度内季节性收支差额，预算稳定调节基金用于弥补以后年度预算资金的不足，设置均按照国务院的规定。"
     scopeNote := "只核第41条两种基金的法定用途区分与设置前提；基金规模、补充与动用程序条文未在本条规定，不在本模型内。"
     externalFacts := ["预算周转金是否已按照国务院的规定设置",
       "预算稳定调节基金是否已按照国务院的规定设置",
       "所核用途是否为调剂预算年度内季节性收支差额",
       "所核用途是否为弥补以后年度预算资金的不足"] },
   fun workingCapitalSetup stabilizationSetup seasonalGap
       futureShortfall =>
     ⟨workingCapitalSetup.and seasonalGap,
       stabilizationSetup.and futureShortfall⟩⟩

theorem fundPurpose_working_iff (a b c d : FactStatus) :
    (fundPurpose.expected a b c d).workingCapitalUse =
        .established ↔
      a = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem fundPurpose_stabilization_iff (a b c d : FactStatus) :
    (fundPurpose.expected a b c d).stabilizationUse =
        .established ↔
      b = .established ∧ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem fundPurpose_working_negated_iff (a b c d : FactStatus) :
    (fundPurpose.expected a b c d).workingCapitalUse =
        .negated ↔
      a = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem fundPurpose_stabilization_negated_iff
    (a b c d : FactStatus) :
    (fundPurpose.expected a b c d).stabilizationUse =
        .negated ↔
      b = .negated ∨ d = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem fundPurpose_working_undetermined_iff
    (a b c d : FactStatus) :
    (fundPurpose.expected a b c d).workingCapitalUse =
        .undetermined ↔
      (a = .undetermined ∨ c = .undetermined) ∧
        a ≠ .negated ∧ c ≠ .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem fundPurpose_stabilization_undetermined_iff
    (a b c d : FactStatus) :
    (fundPurpose.expected a b c d).stabilizationUse =
        .undetermined ↔
      (b = .undetermined ∨ d = .undetermined) ∧
        b ≠ .negated ∧ d ≠ .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem fundPurpose_purposes_distinct :
    (fundPurpose.expected .established .established .established
        .negated).workingCapitalUse = .established ∧
      (fundPurpose.expected .established .established .established
        .negated).stabilizationUse = .negated ∧
      (fundPurpose.expected .established .established .negated
        .established).workingCapitalUse = .negated ∧
      (fundPurpose.expected .established .established .negated
        .established).stabilizationUse = .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem fundPurpose_setups_independent :
    (fundPurpose.expected .established .negated .established
        .established).workingCapitalUse = .established ∧
      (fundPurpose.expected .established .negated .established
        .established).stabilizationUse = .negated ∧
      (fundPurpose.expected .negated .established .established
        .established).workingCapitalUse = .negated ∧
      (fundPurpose.expected .negated .established .established
        .established).stabilizationUse = .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem fundPurpose_undetermined :
    (fundPurpose.expected .undetermined .established .established
        .established).workingCapitalUse = .undetermined ∧
      (fundPurpose.expected .undetermined .established .established
        .established).stabilizationUse = .established ∧
      (fundPurpose.expected .negated .undetermined .undetermined
        .undetermined).workingCapitalUse = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第42条第1款结转资金转结余：「连续两年」是连续预算
年度的计数，不是流逝时长。入参为该结转资金连续未用完
的预算年度个数（自然数），个数达到两个预算年度时应当
作为结余资金管理；只有一个预算年度时不触发。起算年度
的认定属外部事实、待法学复核，本模型不以年数时长阈值
冒充条文结论。 -/
@[legal_model] def carryoverToSurplus :
    LegalModel (FactStatus → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 42, "1"⟩,
        "连续两年未用完的结转资金，应当作为结余资金管理"⟩
     methods := [.literal]
     conclusion := "连续两年未用完的结转资金，应当作为结余资金管理。"
     scopeNote := "只核第42条第1款连续两个预算年度未用完转结余管理的触发；连续年度个数为外部计数事实，起算年度认定待法学复核，不以流逝时长代替年度计数；结转、结余资金的具体办理按国务院财政部门的规定，不在本模型内。"
     externalFacts := ["所核资金是否为未用完的结转资金",
       "该结转资金连续未用完的预算年度个数"] },
   fun unused consecutiveUnusedBudgetYears =>
     unused.and
       (if 2 ≤ consecutiveUnusedBudgetYears then .established
        else .negated)⟩

theorem carryoverToSurplus_established_iff (unused : FactStatus)
    (years : Nat) :
    carryoverToSurplus.expected unused years = .established ↔
      unused = .established ∧ 2 ≤ years := by
  simp only [carryoverToSurplus]
  by_cases h : 2 ≤ years
  · rw [ite_eq_left h]; cases unused <;> simp only [FactStatus.and] <;> simp [h]
  · rw [ite_eq_right h]; cases unused <;> simp only [FactStatus.and] <;> simp [h]

theorem carryoverToSurplus_negated_iff (unused : FactStatus)
    (years : Nat) :
    carryoverToSurplus.expected unused years = .negated ↔
      unused = .negated ∨ years < 2 := by
  simp only [carryoverToSurplus]
  by_cases h : 2 ≤ years
  · rw [ite_eq_left h]
    cases unused <;> simp only [FactStatus.and] <;> simp [h]
  · rw [ite_eq_right h]
    cases unused <;> simp only [FactStatus.and] <;>
      simp [Nat.lt_of_not_ge h]

theorem carryoverToSurplus_undetermined_iff (unused : FactStatus)
    (years : Nat) :
    carryoverToSurplus.expected unused years = .undetermined ↔
      unused = .undetermined ∧ 2 ≤ years := by
  simp only [carryoverToSurplus]
  by_cases h : 2 ≤ years
  · rw [ite_eq_left h]
    cases unused <;> simp only [FactStatus.and] <;> simp [h]
  · rw [ite_eq_right h]
    cases unused <;> simp only [FactStatus.and] <;> simp [h]

theorem carryoverToSurplus_boundary :
    carryoverToSurplus.expected .established 2 = .established ∧
      carryoverToSurplus.expected .established 1 = .negated ∧
      carryoverToSurplus.expected .established 3 = .established ∧
      carryoverToSurplus.expected .established 0 = .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem carryoverToSurplus_undetermined :
    carryoverToSurplus.expected .undetermined 2 = .undetermined ∧
      carryoverToSurplus.expected .undetermined 1 = .negated ∧
      carryoverToSurplus.expected .negated 2 = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第64条预备费动用程序：动用方案由本级政府财政部门
提出、报本级政府决定，两步合取；任一步被否定即不合
本条程序，任一步未定且无否定步时保持未定。 -/
@[legal_model] def reserveUseProcedure :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 64, "1"⟩,
        "各级预算预备费的动用方案，由本级政府财政部门提出，报本级政府决定"⟩
     methods := [.literal]
     conclusion := "各级预算预备费的动用方案由本级政府财政部门提出，并报本级政府决定。"
     scopeNote := "只核第64条提出与决定两步程序；预备费的设置比例在第40条既有登记，不重证；动用事由条文未在本条限定，不另加门控。"
     externalFacts := ["动用方案是否由本级政府财政部门提出",
       "动用方案是否已报本级政府决定"] },
   fun proposed decided => proposed.and decided⟩

theorem reserveUseProcedure_established_iff (a b : FactStatus) :
    reserveUseProcedure.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem reserveUseProcedure_negated_iff (a b : FactStatus) :
    reserveUseProcedure.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem reserveUseProcedure_undetermined_iff (a b : FactStatus) :
    reserveUseProcedure.expected a b = .undetermined ↔
      (a = .undetermined ∨ b = .undetermined) ∧
        a ≠ .negated ∧ b ≠ .negated := by
  cases a <;> cases b <;> decide

theorem reserveUseProcedure_undetermined :
    reserveUseProcedure.expected .established .undetermined =
        .undetermined ∧
      reserveUseProcedure.expected .negated .undetermined =
        .negated := by
  exact ⟨rfl, rfl⟩

/-- 第65条预算周转金管理：由本级政府财政部门管理且
未挪作他用，两项合取；挪作他用确立即不合本条要求，
不因管理主体未定而受阻。 -/
@[legal_model] def workingCapitalCustody :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 65, "1"⟩,
        "各级预算周转金由本级政府财政部门管理，不得挪作他用"⟩
     methods := [.literal]
     conclusion := "各级预算周转金由本级政府财政部门管理，不得挪作他用。"
     scopeNote := "只核第65条管理主体与不得挪作他用两项要求；管理被否定或挪作他用确立任一成立即不合规，未定保留以管理要件未被否定且挪作他用未确立为限；挪作他用的责任形式不在本条规定，不在本模型内。"
     externalFacts := ["预算周转金是否由本级政府财政部门管理",
       "预算周转金是否被挪作他用"] },
   fun managedByFinance diverted => managedByFinance.and diverted.not⟩

theorem workingCapitalCustody_established_iff (a b : FactStatus) :
    workingCapitalCustody.expected a b = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem workingCapitalCustody_negated_iff (a b : FactStatus) :
    workingCapitalCustody.expected a b = .negated ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem workingCapitalCustody_undetermined_iff
    (a b : FactStatus) :
    workingCapitalCustody.expected a b = .undetermined ↔
      (a = .undetermined ∨ b = .undetermined) ∧
        a ≠ .negated ∧ b ≠ .established := by
  cases a <;> cases b <;> decide

theorem workingCapitalCustody_diversion_negates :
    workingCapitalCustody.expected .undetermined .established =
        .negated ∧
      workingCapitalCustody.expected .established .undetermined =
        .undetermined ∧
      workingCapitalCustody.expected .negated .undetermined =
        .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第68条执行中新政策的安排义务：增加财政收入、增加
财政支出、减少财政收入三类政策并列，任一类确立且
必须作出、需要进行预算调整两项均确立时，应当在预算
调整方案中作出安排；一类确立不因其他类未定而受阻。
「一般不制定」为原则性表述，本模型只核必须作出情形的
安排义务，不把一般情形编码为绝对禁止。 -/
@[legal_model] def newPolicyArrangement :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 68, "1"⟩,
        "在预算执行中，各级政府一般不制定新的增加财政收入或者支出的政策和措施，也不制定减少财政收入的政策和措施；必须作出并需要进行预算调整的，应当在预算调整方案中作出安排"⟩
     methods := [.literal]
     conclusion := "预算执行中必须作出并需要进行预算调整的新增收、增支或者减收政策，应当在预算调整方案中作出安排。"
     scopeNote := "只核第68条必须作出并需要调整时的安排义务；「一般不制定」的例外范围属解释问题，不编码为绝对禁止，待法学复核。"
     externalFacts := ["新政策是否增加财政收入",
       "新政策是否增加财政支出",
       "新政策是否减少财政收入",
       "该政策是否必须作出",
       "该政策是否需要进行预算调整"] },
   fun increaseRevenue increaseSpending decreaseRevenue mustMake
       needsAdjustment =>
     (((increaseRevenue.or increaseSpending).or decreaseRevenue).and
       mustMake).and needsAdjustment⟩

theorem newPolicyArrangement_established_iff
    (a b c d e : FactStatus) :
    newPolicyArrangement.expected a b c d e = .established ↔
      (a = .established ∨ b = .established ∨ c = .established) ∧
        d = .established ∧ e = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem newPolicyArrangement_negated_iff
    (a b c d e : FactStatus) :
    newPolicyArrangement.expected a b c d e = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated) ∨
        d = .negated ∨ e = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem newPolicyArrangement_undetermined_iff
    (a b c d e : FactStatus) :
    newPolicyArrangement.expected a b c d e = .undetermined ↔
      (a = .undetermined ∨ b = .undetermined ∨
          c = .undetermined ∨ d = .undetermined ∨
          e = .undetermined) ∧
        (a ≠ .negated ∨ b ≠ .negated ∨ c ≠ .negated) ∧
        d ≠ .negated ∧ e ≠ .negated ∧
        ¬((a = .established ∨ b = .established ∨
            c = .established) ∧
          d = .established ∧ e = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem newPolicyArrangement_independent_types :
    newPolicyArrangement.expected .established .undetermined
        .undetermined .established .established = .established ∧
      newPolicyArrangement.expected .undetermined .undetermined
        .established .established .established = .established ∧
      newPolicyArrangement.expected .established .established
        .established .negated .undetermined = .negated := by
  exact ⟨rfl, rfl, rfl⟩

theorem newPolicyArrangement_undetermined :
    newPolicyArrangement.expected .undetermined .negated .negated
        .established .established = .undetermined ∧
      newPolicyArrangement.expected .established .negated .negated
        .established .undetermined = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第70条预算调整决定与纠正：未经第六十九条规定的
程序，各级政府不得作出预算调整的决定；第六十九条
第7款并明示未经批准不得调整预算，故决定门控合取
程序履行与方案批准两环节，程序已履行但方案未批准
的矛盾组合不产生许可。已作出决定且门控未成立时，
纠正触发成立，应当责令其改变或者撤销。经批准的
调整方案应当严格执行。与仓内 Budget.Process.blocked
（未获批准即受阻）结论一致。 -/
@[legal_model] structure AdjustmentResult where
  decisionPermitted : FactStatus
  correctionTrigger : FactStatus
  strictExecution : FactStatus

@[legal_model] def budgetAdjustment :
    LegalModel (FactStatus → FactStatus → FactStatus →
      AdjustmentResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 70, "1"⟩,
        "经批准的预算调整方案，各级政府应当严格执行。未经本法第六十九条规定的程序，各级政府不得作出预算调整的决定"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_019", "2018-12-29", 70, "2"⟩,
       "对违反前款规定作出的决定，本级人民代表大会、本级人民代表大会常务委员会或者上级政府应当责令其改变或者撤销"⟩,
       .relatedProvision, "违反前款作出的调整决定，应当被责令改变或者撤销。"⟩,
       ⟨⟨⟨.registered "cn_05_019", "2018-12-29", 69, "7"⟩,
       "未经批准，不得调整预算"⟩,
       .relatedProvision, "第六十九条第7款明示未经批准不得调整预算，批准是决定门控的合取环节。"⟩]
     conclusion := "未经第六十九条规定的程序不得作出预算调整决定，未经批准不得调整预算；违反前款的决定应当被责令改变或者撤销；经批准的调整方案应当严格执行。"
     scopeNote := "只核第70条决定门控、纠正触发与严格执行；第六十九条调整程序内容为既有登记，不重证；责令改变与撤销之间的选择属裁量，不在本模型内。"
     externalFacts := ["预算调整是否已经第六十九条规定的程序",
       "各级政府是否已作出预算调整的决定",
       "预算调整方案是否已经批准"] },
   fun procedureFollowed decisionMade planApproved =>
     let gate := procedureFollowed.and planApproved
     ⟨gate, decisionMade.and gate.not, planApproved⟩⟩

theorem budgetAdjustment_permitted_iff (a b c : FactStatus) :
    (budgetAdjustment.expected a b c).decisionPermitted =
        .established ↔
      a = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem budgetAdjustment_permitted_negated_iff
    (a b c : FactStatus) :
    (budgetAdjustment.expected a b c).decisionPermitted =
        .negated ↔
      a = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem budgetAdjustment_permitted_undetermined_iff
    (a b c : FactStatus) :
    (budgetAdjustment.expected a b c).decisionPermitted =
        .undetermined ↔
      (a = .undetermined ∨ c = .undetermined) ∧
        a ≠ .negated ∧ c ≠ .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem budgetAdjustment_correction_iff (a b c : FactStatus) :
    (budgetAdjustment.expected a b c).correctionTrigger =
        .established ↔
      b = .established ∧ (a = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem budgetAdjustment_correction_negated_iff
    (a b c : FactStatus) :
    (budgetAdjustment.expected a b c).correctionTrigger =
        .negated ↔
      b = .negated ∨
        (a = .established ∧ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem budgetAdjustment_unapproved_not_permitted :
    (budgetAdjustment.expected .established .established
        .negated).decisionPermitted = .negated ∧
      (budgetAdjustment.expected .established .established
        .negated).correctionTrigger = .established ∧
      (budgetAdjustment.expected .established .established
        .undetermined).decisionPermitted = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem budgetAdjustment_undetermined :
    (budgetAdjustment.expected .undetermined .established
        .established).correctionTrigger = .undetermined ∧
      (budgetAdjustment.expected .established .undetermined
        .undetermined).correctionTrigger = .undetermined ∧
      (budgetAdjustment.expected .negated .established
        .negated).strictExecution = .negated ∧
      budgetAdjustment.expected .undetermined .negated
          .undetermined =
        ⟨.undetermined, .negated, .undetermined⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem budgetAdjustment_no_correction_when_gate_met
    (b : FactStatus) :
    (budgetAdjustment.expected .established b
        .established).correctionTrigger = .negated := by
  cases b <;> decide

theorem budgetAdjustment_strictExecution_eq
    (a b c : FactStatus) :
    (budgetAdjustment.expected a b c).strictExecution = c := rfl

theorem budgetAdjustment_correction_undetermined_iff
    (a b c : FactStatus) :
    (budgetAdjustment.expected a b c).correctionTrigger =
        .undetermined ↔
      (b = .established ∧ (a = .undetermined ∨ c = .undetermined) ∧
        a ≠ .negated ∧ c ≠ .negated) ∨
      (b = .undetermined ∧ ¬(a = .established ∧ c = .established)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem budgetAdjustment_approved_strict_and_negated_gate_correction :
    budgetAdjustment.expected .established .established
        .established =
      ⟨.established, .negated, .established⟩ ∧
    (budgetAdjustment.expected .negated .established
        .undetermined).correctionTrigger = .established ∧
    (budgetAdjustment.expected .undetermined .established
        .undetermined).correctionTrigger = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.Economic.Budget.DebtFundsAndAdjustment
