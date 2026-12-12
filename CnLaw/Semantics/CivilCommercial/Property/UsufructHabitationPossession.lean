/-!
# 《民法典》物权编用益物权期限、居住权设立消灭及占有 1 年除斥期间

基于 `corpus/civil_code_property.md` 第二百三十五、三百三十二、三百五十九、三百六十六至三百七十一条及
第四百六十二条，形式化用益物权与占有保护的四组核心法定边界：
1. 农村土地承包经营权法定年限阶梯（第 332 条）：耕地 30 年、草地 30–50 年、林地 30–70 年；
2. 建设用地使用权届满续期二分（第 359 条）：住宅建设用地使用权届满自动续期，非住宅依法办理；
3. 居住权设立、处分限制、消灭与先抵后居/先居后抵登记顺位（第 367–370 条）：书面合同加登记设立，不得转让或继承（强制禁止，不可意定排除），一般不得出租（另有约定除外），期限届满或居住权人死亡消灭；
4. 占有返还原物请求权 1 年除斥期间（第 462 条第 2 款，以 365 日建模）与所有权人返还原物请求权（第 235 条）的根本区分：占有返还请求权不因中止/中断事由延长，届满 1 年绝对消灭。

## 建模边界（未建模范围）
- 住宅建设用地自动续期费用的缴纳或减免标准、非住宅建设用地续期具体审批程序（第 359 条）属行政法规层面；
- 以遗嘱方式设立居住权（第 371 条）的遗嘱效力审查与居住权注销登记行政程序不在本模块内；
- “一年”按平年 365 日建模，且排除妨害、消除危险与损害赔偿请求权（第 462 条第 1 款）及所有权人主张返还时的时效/善意取得抗辩属独立审查事项。
-/

namespace CnLaw.Semantics.UsufructHabitationPossession

/-- 农村土地承包类型（第 332 条）。 -/
inductive RuralLandKind where
  | arable
  | grassland
  | forest
  deriving Repr, DecidableEq

/-- 《民法典》第三百三十二条：
"耕地的承包期为三十年。草地的承包期为三十年至五十年。林地的承包期为三十年至七十年。"

校验约定承包年限（年）是否落入法定区间。 -/
def isValidRuralContractTerm (kind : RuralLandKind) (years : Nat) : Bool :=
  match kind with
  | .arable => decide (years = 30)
  | .grassland => decide (30 ≤ years ∧ years ≤ 50)
  | .forest => decide (30 ≤ years ∧ years ≤ 70)

/-- 建设用地用途类型（第 359 条）。 -/
inductive ConstructionLandKind where
  | residential
  | nonResidential
  deriving Repr, DecidableEq

/-- 建设用地使用权届满续期结果。 -/
inductive LandRenewalOutcome where
  | autoRenewed
  | statutoryProcedureRequired
  deriving Repr, DecidableEq

/-- 《民法典》第三百五十九条：
"住宅建设用地使用权期限届满的，自动续期。续期费用的缴纳或者减免，依照法律、行政法规的规定办理。
非住宅建设用地使用权期限届满后的续期，依照法律规定办理。" -/
def evaluateConstructionLandRenewal (kind : ConstructionLandKind) : LandRenewalOutcome :=
  match kind with
  | .residential => .autoRenewed
  | .nonResidential => .statutoryProcedureRequired

/-- 居住权设立与存续状态输入（第 367–370 条）。 -/
structure HabitationRightCase where
  /-- 是否订立书面居住权合同（第 367 条）。 -/
  writtenContract : Bool
  /-- 居住权登记日，`none` 表示尚未办理居住权登记（第 368 条）。 -/
  registeredDay : Option Nat
  /-- 约定居住期限届满日，`none` 表示终身居住权（无固定届满日）。 -/
  termEndDay : Option Nat
  /-- 当事人是否另行约定允许出租该住宅（第 369 条但书）。 -/
  leasePermittedByAgreement : Bool
  /-- 当事人是否试图约定允许转让或继承居住权（第 369 条前段强制禁止，约定无效）。 -/
  attemptedTransferOrInheritClause : Bool
  /-- 居住权人是否已死亡（第 370 条）。 -/
  holderDeceased : Bool
  /-- 查询日。 -/
  queryDay : Nat
  deriving Repr, DecidableEq

/-- 《民法典》第三百六十八、三百七十条：
"第三百六十八条 居住权无偿设立，但是当事人另有约定的除外。设立居住权的，应当向登记机构申请居住权登记。居住权自登记时设立。"
"第三百七十条 居住权期限届满或者居住权人死亡的，居住权消灭。" -/
def isHabitationActive (h : HabitationRightCase) : Bool :=
  if !h.writtenContract || h.holderDeceased then
    false
  else
    match h.registeredDay with
    | none => false
    | some regDay =>
        if h.queryDay < regDay then
          false
        else
          match h.termEndDay with
          | none => true
          | some endDay => decide (h.queryDay ≤ endDay)

/-- 《民法典》第三百六十九条：
"居住权不得转让、继承。设立居住权的住宅不得出租，但是当事人另有约定的除外。"

返回 `(canTransferOrInherit, canLease)`。 -/
def habitationDispositionPermissions (h : HabitationRightCase) : Bool × Bool :=
  if isHabitationActive h then
    (false, h.leasePermittedByAgreement)
  else
    (false, false)

/-- 居住权与抵押权登记顺位比较结果（按登记日先后：先居后抵 vs 先抵后居）。 -/
inductive HabitationMortgagePriority where
  | habitationSurvivesMortgage
  | mortgagePrevailsOverHabitation
  | undeterminedSameDayOrBothUnregistered
  deriving Repr, DecidableEq

/-- 同一住宅上居住权登记日与抵押权登记日的顺位判定：
- 仅一方已登记时，已登记方优先；
- 双方均已登记时，登记在先者优先（先居后抵则居住权对抗抵押权实现；先抵后居则抵押权不受在后居住权影响）；
- 同日登记或均未登记返回 `undeterminedSameDayOrBothUnregistered`。 -/
def compareHabitationAndMortgage
    (habRegDay mortRegDay : Option Nat) : HabitationMortgagePriority :=
  match habRegDay, mortRegDay with
  | some h, some m =>
      if h < m then .habitationSurvivesMortgage
      else if m < h then .mortgagePrevailsOverHabitation
      else .undeterminedSameDayOrBothUnregistered
  | some _, none => .habitationSurvivesMortgage
  | none, some _ => .mortgagePrevailsOverHabitation
  | none, none => .undeterminedSameDayOrBothUnregistered

/-- 《民法典》第四百六十二条第二款占有返还原物请求权 1 年除斥期间判定（1 年按 365 日计）：
"占有人返还原物的请求权，自侵占发生之日起一年内未行使的，该请求权消灭。"

除斥期间不适用中止、中断或延长，故 `claimedSuspensionDays` 参数恒不延长截止日。 -/
def isPossessionRecoveryAlive
    (dispossessionDay : Nat) (claimDay : Option Nat) (_claimedSuspensionDays : Nat) : Bool :=
  match claimDay with
  | none => false
  | some c => decide (dispossessionDay ≤ c ∧ c ≤ dispossessionDay + 365)

/-- 《民法典》第二百三十五条所有权人返还原物请求权不受第 462 条第 2 款 1 年除斥期间消灭。 -/
def isOwnerVindicationBarredByArt462
    (_dispossessionDay : Nat) (_claimDay : Nat) : Bool :=
  false

/-! ### 核心核验定理 -/

/-- 定理 1（第 332 条承包年限阶梯与第 359 条续期二分具体算例）：
耕地仅 30 年合法（29/31 均不合法），草地 50 年合法而 51 年不合法，林地 70 年合法而 71 年不合法；
住宅建设用地届满自动续期，非住宅依法办理。 -/
theorem art332_art359_usufruct_terms_and_renewal_concrete :
    isValidRuralContractTerm .arable 30 = true ∧
    isValidRuralContractTerm .arable 31 = false ∧
    isValidRuralContractTerm .grassland 50 = true ∧
    isValidRuralContractTerm .grassland 51 = false ∧
    isValidRuralContractTerm .forest 70 = true ∧
    isValidRuralContractTerm .forest 71 = false ∧
    evaluateConstructionLandRenewal .residential = .autoRenewed ∧
    evaluateConstructionLandRenewal .nonResidential = .statutoryProcedureRequired := by
  decide

/-- 定理 2（第 332 条承包年限包含阶梯）：任意合法耕地年限必满足草地年限区间，
任意合法草地年限必满足林地年限区间。 -/
theorem art332_rural_term_inclusion_ladder (y : Nat) :
    (isValidRuralContractTerm .arable y = true → isValidRuralContractTerm .grassland y = true) ∧
    (isValidRuralContractTerm .grassland y = true → isValidRuralContractTerm .forest y = true) := by
  constructor <;> simp [isValidRuralContractTerm] <;> omega

/-- 定理 3（第 368 条未登记 `none` 分支）：未办理居住权登记（`registeredDay = none`）时，
即便订立书面合同，居住权恒未设立。 -/
theorem art368_unregistered_habitation_never_active
    (h : HabitationRightCase) (hNone : h.registeredDay = none) :
    isHabitationActive h = false := by
  unfold isHabitationActive
  rw [hNone]
  split <;> rfl

/-- 定理 4（第 369 条不得转让/继承的绝对强制性）：无论当事人是否试图在合同中约定允许转让或继承，
居住权可转让/可继承标志恒为 `false`。 -/
theorem art369_transfer_and_inheritance_always_prohibited (h : HabitationRightCase) :
    (habitationDispositionPermissions h).1 = false := by
  unfold habitationDispositionPermissions
  split <;> rfl

/-- 定理 5（第 370 条死亡与届满消灭）：居住权人死亡时，无论是否仍在约定期限内或是否为终身居住权，
居住权恒消灭。 -/
theorem art370_death_always_extinguishes_habitation
    (h : HabitationRightCase) (hDead : h.holderDeceased = true) :
    isHabitationActive h = false := by
  simp [isHabitationActive, hDead]

/-- 定理 6（居住权期限届满与出租但书及先抵后居/先居后抵具体算例）：
第 100 日登记、第 500 日届满的居住权，第 500 日仍有效（无出租约定时不可出租、有出租约定时可出租），
第 501 日消灭；第 100 日居住权对抗第 200 日抵押权，而第 50 日抵押权优先于第 100 日居住权。 -/
theorem art368_to_370_habitation_and_mortgage_priority_concrete :
    let hNoLease : HabitationRightCase := ⟨true, some 100, some 500, false, true, false, 500⟩
    let hWithLease : HabitationRightCase := ⟨true, some 100, some 500, true, true, false, 500⟩
    let hExpired : HabitationRightCase := ⟨true, some 100, some 500, true, true, false, 501⟩
    isHabitationActive hNoLease = true ∧
    habitationDispositionPermissions hNoLease = (false, false) ∧
    habitationDispositionPermissions hWithLease = (false, true) ∧
    isHabitationActive hExpired = false ∧
    compareHabitationAndMortgage (some 100) (some 200) = .habitationSurvivesMortgage ∧
    compareHabitationAndMortgage (some 100) (some 50) = .mortgagePrevailsOverHabitation ∧
    compareHabitationAndMortgage none (some 50) = .mortgagePrevailsOverHabitation := by
  decide

/-- 定理 7（居住权与抵押权顺位无 `none` 反转与严格登记日序）：
先登记的居住权恒对抗在后抵押权，先登记的抵押权恒优先于在后居住权。 -/
theorem habitation_mortgage_strict_registration_order (h m : Nat) :
    (h < m → compareHabitationAndMortgage (some h) (some m) = .habitationSurvivesMortgage) ∧
    (m < h → compareHabitationAndMortgage (some h) (some m) = .mortgagePrevailsOverHabitation) := by
  constructor
  · intro hlt
    simp [compareHabitationAndMortgage, hlt]
  · intro hlt
    have hnot : ¬ (h < m) := by omega
    simp [compareHabitationAndMortgage, hnot, hlt]

/-- 定理 8（第 462 条第 2 款 1 年除斥期间不适用中止/中断延长）：
无论主张多少天中止/中断事由 `s`，只要超过侵占发生日 365 日，占有返还原物请求权恒绝对消灭。 -/
theorem art462_exclusion_period_immune_to_suspension
    (disp claim s : Nat) (hOver : claim > disp + 365) :
    isPossessionRecoveryAlive disp (some claim) s = false := by
  have hNotLe : ¬ (claim ≤ disp + 365) := by omega
  simp [isPossessionRecoveryAlive, hNotLe]

/-- 定理 9（第 462 条第 2 款 `claimDay = none` 未行使分支）：未提出返还请求（`none`）恒为 `false`。 -/
theorem art462_none_claim_not_alive (disp s : Nat) :
    isPossessionRecoveryAlive disp none s = false := by
  rfl

/-- 定理 10（第 462 条第 2 款第 365 vs 366 日断崖与第 235 条对比具体算例）：
第 100 日发生侵占时，第 465 日占有返还请求权仍存续；第 466 日即便主张 100 天中止仍绝对消灭，
但所有权人依第 235 条的返还原物请求权不受该 1 年除斥期间消灭。 -/
theorem art462_vs_art235_one_year_cliff_concrete :
    isPossessionRecoveryAlive 100 (some 465) 0 = true ∧
    isPossessionRecoveryAlive 100 (some 466) 100 = false ∧
    isOwnerVindicationBarredByArt462 100 466 = false := by
  decide

end CnLaw.Semantics.UsufructHabitationPossession
