/-!
# 《中华人民共和国刑法》减刑与假释最低实际执行刑期及禁止假释边界核验

本模块基于现行《中华人民共和国刑法》（2023 年修正本）第七十八条、第七十九条、第八十一条，
形式化减刑后的法定最低实际执行刑期（有期徒刑/拘役/管制二分之一精确向上取整、无期徒刑十三年、
限制减刑死缓二十五年/二十年）、任意多轮减刑不突破底线不变量，以及假释时间门槛、
最高人民法院特殊核准例外与累犯/十年以上暴力性犯罪绝对禁止假释的交互边界。

- 语料来源：`corpus/criminal_law_general.md`（第 78、79、81 条）。
- 定位：现行规则正面实现核验，不新增 `SEMANTIC_FAULTS`，不修改第一期报告或 `CriminalLaw.lean`。
- 未建模范围：悔改表现/立功/重大立功/再犯罪危险与社区影响等实质裁量要件（由外部司法认定）、
  非限制减刑普通死缓减刑后的具体衔接规则、假释考验期与撤销假释（第 83–86 条）、
  以及数罪并罚后不同罪名并存时的暴力罪名剥离认定。
-/

namespace CnLaw.Semantics.CriminalCommutationParole

/-- 适用《刑法》第 78 条减刑底线与第 81 条假释规则的刑罚种类（刑期单位：整月）。 -/
inductive SentenceKind where
  | surveillance (origMonths : Nat) : SentenceKind
  | detention (origMonths : Nat) : SentenceKind
  | fixedTerm (origMonths : Nat) : SentenceKind
  | life : SentenceKind
  | deathReprieveRestrictedToLife : SentenceKind
  | deathReprieveRestrictedTo25y : SentenceKind
  deriving Repr, DecidableEq

/-- 整月算术下“不少于原判刑期二分之一”的最小合法整月数：`⌈orig / 2⌉ = (orig + 1) / 2`。
当原判刑期为奇数个月（如 15 个月）时，向下取整的 7 个月满足 `2 * 7 = 14 < 15`，
严格违反“不能少于二分之一”，二分之一是 7.5 个月，8 是达到门槛的第一个整月采样值。 -/
def ceilHalfMonths (origMonths : Nat) : Nat :=
  (origMonths + 1) / 2

/-- 《刑法》第 78 条第 2 款规定的减刑后最低实际执行刑期（单位：整月）。

法条原文（`corpus/criminal_law_general.md` 第七十八条第二款）：
“减刑以后实际执行的刑期不能少于下列期限：
（一）判处管制、拘役、有期徒刑的，不能少于原判刑期的二分之一；
（二）判处无期徒刑的，不能少于十三年；
（三）人民法院依照本法第五十条第二款规定限制减刑的死刑缓期执行的犯罪分子，
缓期执行期满后依法减为无期徒刑的，不能少于二十五年，缓期执行期满后依法减为
二十五年有期徒刑的，不能少于二十年。”

建模前提与边界：
- 13 年 = 156 个月，20 年 = 240 个月，25 年 = 300 个月；
- 管制、拘役、有期徒刑的二分之一底线按 `ceilHalfMonths` 精确满足 `2 * floor ≥ origMonths`；
- 限制减刑死缓的两档底线（25 年/20 年）均自缓期执行期满依法减刑后起算（不含 2 年缓期执行期）。
-/
def commutationFloorMonths : SentenceKind → Nat
  | .surveillance m => ceilHalfMonths m
  | .detention m => ceilHalfMonths m
  | .fixedTerm m => ceilHalfMonths m
  | .life => 156
  | .deathReprieveRestrictedToLife => 300
  | .deathReprieveRestrictedTo25y => 240

/-- 单次依法减刑后的执行刑期（对管制、拘役、有期徒刑，减刑幅度不得击穿二分之一底线）。 -/
def applyOneCommutation (origMonths currentMonths cutMonths : Nat) : Nat :=
  max (ceilHalfMonths origMonths) (currentMonths - cutMonths)

/-- 连续经历任意多轮减刑 `cuts` 后的实际执行刑期。 -/
def applyCommutationRounds (origMonths : Nat) (cuts : List Nat) : Nat :=
  cuts.foldl (fun cur cut => applyOneCommutation origMonths cur cut) origMonths

/-- 《刑法》第 81 条假释资格核验输入参数。
- `servedMonths : Option Nat`：已实际执行刑期（整月）；`none` 表示尚未开始执行或未确认已服刑期；
- `isRecidivist`：是否为累犯；
- `isEnumeratedViolentCrime`：是否因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质
  或者有组织的暴力性犯罪被判刑；
- `spcSpecialApproval`：是否存在特殊情况并经最高人民法院核准（第 81 条第 1 款但书）。
-/
structure ParoleInput where
  sentence : SentenceKind
  servedMonths : Option Nat
  isRecidivist : Bool
  isEnumeratedViolentCrime : Bool
  spcSpecialApproval : Bool
  deriving Repr, DecidableEq

/-- 判定是否触发《刑法》第 81 条第 2 款的绝对禁止假释红线。

法条原文（`corpus/criminal_law_general.md` 第八十一条第二款）：
“对累犯以及因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质或者有组织的暴力性犯罪
被判处十年以上有期徒刑、无期徒刑的犯罪分子，不得假释。”

建模前提与边界：
- “十年以上”依法含本数（`origMonths ≥ 120`）；
- 本硬性禁止条件不受第 81 条第 1 款“经最高人民法院核准”刑期例外的豁免。
-/
def isParoleAbsolutelyBarred (inp : ParoleInput) : Option Bool :=
  match inp.sentence with
  | .fixedTerm m => some (inp.isRecidivist || (inp.isEnumeratedViolentCrime && 120 ≤ m))
  | .life => some (inp.isRecidivist || inp.isEnumeratedViolentCrime)
  | _ => none

/-- Outer bounds for a verified fixed sentence (including a lawful combined
    term) that is still being executed. Its statutory basis and execution
    status at the time of assessment must be established from the judgment. -/
def activeFixedTerm (original served : Nat) : Prop :=
  6 ≤ original ∧ original ≤ 300 ∧ served < original

instance (original served : Nat) : Decidable (activeFixedTerm original served) :=
  inferInstanceAs (Decidable (6 ≤ original ∧ original ≤ 300 ∧ served < original))

/-- 《刑法》第 81 条假释的法定刑期与禁止性资格判定结果。
- `none`：适用范围之外（如管制、拘役及死缓减刑后的两类情形在本模块中仅用于第78条，不进入本模块的第81条核验，
  或 `servedMonths = none` 未提供已服刑期）；
- `some true`：满足第 81 条第 1 款时间条件（或经最高法核准豁免时间限制）且未触发第 2 款绝对禁止；
- `some false`：触发第 2 款绝对禁止，或未达法定最低执行刑期且未经最高法核准。

注意：返回 `some true` 仅表示法定刑期与禁止性红线门槛通过，不替代“确有悔改表现、没有再犯罪的危险、
考虑社区影响”等实质裁量审查。
-/
def paroleStatutoryEligible (inp : ParoleInput) : Option Bool :=
  match inp.sentence, inp.servedMonths with
  | .fixedTerm m, some s =>
      if ¬ activeFixedTerm m s then none
      else if isParoleAbsolutelyBarred inp == some true then some false
      else if inp.spcSpecialApproval then some true
      else some (2 * s ≥ m)
  | .life, some s =>
      if isParoleAbsolutelyBarred inp == some true then some false
      else if inp.spcSpecialApproval then some true
      else some (s ≥ 156)
  | _, _ => none

/-! ## 一、实质性核心锚定理（模型逻辑写错则证明必然失败） -/

/-- 【锚定理 1】整月向上取整精确性：任意实际执行月数 `actual` 满足 `actual ≥ ceilHalfMonths orig`
当且仅当精确不等式 `2 * actual ≥ orig` 成立，消除奇数月向下取整偷减半个月的边界错误。 -/
theorem ceilHalfMonths_exact_iff (orig actual : Nat) :
    actual ≥ ceilHalfMonths orig ↔ 2 * actual ≥ orig := by
  unfold ceilHalfMonths
  omega

/-- 【锚定理 2】任意多轮减刑底线不变量（列表结构归纳）：无论经过多少轮减刑、每轮减刑幅度多大，
最终实际执行刑期恒不低于 `ceilHalfMonths origMonths`（且精确满足 `2 * final ≥ origMonths`），
绝不可能通过拆分多次减刑击穿第 78 条第 2 款的二分之一底线。 -/
theorem multi_round_commutation_never_breaches_half_floor
    (origMonths : Nat) (cuts : List Nat) :
    applyCommutationRounds origMonths cuts ≥ ceilHalfMonths origMonths ∧
    2 * applyCommutationRounds origMonths cuts ≥ origMonths := by
  have hfold : ∀ (cs : List Nat) (cur : Nat),
      cur ≥ ceilHalfMonths origMonths →
      cs.foldl (fun c k => applyOneCommutation origMonths c k) cur ≥ ceilHalfMonths origMonths := by
    intro cs
    induction cs with
    | nil =>
      intro cur hcur
      exact hcur
    | cons k ks ih =>
      intro cur _
      simp only [List.foldl_cons]
      apply ih
      unfold applyOneCommutation
      omega
  have hbase : origMonths ≥ ceilHalfMonths origMonths := by
    unfold ceilHalfMonths
    omega
  have hge := hfold cuts origMonths hbase
  exact ⟨hge, (ceilHalfMonths_exact_iff origMonths _).mp hge⟩

/-- 【锚定理 3】第 81 条第 2 款绝对禁止红线凌驾于第 1 款最高法特殊核准之上：
对于累犯，或因列举暴力性犯罪被判处 10 年以上有期徒刑/无期徒刑的犯罪分子，
即使 `spcSpecialApproval = true` 且已服刑任意长，仍恒返回 `some false`（不得假释）。 -/
theorem art81_hard_bar_overrides_spc_approval
    (inp : ParoleInput) (s : Nat)
    (hServed : inp.servedMonths = some s)
    (hKind : (∃ m, inp.sentence = .fixedTerm m ∧ activeFixedTerm m s) ∨ inp.sentence = .life)
    (hBar : isParoleAbsolutelyBarred inp = some true) :
    paroleStatutoryEligible inp = some false := by
  rcases hKind with ⟨m, hm, hActive⟩ | hlife
  · simp [paroleStatutoryEligible, hm, hServed, hBar, hActive]
  · simp [paroleStatutoryEligible, hlife, hServed, hBar]

/-- 【锚定理 4】无期徒刑与限制减刑死缓的法定底线严格递增阶梯：
无期徒刑（13 年 = 156 月）< 限制减刑死缓减为 25 年有期（20 年 = 240 月）< 限制减刑死缓减为无期（25 年 = 300 月），
体现第 78 条第 2 款第（二）、（三）项对死缓限制减刑的阶梯加重。 -/
theorem art78_heavy_sentence_floor_ladder :
    commutationFloorMonths .life = 156 ∧
    commutationFloorMonths .deathReprieveRestrictedTo25y = 240 ∧
    commutationFloorMonths .deathReprieveRestrictedToLife = 300 ∧
    commutationFloorMonths .life < commutationFloorMonths .deathReprieveRestrictedTo25y ∧
    commutationFloorMonths .deathReprieveRestrictedTo25y < commutationFloorMonths .deathReprieveRestrictedToLife := by
  decide

/-- 【锚定理 5（具体数字 `decide` 数字锚）】奇数月减刑底线与多轮连续减刑抗击穿算例：
原判 15 个月有期徒刑，二分之一为 7.5 个月，达到底线的第一个整月采样为 **8 个月**（7 个月不满足 `2 * 7 ≥ 15`）；
连续 3 轮各申请减刑 4、5、6 个月后，实际执行刑期锁定在 8 个月；
原判 180 个月（15 年）连减 `[36, 36, 36]` 后锁定在 90 个月（7 年半）。 -/
theorem art78_odd_month_and_multi_round_concrete :
    ceilHalfMonths 15 = 8 ∧
    applyCommutationRounds 15 [4, 5, 6] = 8 ∧
    applyCommutationRounds 180 [36, 36, 36] = 90 := by
  decide

/-- 【锚定理 6（具体数字 `decide` 数字锚）】第 81 条暴力重罪“9 年 11 月 vs 10 年整”假释悬崖与最高法核准边界：
因列举暴力性犯罪判刑（非累犯）：
- 判处 119 个月（9 年 11 个月）：未触及 10 年红线，已服 60 个月（≥ 119/2）满足假释时间门槛（`some true`），
  已服 59 个月不满足（`some false`），经最高法核准可豁免时间门槛（`some true`）；
- 仅加重 1 个月至 120 个月（10 年整）：触发第 81 条第 2 款绝对禁止，即使已服 119 个月且经最高法核准，
  仍恒为 `some false`（不得假释）。 -/
theorem art81_violent_10y_cliff_concrete :
    paroleStatutoryEligible ⟨.fixedTerm 119, some 60, false, true, false⟩ = some true ∧
    paroleStatutoryEligible ⟨.fixedTerm 119, some 59, false, true, false⟩ = some false ∧
    paroleStatutoryEligible ⟨.fixedTerm 119, some 59, false, true, true⟩ = some true ∧
    paroleStatutoryEligible ⟨.fixedTerm 120, some 119, false, true, true⟩ = some false ∧
    paroleStatutoryEligible ⟨.life, some 156, false, false, false⟩ = some true ∧
    paroleStatutoryEligible ⟨.life, some 155, false, false, false⟩ = some false := by
  decide

/-! ## 二、边界与规格刻画定理（覆盖 `Option.none` 与非适用刑种，不包装为独立缺陷） -/

/-- 未提供已服刑期（`servedMonths = none`）时，假释资格函数返回 `none`，不默认按 0 个月误判。 -/
theorem parole_none_when_served_missing (s : SentenceKind) (rec viol spc : Bool) :
    paroleStatutoryEligible ⟨s, none, rec, viol, spc⟩ = none := by
  cases s <;> rfl

/-- 管制与拘役不属于第 81 条第 1 款规定的假释适用刑种，返回 `none`。 -/
theorem parole_none_for_surveillance_and_detention (m : Nat) (served : Option Nat) (rec viol spc : Bool) :
    paroleStatutoryEligible ⟨.surveillance m, served, rec, viol, spc⟩ = none ∧
    paroleStatutoryEligible ⟨.detention m, served, rec, viol, spc⟩ = none := by
  cases served <;> exact ⟨rfl, rfl⟩

/-- 非累犯、非 10 年以上暴力重罪的有期徒刑犯，经最高法特殊核准后可不受“二分之一”执行刑期限制。 -/
theorem art81_spc_waives_time_when_not_barred (m s : Nat)
    (hActive : activeFixedTerm m s)
    (hNotBar : isParoleAbsolutelyBarred ⟨.fixedTerm m, some s, false, false, true⟩ = some false) :
    paroleStatutoryEligible ⟨.fixedTerm m, some s, false, false, true⟩ = some true := by
  simp [paroleStatutoryEligible, hNotBar, hActive]

/-- 任意累犯无论原判有期徒刑长短（即使不足 10 年），均触发第 81 条第 2 款绝对禁止假释。 -/
theorem art81_recidivist_always_barred (m s : Nat) (viol spc : Bool) (hActive : activeFixedTerm m s) :
    paroleStatutoryEligible ⟨.fixedTerm m, some s, true, viol, spc⟩ = some false := by
  simp [paroleStatutoryEligible, isParoleAbsolutelyBarred, hActive]

theorem parole_outside_active_term (original served : Nat) (rec violent special : Bool)
    (h : ¬ activeFixedTerm original served) :
    paroleStatutoryEligible ⟨.fixedTerm original, some served, rec, violent, special⟩ = none := by
  simp [paroleStatutoryEligible, h]

theorem parole_input_boundary_examples :
    paroleStatutoryEligible ⟨.fixedTerm 0, some 0, false, false, true⟩ = none ∧
    paroleStatutoryEligible ⟨.fixedTerm 12, some 12, false, false, true⟩ = none ∧
    paroleStatutoryEligible ⟨.fixedTerm 12, some 13, false, false, true⟩ = none ∧
    paroleStatutoryEligible ⟨.deathReprieveRestrictedToLife, some 300, true, true, true⟩ = none ∧
    isParoleAbsolutelyBarred ⟨.deathReprieveRestrictedTo25y, some 240, true, true, true⟩ = none := by
  decide

end CnLaw.Semantics.CriminalCommutationParole
