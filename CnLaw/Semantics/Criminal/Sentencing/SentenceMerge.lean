import CnLaw.Semantics.Criminal.Sentencing.FixedTermCombination

/-!
# 刑法总则：漏罪“先并后减”与新罪“先减后并”并罚区间核验（第 70、71 条）

本模块基于 `corpus/criminal_law_general.md` 与已建立的 `CnLaw.Semantics.CriminalLaw`
（第 69 条分档上限 `art69CapMonths`），对判决宣告以后、刑罚执行完毕以前发现漏罪（第 70 条）
与又犯新罪（第 71 条）的两类普通有期徒刑并罚区间进行精确整月建模与比较证明。

## 建模前提与显式假设
1. 时间单位为整月；原判刑期 `priorMonths` 限定于 `[6, 240]`（涵盖第 45 条普通有期徒刑及不超过
   20 年的原判决定执行刑期），漏罪或新罪单罪宣告刑 `additionalMonths` 限定于第 45 条普通有期徒刑
   `[6, 180]`。
   原判已数罪并罚时，本模型选择以既定执行刑作为单一输入，分别用它与余刑计算第 70、71 条的分档。
   另一解释按原判各罪宣告刑取数，需另给各罪刑期。两种输入的区别在原判执行刑不超过 20 年时也存在。
   解释讨论见[袁国何《数罪并罚后再犯新罪的罪刑失衡及其教义学出路》](https://www.shupl.edu.cn/xbbjb/2019/1022/c2265a65095/page.htm)。
2. 已执行刑期参数 `servedMonths : Option Nat` 区分 `none`（明确尚未开始执行，
   有效已执行月数为 `0`）与 `some s`（已执行 `s` 个月），且须满足 `s < priorMonths`。
   第 70 条考察发现漏罪之时，第 71 条考察实施新罪之时。计算只取一个已执行月数，限于事件与刑期核算采用同一已服月数的情形。
   两时点之间又执行了刑罚，或刑期含不足一月的天数，应另行核算。
3. 本模型刻画上述输入口径下的剩余执行区间及累计总服刑区间，法院在区间内酌定具体刑期由外部确定。

## 未建模事项清单（明确排除在范围外）
- 原判执行刑超过 20 年的输入，以及按原判各罪宣告刑重新并罚的解释方案；
- 同时发现数个漏罪、同时犯数个新罪，或漏罪与新罪交织的复合情形；
- 死刑、无期徒刑、拘役、管制及异种主刑并罚（第 69 条第 1–2 款）、附加刑（第 69 条第 3 款）；
- 先行羁押折抵（第 47 条）、减刑与假释（第 78–81 条）。

## 定理分类（反空洞锚定理 vs 规格刻画定理）
- **实质反空洞锚定理（6 条，模型错则定理必挂）**：
  1. `art71_total_lower_ge_art70`（全称量化：新罪“先减后并”实际总服刑下限恒不低于漏罪“先并后减”，且在 `s > 0 ∧ p - s < q` 时严格更高）
  2. `art71_total_upper_ge_art70_when_no_threshold_drop`（全称量化：未触发 35 年→20 年跨档回落或已服刑满 5 年时，新罪总服刑上限恒不低于漏罪）
  3. `art71_total_upper_strictly_below_art70_inversion`（全称量化：当 `p + q ≥ 420` 且已服刑 `0 < s < 60` 使 `p - s + q < 420` 跌落 35 年门槛时，本模型第 71 条实际总服刑上限严格低于第 70 条，精确刻画“先减后并反低于先并后减”的 35 年跨档边界）
  4. `art70_vs_art71_concrete_exceeds_cap`（`decide` 具体数字锚 #1，零公理：15 年已服 10 年再加 15 年，漏罪总刑期封顶 `[180, 240]` 月，新罪剩余刑期上限 20 年，加上已服刑期后累计为 `[300, 360]` 月）
  5. `art70_vs_art71_concrete_35y_inversion`（`decide` 具体数字锚 #2，零公理：20 年已服 1 年再加 15 年，漏罪合计满 35 年触发 25 年上限得总刑期 `[240, 300]` 月，新罪剩余 19 年加 15 年仅 34 年回落至 20 年上限得总刑期 `[240, 252]` 月，上限反低 48 个月）
  6. `art70_vs_art71_concrete_boundary_and_none`（`decide` 具体数字锚 #3，零公理：20 年已服 5 年精确持平点 `[240, 300]`、`servedMonths = none` 一致性及已执行完毕返回 `none`）
- **规格刻画定理（5 条，不包装成“发现”）**：
  `art70_none_when_served_ge_prior`、`art71_none_when_served_ge_prior`、
  `art70_art71_agree_when_unserved`、`art70_outcome_well_formed`、`art71_outcome_well_formed`。
-/

namespace CnLaw.Semantics.CriminalSentenceMerge

open CnLaw.Semantics.CriminalLaw

/-- 并罚区间输出：分别记录新判决后尚须执行的剩余刑期闭区间，以及“已执行 + 剩余执行”的实际总服刑闭区间（单位：月）。 -/
structure MergeOutcome where
  remainingRange : SentenceRange
  totalActualRange : SentenceRange
  deriving Repr, DecidableEq

/--
将可选的已执行刑期参数 `Option Nat` 解包为有效已执行月数：
- `none` 表示判决宣告后明确尚未开始执行，按 `0` 个月计；
- `some s` 表示已执行 `s` 个月。
仅用于与 `priorMonths` 做合法性校验（`s < priorMonths`）及减法/加法，不参与 `min` 下限截断。
-/
def effectiveServedMonths (servedMonths : Option Nat) : Nat :=
  servedMonths.getD 0

private def validMergeInput (priorMonths : Nat) (servedMonths : Option Nat) (additionalMonths : Nat) : Bool :=
  let s := effectiveServedMonths servedMonths
  decide (6 ≤ priorMonths ∧ priorMonths ≤ 240 ∧
          6 ≤ additionalMonths ∧ additionalMonths ≤ 180 ∧
          s < priorMonths)

/--
第 70 条漏罪“先并后减”并罚区间计算（单位：月）。如原判已有数罪，本函数采用既定执行刑口径。
- 逐字依据《中华人民共和国刑法》第七十条（`corpus/criminal_law_general.md`）：
  “判决宣告以后，刑罚执行完毕以前，发现被判刑的犯罪分子在判决宣告以前还有其他罪没有判决的，应当对新发现的罪作出判决，把前后两个判决所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。已经执行的刑期，应当计算在新判决决定的刑期以内。”
- 规则映射：先按第 69 条第 1 款合并 `priorMonths` 与 `omittedMonths`（下限 `max p q`，上限
  `min (p + q) (art69CapMonths (p + q))`），再从中扣除已执行刑期 `s` 得到剩余执行区间；
  实际总服刑区间等于合并后决定执行区间。
- 显式假设与边界：仅在 `6 ≤ priorMonths ≤ 240`、`6 ≤ omittedMonths ≤ 180` 且 `s < priorMonths` 时
  返回 `some`，否则返回 `none`。
-/
def art70OmittedCrimeMerge
    (priorMonths : Nat) (servedMonths : Option Nat) (omittedMonths : Nat) : Option MergeOutcome :=
  if validMergeInput priorMonths servedMonths omittedMonths then
    let s := effectiveServedMonths servedMonths
    let totalSum := priorMonths + omittedMonths
    let combinedLower := max priorMonths omittedMonths
    let combinedUpper := min totalSum (art69CapMonths totalSum)
    some {
      remainingRange := ⟨combinedLower - s, combinedUpper - s⟩
      totalActualRange := ⟨combinedLower, combinedUpper⟩
    }
  else none

/--
第 71 条新罪“先减后并”并罚区间计算（单位：月）。如原判已有数罪，本函数从既定执行刑计算余刑及分档。
- 逐字依据《中华人民共和国刑法》第七十一条（`corpus/criminal_law_general.md`）：
  “判决宣告以后，刑罚执行完毕以前，被判刑的犯罪分子又犯罪的，应当对新犯的罪作出判决，把前罪没有执行的刑罚和后罪所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。”
- 规则映射：先计算前罪尚未执行的刑期 `rem = priorMonths - s`，再按第 69 条第 1 款将 `rem` 与
  `newMonths` 合并（剩余执行下限 `max rem q`，剩余执行上限 `min (rem + q) (art69CapMonths (rem + q))`）；
  实际总服刑区间为已执行刑期 `s` 加上剩余执行区间。
- 显式假设与边界：仅在 `6 ≤ priorMonths ≤ 240`、`6 ≤ newMonths ≤ 180` 且 `s < priorMonths` 时
  返回 `some`，否则返回 `none`。
-/
def art71NewCrimeMerge
    (priorMonths : Nat) (servedMonths : Option Nat) (newMonths : Nat) : Option MergeOutcome :=
  if validMergeInput priorMonths servedMonths newMonths then
    let s := effectiveServedMonths servedMonths
    let rem := priorMonths - s
    let remSum := rem + newMonths
    let remLower := max rem newMonths
    let remUpper := min remSum (art69CapMonths remSum)
    some {
      remainingRange := ⟨remLower, remUpper⟩
      totalActualRange := ⟨s + remLower, s + remUpper⟩
    }
  else none

/-! ### 规格刻画定理（`Option.none` 分支、无已服刑一致性与区间良构性） -/

/-- [规格刻画 / `Option.none` 分支] 已执行刑期达到或超过原判刑期时，本模型返回 `none`。 -/
theorem art70_none_when_served_ge_prior
    (priorMonths s omittedMonths : Nat) (h : priorMonths ≤ s) :
    art70OmittedCrimeMerge priorMonths (some s) omittedMonths = none := by
  unfold art70OmittedCrimeMerge validMergeInput effectiveServedMonths
  have hfalse : decide (6 ≤ priorMonths ∧ priorMonths ≤ 240 ∧
      6 ≤ omittedMonths ∧ omittedMonths ≤ 180 ∧ s < priorMonths) = false := by
    simp only [decide_eq_false_iff_not]
    omega
  simp [hfalse]

/-- [规格刻画 / `Option.none` 分支] 已执行刑期达到或超过原判刑期时，本模型返回 `none`。 -/
theorem art71_none_when_served_ge_prior
    (priorMonths s newMonths : Nat) (h : priorMonths ≤ s) :
    art71NewCrimeMerge priorMonths (some s) newMonths = none := by
  unfold art71NewCrimeMerge validMergeInput effectiveServedMonths
  have hfalse : decide (6 ≤ priorMonths ∧ priorMonths ≤ 240 ∧
      6 ≤ newMonths ∧ newMonths ≤ 180 ∧ s < priorMonths) = false := by
    simp only [decide_eq_false_iff_not]
    omega
  simp [hfalse]

/-- [规格刻画 / `servedMonths = none` 分支] 判决宣告后尚未开始执行（`servedMonths = none`）时，第 70 条与第 71 条并罚结果完全一致。 -/
theorem art70_art71_agree_when_unserved (priorMonths additionalMonths : Nat) :
    art70OmittedCrimeMerge priorMonths none additionalMonths =
    art71NewCrimeMerge priorMonths none additionalMonths := by
  unfold art70OmittedCrimeMerge art71NewCrimeMerge validMergeInput effectiveServedMonths
  split <;> simp

/-- [规格刻画] 第 70 条有效输出的剩余区间与总服刑区间非空，总服刑等于已执行加剩余，且总上限不超过 `art69CapMonths (p + q)`。 -/
theorem art70_outcome_well_formed
    {p q : Nat} {sOpt : Option Nat} {out : MergeOutcome}
    (h : art70OmittedCrimeMerge p sOpt q = some out) :
    1 ≤ out.remainingRange.lowerMonths ∧
    out.remainingRange.lowerMonths ≤ out.remainingRange.upperMonths ∧
    out.totalActualRange.lowerMonths = effectiveServedMonths sOpt + out.remainingRange.lowerMonths ∧
    out.totalActualRange.upperMonths = effectiveServedMonths sOpt + out.remainingRange.upperMonths ∧
    out.totalActualRange.upperMonths ≤ art69CapMonths (p + q) := by
  unfold art70OmittedCrimeMerge at h
  split at h
  · rename_i hvalid
    simp only [validMergeInput, decide_eq_true_eq] at hvalid
    cases h
    dsimp only
    unfold art69CapMonths
    split <;> omega
  · contradiction

/-- [规格刻画] 第 71 条有效输出的剩余区间与总服刑区间非空，总服刑等于已执行加剩余，且剩余上限不超过 `art69CapMonths (p - s + q)`。 -/
theorem art71_outcome_well_formed
    {p q : Nat} {sOpt : Option Nat} {out : MergeOutcome}
    (h : art71NewCrimeMerge p sOpt q = some out) :
    1 ≤ out.remainingRange.lowerMonths ∧
    out.remainingRange.lowerMonths ≤ out.remainingRange.upperMonths ∧
    out.totalActualRange.lowerMonths = effectiveServedMonths sOpt + out.remainingRange.lowerMonths ∧
    out.totalActualRange.upperMonths = effectiveServedMonths sOpt + out.remainingRange.upperMonths ∧
    out.remainingRange.upperMonths ≤ art69CapMonths (p - effectiveServedMonths sOpt + q) := by
  unfold art71NewCrimeMerge at h
  split at h
  · rename_i hvalid
    simp only [validMergeInput, decide_eq_true_eq] at hvalid
    cases h
    dsimp only
    unfold art69CapMonths
    split <;> omega
  · contradiction

/-! ### 实质反空洞锚定理（模型错则定理必挂） -/

/--
[反空洞锚定理 #1] **实际总服刑下限单调支配**：
在上述执行刑口径及输入范围内，第 71 条（先减后并）的实际总服刑下限恒不低于第 70 条（先并后减）；
且只要已服刑 `s > 0` 并满足 `p - s < q`（前罪余刑短于新罪刑期），第 71 条的总服刑下限严格高于第 70 条。
-/
theorem art71_total_lower_ge_art70
    {p q : Nat} {sOpt : Option Nat} {o70 o71 : MergeOutcome}
    (h70 : art70OmittedCrimeMerge p sOpt q = some o70)
    (h71 : art71NewCrimeMerge p sOpt q = some o71) :
    o70.totalActualRange.lowerMonths ≤ o71.totalActualRange.lowerMonths ∧
    (0 < effectiveServedMonths sOpt → p - effectiveServedMonths sOpt < q →
      o70.totalActualRange.lowerMonths < o71.totalActualRange.lowerMonths) := by
  unfold art70OmittedCrimeMerge at h70
  unfold art71NewCrimeMerge at h71
  split at h70
  · split at h71
    · rename_i hvalid1 hvalid2
      simp only [validMergeInput, decide_eq_true_eq] at hvalid1 hvalid2
      cases h70
      cases h71
      dsimp only
      omega
    · contradiction
  · contradiction

/--
[反空洞锚定理 #2] **非跨档回落情形下的总服刑上限支配**：
在上述执行刑口径及输入范围内，若未发生“总和跌落 35 年（420 月）分档门槛且已服刑不足 5 年（60 月）”的跨档回落
（即 `p + q < 420`、或 `p - s + q ≥ 420`、或 `60 ≤ s`），则第 71 条的实际总服刑上限恒不低于第 70 条。
-/
theorem art71_total_upper_ge_art70_when_no_threshold_drop
    {p q : Nat} {sOpt : Option Nat} {o70 o71 : MergeOutcome}
    (h70 : art70OmittedCrimeMerge p sOpt q = some o70)
    (h71 : art71NewCrimeMerge p sOpt q = some o71)
    (hnoDrop : p + q < 420 ∨ 420 ≤ p - effectiveServedMonths sOpt + q ∨ 60 ≤ effectiveServedMonths sOpt) :
    o70.totalActualRange.upperMonths ≤ o71.totalActualRange.upperMonths := by
  unfold art70OmittedCrimeMerge at h70
  unfold art71NewCrimeMerge at h71
  split at h70
  · split at h71
    · rename_i hvalid1 hvalid2
      simp only [validMergeInput, decide_eq_true_eq] at hvalid1 hvalid2
      cases h70
      cases h71
      dsimp only
      unfold art69CapMonths
      split <;> split <;> omega
    · contradiction
  · contradiction

/--
[反空洞锚定理 #3] **35 年分档跨档回落导致的上界倒挂边界**：
在上述执行刑口径下，当原判执行刑与追加单罪刑期之和满 35 年（`420 ≤ p + q`），但已服刑月数 `0 < s < 60`（不足 5 年）使得
“前罪余刑 + 新罪”跌落 35 年分档线（`p - s + q < 420`）时，第 70 条按 25 年（300 月）封顶，
而本模型第 71 条的剩余并罚上限回落至 20 年（240 月），导致第 71 条实际总服刑上限 `s + 240`
**严格低于**第 70 条实际总服刑上限 `300`。
-/
theorem art71_total_upper_strictly_below_art70_inversion
    {p q s : Nat} {o70 o71 : MergeOutcome}
    (h70 : art70OmittedCrimeMerge p (some s) q = some o70)
    (h71 : art71NewCrimeMerge p (some s) q = some o71)
    (hge420 : 420 ≤ p + q)
    (hdrop : p - s + q < 420)
    (hs : 0 < s ∧ s < 60) :
    o71.totalActualRange.upperMonths = s + 240 ∧
    o70.totalActualRange.upperMonths = 300 ∧
    o71.totalActualRange.upperMonths < o70.totalActualRange.upperMonths := by
  unfold art70OmittedCrimeMerge at h70
  unfold art71NewCrimeMerge at h71
  split at h70
  · split at h71
    · rename_i hvalid1 hvalid2
      simp only [validMergeInput, effectiveServedMonths, Option.getD_some] at hvalid1 hvalid2
      cases h70
      cases h71
      dsimp only [effectiveServedMonths, Option.getD_some]
      unfold art69CapMonths
      split <;> split <;> omega
    · contradiction
  · contradiction

/--
[反空洞锚定理 #4 / `decide` 具体数字锚 #1] **剩余并罚刑期与累计总服刑上限算例**：
原判 15 年（180 月），已执行 10 年（120 月），另判 15 年（180 月）：
- 第 70 条（漏罪先并后减）：剩余执行 `[60, 120]` 月（5–10 年），实际总服刑 `[180, 240]` 月（15–20 年，封顶 20 年）；
- 第 71 条（新罪先减后并）：剩余执行 `[180, 240]` 月（15–20 年），实际总服刑 `[300, 360]` 月（25–30 年，由已执行 10 年加上剩余刑期得到）。
-/
theorem art70_vs_art71_concrete_exceeds_cap :
    art70OmittedCrimeMerge 180 (some 120) 180 =
      some { remainingRange := ⟨60, 120⟩, totalActualRange := ⟨180, 240⟩ } ∧
    art71NewCrimeMerge 180 (some 120) 180 =
      some { remainingRange := ⟨180, 240⟩, totalActualRange := ⟨300, 360⟩ } := by
  decide

/--
[反空洞锚定理 #5 / `decide` 具体数字锚 #2] **35 年分档回落上界倒挂算例**：
取原判既定执行刑 20 年（240 月），已执行 1 年（12 月），另判 15 年（180 月）：
- 第 70 条（漏罪先并后减）：`240 + 180 = 420` 月满 35 年，触发 25 年上限 → 剩余 `[228, 288]` 月，实际总服刑 `[240, 300]` 月（20–25 年）；
- 第 71 条（新罪先减后并）：余刑 `228 + 180 = 408 < 420` 月跌落 35 年线，回落 20 年上限 → 剩余 `[228, 240]` 月，实际总服刑 `[240, 252]` 月（20–21 年），
  实际总服刑上限比第 70 条低 48 个月（4 年）。
-/
theorem art70_vs_art71_concrete_35y_inversion :
    art70OmittedCrimeMerge 240 (some 12) 180 =
      some { remainingRange := ⟨228, 288⟩, totalActualRange := ⟨240, 300⟩ } ∧
    art71NewCrimeMerge 240 (some 12) 180 =
      some { remainingRange := ⟨228, 240⟩, totalActualRange := ⟨240, 252⟩ } := by
  decide

/--
[反空洞锚定理 #6 / `decide` 具体数字锚 #3] **5 年持平边界、`none` 未服刑分支与执行完毕越界拒绝**：
1. 原判 20 年（240 月）、已服刑恰好 5 年（60 月）、另判 15 年（180 月）时，第 70 条与第 71 条的剩余区间与总服刑区间完全重合（`[180, 240]` / `[240, 300]`）；
2. `servedMonths = none`（尚未开始执行）时，10 年 + 10 年两条款均输出 `[120, 240]`；
3. 已服刑 120 月等于原判 120 月（刑罚执行完毕）时，两条款均返回 `none`。
-/
theorem art70_vs_art71_concrete_boundary_and_none :
    art70OmittedCrimeMerge 240 (some 60) 180 =
      some { remainingRange := ⟨180, 240⟩, totalActualRange := ⟨240, 300⟩ } ∧
    art71NewCrimeMerge 240 (some 60) 180 =
      some { remainingRange := ⟨180, 240⟩, totalActualRange := ⟨240, 300⟩ } ∧
    art70OmittedCrimeMerge 120 none 120 =
      some { remainingRange := ⟨120, 240⟩, totalActualRange := ⟨120, 240⟩ } ∧
    art71NewCrimeMerge 120 none 120 =
      some { remainingRange := ⟨120, 240⟩, totalActualRange := ⟨120, 240⟩ } ∧
    art70OmittedCrimeMerge 120 (some 120) 60 = none ∧
    art71NewCrimeMerge 120 (some 120) 60 = none := by
  decide

end CnLaw.Semantics.CriminalSentenceMerge
