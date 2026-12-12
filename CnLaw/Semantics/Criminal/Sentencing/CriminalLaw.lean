import Init.Data.List.Perm
import Init.Data.List.Sort.Lemmas

/-!
# 刑法总则：数项有期徒刑的并罚区间

第六十九条第一款，结合第四十五条、第九十九条。输入是一次判决所处理的数罪
各自宣告的普通有期徒刑，以整月计。适用本条的案件事实及各罪宣告刑由外部确定。
主刑吸收、同种拘役和管制的并罚上限、异种主刑与附加刑的执行分组见
`CriminalPenaltyCombination`。漏罪与新罪见 `CriminalSentenceMerge`。
-/

namespace CnLaw.Semantics.CriminalLaw

/-- 决定执行有期徒刑时的闭区间，单位为月。 -/
structure SentenceRange where
  lowerMonths : Nat
  upperMonths : Nat
  deriving Repr, DecidableEq

private def ordinaryFixedTerm (months : Nat) : Bool :=
  decide (6 ≤ months ∧ months ≤ 180)

/-- 第六十九条第一款的分档上限：原始宣告刑合计满 35 年时由 20 年变为 25 年。 -/
def art69CapMonths (totalMonths : Nat) : Nat :=
  if totalMonths < 420 then 240 else 300

/-- 数项普通有期徒刑的执行区间。输入为空、仅有一项或单项不在第四十五条
普通有期徒刑范围时返回 `none`。此函数只计算区间，法院在区间内酌定刑期。 -/
def art69FixedTermRange (terms : List Nat) : Option SentenceRange :=
  if 2 ≤ terms.length ∧ terms.all ordinaryFixedTerm = true then
    some ⟨terms.foldr Nat.max 0, min terms.sum (art69CapMonths terms.sum)⟩
  else none

theorem art69_supported_iff (terms : List Nat) :
    (art69FixedTermRange terms).isSome = true ↔
      2 ≤ terms.length ∧ ∀ m ∈ terms, 6 ≤ m ∧ m ≤ 180 := by
  unfold art69FixedTermRange
  split <;> simp_all [ordinaryFixedTerm]

theorem longest_le_iff (terms : List Nat) (n : Nat) :
    terms.foldr Nat.max 0 ≤ n ↔ ∀ m ∈ terms, m ≤ n := by
  induction terms with
  | nil => simp
  | cons m rest ih => simp [List.foldr, Nat.max_le, ih]

theorem longest_le_sum (terms : List Nat) : terms.foldr Nat.max 0 ≤ terms.sum := by
  induction terms with
  | nil => decide
  | cons m rest ih =>
    simp only [List.foldr_cons, List.sum_cons, Nat.max_le]
    omega

/-- 对已返回的区间，任意候选刑期在其内，当且仅当其不低于各单项宣告刑、
不超过总和且不超过分档上限。 -/
theorem art69_range_spec {terms : List Nat} {r : SentenceRange}
    (h : art69FixedTermRange terms = some r) (months : Nat) :
    (r.lowerMonths ≤ months ∧ months ≤ r.upperMonths) ↔
      (∀ m ∈ terms, m ≤ months) ∧ months ≤ terms.sum ∧ months ≤ art69CapMonths terms.sum := by
  unfold art69FixedTermRange at h
  split at h
  · cases h
    simp only [longest_le_iff, Nat.le_min]
  · contradiction

theorem art69_range_nonempty {terms : List Nat} {r : SentenceRange}
    (h : art69FixedTermRange terms = some r) : r.lowerMonths ≤ r.upperMonths := by
  unfold art69FixedTermRange at h
  split at h
  · rename_i hvalid
    cases h
    have hm : ∀ m ∈ terms, 6 ≤ m ∧ m ≤ 180 := by
      simpa [ordinaryFixedTerm] using hvalid.2
    have hmax := (longest_le_iff terms 180).2 (fun m hmem => (hm m hmem).2)
    change terms.foldr Nat.max 0 ≤ min terms.sum (art69CapMonths terms.sum)
    apply Nat.le_min.mpr
    refine ⟨longest_le_sum terms, ?_⟩
    unfold art69CapMonths
    split <;> omega
  · contradiction

/-- 改变各罪输入顺序，只要保留所有原始宣告刑，结果相同。 -/
theorem art69_range_perm {xs ys : List Nat} (h : xs.Perm ys) :
    art69FixedTermRange xs = art69FixedTermRange ys := by
  have hmax : xs.foldr Nat.max 0 = ys.foldr Nat.max 0 := by
    apply h.foldr_eq'
    intro x _ y _ z
    exact Nat.max_left_comm y x z
  simp only [art69FixedTermRange, h.length_eq, h.all_eq (f := ordinaryFixedTerm),
    h.sum_nat, hmax]

/-- 三项宣告刑总和从 34 年 11 个月增至 35 年，上限增加五年，下限相同。 -/
theorem art69_35_year_boundary :
    art69FixedTermRange [180, 120, 119] = some ⟨180, 240⟩ ∧
    art69FixedTermRange [180, 120, 120] = some ⟨180, 300⟩ := by decide

/-- 软件回归反例：若仅保存每一对子组的上限，原始总和会丢失。
这里的中间数是计算摘要，而非另一罪的宣告刑。 -/
theorem art69_pairwise_cap_loses_total :
    let mergeUpper := fun (a b : Nat) => min (a + b) (art69CapMonths (a + b))
    mergeUpper (mergeUpper 180 120) 120 = 240 ∧
    mergeUpper 180 (mergeUpper 120 120) = 300 ∧
    art69FixedTermRange [180, 120, 120] = some ⟨180, 300⟩ := by decide

/-! ### 第87条、第89条：追诉时效期限、起算与中断

日期用日序号表示。调用者对每一起点、法定年数按适用的日历规则核定最后可追诉日，
将该日与起点的日序差作为输入。第87条按法定最高刑分档，第89条第1款区分一般犯罪
与连续/继续状态犯罪的起算点，第89条第2款把“期限以内又犯罪”建模为重新起算。

第88条两款事实与本模型的组合见 `CriminalApplicability.assessLimitation`。
本模块以外部输入记录二十年档的最高检核准，法定最高刑的输入类型包括有期徒刑、无期徒刑和死刑。
-/

/-- 第87条分档所用的法定最高刑；有期徒刑以整月计（第45条：6 个月以上 15 年以下）。 -/
inductive StatutoryMax where
  | fixedTerm (months : Nat)
  | life
  | death
  deriving DecidableEq, Repr

/--
第87条各档追诉期限（单位：年）。有期徒刑月数不在 6–180 的合法区间时返回 `none`；
“不满五年 / 五年以上不满十年 / 十年以上”三档的边界分别为 60、120 个月。
-/
def art87LimitYears (m : StatutoryMax) : Option Nat :=
  match m with
  | .fixedTerm months =>
      if months < 6 ∨ 180 < months then none
      else if months < 60 then some 5
      else if months < 120 then some 10
      else some 15
  | .life => some 20
  | .death => some 20

/-- 返回 `none` 恰为有期徒刑最高刑月数越界。 -/
theorem art87_limit_none_iff (m : StatutoryMax) :
    art87LimitYears m = none ↔
      ∃ months, m = .fixedTerm months ∧ (months < 6 ∨ 180 < months) := by
  cases m with
  | fixedTerm months =>
      by_cases hbad : months < 6 ∨ 180 < months
      · simp [art87LimitYears, hbad]
      · by_cases h5 : months < 60
        · simp [art87LimitYears, hbad, h5]
        · by_cases h12 : months < 120
          · simp [art87LimitYears, hbad, h5, h12]
          · simp [art87LimitYears, hbad, h5, h12]
  | life => simp [art87LimitYears]
  | death => simp [art87LimitYears]

/-- 分档临界：59 个月为 5 年档，满 60 个月升为 10 年档；满 120 个月升为 15 年档；无期与死刑为 20 年档。 -/
theorem art87_limit_boundaries :
    art87LimitYears (.fixedTerm 59) = some 5 ∧
    art87LimitYears (.fixedTerm 60) = some 10 ∧
    art87LimitYears (.fixedTerm 119) = some 10 ∧
    art87LimitYears (.fixedTerm 120) = some 15 ∧
    art87LimitYears (.fixedTerm 180) = some 15 ∧
    art87LimitYears .life = some 20 ∧
    art87LimitYears .death = some 20 := by
  decide

/-- 经外部核定的日历期限：起点、法定年数映射到最后可追诉日与起点的日序差。 -/
abbrev CalendarSpan := Nat → Nat → Nat

/--
第87条时效核验：在截止日前（含当日）均可追诉；20 年档期满后是否继续追诉，
由外部布尔输入 `sppApproval` 表示最高人民检察院核准结果。
日期早于犯罪日视为非法输入，返回 `none`。
-/
def art87AllowsProsecution (span : CalendarSpan) (m : StatutoryMax) (startDay currentDay : Nat)
    (sppApproval : Bool) : Option Bool :=
  if currentDay < startDay then none else
  match art87LimitYears m with
  | none => none
  | some years =>
      let deadline := startDay + span startDay years
      if currentDay ≤ deadline then some true
      else if decide (m = .life ∨ m = .death) && sppApproval then some true
      else some false

/-- 返回 `none` 恰为日期倒挂或法定最高刑输入越界。 -/
theorem art87_allows_none_iff (span : CalendarSpan) (m : StatutoryMax) (startDay currentDay : Nat)
    (sppApproval : Bool) :
    art87AllowsProsecution span m startDay currentDay sppApproval = none ↔
      currentDay < startDay ∨
        (∃ months, m = .fixedTerm months ∧ (months < 6 ∨ 180 < months)) := by
  unfold art87AllowsProsecution
  by_cases hcur : currentDay < startDay
  · simp [hcur]
  · cases hlim : art87LimitYears m with
    | none =>
        have hex : ∃ months, m = .fixedTerm months ∧ (months < 6 ∨ 180 < months) :=
          (art87_limit_none_iff m).1 hlim
        simp [hcur, hex]
    | some years =>
        have hnot : ¬ (∃ months, m = .fixedTerm months ∧ (months < 6 ∨ 180 < months)) := by
          intro hex
          have hn := (art87_limit_none_iff m).2 hex
          simp [hlim] at hn
        by_cases hdl : currentDay ≤ startDay + span startDay years
        · simp [hcur, hdl, hnot]
        · by_cases hsp : (m = .life ∨ m = .death) ∧ sppApproval = true
          · simp [hcur, hdl, hnot, hsp]
          · simp [hcur, hdl, hnot, hsp]

/-- 在追诉期限截止日及以前，任何档位均可追诉，与最高检核准输入无关。 -/
theorem art87_within_limit_allows (span : CalendarSpan) (m : StatutoryMax) (startDay currentDay : Nat)
    (sppApproval : Bool) (years : Nat) (hlim : art87LimitYears m = some years)
    (hstartle : startDay ≤ currentDay) (h : currentDay ≤ startDay + span startDay years) :
    art87AllowsProsecution span m startDay currentDay sppApproval = some true := by
  have hstart : ¬ currentDay < startDay := by omega
  simp [art87AllowsProsecution, hstart, hlim, h]

/-- 有期徒刑各档期满后不再追诉，即使输入了核准标志也不改变结论。 -/
theorem art87_expired_fixed_term_rejected (span : CalendarSpan) (months startDay currentDay years : Nat)
    (hlim : art87LimitYears (.fixedTerm months) = some years)
    (h : startDay + span startDay years < currentDay) (sppApproval : Bool) :
    art87AllowsProsecution span (.fixedTerm months) startDay currentDay sppApproval = some false := by
  have hstart : ¬ currentDay < startDay := by omega
  have hnot : ¬ currentDay ≤ startDay + span startDay years := by omega
  simp [art87AllowsProsecution, hstart, hlim, hnot]

/-- 无期徒刑、死刑档期满后，是否仍可追诉完全取决于最高检核准这一外部输入。 -/
theorem art87_expired_life_death_depends_spp (span : CalendarSpan) (m : StatutoryMax) (startDay currentDay : Nat)
    (hm : m = .life ∨ m = .death) (sppApproval : Bool)
    (h : startDay + span startDay 20 < currentDay) :
    art87AllowsProsecution span m startDay currentDay sppApproval = some sppApproval := by
  have hstart : ¬ currentDay < startDay := by omega
  have hnot : ¬ currentDay ≤ startDay + span startDay 20 := by omega
  rcases hm with rfl | rfl <;>
    by_cases hs : sppApproval <;>
    simp [art87AllowsProsecution, art87LimitYears, hstart, hnot, hs]

/--
第89条第1款：追诉期限从犯罪之日起计算；犯罪行为有连续或者继续状态的，
从犯罪行为终了之日起计算。连续状态却给出早于犯罪日的终了日时返回 `none`。
-/
def art89StartDate (crimeDay : Nat) (continuing : Bool) (endDay : Nat) : Option Nat :=
  if continuing && endDay < crimeDay then none
  else some (if continuing then endDay else crimeDay)

/-- 第89条第1款返回 `none` 恰为连续/继续状态且终了日早于犯罪日。 -/
theorem art89_start_none_iff (crimeDay : Nat) (continuing : Bool) (endDay : Nat) :
    art89StartDate crimeDay continuing endDay = none ↔
      continuing = true ∧ endDay < crimeDay := by
  cases continuing <;> simp [art89StartDate]

/-- 输入合法时，第89条第1款的起算点恰好是犯罪日或连续/继续行为的终了日。 -/
theorem art89_start_spec (crimeDay : Nat) (continuing : Bool) (endDay : Nat)
    (hvalid : ¬(continuing = true ∧ endDay < crimeDay)) :
    (art89StartDate crimeDay continuing endDay).getD crimeDay =
      (if continuing then endDay else crimeDay) := by
  cases continuing with
  | false => simp [art89StartDate]
  | true =>
      simp [art89StartDate] at hvalid ⊢
      have hnot : ¬ endDay < crimeDay := by omega
      simp [hnot]

/-- 后罪日在当前期间内时重新起算。span 的日数随起点和年档变化。 -/
private def resetIfWithin (span : CalendarSpan) (years anchor day : Nat) : Nat :=
  if anchor ≤ day ∧ day ≤ anchor + span anchor years then day else anchor

/-- 按发生日排序后再逐次重算。输入顺序不代表行为先后。 -/
def art89InterruptionAnchor (span : CalendarSpan) (startDay years : Nat) (laterCrimes : List Nat) : Nat :=
  laterCrimes.mergeSort.foldl (resetIfWithin span years) startDay

def art89Deadline (span : CalendarSpan) (startDay years : Nat) (laterCrimes : List Nat) : Nat :=
  let anchor := art89InterruptionAnchor span startDay years laterCrimes
  anchor + span anchor years

private theorem fold_anchor_ge_start (span : CalendarSpan) (years startDay : Nat) (dates : List Nat) :
    startDay ≤ dates.foldl (resetIfWithin span years) startDay := by
  induction dates generalizing startDay with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons]
    apply Nat.le_trans _ (ih _)
    unfold resetIfWithin
    split <;> omega

theorem art89_anchor_ge_start (span : CalendarSpan) (startDay years : Nat) (dates : List Nat) :
    startDay ≤ art89InterruptionAnchor span startDay years dates :=
  fold_anchor_ge_start span years startDay _

/-- 日期表重排不改变重新起算的结论。 -/
theorem art89_anchor_perm (span : CalendarSpan) (s y : Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    art89InterruptionAnchor span s y xs = art89InterruptionAnchor span s y ys := by
  have sorted (l : List Nat) : l.mergeSort.Pairwise (fun a b => decide (a ≤ b) = true) := by
    apply List.pairwise_mergeSort
    · intro a b c; simp; omega
    · intro a b; simp; omega
  have eq : xs.mergeSort = ys.mergeSort :=
    List.Perm.eq_of_pairwise (by intro a b _ _ h₁ h₂; simp at h₁ h₂; omega)
      (sorted xs) (sorted ys) ((List.mergeSort_perm xs _).trans (h.trans (List.mergeSort_perm ys _).symm))
  simp [art89InterruptionAnchor, eq]

theorem art89_reset_at_deadline_inclusive (span : CalendarSpan) (startDay years : Nat) :
    art89InterruptionAnchor span startDay years [startDay + span startDay years] =
      startDay + span startDay years := by
  simp [art89InterruptionAnchor, resetIfWithin]

theorem art89_no_reset_one_day_later (span : CalendarSpan) (startDay years : Nat) :
    art89InterruptionAnchor span startDay years [startDay + span startDay years + 1] = startDay := by
  simp [art89InterruptionAnchor, resetIfWithin] <;> omega

/-- 反复在新期间的最后一日又犯罪；每次按该起点重新读取日历。 -/
def crimeChain (span : CalendarSpan) (startDay years : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    let next := startDay + span startDay years
    next :: crimeChain span next years n

/-- 连续 n 次有效重新起算后的日期。 -/
def chainAnchor (span : CalendarSpan) (startDay years : Nat) : Nat → Nat
  | 0 => startDay
  | n + 1 => chainAnchor span (startDay + span startDay years) years n

private theorem chain_dates_ge (span : CalendarSpan) (s y n : Nat) :
    ∀ d ∈ crimeChain span s y n, s ≤ d := by
  induction n generalizing s with
  | zero => simp [crimeChain]
  | succ n ih =>
    intro d hd
    simp only [crimeChain, List.mem_cons] at hd
    rcases hd with rfl | h
    · omega
    · exact Nat.le_trans (Nat.le_add_right _ _) (ih _ _ h)

private theorem chain_sorted (span : CalendarSpan) (s y n : Nat) :
    (crimeChain span s y n).Pairwise (fun a b => decide (a ≤ b) = true) := by
  induction n generalizing s with
  | zero => simp [crimeChain]
  | succ n ih =>
    simp only [crimeChain, List.pairwise_cons, decide_eq_true_eq]
    exact ⟨chain_dates_ge span _ y n, by simpa using ih (s + span s y)⟩

private theorem fold_chain (span : CalendarSpan) (s y n : Nat) :
    (crimeChain span s y n).foldl (resetIfWithin span y) s = chainAnchor span s y n := by
  induction n generalizing s with
  | zero => simp [crimeChain, chainAnchor]
  | succ n ih =>
    simpa [crimeChain, chainAnchor, resetIfWithin] using ih (s + span s y)

theorem art89_anchor_chain (span : CalendarSpan) (s y n : Nat) :
    art89InterruptionAnchor span s y (crimeChain span s y n) = chainAnchor span s y n := by
  unfold art89InterruptionAnchor
  rw [List.mergeSort_of_pairwise (chain_sorted span s y n)]
  exact fold_chain span s y n

theorem art89_deadline_chain (span : CalendarSpan) (s y n : Nat) :
    art89Deadline span s y (crimeChain span s y n) =
      chainAnchor span s y n + span (chainAnchor span s y n) y := by
  simp [art89Deadline, art89_anchor_chain]

/-- 期限跨度处处为正时，存在有限后罪链使前罪的最后可追诉日越过任意选定日。 -/
theorem art89_deadline_unbounded (span : CalendarSpan) (s y bound : Nat)
    (hpos : ∀ a, 0 < span a y) :
    ∃ n, bound < art89Deadline span s y (crimeChain span s y n) := by
  have h (n a : Nat) : a + n ≤ chainAnchor span a y n := by
    induction n generalizing a with
    | zero => simp [chainAnchor]
    | succ n ih =>
      simp only [chainAnchor]
      have := ih (a + span a y)
      have := hpos a
      omega
  refine ⟨bound + 1, ?_⟩
  rw [art89_deadline_chain]
  have := h (bound + 1) s
  omega

end CnLaw.Semantics.CriminalLaw
