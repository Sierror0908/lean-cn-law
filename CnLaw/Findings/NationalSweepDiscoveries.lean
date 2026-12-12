/-!
# 全国 300 部现行法律全量多模型语义扫雷：10 项双模型共识实锤发现的 Lean 4 形式化证明

本模块对 2026 年 12 月全国 300 部现行全国性法律全量语义扫雷（DeepSeek-R1 + Step-5 独立双模型通读、
确定性原文逐字校验、跨模型对抗盲审）中**全部通过反方盲审且均为双模型独立共识（`CONFIRMED_HIGH` + `dual_model_consensus`）的
10 项代表性规范缺陷**给出纯 Lean 4.36.0 形式化模型、反例证明与修法补丁验证（涵盖跨法条号错位、纯整数无解、
严格不等号临界真空、同法穷尽清单漏项、行政罚则倒挂与罪刑区间倒挂）：

1. **《国家赔偿法》第 19 条第（三）项 × 2018《刑事诉讼法》**：援引的 4 个刑诉法条号全部因 2018 年修法顺移错位；
2. **《选举法》第 31 条第 2 款**：换届间接选举应选 1 名代表时，差额比例（多 1/5 至 1/2）在自然数域严格无解；
3. **《耕地占用税法》第 7 条 × 第 8 条**：第 8 条改变用途补税条款明文限定第 7 条第 1、2 款，漏列第 3、4 款农村居民住宅等减免情形；
4. **《保险法》（2015）第 159 条**：违法所得 49,999 元罚款上限 30 万元，刚满 50,000 元时反降至 25 万元；
5. **《刑法》第 333 条第 2 款 × 第 234 条第 1 款**：暴力强迫卖血未致伤最低 5 年，字面转致故意伤害轻伤最高却仅 3 年；
6. **《矿产资源法》（2024 修订）第 64 条**：无证采矿市场价值 99,999 元罚款上限 100 万元，刚满 100,000 元时反降至 50 万元；
7. **《证券投资基金法》第 58 条**：同条封闭式基金写“达到 80% 以上”（含本数），开放式基金却写“超过最低募集份额总额”（不含本数），恰达最低募集额反被字面排除；
8. **《证券法》第 103、124 条 × 2023《公司法》**：两处仍援引《公司法》第 146 条（2023 修订后已变为类别股表决），原任职禁令顺移至第 178 条；
9. **《消费者权益保护法》第 56 条**：无违法所得最高可罚 50 万元，有违法所得 1 元时按 10 倍上限反仅能罚 10 元（在无其他特别法优先适用时，`(0 元, 5 万元)` 全区间倒挂）；
10. **《特种设备安全法》第 72 条 × 第 90、91 条**：第 72 条明定四级事故，但第 90、91 条本法罚则档位均只列至重大事故，漏列特别重大事故。

全部证明严格零 `sorry`、零自定义 `axiom`，仅依赖标准逻辑公理 `{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Semantics.NationalSweepDiscoveries

/-! ## 一、《国家赔偿法》第 19 条第（三）项 × 2018《刑事诉讼法》：4 处条号全数错位 -/

/-- 2018 年修正《刑事诉讼法》相关条文的实质规范主题。 -/
inductive Cpl2018Topic where
  | pleaLeniencyPrinciple          -- 第15条：认罪认罚从宽制度
  | nonProsecutionStatutory        -- 第16条：法定不追究刑事责任（原2012年第15条）
  | pleaOpinionHearing             -- 第173条第2款：认罪认罚听取意见（原2012年第173条第2款为微罪不起诉）
  | minorOffenseNonProsecution     -- 第177条第2款：微罪不起诉（原2012年第173条第2款）
  | commutationParoleProposal      -- 第273条第2款：减刑假释建议书（原2012年第273条第2款为附条件不起诉期满）
  | conditionalNonProsecutionEnd   -- 第284条第2款：未成年人附条件不起诉期满不起诉（原2012年第273条第2款）
  | juvenileSocialInvestigation    -- 第279条：未成年人社会调查（原2012年第279条为和解不起诉）
  | reconciliationNonProsecution   -- 第290条：当事人和解公诉案件不起诉（原2012年第279条）
  | other
  deriving DecidableEq, Repr

/-- 2018 年修正《刑事诉讼法》按（条号, 款号）索引的实际内容。 -/
def cpl2018Topic : Nat × Option Nat → Cpl2018Topic
  | (15, none)    => .pleaLeniencyPrinciple
  | (16, none)    => .nonProsecutionStatutory
  | (173, some 2) => .pleaOpinionHearing
  | (177, some 2) => .minorOffenseNonProsecution
  | (273, some 2) => .commutationParoleProposal
  | (284, some 2) => .conditionalNonProsecutionEnd
  | (279, none)   => .juvenileSocialInvestigation
  | (290, none)   => .reconciliationNonProsecution
  | _             => .other

/-- 该条文在 2018 年《刑事诉讼法》中是否属于“不追究刑事责任”的免责实体条文。 -/
def isNonProsecutionBasis : Cpl2018Topic → Bool
  | .nonProsecutionStatutory      => true
  | .minorOffenseNonProsecution   => true
  | .conditionalNonProsecutionEnd => true
  | .reconciliationNonProsecution => true
  | _                             => false

/-- 现行《国家赔偿法》第 19 条第（三）项正文显式援引的 4 个条号（仍沿用 2012 年刑诉法编号）。 -/
def stateCompArt19Item3CurrentRefs : List (Nat × Option Nat) :=
  [(15, none), (173, some 2), (273, some 2), (279, none)]

/-- 修订对齐 2018 年《刑事诉讼法》后的 4 个对应条号。 -/
def stateCompArt19Item3PatchedRefs : List (Nat × Option Nat) :=
  [(16, none), (177, some 2), (284, some 2), (290, none)]

/-- 现行《国家赔偿法》第 19 条第（三）项援引的 4 处刑诉法条号，在 2018 年现行刑诉法中无一指向“不追究刑事责任”条款。 -/
theorem stateComp_art19_all_four_refs_shifted :
    stateCompArt19Item3CurrentRefs.all (fun r => !isNonProsecutionBasis (cpl2018Topic r)) = true := by
  decide

/-- 现行第 19 条第（三）项首引之刑诉法第 15 条在 2018 年法中已变为“认罪认罚从宽制度”。 -/
theorem stateComp_art19_ref15_hits_plea_leniency :
    cpl2018Topic (15, none) = .pleaLeniencyPrinciple := by
  rfl

/-- 修法同步调整为第 16、177(2)、284(2)、290 条后，全部 4 处引用 100% 精确命中“不追究刑事责任”实体条款。 -/
theorem stateComp_art19_patched_all_four_valid :
    stateCompArt19Item3PatchedRefs.all (fun r => isNonProsecutionBasis (cpl2018Topic r)) = true := by
  decide

/-! ## 二、《选举法》第 31 条第 2 款：换届间接选举单名额无自然数解 -/

/-- 间接选举差额法定条件（第 31 条第 2 款后段）：候选人数 `c` 多于应选名额 `n` 的 1/5 至 1/2，
即 `6 * n ≤ 5 * c ∧ 2 * c ≤ 3 * n`（精确整数不等式，零浮点）。 -/
def indirectElectionValid (seats candidates : Nat) : Prop :=
  6 * seats ≤ 5 * candidates ∧ 2 * candidates ≤ 3 * seats

/-- 直接选举差额法定条件（第 31 条第 2 款前段）：候选人数 `c` 多于应选名额 `n` 的 1/3 至 1 倍，
即 `4 * n ≤ 3 * c ∧ c ≤ 2 * n`。 -/
def directElectionValid (seats candidates : Nat) : Prop :=
  4 * seats ≤ 3 * candidates ∧ candidates ≤ 2 * seats

/-- 严格数学证明：换届间接选举应选 1 名代表时，法定差额比例区间 `[1.2, 1.5]` 在自然数集合中无解。 -/
theorem election_art31_indirect_one_seat_no_solution :
    ∀ candidates : Nat, ¬ indirectElectionValid 1 candidates := by
  intro c h
  unfold indirectElectionValid at h
  omega

/-- 对照验证：间接选举应选 2 名代表时，`c = 3` 是唯一自然数解。 -/
theorem election_art31_indirect_two_seats_unique_three :
    ∀ candidates : Nat, indirectElectionValid 2 candidates ↔ candidates = 3 := by
  intro c
  unfold indirectElectionValid
  omega

/-- 对照验证：直接选举（多 1/3 至 1 倍）在任意应选名额 `n ≥ 1` 下恒存在合法候选人数（`c = 2n`）。 -/
theorem election_art31_direct_always_solvable (seats : Nat) (h : seats ≥ 1) :
    ∃ candidates : Nat, directElectionValid seats candidates := by
  refine ⟨2 * seats, ?_⟩
  unfold directElectionValid
  omega

/-- 修法补丁验证：增补“应选代表为一人时，代表候选人应为二人”后，任意名额 `n ≥ 1` 的换届间接选举恒有整数解。 -/
def indirectElectionPatched (seats candidates : Nat) : Prop :=
  if seats = 1 then candidates = 2 else indirectElectionValid seats candidates

theorem election_art31_indirect_patched_always_solvable (seats : Nat) (h : seats ≥ 1) :
    ∃ candidates : Nat, indirectElectionPatched seats candidates := by
  by_cases h1 : seats = 1
  · subst h1
    exact ⟨2, by simp [indirectElectionPatched]⟩
  · refine ⟨seats + (seats + 4) / 5, ?_⟩
    simp only [indirectElectionPatched, h1, ↓reduceIte, indirectElectionValid]
    omega

/-! ## 三、《耕地占用税法》（2018）第 7 条 × 第 8 条：改变用途补税条款漏列第 3、4 款法定减免 -/

/-- 《耕地占用税法》第 7 条第 1–4 款明确规定的四类法定免征/减征情形。 -/
inductive FarmlandTaxReliefTier where
  | para1MilitarySchoolMedical   -- 第7条第1款：军事设施、学校、幼儿园、福利机构、医疗机构（免征）
  | para2InfraTransport          -- 第7条第2款：铁路、公路、机场、港口、航道、水利工程（减按2元/㎡）
  | para3RuralHousing            -- 第7条第3款：农村居民新建自用住宅（减半/搬迁免征）
  | para4RuralSpecialGroups      -- 第7条第4款：农村烈属、残疾军人、低保户新建自用住宅（免征）
  deriving DecidableEq, Repr

/-- 第 8 条字面补税追缴范围（仅明文列举“本法第七条第一款、第二款”，税收法定下不得作不利纳税人的类推适用）。 -/
def farmlandArt8RecaptureLiteral : FarmlandTaxReliefTier → Bool
  | .para1MilitarySchoolMedical => true
  | .para2InfraTransport        => true
  | .para3RuralHousing          => false
  | .para4RuralSpecialGroups    => false

/-- 严格证明漏项：第 7 条第 3 款与第 4 款减免后改变占地用途（如改为商业经营）的，不在第 8 条字面补税追缴范围内。 -/
theorem farmlandTax_art8_omits_para3_and_para4 :
    farmlandArt8RecaptureLiteral .para3RuralHousing = false ∧
    farmlandArt8RecaptureLiteral .para4RuralSpecialGroups = false := by
  decide

/-- 修法补丁：将第 8 条改为“依照本法第七条第一款至第四款规定免征或者减征耕地占用税后”后，全部四款法定减免改作他用均纳入补税追缴。 -/
def farmlandArt8RecapturePatched : FarmlandTaxReliefTier → Bool :=
  fun _ => true

theorem farmlandTax_art8_patched_covers_all_four_tiers (t : FarmlandTaxReliefTier) :
    farmlandArt8RecapturePatched t = true := by
  rfl

/-! ## 四、《保险法》（2015 修正）第 159 条：行政罚款上限轻重倒挂（多赚 1 元反少罚 5 万元） -/

/-- 《保险法》第 159 条法定罚款上限（单位：分）：
- 违法所得不足 5 万元（`< 5,000,000` 分）：上限 30 万元（`30,000,000` 分）；
- 违法所得 5 万元以上（`≥ 5,000,000` 分）：上限为违法所得的 5 倍。 -/
def insuranceArt159MaxFineFen (illegalGainFen : Nat) : Nat :=
  if illegalGainFen < 5_000_000 then
    30_000_000
  else
    5 * illegalGainFen

/-- 精准倒挂反例：违法所得 49,999 元罚款上限 30 万元；多赚 1 元至 50,000 元，罚款上限反降至 25 万元（倒挂 5 万元）。 -/
theorem insurance_art159_ceiling_inversion_witness :
    insuranceArt159MaxFineFen 4_999_900 = 30_000_000 ∧
    insuranceArt159MaxFineFen 5_000_000 = 25_000_000 ∧
    insuranceArt159MaxFineFen 5_000_000 + 5_000_000 = insuranceArt159MaxFineFen 4_999_900 := by
  decide

/-- 全称倒挂区间刻画：违法所得在 `[5 万元, 6 万元)` 闭开区间内的任意数额，其法定最高罚款均严格低于无违法所得时的 30 万元上限。 -/
theorem insurance_art159_inversion_band (gainFen : Nat)
    (hLo : 5_000_000 ≤ gainFen) (hHi : gainFen < 6_000_000) :
    insuranceArt159MaxFineFen gainFen < insuranceArt159MaxFineFen 0 := by
  unfold insuranceArt159MaxFineFen
  have hnot : ¬ gainFen < 5_000_000 := by omega
  simp [hnot]
  omega

/-- 修法方案 A：将“不足 5 万元”档上限与 5 倍口径对齐（5万 × 5 = 25万）；全称证明单调不降。 -/
def insuranceArt159PatchedCap25w (illegalGainFen : Nat) : Nat :=
  if illegalGainFen < 5_000_000 then 25_000_000 else 5 * illegalGainFen

theorem insurance_art159_patchA_monotone (g1 g2 : Nat) (h : g1 ≤ g2) :
    insuranceArt159PatchedCap25w g1 ≤ insuranceArt159PatchedCap25w g2 := by
  unfold insuranceArt159PatchedCap25w
  split <;> split <;> omega

/-- 修法方案 B：保留 30 万元定额上限，将分界线由 5 万元调至 6 万元（30万 ÷ 5）；全称证明单调不降。 -/
def insuranceArt159PatchedThreshold6w (illegalGainFen : Nat) : Nat :=
  if illegalGainFen < 6_000_000 then 30_000_000 else 5 * illegalGainFen

theorem insurance_art159_patchB_monotone (g1 g2 : Nat) (h : g1 ≤ g2) :
    insuranceArt159PatchedThreshold6w g1 ≤ insuranceArt159PatchedThreshold6w g2 := by
  unfold insuranceArt159PatchedThreshold6w
  split <;> split <;> omega

/-! ## 五、《刑法》第 333 条第 2 款 × 第 234 条第 1 款：暴力强迫卖血致轻伤字面刑罚倒挂 -/

/-- 暴力强迫卖血后果分级。
注：司法实务与通说通常借体系/目的解释将第 333 条第 2 款按“从一重处断”或仅适用于重伤以上（且量刑不低于基本犯）
加以补救；本模型刻画的是第 2 款字面“依照本法第二百三十四条的规定定罪处罚”的无条件转致后果与“从一重处断”修法补丁。 -/
inductive ForcedBloodOutcome where
  | noInjury       -- 未造成伤害：第333条第1款后段，5年至10年有期徒刑（60–120个月）
  | minorInjury    -- 造成轻伤：按第333条第2款字面转致第234条第1款，3年以下（0–36个月）
  | seriousInjury  -- 造成重伤：按第234条第2款前段普通重伤为3年至10年（36–120个月）
  deriving DecidableEq, Repr

/-- 按条文字面无条件转致得到的有期徒刑上下限（单位：月）。 -/
def art333LiteralMonthsRange : ForcedBloodOutcome → Nat × Nat
  | .noInjury      => (60, 120)
  | .minorInjury   => (0, 36)
  | .seriousInjury => (36, 120)

/-- 严格证明字面罪刑倒挂：暴力强迫卖血致人轻伤的法定最高刑（36 个月）严格低于未致伤的法定最低刑（60 个月），倒挂 24 个月。 -/
theorem criminal_art333_minor_injury_ceiling_below_no_injury_floor :
    (art333LiteralMonthsRange .minorInjury).2 + 24 = (art333LiteralMonthsRange .noInjury).1 ∧
    (art333LiteralMonthsRange .minorInjury).2 < (art333LiteralMonthsRange .noInjury).1 := by
  decide

/-- 修法方案（明确“依照处罚较重的规定定罪处罚” / 从一重处断原则）：
由于第 234 条第 2 款普通重伤下限仍为 36 个月（低于第 333 条第 1 款的 60 个月），仅将第 2 款限缩为“重伤”尚不足以消除下限倒挂；
只有明确采用“从一重处断”（取强迫卖血罪与故意伤害罪法定刑下限/上限之较重者），方可在轻伤与普通重伤情形下均保证下限不低于 60 个月。 -/
def art333HeavierRuleMonthsRange (o : ForcedBloodOutcome) : Nat × Nat :=
  let base := art333LiteralMonthsRange .noInjury
  let alt  := art333LiteralMonthsRange o
  (max base.1 alt.1, max base.2 alt.2)

theorem criminal_art333_patched_floor_monotone :
    (art333HeavierRuleMonthsRange .noInjury).1 = 60 ∧
    (art333HeavierRuleMonthsRange .noInjury).1 ≤ (art333HeavierRuleMonthsRange .minorInjury).1 ∧
    (art333HeavierRuleMonthsRange .minorInjury).1 ≤ (art333HeavierRuleMonthsRange .seriousInjury).1 := by
  decide

/-! ## 六、《矿产资源法》（2024 修订）第 64 条：无证采矿十万元临界点罚款上限腰斩（100 万→50 万） -/

/-- 2024 年修订《矿产资源法》第 64 条第 1 款法定罚款上限（单位：分）：
- 没有采出矿产品或违法采出的矿产品市场价值不足 10 万元（`< 10,000,000` 分）：上限 100 万元（`100,000,000` 分）；
- 市场价值 10 万元以上（`≥ 10,000,000` 分）：上限为市场价值的 5 倍。 -/
def mineralArt64MaxFineFen (marketValueFen : Nat) : Nat :=
  if marketValueFen < 10_000_000 then
    100_000_000
  else
    5 * marketValueFen

/-- 精准倒挂反例：违法采出市场价值 99,999 元罚款上限 100 万元；多采 1 元至 100,000 元，罚款上限反腰斩至 50 万元（倒挂 50 万元）。 -/
theorem mineral_art64_ceiling_inversion_witness :
    mineralArt64MaxFineFen 9_999_900 = 100_000_000 ∧
    mineralArt64MaxFineFen 10_000_000 = 50_000_000 ∧
    mineralArt64MaxFineFen 10_000_000 * 2 = mineralArt64MaxFineFen 9_999_900 := by
  decide

/-- 全称倒挂区间刻画：违法采出矿产品市场价值在 `[10 万元, 20 万元)` 区间内的任意数额，罚款上限均严格低于无采出/不足 10 万元时的 100 万元上限。 -/
theorem mineral_art64_inversion_band (valueFen : Nat)
    (hLo : 10_000_000 ≤ valueFen) (hHi : valueFen < 20_000_000) :
    mineralArt64MaxFineFen valueFen < mineralArt64MaxFineFen 0 := by
  unfold mineralArt64MaxFineFen
  have hnot : ¬ valueFen < 10_000_000 := by omega
  simp [hnot]
  omega

/-- 修法补丁（将定额档分界线由 10 万元调至 20 万元，与 100 万 ÷ 5 对齐）：全称证明全局单调不降。 -/
def mineralArt64PatchedMaxFineFen (marketValueFen : Nat) : Nat :=
  if marketValueFen < 20_000_000 then 100_000_000 else 5 * marketValueFen

theorem mineral_art64_patched_monotone (v1 v2 : Nat) (h : v1 ≤ v2) :
    mineralArt64PatchedMaxFineFen v1 ≤ mineralArt64PatchedMaxFineFen v2 := by
  unfold mineralArt64PatchedMaxFineFen
  split <;> split <;> omega

/-! ## 七、《证券投资基金法》第 58 条：开放式基金“超过最低募集份额总额”临界点含本数冲突 -/

/-- 《证券投资基金法》第 58 条同一句中对两类基金募集达标条件的字面表述差异：
- 封闭式基金：“达到准予注册规模的百分之八十以上”（含本数，`raised ≥ threshold`）；
- 开放式基金：“超过准予注册的最低募集份额总额”（严格大于，`raised > minShares`）。 -/
def closedEndFundMeetsThreshold (raised threshold : Nat) : Bool :=
  decide (raised ≥ threshold)

def openEndFundMeetsLiteral (raised minShares : Nat) : Bool :=
  decide (raised > minShares)

/-- 严格证明边界排斥：当开放式基金恰好募集到“准予注册的最低募集份额总额”（`raised = minShares`）时，
封闭式口径达标，而开放式字面“超过”却判定为未达标。 -/
theorem fundLaw_art58_exact_minimum_excluded_by_strict_gt (minShares : Nat) :
    closedEndFundMeetsThreshold minShares minShares = true ∧
    openEndFundMeetsLiteral minShares minShares = false := by
  simp [closedEndFundMeetsThreshold, openEndFundMeetsLiteral]

/-- 修法补丁：将开放式基金措辞与同条封闭式基金统一为“达到准予注册的最低募集份额总额以上”（`≥`）后，恰达最低募集额即合法成立。 -/
def openEndFundMeetsPatched (raised minShares : Nat) : Bool :=
  decide (raised ≥ minShares)

theorem fundLaw_art58_patched_includes_minimum (raised minShares : Nat) (h : raised ≥ minShares) :
    openEndFundMeetsPatched raised minShares = true := by
  simp [openEndFundMeetsPatched, h]

/-! ## 八、《证券法》第 103、124 条 × 2023《公司法》第 146 / 178 条：任职禁令援引条号错位 -/

/-- 2023 年修订《公司法》（2024 年 7 月 1 日施行）相关条文的实质主题。 -/
inductive Company2023Topic where
  | classShareVote               -- 第146条：发行类别股的公司特别事项表决
  | officerDisqualification      -- 第178条：不得担任董监高的法定情形（原2018年第146条）
  | other
  deriving DecidableEq, Repr

def company2023Topic : Nat → Company2023Topic
  | 146 => .classShareVote
  | 178 => .officerDisqualification
  | _   => .other

/-- 现行《证券法》第 103 条与第 124 条所引的《公司法》条号（仍沿用 2018 年《公司法》第 146 条）。 -/
def securitiesLawCurrentCompanyRefs : List Nat := [146, 146]

/-- 修订对齐 2023 年《公司法》后的对应条号（第 178 条）。 -/
def securitiesLawPatchedCompanyRefs : List Nat := [178, 178]

/-- 《证券法》第 103 条、第 124 条援引的《公司法》第 146 条，在现行 2023《公司法》中已指向类别股表决而非任职禁令。 -/
theorem securities_art103_art124_company_ref_shifted :
    securitiesLawCurrentCompanyRefs.all (fun n => company2023Topic n == .classShareVote) = true ∧
    securitiesLawCurrentCompanyRefs.all (fun n => company2023Topic n != .officerDisqualification) = true := by
  decide

/-- 同步修订为《公司法》第 178 条后，两处援引全部精确命中董监高任职禁止条款。 -/
theorem securities_art103_art124_patched_valid :
    securitiesLawPatchedCompanyRefs.all (fun n => company2023Topic n == .officerDisqualification) = true := by
  decide

/-! ## 九、《消费者权益保护法》第 56 条：零违法所得最高罚 50 万元，有 1 元违法所得反仅最高罚 10 元 -/

/-- 《消费者权益保护法》第 56 条兜底罚款上限（适用前提：其他有关法律、法规未对处罚机关和处罚方式另作规定；单位：分）：
- 没有违法所得（`illegalGainFen = 0`）：上限 50 万元（`50,000,000` 分）；
- 有违法所得（`illegalGainFen > 0`）：上限为违法所得的 10 倍。 -/
def consumerArt56MaxFineFen (illegalGainFen : Nat) : Nat :=
  if illegalGainFen = 0 then
    50_000_000
  else
    10 * illegalGainFen

/-- 精确倒挂见证：零违法所得上限 50 万元，有 1 元（100 分）违法所得时上限骤降至 10 元（1,000 分），落差 499,990 元。 -/
theorem consumer_art56_one_yuan_inversion_witness :
    consumerArt56MaxFineFen 0 = 50_000_000 ∧
    consumerArt56MaxFineFen 100 = 1_000 ∧
    consumerArt56MaxFineFen 100 < consumerArt56MaxFineFen 0 := by
  decide

/-- 全称倒挂区间刻画：违法所得严格大于 0 且不足 5 万元（`0 < g < 5,000,000` 分）的任意数额，罚款上限均严格低于无违法所得时的 50 万元上限。 -/
theorem consumer_art56_inversion_band (gainFen : Nat)
    (hPos : 0 < gainFen) (hLt : gainFen < 5_000_000) :
    consumerArt56MaxFineFen gainFen < consumerArt56MaxFineFen 0 := by
  unfold consumerArt56MaxFineFen
  have hne : gainFen ≠ 0 := by omega
  simp [hne]
  omega

/-- 修法补丁：将“没有违法所得的”改为“没有违法所得或者违法所得不足五万元的，处以五十万元以下的罚款”；全称证明全局单调不降。 -/
def consumerArt56PatchedMaxFineFen (illegalGainFen : Nat) : Nat :=
  if illegalGainFen < 5_000_000 then 50_000_000 else 10 * illegalGainFen

theorem consumer_art56_patched_monotone (g1 g2 : Nat) (h : g1 ≤ g2) :
    consumerArt56PatchedMaxFineFen g1 ≤ consumerArt56PatchedMaxFineFen g2 := by
  unfold consumerArt56PatchedMaxFineFen
  split <;> split <;> omega

/-! ## 十、《特种设备安全法》第 72 条 × 第 90、91 条：四级事故体系在罚则中漏列“特别重大事故” -/

/-- 《特种设备安全法》第 72 条规定的四级特种设备事故等级。
注：实务中发生特别重大事故时，执法机关通常转而援引 2021 年修正《安全生产法》第 95 条、第 114 条处罚
（其中主要负责人年收入罚款档位已调整为 40%/60%/80%/100%）；但《特种设备安全法》本法第 90、91 条穷尽列举止于重大事故，
自身仍存在显性档位漏项。 -/
inductive SpecialEquipAccidentLevel where
  | general        -- 一般事故
  | larger         -- 较大事故
  | major          -- 重大事故
  | extraordinary  -- 特别重大事故
  deriving DecidableEq, Repr

/-- 第 90 条（单位罚款区间，单位：万元）字面仅列举前三档，未涵盖特别重大事故。 -/
def specialEquipArt90UnitFineRangeWan : SpecialEquipAccidentLevel → Option (Nat × Nat)
  | .general       => some (10, 20)
  | .larger        => some (20, 50)
  | .major         => some (50, 200)
  | .extraordinary => none

/-- 第 91 条（主要负责人上一年年收入罚款百分比）字面仅列举前三档，未涵盖特别重大事故。 -/
def specialEquipArt91ChiefIncomePct : SpecialEquipAccidentLevel → Option Nat
  | .general       => some 30
  | .larger        => some 40
  | .major         => some 60
  | .extraordinary => none

/-- 严格证明漏项：第 72 条明确确立的“特别重大事故”在本法第 90 条与第 91 条中均无对应罚款档位。 -/
theorem specialEquip_art90_art91_omit_extraordinary :
    specialEquipArt90UnitFineRangeWan .extraordinary = none ∧
    specialEquipArt91ChiefIncomePct .extraordinary = none := by
  decide

/-- 修法补丁：增补第（四）项特别重大事故档位（并可同步衔接 2021 年《安全生产法》第 95 条 100% 顶档）后，全部四级事故均获覆盖且罚款严格递增。 -/
def specialEquipArt90PatchedMinWan : SpecialEquipAccidentLevel → Nat
  | .general       => 10
  | .larger        => 20
  | .major         => 50
  | .extraordinary => 200

def specialEquipArt91PatchedPct : SpecialEquipAccidentLevel → Nat
  | .general       => 30
  | .larger        => 40
  | .major         => 60
  | .extraordinary => 100

theorem specialEquip_patched_all_four_levels_strictly_increasing :
    specialEquipArt90PatchedMinWan .general < specialEquipArt90PatchedMinWan .larger ∧
    specialEquipArt90PatchedMinWan .larger < specialEquipArt90PatchedMinWan .major ∧
    specialEquipArt90PatchedMinWan .major < specialEquipArt90PatchedMinWan .extraordinary ∧
    specialEquipArt91PatchedPct .general < specialEquipArt91PatchedPct .larger ∧
    specialEquipArt91PatchedPct .larger < specialEquipArt91PatchedPct .major ∧
    specialEquipArt91PatchedPct .major < specialEquipArt91PatchedPct .extraordinary := by
  decide

end CnLaw.Semantics.NationalSweepDiscoveries
