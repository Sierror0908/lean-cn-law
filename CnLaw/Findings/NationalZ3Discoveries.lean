/-!
# 全国 300 部现行法律 M3.4 Z3 数值与边界自动求解：十大新证成缺陷的 Lean 4 形式化证明

本模块对 2026 年 12 月全国 300 部现行全国性法律全网 Z3 自动数值/比例/边界/期限求解引擎
（`scripts/national_z3_sweep.py`，锚定 `lexifina/china-law@8cfb75cfc5` 官方逐字镜像）所检出的
**十大全新、非重复、经逐字核验与 Z3 反例求解确认的核心规范缺陷**（共覆盖 22 处具体条款，
零重合于 `CnLaw/Findings/NationalSweepDiscoveries.lean` 的既有 10 项基准）给出纯 Lean 4.36.0
形式化模型、反例见证定理、全称倒挂/无解/冲突区间刻画与全称单调/一致修法补丁证明：

1. **【Z3 独家】《地方各级人民代表大会和地方各级人民政府组织法》（2022 修正）第 27 条第 1 款 × 第 29 条第 3 款**：
   常务委员会委员法定差额比例（多 `1/10` 至 `1/5`，另行选举第 29 条第 3 款强制适用且无小名额例外）在应选 `n ∈ {1, 2, 3, 4}` 名时自然数域严格无解；
2. **《中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法》（2021 修正）第 19 条第 2 款**：
   军人代表大会换届选举应选 1 名代表时，差额比例（多 `1/5` 至 `1/2`）在自然数域严格无解（第 30 条第 2 款仅修补了“另行选举”）；
3. **《商业银行法》（2015 修正）第 73 条第 2 款、第 79 条第 1 款**：
   违法所得 49,999 元罚款上限 50 万元，刚满 50,000 元时上限腰斩至 25 万元（`[5 万元, 10 万元)` 全区间倒挂）；
4. **《矿产资源法》（2024 修订）第 67 条第 1 款**：
   采矿权人无证开采市场价值 99,999 元罚款上限 50 万元，刚满 100,000 元时反降至 30 万元（`[10 万元, 50/3 万元)` 全区间倒挂）；
5. **《野生动物保护法》（2022 修订）第 55 条第 1 款**：
   非法交易服务违法所得 4,999 元罚款上限 10 万元，刚满 5,000 元时上限腰斩至 5 万元（`[5,000 元, 10,000 元)` 全区间倒挂）；
6. **《公司法》（2023 修订）第 252 条**：
   虚假出资/未按期出资“情节严重”（5%–15%）相对一般情形（5 万–20 万元）在 `< 400/3 万元` 出现上限倒挂、`< 100 万元` 出现下限倒挂、`< 100/3 万元` 出现加重档最高罚低于轻档最低罚的**全区间倒挂**；
7. **《证券法》（2019 修订）第 181 条第 1 款**：
   欺诈发行“已经发行证券”（募资 10%–100%）相对“尚未发行证券”（200 万–2,000 万元）在 `< 2,000 万元` 出现双倒挂、`< 200 万元` 出现**全区间倒挂**（对照同条第 2 款已设 2,000 万元兜底）；
8. **《反垄断法》（2022 修正）第 56 条第 1 款、第 58 条、第 62 条（兼验第 63 条加重倍数）**：
   违法实施集中具有排除限制竞争效果（10% 销售额、无零销售额兜底）在 `[0, 5,000 万元)` 反低于不具有排除限制竞争效果的 500 万元上限；垄断协议与阻碍调查分别在 `(0, 5,000 万)`/`(0, 3,000 万)`/`(0, 5 亿)` 全区间倒挂，且第 63 条 2–5 倍加重系数不改变倒挂方向；
9. **《公司法》（2023 修订）第 265 条第（二）项 & 《公共文化服务保障法》（2016）第 62 条第 1 款**：
   前者对 50% 出资/持股同时使用严格“超过”与“低于”造成 `50%` 控股股东定义真空；后者对 5,000 元违法所得同时使用含本数“五千元以上”（必处 2–5 倍即 1 万–2.5 万元）与“五千元以下”（可处 1 万元以下）造成临界冲突重叠；
10. **《公证法》（2017 修正）第 18×24 条、《立法法》（2023 修正）第 13 条、以及《行政复议法》（2023 修订）第 20 条 × 四部旧法 15 日复议期冲突（其中《烟草专卖法》第 41 条、《进出境动植物检疫法》第 44 条、《注册会计师法》第 11/13/41 条共 5 处为【Z3 独家】新发现，另含语义扫雷已检出的《矿山安全法》第 45 条）**：
    分别证明 65 周岁任职与免职边界重叠、授权期限 `1–5` 个月时届满前 6 个月报告无自然数解、以及旧法 15 日复议期不满足《行政复议法》第 20 条“超过六十日”例外并在第 16–60 日形成 45 日直接冲突窗口。

全部证明严格零 `sorry`、零 `admit`、零 `native_decide`、零全局 `maxRecDepth` 放宽、零自定义 `axiom`，
仅依赖标准逻辑公理 `{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Semantics.NationalZ3Discoveries

/-! ## 一、【Z3 独家】《地方各级人民代表大会和地方各级人民政府组织法》（2022 修正）第 27 条第 1 款 × 第 29 条第 3 款 -/

/-- 第 27 条第 1 款常务委员会委员差额条件（第 29 条第 3 款“另行选举”明文强制适用）：
多出候选人数 `excess` 须为应选人数 `seats` 的 `1/10` 至 `1/5`，即 `seats ≤ 10 * excess ∧ 5 * excess ≤ seats`。 -/
def localOrgStandingCommitteeValid (seats excess : Nat) : Prop :=
  seats ≤ 10 * excess ∧ 5 * excess ≤ seats

/-- 严格无解定理：当应选常务委员会委员人数为 1、2、3 或 4 名时（例如首轮未过半数后依第 29 条第 3 款另行选举空缺名额），
差额比例区间 `[1/10, 1/5]` 在自然数集合中无任何解。 -/
theorem localOrg_art27_art29_small_seats_unsat (seats : Nat) (hLo : 1 ≤ seats) (hHi : seats ≤ 4) :
    ∀ excess : Nat, ¬ localOrgStandingCommitteeValid seats excess := by
  intro d h
  unfold localOrgStandingCommitteeValid at h
  omega

/-- 精确充要刻画：对任意正整数应选人数 `seats ≥ 1`，法定比例区间存在自然数差额当且仅当 `seats ≥ 5`。 -/
theorem localOrg_art27_art29_solvable_iff (seats : Nat) (hPos : seats ≥ 1) :
    (∃ excess : Nat, localOrgStandingCommitteeValid seats excess) ↔ seats ≥ 5 := by
  constructor
  · rintro ⟨d, h⟩
    unfold localOrgStandingCommitteeValid at h
    omega
  · intro h5
    refine ⟨(seats + 9) / 10, ?_⟩
    unfold localOrgStandingCommitteeValid
    omega

/-- 修法补丁：增补“应选人数为一人至四人时，候选人数应比应选人数多一人”后，对任意 `seats ≥ 1` 恒存在合法差额。 -/
def localOrgStandingCommitteePatched (seats excess : Nat) : Prop :=
  if seats ≤ 4 then excess = 1 else localOrgStandingCommitteeValid seats excess

theorem localOrg_art27_art29_patched_always_solvable (seats : Nat) (_hPos : seats ≥ 1) :
    ∃ excess : Nat, localOrgStandingCommitteePatched seats excess := by
  by_cases h4 : seats ≤ 4
  · refine ⟨1, ?_⟩
    simp [localOrgStandingCommitteePatched, h4]
  · refine ⟨(seats + 9) / 10, ?_⟩
    simp only [localOrgStandingCommitteePatched, h4, ↓reduceIte, localOrgStandingCommitteeValid]
    omega

/-! ## 二、《中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法》（2021 修正）第 19 条第 2 款 -/

/-- 第 19 条第 2 款后段军人代表大会差额法定条件：候选人数 `candidates` 多于应选代表名额 `seats` 的 `1/5` 至 `1/2`，
即 `6 * seats ≤ 5 * candidates ∧ 2 * candidates ≤ 3 * seats`（第 30 条第 2 款仅针对“另行选举”补充单名额规则）。 -/
def plaCongressElectionValid (seats candidates : Nat) : Prop :=
  6 * seats ≤ 5 * candidates ∧ 2 * candidates ≤ 3 * seats

/-- 严格无解定理：军人代表大会换届选举应选 1 名代表时，法定差额比例在自然数域严格无解。 -/
theorem plaElection_art19_one_seat_unsat :
    ∀ candidates : Nat, ¬ plaCongressElectionValid 1 candidates := by
  intro c h
  unfold plaCongressElectionValid at h
  omega

/-- 对照验证：应选 2 名代表时，`candidates = 3` 是唯一自然数解。 -/
theorem plaElection_art19_two_seats_unique :
    ∀ candidates : Nat, plaCongressElectionValid 2 candidates ↔ candidates = 3 := by
  intro c
  unfold plaCongressElectionValid
  omega

/-- 修法补丁：在第 19 条第 2 款增补“应选代表为一人时，代表候选人应为二人”后，任意 `seats ≥ 1` 恒有自然数解。 -/
def plaCongressElectionPatched (seats candidates : Nat) : Prop :=
  if seats = 1 then candidates = 2 else plaCongressElectionValid seats candidates

theorem plaElection_art19_patched_always_solvable (seats : Nat) (hPos : seats ≥ 1) :
    ∃ candidates : Nat, plaCongressElectionPatched seats candidates := by
  by_cases h1 : seats = 1
  · subst h1
    exact ⟨2, by simp [plaCongressElectionPatched]⟩
  · refine ⟨seats + (seats + 4) / 5, ?_⟩
    simp only [plaCongressElectionPatched, h1, ↓reduceIte, plaCongressElectionValid]
    omega

/-! ## 三、《商业银行法》（2015 修正）第 73 条第 2 款、第 79 条第 1 款：5 万元临界点上限腰斩（50 万 → 25 万） -/

/-- 《商业银行法》第 73 条第 2 款、第 79 条第 1 款法定罚款上限（单位：分）：
- 没有违法所得或者违法所得不足 5 万元（`< 5,000,000` 分）：上限 50 万元（`50,000,000` 分）；
- 违法所得 5 万元以上（`≥ 5,000,000` 分）：上限为违法所得的 5 倍。 -/
def commercialBankMaxFineFen (illegalGainFen : Nat) : Nat :=
  if illegalGainFen < 5_000_000 then 50_000_000 else 5 * illegalGainFen

/-- 精准倒挂反例：49,999 元罚款上限 50 万元，多赚 1 元至 50,000 元时上限反腰斩至 25 万元。 -/
theorem commercialBank_art73_art79_ceiling_inversion_witness :
    commercialBankMaxFineFen 4_999_900 = 50_000_000 ∧
    commercialBankMaxFineFen 5_000_000 = 25_000_000 ∧
    commercialBankMaxFineFen 5_000_000 * 2 = commercialBankMaxFineFen 4_999_900 := by
  decide

/-- 全称倒挂区间刻画：违法所得在 `[5 万元, 10 万元)` 内的任意数额，上限均严格低于无违法所得时的 50 万元。 -/
theorem commercialBank_art73_art79_inversion_band (gainFen : Nat)
    (hLo : 5_000_000 ≤ gainFen) (hHi : gainFen < 10_000_000) :
    commercialBankMaxFineFen gainFen < commercialBankMaxFineFen 0 := by
  unfold commercialBankMaxFineFen
  have hnot : ¬ gainFen < 5_000_000 := by omega
  simp [hnot]
  omega

/-- 修法方案 A：将分界线由 5 万元调至 10 万元（50 万 ÷ 5）；全称证明单调不降。 -/
def commercialBankPatchedThr10w (illegalGainFen : Nat) : Nat :=
  if illegalGainFen < 10_000_000 then 50_000_000 else 5 * illegalGainFen

theorem commercialBank_art73_art79_patchA_monotone (g1 g2 : Nat) (h : g1 ≤ g2) :
    commercialBankPatchedThr10w g1 ≤ commercialBankPatchedThr10w g2 := by
  unfold commercialBankPatchedThr10w
  split <;> split <;> omega

/-- 修法方案 B：保留 5 万元分界线，将低档上限与 5 倍口径对齐至 25 万元；全称证明单调不降。 -/
def commercialBankPatchedCap25w (illegalGainFen : Nat) : Nat :=
  if illegalGainFen < 5_000_000 then 25_000_000 else 5 * illegalGainFen

theorem commercialBank_art73_art79_patchB_monotone (g1 g2 : Nat) (h : g1 ≤ g2) :
    commercialBankPatchedCap25w g1 ≤ commercialBankPatchedCap25w g2 := by
  unfold commercialBankPatchedCap25w
  split <;> split <;> omega

/-! ## 四、《矿产资源法》（2024 修订，2025-07-01 施行）第 67 条第 1 款：10 万元临界点上限 50 万 → 30 万 -/

/-- 《矿产资源法》第 67 条第 1 款法定罚款上限（单位：分）：
- 没有采出或市场价值不足 10 万元（`< 10,000,000` 分）：上限 50 万元（`50,000,000` 分）；
- 市场价值 10 万元以上（`≥ 10,000,000` 分）：上限为市场价值的 3 倍。 -/
def mineralArt67MaxFineFen (marketValueFen : Nat) : Nat :=
  if marketValueFen < 10_000_000 then 50_000_000 else 3 * marketValueFen

/-- 精准倒挂反例：99,999 元上限 50 万元，多采 1 元至 100,000 元时上限反降至 30 万元（倒挂 20 万元）。 -/
theorem mineral_art67_ceiling_inversion_witness :
    mineralArt67MaxFineFen 9_999_900 = 50_000_000 ∧
    mineralArt67MaxFineFen 10_000_000 = 30_000_000 ∧
    mineralArt67MaxFineFen 10_000_000 + 20_000_000 = mineralArt67MaxFineFen 9_999_900 := by
  decide

/-- 全称精确倒挂区间刻画：市场价值满足 `10 万元 ≤ v` 且 `3v < 50 万元`（即 `[10 万, 50/3 万)`）时恒严格倒挂。 -/
theorem mineral_art67_inversion_band (valueFen : Nat)
    (hLo : 10_000_000 ≤ valueFen) (hHi : 3 * valueFen < 50_000_000) :
    mineralArt67MaxFineFen valueFen < mineralArt67MaxFineFen 0 := by
  unfold mineralArt67MaxFineFen
  have hnot : ¬ valueFen < 10_000_000 := by omega
  simp [hnot]
  omega

/-- 修法补丁：取 `max 50万元 (3 * v)`（或低档按 30 万元封顶）；全称证明全局单调不降。 -/
def mineralArt67PatchedMaxFineFen (marketValueFen : Nat) : Nat :=
  max 50_000_000 (3 * marketValueFen)

theorem mineral_art67_patched_monotone (v1 v2 : Nat) (h : v1 ≤ v2) :
    mineralArt67PatchedMaxFineFen v1 ≤ mineralArt67PatchedMaxFineFen v2 := by
  unfold mineralArt67PatchedMaxFineFen
  omega

/-! ## 五、《野生动物保护法》（2022 修订，2023-05-01 施行）第 55 条第 1 款：5,000 元临界点上限腰斩（10 万 → 5 万） -/

/-- 《野生动物保护法》第 55 条第 1 款法定罚款上限（单位：分）：
- 没有违法所得或违法所得不足 5,000 元（`< 500,000` 分）：上限 10 万元（`10,000,000` 分）；
- 违法所得 5,000 元以上（`≥ 500,000` 分）：上限为违法所得的 10 倍。 -/
def wildlifeArt55MaxFineFen (illegalGainFen : Nat) : Nat :=
  if illegalGainFen < 500_000 then 10_000_000 else 10 * illegalGainFen

/-- 精准倒挂反例：4,999 元上限 10 万元，多赚 1 元至 5,000 元时上限反腰斩至 5 万元。 -/
theorem wildlife_art55_ceiling_inversion_witness :
    wildlifeArt55MaxFineFen 499_900 = 10_000_000 ∧
    wildlifeArt55MaxFineFen 500_000 = 5_000_000 ∧
    wildlifeArt55MaxFineFen 500_000 * 2 = wildlifeArt55MaxFineFen 499_900 := by
  decide

/-- 全称倒挂区间刻画：违法所得在 `[5,000 元, 10,000 元)` 内的任意数额，上限均严格低于无违法所得时的 10 万元。 -/
theorem wildlife_art55_inversion_band (gainFen : Nat)
    (hLo : 500_000 ≤ gainFen) (hHi : gainFen < 1_000_000) :
    wildlifeArt55MaxFineFen gainFen < wildlifeArt55MaxFineFen 0 := by
  unfold wildlifeArt55MaxFineFen
  have hnot : ¬ gainFen < 500_000 := by omega
  simp [hnot]
  omega

/-- 修法补丁：将分界线由 5,000 元调至 10,000 元（10 万 ÷ 10）；全称证明单调不降。 -/
def wildlifeArt55PatchedMaxFineFen (illegalGainFen : Nat) : Nat :=
  if illegalGainFen < 1_000_000 then 10_000_000 else 10 * illegalGainFen

theorem wildlife_art55_patched_monotone (g1 g2 : Nat) (h : g1 ≤ g2) :
    wildlifeArt55PatchedMaxFineFen g1 ≤ wildlifeArt55PatchedMaxFineFen g2 := by
  unfold wildlifeArt55PatchedMaxFineFen
  split <;> split <;> omega

/-! ## 六、《公司法》（2023 修订，2024-07-01 施行）第 252 条：情节严重相对一般情形全区间倒挂 -/

/-- 为消除整数除法截断误差，将《公司法》第 252 条罚款统一按 `100 * fen`（百分之一分）精确建模：
- 一般情形（“可以处以五万元以上二十万元以下的罚款”，作出罚款时的法定下限 5 万元、上限 20 万元）：`[5 万元, 20 万元]` → `(500_000_000, 2_000_000_000)`；
- 情节严重（“处以……百分之五以上百分之十五以下的罚款”）：未出资/虚假出资金额 `u`（单位：分）的 `5%` 至 `15%` → `(5 * u, 15 * u)`。 -/
def companyArt252GeneralRange100 : Nat × Nat :=
  (500_000_000, 2_000_000_000)

def companyArt252SevereRange100 (unpaidFen : Nat) : Nat × Nat :=
  (5 * unpaidFen, 15 * unpaidFen)

/-- 精确全区间倒挂反例：
- 当未出资金额为 30 万元（`30,000,000` 分）时，“情节严重”最高罚款仅 4.5 万元，反严格低于“一般情形”作出罚款时的法定下限 5 万元；
- 当未出资金额为 100 万元（`100,000,000` 分）时，“情节严重”最高罚款 15 万元，仍低于“一般情形”最高罚款 20 万元。 -/
theorem company_art252_complete_interval_inversion_witness :
    (companyArt252SevereRange100 30_000_000).2 < companyArt252GeneralRange100.1 ∧
    (companyArt252SevereRange100 100_000_000).2 < companyArt252GeneralRange100.2 := by
  decide

/-- 全称倒挂三区间刻画：
1. `15 * u < 500_000_000`（`u < 100/3` 万元）：加重档上限严格低于轻档下限（全区间倒挂）；
2. `5 * u < 500_000_000`（`u < 100` 万元）：加重档下限严格低于轻档下限；
3. `15 * u < 2_000_000_000`（`u < 400/3` 万元）：加重档上限严格低于轻档上限。 -/
theorem company_art252_inversion_bands (u : Nat) :
    (15 * u < 500_000_000 → (companyArt252SevereRange100 u).2 < companyArt252GeneralRange100.1) ∧
    (5 * u < 500_000_000 → (companyArt252SevereRange100 u).1 < companyArt252GeneralRange100.1) ∧
    (15 * u < 2_000_000_000 → (companyArt252SevereRange100 u).2 < companyArt252GeneralRange100.2) := by
  unfold companyArt252SevereRange100 companyArt252GeneralRange100
  omega

/-- 修法补丁：为“情节严重”增设不低于一般档下限/上限的保底条款，全称证明加重档下限与上限均不低于一般档。 -/
def companyArt252SeverePatched100 (unpaidFen : Nat) : Nat × Nat :=
  (max companyArt252GeneralRange100.1 (5 * unpaidFen),
   max companyArt252GeneralRange100.2 (15 * unpaidFen))

theorem company_art252_patched_order_preserving (u : Nat) :
    companyArt252GeneralRange100.1 ≤ (companyArt252SeverePatched100 u).1 ∧
    companyArt252GeneralRange100.2 ≤ (companyArt252SeverePatched100 u).2 ∧
    (companyArt252SeverePatched100 u).1 ≤ (companyArt252SeverePatched100 u).2 := by
  unfold companyArt252SeverePatched100 companyArt252GeneralRange100
  omega

/-! ## 七、《证券法》（2019 修订，2020-03-01 施行）第 181 条第 1 款：已发行欺诈相对未发行全区间倒挂 -/

/-- 将《证券法》第 181 条第 1 款统一按 `10 * fen`（十分之一分）精确建模：
- 尚未发行证券：`[200 万元, 2,000 万元]` → `(2_000_000_000, 20_000_000_000)`；
- 已经发行证券：非法所募资金 `r`（分）的 `10%` 至 `1 倍` → `(r, 10 * r)`。
对照同条第 2 款（控股股东、实控人）：已明文增设“不足二千万元的，处以二百万元以上二千万元以下罚款”。 -/
def securitiesArt181UnissuedRange10 : Nat × Nat :=
  (2_000_000_000, 20_000_000_000)

def securitiesArt181IssuedRange10 (raisedFen : Nat) : Nat × Nat :=
  (raisedFen, 10 * raisedFen)

/-- 精确全区间倒挂反例：
- 非法募资 100 万元（`100,000,000` 分）时，“已经发行”法定最高罚款（100 万元）严格低于“尚未发行”法定最低罚款（200 万元）；
- 非法募资 1,000 万元时，“已经发行”法定最高罚款（1,000 万元）仍仅为“尚未发行”上限（2,000 万元）的一半。 -/
theorem securities_art181_complete_interval_inversion_witness :
    (securitiesArt181IssuedRange10 100_000_000).2 < securitiesArt181UnissuedRange10.1 ∧
    (securitiesArt181IssuedRange10 1_000_000_000).2 < securitiesArt181UnissuedRange10.2 := by
  decide

/-- 全称倒挂区间刻画：募资 `< 200 万元` 发生全区间倒挂，募资 `< 2,000 万元` 下限与上限同步倒挂。 -/
theorem securities_art181_inversion_bands (raisedFen : Nat) :
    (raisedFen < 200_000_000 → (securitiesArt181IssuedRange10 raisedFen).2 < securitiesArt181UnissuedRange10.1) ∧
    (raisedFen < 2_000_000_000 →
      (securitiesArt181IssuedRange10 raisedFen).1 < securitiesArt181UnissuedRange10.1 ∧
      (securitiesArt181IssuedRange10 raisedFen).2 < securitiesArt181UnissuedRange10.2) := by
  unfold securitiesArt181IssuedRange10 securitiesArt181UnissuedRange10
  omega

/-- 修法补丁（对齐同条第 2 款补齐“非法所募资金不足二千万元的，处以二百万元以上二千万元以下罚款”）：全称保序且单调。 -/
def securitiesArt181IssuedPatched10 (raisedFen : Nat) : Nat × Nat :=
  if raisedFen < 2_000_000_000 then securitiesArt181UnissuedRange10 else securitiesArt181IssuedRange10 raisedFen

theorem securities_art181_patched_monotone (r1 r2 : Nat) (h : r1 ≤ r2) :
    (securitiesArt181IssuedPatched10 r1).1 ≤ (securitiesArt181IssuedPatched10 r2).1 ∧
    (securitiesArt181IssuedPatched10 r1).2 ≤ (securitiesArt181IssuedPatched10 r2).2 ∧
    securitiesArt181UnissuedRange10.1 ≤ (securitiesArt181IssuedPatched10 r1).1 ∧
    securitiesArt181UnissuedRange10.2 ≤ (securitiesArt181IssuedPatched10 r1).2 := by
  unfold securitiesArt181IssuedPatched10 securitiesArt181IssuedRange10 securitiesArt181UnissuedRange10
  split <;> split <;> omega

/-! ## 八、《反垄断法》（2022 修正，2022-08-01 施行）第 56 条第 1 款、第 58 条、第 62 条（兼验第 63 条加重倍数） -/

/-- 将《反垄断法》罚则上限按 `100 * fen`（百分之一分）精确建模，消除百分比截断误差：
- 第 58 条违法实施集中：不具有排除限制竞争效果上限 `500 万元`；具有或可能具有排除限制竞争效果上限 `10% × sales`（无零销售额兜底）；
- 第 56 条第 1 款垄断协议：无销售额上限 `500 万元`、尚未实施上限 `300 万元`、达成并实施且有销售额上限 `10% × sales`；
- 第 62 条阻碍调查：无销售额上限 `500 万元`、有销售额上限 `1% × sales`。 -/
def antimonopolyArt58HarmlessCap100 : Nat := 50_000_000_000   -- 500 万元 × 100
def antimonopolyArt58HarmfulCap100 (salesFen : Nat) : Nat := 10 * salesFen

def antimonopolyArt56ImplementedCap100 (salesFen : Nat) : Nat :=
  if salesFen = 0 then 50_000_000_000 else 10 * salesFen

def antimonopolyArt56UnimplementedCap100 : Nat := 30_000_000_000 -- 300 万元 × 100

def antimonopolyArt62Cap100 (salesFen : Nat) : Nat :=
  if salesFen = 0 then 50_000_000_000 else salesFen

/-- 第 58 条精准反例：新设零销售额主体（`sales = 0`）违法实施严重排除限制竞争的集中，法定罚款上限竟为 0 元，
远低于不具有排除限制竞争效果的 500 万元上限；年销售额 1,000 万元主体上限亦仅 100 万元。 -/
theorem antimonopoly_art58_harmful_below_harmless_witness :
    antimonopolyArt58HarmfulCap100 0 = 0 ∧
    antimonopolyArt58HarmfulCap100 0 < antimonopolyArt58HarmlessCap100 ∧
    antimonopolyArt58HarmfulCap100 1_000_000_000 < antimonopolyArt58HarmlessCap100 := by
  decide

/-- 第 58 条全称倒挂区间（兼验第 63 条 2–5 倍加重系数）：对任意 `sales < 5,000 万元` 与任意加重倍数 `k ≥ 1`，
有害集中的最高罚款（含第 63 条加重后）均严格低于无害集中。 -/
theorem antimonopoly_art58_inversion_band_and_art63 (salesFen k : Nat)
    (hSales : salesFen < 5_000_000_000) (hk : k ≥ 1) :
    k * antimonopolyArt58HarmfulCap100 salesFen < k * antimonopolyArt58HarmlessCap100 := by
  unfold antimonopolyArt58HarmfulCap100 antimonopolyArt58HarmlessCap100
  have hbase : 10 * salesFen < 50_000_000_000 := by omega
  exact Nat.mul_lt_mul_of_pos_left hbase (by omega)

/-- 第 56 条第 1 款双重倒挂反例：销售额 100 万元时达成并实施垄断协议上限仅 10 万元，
同时严格低于无销售额时的 500 万元上限与“尚未实施”时的 300 万元上限。 -/
theorem antimonopoly_art56_zero_and_unimplemented_witness :
    antimonopolyArt56ImplementedCap100 100_000_000 < antimonopolyArt56ImplementedCap100 0 ∧
    antimonopolyArt56ImplementedCap100 100_000_000 < antimonopolyArt56UnimplementedCap100 := by
  decide

/-- 第 62 条阻碍调查超宽倒挂反例与全称区间：销售额 1 亿元单位上限仅 100 万元，严格低于零销售额的 500 万元；
整个 `(0 元, 5 亿元)` 区间全部严格倒挂。 -/
theorem antimonopoly_art62_obstruction_inversion_witness :
    antimonopolyArt62Cap100 10_000_000_000 < antimonopolyArt62Cap100 0 := by
  decide

theorem antimonopoly_art62_inversion_band (salesFen : Nat)
    (hPos : 0 < salesFen) (hLt : salesFen < 50_000_000_000) :
    antimonopolyArt62Cap100 salesFen < antimonopolyArt62Cap100 0 := by
  unfold antimonopolyArt62Cap100
  have hne : salesFen ≠ 0 := by omega
  simp [hne]
  omega

/-- 修法补丁（对第 56、58、62 条统一采取“按比例计算不足 500 万元的，处 500 万元以下罚款”）：全称单调不降。 -/
def antimonopolyPatchedCap100 (ratePct salesFen : Nat) : Nat :=
  max 50_000_000_000 (ratePct * salesFen)

theorem antimonopoly_patched_monotone (ratePct s1 s2 : Nat) (h : s1 ≤ s2) :
    antimonopolyPatchedCap100 ratePct s1 ≤ antimonopolyPatchedCap100 ratePct s2 := by
  unfold antimonopolyPatchedCap100
  have hm : ratePct * s1 ≤ ratePct * s2 := Nat.mul_le_mul_left ratePct h
  omega

/-! ## 九、《公司法》第 265 条第（二）项（50% 真空）与《公共文化服务保障法》第 62 条第 1 款（5,000 元重叠冲突） -/

/-- 《公司法》（2023 修订）第 265 条第（二）项控股股东定义字面条件（以精确整数比 `share / total` 建模，避免浮点）：
- 第一支：“超过百分之五十”（`2 * share > total`）；
- 第二支：“虽然低于百分之五十，但足以产生重大影响”（`2 * share < total`）。 -/
def companyArt265Branch1 (share total : Nat) : Bool := decide (2 * share > total)
def companyArt265Branch2Literal (share total : Nat) : Bool := decide (2 * share < total)

/-- 严格真空证明：当股东出资/持股恰好占 50%（`2 * share = total`）时，两支字面条件同时为假，落入定义真空。 -/
theorem company_art265_exact_fifty_percent_gap (share : Nat) :
    companyArt265Branch1 share (2 * share) = false ∧
    companyArt265Branch2Literal share (2 * share) = false := by
  unfold companyArt265Branch1 companyArt265Branch2Literal
  simp

/-- 修法补丁：将第二支“低于百分之五十”修订为“不超过百分之五十”（`2 * share ≤ total`）后，两支全称互斥且无真空。 -/
def companyArt265Branch2Patched (share total : Nat) : Bool := decide (2 * share ≤ total)

theorem company_art265_patched_partition (share total : Nat) :
    (companyArt265Branch1 share total = true ∨ companyArt265Branch2Patched share total = true) ∧
    ¬ (companyArt265Branch1 share total = true ∧ companyArt265Branch2Patched share total = true) := by
  unfold companyArt265Branch1 companyArt265Branch2Patched
  simp only [decide_eq_true_eq]
  omega

/-- 《公共文化服务保障法》第 62 条第 1 款字面含本数条件（单位：分，5,000 元 = `500,000` 分）：
- 高档：“违法所得五千元以上的”（`≥ 500,000`），必处 2–5 倍罚款；
- 低档：“没有违法所得或者违法所得五千元以下的”（`≤ 500,000`），可以处 1 万元以下罚款。 -/
def publicCultureArt62High (gainFen : Nat) : Bool := decide (gainFen ≥ 500_000)
def publicCultureArt62LowLiteral (gainFen : Nat) : Bool := decide (gainFen ≤ 500_000)

/-- 严格重叠冲突证明：违法所得恰好 5,000 元（`500,000` 分）时，高低两档同时命中且处罚性质与上限（2.5 万元 vs 1 万元）冲突。 -/
theorem publicCulture_art62_boundary_overlap_at_5000 :
    publicCultureArt62High 500_000 = true ∧
    publicCultureArt62LowLiteral 500_000 = true ∧
    (5 * 500_000 : Nat) > 1_000_000 := by
  decide

/-- 修法补丁：将低档改为不含本数的“不足五千元”（`< 500,000`），全称证明两档互斥无真空且上限单调不降。 -/
def publicCultureArt62LowPatched (gainFen : Nat) : Bool := decide (gainFen < 500_000)
def publicCultureArt62PatchedCapFen (gainFen : Nat) : Nat :=
  if gainFen < 500_000 then 1_000_000 else 5 * gainFen

theorem publicCulture_art62_patched_disjoint_and_monotone (g1 g2 : Nat) (h : g1 ≤ g2) :
    (publicCultureArt62High g1 = true ∨ publicCultureArt62LowPatched g1 = true) ∧
    ¬ (publicCultureArt62High g1 = true ∧ publicCultureArt62LowPatched g1 = true) ∧
    publicCultureArt62PatchedCapFen g1 ≤ publicCultureArt62PatchedCapFen g2 := by
  unfold publicCultureArt62High publicCultureArt62LowPatched publicCultureArt62PatchedCapFen
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

/-! ## 十、年龄、授权报告期与跨法 15 日行政复议期限冲突（《公证法》《立法法》《行政复议法》× 四部旧法） -/

/-- 《公证法》第 18 条第（二）项（25 周岁以上 65 周岁以下，含本数）与第 24 条第（二）项（年满 65 周岁予以免职，含本数）。 -/
def notaryArt18EligibleLiteral (age : Nat) : Bool := decide (25 ≤ age ∧ age ≤ 65)
def notaryArt24Dismissal (age : Nat) : Bool := decide (age ≥ 65)

/-- 严格重叠证明：恰好年满 65 周岁的公民同时满足《公证法》第 18 条任职年龄资格与第 24 条法定免职条件。 -/
theorem notary_art18_art24_age_65_overlap :
    notaryArt18EligibleLiteral 65 = true ∧ notaryArt24Dismissal 65 = true := by
  decide

/-- 修法补丁：将第 18 条“六十五周岁以下”修订为不含本数的“不满六十五周岁”（`age < 65`），
全称证明对所有年满 25 周岁的公民，任职资格与超龄免职严格互斥且无年龄真空。 -/
def notaryArt18EligiblePatched (age : Nat) : Bool := decide (25 ≤ age ∧ age < 65)

theorem notary_art18_art24_patched_disjoint_and_exhaustive (age : Nat) (h25 : 25 ≤ age) :
    (notaryArt18EligiblePatched age = true ∨ notaryArt24Dismissal age = true) ∧
    ¬ (notaryArt18EligiblePatched age = true ∧ notaryArt24Dismissal age = true) := by
  unfold notaryArt18EligiblePatched notaryArt24Dismissal
  simp only [decide_eq_true_eq]
  omega

/-- 《立法法》（2023 修正）第 13 条：授权期限上限 5 年（60 个月）无下限，报告须于“届满的六个月以前”完成（`reportMonth + 6 ≤ authMonths`）。 -/
def legislationArt13ReportValid (authMonths reportMonth : Nat) : Prop :=
  reportMonth + 6 ≤ authMonths

/-- 严格无解证明：当授权期限 `authMonths ∈ {1, 2, 3, 4, 5}` 个月时，不存在任何非负报告时点满足“届满前六个月报告”。 -/
theorem legislation_art13_short_auth_report_unsat (authMonths : Nat)
    (hLo : 1 ≤ authMonths) (hHi : authMonths ≤ 5) :
    ∀ reportMonth : Nat, ¬ legislationArt13ReportValid authMonths reportMonth := by
  intro r h
  unfold legislationArt13ReportValid at h
  omega

/-- 修法补丁：增补“授权期限不足六个月的，应当在期限届满前报告”，全称证明对任意正整数月数 `authMonths ≥ 1` 恒可履行。 -/
def legislationArt13ReportPatched (authMonths reportMonth : Nat) : Prop :=
  if authMonths < 6 then reportMonth ≤ authMonths else legislationArt13ReportValid authMonths reportMonth

theorem legislation_art13_patched_always_solvable (authMonths : Nat) (_hPos : authMonths ≥ 1) :
    ∃ reportMonth : Nat, legislationArt13ReportPatched authMonths reportMonth := by
  by_cases h6 : authMonths < 6
  · exact ⟨authMonths, by simp [legislationArt13ReportPatched, h6]⟩
  · refine ⟨authMonths - 6, ?_⟩
    simp only [legislationArt13ReportPatched, h6, ↓reduceIte, legislationArt13ReportValid]
    omega

/-- 《行政复议法》（2023 修订，2024-01-01 施行）第 20 条第 1 款 60 日复议底线及其但书（仅允许特别法超过 60 日）
与 4 部 1990 年代旧法 6 处 15 日复议期之直接跨法冲突：其中《烟草专卖法》第 41 条、《进出境动植物检疫法》第 44 条、
《注册会计师法》（固定镜像 2014 版）第 11/13/41 条共 5 处为【Z3 独家】新发现，另含语义扫雷已检出的《矿山安全法》第 45 条。 -/
def adminReconsiderArt20AllowsOverride (specialDays : Nat) : Bool :=
  decide (specialDays > 60)

def adminReconsiderArt20Timely (filingDay : Nat) : Bool :=
  decide (filingDay ≤ 60)

def legacy15DayTimely (filingDay : Nat) : Bool :=
  decide (filingDay ≤ 15)

/-- 严格跨法冲突证明：
1. 15 日短期限不满足《行政复议法》第 20 条“超过六十日”的特别法例外门槛；
2. 当事人在第 16 日至第 60 日（共 45 日完整冲突窗口）内申请行政复议时，旧法判定逾期失权，而《行政复议法》第 20 条判定合法有效。 -/
theorem reconsideration_15day_clashes_with_art20 (filingDay : Nat)
    (hLo : 16 ≤ filingDay) (hHi : filingDay ≤ 60) :
    adminReconsiderArt20AllowsOverride 15 = false ∧
    legacy15DayTimely filingDay = false ∧
    adminReconsiderArt20Timely filingDay = true := by
  unfold adminReconsiderArt20AllowsOverride legacy15DayTimely adminReconsiderArt20Timely
  simp only [decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- 修法补丁：将四部旧法复议期限统一对齐至《行政复议法》60 日底线（或改写为“依法申请行政复议”）后，全称零冲突。 -/
def patchedReconsiderTimely (filingDay : Nat) : Bool :=
  decide (filingDay ≤ 60)

theorem reconsideration_patched_consistent (filingDay : Nat) :
    patchedReconsiderTimely filingDay = adminReconsiderArt20Timely filingDay := by
  rfl

end CnLaw.Semantics.NationalZ3Discoveries
