import CnLaw.Semantics.Social.HazardousChemicals.Common

/-!
# 《中华人民共和国危险化学品安全法》第九章 法律责任（上：不含第 100 条，第 98–99、101–107 条）

本模块基于 2025 年 12 月 27 日通过、2026 年 5 月 1 日施行的《中华人民共和国危险化学品安全法》
（`cn_06_030`）官方原文，严格避开主分支既有第 100 条，对第九章前半段 9 条（第 98–99、101–107 条）
进行纯内核三态建模、精确整数“分”（1 元 = 100 分）罚款幅度验证与全称双向性质证明。

## 核心法律发现与两项未核验候选解释分歧（留交法学复核）
1. **第 98 条精确十万元货值衔接边界与第 3 款无害化处理转致分歧（`art98_restricted_use_disposal_candidates_disagreement_iff`）**：
   - 第 98 条第 1 款以精确整数分 `10_000_000`（10 万元）分档：不足 10 万元罚 `[30_000_000, 50_000_000]` 分，10 万元以上罚 `[5 × valueFen, 10 × valueFen]` 分；在临界点 `10_000_000` 分处，高档下限恰为 `50_000_000` 分（与低档上限无缝衔接，单调递增无倒挂）。
   - 第 98 条第 2 款对“有前款规定行为的”要求责令无害化处理，而第 3 款对违反国家限制性使用规定仅转致“依照本条第一款的规定处理、处罚”，未明示是否并及第 2 款无害化处理。模型以两项 `.unverified` 候选解释并列呈现，并严格区分“一方成立、另一方明确否定（严格相反，9 组组合中仅 1 组）”与“一方成立、另一方因事实未明保持待核（9 组组合中仅 1 组）”。
2. **第 63 条与第 107 条第 4 款“互联网购买剧毒/易制爆危化品”罚则衔接留白（`art107_online_purchase_candidates_disagreement_iff`）**：
   - 第 63 条同时禁止在互联网上“销售、购买”剧毒化学品、易制爆危险化学品；但第 107 条第 4 款仅明文处罚“在互联网上销售”，第 107 条第 2 款则仅处罚无第 58 条凭证的单位或禁止范围个人购买。模型以双 `.unverified` 候选解释精确区分：在网购成立下的 9 组输入中，仅“非禁购个人且明确持有第 58 条凭证”1 组呈严格相反（一是、一否），另有 3 组因主体或凭证事实未查明而呈“扩张成立、文义待核”，不将待核结果混同为确定持证。
-/

namespace CnLaw.Semantics.Social.HazardousChemicals.LegalLiabilityPart1

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.Interpretation
open CnLaw.Semantics.Social.HazardousChemicals.Common

/-! ## 第九十八条与第九十九条：国家禁止/限制类罚则与建设项目违规罚则 -/

/-- 第九十八条：生产使用经营国家禁止危化品或违反限制性使用规定的处置及精确整数分罚款区间。
金额单位统一为分（1 元 = 100 分，10 万元 = `10_000_000` 分）。 -/
@[legal_model] structure Art98Facts where
  prohibitedActivity : FactStatus
  restrictedUseViolation : FactStatus
  hasIllegalGains : FactStatus
  /-- 违法货值金额（分）；未核传 `none`。 -/
  goodsValueFen : Option Nat
  /-- 拟处罚款金额（分）；未核传 `none`。 -/
  fineFen : Option Nat

/-- 第九十八条第 1 款货值分档罚款精确区间校验（单位：分）：
- `goodsValue < 10_000_000`（不足十万元）：`[30_000_000, 50_000_000]`（30 万至 50 万元）；
- `10_000_000 ≤ goodsValue`（十万元以上）：`[5 * goodsValue, 10 * goodsValue]`（货值五倍以上十倍以下）。 -/
@[legal_auxiliary "第九十八条第一款精确整数分货值分档罚款幅度检验"]
def art98FineInBand (goodsValueFen fineFen : Option Nat) : FactStatus :=
  match goodsValueFen, fineFen with
  | some v, some f =>
    if v < 10000000 then
      FactStatus.ofBool (decide (30000000 ≤ f ∧ f ≤ 50000000))
    else
      FactStatus.ofBool (decide (5 * v ≤ f ∧ f ≤ 10 * v))
  | _, _ => .undetermined

/-- 第九十八条：输出四元组（1）第一款停止活动与没收危化品工具原料触发；（2）有违法所得时没收违法所得触发；
（3）第二款对禁止类活动责令无害化处理触发；（4）拟处罚款落入精确分档幅度内（独立于责任成立检验，避免反推违法）。 -/
@[legal_model] def art98ProhibitedAndRestrictedLiabilityModel :
    LegalModel (Art98Facts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 98, "1"⟩
      "生产、使用、经营国家禁止生产、使用、经营的危险化学品的，由应急管理部门责令停止生产、使用、经营活动，有违法所得的，没收违法所得，并没收违法生产、使用、经营的危险化学品以及用于违法生产、使用、经营的工具、设备、原料等；违法生产、使用、经营的危险化学品货值金额不足十万元的，并处三十万元以上五十万元以下的罚款；货值金额十万元以上的，并处货值金额五倍以上十倍以下的罚款。")
    "实施禁止类生产使用经营或违反国家限制性使用规定均触发第一款责令停止、没收违法所得（如有）、没收涉案物品及按十万元货值分档罚款；对禁止类活动还须依据第二款责令无害化处理。"
    "金额单位统一采用精确整数分（1 元 = 100 分）；第 3 款是否延伸适用第 2 款无害化处理另以候选解释对显式呈现。"
    (fun f =>
      let p1Triggered := f.prohibitedActivity.or f.restrictedUseViolation
      let confiscateGains := p1Triggered.and f.hasIllegalGains
      let harmlessDisposalP2 := f.prohibitedActivity
      (p1Triggered, confiscateGains, harmlessDisposalP2, art98FineInBand f.goodsValueFen f.fineFen))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 98, "2"⟩ "有前款规定行为的，应急管理部门还应当责令其对所生产、使用、经营的危险化学品进行无害化处理。")
        "第二款：有前款规定行为的还应当责令无害化处理。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 98, "3"⟩ "违反国家关于危险化学品使用的限制性规定使用危险化学品的，依照本条第一款的规定处理、处罚。")
        "第三款：违反使用限制性规定依照第一款处理处罚。"])
    (externalFacts := ["是否实施禁止类生产使用经营、是否违反限制性使用规定、是否有违法所得、货值金额（分）、拟处罚款金额（分）。"])

/-- 第九十八条：停止没收、违法所得没收、第二款无害化处理与精确分档罚款四输出全称充要条件。 -/
theorem art98_prohibited_and_restricted_liability_iff (f : Art98Facts) :
    let r := art98ProhibitedAndRestrictedLiabilityModel.expected f
    (r.1 = .established ↔ f.prohibitedActivity = .established ∨ f.restrictedUseViolation = .established) ∧
    (r.1 = .negated ↔ f.prohibitedActivity = .negated ∧ f.restrictedUseViolation = .negated) ∧
    (r.2.1 = .established ↔
      (f.prohibitedActivity = .established ∨ f.restrictedUseViolation = .established) ∧
      f.hasIllegalGains = .established) ∧
    (r.2.1 = .negated ↔
      (f.prohibitedActivity = .negated ∧ f.restrictedUseViolation = .negated) ∨
      f.hasIllegalGains = .negated) ∧
    (r.2.2.1 = .established ↔ f.prohibitedActivity = .established) ∧
    (r.2.2.1 = .negated ↔ f.prohibitedActivity = .negated) ∧
    (r.2.2.2 = .established ↔
      ∃ v fin, f.goodsValueFen = some v ∧ f.fineFen = some fin ∧
        ((v < 10000000 ∧ 30000000 ≤ fin ∧ fin ≤ 50000000) ∨
         (10000000 ≤ v ∧ 5 * v ≤ fin ∧ fin ≤ 10 * v))) ∧
    (r.2.2.2 = .negated ↔
      ∃ v fin, f.goodsValueFen = some v ∧ f.fineFen = some fin ∧
        ((v < 10000000 ∧ (fin < 30000000 ∨ 50000000 < fin)) ∨
         (10000000 ≤ v ∧ (fin < 5 * v ∨ 10 * v < fin)))) := by
  unfold art98ProhibitedAndRestrictedLiabilityModel LegalModel.literal art98FineInBand
  dsimp only
  simp only [and_est_iff, and_neg_iff, or_est_iff, or_neg_iff]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_, ?_⟩
  · cases hv : f.goodsValueFen with
    | none => simp
    | some v =>
      cases hf : f.fineFen with
      | none => simp
      | some fin =>
        by_cases hlt : v < 10000000
        · have hge : ¬ 10000000 ≤ v := Nat.not_le.mpr hlt
          by_cases hb : 30000000 ≤ fin ∧ fin ≤ 50000000
          · simp [hlt, hge, hb, FactStatus.ofBool]
          · simp [hlt, hge, hb, FactStatus.ofBool]
        · have hge : 10000000 ≤ v := Nat.le_of_not_lt hlt
          by_cases hb : 5 * v ≤ fin ∧ fin ≤ 10 * v
          · simp [hlt, hge, hb, FactStatus.ofBool]
          · simp [hlt, hge, hb, FactStatus.ofBool]
  · cases hv : f.goodsValueFen with
    | none => simp
    | some v =>
      cases hf : f.fineFen with
      | none => simp
      | some fin =>
        by_cases hlt : v < 10000000
        · have hge : ¬ 10000000 ≤ v := Nat.not_le.mpr hlt
          by_cases hb : 30000000 ≤ fin ∧ fin ≤ 50000000
          · have hnb : ¬ (fin < 30000000 ∨ 50000000 < fin) := by omega
            simp [hlt, hge, hb, hnb, FactStatus.ofBool]
          · have hnb : fin < 30000000 ∨ 50000000 < fin := by omega
            simp [hlt, hge, hb, hnb, FactStatus.ofBool]
        · have hge : 10000000 ≤ v := Nat.le_of_not_lt hlt
          by_cases hb : 5 * v ≤ fin ∧ fin ≤ 10 * v
          · have hnb : ¬ (fin < 5 * v ∨ 10 * v < fin) := by omega
            simp [hlt, hge, hb, hnb, FactStatus.ofBool]
          · have hnb : fin < 5 * v ∨ 10 * v < fin := by omega
            simp [hlt, hge, hb, hnb, FactStatus.ofBool]

/-- 第九十八条十万元（`10_000_000` 分）货值分界无倒挂连续衔接定理：
`9_999_999` 分适用 `[30万, 50万]`，`10_000_000` 分起适用 `[50万, 100万]`，临界点下限恰等于低档上限 50 万元。 -/
theorem art98_threshold_boundary_continuity :
    let check (v fin : Nat) :=
      (art98ProhibitedAndRestrictedLiabilityModel.expected
        ⟨.established, .negated, .negated, some v, some fin⟩).2.2.2
    check 9999999 30000000 = .established ∧
    check 9999999 50000000 = .established ∧
    check 9999999 50000001 = .negated ∧
    check 10000000 49999999 = .negated ∧
    check 10000000 50000000 = .established ∧
    check 10000000 100000000 = .established ∧
    check 10000000 100000001 = .negated := by
  decide

/-- 第九十八条第 3 款违反限制性使用规定是否适用第 2 款责令无害化处理双候选解释（均标 `.unverified`）：
- `art98RestrictedDisposalLiteralCandidate`：严格文义读法，第 3 款仅转致第 1 款，不自动触发第 2 款责令无害化处理（对应模型第 3 输出）；
- `art98RestrictedDisposalPurposiveCandidate`：目的体系读法，第 3 款并及第 2 款责令无害化处理（对应模型第 1 输出）。 -/
@[legal_auxiliary "第九十八条第三款无害化处理转致未核验候选解释（严格文义仅限第一款）"]
def art98RestrictedDisposalLiteralCandidate : Candidate (FactStatus × FactStatus) where
  id := "hc_art98_p3_disposal_literal_p1_only"
  provisionId := "cn_06_030#98#3"
  methods := [.literal]
  basis :=
    { kind := .statutoryText
      sourceTitle := "中华人民共和国危险化学品安全法（第九十八条第二款、第三款）"
      effectiveDate := some 20260501
      scopeNote := "第 3 款明确表述‘依照本条第一款的规定处理、处罚’，字面未涵盖第 2 款无害化处理，留交法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun p =>
    (art98ProhibitedAndRestrictedLiabilityModel.expected ⟨p.1, p.2, .negated, none, none⟩).2.2.1 =
      .established

@[legal_auxiliary "第九十八条第三款无害化处理转致未核验候选解释（目的体系并及第二款）"]
def art98RestrictedDisposalPurposiveCandidate : Candidate (FactStatus × FactStatus) where
  id := "hc_art98_p3_disposal_purposive_with_p2"
  provisionId := "cn_06_030#98#3"
  methods := [.purposive, .systematic]
  basis :=
    { kind := .statutoryText
      sourceTitle := "中华人民共和国危险化学品安全法（第九十八条第二款、第三款）"
      effectiveDate := some 20260501
      scopeNote := "体系目的读法认为违反限制性使用规定经第 3 款归入第 1 款处置后，一并适用第 2 款责令无害化处理，留交法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun p =>
    (art98ProhibitedAndRestrictedLiabilityModel.expected ⟨p.1, p.2, .negated, none, none⟩).1 =
      .established

/-- 第九十八条第 3 款双候选解释三态对照充要条件（9 组三态组合严格分列）：
1. **严格相反（一是、一否，9 组中仅 1 组）**：当且仅当 `prohibited = .negated ∧ restricted = .established`；
2. **事实待核分离（一是、一待核，9 组中仅 1 组）**：当且仅当 `prohibited = .undetermined ∧ restricted = .established`；
3. **是否已证成存在差异（成立 vs 未成立，以上两组之并）**：当且仅当 `prohibited ≠ .established ∧ restricted = .established`。 -/
theorem art98_restricted_use_disposal_candidates_disagreement_iff
    (prohibited restricted : FactStatus) :
    let out := art98ProhibitedAndRestrictedLiabilityModel.expected ⟨prohibited, restricted, .negated, none, none⟩
    ((out.1 = .established ∧ out.2.2.1 = .negated) ↔
      (prohibited = .negated ∧ restricted = .established)) ∧
    ((out.1 = .established ∧ out.2.2.1 = .undetermined) ↔
      (prohibited = .undetermined ∧ restricted = .established)) ∧
    ((out.1 = .established ∧ out.2.2.1 ≠ .established) ↔
      (prohibited ≠ .established ∧ restricted = .established)) := by
  cases prohibited <;> cases restricted <;> decide

/-- 第九十八条第 3 款双候选解释非重言见证（含已知事实双否、双真、严格相反，及未知事实待核分离见证）。 -/
theorem art98_restricted_use_disposal_disagree_witness :
    art98RestrictedDisposalLiteralCandidate.status = .unverified ∧
    art98RestrictedDisposalPurposiveCandidate.status = .unverified ∧
    (art98ProhibitedAndRestrictedLiabilityModel.expected ⟨.negated, .negated, .negated, none, none⟩).1 = .negated ∧
    (art98ProhibitedAndRestrictedLiabilityModel.expected ⟨.negated, .negated, .negated, none, none⟩).2.2.1 = .negated ∧
    (art98ProhibitedAndRestrictedLiabilityModel.expected ⟨.established, .negated, .negated, none, none⟩).1 = .established ∧
    (art98ProhibitedAndRestrictedLiabilityModel.expected ⟨.established, .negated, .negated, none, none⟩).2.2.1 = .established ∧
    (art98ProhibitedAndRestrictedLiabilityModel.expected ⟨.negated, .established, .negated, none, none⟩).1 = .established ∧
    (art98ProhibitedAndRestrictedLiabilityModel.expected ⟨.negated, .established, .negated, none, none⟩).2.2.1 = .negated ∧
    (art98ProhibitedAndRestrictedLiabilityModel.expected ⟨.undetermined, .established, .negated, none, none⟩).1 = .established ∧
    (art98ProhibitedAndRestrictedLiabilityModel.expected ⟨.undetermined, .established, .negated, none, none⟩).2.2.1 = .undetermined ∧
    DisagreeOn (fun _ => True)
      art98RestrictedDisposalLiteralCandidate.holds
      art98RestrictedDisposalPurposiveCandidate.holds := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide,
    ⟨(.negated, .established), trivial,
      Or.inr ⟨by simp [art98RestrictedDisposalPurposiveCandidate]; decide,
              by simp [art98RestrictedDisposalLiteralCandidate]; decide⟩⟩⟩

/-- 第九十九条：五项建设项目违规（及港口建设项目由港口行政管理部门处罚）的两档单位与个人精确分罚款。 -/
@[legal_model] structure Art99Facts where
  anyFiveConstructionViolations : FactStatus
  isPortConstructionProject : FactStatus
  overdueNotCorrected : FactStatus
  unitFineFen : Option Nat
  personFineFen : Option Nat

/-- 第九十九条：初犯责令停建/停产停业整顿限期改正，单位 `[10万, 50万]`、直接责任人 `[2万, 5万]`；
逾期未改正单位升格 `[50万, 100万]`、直接责任人升格 `[5万, 10万]`；港口项目由港口行政管理部门处罚。 -/
@[legal_model] def art99ConstructionLiabilityModel :
    LegalModel (Art99Facts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 99, "1"⟩
      "有下列情形之一的，由负有危险化学品安全监督管理职责的部门按照职责分工责令停止建设或者停产停业整顿，限期改正，并处十万元以上五十万元以下的罚款，对其直接负责的主管人员和其他直接责任人员处二万元以上五万元以下的罚款；逾期未改正的，处五十万元以上一百万元以下的罚款，对其直接负责的主管人员和其他直接责任人员处五万元以上十万元以下的罚款：")
    "五项危化品建设项目违规触发责令停建/停产停业整顿限期改正及初犯单位 10–50 万元、个人 2–5 万元罚款；逾期未改正升格为单位 50–100 万元、个人 5–10 万元罚款；港口建设项目由港口行政管理部门实施。"
    "五元组分别刻画（1）初犯处置触发；（2）逾期升格触发；（3）港口行政管理部门管辖触发；（4）拟处单位罚款是否符合对应阶段法定幅度；（5）拟处个人罚款是否符合对应阶段法定幅度。"
    (fun f =>
      let initial := f.anyFiveConstructionViolations
      let escalated := initial.and f.overdueNotCorrected
      let portJuris := initial.and f.isPortConstructionProject
      let unitBand :=
        match f.overdueNotCorrected with
        | .negated => inRangeLimit 10000000 50000000 f.unitFineFen
        | .established => inRangeLimit 50000000 100000000 f.unitFineFen
        | .undetermined => .undetermined
      let personBand :=
        match f.overdueNotCorrected with
        | .negated => inRangeLimit 2000000 5000000 f.personFineFen
        | .established => inRangeLimit 5000000 10000000 f.personFineFen
        | .undetermined => .undetermined
      (initial, escalated, portJuris, unitBand, personBand))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 99, "1.1"⟩ "（一）危险化学品建设项目未经安全条件审查；")
        "第一款第一项：未经安全条件审查。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 99, "1.2"⟩ "（二）危险化学品建设项目没有安全设施设计或者安全设施设计未报有关应急管理部门审查同意；")
        "第一款第二项：无安全设施设计或未报审查同意。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 99, "1.3"⟩ "（三）施工单位未按照批准的安全设施设计施工；")
        "第一款第三项：未按批准安全设施设计施工。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 99, "1.4"⟩ "（四）实行工程监理的危险化学品建设项目，建设单位未对安全设施施工一并委托监理；")
        "第一款第四项：实行监理项目未一并委托安全设施监理。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 99, "1.5"⟩ "（五）危险化学品建设项目竣工投入生产或者使用前，安全设施未经验收合格。")
        "第一款第五项：投产使用前安全设施未经验收合格。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 99, "2"⟩ "危险化学品港口建设项目有前款规定情形的，由港口行政管理部门依照前款规定予以处理、处罚。")
        "第二款：港口建设项目由港口行政管理部门处罚。"])
    (externalFacts := ["是否触犯五项建设项目违规之一、是否港口建设项目、是否逾期未改正、拟处单位与直接责任人罚款金额（分）。"])

/-- 第九十九条：五输出全称充要条件（初犯、逾期升格、港口管辖与两档单位/个人分罚款幅度）。 -/
theorem art99_construction_liability_iff (f : Art99Facts) :
    let r := art99ConstructionLiabilityModel.expected f
    (r.1 = .established ↔ f.anyFiveConstructionViolations = .established) ∧
    (r.1 = .negated ↔ f.anyFiveConstructionViolations = .negated) ∧
    (r.2.1 = .established ↔ f.anyFiveConstructionViolations = .established ∧ f.overdueNotCorrected = .established) ∧
    (r.2.1 = .negated ↔ f.anyFiveConstructionViolations = .negated ∨ f.overdueNotCorrected = .negated) ∧
    (r.2.2.1 = .established ↔ f.anyFiveConstructionViolations = .established ∧ f.isPortConstructionProject = .established) ∧
    (r.2.2.1 = .negated ↔ f.anyFiveConstructionViolations = .negated ∨ f.isPortConstructionProject = .negated) ∧
    (r.2.2.2.1 = .established ↔
      (f.overdueNotCorrected = .negated ∧ ∃ u, f.unitFineFen = some u ∧ 10000000 ≤ u ∧ u ≤ 50000000) ∨
      (f.overdueNotCorrected = .established ∧ ∃ u, f.unitFineFen = some u ∧ 50000000 ≤ u ∧ u ≤ 100000000)) ∧
    (r.2.2.2.1 = .negated ↔
      (f.overdueNotCorrected = .negated ∧ ∃ u, f.unitFineFen = some u ∧ (u < 10000000 ∨ 50000000 < u)) ∨
      (f.overdueNotCorrected = .established ∧ ∃ u, f.unitFineFen = some u ∧ (u < 50000000 ∨ 100000000 < u))) ∧
    (r.2.2.2.2 = .established ↔
      (f.overdueNotCorrected = .negated ∧ ∃ p, f.personFineFen = some p ∧ 2000000 ≤ p ∧ p ≤ 5000000) ∨
      (f.overdueNotCorrected = .established ∧ ∃ p, f.personFineFen = some p ∧ 5000000 ≤ p ∧ p ≤ 10000000)) ∧
    (r.2.2.2.2 = .negated ↔
      (f.overdueNotCorrected = .negated ∧ ∃ p, f.personFineFen = some p ∧ (p < 2000000 ∨ 5000000 < p)) ∨
      (f.overdueNotCorrected = .established ∧ ∃ p, f.personFineFen = some p ∧ (p < 5000000 ∨ 10000000 < p))) := by
  cases ho : f.overdueNotCorrected <;>
    simp [art99ConstructionLiabilityModel, LegalModel.literal, ho, and_est_iff, and_neg_iff,
      inRangeLimit_est_iff, inRangeLimit_neg_iff]

/-! ## 第一百零一条至第一百零七条：日常合规、包装船检、重大隐患、公安备案与剧毒易制爆销售转让罚则 -/

/-- 第一百零一条：十七项日常合规违规（含港口经营人/公安技防物防分流与内部治安保卫法转致）的三档递进罚则。 -/
@[legal_model] structure Art101Facts where
  anySeventeenViolations : FactStatus
  overdueNotCorrected : FactStatus
  seriousCircumstances : FactStatus
  unequippedInternalSecurityOrg : FactStatus
  unitFineFen : Option Nat
  personFineFen : Option Nat

/-- 第一百零一条：初犯责令限期改正可处 10 万元以下罚款；逾期未改正单位 `[10万, 20万]`、个人 `[2万, 5万]`；
情节严重的责令停产停业整顿；未设治安保卫机构配专职保卫人员转致企业事业单位内部治安保卫法律法规。 -/
@[legal_model] def art101SeventeenComplianceLiabilityModel :
    LegalModel (Art101Facts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1"⟩
      "有下列情形之一的，由负有危险化学品安全监督管理职责的部门按照职责分工责令限期改正，可以处十万元以下的罚款；逾期未改正的，处十万元以上二十万元以下的罚款，对其直接负责的主管人员和其他直接责任人员处二万元以上五万元以下的罚款；情节严重的，责令停产停业整顿：")
    "覆盖十七项日常合规违规及港口经营人/公安技防物防分流；初犯责令改正可罚 10 万元以下，逾期未改正单位 10–20 万元、直接责任人 2–5 万元，情节严重责令停产停业整顿；第三款治安保卫机构转致专门法规。"
    "六元组分别刻画初犯触发、逾期触发、情节严重停产停业触发、第三款治安保卫专门法转致、单位分档罚款与逾期个人罚款合规。"
    (fun f =>
      let init := f.anySeventeenViolations
      let ov := init.and f.overdueNotCorrected
      let susp := init.and f.seriousCircumstances
      let unitBand :=
        match f.overdueNotCorrected with
        | .negated => withinLimit 10000000 f.unitFineFen
        | .established => inRangeLimit 10000000 20000000 f.unitFineFen
        | .undetermined => .undetermined
      let personBand := inRangeLimit 2000000 5000000 f.personFineFen
      (init, ov, susp, f.unequippedInternalSecurityOrg, unitBand, personBand))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.1"⟩ "（一）危险化学品生产企业、进口企业未提供中文化学品安全技术说明书，或者未在危险化学品包装上粘贴、印刷、拴挂中文化学品安全标签；")
        "第一款第一项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.2"⟩ "（二）危险化学品生产企业、进口企业提供的中文化学品安全技术说明书与其生产、进口的危险化学品不相符，在危险化学品包装上粘贴、印刷、拴挂的中文化学品安全标签与包装内危险化学品不相符，或者化学品安全技术说明书、化学品安全标签不符合国家标准要求；")
        "第一款第二项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.3"⟩ "（三）危险化学品生产企业、进口企业发现其生产或者进口的危险化学品有新的危险特性不立即公告，或者不及时修订其化学品安全技术说明书、化学品安全标签；")
        "第一款第三项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.4"⟩ "（四）生产、储存危险化学品的单位未对其敷设的危险化学品管道设置明显标志，或者未对危险化学品管道定期检查、检测、巡护；")
        "第一款第四项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.5"⟩ "（五）进行可能危及危险化学品管道安全的施工作业，施工单位未按照规定将施工方案书面通知管道所属单位，未与管道所属单位共同制定应急预案、采取相应的安全防护措施，或者管道所属单位未指派专门人员到现场进行管道安全保护指导；")
        "第一款第五项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.6"⟩ "（六）危险化学品生产企业从业人员未满足国家规定的学历要求，未接受安全生产教育和培训，或者未经考核合格上岗作业；")
        "第一款第六项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.7"⟩ "（七）危险化学品包装物、容器的材质以及包装的型式、规格、方法和单件质量与所包装的危险化学品的性质和用途不相适应；")
        "第一款第七项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.8"⟩ "（八）生产、储存危险化学品的企业以及使用危险化学品从事生产的企业未明确责任人、岗位职责和操作规程；")
        "第一款第八项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.9"⟩ "（九）生产、储存危险化学品的企业以及使用危险化学品从事生产的企业未按照规定装备自动控制系统和安全仪表系统，未建立安全风险监测预警系统，或者安全风险监测预警系统未与政府有关部门实现互联互通；")
        "第一款第九项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.10"⟩ "（十）生产、储存、使用危险化学品的单位未在作业场所和安全设施、设备上设置明显的安全警示标志，或者未在作业场所设置通信、报警装置并处于适用状态；")
        "第一款第十项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.11"⟩ "（十一）危险化学品专用储存场所未设专人负责管理，对储存的剧毒化学品以及储存数量构成重大危险源的其他危险化学品未实行双人收发、双人保管制度，或者收发记录的保存期限少于三年；")
        "第一款第十一项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.12"⟩ "（十二）储存危险化学品的单位未建立危险化学品出入库核查、登记制度；")
        "第一款第十二项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.13"⟩ "（十三）危险化学品专用储存场所未设置明显标志；")
        "第一款第十三项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.14"⟩ "（十四）研制开发单位将未经小试、中试、工业化试验的新工艺、新技术直接用于工业化生产，或者转让危险化学品新工艺、新技术时，未提供新工艺、新技术的安全论证报告及相关资料；")
        "第一款第十四项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.15"⟩ "（十五）使用危险化学品的单位未将其作业场所使用的化学品安全技术说明书、化学品安全标签提供给从业人员，或者未告知从业人员正确使用的方法、在紧急情况下应当采取的措施；")
        "第一款第十五项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.16"⟩ "（十六）危险化学品生产企业、经营企业经营没有化学品安全技术说明书、化学品安全标签的危险化学品，或者擅自更改化学品安全技术说明书、化学品安全标签；")
        "第一款第十六项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "1.17"⟩ "（十七）危险化学品生产企业、进口企业不办理危险化学品登记，或者发现其生产、进口的危险化学品有新的危险特性、其他登记内容发生变更，不办理危险化学品登记内容变更手续。")
        "第一款第十七项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "2"⟩ "从事危险化学品仓储经营的港口经营人有前款规定情形的，由港口行政管理部门依照前款规定予以处理、处罚。储存剧毒化学品、易制爆危险化学品的专用储存场所未按照国家有关规定设置相应的实体防范、技术防范设施的，由公安机关依照前款规定予以处理、处罚。")
        "第二款：港口经营人由港口行政管理部门处罚，技防物防缺失由公安机关处罚。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 101, "3"⟩ "生产、储存剧毒化学品、易制爆危险化学品的单位未设置治安保卫机构、配备专职治安保卫人员的，依照有关企业事业单位内部治安保卫法律、行政法规的规定处理、处罚。")
        "第三款：未设治安保卫机构及专职人员转致内部治安保卫法律法规。"])
    (externalFacts := ["是否触犯十七项违规或港口/技防分流项、是否逾期未改正、是否情节严重、是否未设治安保卫机构配专职人员、拟处单位与个人罚款金额（分）。"])

/-- 第一百零一条：六输出全称充要条件。 -/
theorem art101_seventeen_compliance_liability_iff (f : Art101Facts) :
    let r := art101SeventeenComplianceLiabilityModel.expected f
    (r.1 = .established ↔ f.anySeventeenViolations = .established) ∧
    (r.1 = .negated ↔ f.anySeventeenViolations = .negated) ∧
    (r.2.1 = .established ↔ f.anySeventeenViolations = .established ∧ f.overdueNotCorrected = .established) ∧
    (r.2.1 = .negated ↔ f.anySeventeenViolations = .negated ∨ f.overdueNotCorrected = .negated) ∧
    (r.2.2.1 = .established ↔ f.anySeventeenViolations = .established ∧ f.seriousCircumstances = .established) ∧
    (r.2.2.1 = .negated ↔ f.anySeventeenViolations = .negated ∨ f.seriousCircumstances = .negated) ∧
    (r.2.2.2.1 = .established ↔ f.unequippedInternalSecurityOrg = .established) ∧
    (r.2.2.2.1 = .negated ↔ f.unequippedInternalSecurityOrg = .negated) ∧
    (r.2.2.2.2.1 = .established ↔
      (f.overdueNotCorrected = .negated ∧ ∃ u, f.unitFineFen = some u ∧ u ≤ 10000000) ∨
      (f.overdueNotCorrected = .established ∧ ∃ u, f.unitFineFen = some u ∧ 10000000 ≤ u ∧ u ≤ 20000000)) ∧
    (r.2.2.2.2.1 = .negated ↔
      (f.overdueNotCorrected = .negated ∧ ∃ u, f.unitFineFen = some u ∧ 10000000 < u) ∨
      (f.overdueNotCorrected = .established ∧ ∃ u, f.unitFineFen = some u ∧ (u < 10000000 ∨ 20000000 < u))) ∧
    (r.2.2.2.2.2 = .established ↔ ∃ p, f.personFineFen = some p ∧ 2000000 ≤ p ∧ p ≤ 5000000) ∧
    (r.2.2.2.2.2 = .negated ↔ ∃ p, f.personFineFen = some p ∧ (p < 2000000 ∨ 5000000 < p)) := by
  cases ho : f.overdueNotCorrected <;>
    simp [art101SeventeenComplianceLiabilityModel, LegalModel.literal, ho, and_est_iff, and_neg_iff,
      withinLimit_est_iff, withinLimit_neg_iff, inRangeLimit_est_iff, inRangeLimit_neg_iff]

/-- 第一百零二条：销售未经检验或不合格包装物容器（市场监管）及将未经检验合格船舶配载容器投用（海事）罚则。 -/
@[legal_model] def art102UninspectedContainerAndVesselLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat → Option Nat →
      FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 102, "1"⟩
      "危险化学品包装物、容器生产企业销售未经检验或者经检验不合格的危险化学品包装物、容器的，由市场监督管理部门责令限期改正，处二十万元以上五十万元以下的罚款，有违法所得的，没收违法所得；逾期不改正的，责令停产停业整顿，对其直接负责的主管人员和其他直接责任人员处一万元以上五万元以下的罚款。")
    "销售未检/不合格包装物容器（市场监管）或将未检合格运输船舶及配载容器投入使用（海事），初犯责令限期改正并处 20–50 万元罚款、有违法所得则没收；逾期不改正责令停产停业整顿并对直接责任人处 1–5 万元罚款。"
    "五元组分别刻画基础违规触发、没收违法所得触发、逾期停产整顿及个人追责触发、单位罚款幅度与个人罚款幅度。"
    (fun badContainerSale uninspectedVesselUse hasIllegalGains overdue unitFineFen personFineFen =>
      let viol := badContainerSale.or uninspectedVesselUse
      (viol, viol.and hasIllegalGains, viol.and overdue,
       inRangeLimit 20000000 50000000 unitFineFen,
       inRangeLimit 1000000 5000000 personFineFen))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 102, "2"⟩ "将未经检验合格的运输危险化学品的船舶及其配载的容器投入使用的，由海事管理机构依照前款规定予以处理、处罚。")
        "第二款：未经检验合格船舶及配载容器投入使用由海事管理机构依前款处罚。"])
    (externalFacts := ["是否销售未检/不合格包装物容器、是否将未检合格船舶及容器投用、是否有违法所得、是否逾期不改正、拟处单位与个人罚款（分）。"])

/-- 第一百零二条：五输出全称充要条件。 -/
theorem art102_uninspected_container_and_vessel_liability_iff
    (bc uv ig ov : FactStatus) (uf pf : Option Nat) :
    let r := art102UninspectedContainerAndVesselLiabilityModel.expected bc uv ig ov uf pf
    (r.1 = .established ↔ bc = .established ∨ uv = .established) ∧
    (r.1 = .negated ↔ bc = .negated ∧ uv = .negated) ∧
    (r.2.1 = .established ↔ (bc = .established ∨ uv = .established) ∧ ig = .established) ∧
    (r.2.1 = .negated ↔ (bc = .negated ∧ uv = .negated) ∨ ig = .negated) ∧
    (r.2.2.1 = .established ↔ (bc = .established ∨ uv = .established) ∧ ov = .established) ∧
    (r.2.2.1 = .negated ↔ (bc = .negated ∧ uv = .negated) ∨ ov = .negated) ∧
    (r.2.2.2.1 = .established ↔ ∃ u, uf = some u ∧ 20000000 ≤ u ∧ u ≤ 50000000) ∧
    (r.2.2.2.1 = .negated ↔ ∃ u, uf = some u ∧ (u < 20000000 ∨ 50000000 < u)) ∧
    (r.2.2.2.2 = .established ↔ ∃ p, pf = some p ∧ 1000000 ≤ p ∧ p ≤ 5000000) ∧
    (r.2.2.2.2 = .negated ↔ ∃ p, pf = some p ∧ (p < 1000000 ∨ 5000000 < p)) := by
  simp [art102UninspectedContainerAndVesselLiabilityModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, inRangeLimit_est_iff, inRangeLimit_neg_iff]

/-- 第一百零三条：九项重大安全储存评估风险管控违规（含港口经营人分流）的递进罚则与吊证联动市场监管机制。 -/
@[legal_model] structure Art103Facts where
  anyNineMajorSafetyViolations : FactStatus
  overdueNotCorrected : FactStatus
  licenseRevoked : FactStatus
  unitFineFen : Option Nat
  personFineFen : Option Nat

/-- 第一百零三条：初犯单位 `[5万, 10万]`；逾期不改正停产停业整顿直至吊证、单位 `[10万, 20万]`、个人 `[2万, 5万]`；
相关许可证件被吊销的，市场监管部门责令办理经营范围变更登记或吊销营业执照。 -/
@[legal_model] def art103MajorSafetyAndStorageLiabilityModel :
    LegalModel (Art103Facts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 103, "1"⟩
      "有下列情形之一的，由负有危险化学品安全监督管理职责的部门按照职责分工责令限期改正，处五万元以上十万元以下的罚款；逾期不改正的，责令停产停业整顿直至由原发证机关吊销其相关许可证件，并处十万元以上二十万元以下的罚款，对其直接负责的主管人员和其他直接责任人员处二万元以上五万元以下的罚款；相关许可证件被吊销的，由市场监督管理部门责令其办理经营范围变更登记或者吊销其营业执照：")
    "九项重大危险源/重复使用检查/设施维护/定期安全评价/专用储存/风险分级违规，初犯罚 5–10 万元，逾期升格停产整顿直至吊证并罚单位 10–20 万元、个人 2–5 万元，吊证后联动市场监管变更登记或吊销营业执照。"
    "五元组分别刻画初犯触发、逾期升格触发、吊证后市场监管联动触发、单位分档罚款与逾期个人罚款幅度。"
    (fun f =>
      let init := f.anyNineMajorSafetyViolations
      let ov := init.and f.overdueNotCorrected
      let samrLink := ov.and f.licenseRevoked
      let unitBand :=
        match f.overdueNotCorrected with
        | .negated => inRangeLimit 5000000 10000000 f.unitFineFen
        | .established => inRangeLimit 10000000 20000000 f.unitFineFen
        | .undetermined => .undetermined
      let personBand := inRangeLimit 2000000 5000000 f.personFineFen
      (init, ov, samrLink, unitBand, personBand))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 103, "1.1"⟩ "（一）未按照国家有关规定对危险化学品重大危险源登记建档，未进行定期检测、评估、监控，未制定应急预案，或者未建立重大危险源安全责任制；")
        "第一款第一项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 103, "1.2"⟩ "（二）对重复使用的危险化学品包装物、容器，在重复使用前不进行检查，或者使用存在安全隐患的危险化学品包装物、容器；")
        "第一款第二项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 103, "1.3"⟩ "（三）未根据其生产、储存的危险化学品的种类和危险特性，在作业场所设置相关安全设施、设备，或者未按照国家标准、行业标准或者国家有关规定对安全设施、设备进行经常性维护、保养；")
        "第一款第三项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 103, "1.4"⟩ "（四）未依照本法规定对其安全生产条件定期进行安全评价；")
        "第一款第四项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 103, "1.5"⟩ "（五）未将危险化学品储存在专用储存场所内，或者未将剧毒化学品以及储存数量构成重大危险源的其他危险化学品在专用储存场所内单独存放；")
        "第一款第五项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 103, "1.6"⟩ "（六）危险化学品的储存方式、方法或者储存数量不符合国家标准或者国家有关规定；")
        "第一款第六项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 103, "1.7"⟩ "（七）危险化学品专用储存场所不符合国家标准、行业标准的要求；")
        "第一款第七项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 103, "1.8"⟩ "（八）未对危险化学品专用储存场所的安全设施、设备定期进行检测、检验，或者经检测、检验不合格，没有停止使用并按照规定予以维修或者更换；")
        "第一款第八项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 103, "1.9"⟩ "（九）生产、储存危险化学品的企业以及使用危险化学品从事生产的企业未建立安全风险分级管控制度，未开展安全风险辨识评估，未按照安全风险分级采取相应安全管控措施，或者工艺、设施、设备、原料等发生变更时未重新进行安全风险辨识评估。")
        "第一款第九项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 103, "2"⟩ "从事危险化学品仓储经营的港口经营人有前款规定情形的，由港口行政管理部门依照前款规定予以处理、处罚。")
        "第二款：港口经营人由港口行政管理部门处罚。"])
    (externalFacts := ["是否触犯九项重大安全储存评估风险管控违规之一、是否逾期不改正、相关许可证件是否被吊销、拟处单位与个人罚款金额（分）。"])

/-- 第一百零三条：五输出全称充要条件。 -/
theorem art103_major_safety_and_storage_liability_iff (f : Art103Facts) :
    let r := art103MajorSafetyAndStorageLiabilityModel.expected f
    (r.1 = .established ↔ f.anyNineMajorSafetyViolations = .established) ∧
    (r.1 = .negated ↔ f.anyNineMajorSafetyViolations = .negated) ∧
    (r.2.1 = .established ↔ f.anyNineMajorSafetyViolations = .established ∧ f.overdueNotCorrected = .established) ∧
    (r.2.1 = .negated ↔ f.anyNineMajorSafetyViolations = .negated ∨ f.overdueNotCorrected = .negated) ∧
    (r.2.2.1 = .established ↔
      f.anyNineMajorSafetyViolations = .established ∧ f.overdueNotCorrected = .established ∧
      f.licenseRevoked = .established) ∧
    (r.2.2.1 = .negated ↔
      f.anyNineMajorSafetyViolations = .negated ∨ f.overdueNotCorrected = .negated ∨
      f.licenseRevoked = .negated) ∧
    (r.2.2.2.1 = .established ↔
      (f.overdueNotCorrected = .negated ∧ ∃ u, f.unitFineFen = some u ∧ 5000000 ≤ u ∧ u ≤ 10000000) ∨
      (f.overdueNotCorrected = .established ∧ ∃ u, f.unitFineFen = some u ∧ 10000000 ≤ u ∧ u ≤ 20000000)) ∧
    (r.2.2.2.1 = .negated ↔
      (f.overdueNotCorrected = .negated ∧ ∃ u, f.unitFineFen = some u ∧ (u < 5000000 ∨ 10000000 < u)) ∨
      (f.overdueNotCorrected = .established ∧ ∃ u, f.unitFineFen = some u ∧ (u < 10000000 ∨ 20000000 < u))) ∧
    (r.2.2.2.2 = .established ↔ ∃ p, f.personFineFen = some p ∧ 2000000 ≤ p ∧ p ≤ 5000000) ∧
    (r.2.2.2.2 = .negated ↔ ∃ p, f.personFineFen = some p ∧ (p < 2000000 ∨ 5000000 < p)) := by
  cases ho : f.overdueNotCorrected <;>
    simp [art103MajorSafetyAndStorageLiabilityModel, LegalModel.literal, ho, and_est_iff, and_neg_iff,
      inRangeLimit_est_iff, inRangeLimit_neg_iff]

/-- 第一百零四条：公安六项剧毒易制爆记录报案备案违规、第二款安评报告备案违规（应急/港口）与
第三款剧毒/重大危险源备案违规（应急/港口/消防）的统一两档罚则。 -/
@[legal_model] def art104RecordAndFilingLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat → Option Nat →
      FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 104, "1"⟩
      "有下列情形之一的，由公安机关责令限期改正，可以处二万元以上十万元以下的罚款；逾期不改正的，处十万元以上二十万元以下的罚款，对直接负责的主管人员和其他直接责任人员处一万元以上五万元以下的罚款：")
    "公安六项记录报案备案违规、应急/港口安全评价备案违规及应急/港口/消防剧毒及重大危险源备案违规，初犯责令限期改正可处 2–10 万元罚款；逾期不改正单位 10–20 万元、个人 1–5 万元。"
    "四元组分别刻画违规触发、逾期升格触发、单位分档罚款幅度与逾期个人罚款幅度。"
    (fun p1PoliceSix p2EvalFiling p3HazardFiling overdue unitFineFen personFineFen =>
      let viol := p1PoliceSix.or (p2EvalFiling.or p3HazardFiling)
      let unitBand :=
        match overdue with
        | .negated => inRangeLimit 2000000 10000000 unitFineFen
        | .established => inRangeLimit 10000000 20000000 unitFineFen
        | .undetermined => .undetermined
      (viol, viol.and overdue, unitBand, inRangeLimit 1000000 5000000 personFineFen))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 104, "1.1"⟩ "（一）生产、储存、使用剧毒化学品、易制爆危险化学品的单位不如实记录其生产、储存、使用的剧毒化学品、易制爆危险化学品的品种、数量、流向；")
        "第一款第一项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 104, "1.2"⟩ "（二）生产、储存、使用剧毒化学品、易制爆危险化学品的单位发现剧毒化学品、易制爆危险化学品丢失或者被盗，不立即向公安机关报告；")
        "第一款第二项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 104, "1.3"⟩ "（三）储存剧毒化学品的单位未将剧毒化学品的储存数量、储存地点以及管理人员的情况报所在地县级人民政府公安机关备案；")
        "第一款第三项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 104, "1.4"⟩ "（四）危险化学品生产企业、经营企业不如实记录剧毒化学品、易制爆危险化学品购买单位的名称、地址，经办人的姓名、身份证号码以及所购买的剧毒化学品、易制爆危险化学品的品种、数量、用途，或者保存销售记录和相关材料的时间少于三年；")
        "第一款第四项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 104, "1.5"⟩ "（五）剧毒化学品、易制爆危险化学品的销售企业、购买单位未在规定的时限内将所销售、购买的剧毒化学品、易制爆危险化学品的品种、数量以及流向信息报所在地县级人民政府公安机关备案；")
        "第一款第五项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 104, "1.6"⟩ "（六）使用剧毒化学品、易制爆危险化学品的单位依照本法规定转让其购买的剧毒化学品、易制爆危险化学品，未将有关情况在转让后三日内向所在地县级人民政府公安机关备案。")
        "第一款第六项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 104, "2"⟩ "生产、储存危险化学品的企业，使用危险化学品从事生产的企业，或者在港区内储存、装卸危险化学品的企业未依照本法规定将安全评价报告以及整改方案的落实情况报所在地县级人民政府应急管理部门或者港口行政管理部门备案的，分别由应急管理部门或者港口行政管理部门依照前款规定予以处理、处罚。")
        "第二款：安全评价报告及整改落实情况未备案由应急管理或港口行政管理部门依前款处罚。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 104, "3"⟩ "未依照本法规定将剧毒化学品以及危险化学品重大危险源的情况报应急管理部门、港口行政管理部门或者消防救援机构备案的，分别由应急管理部门、港口行政管理部门或者消防救援机构依照本条第一款的规定予以处理、处罚。")
        "第三款：剧毒化学品及重大危险源未向应急、港口或消防备案分别依第一款处罚。"])
    (externalFacts := ["是否触犯第一款六项、第二款安评备案或第三款剧毒/重大危险源备案违规、是否逾期不改正、拟处单位与个人罚款金额（分）。"])

/-- 第一百零四条：四输出全称充要条件。 -/
theorem art104_record_and_filing_liability_iff
    (p1 p2 p3 ov : FactStatus) (uf pf : Option Nat) :
    let r := art104RecordAndFilingLiabilityModel.expected p1 p2 p3 ov uf pf
    (r.1 = .established ↔ p1 = .established ∨ p2 = .established ∨ p3 = .established) ∧
    (r.1 = .negated ↔ p1 = .negated ∧ p2 = .negated ∧ p3 = .negated) ∧
    (r.2.1 = .established ↔ (p1 = .established ∨ p2 = .established ∨ p3 = .established) ∧ ov = .established) ∧
    (r.2.1 = .negated ↔ (p1 = .negated ∧ p2 = .negated ∧ p3 = .negated) ∨ ov = .negated) ∧
    (r.2.2.1 = .established ↔
      (ov = .negated ∧ ∃ u, uf = some u ∧ 2000000 ≤ u ∧ u ≤ 10000000) ∨
      (ov = .established ∧ ∃ u, uf = some u ∧ 10000000 ≤ u ∧ u ≤ 20000000)) ∧
    (r.2.2.1 = .negated ↔
      (ov = .negated ∧ ∃ u, uf = some u ∧ (u < 2000000 ∨ 10000000 < u)) ∨
      (ov = .established ∧ ∃ u, uf = some u ∧ (u < 10000000 ∨ 20000000 < u))) ∧
    (r.2.2.2 = .established ↔ ∃ p, pf = some p ∧ 1000000 ≤ p ∧ p ≤ 5000000) ∧
    (r.2.2.2 = .negated ↔ ∃ p, pf = some p ∧ (p < 1000000 ∨ 5000000 < p)) := by
  cases ho : ov <;>
    simp [art104RecordAndFilingLiabilityModel, LegalModel.literal, and_est_iff, and_neg_iff,
      or_est_iff, or_neg_iff, inRangeLimit_est_iff, inRangeLimit_neg_iff]

/-- 第一百零五条：关停解散未妥善处置或丢弃危化品（`[10万, 50万]`）与未将处置方案备案（初犯 `[2万, 10万]` / 逾期 `[10万, 20万]`）。 -/
@[legal_model] def art105ClosureDisposalLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → Option Nat →
      FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 105, "1"⟩
      "生产、储存、使用危险化学品的单位转产、停产、停业或者解散，未采取有效措施及时、妥善处置其危险化学品生产装置、储存设施以及库存的危险化学品，或者丢弃危险化学品的，由应急管理部门责令限期改正，处十万元以上五十万元以下的罚款。")
    "第一款未妥善处置或丢弃危化品由应急管理部门责令限期改正并处 10–50 万元罚款；第二款处置方案未备案初犯可处 2–10 万元，逾期不改正处 10–20 万元罚款。"
    "四元组分别刻画第一款触发、第一款罚款幅度、第二款逾期触发、第二款分档罚款幅度。"
    (fun improperOrAbandoned unfiledPlan overdueFiling p1FineFen p2FineFen =>
      let p2Band :=
        match overdueFiling with
        | .negated => inRangeLimit 2000000 10000000 p2FineFen
        | .established => inRangeLimit 10000000 20000000 p2FineFen
        | .undetermined => .undetermined
      (improperOrAbandoned, inRangeLimit 10000000 50000000 p1FineFen,
       unfiledPlan.and overdueFiling, p2Band))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 105, "2"⟩
        "生产、储存、使用危险化学品的单位转产、停产、停业或者解散，未依照本法规定将其危险化学品生产装置、储存设施以及库存危险化学品的处置方案报有关部门备案的，分别由有关部门责令限期改正，可以处二万元以上十万元以下的罚款；逾期不改正的，处十万元以上二十万元以下的罚款。")
        "第二款：处置方案未向有关部门备案的两档罚款。"])
    (externalFacts := ["是否未妥善处置或丢弃、是否未备案处置方案、备案是否逾期不改正、拟处第一款及第二款罚款（分）。"])

/-- 第一百零五条：关停处置与方案备案罚则四输出全称充要条件。 -/
theorem art105_closure_disposal_liability_iff
    (imp unf ov : FactStatus) (f1 f2 : Option Nat) :
    let r := art105ClosureDisposalLiabilityModel.expected imp unf ov f1 f2
    (r.1 = .established ↔ imp = .established) ∧
    (r.1 = .negated ↔ imp = .negated) ∧
    (r.2.1 = .established ↔ ∃ x, f1 = some x ∧ 10000000 ≤ x ∧ x ≤ 50000000) ∧
    (r.2.1 = .negated ↔ ∃ x, f1 = some x ∧ (x < 10000000 ∨ 50000000 < x)) ∧
    (r.2.2.1 = .established ↔ unf = .established ∧ ov = .established) ∧
    (r.2.2.1 = .negated ↔ unf = .negated ∨ ov = .negated) ∧
    (r.2.2.2 = .established ↔
      (ov = .negated ∧ ∃ y, f2 = some y ∧ 2000000 ≤ y ∧ y ≤ 10000000) ∨
      (ov = .established ∧ ∃ y, f2 = some y ∧ 10000000 ≤ y ∧ y ≤ 20000000)) ∧
    (r.2.2.2 = .negated ↔
      (ov = .negated ∧ ∃ y, f2 = some y ∧ (y < 2000000 ∨ 10000000 < y)) ∨
      (ov = .established ∧ ∃ y, f2 = some y ∧ (y < 10000000 ∨ 20000000 < y))) := by
  cases ho : ov <;>
    simp [art105ClosureDisposalLiabilityModel, LegalModel.literal, and_est_iff, and_neg_iff,
      inRangeLimit_est_iff, inRangeLimit_neg_iff]

/-- 第一百零六条：经营企业向未经许可违法生产经营企业采购危化品罚则与吊证联动。 -/
@[legal_model] def art106UnlicensedProcurementLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → Option Nat →
      FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 106, "1"⟩
      "危险化学品经营企业向未经许可违法从事危险化学品生产、经营活动的企业采购危险化学品的，由应急管理部门责令限期改正，处二十万元以上五十万元以下的罚款；逾期不改正的，责令停业整顿直至由原发证机关吊销其危险化学品经营许可证，对其直接负责的主管人员和其他直接责任人员处五万元以上十万元以下的罚款；相关许可证件被吊销的，由市场监督管理部门责令其办理经营范围变更登记或者吊销其营业执照。")
    "经营企业向无证生产/经营企业采购危化品，由应急管理部门责令改正并处 20–50 万元罚款；逾期不改正责令停业整顿直至吊销经营许可证并对直接责任人处 5–10 万元罚款，吊证联动市场监管。"
    "五元组分别刻画基础违规、逾期升格、吊证联动、单位罚款与逾期个人罚款幅度。"
    (fun illegalProcure overdue revoked unitFineFen personFineFen =>
      let ov := illegalProcure.and overdue
      (illegalProcure, ov, ov.and revoked,
       inRangeLimit 20000000 50000000 unitFineFen,
       inRangeLimit 5000000 10000000 personFineFen))
    (externalFacts := ["是否向无证生产经营企业采购、是否逾期不改正、经营许可证是否被吊销、拟处单位与个人罚款（分）。"])

/-- 第一百零六条：无证渠道采购罚则五输出全称充要条件。 -/
theorem art106_unlicensed_procurement_liability_iff
    (proc ov rev : FactStatus) (uf pf : Option Nat) :
    let r := art106UnlicensedProcurementLiabilityModel.expected proc ov rev uf pf
    (r.1 = .established ↔ proc = .established) ∧
    (r.1 = .negated ↔ proc = .negated) ∧
    (r.2.1 = .established ↔ proc = .established ∧ ov = .established) ∧
    (r.2.1 = .negated ↔ proc = .negated ∨ ov = .negated) ∧
    (r.2.2.1 = .established ↔ proc = .established ∧ ov = .established ∧ rev = .established) ∧
    (r.2.2.1 = .negated ↔ proc = .negated ∨ ov = .negated ∨ rev = .negated) ∧
    (r.2.2.2.1 = .established ↔ ∃ u, uf = some u ∧ 20000000 ≤ u ∧ u ≤ 50000000) ∧
    (r.2.2.2.1 = .negated ↔ ∃ u, uf = some u ∧ (u < 20000000 ∨ 50000000 < u)) ∧
    (r.2.2.2.2 = .established ↔ ∃ p, pf = some p ∧ 5000000 ≤ p ∧ p ≤ 10000000) ∧
    (r.2.2.2.2 = .negated ↔ ∃ p, pf = some p ∧ (p < 5000000 ∨ 10000000 < p)) := by
  simp [art106UnlicensedProcurementLiabilityModel, LegalModel.literal, and_est_iff, and_neg_iff,
    inRangeLimit_est_iff, inRangeLimit_neg_iff, and_assoc, or_assoc]

/-- 第一百零七条：剧毒与易制爆危化品四类违法交易罚则输入（第 1/4 款违法销售及网售、第 2 款无证/个人违法购买、
第 3 款违法出借转让分别记录逾期不改正状态与拟处罚款，严格隔离各款后果与金额区间）。 -/
@[legal_model] structure Art107Facts where
  /-- 第 1/4 款：违法销售或在互联网上销售剧毒/易制爆危化品。 -/
  illegalSaleOrOnlineSale : FactStatus
  /-- 第 1/4 款：违法销售或网售经责令限期改正后逾期不改正。 -/
  saleOverdueNotCorrected : FactStatus
  /-- 第 1/4 款：逾期不改正后相关安全生产/经营许可证件是否已被原发证机关吊销。 -/
  saleLicenseRevoked : FactStatus
  /-- 第 2 款：无第 58 条凭证单位或禁购个人违法购买剧毒/易制爆危化品。 -/
  unlicensedUnitOrProhibitedIndividualPurchase : FactStatus
  /-- 第 3 款：使用单位违法出借或向无证单位/禁购个人转让其购买的剧毒/易制爆危化品。 -/
  illegalLendingOrTransfer : FactStatus
  /-- 第 3 款：违法出借或转让经责令限期改正后逾期不改正。 -/
  transferOverdueNotCorrected : FactStatus
  /-- 第 1/4 款拟处单位罚款（分）：法定区间 `[20万, 50万]`。 -/
  saleFineFen : Option Nat
  /-- 第 1/4 款逾期拟处直接责任人员罚款（分）：法定区间 `[5万, 10万]`（仅属第 1/4 款，与第 3 款无关）。 -/
  saleOverduePersonFineFen : Option Nat
  /-- 第 2 款公安机关拟处购买罚款（分）：法定区间 `[2万, 5万]`。 -/
  purchaseFineFen : Option Nat
  /-- 第 3 款公安机关拟处出借/转让单位罚款（分）：法定区间 `[10万, 50万]`。 -/
  transferFineFen : Option Nat

/-- 第一百零七条输出：分别独立刻画第 1/4 款、第 2 款与第 3 款的基础触发、逾期后果、吊证联动及各款法定罚款区间，
杜绝第 3 款罚款或逾期整顿与第 1 款直接责任人员罚款混同。 -/
@[legal_model] structure Art107Outcome where
  saleLiabilityTriggered : FactStatus
  saleOverdueEscalationTriggered : FactStatus
  saleRevocationSamrLinkTriggered : FactStatus
  saleUnitFineInBand : FactStatus
  saleOverduePersonFineInBand : FactStatus
  purchaseLiabilityTriggered : FactStatus
  purchaseFineInBand : FactStatus
  transferLiabilityTriggered : FactStatus
  transferOverdueRectificationTriggered : FactStatus
  transferUnitFineInBand : FactStatus

/-- 第一百零七条：分项独立输出第 1/4 款违法销售与网售（单位 `[20万, 50万]`、逾期停产停业整顿直至吊证、
吊证联动市场监管及直接责任人 `[5万, 10万]`）、第 2 款公安没收与 `[2万, 5万]`、第 3 款公安没收与 `[10万, 50万]`
及逾期单独触发责令停产停业整顿（无个人罚款项）。 -/
@[legal_model] def art107ControlledTradeLiabilityModel :
    LegalModel (Art107Facts → Art107Outcome) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 107, "1"⟩
      "危险化学品生产企业、经营企业有下列情形之一的，由应急管理部门责令限期改正，没收违法所得，并处二十万元以上五十万元以下的罚款；逾期不改正的，责令停产停业整顿直至由原发证机关吊销其危险化学品安全生产许可证、危险化学品经营许可证，对其直接负责的主管人员和其他直接责任人员处五万元以上十万元以下的罚款；相关许可证件被吊销的，由市场监督管理部门责令其办理经营范围变更登记或者吊销其营业执照：")
    "严格分列第 1/4 款违法销售及网售（单位 20–50 万元、逾期停产整顿直至吊证、吊证联动市场监管及个人 5–10 万元）、第 2 款违法购买（公安没收并可罚 2–5 万元）及第 3 款违法出借转让（公安 10–50 万元、逾期单独责令停产停业整顿且不含个人罚款）。"
    "各款罚款区间与逾期后果完全独立输出；第 4 款仅明文覆盖‘互联网上销售’，违反第 63 条‘互联网上购买’的衔接空白另以候选解释对显式证明。"
    (fun f =>
      let saleOv := f.illegalSaleOrOnlineSale.and f.saleOverdueNotCorrected
      { saleLiabilityTriggered := f.illegalSaleOrOnlineSale
        saleOverdueEscalationTriggered := saleOv
        saleRevocationSamrLinkTriggered := saleOv.and f.saleLicenseRevoked
        saleUnitFineInBand := inRangeLimit 20000000 50000000 f.saleFineFen
        saleOverduePersonFineInBand := inRangeLimit 5000000 10000000 f.saleOverduePersonFineFen
        purchaseLiabilityTriggered := f.unlicensedUnitOrProhibitedIndividualPurchase
        purchaseFineInBand := inRangeLimit 2000000 5000000 f.purchaseFineFen
        transferLiabilityTriggered := f.illegalLendingOrTransfer
        transferOverdueRectificationTriggered :=
          f.illegalLendingOrTransfer.and f.transferOverdueNotCorrected
        transferUnitFineInBand := inRangeLimit 10000000 50000000 f.transferFineFen })
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 107, "1.1"⟩ "（一）向不具有本法第五十八条第一款、第二款规定的相关许可证件或者证明文件的单位销售剧毒化学品、易制爆危险化学品；")
        "第一款第一项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 107, "1.2"⟩ "（二）不按照剧毒化学品购买许可证载明的品种、数量销售剧毒化学品；")
        "第一款第二项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 107, "1.3"⟩ "（三）向个人销售剧毒化学品（属于剧毒化学品的农药除外）、易制爆危险化学品（含有易制爆危险化学品的食品添加剂、药品、兽药、消毒剂等生活用品除外）。")
        "第一款第三项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 107, "2"⟩ "不具有本法第五十八条第一款、第二款规定的相关许可证件或者证明文件的单位购买剧毒化学品、易制爆危险化学品，或者个人购买剧毒化学品（属于剧毒化学品的农药除外）、易制爆危险化学品（含有易制爆危险化学品的食品添加剂、药品、兽药、消毒剂等生活用品除外）的，由公安机关没收所购买的剧毒化学品、易制爆危险化学品，可以并处二万元以上五万元以下的罚款。")
        "第二款：无证单位或个人违法购买由公安机关没收并可罚 2–5 万元。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 107, "3"⟩ "使用剧毒化学品、易制爆危险化学品的单位出借或者向不具有本法第五十八条第一款、第二款规定的相关许可证件或者证明文件的单位转让其购买的剧毒化学品、易制爆危险化学品，或者向个人转让其购买的剧毒化学品（属于剧毒化学品的农药除外）、易制爆危险化学品（含有易制爆危险化学品的食品添加剂、药品、兽药、消毒剂等生活用品除外）的，由公安机关责令限期改正，没收违法所得，并处十万元以上五十万元以下的罚款；逾期不改正的，责令停产停业整顿。")
        "第三款：违法出借转让由公安机关没收违法所得并罚 10–50 万元、逾期停产整顿。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 107, "4"⟩ "违反本法规定，在互联网上销售剧毒化学品、易制爆危险化学品的，由负有危险化学品安全监督管理职责的部门按照职责分工依照本条第一款的规定予以处理、处罚。")
        "第四款：互联网上销售剧毒/易制爆依第一款处罚。"])
    (externalFacts := ["是否违法销售或网售、销售是否逾期不改正、相关许可证件是否被吊销、是否无证单位或禁购个人违法购买、是否违法出借或转让、出借转让是否逾期不改正，以及第 1/4 款单位与个人、第 2 款、第 3 款各自拟处罚款（分）。"])

/-- 第一百零七条：全部十项独立输出的全称充要条件（第 1/4 款与第 3 款的金额区间和逾期后果完全分立）。 -/
theorem art107_controlled_trade_liability_iff (f : Art107Facts) :
    let r := art107ControlledTradeLiabilityModel.expected f
    (r.saleLiabilityTriggered = .established ↔ f.illegalSaleOrOnlineSale = .established) ∧
    (r.saleLiabilityTriggered = .negated ↔ f.illegalSaleOrOnlineSale = .negated) ∧
    (r.saleOverdueEscalationTriggered = .established ↔
      f.illegalSaleOrOnlineSale = .established ∧ f.saleOverdueNotCorrected = .established) ∧
    (r.saleOverdueEscalationTriggered = .negated ↔
      f.illegalSaleOrOnlineSale = .negated ∨ f.saleOverdueNotCorrected = .negated) ∧
    (r.saleRevocationSamrLinkTriggered = .established ↔
      f.illegalSaleOrOnlineSale = .established ∧ f.saleOverdueNotCorrected = .established ∧
      f.saleLicenseRevoked = .established) ∧
    (r.saleRevocationSamrLinkTriggered = .negated ↔
      f.illegalSaleOrOnlineSale = .negated ∨ f.saleOverdueNotCorrected = .negated ∨
      f.saleLicenseRevoked = .negated) ∧
    (r.saleUnitFineInBand = .established ↔ ∃ s, f.saleFineFen = some s ∧ 20000000 ≤ s ∧ s ≤ 50000000) ∧
    (r.saleUnitFineInBand = .negated ↔ ∃ s, f.saleFineFen = some s ∧ (s < 20000000 ∨ 50000000 < s)) ∧
    (r.saleOverduePersonFineInBand = .established ↔
      ∃ pf, f.saleOverduePersonFineFen = some pf ∧ 5000000 ≤ pf ∧ pf ≤ 10000000) ∧
    (r.saleOverduePersonFineInBand = .negated ↔
      ∃ pf, f.saleOverduePersonFineFen = some pf ∧ (pf < 5000000 ∨ 10000000 < pf)) ∧
    (r.purchaseLiabilityTriggered = .established ↔ f.unlicensedUnitOrProhibitedIndividualPurchase = .established) ∧
    (r.purchaseLiabilityTriggered = .negated ↔ f.unlicensedUnitOrProhibitedIndividualPurchase = .negated) ∧
    (r.purchaseFineInBand = .established ↔ ∃ p, f.purchaseFineFen = some p ∧ 2000000 ≤ p ∧ p ≤ 5000000) ∧
    (r.purchaseFineInBand = .negated ↔ ∃ p, f.purchaseFineFen = some p ∧ (p < 2000000 ∨ 5000000 < p)) ∧
    (r.transferLiabilityTriggered = .established ↔ f.illegalLendingOrTransfer = .established) ∧
    (r.transferLiabilityTriggered = .negated ↔ f.illegalLendingOrTransfer = .negated) ∧
    (r.transferOverdueRectificationTriggered = .established ↔
      f.illegalLendingOrTransfer = .established ∧ f.transferOverdueNotCorrected = .established) ∧
    (r.transferOverdueRectificationTriggered = .negated ↔
      f.illegalLendingOrTransfer = .negated ∨ f.transferOverdueNotCorrected = .negated) ∧
    (r.transferUnitFineInBand = .established ↔ ∃ t, f.transferFineFen = some t ∧ 10000000 ≤ t ∧ t ≤ 50000000) ∧
    (r.transferUnitFineInBand = .negated ↔ ∃ t, f.transferFineFen = some t ∧ (t < 10000000 ∨ 50000000 < t)) := by
  simp [art107ControlledTradeLiabilityModel, LegalModel.literal, and_est_iff, and_neg_iff,
    inRangeLimit_est_iff, inRangeLimit_neg_iff, and_assoc, or_assoc]

/-- 第一百零七条第 1/4 款与第 3 款罚款及逾期后果严格隔离回归定理：
全称证明第 3 款单位罚款区间与逾期停产整顿不受第 1 款个人罚款或销售逾期状态影响，
第 1/4 款单位与个人罚款不受第 3 款转让罚款影响，并逐一复验审校反例算例。 -/
theorem art107_fine_and_overdue_isolation :
    (∀ (f : Art107Facts) (pf₁ pf₂ : Option Nat) (sov₁ sov₂ : FactStatus),
      (art107ControlledTradeLiabilityModel.expected
        { f with saleOverduePersonFineFen := pf₁, saleOverdueNotCorrected := sov₁ }).transferUnitFineInBand =
      (art107ControlledTradeLiabilityModel.expected
        { f with saleOverduePersonFineFen := pf₂, saleOverdueNotCorrected := sov₂ }).transferUnitFineInBand ∧
      (art107ControlledTradeLiabilityModel.expected
        { f with saleOverduePersonFineFen := pf₁, saleOverdueNotCorrected := sov₁ }).transferOverdueRectificationTriggered =
      (art107ControlledTradeLiabilityModel.expected
        { f with saleOverduePersonFineFen := pf₂, saleOverdueNotCorrected := sov₂ }).transferOverdueRectificationTriggered) ∧
    (∀ (f : Art107Facts) (tf₁ tf₂ : Option Nat),
      (art107ControlledTradeLiabilityModel.expected { f with transferFineFen := tf₁ }).saleUnitFineInBand =
      (art107ControlledTradeLiabilityModel.expected { f with transferFineFen := tf₂ }).saleUnitFineInBand ∧
      (art107ControlledTradeLiabilityModel.expected { f with transferFineFen := tf₁ }).saleOverduePersonFineInBand =
      (art107ControlledTradeLiabilityModel.expected { f with transferFineFen := tf₂ }).saleOverduePersonFineInBand) ∧
    -- 回归见证 1：仅违法出借，单位拟罚 10 万元（10_000_000 分），不填个人罚款；未逾期与逾期下转让罚款均成立且逾期整顿独立识别
    (let lendNotOverdue : Art107Facts :=
       ⟨.negated, .negated, .negated, .negated, .established, .negated, none, none, none, some 10000000⟩
     let lendOverdue : Art107Facts :=
       { lendNotOverdue with transferOverdueNotCorrected := .established }
     let lendOverdueLowPerson : Art107Facts :=
       { lendOverdue with saleOverduePersonFineFen := some 4999999 }
     let lendOverdueValidPerson : Art107Facts :=
       { lendOverdue with saleOverduePersonFineFen := some 5000000 }
     (art107ControlledTradeLiabilityModel.expected lendNotOverdue).transferUnitFineInBand = .established ∧
     (art107ControlledTradeLiabilityModel.expected lendNotOverdue).transferOverdueRectificationTriggered = .negated ∧
     (art107ControlledTradeLiabilityModel.expected lendOverdue).transferUnitFineInBand = .established ∧
     (art107ControlledTradeLiabilityModel.expected lendOverdue).transferOverdueRectificationTriggered = .established ∧
     (art107ControlledTradeLiabilityModel.expected lendOverdue).saleOverdueEscalationTriggered = .negated ∧
     (art107ControlledTradeLiabilityModel.expected lendOverdueLowPerson).transferUnitFineInBand = .established ∧
     (art107ControlledTradeLiabilityModel.expected lendOverdueValidPerson).transferUnitFineInBand = .established) ∧
    -- 回归见证 2：仅违法销售且逾期，单位 20 万元、个人 5 万元，不填转让罚款；销售单位与个人罚款均成立，转让罚款独立待核
    (let saleOnlyOverdue : Art107Facts :=
       ⟨.established, .established, .negated, .negated, .negated, .negated,
        some 20000000, some 5000000, none, none⟩
     (art107ControlledTradeLiabilityModel.expected saleOnlyOverdue).saleLiabilityTriggered = .established ∧
     (art107ControlledTradeLiabilityModel.expected saleOnlyOverdue).saleOverdueEscalationTriggered = .established ∧
     (art107ControlledTradeLiabilityModel.expected saleOnlyOverdue).saleUnitFineInBand = .established ∧
     (art107ControlledTradeLiabilityModel.expected saleOnlyOverdue).saleOverduePersonFineInBand = .established ∧
     (art107ControlledTradeLiabilityModel.expected saleOnlyOverdue).transferOverdueRectificationTriggered = .negated ∧
     (art107ControlledTradeLiabilityModel.expected saleOnlyOverdue).transferUnitFineInBand = .undetermined) := by
  refine ⟨fun f pf₁ pf₂ sov₁ sov₂ => ⟨rfl, rfl⟩, fun f tf₁ tf₂ => ⟨rfl, rfl⟩, by decide, by decide⟩

/-- 第 63 条与第 107 条第 2、4 款“互联网购买剧毒/易制爆危化品”处罚衔接输入结构（显式单列买方单位身份，避免将例外个人因缺单位凭证误拉入第 107 条第 2 款）。 -/
@[legal_model] structure OnlinePurchaseGapFacts where
  isToxicOrPrecursorOnlinePurchase : FactStatus
  /-- 买方是否为单位主体（`.established` = 单位；`.negated` = 个人等非单位主体；`.undetermined` = 主体身份待核）。 -/
  buyerIsUnit : FactStatus
  /-- 买方是否为第 107 条第 2 款禁购个人（已排除属于剧毒化学品的农药及含易制爆危化品生活用品两类明文例外）。 -/
  buyerIsIndividualNotCarveOut : FactStatus
  /-- 单位买方是否持有本法第 58 条第 1 款、第 2 款规定的相关许可证件或者证明文件（仅在 `buyerIsUnit` 为单位时构成无证单位要件）。 -/
  buyerUnitHoldsArt58Credential : FactStatus

/-- 第 107 条互联网购买剧毒/易制爆罚则评估模型（绑定第 107 条第 4 款及第 63 条、第 107 条第 2 款法源）：
- `broad = false`（文义读法）：仅当属禁购个人，或系单位且不具有第 58 条第 1/2 款凭证时落入第 107 条第 2 款；明文例外个人（如个人购买属于剧毒化学品的农药）不因无单位凭证而落入第 2 款；
- `broad = true`（扩张读法）：凡违反第 63 条互联网购买即一并落入第 107 条第 2 款（第 63 条禁购本身由 `SafeUseAndOperation.art63OnlineControlledTradeBanModel` 独立刻画）。 -/
@[legal_model] def art107OnlinePurchaseEvalModel :
    LegalModel (Bool → OnlinePurchaseGapFacts → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 107, "4"⟩
      "违反本法规定，在互联网上销售剧毒化学品、易制爆危险化学品的，由负有危险化学品安全监督管理职责的部门按照职责分工依照本条第一款的规定予以处理、处罚。")
    "并列比较第 107 条第 2、4 款对违反第 63 条在互联网上购买剧毒/易制爆危化品情形的文义读法与扩张读法。"
    "显式以 `buyerIsUnit.and buyerUnitHoldsArt58Credential.not` 刻画第 107 条第 2 款“无第 58 条凭证的单位购买”，避免将购买剧毒农药等明文例外的个人因无单位凭证误判落入第 2 款；在网购成立前提下严格区分严格相反（一是、一否）与事实待核（一是、一待核），留交法学复核。"
    (fun broad f =>
      let unlicensedUnitPurchase := f.buyerIsUnit.and f.buyerUnitHoldsArt58Credential.not
      if broad then f.isToxicOrPrecursorOnlinePurchase
      else f.isToxicOrPrecursorOnlinePurchase.and
        (f.buyerIsIndividualNotCarveOut.or unlicensedUnitPurchase))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 63, "1"⟩ "禁止在互联网上销售、购买剧毒化学品、易制爆危险化学品。")
        "第 63 条同时禁止互联网销售与购买。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 107, "2"⟩ "不具有本法第五十八条第一款、第二款规定的相关许可证件或者证明文件的单位购买剧毒化学品、易制爆危险化学品，或者个人购买剧毒化学品（属于剧毒化学品的农药除外）、易制爆危险化学品（含有易制爆危险化学品的食品添加剂、药品、兽药、消毒剂等生活用品除外）的，由公安机关没收所购买的剧毒化学品、易制爆危险化学品，可以并处二万元以上五万元以下的罚款。")
        "第 107 条第 2 款仅处罚无第 58 条凭证单位或禁购个人购买。"])
    (externalFacts := ["是否采用扩张读法、是否互联网购买剧毒/易制爆、买方是否为单位、是否禁购个人、单位是否持第 58 条凭证。"])

/-- 第 107 条互联网购买剧毒/易制爆罚则评估模型全称三态充要条件（覆盖 `broad = true` 与 `broad = false` 全体输入）。 -/
theorem art107_online_purchase_eval_iff (broad : Bool) (f : OnlinePurchaseGapFacts) :
    (art107OnlinePurchaseEvalModel.expected broad f = .established ↔
      f.isToxicOrPrecursorOnlinePurchase = .established ∧
      (broad = true ∨ f.buyerIsIndividualNotCarveOut = .established ∨
       (f.buyerIsUnit = .established ∧ f.buyerUnitHoldsArt58Credential = .negated))) ∧
    (art107OnlinePurchaseEvalModel.expected broad f = .negated ↔
      f.isToxicOrPrecursorOnlinePurchase = .negated ∨
      (broad = false ∧ f.buyerIsIndividualNotCarveOut = .negated ∧
       (f.buyerIsUnit = .negated ∨ f.buyerUnitHoldsArt58Credential = .established))) := by
  cases broad <;>
    simp [art107OnlinePurchaseEvalModel, LegalModel.literal, and_est_iff, and_neg_iff,
      or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第 107 条互联网购买剧毒/易制爆罚则双候选解释（均标 `.unverified`，留交法学复核；
共同适用域为全部 `OnlinePurchaseGapFacts`，保证两项候选在适用域上均有真实成立与不成立见证，非重言成立）。 -/
@[legal_auxiliary "第一百零七条互联网购买剧毒易制爆罚则衔接未核验候选解释（严格文义）"]
def art107OnlinePurchaseLiteralCandidate : Candidate OnlinePurchaseGapFacts where
  id := "hc_art107_online_purchase_literal_gap"
  provisionId := "cn_06_030#107#4"
  methods := [.literal, .systematic]
  basis :=
    { kind := .statutoryText
      sourceTitle := "中华人民共和国危险化学品安全法（第六十三条、第一百零七条第二款与第四款）"
      effectiveDate := some 20260501
      scopeNote := "第 63 条并禁互联网销售与购买，而第 107 条第 4 款仅明文处罚‘互联网上销售’，持证单位或第 107 条第 2 款明文例外个人违规网购在条文字面未获第 107 条直接罚则覆盖。" }
  status := .unverified
  applies := fun _ => True
  holds := fun f => art107OnlinePurchaseEvalModel.expected false f = .established

@[legal_auxiliary "第一百零七条互联网购买剧毒易制爆罚则衔接未核验候选解释（目的扩张）"]
def art107OnlinePurchaseBroadCandidate : Candidate OnlinePurchaseGapFacts where
  id := "hc_art107_online_purchase_broad_p2"
  provisionId := "cn_06_030#107#4"
  methods := [.purposive]
  basis :=
    { kind := .statutoryText
      sourceTitle := "中华人民共和国危险化学品安全法（第六十三条、第一百零七条第二款与第四款）"
      effectiveDate := some 20260501
      scopeNote := "目的扩张读法认为第 63 条禁令使互联网购买一律落入第 107 条第 2 款公安没收与罚款。" }
  status := .unverified
  applies := fun _ => True
  holds := fun f => art107OnlinePurchaseEvalModel.expected true f = .established

/-- 第 63 条与第 107 条双候选解释三态对照充要条件（网购成立下的 27 组三态输入严格分列）：
1. **严格相反（一是、一否）**：当且仅当非禁购个人且（非单位主体——如购买剧毒农药的明文例外个人，或明确持第 58 条凭证）；
2. **事实待核分离（一是、一待核）**：未触发第 107 条第 2 款成立条件且未满足明确排除条件（主体或持证关键事实待核）；
3. **是否已证成存在差异（成立 vs 未成立，以上两者之并）**：不能仅据此项反推买方确定持证。 -/
theorem art107_online_purchase_candidates_disagreement_iff (f : OnlinePurchaseGapFacts)
    (honline : f.isToxicOrPrecursorOnlinePurchase = .established) :
    ((art107OnlinePurchaseEvalModel.expected true f = .established ∧
      art107OnlinePurchaseEvalModel.expected false f = .negated) ↔
     (f.buyerIsIndividualNotCarveOut = .negated ∧
      (f.buyerIsUnit = .negated ∨ f.buyerUnitHoldsArt58Credential = .established))) ∧
    ((art107OnlinePurchaseEvalModel.expected true f = .established ∧
      art107OnlinePurchaseEvalModel.expected false f = .undetermined) ↔
     (f.buyerIsIndividualNotCarveOut ≠ .established ∧
      ¬(f.buyerIsUnit = .established ∧ f.buyerUnitHoldsArt58Credential = .negated) ∧
      ¬(f.buyerIsIndividualNotCarveOut = .negated ∧
        (f.buyerIsUnit = .negated ∨ f.buyerUnitHoldsArt58Credential = .established)))) ∧
    ((art107OnlinePurchaseEvalModel.expected true f = .established ∧
      art107OnlinePurchaseEvalModel.expected false f ≠ .established) ↔
     (f.buyerIsIndividualNotCarveOut ≠ .established ∧
      ¬(f.buyerIsUnit = .established ∧ f.buyerUnitHoldsArt58Credential = .negated))) := by
  rcases f with ⟨onl, unit, ind, cred⟩
  dsimp only at honline ⊢
  subst honline
  cases unit <;> cases ind <;> cases cred <;> decide

/-- 第 63 条与第 107 条互联网购买衔接留白非重言多点见证：
显性区分非网购双否、禁购个人双成立、无证单位仍命中第 2 款双成立、
购买明文例外剧毒农药的个人（无论单位凭证字段为何值，文义路均明确排除 `.negated` 而扩张路保留 `.established`）、
持证单位严格相反、单位持证待核“一是、一待核”及 `DisagreeOn (fun _ => True)`。 -/
theorem art107_online_purchase_disagree_witness :
    art107OnlinePurchaseLiteralCandidate.status = .unverified ∧
    art107OnlinePurchaseBroadCandidate.status = .unverified ∧
    -- 非网购：双否
    art107OnlinePurchaseEvalModel.expected false ⟨.negated, .established, .negated, .established⟩ = .negated ∧
    art107OnlinePurchaseEvalModel.expected true ⟨.negated, .established, .negated, .established⟩ = .negated ∧
    -- 禁购个人网购：双成立
    art107OnlinePurchaseEvalModel.expected false ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art107OnlinePurchaseEvalModel.expected true ⟨.established, .negated, .established, .negated⟩ = .established ∧
    -- 无证单位网购：仍命中第 107 条第 2 款（文义与扩张双成立）
    art107OnlinePurchaseEvalModel.expected false ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art107OnlinePurchaseEvalModel.expected true ⟨.established, .established, .negated, .negated⟩ = .established ∧
    -- 个人购买明文例外的剧毒农药：无论单位凭证字段取否/待核/是，均不因无单位凭证落入第 2 款（文义明确否，扩张假设独立保留成立）
    (∀ cred : FactStatus,
      art107OnlinePurchaseEvalModel.expected false ⟨.established, .negated, .negated, cred⟩ = .negated ∧
      art107OnlinePurchaseEvalModel.expected true ⟨.established, .negated, .negated, cred⟩ = .established) ∧
    -- 持证单位网购：严格相反（一是、一否）
    art107OnlinePurchaseEvalModel.expected true ⟨.established, .established, .negated, .established⟩ = .established ∧
    art107OnlinePurchaseEvalModel.expected false ⟨.established, .established, .negated, .established⟩ = .negated ∧
    -- 单位持证状态待核：一是、一待核
    art107OnlinePurchaseEvalModel.expected true ⟨.established, .established, .negated, .undetermined⟩ = .established ∧
    art107OnlinePurchaseEvalModel.expected false ⟨.established, .established, .negated, .undetermined⟩ = .undetermined ∧
    DisagreeOn (fun _ => True)
      art107OnlinePurchaseLiteralCandidate.holds
      art107OnlinePurchaseBroadCandidate.holds := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    fun cred => by cases cred <;> decide,
    by decide, by decide, by decide, by decide,
    ⟨⟨.established, .established, .negated, .established⟩, trivial,
      Or.inr ⟨by simp [art107OnlinePurchaseBroadCandidate]; decide,
              by simp [art107OnlinePurchaseLiteralCandidate]; decide⟩⟩⟩

end CnLaw.Semantics.Social.HazardousChemicals.LegalLiabilityPart1
