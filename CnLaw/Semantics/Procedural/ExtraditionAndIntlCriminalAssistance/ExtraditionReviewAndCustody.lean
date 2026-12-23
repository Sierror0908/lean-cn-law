import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国引渡法》引渡审查、期限衔接与强制措施（第 16 至 24、27、30、32 至 35、37 条）

法源：《中华人民共和国引渡法》，2000 年 12 月 28 日公布并施行（`cn_09_006`，`2000-12-28` 版）。
对应全国骨架 `CnLawNational.S.Procedural.S006` 的 `s_16` 至 `s_24`、`s_27`、`s_30`、`s_32` 至 `s_35`、`s_37`。

本文件覆盖第二章第三节审查程序与第四节强制措施中尚未建模的全部 16 条规则，并依据反隐藏冲突原则
显性证明三处结构性衔接问题（均以待法学复核的开放候选形式呈现，不越权定性立法漏洞）：
1. **第 18 条补充材料期限计日口径分歧与终止案件后强制措施解除衔接空白（账本线索 `12bed7eb0cfe`）**：
   正式请求到达外交部后，外交部依第 18 条第 1 款要求 30 日（可延 15 日）内补充材料，逾期未补时
   依第 18 条第 2 款终止案件。关于“三十日内/延长十五日”是否计入起算当日，模型并列计入首日
   （`30 ≤ d` / `45 ≤ d` 触发终止）与不含首日相对日序（`30 < d` / `45 < d` 触发终止）两项
   `unverified` 候选解释，在未延 `d = 30` 与已延 `d = 45` 处分别证出分歧，不判定法定计日。
   同时，第 31 条第 2 款仅处理正式请求到达前的拘留撤销，第 28、29 条仅处理最高法或国务院不引渡
   决定后的解除，第 37 条仅处理外国撤销或放弃请求后的解除。严格文义下全部明示解除触发均不成立，
   而体系目的解释候选主张案件终止当然触发解除。模型以 `Interpretation.Candidate` 并列两种
   `unverified` 读法，证出分歧与修法补丁定理。
2. **第 27 条法院审查中三十日补充材料逾期后果未明**：
   与第 18 条不同，第 27 条未写明能否延长、逾期是否终止或按现有材料裁定不引渡；模型以并列候选
   显性证出两种读法的分歧。
3. **第 21 条最高人民检察院一个月通知期限与第 34 条二十四小时讯问期限**：
   严格调用 `CnLaw.Kernel.TimePeriod` 的精确公历加月（`computePeriodEnd` / `PeriodSpec.months 1`）
   与小时加算（`addHours`），绝不以固定 30 日近似自然月。
-/

namespace CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.ExtraditionReviewAndCustody

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "三值析取成立的纯逻辑刻画"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的纯逻辑刻画"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值合取遇否定恒否定的纯逻辑刻画"]
private theorem and_negated (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值合取遇未决不成立的纯逻辑刻画"]
private theorem and_undetermined_ne_established (a : FactStatus) :
    a.and .undetermined ≠ .established := by
  cases a <;> decide

@[legal_auxiliary "布尔合取为真的纯逻辑刻画"]
private theorem bool_and_eq_true (a b : Bool) :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

/-! ## 第 16 条：外交部形式审查、高级人民法院实质审查与最高人民法院复核分工 -/

@[legal_model] def spcReviewOrgan : LegalModel (List OrgId) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 16 "2"
       "最高人民法院指定的高级人民法院对请求国提出的引渡请求是否符合本法和引渡条约关于引渡条件等规定进行审查并作出裁定。最高人民法院对高级人民法院作出的裁定进行复核。"
     methods := [.literal]
     conclusion := "最高人民法院负责指定审查的高级人民法院并复核其裁定。"
     scopeNote := "仅固定最高人民法院既有组织身份，具体指定的高级人民法院由外部核定。" },
   [supremeCourtOrgId]⟩

@[legal_model] def spcReviewOrganMapping : LegalModel.EnumerationMapping spcReviewOrgan where
  entries := [("最高人民法院", [supremeCourtOrgId])]

@[legal_model, legal_organization_use] def spcReviewOrganRef :
    OrganizationReferences spcReviewOrganMapping :=
  ⟨fun id => some (.organization id)⟩

@[legal_model] structure ReviewStageFacts where
  mfaReviewedFormalCompliance : FactStatus
  hpcDesignatedBySpc : FactStatus
  hpcRuledOnConditions : FactStatus
  reviewingApexOrgan : OrgId
  spcReviewedRuling : FactStatus

/-- 第 16 条两阶段三环节审查完备性：外交部形式审查、最高法指定高院实质裁定、最高法复核。 -/
@[legal_model] def reviewStagesComplete : LegalModel (ReviewStageFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 16 "1"
       "外交部收到请求国提出的引渡请求后，应当对引渡请求书及其所附文件、材料是否符合本法第二章第二节和引渡条约的规定进行审查。"
     supporting := [
       ⟨spcReviewOrgan.reading.source, .relatedProvision,
         "第16条第2款规定最高法指定高院实质审查并由最高法复核。"⟩]
     methods := [.literal]
     conclusion := "引渡审查依次包含外交部形式审查、最高人民法院指定的高级人民法院实体审查裁定以及最高人民法院复核。"
     scopeNote := "复核机关非最高人民法院时返回否定，不替代国务院最终决定阶段。"
     externalFacts := ["外交部形式审查、最高法指定与高院裁定、复核机关及最高法复核事实。"] },
   fun f =>
     FactStatus.all
       [f.mfaReviewedFormalCompliance,
        f.hpcDesignatedBySpc,
        f.hpcRuledOnConditions,
        FactStatus.ofBool (spcReviewOrgan.expected.contains f.reviewingApexOrgan),
        f.spcReviewedRuling]⟩

theorem art16_review_stages_iff (f : ReviewStageFacts) :
    reviewStagesComplete.expected f = .established ↔
      f.mfaReviewedFormalCompliance = .established ∧
      f.hpcDesignatedBySpc = .established ∧
      f.hpcRuledOnConditions = .established ∧
      f.reviewingApexOrgan = supremeCourtOrgId ∧
      f.spcReviewedRuling = .established := by
  by_cases horg : f.reviewingApexOrgan = supremeCourtOrgId
  · simp [reviewStagesComplete, spcReviewOrgan, horg, FactStatus.all,
      FactStatus.and_eq_established_iff, FactStatus.ofBool]
  · simp [reviewStagesComplete, spcReviewOrgan, horg, FactStatus.all,
      FactStatus.and_eq_established_iff, FactStatus.ofBool]

/-! ## 第 17 条：多国并发引渡请求的优先顺序综合考量 -/

@[legal_model, legal_non_action] inductive PriorityFactor where
  | receiptOrder
  | treatyRelationship
  deriving DecidableEq, Repr

@[legal_model] def priorityFactors : LegalModel (List PriorityFactor) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 17 "1"
       "对于两个以上国家就同一行为或者不同行为请求引渡同一人的，应当综合考虑中华人民共和国收到引渡请求的先后、中华人民共和国与请求国是否存在引渡条约关系等因素，确定接受引渡请求的优先顺序。"
     methods := [.literal]
     conclusion := "两个以上国家请求引渡同一人时，须综合考量收到请求先后及是否存在引渡条约关系等因素。"
     scopeNote := "“等因素”表明开放式综合考量，本条不规定单一刚性排序公式。" },
   [.receiptOrder, .treatyRelationship]⟩

@[legal_model] def priorityFactorsMapping : LegalModel.EnumerationMapping priorityFactors where
  entries := [
    ("中华人民共和国收到引渡请求的先后", [.receiptOrder]),
    ("中华人民共和国与请求国是否存在引渡条约关系", [.treatyRelationship])]

@[legal_model] structure ConcurrentRequestsFacts where
  requestingStateCount : Nat
  sameTargetPerson : FactStatus
  consideredFactor : PriorityFactor → FactStatus

/-- 第 17 条启动与程序义务核验：国家数至少为 2 且指向同一被请求引渡人时，
须至少综合考量法条明列的两项因素；仅 1 国请求时不触发竞合程序。 -/
@[legal_model] def concurrentPriorityAssessed :
    LegalModel (ConcurrentRequestsFacts → FactStatus × FactStatus) :=
  ⟨{ priorityFactors.reading with
     conclusion := "请求国数量不少于二且针对同一人时触发第17条竞合程序，且两项明列因素均须纳入考量。"
     externalFacts := ["请求国数量、是否针对同一被请求引渡人及各法定考量因素是否已综合评估。"] },
   fun f =>
     let triggered := (FactStatus.ofBool (decide (2 ≤ f.requestingStateCount))).and f.sameTargetPerson
     let factorsMet := FactStatus.all (priorityFactors.expected.map f.consideredFactor)
     (triggered, triggered.and factorsMet)⟩

theorem art17_concurrent_requests_iff (f : ConcurrentRequestsFacts) :
    ((concurrentPriorityAssessed.expected f).1 = .established ↔
      2 ≤ f.requestingStateCount ∧ f.sameTargetPerson = .established) ∧
    ((concurrentPriorityAssessed.expected f).2 = .established ↔
      2 ≤ f.requestingStateCount ∧ f.sameTargetPerson = .established ∧
      ∀ k : PriorityFactor, f.consideredFactor k = .established) := by
  constructor
  · by_cases h : 2 ≤ f.requestingStateCount
    · simp [concurrentPriorityAssessed, h, FactStatus.ofBool, FactStatus.and_eq_established_iff]
    · simp [concurrentPriorityAssessed, h, FactStatus.ofBool, FactStatus.and_eq_established_iff]
  · by_cases h : 2 ≤ f.requestingStateCount
    · simp only [concurrentPriorityAssessed, h, decide_true, FactStatus.ofBool,
        FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff, List.mem_map,
        true_and]
      constructor
      · rintro ⟨hs, hall⟩
        refine ⟨hs, fun k => hall (f.consideredFactor k) ⟨k, ?_, rfl⟩⟩
        cases k <;> decide
      · rintro ⟨hs, hall⟩
        refine ⟨hs, ?_⟩
        rintro _ ⟨k, _, rfl⟩
        exact hall k
    · simp [concurrentPriorityAssessed, h, FactStatus.ofBool, FactStatus.and_eq_established_iff]

/-! ## 第 18 条：补充材料三十日（可延十五日）、终止案件与强制措施解除衔接空白 -/

/-- 第 18 条补充材料审查与期限事实。
`elapsedDaysWithoutSupplement` 为自外交部要求请求国提供补充材料之日（记为第 0 日）起至核查日止，
请求国持续未提供补充材料的相对整日差 `d = 核查日 - 要求补正日`（自然数；`d = 0` 表示要求补正当日，
`d = 30` 表示第 30 个相对日，`d = 45` 表示第 45 个相对日）。 -/
@[legal_model] structure SupplementationFacts where
  nonCompliantWithSec2OrTreaty : FactStatus
  requestedExtension : FactStatus
  extensionGranted : FactStatus
  elapsedDaysWithoutSupplement : Option Nat

/-- 第 18 条第 2 款外交部终止案件义务的两种计日候选口径输出：
- `includeStartDay`：计入首日（`d = 0` 计作第 1 日；等价于满 30/45 个完整日即届满），
  未延长时 `d ≤ 29` 仍在期内、`30 ≤ d`（即 `29 < d`）触发终止；
  经请求并获准延长 15 日时 `d ≤ 44` 仍在期内、`45 ≤ d`（即 `44 < d`）触发终止；
- `excludeStartDay`：不含首日的相对日序口径（`d = 0` 不计入），
  未延长时 `d ≤ 30` 仍在期内、`30 < d`（即 `31 ≤ d`）触发终止；
  经请求并获准延长 15 日时 `d ≤ 45` 仍在期内、`45 < d`（即 `46 ≤ d`）触发终止。 -/
@[legal_model] structure Art18TerminationReadings where
  includeStartDay : FactStatus
  excludeStartDay : FactStatus
  deriving DecidableEq, Repr

/-- 第 18 条补充材料逾期与外交部终止义务判定（并列两种计日候选口径）：
- 不符合第二章第二节和引渡条约规定时，可要求 30 日内补充；
- 经请求国请求且获准延长 15 日时，上限为 45 日；未请求却记为获延属于输入矛盾，两口径均返回 `undetermined`；
- 逾有效期限仍未补充的，外交部应当终止该引渡案件（依同款后句不禁止请求国就同一犯罪再次提出请求）。
因《引渡法》未明文规定起算当日是否计入，本模型同时输出计入首日（`includeStartDay`）与不含首日相对日序
（`excludeStartDay`）两种读法，不自行判定法定计日。 -/
@[legal_model] def art18TerminationDuty :
    LegalModel (SupplementationFacts → Art18TerminationReadings) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 18 "2"
       "请求国未在上述期限内提供补充材料的，外交部应当终止该引渡案件。请求国可以对同一犯罪再次提出引渡该人的请求。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 18 "1"
         "外交部对请求国提出的引渡请求进行审查，认为不符合本法第二章第二节和引渡条约的规定的，可以要求请求国在三十日内提供补充材料。经请求国请求，上述期限可以延长十五日。",
         .relatedProvision, "第1款规定三十日补正期及经请求可延长十五日。"⟩]
     methods := [.literal, .systematic]
     conclusion := "基础补正期为三十日，经请求国请求并获准延长十五日时为四十五日；逾有效期限未补充的，外交部应当终止该引渡案件，但不禁止请求国就同一犯罪再次请求。针对“三十日内/延长十五日”是否计入起算当日，并列计入首日（30 ≤ d / 45 ≤ d 触发终止）与不含首日相对日序（30 < d / 45 < d 触发终止）两种口径。"
     scopeNote := "d 为相对整日差（d = 核查日 - 要求补正日）：includeStartDay 以未延 d ≤ 29、已延 d ≤ 44 为期内，30 ≤ d / 45 ≤ d 触发终止；excludeStartDay 以未延 d ≤ 30、已延 d ≤ 45 为期内，30 < d / 45 < d 触发终止。本函数不判定法定计日或节假日顺延，亦不替代强制措施解除判断（另见 art18ReleaseGapModel）。"
     assumptions := ["相对整日差 d = 核查日 - 要求补正日；起算当日是否计入的两项计日候选均保持 unverified 并列登记，不推定法定计日规则。"]
     externalFacts := ["是否不符形式或条约要求、请求国是否申请延长、是否获准延长及连续未补正相对整日差 d。"] },
   fun f =>
     let eval (over30Pred over45Pred : Nat → Bool) : FactStatus :=
       if f.requestedExtension = .negated ∧ f.extensionGranted = .established then
         .undetermined
       else
         let limitStatus :=
           match f.elapsedDaysWithoutSupplement with
           | none => .undetermined
           | some d =>
             let over30 := FactStatus.ofBool (over30Pred d)
             let over45 := FactStatus.ofBool (over45Pred d)
             match f.requestedExtension.and f.extensionGranted with
             | .established => over45
             | .negated => over30
             | .undetermined => if over30 = over45 then over30 else .undetermined
         f.nonCompliantWithSec2OrTreaty.and limitStatus
     { includeStartDay := eval (fun d => decide (29 < d)) (fun d => decide (44 < d))
       excludeStartDay := eval (fun d => decide (30 < d)) (fun d => decide (45 < d)) }⟩

@[legal_model] def art18DayCountIncludeStartCandidate :
    Interpretation.Candidate SupplementationFacts where
  id := "extradition.art18.supplement.include-start-day"
  provisionId := "cn_09_006:2000-12-28:18.2"
  methods := [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国引渡法》第18条（计入首日/满30日或满45日即触发终止口径）"
    effectiveDate := some 20001228
    scopeNote := "候选解释：将要求补正当日（d = 0）计入期间（等价于满 30/45 个完整日仍未补正即逾期），未延 30 ≤ d、已延 45 ≤ d 触发外交部终止义务；法定计日口径待法学复核。" }
  status := .unverified
  applies := fun f =>
    f.nonCompliantWithSec2OrTreaty = .established ∧
    ¬ (f.requestedExtension = .negated ∧ f.extensionGranted = .established) ∧
    f.elapsedDaysWithoutSupplement.isSome = true
  holds := fun f => (art18TerminationDuty.expected f).includeStartDay = .established

@[legal_model] def art18DayCountExcludeStartCandidate :
    Interpretation.Candidate SupplementationFacts where
  id := "extradition.art18.supplement.exclude-start-day"
  provisionId := "cn_09_006:2000-12-28:18.2"
  methods := [.systematic]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《中华人民共和国引渡法》第18条（不含首日之相对日序口径）"
    effectiveDate := some 20001228
    scopeNote := "候选解释：参照不含首日的相对日序计期（d = 0 不计入），未延 d ≤ 30、已延 d ≤ 45 仍在期内，30 < d / 45 < d 方触发外交部终止义务；法定计日口径待法学复核。" }
  status := .unverified
  applies := fun f =>
    f.nonCompliantWithSec2OrTreaty = .established ∧
    ¬ (f.requestedExtension = .negated ∧ f.extensionGranted = .established) ∧
    f.elapsedDaysWithoutSupplement.isSome = true
  holds := fun f => (art18TerminationDuty.expected f).excludeStartDay = .established

@[legal_model] structure Art18DayCountCandidateSet where
  candidates : List (Interpretation.Candidate SupplementationFacts)

@[legal_model] def art18DayCountCandidates : LegalModel Art18DayCountCandidateSet :=
  ⟨{ source := art18TerminationDuty.reading.source
     supporting := art18TerminationDuty.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "《引渡法》未明文规定第18条三十日（可延十五日）补充材料期限是否计入起算当日，并列计入首日（30 ≤ d / 45 ≤ d 触发）与不含首日相对日序（30 < d / 45 < d 触发）两项未核验候选读法，二者在未延 d = 30 与已延 d = 45 处直接分歧。"
     scopeNote := "两项候选解释均保持 unverified，不判定法定计日或节假日顺延，交法学复核裁断。"
     externalFacts := ["是否不符形式或条约要求、请求国是否申请延长、是否获准延长及连续未补正相对整日差 d。"] },
   ⟨[art18DayCountIncludeStartCandidate, art18DayCountExcludeStartCandidate]⟩⟩

/-- 证成第 18 条三十日（可延十五日）补正期两种计日候选口径的精确边界及未延 `d = 30`、已延 `d = 45` 两处分歧：
1. 计入首日口径（`includeStartDay`）：未延 `d = 29` 不触发、`d = 30` 触发（`↔ 30 ≤ d`）；已延 `d = 44` 不触发、`d = 45` 触发（`↔ 45 ≤ d`）；
2. 不含首日相对日序口径（`excludeStartDay`）：未延 `d = 30` 不触发、`d = 31` 触发（`↔ 30 < d`）；已延 `d = 45` 不触发、`d = 46` 触发（`↔ 45 < d`）；
3. 两项候选解释均保持 `isCurrent = false`（`unverified`），并在未延子域（见证 `d = 30`）与已延子域（见证 `d = 45`）分别构成非空真 `Interpretation.DisagreeOn`。 -/
theorem art18_termination_boundaries (d : Nat) :
    let mk := fun ext days =>
      ({ nonCompliantWithSec2OrTreaty := .established
         requestedExtension := ext
         extensionGranted := ext
         elapsedDaysWithoutSupplement := some days } : SupplementationFacts)
    (art18TerminationDuty.expected (mk .negated 29)).includeStartDay = .negated ∧
    (art18TerminationDuty.expected (mk .negated 30)).includeStartDay = .established ∧
    ((art18TerminationDuty.expected (mk .negated d)).includeStartDay = .established ↔ 30 ≤ d) ∧
    (art18TerminationDuty.expected (mk .established 44)).includeStartDay = .negated ∧
    (art18TerminationDuty.expected (mk .established 45)).includeStartDay = .established ∧
    ((art18TerminationDuty.expected (mk .established d)).includeStartDay = .established ↔ 45 ≤ d) ∧
    (art18TerminationDuty.expected (mk .negated 30)).excludeStartDay = .negated ∧
    (art18TerminationDuty.expected (mk .negated 31)).excludeStartDay = .established ∧
    ((art18TerminationDuty.expected (mk .negated d)).excludeStartDay = .established ↔ 30 < d) ∧
    (art18TerminationDuty.expected (mk .established 45)).excludeStartDay = .negated ∧
    (art18TerminationDuty.expected (mk .established 46)).excludeStartDay = .established ∧
    ((art18TerminationDuty.expected (mk .established d)).excludeStartDay = .established ↔ 45 < d) ∧
    art18DayCountIncludeStartCandidate.isCurrent = false ∧
    art18DayCountExcludeStartCandidate.isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun f : SupplementationFacts =>
        art18DayCountIncludeStartCandidate.applies f ∧
        f.requestedExtension = .negated ∧
        f.extensionGranted = .negated)
      art18DayCountIncludeStartCandidate.holds
      art18DayCountExcludeStartCandidate.holds ∧
    Interpretation.DisagreeOn
      (fun f : SupplementationFacts =>
        art18DayCountIncludeStartCandidate.applies f ∧
        f.requestedExtension = .established ∧
        f.extensionGranted = .established)
      art18DayCountIncludeStartCandidate.holds
      art18DayCountExcludeStartCandidate.holds := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, ?_,
    by decide, by decide, ?_, by decide, by decide, ?_, rfl, rfl, ?_, ?_⟩
  · by_cases h : 29 < d
    · have hle : 30 ≤ d := by omega
      simp [art18TerminationDuty, h, hle, FactStatus.ofBool, FactStatus.and]
    · have hle : ¬ 30 ≤ d := by omega
      simp [art18TerminationDuty, h, hle, FactStatus.ofBool, FactStatus.and]
  · by_cases h : 44 < d
    · have hle : 45 ≤ d := by omega
      simp [art18TerminationDuty, h, hle, FactStatus.ofBool, FactStatus.and]
    · have hle : ¬ 45 ≤ d := by omega
      simp [art18TerminationDuty, h, hle, FactStatus.ofBool, FactStatus.and]
  · by_cases h : 30 < d <;>
      simp [art18TerminationDuty, h, FactStatus.ofBool, FactStatus.and]
  · by_cases h : 45 < d <;>
      simp [art18TerminationDuty, h, FactStatus.ofBool, FactStatus.and]
  · refine ⟨⟨.established, .negated, .negated, some 30⟩,
      ⟨⟨rfl, by decide, rfl⟩, rfl, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
    simp [art18DayCountExcludeStartCandidate, art18TerminationDuty, FactStatus.ofBool,
      FactStatus.and]
  · refine ⟨⟨.established, .established, .established, some 45⟩,
      ⟨⟨rfl, by decide, rfl⟩, rfl, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
    simp [art18DayCountExcludeStartCandidate, art18TerminationDuty, FactStatus.ofBool,
      FactStatus.and]

theorem art18_unrequested_extension_conflict (f : SupplementationFacts)
    (hno : f.requestedExtension = .negated) (hgr : f.extensionGranted = .established) :
    art18TerminationDuty.expected f = ⟨.undetermined, .undetermined⟩ := by
  simp [art18TerminationDuty, hno, hgr]

theorem art18_termination_duty_complete_iff (f : SupplementationFacts)
    (hvalid : ¬ (f.requestedExtension = .negated ∧ f.extensionGranted = .established)) :
    ((art18TerminationDuty.expected f).includeStartDay = .established ↔
      f.nonCompliantWithSec2OrTreaty = .established ∧
      ∃ d, f.elapsedDaysWithoutSupplement = some d ∧
        ((f.requestedExtension = .established ∧ f.extensionGranted = .established ∧ 45 ≤ d) ∨
         ((f.requestedExtension = .negated ∨ f.extensionGranted = .negated) ∧ 30 ≤ d) ∨
         (f.requestedExtension.and f.extensionGranted = .undetermined ∧ 45 ≤ d))) ∧
    ((art18TerminationDuty.expected f).excludeStartDay = .established ↔
      f.nonCompliantWithSec2OrTreaty = .established ∧
      ∃ d, f.elapsedDaysWithoutSupplement = some d ∧
        ((f.requestedExtension = .established ∧ f.extensionGranted = .established ∧ 45 < d) ∨
         ((f.requestedExtension = .negated ∨ f.extensionGranted = .negated) ∧ 30 < d) ∨
         (f.requestedExtension.and f.extensionGranted = .undetermined ∧ 45 < d))) := by
  rcases f with ⟨nc, req, gr, el⟩
  constructor
  · cases el with
    | none =>
      simp [art18TerminationDuty, hvalid, FactStatus.and_eq_established_iff]
    | some d =>
      cases req <;> cases gr
      all_goals try exact False.elim (hvalid ⟨rfl, rfl⟩)
      all_goals
        by_cases h30 : 29 < d <;> by_cases h45 : 44 < d
        · cases nc <;> simp [art18TerminationDuty, h30, h45, FactStatus.and, FactStatus.ofBool] <;> omega
        · cases nc <;> simp [art18TerminationDuty, h30, h45, FactStatus.and, FactStatus.ofBool] <;> omega
        · omega
        · cases nc <;> simp [art18TerminationDuty, h30, h45, FactStatus.and, FactStatus.ofBool] <;> omega
  · cases el with
    | none =>
      simp [art18TerminationDuty, hvalid, FactStatus.and_eq_established_iff]
    | some d =>
      cases req <;> cases gr
      all_goals try exact False.elim (hvalid ⟨rfl, rfl⟩)
      all_goals
        by_cases h30 : 30 < d <;> by_cases h45 : 45 < d
        · cases nc <;> simp [art18TerminationDuty, h30, h45, FactStatus.and, FactStatus.ofBool]
        · cases nc <;> simp [art18TerminationDuty, h30, h45, FactStatus.and, FactStatus.ofBool]
        · omega
        · cases nc <;> simp [art18TerminationDuty, h30, h45, FactStatus.and, FactStatus.ofBool]

/-- 第 18 条终止案件后强制措施解除衔接检验状态（对应统一账本待复核线索 `12bed7eb0cfe`）。 -/
@[legal_model] structure CustodyReleaseGapState where
  underExtraditionCoerciveMeasure : Bool
  formalRequestReceived : Bool
  mfaTerminatedUnderArt18 : Bool
  spcNonExtraditionRuling : Bool
  stateCouncilDenied : Bool
  foreignWithdrewOrAbandoned : Bool
  handoverAbandonedUnderArt40 : Bool
  deriving DecidableEq, Repr

/-- 严格文义读法：核对引渡法全部五处明示强制措施解除条款（第 28 条第 2 款、第 29 条第 3 款、
第 31 条第 2 款、第 37 条、第 40 条第 1 款），第 18 条第 2 款自身未写明解除义务与主体。 -/
@[legal_model] def art18LiteralReleaseTriggered (s : CustodyReleaseGapState) : Bool :=
  s.underExtraditionCoerciveMeasure &&
    (s.spcNonExtraditionRuling || s.stateCouncilDenied ||
      !s.formalRequestReceived || s.foreignWithdrewOrAbandoned ||
      s.handoverAbandonedUnderArt40)

/-- 体系/目的候选读法（待法学复核）：外交部依第 18 条第 2 款终止案件后，
附随的引渡强制措施失去案件依托，应当同步解除（亦或视逾期不补为放弃）。 -/
@[legal_model] def art18SystematicReleaseTriggered (s : CustodyReleaseGapState) : Bool :=
  art18LiteralReleaseTriggered s || (s.underExtraditionCoerciveMeasure && s.mfaTerminatedUnderArt18)

@[legal_model] def art18ReleaseLiteralCandidate :
    Interpretation.Candidate CustodyReleaseGapState where
  id := "extradition.art18.release.literal-gap"
  provisionId := "cn_09_006:2000-12-28:18.2"
  methods := [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国引渡法》第18条第2款、第28、29、31、37、40条"
    effectiveDate := some 20001228
    scopeNote := "候选解释：按严格文义，五处明示解除条款均未覆盖正式请求到达后因补正逾期由外交部终止的情形；待法学复核。" }
  status := .unverified
  applies := fun s => s.underExtraditionCoerciveMeasure = true
  holds := fun s => art18LiteralReleaseTriggered s = true

@[legal_model] def art18ReleaseSystematicCandidate :
    Interpretation.Candidate CustodyReleaseGapState where
  id := "extradition.art18.release.systematic-implied"
  provisionId := "cn_09_006:2000-12-28:18.2"
  methods := [.systematic, .purposive]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "引渡案件终止当然解除附随强制措施之体系解释候选"
    effectiveDate := some 20001228
    scopeNote := "候选解释：主张第18条终止案件当然导致强制措施解除；条文未明示通知与执行程序，待法学复核。" }
  status := .unverified
  applies := fun s => s.underExtraditionCoerciveMeasure = true
  holds := fun s => art18SystematicReleaseTriggered s = true

@[legal_model] structure Art18ReleaseReview where
  literal : CustodyReleaseGapState → Bool
  systematic : CustodyReleaseGapState → Bool
  candidates : List (Interpretation.Candidate CustodyReleaseGapState)

@[legal_model] def art18ReleaseGapModel : LegalModel Art18ReleaseReview :=
  ⟨{ source := art18TerminationDuty.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 28 "2"
         "最高人民法院核准或者作出不引渡裁定的，应当立即通知公安机关解除对被请求引渡人采取的强制措施。",
         .relatedProvision, "第28条第2款仅覆盖最高法不引渡裁定。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 29 "3"
         "国务院决定不引渡的，外交部应当及时通知请求国。人民法院应当立即通知公安机关解除对被请求引渡人采取的强制措施。",
         .relatedProvision, "第29条第3款仅覆盖国务院决定不引渡。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 31 "2"
         "公安机关采取引渡拘留措施后三十日内外交部没有收到外国正式引渡请求的，应当撤销引渡拘留，经该外国请求，上述期限可以延长十五日。",
         .relatedProvision, "第31条第2款仅覆盖未收到正式引渡请求。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 37 "1"
         "外国撤销、放弃引渡请求的，应当立即解除对被请求引渡人采取的引渡强制措施。",
         .relatedProvision, "第37条仅覆盖外国撤销或放弃引渡请求。"⟩]
     methods := [.literal, .systematic]
     conclusion := "正式引渡请求到达后因补正逾期由外交部依第18条第2款终止案件的，严格文义下全法五处明示强制措施解除条款均未触发；体系解释候选可补足解除结论，但通知与解除执行主体仍无明文。"
     scopeNote := "两项候选解释均保持 unverified，不作为现行法结论或自动定性为立法瑕疵，交法学复核裁断。"
     externalFacts := ["是否处于引渡强制措施中、正式请求是否已到达、外交部是否依第18条终止以及其余四类解除条件是否发生。"] },
   { literal := art18LiteralReleaseTriggered
     systematic := art18SystematicReleaseTriggered
     candidates := [art18ReleaseLiteralCandidate, art18ReleaseSystematicCandidate] }⟩

/-- 反例见证与分歧定理（线索 `12bed7eb0cfe`）：
在“紧急拘留 -> 收到正式请求 -> 补正逾期由外交部依第 18 条终止 -> 无法院/国务院不引渡决定且外国未明示撤回放弃”场景下，
1. 严格文义下全部法定解除触发均为 `false`；
2. 两种 `unverified` 候选解释构成 `Interpretation.DisagreeOn`；
3. 补丁/体系规则在 `underExtraditionCoerciveMeasure = true ∧ mfaTerminatedUnderArt18 = true` 时全称触发解除。 -/
theorem art18_termination_release_gap_and_divergence :
    let witness : CustodyReleaseGapState :=
      { underExtraditionCoerciveMeasure := true
        formalRequestReceived := true
        mfaTerminatedUnderArt18 := true
        spcNonExtraditionRuling := false
        stateCouncilDenied := false
        foreignWithdrewOrAbandoned := false
        handoverAbandonedUnderArt40 := false }
    art18ReleaseLiteralCandidate.isCurrent = false ∧
    art18ReleaseSystematicCandidate.isCurrent = false ∧
    art18LiteralReleaseTriggered witness = false ∧
    art18SystematicReleaseTriggered witness = true ∧
    Interpretation.DisagreeOn
      (fun s : CustodyReleaseGapState => s.underExtraditionCoerciveMeasure = true)
      art18ReleaseLiteralCandidate.holds
      art18ReleaseSystematicCandidate.holds ∧
    (∀ s : CustodyReleaseGapState,
      s.underExtraditionCoerciveMeasure = true →
      s.mfaTerminatedUnderArt18 = true →
      art18SystematicReleaseTriggered s = true) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine ⟨⟨true, true, true, false, false, false, false⟩, rfl, Or.inr ⟨rfl, ?_⟩⟩
    simp [art18ReleaseLiteralCandidate, art18LiteralReleaseTriggered]
  · intro s h1 h2
    simp [art18SystematicReleaseTriggered, h1, h2]

/-! ## 第 19 条：符合形式与条约要求时同步转交最高法、最高检 -/

@[legal_model] def art19Recipients : LegalModel (List OrgId) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 19 "1"
       "外交部对请求国提出的引渡请求进行审查，认为符合本法第二章第二节和引渡条约的规定的，应当将引渡请求书及其所附文件和材料转交最高人民法院、最高人民检察院。"
     methods := [.literal]
     conclusion := "符合要求的引渡请求书及所附文件材料应同时转交最高人民法院与最高人民检察院。"
     scopeNote := "两个受转交机关均引用宪法既有组织身份。" },
   [supremeCourtOrgId, supremeProcuratorateOrgId]⟩

@[legal_model] def art19RecipientsMapping : LegalModel.EnumerationMapping art19Recipients where
  entries := [
    ("最高人民法院", [supremeCourtOrgId]),
    ("最高人民检察院", [supremeProcuratorateOrgId])]

@[legal_model, legal_organization_use] def art19RecipientsRef :
    OrganizationReferences art19RecipientsMapping :=
  ⟨fun id => some (.organization id)⟩

@[legal_model] def art19ForwardingComplete :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ art19Recipients.reading with
     conclusion := "外交部审查认为合规时，须向最高人民法院和最高人民检察院双方均完成转交。"
     externalFacts := ["外交部审查合规结论、是否已转交最高人民法院、是否已转交最高人民检察院。"] },
   fun mfaFoundCompliant sentToSpc sentToSpp =>
     FactStatus.all [mfaFoundCompliant, sentToSpc, sentToSpp]⟩

theorem art19_forwarding_iff (ok spc spp : FactStatus) :
    art19ForwardingComplete.expected ok spc spp = .established ↔
      ok = .established ∧ spc = .established ∧ spp = .established := by
  simp [art19ForwardingComplete, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第 20 条：正式请求前是否已拘留、公安查找与转交高级人民法院的三分支路由 -/

@[legal_model, legal_non_action] inductive Art20Action where
  | directTransferToHpc
  | notifyMpsLocateThenDetainOrSurveilThenTransfer
  | notifyMfaAndRequestingStateNotFound
  deriving DecidableEq, Repr

@[legal_model] def art20Actions : LegalModel (List Art20Action) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 20 "1"
       "外国提出正式引渡请求前被请求引渡人已经被引渡拘留的，最高人民法院接到引渡请求书及其所附文件和材料后，应当将引渡请求书及其所附文件和材料及时转交有关高级人民法院进行审查。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 20 "2"
         "外国提出正式引渡请求前被请求引渡人未被引渡拘留的，最高人民法院接到引渡请求书及其所附文件和材料后，通知公安部查找被请求引渡人。公安机关查找到被请求引渡人后，应当根据情况对被请求引渡人予以引渡拘留或者引渡监视居住，由公安部通知最高人民法院。最高人民法院接到公安部的通知后，应当及时将引渡请求书及其所附文件和材料转交有关高级人民法院进行审查。",
         .relatedProvision, "第2款未预先拘留时的查找、采取措施与转交。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 20 "3"
         "公安机关经查找后，确认被请求引渡人不在中华人民共和国境内或者查找不到被请求引渡人的，公安部应当及时通知最高人民法院。最高人民法院接到公安部的通知后，应当及时将查找情况通知外交部，由外交部通知请求国。",
         .relatedProvision, "第3款不在境内或查不到时的逐级通报。"⟩]
     methods := [.literal]
     conclusion := "第20条按正式请求前是否已拘留以及查找结果分成三条互斥程序路径。"
     scopeNote := "第2款由公安机关查找到人后采取的引渡拘留仅要求“及时通知”“及时转交”，条文未设固定天数上限。" },
   [.directTransferToHpc, .notifyMpsLocateThenDetainOrSurveilThenTransfer,
    .notifyMfaAndRequestingStateNotFound]⟩

@[legal_model] def art20ActionsMapping : LegalModel.EnumerationMapping art20Actions where
  entries := [
    ("应当将引渡请求书及其所附文件和材料及时转交有关高级人民法院进行审查", [.directTransferToHpc]),
    ("通知公安部查找被请求引渡人", [.notifyMpsLocateThenDetainOrSurveilThenTransfer]),
    ("确认被请求引渡人不在中华人民共和国境内或者查找不到被请求引渡人的", [.notifyMfaAndRequestingStateNotFound])]

/-- 第 20 条路由选择：根据正式请求前是否已被拘留及查找结果决定唯一程序走向；
第 2 款正式请求后查找到人采取的引渡拘留不因经过天数 `_postRequestDetentionDays` 自动触发解除。 -/
@[legal_model] def art20Route :
    LegalModel (FactStatus → FactStatus → Nat → Option Art20Action) :=
  ⟨{ art20Actions.reading with
     conclusion := "预先已拘留直接转高院；未预先拘留且已查找到人则采取拘留或监视居住后转高院；未预先拘留且不在境内或查不到则逐级通知外交部转告请求国。"
     assumptions := ["`_postRequestDetentionDays` 仅检验第20条第2款对正式请求后拘留未设固定日上限的文本边界。"]
     externalFacts := ["正式请求前是否已被引渡拘留、公安机关是否查找到被请求引渡人。"] },
   fun alreadyDetained located _postRequestDetentionDays =>
     match alreadyDetained with
     | .established => some .directTransferToHpc
     | .negated =>
       match located with
       | .established => some .notifyMpsLocateThenDetainOrSurveilThenTransfer
       | .negated => some .notifyMfaAndRequestingStateNotFound
       | .undetermined => none
     | .undetermined => none⟩

theorem art20_routing_iff (det loc : FactStatus) (d : Nat) :
    (art20Route.expected det loc d = some .directTransferToHpc ↔ det = .established) ∧
    (art20Route.expected det loc d = some .notifyMpsLocateThenDetainOrSurveilThenTransfer ↔
      det = .negated ∧ loc = .established) ∧
    (art20Route.expected det loc d = some .notifyMfaAndRequestingStateNotFound ↔
      det = .negated ∧ loc = .negated) := by
  cases det <;> cases loc <;> simp [art20Route]

theorem art20_post_request_detention_no_fixed_day_cap (d1 d2 : Nat) :
    art20Route.expected .negated .established d1 =
      art20Route.expected .negated .established d2 := rfl

/-! ## 第 21 条：最高人民检察院一个月内告知准备追诉意见（精确公历加月） -/

/-- 第 21 条最高人民检察院告知期限计算：自收到引渡请求书及所附文件材料之日起一个公历月内。
使用 `CnLaw.Kernel.TimePeriod.computePeriodEnd`（`PeriodSpec.months 1`），不以 30 日硬编码近似。 -/
@[legal_model] def art21NoticeDeadline :
    LegalModel (Ymd → StartRule → HolidayPolicy → DaySchedule → TimeOutcome Ymd) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 21 "1"
       "最高人民检察院经审查，认为对引渡请求所指的犯罪或者被请求引渡人的其他犯罪，应当由我国司法机关追诉，但尚未提起刑事诉讼的，应当自收到引渡请求书及其所附文件和材料之日起一个月内，将准备提起刑事诉讼的意见分别告知最高人民法院和外交部。"
     methods := [.literal]
     conclusion := "最高人民检察院认为应由我国追诉且尚未提起刑事诉讼的，应自收到引渡请求材料之日起一个公历月内分别告知最高人民法院和外交部。"
     scopeNote := "采用公历自然月计算，月末无对应日时顺延截断至目标月最后一日；是否排除起算日与节假日顺延由外部参数显式传入。"
     externalFacts := ["最高人民检察院收到引渡请求书及所附材料的日期、计期首日口径与节假日规则。"] },
   fun receiptDate startRule holidayPolicy sched =>
     computePeriodEnd receiptDate (.months 1) startRule holidayPolicy sched⟩

@[legal_model] structure Art21NoticeFacts where
  shouldProsecuteInChina : FactStatus
  notYetInstituted : FactStatus
  receiptDate : Ymd
  noticeDate : Ymd
  notifiedSpc : FactStatus
  notifiedMfa : FactStatus

/-- 第 21 条履职合规校验（不含节假日顺延、排除起算日基准）：须按公历一个月内分别告知最高法与外交部。 -/
@[legal_model] def art21DutyComplied : LegalModel (Art21NoticeFacts → FactStatus) :=
  ⟨{ art21NoticeDeadline.reading with
     conclusion := "满足追诉前提时，须在不早于收件日且不晚于公历一个月末日之前同时告知最高人民法院和外交部。"
     externalFacts := ["应否由我国追诉、是否尚未起诉、收件日、告知日及是否分别告知最高法与外交部。"] },
   fun f =>
     let triggered := f.shouldProsecuteInChina.and f.notYetInstituted
     match triggered with
     | .negated => .established
     | .undetermined => .undetermined
     | .established =>
       if !f.receiptDate.valid || !f.noticeDate.valid then .undetermined
       else
         match art21NoticeDeadline.expected f.receiptDate .excludeStartDay .noRollover
             (fun _ => .workday) with
         | .unknown _ => .undetermined
         | .determined deadline =>
           let timely := FactStatus.ofBool (f.receiptDate.le f.noticeDate && f.noticeDate.le deadline)
           FactStatus.all [timely, f.notifiedSpc, f.notifiedMfa]⟩

/-- 精确公历加月边界证明：1 月 31 日起算一个月在平年（2025）截止 2 月 28 日，
在闰年（2024）截止 2 月 29 日，均异于固定 30 日近似（3 月 2 日 / 3 月 1 日）。 -/
theorem art21_calendar_month_leap_and_clamp :
    let noHol : DaySchedule := fun _ => .workday
    art21NoticeDeadline.expected ⟨2025, 1, 31⟩ .excludeStartDay .noRollover noHol =
      .determined ⟨2025, 2, 28⟩ ∧
    art21NoticeDeadline.expected ⟨2024, 1, 31⟩ .excludeStartDay .noRollover noHol =
      .determined ⟨2024, 2, 29⟩ ∧
    art21DutyComplied.expected
      ⟨.established, .established, ⟨2025, 1, 31⟩, ⟨2025, 2, 28⟩, .established, .established⟩ =
      .established ∧
    art21DutyComplied.expected
      ⟨.established, .established, ⟨2025, 1, 31⟩, ⟨2025, 3, 1⟩, .established, .established⟩ =
      .negated ∧
    art21DutyComplied.expected
      ⟨.established, .established, ⟨2024, 1, 31⟩, ⟨2024, 2, 29⟩, .established, .established⟩ =
      .established := by
  decide

theorem art21_duty_complied_iff (f : Art21NoticeFacts) :
    art21DutyComplied.expected f = .established ↔
      (f.shouldProsecuteInChina = .negated ∨ f.notYetInstituted = .negated) ∨
      (f.shouldProsecuteInChina = .established ∧ f.notYetInstituted = .established ∧
       f.receiptDate.valid = true ∧ f.noticeDate.valid = true ∧
       ∃ deadline,
         art21NoticeDeadline.expected f.receiptDate .excludeStartDay .noRollover (fun _ => .workday) =
           .determined deadline ∧
         f.receiptDate.le f.noticeDate = true ∧
         f.noticeDate.le deadline = true ∧
         f.notifiedSpc = .established ∧
         f.notifiedMfa = .established) := by
  cases hs : f.shouldProsecuteInChina <;> cases hn : f.notYetInstituted
  all_goals
    simp only [art21DutyComplied, hs, hn, FactStatus.and]
  any_goals simp
  cases hv1 : f.receiptDate.valid <;> cases hv2 : f.noticeDate.valid
  any_goals simp
  cases hdl : art21NoticeDeadline.expected f.receiptDate .excludeStartDay .noRollover
      (fun _ => .workday) with
  | unknown _ => simp
  | determined deadline =>
    cases hle1 : f.receiptDate.le f.noticeDate <;> cases hle2 : f.noticeDate.le deadline <;>
      simp [hle2, FactStatus.all, FactStatus.and_eq_established_iff, FactStatus.ofBool]

/-! ## 第 22、23、24 条：高院三人合议庭、十日送副本与三十日意见期、高院裁定与财物移交裁定 -/

/-- 第 22 条：高级人民法院审查引渡案件，由审判员三人组成合议庭进行。 -/
@[legal_model] structure Art22PanelFacts where
  isHighPeopleCourt : FactStatus
  judgeCount : Nat
  allMembersAreJudges : FactStatus

@[legal_model] def art22PanelValid : LegalModel (Art22PanelFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 22 "1"
       "高级人民法院根据本法和引渡条约关于引渡条件等有关规定，对请求国的引渡请求进行审查，由审判员三人组成合议庭进行。"
     methods := [.literal]
     conclusion := "审查组织须为高级人民法院且由恰好三名审判员组成合议庭。"
     scopeNote := "审判员人数多于或少于三人、或成员含非审判员均不满足本条组织要件。"
     externalFacts := ["审理法院是否为高级人民法院、合议庭人数及成员是否均为审判员。"] },
   fun f =>
     FactStatus.all
       [f.isHighPeopleCourt, FactStatus.ofBool (decide (f.judgeCount = 3)), f.allMembersAreJudges]⟩

theorem art22_panel_iff (f : Art22PanelFacts) :
    art22PanelValid.expected f = .established ↔
      f.isHighPeopleCourt = .established ∧ f.judgeCount = 3 ∧ f.allMembersAreJudges = .established := by
  by_cases h : f.judgeCount = 3 <;>
    simp [art22PanelValid, h, FactStatus.all, FactStatus.and_eq_established_iff, FactStatus.ofBool]

/-- 第 23 条：听取陈述与律师意见、十日内发送请求书副本、三十日内提出意见。 -/
@[legal_model] structure Art23HearingFacts where
  heardPersonStatement : FactStatus
  heardChineseLawyerOpinion : FactStatus
  daysFromTransferToCopySent : Option Nat
  daysFromCopyReceiptToOpinion : Option Nat

@[legal_model] def art23ProcedureCompliant :
    LegalModel (Art23HearingFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 23 "1"
       "高级人民法院审查引渡案件，应当听取被请求引渡人的陈述及其委托的中国律师的意见。高级人民法院应当在收到最高人民法院转来的引渡请求书之日起十日内将引渡请求书副本发送被请求引渡人。被请求引渡人应当在收到之日起三十日内提出意见。"
     methods := [.literal]
     conclusion := "高院须听取被请求引渡人陈述及其委托的中国律师意见，并在收到转来请求书后十日内发送副本；被请求引渡人应在收到副本后三十日内提出意见。"
     scopeNote := "分项输出高院程序合规状态与被请求引渡人意见是否在三十日内提出，均以不含首日的相对日序核验。"
     externalFacts := ["是否听取陈述与律师意见、发送副本经过日数及提出意见经过日数。"] },
   fun f =>
     let copyTimely := match f.daysFromTransferToCopySent with
       | none => .undetermined
       | some d => FactStatus.ofBool (decide (d ≤ 10))
     let opinionTimely := match f.daysFromCopyReceiptToOpinion with
       | none => .undetermined
       | some d => FactStatus.ofBool (decide (d ≤ 30))
     (FactStatus.all [f.heardPersonStatement, f.heardChineseLawyerOpinion, copyTimely],
      opinionTimely)⟩

theorem art23_deadlines_iff (f : Art23HearingFacts) :
    ((art23ProcedureCompliant.expected f).1 = .established ↔
      f.heardPersonStatement = .established ∧
      f.heardChineseLawyerOpinion = .established ∧
      ∃ d, f.daysFromTransferToCopySent = some d ∧ d ≤ 10) ∧
    ((art23ProcedureCompliant.expected f).2 = .established ↔
      ∃ d, f.daysFromCopyReceiptToOpinion = some d ∧ d ≤ 30) := by
  constructor
  · cases h1 : f.daysFromTransferToCopySent with
    | none =>
      simp [art23ProcedureCompliant, h1, FactStatus.all, FactStatus.and_eq_established_iff]
    | some d =>
      by_cases hd : d ≤ 10 <;>
        simp [art23ProcedureCompliant, h1, hd, FactStatus.all,
          FactStatus.and_eq_established_iff, FactStatus.ofBool]
  · cases h2 : f.daysFromCopyReceiptToOpinion with
    | none => simp [art23ProcedureCompliant, h2]
    | some d =>
      by_cases hd : d ≤ 30 <;> simp [art23ProcedureCompliant, h2, hd, FactStatus.ofBool]

/-- 第 24 条高院裁定类型。 -/
@[legal_model, legal_non_action] inductive HpcRulingKind where
  | eligibleForExtradition
  | nonExtradition
  deriving DecidableEq, Repr

@[legal_model] def hpcRulingKinds : LegalModel (List HpcRulingKind) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 24 "1"
       "高级人民法院经审查后，应当分别作出以下裁定："
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 24 "1.1"
         "（一）认为请求国的引渡请求符合本法和引渡条约规定的，应当作出符合引渡条件的裁定。如果被请求引渡人具有本法第四十二条规定的暂缓引渡情形的，裁定中应当予以说明；",
         .relatedProvision, "符合引渡条件的裁定及暂缓情形说明。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 24 "1.2"
         "（二）认为请求国的引渡请求不符合本法和引渡条约规定的，应当作出不引渡的裁定。",
         .relatedProvision, "不引渡裁定。"⟩]
     methods := [.literal]
     conclusion := "高级人民法院依合规审查结果作出符合引渡条件或不引渡两种裁定。"
     scopeNote := "暂缓情形说明义务与财物移交裁定另见同条复合结构。" },
   [.eligibleForExtradition, .nonExtradition]⟩

@[legal_model] def hpcRulingKindsMapping : LegalModel.EnumerationMapping hpcRulingKinds where
  entries := [
    ("作出符合引渡条件的裁定", [.eligibleForExtradition]),
    ("作出不引渡的裁定", [.nonExtradition])]

@[legal_model] structure Art24RulingFacts where
  meetsLawAndTreaty : FactStatus
  hasArt42DeferralCircumstance : FactStatus
  deferralNotedInRuling : FactStatus
  requestingStateRequestedProperty : FactStatus
  notAffectingDomesticProceedings : FactStatus
  notInfringingDomesticThirdPartyRights : FactStatus

@[legal_model] structure Art24Outcome where
  ruling : Option HpcRulingKind
  deferralNoteRequired : FactStatus
  deferralNoteCompliant : FactStatus
  propertyHandoverRulingPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24Evaluate : LegalModel (Art24RulingFacts → Art24Outcome) :=
  ⟨{ hpcRulingKinds.reading with
     supporting := hpcRulingKinds.reading.supporting ++ [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 24 "2"
         "根据请求国的请求，在不影响中华人民共和国领域内正在进行的其他诉讼，不侵害中华人民共和国领域内任何第三人的合法权益的情况下，可以在作出符合引渡条件的裁定的同时，作出移交与案件有关财物的裁定。",
         .relatedProvision, "第2款财物移交裁定条件。"⟩]
     conclusion := "符合本法及条约时裁定符合引渡条件（具第42条暂缓情形须在裁定中说明），否则裁定不引渡；仅在作出符合引渡条件裁定且满足请求国请求、不影响境内诉讼、不侵害境内第三人合法权益时，可同时作出移交有关财物裁定。"
     scopeNote := "第2款“可以”表示裁量许可，不表示必须移交。"
     externalFacts := ["是否符合本法及条约、是否具第42条暂缓情形及是否说明、是否请求移交财物、是否影响境内诉讼及第三人权益。"] },
   fun f =>
     let ruling := match f.meetsLawAndTreaty with
       | .established => some .eligibleForExtradition
       | .negated => some .nonExtradition
       | .undetermined => none
     let noteReq := f.meetsLawAndTreaty.and f.hasArt42DeferralCircumstance
     let noteOk := match noteReq with
       | .established => f.deferralNotedInRuling
       | .negated => .established
       | .undetermined => .undetermined
     let propOk := FactStatus.all
       [f.meetsLawAndTreaty, f.requestingStateRequestedProperty,
        f.notAffectingDomesticProceedings, f.notInfringingDomesticThirdPartyRights]
     { ruling := ruling
       deferralNoteRequired := noteReq
       deferralNoteCompliant := noteOk
       propertyHandoverRulingPermitted := propOk }⟩

theorem art24_ruling_and_property_iff (f : Art24RulingFacts) :
    ((art24Evaluate.expected f).ruling = some .eligibleForExtradition ↔
      f.meetsLawAndTreaty = .established) ∧
    ((art24Evaluate.expected f).ruling = some .nonExtradition ↔
      f.meetsLawAndTreaty = .negated) ∧
    ((art24Evaluate.expected f).ruling = none ↔
      f.meetsLawAndTreaty = .undetermined) ∧
    ((art24Evaluate.expected f).deferralNoteRequired = .established ↔
      f.meetsLawAndTreaty = .established ∧ f.hasArt42DeferralCircumstance = .established) ∧
    ((art24Evaluate.expected f).deferralNoteCompliant = .established ↔
      (f.meetsLawAndTreaty = .negated ∨ f.hasArt42DeferralCircumstance = .negated) ∨
      (f.meetsLawAndTreaty = .established ∧ f.hasArt42DeferralCircumstance = .established ∧
       f.deferralNotedInRuling = .established)) ∧
    ((art24Evaluate.expected f).propertyHandoverRulingPermitted = .established ↔
      f.meetsLawAndTreaty = .established ∧
      f.requestingStateRequestedProperty = .established ∧
      f.notAffectingDomesticProceedings = .established ∧
      f.notInfringingDomesticThirdPartyRights = .established) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hm : f.meetsLawAndTreaty <;> simp [art24Evaluate, hm]
  · cases hm : f.meetsLawAndTreaty <;> simp [art24Evaluate, hm]
  · cases hm : f.meetsLawAndTreaty <;> simp [art24Evaluate, hm]
  · simp [art24Evaluate, FactStatus.and_eq_established_iff]
  · cases hm : f.meetsLawAndTreaty <;> cases hd : f.hasArt42DeferralCircumstance <;>
      simp [art24Evaluate, hm, hd, FactStatus.and]
  · simp [art24Evaluate, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第 27 条：法院审查中要求三十日内提供补充材料及逾期后果分歧 -/

@[legal_model] structure Art27CourtSupplementFacts where
  inJudicialReview : Bool
  necessary : Bool
  routedThroughMfa : Bool
  daysElapsed : Nat
  supplementProvided : Bool
  deriving DecidableEq, Repr

/-- 第 27 条发起权限：须处于人民法院审查过程中、确有必要且通过外交部提出。 -/
@[legal_model] def art27RequestPermitted (f : Art27CourtSupplementFacts) : Bool :=
  f.inJudicialReview && f.necessary && f.routedThroughMfa

/-- 严格文义读法：第 27 条与第 18 条不同，未规定逾期未补正时案件当然终止或自动不引渡。 -/
@[legal_model] def art27LiteralOverdueAutoTerminates (_f : Art27CourtSupplementFacts) : Bool :=
  false

/-- 体系比照候选读法（待法学复核）：超过 30 日未补正时，参照第 18 条或依第 24 条按现有材料终结/不引渡。 -/
@[legal_model] def art27SystematicOverdueCloses (f : Art27CourtSupplementFacts) : Bool :=
  art27RequestPermitted f && !f.supplementProvided && decide (30 < f.daysElapsed)

@[legal_model] def art27LiteralCandidate : Interpretation.Candidate Art27CourtSupplementFacts where
  id := "extradition.art27.overdue.literal-silent"
  provisionId := "cn_09_006:2000-12-28:27.1"
  methods := [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国引渡法》第27条"
    effectiveDate := some 20001228
    scopeNote := "候选解释：第27条未写明三十日逾期后果与延期权限，不自动触发终止；待法学复核。" }
  status := .unverified
  applies := fun f => art27RequestPermitted f = true
  holds := fun f => art27LiteralOverdueAutoTerminates f = true

@[legal_model] def art27SystematicCandidate : Interpretation.Candidate Art27CourtSupplementFacts where
  id := "extradition.art27.overdue.systematic-close"
  provisionId := "cn_09_006:2000-12-28:27.1"
  methods := [.systematic]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "比照第18条与第24条在三十日逾期后径行终结或按现有材料裁定之候选解释"
    effectiveDate := some 20001228
    scopeNote := "候选解释：逾期未补正时终结补正等待并进入程序处分；第27条原文未明示，待法学复核。" }
  status := .unverified
  applies := fun f => art27RequestPermitted f = true
  holds := fun f => art27SystematicOverdueCloses f = true

@[legal_model] structure Art27ModelBundle where
  requestPermitted : Art27CourtSupplementFacts → Bool
  literalOverdue : Art27CourtSupplementFacts → Bool
  systematicOverdue : Art27CourtSupplementFacts → Bool
  candidates : List (Interpretation.Candidate Art27CourtSupplementFacts)

@[legal_model] def art27CourtSupplementModel : LegalModel Art27ModelBundle :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 27 "1"
       "人民法院在审查过程中，在必要时，可以通过外交部要求请求国在三十日内提供补充材料。"
     supporting := [
       ⟨art18TerminationDuty.reading.source, .relatedProvision,
         "对照第18条明示延期十五日与逾期终止，第27条均未明文规定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "人民法院审查中确有必要时可通过外交部要求三十日内补正；条文未明示能否延长及逾期未补的法定后果，形成两种待复核候选解释分歧。"
     scopeNote := "候选解释均保持 unverified，不越权定性为立法缺陷。"
     externalFacts := ["是否处于法院审查阶段、必要性、是否经外交部转提、已过日数及是否已补正。"] },
   { requestPermitted := art27RequestPermitted
     literalOverdue := art27LiteralOverdueAutoTerminates
     systematicOverdue := art27SystematicOverdueCloses
     candidates := [art27LiteralCandidate, art27SystematicCandidate] }⟩

theorem art27_permission_and_overdue_divergence :
    (∀ f, art27RequestPermitted f = true ↔
      f.inJudicialReview = true ∧ f.necessary = true ∧ f.routedThroughMfa = true) ∧
    art27LiteralCandidate.isCurrent = false ∧
    art27SystematicCandidate.isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun f : Art27CourtSupplementFacts => art27RequestPermitted f = true)
      art27LiteralCandidate.holds
      art27SystematicCandidate.holds := by
  refine ⟨fun f => by simp [art27RequestPermitted, and_assoc], rfl, rfl, ?_⟩
  refine ⟨⟨true, true, true, 31, false⟩, rfl, Or.inr ⟨rfl, ?_⟩⟩
  simp [art27LiteralCandidate, art27LiteralOverdueAutoTerminates]

/-! ## 第 30、32、33、34、35、37 条：紧急引渡拘留、引渡逮捕与监视居住、执行机关、24 小时讯问与律师帮助、撤回解除 -/

@[legal_model, legal_non_action] inductive UrgentDetentionChannel where
  | diplomaticChannel
  | ministryOfPublicSecurity
  deriving DecidableEq, Repr

@[legal_model] def urgentDetentionChannels : LegalModel (List UrgentDetentionChannel) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 30 "2"
       "前款所指的申请应当通过外交途径或者向公安部书面提出，并应当载明："
     methods := [.literal]
     conclusion := "紧急引渡拘留申请须书面提出，途径限于外交途径或直接向公安部提出。"
     scopeNote := "两途径分别对应第3款外交部转送公安部或公安部通知外交部的双向通报义务。" },
   [.diplomaticChannel, .ministryOfPublicSecurity]⟩

@[legal_model] def urgentDetentionChannelsMapping :
    LegalModel.EnumerationMapping urgentDetentionChannels where
  entries := [
    ("通过外交途径", [.diplomaticChannel]),
    ("向公安部", [.ministryOfPublicSecurity])]

@[legal_model] structure Art30UrgentDetentionFacts where
  beforeFormalRequest : FactStatus
  urgentSituation : FactStatus
  writtenApplication : FactStatus
  channel : Option UrgentDetentionChannel
  includesArt11And14Content : FactStatus
  statesHasArt12Item1Docs : FactStatus
  statesFormalRequestForthcoming : FactStatus

/-- 第 30 条紧急引渡拘留受理条件及第 3 款跨部门通报方向：
`(可采取引渡拘留, 外交部转送公安部, 公安部通知外交部)`。 -/
@[legal_model] def art30UrgentDetention :
    LegalModel (Art30UrgentDetentionFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 30 "1"
       "对于外国正式提出引渡请求前，因紧急情况申请对将被请求引渡的人采取羁押措施的，公安机关可以根据外国的申请采取引渡拘留措施。"
     supporting := [
       ⟨urgentDetentionChannels.reading.source, .relatedProvision, "第2款书面途径要求。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 30 "2.1"
         "（一）本法第十一条、第十四条规定的内容；", .relatedProvision, "第2款第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 30 "2.2"
         "（二）已经具有本法第十二条第一项所指材料的说明；", .relatedProvision, "第2款第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 30 "2.3"
         "（三）即将正式提出引渡请求的说明。", .relatedProvision, "第2款第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 30 "3"
         "对于通过外交途径提出申请的，外交部应当及时将该申请转送公安部。对于向公安部提出申请的，公安部应当将申请的有关情况通知外交部。",
         .relatedProvision, "第3款双向转送与通报义务。"⟩]
     methods := [.literal]
     conclusion := "正式请求前紧急情况下，书面申请经外交途径或向公安部提出并载明三项法定内容的，公安机关可采取引渡拘留，并依途径触发外交部转送公安部或公安部通知外交部义务。"
     scopeNote := "第1款“可以”系裁量许可；途径未明时拘留条件及通报方向均保持未决。"
     externalFacts := ["是否尚未正式请求、是否紧急、是否书面、申请途径及三项法定载明内容。"] },
   fun f =>
     let channelOk := match f.channel with
       | some _ => .established
       | none => .undetermined
     let permitted := FactStatus.all
       [f.beforeFormalRequest, f.urgentSituation, f.writtenApplication, channelOk,
        f.includesArt11And14Content, f.statesHasArt12Item1Docs, f.statesFormalRequestForthcoming]
     let mfaForward := match f.channel with
       | some .diplomaticChannel => .established
       | some .ministryOfPublicSecurity => .negated
       | none => .undetermined
     let mpsNotify := match f.channel with
       | some .ministryOfPublicSecurity => .established
       | some .diplomaticChannel => .negated
       | none => .undetermined
     (permitted, mfaForward, mpsNotify)⟩

theorem art30_urgent_detention_iff (f : Art30UrgentDetentionFacts)
    (ch : UrgentDetentionChannel) (hch : f.channel = some ch) :
    ((art30UrgentDetention.expected f).1 = .established ↔
      f.beforeFormalRequest = .established ∧ f.urgentSituation = .established ∧
      f.writtenApplication = .established ∧ f.includesArt11And14Content = .established ∧
      f.statesHasArt12Item1Docs = .established ∧ f.statesFormalRequestForthcoming = .established) ∧
    ((art30UrgentDetention.expected f).2.1 = .established ↔ ch = .diplomaticChannel) ∧
    ((art30UrgentDetention.expected f).2.2 = .established ↔ ch = .ministryOfPublicSecurity) := by
  cases ch <;>
    simp [art30UrgentDetention, hch, FactStatus.all, FactStatus.and_eq_established_iff]

theorem art30_missing_channel_undetermined (f : Art30UrgentDetentionFacts) (hch : f.channel = none) :
    (art30UrgentDetention.expected f).1 ≠ .established ∧
    (art30UrgentDetention.expected f).2.1 = .undetermined ∧
    (art30UrgentDetention.expected f).2.2 = .undetermined := by
  refine ⟨?_, by simp [art30UrgentDetention, hch], by simp [art30UrgentDetention, hch]⟩
  simp [art30UrgentDetention, hch, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第 32、35 条：高院收件后引渡逮捕与引渡监视居住的穷尽分流及第 35 条人道主义替代。 -/
@[legal_model, legal_non_action] inductive Art32Decision where
  | extraditionArrest
  | extraditionResidentialSurveillance
  deriving DecidableEq, Repr

@[legal_model] def art32Decisions : LegalModel (List Art32Decision) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 32 "1"
       "高级人民法院收到引渡请求书及其所附文件和材料后，对于不采取引渡逮捕措施可能影响引渡正常进行的，应当及时作出引渡逮捕的决定。对被请求引渡人不采取引渡逮捕措施的，应当及时作出引渡监视居住的决定。"
     methods := [.literal]
     conclusion := "高院收到引渡请求材料后，对被请求引渡人须在引渡逮捕与引渡监视居住之间作出穷尽决定。"
     scopeNote := "第35条另对患严重疾病、怀孕或哺乳自己婴儿的妇女设置可改用监视居住的人道主义例外。" },
   [.extraditionArrest, .extraditionResidentialSurveillance]⟩

@[legal_model] def art32DecisionsMapping : LegalModel.EnumerationMapping art32Decisions where
  entries := [
    ("作出引渡逮捕的决定", [.extraditionArrest]),
    ("作出引渡监视居住的决定", [.extraditionResidentialSurveillance])]

@[legal_model] def art32MeasureDecision :
    LegalModel (FactStatus → FactStatus → Option Art32Decision) :=
  ⟨{ art32Decisions.reading with
     conclusion := "高院已收件时，不逮捕可能影响引渡正常进行的决定引渡逮捕，否则决定引渡监视居住。"
     externalFacts := ["高院是否已收到请求书及所附材料、不逮捕是否可能影响引渡正常进行。"] },
   fun hpcReceived nonArrestRisksExtradition =>
     match hpcReceived with
     | .established =>
       match nonArrestRisksExtradition with
       | .established => some .extraditionArrest
       | .negated => some .extraditionResidentialSurveillance
       | .undetermined => none
     | _ => none⟩

theorem art32_exhaustive_partition (risk : FactStatus) :
    (art32MeasureDecision.expected .established risk = some .extraditionArrest ↔
      risk = .established) ∧
    (art32MeasureDecision.expected .established risk = some .extraditionResidentialSurveillance ↔
      risk = .negated) ∧
    (art32MeasureDecision.expected .established risk = none ↔ risk = .undetermined) := by
  cases risk <;> decide

theorem art32_measure_decision_complete_iff (hpcReceived risk : FactStatus) :
    (art32MeasureDecision.expected hpcReceived risk = some .extraditionArrest ↔
      hpcReceived = .established ∧ risk = .established) ∧
    (art32MeasureDecision.expected hpcReceived risk = some .extraditionResidentialSurveillance ↔
      hpcReceived = .established ∧ risk = .negated) ∧
    (art32MeasureDecision.expected hpcReceived risk = none ↔
      hpcReceived ≠ .established ∨ risk = .undetermined) := by
  cases hpcReceived <;> cases risk <;> decide

/-- 第 35 条人道主义替代条件：对应当引渡逮捕的人，患严重疾病、正在怀孕或哺乳自己婴儿的妇女可改采引渡监视居住。 -/
@[legal_model] structure Art35HumanitarianFacts where
  subjectToMandatoryArrest : FactStatus
  seriousIllness : FactStatus
  pregnant : FactStatus
  nursingOwnInfant : FactStatus

@[legal_model] def art35SurveillanceOverridePermitted :
    LegalModel (Art35HumanitarianFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 35 "1"
       "对于应当引渡逮捕的被请求引渡人，如果患有严重疾病，或者是正在怀孕、哺乳自己婴儿的妇女，可以采取引渡监视居住措施。"
     methods := [.literal]
     conclusion := "原属应当引渡逮捕对象的，若具备严重疾病、怀孕或哺乳自己婴儿三项人道情形之一，可以采取引渡监视居住替代。"
     scopeNote := "“可以”表示裁量许可，不自动消除第32条的逮捕前提。"
     externalFacts := ["是否属应当引渡逮捕对象，以及是否患严重疾病、正在怀孕或哺乳自己婴儿。"] },
   fun f =>
     f.subjectToMandatoryArrest.and (f.seriousIllness.or (f.pregnant.or f.nursingOwnInfant))⟩

theorem art35_humanitarian_override_iff (f : Art35HumanitarianFacts) :
    art35SurveillanceOverridePermitted.expected f = .established ↔
      f.subjectToMandatoryArrest = .established ∧
      (f.seriousIllness = .established ∨ f.pregnant = .established ∨ f.nursingOwnInfant = .established) := by
  simp [art35SurveillanceOverridePermitted, FactStatus.and_eq_established_iff,
    or_eq_established_iff]

/-- 第 33 条：引渡拘留、引渡逮捕、引渡监视居住由公安机关执行。 -/
@[legal_model, legal_non_action] inductive MeasureExecutor where
  | publicSecurityOrgan
  deriving DecidableEq, Repr

@[legal_model] def art33Executors : LegalModel (List MeasureExecutor) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 33 "1"
       "引渡拘留、引渡逮捕、引渡监视居住由公安机关执行。"
     methods := [.literal]
     conclusion := "全部三类引渡强制措施的唯一法定执行机关均为公安机关。"
     scopeNote := "输入为 none 表示非公安机关或执行主体未核定，不享有第33条执行权限。" },
   [.publicSecurityOrgan]⟩

@[legal_model] def art33ExecutorsMapping : LegalModel.EnumerationMapping art33Executors where
  entries := [("公安机关", [.publicSecurityOrgan])]

@[legal_model, legal_organization_use] def art33ExecutorsOrgRef :
    OrganizationReferences art33ExecutorsMapping :=
  ⟨fun | .publicSecurityOrgan => some (.organizationType publicSecurityType)⟩

@[legal_model] def art33ExecutionLawful : LegalModel (Option MeasureExecutor → FactStatus) :=
  ⟨{ art33Executors.reading with
     conclusion := "仅由公安机关执行三类引渡强制措施符合第33条主体要求；非公安机关输入返回否定。" },
   fun exec =>
     match exec with
     | some e => FactStatus.ofBool (art33Executors.expected.contains e)
     | none => .negated⟩

theorem art33_executor_iff (e : Option MeasureExecutor) :
    art33ExecutionLawful.expected e = .established ↔ e = some .publicSecurityOrgan := by
  cases e with
  | none => decide
  | some x => cases x; decide

/-- 第 34 条：采取强制措施后二十四小时内讯问（调用 `CnLaw.TimePeriod.addHours` 精确到分钟），
以及自采取之日起聘请中国律师权与公安机关执行时告知义务。 -/
@[legal_model] structure Art34SafeguardFacts where
  measureTakenDay : Ymd
  measureTakenMinute : Nat
  interrogationDay : Ymd
  interrogationMinute : Nat
  retainedChineseLawyer : FactStatus
  publicSecurityAdvisedRight : FactStatus

/-- 比较 `(d1, m1) ≤ (d2, m2)`（精确日期序与当日分钟序）。 -/
@[legal_auxiliary "精确日期与分钟时间戳的序比较"]
private def timestampLe (d1 : Ymd) (m1 : Nat) (d2 : Ymd) (m2 : Nat) : Bool :=
  d1.lt d2 || (d1 == d2 && decide (m1 ≤ m2))

@[legal_model] def art34Safeguards :
    LegalModel (Art34SafeguardFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 34 "1"
       "采取引渡强制措施的机关应当在采取引渡强制措施后二十四小时内对被采取引渡强制措施的人进行讯问。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 34 "2"
         "被采取引渡强制措施的人自被采取引渡强制措施之日起，可以聘请中国律师为其提供法律帮助。公安机关在执行引渡强制措施时，应当告知被采取引渡强制措施的人享有上述权利。",
         .relatedProvision, "第2款聘请中国律师权与公安机关告知义务。"⟩]
     methods := [.literal]
     conclusion := "采取引渡强制措施后须在精确二十四小时内讯问；公安机关执行时须告知被采取措施人自当日起有权聘请中国律师提供法律帮助。"
     scopeNote := "二十四小时采用 TimePeriod.addHours 精确到分钟核验，跨越平闰月末与年末自动进位。"
     externalFacts := ["采取措施与讯问的精确日期及分钟、公安机关执行时是否履行告知义务。"] },
   fun f =>
     let interrogationTimely :=
       if !f.interrogationDay.valid || 1440 ≤ f.interrogationMinute then .undetermined
       else
         match addHours f.measureTakenDay f.measureTakenMinute 24 with
         | .unknown _ => .undetermined
         | .determined (endDay, endMin) =>
           FactStatus.ofBool
             (timestampLe f.measureTakenDay f.measureTakenMinute f.interrogationDay f.interrogationMinute &&
              timestampLe f.interrogationDay f.interrogationMinute endDay endMin)
     (interrogationTimely, f.publicSecurityAdvisedRight)⟩

theorem art34_24hour_exact_boundary :
    let onLimit : Art34SafeguardFacts :=
      ⟨⟨2024, 2, 28⟩, 600, ⟨2024, 2, 29⟩, 600, .established, .established⟩
    let oneMinLate : Art34SafeguardFacts :=
      ⟨⟨2024, 2, 28⟩, 600, ⟨2024, 2, 29⟩, 601, .established, .established⟩
    let nonLeapOnLimit : Art34SafeguardFacts :=
      ⟨⟨2025, 2, 28⟩, 600, ⟨2025, 3, 1⟩, 600, .established, .established⟩
    art34Safeguards.expected onLimit = (.established, .established) ∧
    art34Safeguards.expected oneMinLate = (.negated, .established) ∧
    art34Safeguards.expected nonLeapOnLimit = (.established, .established) := by
  decide

theorem art34_safeguards_complete_iff (f : Art34SafeguardFacts) :
    (art34Safeguards.expected f).2 = f.publicSecurityAdvisedRight ∧
    ((art34Safeguards.expected f).1 = .established ↔
      f.interrogationDay.valid = true ∧
      f.interrogationMinute < 1440 ∧
      ∃ endDay endMin,
        addHours f.measureTakenDay f.measureTakenMinute 24 = .determined (endDay, endMin) ∧
        timestampLe f.measureTakenDay f.measureTakenMinute f.interrogationDay f.interrogationMinute = true ∧
        timestampLe f.interrogationDay f.interrogationMinute endDay endMin = true) := by
  refine ⟨rfl, ?_⟩
  cases hv : f.interrogationDay.valid with
  | false => simp [art34Safeguards, hv]
  | true =>
    by_cases hmin : 1440 ≤ f.interrogationMinute
    · have hlt : ¬ f.interrogationMinute < 1440 := by omega
      simp [art34Safeguards, hv, hmin, hlt]
    · have hlt : f.interrogationMinute < 1440 := by omega
      simp only [art34Safeguards, hv, hmin, hlt, Bool.not_true, Bool.false_or, true_and]
      cases hadd : addHours f.measureTakenDay f.measureTakenMinute 24 with
      | unknown _ => simp
      | determined p =>
        rcases p with ⟨endDay, endMin⟩
        cases h1 : timestampLe f.measureTakenDay f.measureTakenMinute
            f.interrogationDay f.interrogationMinute <;>
          cases h2 : timestampLe f.interrogationDay f.interrogationMinute endDay endMin
        all_goals simp [h2, FactStatus.ofBool]
        exact ⟨endDay, endMin, ⟨rfl, rfl⟩, h2⟩

/-- 第 37 条：外国撤销、放弃引渡请求的，应当立即解除对被请求引渡人采取的引渡强制措施。 -/
@[legal_model] def art37ImmediateRelease :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 37 "1"
       "外国撤销、放弃引渡请求的，应当立即解除对被请求引渡人采取的引渡强制措施。"
     methods := [.literal]
     conclusion := "外国撤销或放弃引渡请求任一成立时，即触发立即解除引渡强制措施的强制义务。"
     scopeNote := "仅针对外国撤销或放弃情形；第18条外交部单方终止案件的衔接问题见 art18ReleaseGapModel。"
     externalFacts := ["请求国是否撤销引渡请求、请求国是否放弃引渡请求。"] },
   fun withdrawn abandoned => withdrawn.or abandoned⟩

theorem art37_immediate_release_iff (w a : FactStatus) :
    art37ImmediateRelease.expected w a = .established ↔
      w = .established ∨ a = .established :=
  or_eq_established_iff w a

-- 回归检验：核验组织身份引用与关键边界。
example :
    spcReviewOrganRef.referent supremeCourtOrgId = some (.organization supremeCourtIdentity.expected) ∧
    art19RecipientsRef.referent supremeCourtOrgId = some (.organization supremeCourtIdentity.expected) ∧
    art19RecipientsRef.referent supremeProcuratorateOrgId =
      some (.organization supremeProcuratorateIdentity.expected) :=
  ⟨rfl, rfl, rfl⟩

/-! ## 三态否定与完整刻画补充定理 -/

theorem art16_review_stages_negated_iff (f : ReviewStageFacts) :
    reviewStagesComplete.expected f = .negated ↔
      f.mfaReviewedFormalCompliance = .negated ∨
      f.hpcDesignatedBySpc = .negated ∨
      f.hpcRuledOnConditions = .negated ∨
      f.reviewingApexOrgan ≠ supremeCourtOrgId ∨
      f.spcReviewedRuling = .negated := by
  simp [reviewStagesComplete, spcReviewOrgan, FactStatus.all, FactStatus.and_eq_negated_iff,
    FactStatus.ofBool_eq_negated_iff]

theorem art17_concurrent_requests_negated_iff (f : ConcurrentRequestsFacts) :
    ((concurrentPriorityAssessed.expected f).1 = .negated ↔
      f.requestingStateCount < 2 ∨ f.sameTargetPerson = .negated) ∧
    ((concurrentPriorityAssessed.expected f).2 = .negated ↔
      f.requestingStateCount < 2 ∨
      f.sameTargetPerson = .negated ∨
      ∃ k : PriorityFactor, f.consideredFactor k = .negated) := by
  constructor
  · simp [concurrentPriorityAssessed, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool_eq_negated_iff, Nat.not_le]
  · simp only [concurrentPriorityAssessed, priorityFactors, List.map, FactStatus.all,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not,
      Nat.not_le, reduceCtorEq, or_false]
    constructor
    · rintro ((h | h) | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨.receiptOrder, h⟩)
      · exact Or.inr (Or.inr ⟨.treatyRelationship, h⟩)
    · rintro (h | h | ⟨k, hk⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · cases k <;> simp [hk]

theorem art18_termination_duty_negated_iff (f : SupplementationFacts)
    (hvalid : ¬ (f.requestedExtension = .negated ∧ f.extensionGranted = .established)) :
    ((art18TerminationDuty.expected f).includeStartDay = .negated ↔
      f.nonCompliantWithSec2OrTreaty = .negated ∨
      ∃ d, f.elapsedDaysWithoutSupplement = some d ∧
        ((f.requestedExtension = .established ∧ f.extensionGranted = .established ∧ d ≤ 44) ∨
         ((f.requestedExtension = .negated ∨ f.extensionGranted = .negated) ∧ d ≤ 29) ∨
         (f.requestedExtension.and f.extensionGranted = .undetermined ∧ d ≤ 29))) ∧
    ((art18TerminationDuty.expected f).excludeStartDay = .negated ↔
      f.nonCompliantWithSec2OrTreaty = .negated ∨
      ∃ d, f.elapsedDaysWithoutSupplement = some d ∧
        ((f.requestedExtension = .established ∧ f.extensionGranted = .established ∧ d ≤ 45) ∨
         ((f.requestedExtension = .negated ∨ f.extensionGranted = .negated) ∧ d ≤ 30) ∨
         (f.requestedExtension.and f.extensionGranted = .undetermined ∧ d ≤ 30))) := by
  have aux : ∀ (k30 k45 : Nat), k30 ≤ k45 →
      ((if f.requestedExtension = .negated ∧ f.extensionGranted = .established then
          FactStatus.undetermined
        else
          let limitStatus :=
            match f.elapsedDaysWithoutSupplement with
            | none => .undetermined
            | some d =>
              let over30 := FactStatus.ofBool (decide (k30 < d))
              let over45 := FactStatus.ofBool (decide (k45 < d))
              match f.requestedExtension.and f.extensionGranted with
              | .established => over45
              | .negated => over30
              | .undetermined => if over30 = over45 then over30 else .undetermined
          f.nonCompliantWithSec2OrTreaty.and limitStatus) = .negated ↔
        f.nonCompliantWithSec2OrTreaty = .negated ∨
        ∃ d, f.elapsedDaysWithoutSupplement = some d ∧
          ((f.requestedExtension = .established ∧ f.extensionGranted = .established ∧ d ≤ k45) ∨
           ((f.requestedExtension = .negated ∨ f.extensionGranted = .negated) ∧ d ≤ k30) ∨
           (f.requestedExtension.and f.extensionGranted = .undetermined ∧ d ≤ k30))) := by
    intro k30 k45 hk
    simp only [hvalid, ↓reduceIte, FactStatus.and_eq_negated_iff]
    apply or_congr_right
    cases hdays : f.elapsedDaysWithoutSupplement with
    | none => simp
    | some d =>
      simp only [Option.some.injEq, exists_eq_left']
      cases hreq : f.requestedExtension <;> cases hgrant : f.extensionGranted
      · simp [FactStatus.and_established, FactStatus.ofBool_eq_negated_iff, Nat.not_lt]
      · simp [FactStatus.and_negated, FactStatus.ofBool_eq_negated_iff, Nat.not_lt]
      · have hund : FactStatus.and .established .undetermined = .undetermined := rfl
        simp only [hund, reduceCtorEq, false_and, or_self, false_or, true_and]
        split
        · simp [FactStatus.ofBool_eq_negated_iff, Nat.not_lt]
        · rename_i hcmp
          have hne : ¬ d ≤ k30 := by
            intro hle
            apply hcmp
            have h1 : decide (k30 < d) = false := decide_eq_false (by omega)
            have h2 : decide (k45 < d) = false := decide_eq_false (by omega)
            simp [h1, h2]
          simp [hne]
      · exfalso; exact hvalid ⟨hreq, hgrant⟩
      · simp [FactStatus.negated_and, FactStatus.ofBool_eq_negated_iff, Nat.not_lt]
      · simp [FactStatus.negated_and, FactStatus.ofBool_eq_negated_iff, Nat.not_lt]
      · have hund : FactStatus.and .undetermined .established = .undetermined := rfl
        simp only [hund, reduceCtorEq, false_and, or_self, false_or, true_and]
        split
        · simp [FactStatus.ofBool_eq_negated_iff, Nat.not_lt]
        · rename_i hcmp
          have hne : ¬ d ≤ k30 := by
            intro hle
            apply hcmp
            have h1 : decide (k30 < d) = false := decide_eq_false (by omega)
            have h2 : decide (k45 < d) = false := decide_eq_false (by omega)
            simp [h1, h2]
          simp [hne]
      · simp [FactStatus.and_negated, FactStatus.ofBool_eq_negated_iff, Nat.not_lt]
      · have hund : FactStatus.and .undetermined .undetermined = .undetermined := rfl
        simp only [hund, reduceCtorEq, false_and, or_self, false_or, true_and]
        split
        · simp [FactStatus.ofBool_eq_negated_iff, Nat.not_lt]
        · rename_i hcmp
          have hne : ¬ d ≤ k30 := by
            intro hle
            apply hcmp
            have h1 : decide (k30 < d) = false := decide_eq_false (by omega)
            have h2 : decide (k45 < d) = false := decide_eq_false (by omega)
            simp [h1, h2]
          simp [hne]
  exact ⟨aux 29 44 (by omega), aux 30 45 (by omega)⟩

theorem art19_forwarding_negated_iff (ok spc spp : FactStatus) :
    art19ForwardingComplete.expected ok spc spp = .negated ↔
      ok = .negated ∨ spc = .negated ∨ spp = .negated := by
  simp [art19ForwardingComplete, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art20_routing_none_iff (det loc : FactStatus) (d : Nat) :
    art20Route.expected det loc d = none ↔
      det = .undetermined ∨ (det = .negated ∧ loc = .undetermined) := by
  cases det <;> cases loc <;> simp [art20Route]

theorem art21_duty_complied_negated_iff (f : Art21NoticeFacts) :
    art21DutyComplied.expected f = .negated ↔
      f.shouldProsecuteInChina = .established ∧
      f.notYetInstituted = .established ∧
      f.receiptDate.valid = true ∧
      f.noticeDate.valid = true ∧
      ∃ deadline,
        art21NoticeDeadline.expected f.receiptDate .excludeStartDay .noRollover
            (fun _ => .workday) = .determined deadline ∧
        (f.receiptDate.le f.noticeDate = false ∨
         f.noticeDate.le deadline = false ∨
         f.notifiedSpc = .negated ∨
         f.notifiedMfa = .negated) := by
  cases hs : f.shouldProsecuteInChina with
  | negated => simp [art21DutyComplied, hs, FactStatus.and]
  | undetermined =>
    cases hn : f.notYetInstituted <;> simp [art21DutyComplied, hs, hn, FactStatus.and]
  | established =>
    cases hn : f.notYetInstituted with
    | negated => simp [art21DutyComplied, hs, hn, FactStatus.and]
    | undetermined => simp [art21DutyComplied, hs, hn, FactStatus.and]
    | established =>
      cases hr : f.receiptDate.valid with
      | false => simp [art21DutyComplied, hs, hn, hr, FactStatus.and]
      | true =>
        cases hnv : f.noticeDate.valid with
        | false => simp [art21DutyComplied, hs, hn, hr, hnv, FactStatus.and]
        | true =>
          simp only [art21DutyComplied, hs, hn, hr, hnv, FactStatus.and, Bool.not_true,
            Bool.false_or, true_and]
          cases hdl : art21NoticeDeadline.expected f.receiptDate .excludeStartDay .noRollover
              (fun _ => .workday) with
          | unknown _ => simp
          | determined deadline =>
            cases h1 : f.receiptDate.le f.noticeDate <;> cases h2 : f.noticeDate.le deadline <;>
              simp [h2, FactStatus.all, FactStatus.and_eq_negated_iff, FactStatus.ofBool]

theorem art22_panel_negated_iff (f : Art22PanelFacts) :
    art22PanelValid.expected f = .negated ↔
      f.isHighPeopleCourt = .negated ∨
      f.judgeCount ≠ 3 ∨
      f.allMembersAreJudges = .negated := by
  simp [art22PanelValid, FactStatus.all, FactStatus.and_eq_negated_iff,
    FactStatus.ofBool_eq_negated_iff]

theorem art23_deadlines_negated_iff (f : Art23HearingFacts) :
    ((art23ProcedureCompliant.expected f).1 = .negated ↔
      f.heardPersonStatement = .negated ∨
      f.heardChineseLawyerOpinion = .negated ∨
      ∃ d, f.daysFromTransferToCopySent = some d ∧ 10 < d) ∧
    ((art23ProcedureCompliant.expected f).2 = .negated ↔
      ∃ d, f.daysFromCopyReceiptToOpinion = some d ∧ 30 < d) := by
  rcases f with ⟨heardP, heardL, copyDays, opDays⟩
  constructor
  · cases copyDays <;>
      simp [art23ProcedureCompliant, FactStatus.all, FactStatus.and_eq_negated_iff,
        FactStatus.ofBool_eq_negated_iff, Nat.not_le]
  · cases opDays <;>
      simp [art23ProcedureCompliant, FactStatus.ofBool_eq_negated_iff, Nat.not_le]

theorem art24_ruling_and_property_negated_iff (f : Art24RulingFacts) :
    ((art24Evaluate.expected f).deferralNoteRequired = .negated ↔
      f.meetsLawAndTreaty = .negated ∨ f.hasArt42DeferralCircumstance = .negated) ∧
    ((art24Evaluate.expected f).deferralNoteCompliant = .negated ↔
      f.meetsLawAndTreaty = .established ∧
      f.hasArt42DeferralCircumstance = .established ∧
      f.deferralNotedInRuling = .negated) ∧
    ((art24Evaluate.expected f).propertyHandoverRulingPermitted = .negated ↔
      f.meetsLawAndTreaty = .negated ∨
      f.requestingStateRequestedProperty = .negated ∨
      f.notAffectingDomesticProceedings = .negated ∨
      f.notInfringingDomesticThirdPartyRights = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [art24Evaluate, FactStatus.and_eq_negated_iff]
  · rcases f with ⟨meets, has42, noted, reqP, noProc, noThird⟩
    cases meets <;> cases has42 <;> simp [art24Evaluate, FactStatus.and]
  · simp [art24Evaluate, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art30_urgent_detention_negated_iff (f : Art30UrgentDetentionFacts) :
    ((art30UrgentDetention.expected f).1 = .negated ↔
      f.beforeFormalRequest = .negated ∨
      f.urgentSituation = .negated ∨
      f.writtenApplication = .negated ∨
      f.includesArt11And14Content = .negated ∨
      f.statesHasArt12Item1Docs = .negated ∨
      f.statesFormalRequestForthcoming = .negated) ∧
    ((art30UrgentDetention.expected f).2.1 = .negated ↔
      f.channel = some .ministryOfPublicSecurity) ∧
    ((art30UrgentDetention.expected f).2.2 = .negated ↔
      f.channel = some .diplomaticChannel) := by
  rcases f with ⟨bef, urg, writ, ch, inc, st12, stf⟩
  cases ch with
  | none =>
    simp [art30UrgentDetention, FactStatus.all, FactStatus.and_eq_negated_iff]
  | some c =>
    cases c <;>
      simp [art30UrgentDetention, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art35_humanitarian_override_negated_iff (f : Art35HumanitarianFacts) :
    art35SurveillanceOverridePermitted.expected f = .negated ↔
      f.subjectToMandatoryArrest = .negated ∨
      (f.seriousIllness = .negated ∧ f.pregnant = .negated ∧ f.nursingOwnInfant = .negated) := by
  simp [art35SurveillanceOverridePermitted, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff]

theorem art33_executor_negated_iff (e : Option MeasureExecutor) :
    art33ExecutionLawful.expected e = .negated ↔ e = none := by
  cases e with
  | none => decide
  | some m => cases m; decide

theorem art34_safeguards_negated_iff (f : Art34SafeguardFacts) :
    (art34Safeguards.expected f).1 = .negated ↔
      f.interrogationDay.valid = true ∧
      f.interrogationMinute < 1440 ∧
      ∃ endDay endMin,
        addHours f.measureTakenDay f.measureTakenMinute 24 = .determined (endDay, endMin) ∧
        (timestampLe f.measureTakenDay f.measureTakenMinute f.interrogationDay f.interrogationMinute = false ∨
         timestampLe f.interrogationDay f.interrogationMinute endDay endMin = false) := by
  cases hv : f.interrogationDay.valid with
  | false => simp [art34Safeguards, hv]
  | true =>
    by_cases hmin : 1440 ≤ f.interrogationMinute
    · have hlt : ¬ f.interrogationMinute < 1440 := by omega
      simp [art34Safeguards, hv, hmin, hlt]
    · have hlt : f.interrogationMinute < 1440 := by omega
      simp only [art34Safeguards, hv, hmin, hlt, Bool.not_true, Bool.false_or, true_and]
      cases hadd : addHours f.measureTakenDay f.measureTakenMinute 24 with
      | unknown _ => simp
      | determined p =>
        rcases p with ⟨endDay, endMin⟩
        cases h1 : timestampLe f.measureTakenDay f.measureTakenMinute
            f.interrogationDay f.interrogationMinute <;>
          cases h2 : timestampLe f.interrogationDay f.interrogationMinute endDay endMin
        all_goals simp [h2, FactStatus.ofBool]
        exact ⟨endDay, endMin, ⟨rfl, rfl⟩, h2⟩

theorem art37_immediate_release_negated_iff (w a : FactStatus) :
    art37ImmediateRelease.expected w a = .negated ↔
      w = .negated ∧ a = .negated :=
  FactStatus.or_eq_negated_iff w a

end CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.ExtraditionReviewAndCustody
