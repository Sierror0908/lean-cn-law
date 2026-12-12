import Init

/-!
# CnLaw.Semantics.ReputationNewsDefense — 《民法典》第 1025、1026 条新闻报道与舆论监督名誉权免责抗辩及合理核实义务六项因素语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）人格权编
第一千零二十五条、第一千零二十六条（语料 `corpus/civil_code_personality.md` 第 137–157 行），
对为公共利益实施新闻报道、舆论监督等行为影响他人名誉的不承担民事责任抗辩、三项法定除外情形以及
合理核实义务六项考量因素进行 Lean 4 正面核验。语料汉字条号在本模块注释中以阿拉伯数字第 1025 条、
第 1026 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；受害人主张的损害赔偿数额以 `Option Nat`
承载（`none` 表示未提出具体数额请求，不静默归零）。

1. **公共利益新闻报道、舆论监督免责前提**（第 1025 条）：“行为人为公共利益实施新闻报道、舆论监督等行为，影响他人名誉的，不承担民事责任，但是有下列情形之一的除外：”
   免责抗辩以行为系为公共利益、属于新闻报道或舆论监督等行为且影响他人名誉三项前提齐备为基础；
   非为公共利益或者不属于新闻报道、舆论监督等行为的，不适用本条免责抗辩
   （`art1025_public_interest_required`、`art1025_news_or_supervision_required`）。

2. **三项法定除外情形与计数守恒**（第 1025 条）：
   （一）“捏造、歪曲事实”；（二）“对他人提供的严重失实内容未尽到合理核实义务”；（三）“使用侮辱性言辞等贬损他人名誉”。
   经证明三项除外情形编号覆盖 1 至 3 且彼此互斥（`art1025_three_exceptions_conserved`、`art1025_exception_item_injective`）；
   任意案件中已触发项数与未触发项数之和恒等于 3（`art1025_exception_partition_conserved`）。三项情形中任意一项成立，
   即排除免责抗辩；第二项仅在涉及他人提供的严重失实内容且未尽合理核实义务时触发，已尽合理核实义务时不触发
   （`art1025_item1_fabrication_strips_immunity`、`art1025_item2_unverified_untrue_strips_immunity`、
   `art1025_item3_insult_strips_immunity`、`art1025_immunity_iff`）。

3. **合理核实义务六项考量因素与计数守恒**（第 1026 条）：“认定行为人是否尽到前条第二项规定的合理核实义务，应当考虑下列因素：”
   （一）“内容来源的可信度”；（二）“对明显可能引发争议的内容是否进行了必要的调查”；（三）“内容的时限性”；
   （四）“内容与公序良俗的关联性”；（五）“受害人名誉受贬损的可能性”；（六）“核实能力和核实成本”。
   经证明六项考量因素编号覆盖 1 至 6 且彼此互斥（`art1026_six_factors_conserved`、`art1026_factor_item_injective`）；
   任意审查组合下已考量项数与未考量项数之和恒等于 6，全部六项均已考量当且仅当已考量项数等于 6
   （`art1026_factor_partition_conserved`、`art1026_all_factors_iff_count_six`）。

4. **损害赔偿敞口与未主张数额分支**（第 1025 条）：免责抗辩成立时，不承担民事责任，赔偿数额敞口恒为 `none`；
   免责抗辩不成立时，原样保留受害人主张的赔偿数额上限，未主张具体数额（`none`）时保持 `none` 而不静默归零
   （`art1025_unspecified_damages_preserved_none`、`art1025_immune_bars_damages_exposure`）。

5. **具体算例**（第 1025 条、第 1026 条）：
   - 免责抗辩与三项除外算例（主张 100,000 元即 10,000,000 分）：为公共利益发布舆论监督报道、引用他人严重失实内容但已尽合理核实义务的，
     免责成立且赔偿敞口为 `none`；同一报道若存在捏造歪曲事实、未尽合理核实义务或者使用侮辱性言辞三项情形之一的，免责立即丧失并保留
     10,000,000 分赔偿主张上限；非为公共利益发布时免责亦不成立（`art1025_art1026_immunity_and_exceptions_concrete`）。
   - 六项考量因素算例：核验六项因素全部考量（6 项已考量、0 项未考量）与遗漏核实能力和核实成本（5 项已考量、1 项未考量）的两态对照
     （`art1026_six_factors_concrete`）。

建模边界：本模块不建模“公共利益”的实体边界、“严重失实”的事实认定、“侮辱性言辞”的语义评价，亦不建模第 1026 条六项考量因素
在个案中的综合权衡与举证责任分配，不建模文学艺术作品名誉侵权（第 1027 条）、媒体更正删除义务（第 1028 条）及信用评价异议
（第 1029 条）——上述裁量事实由审理者认定。与既有 `PortraitLicence.lean`（第 1022–1023 条肖像许可使用合同解除与声音参照保护）
及 `PersonalNotice.lean`（机构收悉通知与个人知情机会核验）条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.ReputationNewsDefense

/-! ## 一、第 1025 条三项法定除外情形与第 1026 条六项考量因素枚举 -/

/-- 第 1025 条：排除免责抗辩的三项法定除外情形——
（一）“捏造、歪曲事实”；（二）“对他人提供的严重失实内容未尽到合理核实义务”；（三）“使用侮辱性言辞等贬损他人名誉”。 -/
inductive DisqualifyingException where
  | fabricatedOrDistortedFacts
  | failedReasonableVerification
  | insultingLanguage
  deriving Repr, DecidableEq

/-- 第 1025 条：三项法定除外情形对应的项号（1 至 3）。 -/
def exceptionItemNumber (e : DisqualifyingException) : Nat :=
  match e with
  | .fabricatedOrDistortedFacts => 1
  | .failedReasonableVerification => 2
  | .insultingLanguage => 3

/-- 第 1025 条：三项法定除外情形的完整列表。 -/
def allDisqualifyingExceptions : List DisqualifyingException :=
  [ .fabricatedOrDistortedFacts
  , .failedReasonableVerification
  , .insultingLanguage
  ]

/-- 第 1025 条：三项法定除外情形总数为 3 且项号覆盖 1 至 3。 -/
theorem art1025_three_exceptions_conserved :
    allDisqualifyingExceptions.length = 3 ∧
    allDisqualifyingExceptions.map exceptionItemNumber = [1, 2, 3] := by
  decide

/-- 第 1025 条：三项法定除外情形彼此互斥，不同情形对应不同项号。 -/
theorem art1025_exception_item_injective (e1 e2 : DisqualifyingException)
    (h : exceptionItemNumber e1 = exceptionItemNumber e2) : e1 = e2 := by
  cases e1 <;> cases e2 <;> simp [exceptionItemNumber] at h ⊢

/-- 第 1026 条：“认定行为人是否尽到前条第二项规定的合理核实义务，应当考虑下列因素：”
（一）“内容来源的可信度”；（二）“对明显可能引发争议的内容是否进行了必要的调查”；（三）“内容的时限性”；
（四）“内容与公序良俗的关联性”；（五）“受害人名誉受贬损的可能性”；（六）“核实能力和核实成本”。 -/
inductive VerificationFactor where
  | sourceCredibility
  | necessaryInvestigation
  | contentTimeliness
  | publicOrderAndMoralsRelevance
  | defamationRiskToVictim
  | verificationCapabilityAndCost
  deriving Repr, DecidableEq

/-- 第 1026 条：六项合理核实义务考量因素对应的项号（1 至 6）。 -/
def factorItemNumber (f : VerificationFactor) : Nat :=
  match f with
  | .sourceCredibility => 1
  | .necessaryInvestigation => 2
  | .contentTimeliness => 3
  | .publicOrderAndMoralsRelevance => 4
  | .defamationRiskToVictim => 5
  | .verificationCapabilityAndCost => 6

/-- 第 1026 条：六项考量因素的完整列表。 -/
def allVerificationFactors : List VerificationFactor :=
  [ .sourceCredibility
  , .necessaryInvestigation
  , .contentTimeliness
  , .publicOrderAndMoralsRelevance
  , .defamationRiskToVictim
  , .verificationCapabilityAndCost
  ]

/-- 第 1026 条：六项合理核实义务考量因素总数为 6 且项号覆盖 1 至 6。 -/
theorem art1026_six_factors_conserved :
    allVerificationFactors.length = 6 ∧
    allVerificationFactors.map factorItemNumber = [1, 2, 3, 4, 5, 6] := by
  decide

/-- 第 1026 条：六项合理核实义务考量因素彼此互斥，不同因素对应不同项号。 -/
theorem art1026_factor_item_injective (f1 f2 : VerificationFactor)
    (h : factorItemNumber f1 = factorItemNumber f2) : f1 = f2 := by
  cases f1 <;> cases f2 <;> simp [factorItemNumber] at h ⊢

/-! ## 二、除外情形与六项考量因素的计数守恒（第 1025 条、第 1026 条） -/

/-- 辅助计数：将单个状态转为 1 或 0。 -/
def flagToNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- 第 1025 条：三项法定除外情形的案件状态记录。 -/
structure ExceptionProfile where
  fabricatedOrDistortedFacts : Bool
  thirdPartySeriouslyUntrue : Bool
  fulfilledReasonableVerification : Bool
  insultingLanguage : Bool
  deriving Repr, DecidableEq

/-- 第 1025 条第（二）项：“对他人提供的严重失实内容未尽到合理核实义务”是否触发。 -/
def item2Triggered (p : ExceptionProfile) : Bool :=
  p.thirdPartySeriouslyUntrue && !p.fulfilledReasonableVerification

/-- 第 1025 条：是否存在三项法定除外情形之一。 -/
def hasAnyDisqualifyingException (p : ExceptionProfile) : Bool :=
  p.fabricatedOrDistortedFacts || item2Triggered p || p.insultingLanguage

/-- 第 1025 条：已触发的除外情形项数（0 至 3）。 -/
def triggeredExceptionCount (p : ExceptionProfile) : Nat :=
  flagToNat p.fabricatedOrDistortedFacts +
    flagToNat (item2Triggered p) +
    flagToNat p.insultingLanguage

/-- 第 1025 条：未触发的除外情形项数（0 至 3）。 -/
def untriggeredExceptionCount (p : ExceptionProfile) : Nat :=
  flagToNat (!p.fabricatedOrDistortedFacts) +
    flagToNat (!item2Triggered p) +
    flagToNat (!p.insultingLanguage)

/-- 第 1025 条守恒定理：任意案件中，已触发的除外情形项数与未触发项数之和恒等于 3。 -/
theorem art1025_exception_partition_conserved (p : ExceptionProfile) :
    triggeredExceptionCount p + untriggeredExceptionCount p = 3 := by
  obtain ⟨b1, b2, b3, b4⟩ := p
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

/-- 第 1026 条：审理者在认定合理核实义务时对六项法定因素的考量记录。 -/
structure VerificationFactorsConsidered where
  sourceCredibility : Bool
  necessaryInvestigation : Bool
  contentTimeliness : Bool
  publicOrderAndMoralsRelevance : Bool
  defamationRiskToVictim : Bool
  verificationCapabilityAndCost : Bool
  deriving Repr, DecidableEq

/-- 第 1026 条：已考量的法定因素项数（0 至 6）。 -/
def consideredFactorCount (f : VerificationFactorsConsidered) : Nat :=
  flagToNat f.sourceCredibility +
    flagToNat f.necessaryInvestigation +
    flagToNat f.contentTimeliness +
    flagToNat f.publicOrderAndMoralsRelevance +
    flagToNat f.defamationRiskToVictim +
    flagToNat f.verificationCapabilityAndCost

/-- 第 1026 条：未考量的法定因素项数（0 至 6）。 -/
def unconsideredFactorCount (f : VerificationFactorsConsidered) : Nat :=
  flagToNat (!f.sourceCredibility) +
    flagToNat (!f.necessaryInvestigation) +
    flagToNat (!f.contentTimeliness) +
    flagToNat (!f.publicOrderAndMoralsRelevance) +
    flagToNat (!f.defamationRiskToVictim) +
    flagToNat (!f.verificationCapabilityAndCost)

/-- 第 1026 条：六项法定考量因素是否全部纳入审查。 -/
def allSixFactorsConsidered (f : VerificationFactorsConsidered) : Bool :=
  f.sourceCredibility &&
    f.necessaryInvestigation &&
    f.contentTimeliness &&
    f.publicOrderAndMoralsRelevance &&
    f.defamationRiskToVictim &&
    f.verificationCapabilityAndCost

/-- 第 1026 条守恒定理：任意审查记录下，已考量因素项数与未考量因素项数之和恒等于 6。 -/
theorem art1026_factor_partition_conserved (f : VerificationFactorsConsidered) :
    consideredFactorCount f + unconsideredFactorCount f = 6 := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := f
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> cases c6 <;> rfl

/-- 第 1026 条：六项法定考量因素全部纳入审查，当且仅当已考量因素项数等于 6。 -/
theorem art1026_all_factors_iff_count_six (f : VerificationFactorsConsidered) :
    allSixFactorsConsidered f = true ↔ consideredFactorCount f = 6 := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := f
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> cases c6 <;> decide

/-! ## 三、新闻报道与舆论监督免责抗辩判定与赔偿敞口（第 1025 条） -/

/-- 第 1025 条、第 1026 条：名誉权新闻报道与舆论监督抗辩案件输入，含受害人主张的损害赔偿数额
（单位：分，`none` 表示未提出具体数额）。 -/
structure NewsDefenseCase where
  forPublicInterest : Bool
  isNewsOrPublicSupervision : Bool
  affectsReputation : Bool
  exceptions : ExceptionProfile
  factorsConsidered : VerificationFactorsConsidered
  claimedDamagesFen : Option Nat
  deriving Repr, DecidableEq

/-- 第 1025 条：判断是否满足“行为人为公共利益实施新闻报道、舆论监督等行为，影响他人名誉”的免责前提。 -/
def qualifiesForDefensePremise (c : NewsDefenseCase) : Bool :=
  c.forPublicInterest && c.isNewsOrPublicSupervision && c.affectsReputation

/-- 《民法典》第 1025 条：“行为人为公共利益实施新闻报道、舆论监督等行为，影响他人名誉的，不承担民事责任，但是有下列情形之一的除外：”
免责前提齐备且不存在三项法定除外情形时，行为人不承担民事责任。 -/
def isExemptFromCivilLiability (c : NewsDefenseCase) : Bool :=
  qualifiesForDefensePremise c && !hasAnyDisqualifyingException c.exceptions

/-- 第 1025 条：免责抗辩成立时，不承担民事责任，赔偿敞口为 `none`；免责抗辩不成立时，
原样保留受害人主张的赔偿数额上限（未主张具体数额时保持 `none`）。 -/
def exposedClaimCeilingFen (c : NewsDefenseCase) : Option Nat :=
  if isExemptFromCivilLiability c then none else c.claimedDamagesFen

/-- 第 1025 条：非为公共利益实施的行为，不适用本条免责抗辩。 -/
theorem art1025_public_interest_required (c : NewsDefenseCase)
    (h : c.forPublicInterest = false) :
    isExemptFromCivilLiability c = false := by
  simp [isExemptFromCivilLiability, qualifiesForDefensePremise, h]

/-- 第 1025 条：不属于新闻报道、舆论监督等行为的，不适用本条免责抗辩。 -/
theorem art1025_news_or_supervision_required (c : NewsDefenseCase)
    (h : c.isNewsOrPublicSupervision = false) :
    isExemptFromCivilLiability c = false := by
  simp [isExemptFromCivilLiability, qualifiesForDefensePremise, h]

/-- 第 1025 条第（一）项：存在“捏造、歪曲事实”的，即便符合公共利益与新闻报道前提，亦排除免责抗辩。 -/
theorem art1025_item1_fabrication_strips_immunity (c : NewsDefenseCase)
    (h : c.exceptions.fabricatedOrDistortedFacts = true) :
    isExemptFromCivilLiability c = false := by
  simp [isExemptFromCivilLiability, hasAnyDisqualifyingException, h]

/-- 第 1025 条第（二）项：对他人提供的严重失实内容未尽到合理核实义务的，排除免责抗辩；
已尽到合理核实义务且无第（一）、（三）项情形、符合免责前提的，不承担民事责任。 -/
theorem art1025_item2_unverified_untrue_strips_immunity (c : NewsDefenseCase) :
    (c.exceptions.thirdPartySeriouslyUntrue = true ∧
      c.exceptions.fulfilledReasonableVerification = false →
      isExemptFromCivilLiability c = false) ∧
    (qualifiesForDefensePremise c = true ∧
      c.exceptions.fabricatedOrDistortedFacts = false ∧
      c.exceptions.fulfilledReasonableVerification = true ∧
      c.exceptions.insultingLanguage = false →
      isExemptFromCivilLiability c = true) := by
  constructor
  · intro ⟨hUntrue, hUnverified⟩
    simp [isExemptFromCivilLiability, hasAnyDisqualifyingException, item2Triggered,
      hUntrue, hUnverified]
  · intro ⟨hPrem, h1, hVer, h3⟩
    simp [isExemptFromCivilLiability, hasAnyDisqualifyingException, item2Triggered,
      hPrem, h1, hVer, h3]

/-- 第 1025 条第（三）项：存在“使用侮辱性言辞等贬损他人名誉”的，排除免责抗辩。 -/
theorem art1025_item3_insult_strips_immunity (c : NewsDefenseCase)
    (h : c.exceptions.insultingLanguage = true) :
    isExemptFromCivilLiability c = false := by
  simp [isExemptFromCivilLiability, hasAnyDisqualifyingException, h]

/-- 第 1025 条全称充要条件：行为人依本条不承担民事责任，当且仅当符合公共利益、新闻报道或舆论监督、
影响他人名誉三项前提，且不存在三项法定除外情形。 -/
theorem art1025_immunity_iff (c : NewsDefenseCase) :
    isExemptFromCivilLiability c = true ↔
      c.forPublicInterest = true ∧
      c.isNewsOrPublicSupervision = true ∧
      c.affectsReputation = true ∧
      c.exceptions.fabricatedOrDistortedFacts = false ∧
      (c.exceptions.thirdPartySeriouslyUntrue = false ∨
        c.exceptions.fulfilledReasonableVerification = true) ∧
      c.exceptions.insultingLanguage = false := by
  obtain ⟨pi, news, aff, ⟨e1, e2u, e2v, e3⟩, fc, amt⟩ := c
  cases pi <;> cases news <;> cases aff <;> cases e1 <;> cases e2u <;> cases e2v <;> cases e3 <;>
    simp [isExemptFromCivilLiability, qualifiesForDefensePremise, hasAnyDisqualifyingException,
      item2Triggered]

/-- 第 1025 条未主张数额分支：受害人未提出具体损害赔偿数额（`none`）时，无论免责抗辩是否成立，
赔偿敞口均保持 `none`，不静默归零。 -/
theorem art1025_unspecified_damages_preserved_none (c : NewsDefenseCase)
    (h : c.claimedDamagesFen = none) :
    exposedClaimCeilingFen c = none := by
  simp [exposedClaimCeilingFen, h]

/-- 第 1025 条赔偿敞口两态定理：免责抗辩成立时赔偿敞口恒为 `none`；免责抗辩不成立且主张具体数额时，
赔偿敞口原样保留该数额。 -/
theorem art1025_immune_bars_damages_exposure (c : NewsDefenseCase) :
    (isExemptFromCivilLiability c = true → exposedClaimCeilingFen c = none) ∧
    (∀ amt : Nat, isExemptFromCivilLiability c = false →
      c.claimedDamagesFen = some amt → exposedClaimCeilingFen c = some amt) := by
  constructor
  · intro hImm
    simp [exposedClaimCeilingFen, hImm]
  · intro amt hNoImm hAmt
    simp [exposedClaimCeilingFen, hNoImm, hAmt]

/-! ## 四、具体算例核验（第 1025 条、第 1026 条） -/

/-- 第 1025 条、第 1026 条具体算例（一）：以 100,000 元（10,000,000 分）名誉权损害赔偿请求为例，
核验已尽合理核实义务时免责成立（敞口 `none`），三项除外情形逐一触发及非为公共利益时免责均不成立
（保留 10,000,000 分上限），以及未主张数额（`none`）保持 `none`。 -/
theorem art1025_art1026_immunity_and_exceptions_concrete :
    let allFactors : VerificationFactorsConsidered :=
      { sourceCredibility := true
      , necessaryInvestigation := true
      , contentTimeliness := true
      , publicOrderAndMoralsRelevance := true
      , defamationRiskToVictim := true
      , verificationCapabilityAndCost := true
      }
    let immuneCase : NewsDefenseCase :=
      { forPublicInterest := true
      , isNewsOrPublicSupervision := true
      , affectsReputation := true
      , exceptions :=
          { fabricatedOrDistortedFacts := false
          , thirdPartySeriouslyUntrue := true
          , fulfilledReasonableVerification := true
          , insultingLanguage := false
          }
      , factorsConsidered := allFactors
      , claimedDamagesFen := some 10000000
      }
    let fabricatedCase : NewsDefenseCase :=
      { immuneCase with exceptions := { immuneCase.exceptions with fabricatedOrDistortedFacts := true } }
    let unverifiedCase : NewsDefenseCase :=
      { immuneCase with exceptions := { immuneCase.exceptions with fulfilledReasonableVerification := false } }
    let insultCase : NewsDefenseCase :=
      { immuneCase with exceptions := { immuneCase.exceptions with insultingLanguage := true } }
    let nonPublicCase : NewsDefenseCase := { immuneCase with forPublicInterest := false }
    let noneAmtNonPublic : NewsDefenseCase := { nonPublicCase with claimedDamagesFen := none }
    isExemptFromCivilLiability immuneCase = true ∧
    exposedClaimCeilingFen immuneCase = none ∧
    isExemptFromCivilLiability fabricatedCase = false ∧
    exposedClaimCeilingFen fabricatedCase = some 10000000 ∧
    isExemptFromCivilLiability unverifiedCase = false ∧
    exposedClaimCeilingFen unverifiedCase = some 10000000 ∧
    isExemptFromCivilLiability insultCase = false ∧
    exposedClaimCeilingFen insultCase = some 10000000 ∧
    isExemptFromCivilLiability nonPublicCase = false ∧
    exposedClaimCeilingFen nonPublicCase = some 10000000 ∧
    exposedClaimCeilingFen noneAmtNonPublic = none := by
  decide

/-- 第 1026 条具体算例（二）：核验六项合理核实义务考量因素全部纳入（6 项已考量、0 项未考量）与
遗漏第（六）项核实能力和核实成本（5 项已考量、1 项未考量）的两态对照。 -/
theorem art1026_six_factors_concrete :
    let fullReview : VerificationFactorsConsidered :=
      { sourceCredibility := true
      , necessaryInvestigation := true
      , contentTimeliness := true
      , publicOrderAndMoralsRelevance := true
      , defamationRiskToVictim := true
      , verificationCapabilityAndCost := true
      }
    let partialReview : VerificationFactorsConsidered :=
      { fullReview with verificationCapabilityAndCost := false }
    allSixFactorsConsidered fullReview = true ∧
    consideredFactorCount fullReview = 6 ∧
    unconsideredFactorCount fullReview = 0 ∧
    allSixFactorsConsidered partialReview = false ∧
    consideredFactorCount partialReview = 5 ∧
    unconsideredFactorCount partialReview = 1 := by
  decide

/-- Main.lean 演示输出入口：展示第 1025、1026 条新闻报道与舆论监督免责抗辩及六项因素算例。 -/
def demoOutput : IO Unit := do
  let allFactors : VerificationFactorsConsidered :=
    { sourceCredibility := true
    , necessaryInvestigation := true
    , contentTimeliness := true
    , publicOrderAndMoralsRelevance := true
    , defamationRiskToVictim := true
    , verificationCapabilityAndCost := true
    }
  let immuneCase : NewsDefenseCase :=
    { forPublicInterest := true
    , isNewsOrPublicSupervision := true
    , affectsReputation := true
    , exceptions :=
        { fabricatedOrDistortedFacts := false
        , thirdPartySeriouslyUntrue := true
        , fulfilledReasonableVerification := true
        , insultingLanguage := false
        }
    , factorsConsidered := allFactors
    , claimedDamagesFen := some 10000000
    }
  let unverifiedCase : NewsDefenseCase :=
    { immuneCase with exceptions := { immuneCase.exceptions with fulfilledReasonableVerification := false } }
  let insultCase : NewsDefenseCase :=
    { immuneCase with exceptions := { immuneCase.exceptions with insultingLanguage := true } }
  IO.println ""
  IO.println "《民法典》第1025、1026条新闻报道与舆论监督名誉权免责抗辩"
  IO.println s!"    - 除外情形数 / 合理核实考量因素数: {allDisqualifyingExceptions.length} / {allVerificationFactors.length}"
  IO.println s!"    - 公共利益报道已尽核实义务(主张100000元): 免责={repr (isExemptFromCivilLiability immuneCase)} 敞口(分)={repr (exposedClaimCeilingFen immuneCase)}"
  IO.println s!"    - 未尽核实义务 / 使用侮辱性言辞: 免责={repr (isExemptFromCivilLiability unverifiedCase)} / {repr (isExemptFromCivilLiability insultCase)}"

end CnLaw.Semantics.ReputationNewsDefense
