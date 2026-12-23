import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四十八至五十一条：死刑适用、死缓变更与期间起算

2023 年修正、2024-03-01 施行的现行《中华人民共和国刑法》总则文本
（`cn_08_001`，`corpus/criminal_law_general.md`）第四十八条至第五十一条：
死刑只适用于罪行极其严重的犯罪分子；不是必须立即执行的可以宣告缓期二年执行；
死刑核准与死缓高级人民法院路径；犯罪时不满十八周岁、审判时怀孕的妇女不适用死刑，
审判时已满七十五周岁的人不适用死刑但以特别残忍手段致人死亡的除外；
死缓期间没有故意犯罪二年期满减为无期徒刑、确有重大立功减为二十五年有期徒刑、
故意犯罪情节恶劣报请最高人民法院核准后执行死刑、故意犯罪后已依法确定不予执行死刑的重新计算期间；
累犯及八类严重暴力犯罪死缓可以限制减刑；死缓期间从判决确定之日起计算，
减为有期徒刑的刑期从死缓期满之日起计算。

本模块只核上述条文明列的适用条件、期限、路径与起算日；罪行极其严重、
是否必须立即执行、是否故意犯罪/情节恶劣/重大立功、是否累犯或特定暴力犯罪、
判决确定日与死缓期满日、核准程序与个案裁量由外部事实或规范核定。
本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CriminalDeathPenalty

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的通用展开"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的通用展开"]
private theorem not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值合取否定的通用展开"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值布尔提升成立的充要条件"]
private theorem ofBool_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-! ## 一、第四十八条：死刑适用条件、死缓与核准路径 -/

@[legal_model] structure DeathEligibilityFacts where
  /-- 罪行极其严重。 -/
  extremelySerious : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art48DeathEligibility :
    LegalModel (DeathEligibilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 48 "1"
       "死刑只适用于罪行极其严重的犯罪分子。"
     methods := [.literal]
     conclusion := "死刑只适用于罪行极其严重的犯罪分子；罪行极其严重不成立的，不得适用死刑。"
     scopeNote := "只核第四十八条第一款的死刑适用前提；罪行极其严重的具体认定与具体罪名由外部核定。"
     externalFacts := ["行为人是否属于罪行极其严重的犯罪分子。"] },
   fun f => f.extremelySerious⟩

theorem art48_death_eligibility_iff (f : DeathEligibilityFacts) :
    art48DeathEligibility.expected f = .established ↔
      f.extremelySerious = .established := by
  simp [art48DeathEligibility]

@[legal_model] structure ReprievePermittedFacts where
  /-- 应当判处死刑。 -/
  deathSentenceWarranted : FactStatus
  /-- 不是必须立即执行。 -/
  notNecessarilyImmediate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art48ReprievePermitted :
    LegalModel (ReprievePermittedFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 48 "1"
       "对于应当判处死刑的犯罪分子，如果不是必须立即执行的，可以判处死刑同时宣告缓期二年执行。"
     methods := [.literal]
     conclusion := "对于应当判处死刑的犯罪分子，不是必须立即执行的，可以判处死刑同时宣告缓期二年执行；是否判处死缓仍属裁量许可。"
     scopeNote := "只核第四十八条第一款后段死缓适用条件；应当判处死刑与不是必须立即执行的判断由外部核定，不表示所有非必须立即执行者都必须判死缓。"
     externalFacts := ["是否应当判处死刑，是否不是必须立即执行。"] },
   fun f => f.deathSentenceWarranted.and f.notNecessarilyImmediate⟩

theorem art48_reprieve_permitted_iff (f : ReprievePermittedFacts) :
    art48ReprievePermitted.expected f = .established ↔
      f.deathSentenceWarranted = .established ∧
        f.notNecessarilyImmediate = .established := by
  simp [art48ReprievePermitted, FactStatus.and_eq_established_iff]

@[legal_model] structure ApprovalFacts where
  /-- 判处死刑立即执行。 -/
  immediateDeathSentence : FactStatus
  /-- 依法由最高人民法院判决。 -/
  decidedBySupremeCourt : FactStatus
  /-- 报请最高人民法院核准。 -/
  approvedBySupremeCourt : FactStatus
  /-- 判处死刑缓期执行。 -/
  deathReprieveSentence : FactStatus
  /-- 死刑缓期执行由高级人民法院判决或者核准。 -/
  highCourtDecidedOrApproved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art48ApprovalRoutes :
    LegalModel (ApprovalFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 48 "2"
       "死刑除依法由最高人民法院判决的以外，都应当报请最高人民法院核准。死刑缓期执行的，可以由高级人民法院判决或者核准。"
     methods := [.literal]
     conclusion := "判处死刑立即执行的，除依法由最高人民法院判决的以外，都应当报请最高人民法院核准；死刑缓期执行的，可以由高级人民法院判决或者核准。"
     scopeNote := "第一分量记录立即执行死刑的最高人民法院判决或核准路径是否具备；第二分量记录死缓由高级人民法院判决或核准的路径事实，不把‘可以’写成必须由高级人民法院处理。"
     externalFacts := ["是否判处死刑立即执行或死缓，是否由最高人民法院判决、是否经最高人民法院核准，是否由高级人民法院判决或核准。"] },
   fun f =>
     let immediateRoute :=
       f.immediateDeathSentence.and
         (f.decidedBySupremeCourt.or f.approvedBySupremeCourt)
     let reprieveRoute := f.deathReprieveSentence.and f.highCourtDecidedOrApproved
     (immediateRoute, reprieveRoute)⟩

theorem art48_approval_routes_iff (f : ApprovalFacts) :
    ((art48ApprovalRoutes.expected f).1 = .established ↔
      f.immediateDeathSentence = .established ∧
        (f.decidedBySupremeCourt = .established ∨
          f.approvedBySupremeCourt = .established)) ∧
    ((art48ApprovalRoutes.expected f).2 = .established ↔
      f.deathReprieveSentence = .established ∧
        f.highCourtDecidedOrApproved = .established) := by
  unfold art48ApprovalRoutes
  simp only [FactStatus.and_eq_established_iff, either_iff]
  grind

theorem art48_approval_edges :
    ((art48ApprovalRoutes.expected
      ⟨.established, .established, .negated, .negated, .negated⟩).1 = .established) ∧
    ((art48ApprovalRoutes.expected
      ⟨.established, .negated, .established, .negated, .negated⟩).1 = .established) ∧
    ((art48ApprovalRoutes.expected
      ⟨.established, .negated, .negated, .negated, .negated⟩).1 = .negated) ∧
    ((art48ApprovalRoutes.expected
      ⟨.negated, .negated, .negated, .established, .established⟩).2 = .established) ∧
    ((art48ApprovalRoutes.expected
      ⟨.negated, .negated, .negated, .established, .negated⟩).2 = .negated) := by
  decide

/-! ## 二、第四十九条：不适用死刑的主体与审判时已满七十五周岁的例外 -/

@[legal_model] structure DeathBarFacts where
  /-- 犯罪的时候不满十八周岁。 -/
  under18AtCrime : FactStatus
  /-- 审判的时候怀孕的妇女。 -/
  pregnantAtTrial : FactStatus
  /-- 审判的时候已满七十五周岁。 -/
  age75AtTrial : FactStatus
  /-- 以特别残忍手段致人死亡。 -/
  especiallyCruelCausingDeath : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art49DeathPenaltyBar :
    LegalModel (DeathBarFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 49 "1"
       "犯罪的时候不满十八周岁的人和审判的时候怀孕的妇女，不适用死刑。"
     methods := [.literal, .systematic]
     conclusion := "犯罪时不满十八周岁的人、审判时怀孕的妇女不适用死刑；审判时已满七十五周岁的人不适用死刑，但以特别残忍手段致人死亡的除外。"
     scopeNote := "将第四十九条两款合并为禁止适用死刑的判断；年龄、怀孕及特别残忍手段致人死亡的认定由外部事实核定，不把死刑缓期执行排除在‘不适用死刑’之外。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 49 "2"
         "审判的时候已满七十五周岁的人，不适用死刑，但以特别残忍手段致人死亡的除外。",
         .relatedProvision, "第四十九条第二款对审判时已满七十五周岁设置死刑禁止及特别残忍手段致死例外。"⟩]
     externalFacts := ["犯罪时是否不满十八周岁，审判时是否怀孕、是否已满七十五周岁，是否以特别残忍手段致人死亡。"] },
   fun f =>
     let bar18 := f.under18AtCrime
     let barPregnant := f.pregnantAtTrial
     let bar75 := f.age75AtTrial.and f.especiallyCruelCausingDeath.not
     bar18.or (barPregnant.or bar75)⟩

theorem art49_death_penalty_bar_iff (f : DeathBarFacts) :
    art49DeathPenaltyBar.expected f = .established ↔
      f.under18AtCrime = .established ∨ f.pregnantAtTrial = .established ∨
        (f.age75AtTrial = .established ∧
          f.especiallyCruelCausingDeath = .negated) := by
  unfold art49DeathPenaltyBar
  simp only [either_iff, FactStatus.and_eq_established_iff, not_established_iff]

theorem art49_death_penalty_bar_edges :
    art49DeathPenaltyBar.expected
      ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art49DeathPenaltyBar.expected
      ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art49DeathPenaltyBar.expected
      ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art49DeathPenaltyBar.expected
      ⟨.negated, .negated, .established, .established⟩ = .negated ∧
    art49DeathPenaltyBar.expected
      ⟨.negated, .negated, .negated, .established⟩ = .negated := by
  decide

/-! ## 三、第五十条：死缓期间的结果变更与限制减刑 -/

@[legal_model] structure ReprieveOutcomeFacts where
  /-- 在死刑缓期执行期间故意犯罪。 -/
  intentionalCrimeDuringReprieve : FactStatus
  /-- 故意犯罪情节恶劣。 -/
  circumstancesEgregious : FactStatus
  /-- 确有重大立功表现。 -/
  majorMerit : FactStatus
  /-- 二年期满。 -/
  twoYearPeriodExpired : FactStatus
  /-- 故意犯罪后已依法确定不予执行死刑（待核准为未定；已核准应执行、尚未实际执行为否定）。 -/
  determinedNotToExecute : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50ReprieveOutcome :
    LegalModel (ReprieveOutcomeFacts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 50 "1"
       "判处死刑缓期执行的，在死刑缓期执行期间，如果没有故意犯罪，二年期满以后，减为无期徒刑；如果确有重大立功表现，二年期满以后，减为二十五年有期徒刑；如果故意犯罪，情节恶劣的，报请最高人民法院核准后执行死刑；对于故意犯罪未执行死刑的，死刑缓期执行的期间重新计算，并报最高人民法院备案。"
     methods := [.literal]
     conclusion := "死缓期间没有故意犯罪且二年期满的，减为无期徒刑；确有重大立功且二年期满的，减为二十五年有期徒刑；故意犯罪情节恶劣的，报请最高人民法院核准后执行死刑；故意犯罪后已依法确定不予执行死刑的，死缓期间重新计算，待核准时重算未定，已核准应执行但尚未执行时不能重算。"
     scopeNote := "四个分量依次记录减为无期徒刑、减为二十五年有期徒刑、报请执行死刑、重新计算死缓期间；将重大立功减刑置于没有故意犯罪且二年期满的路径内；第四分量以‘已依法确定不予执行’为输入，不以尚未实际执行代替：待核准时重算未定，已确定不予执行时重算成立，已核准应执行但尚未执行时不能重算。"
     assumptions := ["将“如果确有重大立功表现，二年期满以后，减为二十五年有期徒刑”理解为没有故意犯罪路径下的特别结果；若认为重大立功可独立适用，另作解释复核。"],
     externalFacts := ["死缓期间是否故意犯罪、情节是否恶劣、是否确有重大立功表现、二年是否期满、故意犯罪后是否已依法确定不予执行死刑（待核准、确定不予执行、核准应执行分列）。"] },
   fun f =>
     let noIntentional := f.intentionalCrimeDuringReprieve.not
     let due := noIntentional.and f.twoYearPeriodExpired
     let reduceLife := due.and f.majorMerit.not
     let reduce25 := due.and f.majorMerit
     let reportExecution :=
       f.intentionalCrimeDuringReprieve.and f.circumstancesEgregious
     let recalculatePeriod :=
       f.intentionalCrimeDuringReprieve.and f.determinedNotToExecute
     (reduceLife, reduce25, reportExecution, recalculatePeriod)⟩

theorem art50_outcome_iff (f : ReprieveOutcomeFacts) :
    ((art50ReprieveOutcome.expected f).1 = .established ↔
      f.intentionalCrimeDuringReprieve = .negated ∧
        f.twoYearPeriodExpired = .established ∧ f.majorMerit = .negated) ∧
    ((art50ReprieveOutcome.expected f).2.1 = .established ↔
      f.intentionalCrimeDuringReprieve = .negated ∧
        f.twoYearPeriodExpired = .established ∧ f.majorMerit = .established) ∧
    ((art50ReprieveOutcome.expected f).2.2.1 = .established ↔
      f.intentionalCrimeDuringReprieve = .established ∧
        f.circumstancesEgregious = .established) ∧
    ((art50ReprieveOutcome.expected f).2.2.2 = .established ↔
      f.intentionalCrimeDuringReprieve = .established ∧
        f.determinedNotToExecute = .established) := by
  unfold art50ReprieveOutcome
  simp only [FactStatus.and_eq_established_iff, not_established_iff]
  grind

theorem art50_outcome_edges :
    (art50ReprieveOutcome.expected
      ⟨.negated, .negated, .negated, .established, .negated⟩).1 = .established ∧
    (art50ReprieveOutcome.expected
      ⟨.negated, .negated, .established, .established, .negated⟩).2.1 = .established ∧
    (art50ReprieveOutcome.expected
      ⟨.established, .established, .negated, .negated, .negated⟩).2.2.1 = .established ∧
    (art50ReprieveOutcome.expected
      ⟨.established, .negated, .negated, .negated, .established⟩).2.2.2 = .established := by
  decide

/-- 第50条第1款第四分量精确等于“故意犯罪且已依法确定不予执行”，不依赖重大立功等其他字段。 -/
theorem art50_recalculation_exact (f : ReprieveOutcomeFacts) :
    (art50ReprieveOutcome.expected f).2.2.2 =
      f.intentionalCrimeDuringReprieve.and f.determinedNotToExecute := rfl

/-- 第四分量按程序阶段核对：待核准时未定；确定不予执行时成立；核准应执行但尚未执行时否定。 -/
theorem art50_recalculation_stage_edges :
    let pending : ReprieveOutcomeFacts :=
      ⟨.established, .established, .negated, .negated, .undetermined⟩
    let determinedNotToExecute : ReprieveOutcomeFacts :=
      ⟨.established, .negated, .negated, .negated, .established⟩
    let approvedNotYetExecuted : ReprieveOutcomeFacts :=
      ⟨.established, .established, .negated, .negated, .negated⟩
    (art50ReprieveOutcome.expected pending).2.2.1 = .established ∧
      (art50ReprieveOutcome.expected pending).2.2.2 = .undetermined ∧
      (art50ReprieveOutcome.expected determinedNotToExecute).2.2.2 = .established ∧
      (art50ReprieveOutcome.expected approvedNotYetExecuted).2.2.2 = .negated := by
  decide

@[legal_model] structure RestrictionFacts where
  /-- 被判处死刑缓期执行。 -/
  deathReprieveSentence : FactStatus
  /-- 属于累犯。 -/
  recidivist : FactStatus
  /-- 因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质或者有组织的暴力性犯罪被判死缓。 -/
  enumeratedViolentCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50RestrictionPermitted :
    LegalModel (RestrictionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 50 "2"
       "对被判处死刑缓期执行的累犯以及因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质或者有组织的暴力性犯罪被判处死刑缓期执行的犯罪分子，人民法院根据犯罪情节等情况可以同时决定对其限制减刑。"
     methods := [.literal]
     conclusion := "被判处死刑缓期执行的累犯，或者因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质或者有组织的暴力性犯罪被判处死缓的犯罪分子，人民法院根据犯罪情节等情况可以同时决定限制减刑。"
     scopeNote := "只核第五十条第二款限制减刑的许可前提；八类犯罪及有组织暴力犯罪的认定、犯罪情节与法院是否决定限制减刑由外部核定，不把‘可以’写成必须。"
     externalFacts := ["是否被判处死刑缓期执行，是否累犯，是否因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质或者有组织的暴力性犯罪被判处死缓。"] },
   fun f =>
     f.deathReprieveSentence.and (f.recidivist.or f.enumeratedViolentCrime)⟩

theorem art50_restriction_iff (f : RestrictionFacts) :
    art50RestrictionPermitted.expected f = .established ↔
      f.deathReprieveSentence = .established ∧
        (f.recidivist = .established ∨
          f.enumeratedViolentCrime = .established) := by
  unfold art50RestrictionPermitted
  simp only [FactStatus.and_eq_established_iff, either_iff]

theorem art50_restriction_edges :
    art50RestrictionPermitted.expected
      ⟨.established, .established, .negated⟩ = .established ∧
    art50RestrictionPermitted.expected
      ⟨.established, .negated, .established⟩ = .established ∧
    art50RestrictionPermitted.expected
      ⟨.established, .negated, .negated⟩ = .negated ∧
    art50RestrictionPermitted.expected
      ⟨.negated, .established, .established⟩ = .negated := by
  decide

/-! ## 四、第五十一条：死缓期间与减为有期徒刑刑期的起算 -/

@[legal_model] structure ReprieveStartFacts where
  /-- 判决确定之日（日序号）。 -/
  judgmentFinalDay : Nat
  /-- 拟记录的死刑缓期执行期间起算日（日序号）。 -/
  recordedStartDay : Nat
  deriving DecidableEq, Repr

@[legal_model] def art51ReprieveStart :
    LegalModel (ReprieveStartFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 51 "1"
       "死刑缓期执行的期间，从判决确定之日起计算。"
     methods := [.literal]
     conclusion := "死刑缓期执行的期间从判决确定之日起计算；拟记录的起算日必须等于判决确定之日。"
     scopeNote := "只核第五十一条前段起算日；判决确定日的认定与日期换算由外部核定，日序号为同一尺度。"
     assumptions := ["日期以同一尺度日序号表示，不自行换算日历日。"],
     externalFacts := ["判决确定之日，拟记录的死刑缓期执行期间起算日。"] },
   fun f => FactStatus.ofBool (decide (f.recordedStartDay = f.judgmentFinalDay))⟩

theorem art51_reprieve_start_iff (f : ReprieveStartFacts) :
    art51ReprieveStart.expected f = .established ↔
      f.recordedStartDay = f.judgmentFinalDay := by
  unfold art51ReprieveStart
  simp only [ofBool_established_iff, decide_eq_true_eq]

@[legal_model] structure ReducedTermStartFacts where
  /-- 死刑缓期执行期满之日（日序号）。 -/
  reprieveExpiryDay : Nat
  /-- 拟记录的减为有期徒刑刑期起算日（日序号）。 -/
  recordedStartDay : Nat
  deriving DecidableEq, Repr

@[legal_model] def art51ReducedTermStart :
    LegalModel (ReducedTermStartFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 51 "1"
       "死刑缓期执行减为有期徒刑的刑期，从死刑缓期执行期满之日起计算。"
     methods := [.literal]
     conclusion := "死刑缓期执行减为有期徒刑的刑期从死刑缓期执行期满之日起计算；拟记录的起算日必须等于死缓期满之日。"
     scopeNote := "只核第五十一条后段减为有期徒刑刑期的起算日；死缓期满日的认定与日期换算由外部核定，日序号为同一尺度。"
     assumptions := ["日期以同一尺度日序号表示，不自行换算日历日。"],
     externalFacts := ["死刑缓期执行期满之日，拟记录的减为有期徒刑刑期起算日。"] },
   fun f => FactStatus.ofBool (decide (f.recordedStartDay = f.reprieveExpiryDay))⟩

theorem art51_reduced_term_start_iff (f : ReducedTermStartFacts) :
    art51ReducedTermStart.expected f = .established ↔
      f.recordedStartDay = f.reprieveExpiryDay := by
  unfold art51ReducedTermStart
  simp only [ofBool_established_iff, decide_eq_true_eq]

theorem art51_start_edges :
    art51ReprieveStart.expected ⟨100, 100⟩ = .established ∧
    art51ReprieveStart.expected ⟨100, 101⟩ = .negated ∧
    art51ReducedTermStart.expected ⟨200, 200⟩ = .established ∧
    art51ReducedTermStart.expected ⟨200, 201⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号与主要辅助来源，防止条文错位。
example :
    [(art48DeathEligibility.reading.source.provision.article.base,
        art48DeathEligibility.reading.source.provision.paragraph),
      (art48ReprievePermitted.reading.source.provision.article.base,
        art48ReprievePermitted.reading.source.provision.paragraph),
      (art48ApprovalRoutes.reading.source.provision.article.base,
        art48ApprovalRoutes.reading.source.provision.paragraph),
      (art49DeathPenaltyBar.reading.source.provision.article.base,
        art49DeathPenaltyBar.reading.source.provision.paragraph),
      (art50ReprieveOutcome.reading.source.provision.article.base,
        art50ReprieveOutcome.reading.source.provision.paragraph),
      (art50RestrictionPermitted.reading.source.provision.article.base,
        art50RestrictionPermitted.reading.source.provision.paragraph),
      (art51ReprieveStart.reading.source.provision.article.base,
        art51ReprieveStart.reading.source.provision.paragraph),
      (art51ReducedTermStart.reading.source.provision.article.base,
        art51ReducedTermStart.reading.source.provision.paragraph)].map (fun p => (p.1, p.2)) =
      [(48, "1"), (48, "1"), (48, "2"), (49, "1"), (50, "1"), (50, "2"),
       (51, "1"), (51, "1")] := rfl

example :
    [art48DeathEligibility.reading, art48ReprievePermitted.reading,
      art48ApprovalRoutes.reading, art49DeathPenaltyBar.reading,
      art50ReprieveOutcome.reading, art50RestrictionPermitted.reading,
      art51ReprieveStart.reading, art51ReducedTermStart.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[], [], [], [(49, "2")], [], [], [], []] := rfl

end CnLaw.Semantics.CriminalDeathPenalty
