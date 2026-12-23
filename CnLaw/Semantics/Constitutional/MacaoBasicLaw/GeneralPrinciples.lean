import CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common

/-!
# 《中华人民共和国澳门特别行政区基本法》第一章：总则（第 1–11 条）

- **正式法名**：中华人民共和国澳门特别行政区基本法（全国目录 `cn_02_024`）
- **版本与施行日期**：1993-03-31 通过并公布，1999-12-20 施行
- **已建模条款**：第 1 条至第 11 条（共 11 条）
- **阅读导航**：
  1. 第 1 条：澳门特别行政区是中华人民共和国不可分离的部分；
  2. 第 2 条：全国人大授权澳门特区依照本法实行高度自治及四项核心自治权；
  3. 第 3 条：行政机关和立法机关由澳门特别行政区永久性居民依照本法有关规定组成；
  4. 第 4 条：依法保障澳门居民和其他人的权利和自由；
  5. 第 5 条：不实行社会主义制度和政策，原有资本主义制度和生活方式五十年不变（精确公历 50 年期界 `1999-12-20` 至 `2049-12-20`）；
  6. 第 6 条：以法律保护私有财产权；
  7. 第 7 条：土地与自然资源国家所有、成立前依法确认私有土地例外及特区政府管理与全额收入支配；
  8. 第 8 条：澳门原有法律、法令、行政法规和其他规范性文件的保留与两类排除例外；
  9. 第 9 条：行政、立法、司法机关使用中文及葡文双正式语文；
  10. 第 10 条：国旗国徽与区旗区徽悬挂使用及区旗区徽法定图案要素；
  11. 第 11 条：宪法第 31 条依据、基本法制度依据原则及本地一切规范性文件不得同本法相抵触的最高效力边界。
- **模型边界与外部事实**：
  - 所有涉事实或个案抵触、合法性认定的前提均采用强克林三态 `FactStatus`，未查明事实保持 `.undetermined`；
  - 第 5 条的“五十年不变”以精确公历年引擎 `Ymd.addYearsClamped? 50` 刻画自 `1999-12-20` 起算的 50 年日历界限（`2049-12-20`），不作 365 天近似；至于 50 年届满后的制度安排属政治与宪制判断，不由本模型推定。
-/

namespace CnLaw.Semantics.Constitutional.MacaoBasicLaw.GeneralPrinciples

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common

/-! ## 第 1 条：国家领土不可分离部分 -/

/-- 第 1 条所涉行为或规范是否符合澳门特别行政区作为中华人民共和国不可分离部分之宪制地位的核定要素。 -/
@[legal_model] structure Art1TerritorialIntegrityFacts where
  recognizesPrcSovereignty : FactStatus
  noSeparationClaim : FactStatus
  deriving DecidableEq, Repr

/-- 第 1 条：澳门特别行政区是中华人民共和国不可分离的部分。 -/
@[legal_model] def art1InalienablePart : LegalModel (Art1TerritorialIntegrityFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 1) "1" "澳门特别行政区是中华人民共和国不可分离的部分。")
    "任何涉及澳门特别行政区宪制地位的规范或行为，均须同时尊重中华人民共和国主权且不得主张分离。"
    "仅刻画第1条不可分离原则的合取核对边界，不替代具体宪法审查或刑事定性。"
    (fun f => FactStatus.and f.recognizesPrcSovereignty f.noSeparationClaim)
    (externalFacts := ["待审查行为或规范是否承认国家主权及是否存在分离主张的核定结果。"])

theorem art1_inalienable_part_iff (f : Art1TerritorialIntegrityFacts) :
    (art1InalienablePart.expected f = .established ↔
      f.recognizesPrcSovereignty = .established ∧ f.noSeparationClaim = .established) ∧
    (art1InalienablePart.expected f = .negated ↔
      f.recognizesPrcSovereignty = .negated ∨ f.noSeparationClaim = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

theorem art1_separation_claim_negates (s : FactStatus) :
    art1InalienablePart.expected ⟨s, .negated⟩ = .negated := by
  cases s <;> rfl

/-! ## 第 2 条：全国人大授权与高度自治四项权力 -/

/-- 第 2 条明列的澳门特别行政区四项高度自治权类别。 -/
@[legal_model, legal_non_action] inductive HighAutonomyPower where
  | executiveManagement     -- 行政管理权
  | legislativePower        -- 立法权
  | independentJudicial     -- 独立的司法权
  | finalAdjudication       -- 终审权
  deriving DecidableEq, Repr

@[legal_model] def art2HighAutonomyPowers : LegalModel (List HighAutonomyPower) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 2) "1" "中华人民共和国全国人民代表大会授权澳门特别行政区依照本法的规定实行高度自治，享有行政管理权、立法权、独立的司法权和终审权。")
    "第2条明列由全国人大授权澳门特别行政区依照本法享有的四项高度自治权：行政管理权、立法权、独立的司法权和终审权。"
    "高度自治权源自全国人大授权并受本法规定约束，不等于固有主权。"
    [.executiveManagement, .legislativePower, .independentJudicial, .finalAdjudication]

@[legal_model] def art2HighAutonomyPowersMap :
    LegalModel.EnumerationMapping art2HighAutonomyPowers :=
  art2HighAutonomyPowers.mapAtoms [
    ("行政管理权", .executiveManagement),
    ("立法权", .legislativePower),
    ("独立的司法权", .independentJudicial),
    ("终审权", .finalAdjudication)
  ]

/-- 第 2 条高度自治权正当行使的核定事实。 -/
@[legal_model] structure Art2AutonomyExerciseFacts where
  power : HighAutonomyPower
  npcAuthorizedViaBasicLaw : FactStatus
  exercisedPerBasicLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 2 条：澳门特区行使四项自治权须具备全国人大经本法的授权并依照本法规定行使。 -/
@[legal_model] def art2AutonomyExercise : LegalModel (Art2AutonomyExerciseFacts → FactStatus) :=
  art2HighAutonomyPowers.withExpected
    (fun f =>
      if art2HighAutonomyPowers.expected.contains f.power then
        FactStatus.and f.npcAuthorizedViaBasicLaw f.exercisedPerBasicLaw
      else .negated)
    (conclusion := "四项高度自治权均须以全国人大经本法的授权为前提，并依照本法具体条款行使。")
    (scopeNote := "仅校验总则授权及依本法行使两项要件，各项权力的具体限制见第二、四、八章。")

theorem art2_autonomy_requires_npc_authorization_and_basic_law (p : HighAutonomyPower)
    (auth perLaw : FactStatus) :
    (art2AutonomyExercise.expected ⟨p, auth, perLaw⟩ = .established ↔
      auth = .established ∧ perLaw = .established) ∧
    (art2AutonomyExercise.expected ⟨p, auth, perLaw⟩ = .negated ↔
      auth = .negated ∨ perLaw = .negated) := by
  cases p <;> exact ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

/-! ## 第 3 条：澳人治澳（行政机关和立法机关的组成） -/

/-- 第 3 条明列须由澳门特区永久性居民组成的两类政权机关。 -/
@[legal_model, legal_non_action] inductive LocalResidentComposedOrgan where
  | executiveOrgan   -- 行政机关
  | legislativeOrgan -- 立法机关
  deriving DecidableEq, Repr

@[legal_model] def art3LocalOrgans : LegalModel (List LocalResidentComposedOrgan) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 3) "1" "澳门特别行政区的行政机关和立法机关由澳门特别行政区永久性居民依照本法有关规定组成。")
    "第3条限定澳门特别行政区的行政机关和立法机关由澳门特别行政区永久性居民依照本法有关规定组成。"
    "司法机关法官可依法聘用外籍人士（见第87条），故第3条仅列行政机关与立法机关。"
    [.executiveOrgan, .legislativeOrgan]

@[legal_model] def art3LocalOrgansMap : LegalModel.EnumerationMapping art3LocalOrgans :=
  art3LocalOrgans.mapAtoms [
    ("行政机关", .executiveOrgan),
    ("立法机关", .legislativeOrgan)
  ]

/-- 第 3 条机关组成资格核定事实。 -/
@[legal_model] structure Art3CompositionFacts where
  organ : LocalResidentComposedOrgan
  isMacaoPermanentResident : FactStatus
  compliesWithBasicLawRules : FactStatus
  deriving DecidableEq, Repr

/-- 第 3 条：行政机关与立法机关成员均须满足澳门永久性居民身份及本法具体任职规定。 -/
@[legal_model] def art3OrganComposition : LegalModel (Art3CompositionFacts → FactStatus) :=
  art3LocalOrgans.withExpected
    (fun f =>
      if art3LocalOrgans.expected.contains f.organ then
        FactStatus.and f.isMacaoPermanentResident f.compliesWithBasicLawRules
      else .negated)
    (conclusion := "行政机关和立法机关的组成须同时满足永久性居民身份和本法各有关规定（如第46、63、68、97条）。")
    (scopeNote := "第97至99条对部分专业技术人员、初级公务人员及外籍留用公务人员另设例外，须结合第四章第六节判定。")

theorem art3_composition_requires_permanent_resident (o : LocalResidentComposedOrgan)
    (pr rules : FactStatus) :
    (art3OrganComposition.expected ⟨o, pr, rules⟩ = .established ↔
      pr = .established ∧ rules = .established) ∧
    (art3OrganComposition.expected ⟨o, pr, rules⟩ = .negated ↔
      pr = .negated ∨ rules = .negated) := by
  cases o <;> exact ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

/-! ## 第 4 条：依法保障澳门居民和其他人的权利和自由 -/

/-- 第 4 条保护的两类权利主体：澳门特别行政区居民与其他人。 -/
@[legal_model, legal_non_action] inductive Art4RightsHolder where
  | macaoResident -- 澳门特别行政区居民
  | otherPerson   -- 其他人
  deriving DecidableEq, Repr

@[legal_model] def art4RightsHolders : LegalModel (List Art4RightsHolder) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 4) "1" "澳门特别行政区依法保障澳门特别行政区居民和其他人的权利和自由。")
    "第4条将权利和自由的依法保障对象同时覆盖澳门特别行政区居民与其他人。"
    "具体权利清单及境外人员适用边界见第三章第24至43条。"
    [.macaoResident, .otherPerson]

@[legal_model] def art4RightsHoldersMap : LegalModel.EnumerationMapping art4RightsHolders :=
  art4RightsHolders.mapAtoms [
    ("澳门特别行政区居民", .macaoResident),
    ("其他人", .otherPerson)
  ]

/-- 第 4 条权利保障合规核定事实。 -/
@[legal_model] structure Art4ProtectionFacts where
  holder : Art4RightsHolder
  hasLawfulRightOrFreedom : FactStatus
  safeguardedByLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 4 条：不论澳门居民还是其他人，其依法享有的权利和自由均受澳门特区保障。 -/
@[legal_model] def art4RightsSafeguard : LegalModel (Art4ProtectionFacts → FactStatus) :=
  art4RightsHolders.withExpected
    (fun f =>
      if art4RightsHolders.expected.contains f.holder then
        FactStatus.and f.hasLawfulRightOrFreedom f.safeguardedByLaw
      else .negated)
    (conclusion := "澳门居民与其他人依法享有的权利和自由均应获得特区依法保障。")
    (scopeNote := "仅校验总则保障义务，具体限制合法性见第40条第2款。")

theorem art4_safeguard_applies_to_both_holders (h : Art4RightsHolder) (hasR safe : FactStatus) :
    (art4RightsSafeguard.expected ⟨h, hasR, safe⟩ = .established ↔
      hasR = .established ∧ safe = .established) ∧
    (art4RightsSafeguard.expected ⟨h, hasR, safe⟩ = .negated ↔
      hasR = .negated ∨ safe = .negated) := by
  cases h <;> exact ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

/-! ## 第 5 条：五十年不变与原有资本主义制度和生活方式 -/

/-- 第 5 条五十年不变的精确公历届满日：自 `1999-12-20` 起加 50 个公历年（`2049-12-20`）。 -/
@[legal_model] def art5FiftyYearEndDate : LegalModel (Option Ymd) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 5) "1" "澳门特别行政区不实行社会主义的制度和政策，保持原有的资本主义制度和生活方式，五十年不变。")
    "以澳门特别行政区成立日1999-12-20为起算点，五十年不变的公历对年期限届满日为2049-12-20。"
    "采用公历自然年（Ymd.addYearsClamped? 50）刻画法定五十年窗口；50年届满后如何延续属宪制与政策决定，本模型不作推断。"
    (macaoEstablishmentDate.addYearsClamped? 50)

/-- 第 5 条制度符合性核定事实。 -/
@[legal_model] structure Art5SystemContinuityFacts where
  queryDate : Ymd
  noSocialistSystemOrPolicy : FactStatus
  maintainsCapitalistSystemAndLifestyle : FactStatus
  deriving DecidableEq, Repr

/-- 第 5 条：在 1999-12-20 至 2049-12-20 五十年窗口内，须不实行社会主义制度政策并保持原有资本主义制度和生活方式；
无效日期或超出五十年窗口的日期返回 `.undetermined`（不越域推定 50 年后改变或不变）。 -/
@[legal_model] def art5SystemContinuity : LegalModel (Art5SystemContinuityFacts → FactStatus) :=
  art5FiftyYearEndDate.withExpected
    (fun f =>
      if !f.queryDate.valid then .undetermined
      else
        match art5FiftyYearEndDate.expected with
        | none => .undetermined
        | some endDate =>
          if macaoEstablishmentDate.le f.queryDate && f.queryDate.le endDate then
            FactStatus.and f.noSocialistSystemOrPolicy f.maintainsCapitalistSystemAndLifestyle
          else .undetermined)
    (conclusion := "在1999-12-20至2049-12-20的五十年公历期间内，澳门特区不实行社会主义制度和政策，保持原有资本主义制度和生活方式；窗外日期不作越域判定。")
    (scopeNote := "严格使用公历精确加年运算；窗外日期保留 `.undetermined` 而非推定变更。")

theorem art5_fifty_year_exact_calendar_end :
    art5FiftyYearEndDate.expected = some ⟨2049, 12, 20⟩ := by
  decide

theorem art5_window_boundary_and_outside_undetermined
    (f : Art5SystemContinuityFacts) (noSoc cap : FactStatus) :
    (f.queryDate.valid = false → art5SystemContinuity.expected f = .undetermined) ∧
    (f.queryDate.valid = true →
      art5SystemContinuity.expected f =
        if macaoEstablishmentDate.le f.queryDate && f.queryDate.le ⟨2049, 12, 20⟩ then
          FactStatus.and f.noSocialistSystemOrPolicy f.maintainsCapitalistSystemAndLifestyle
        else .undetermined) ∧
    (art5SystemContinuity.expected ⟨⟨2049, 12, 20⟩, noSoc, cap⟩ =
      FactStatus.and noSoc cap) ∧
    (art5SystemContinuity.expected ⟨⟨2049, 12, 21⟩, noSoc, cap⟩ = .undetermined) ∧
    (art5SystemContinuity.expected ⟨⟨1999, 12, 19⟩, noSoc, cap⟩ = .undetermined) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hinv
    simp [art5SystemContinuity, LegalModel.withExpected, hinv]
  · intro hval
    have hend : art5FiftyYearEndDate.expected = some ⟨2049, 12, 20⟩ := art5_fifty_year_exact_calendar_end
    simp [art5SystemContinuity, LegalModel.withExpected, hval, hend]
  · cases noSoc <;> cases cap <;> decide
  · cases noSoc <;> cases cap <;> decide
  · cases noSoc <;> cases cap <;> decide

/-! ## 第 6 条：私有财产权的法律保护 -/

/-- 第 6 条私有财产权保护核定事实。 -/
@[legal_model] structure Art6PrivatePropertyFacts where
  isPrivatePropertyRight : FactStatus
  protectedByLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 6 条：澳门特别行政区以法律保护私有财产权。 -/
@[legal_model] def art6PrivatePropertyProtection :
    LegalModel (Art6PrivatePropertyFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 6) "1" "澳门特别行政区以法律保护私有财产权。")
    "属于私有财产权的，澳门特别行政区须以法律予以保护。"
    "私有财产的取得、使用、处置、继承及依法征用补偿细则见第五章第103条。"
    (fun f => whenStatus f.isPrivatePropertyRight f.protectedByLaw .undetermined)
    (externalFacts := ["标的权利是否属私有财产权及是否获得法律保护的核定状态。"])

theorem art6_private_property_requires_legal_protection (p : FactStatus) :
    art6PrivatePropertyProtection.expected ⟨.established, p⟩ = p := by
  rfl

theorem art6_non_private_or_unknown_leaves_undetermined (p : FactStatus) :
    art6PrivatePropertyProtection.expected ⟨.negated, p⟩ = .undetermined ∧
    art6PrivatePropertyProtection.expected ⟨.undetermined, p⟩ = .undetermined := by
  exact ⟨rfl, rfl⟩

/-! ## 第 7 条：土地与自然资源的国家所有及私有土地例外 -/

/-- 第 7 条土地与自然资源权属类别。 -/
@[legal_model, legal_non_action] inductive Art7LandOwnership where
  | stateOwned             -- 属于国家所有
  | preExistingPrivateLand -- 澳门特别行政区成立前已依法确认的私有土地
  deriving DecidableEq, Repr

@[legal_model] def art7LandOwnershipCategories : LegalModel (List Art7LandOwnership) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 7) "1" "澳门特别行政区境内的土地和自然资源，除在澳门特别行政区成立前已依法确认的私有土地外，属于国家所有，由澳门特别行政区政府负责管理、使用、开发、出租或批给个人、法人使用或开发，其收入全部归澳门特别行政区政府支配。")
    "第7条将澳门境内土地和自然资源区分为两类：成立前已依法确认的私有土地，以及其余属于国家所有的土地和自然资源。"
    "对国家所有土地和自然资源的管理、使用、开发、出租或批给权及全额收入支配权均归澳门特别行政区政府。"
    [.stateOwned, .preExistingPrivateLand]

@[legal_model] def art7LandOwnershipMap :
    LegalModel.EnumerationMapping art7LandOwnershipCategories :=
  art7LandOwnershipCategories.mapAtoms [
    ("属于国家所有", .stateOwned),
    ("在澳门特别行政区成立前已依法确认的私有土地", .preExistingPrivateLand)
  ]

/-- 第 7 条国有土地与自然资源管理及收入归属核定事实。 -/
@[legal_model] structure Art7LandRegimeFacts where
  withinMacaoTerritory : FactStatus
  preHandoverLawfullyRecognizedPrivate : FactStatus
  managedBySarGovernment : FactStatus
  allRevenueToSarGovernment : FactStatus
  deriving DecidableEq, Repr

/-- 第 7 条：判断澳门境内土地和自然资源是否依法属于国家所有并由特区政府管理与全额支配收入。
成立前已依法确认的私有土地排除国有归属（返回 `.negated` 表示不属国有土地管理范围，而非违法）。 -/
@[legal_model] def art7StateLandRegime : LegalModel (Art7LandRegimeFacts → FactStatus) :=
  art7LandOwnershipCategories.withExpected
    (fun f =>
      let isStateOwned := unlessException f.withinMacaoTerritory f.preHandoverLawfullyRecognizedPrivate
      FactStatus.all [isStateOwned, f.managedBySarGovernment, f.allRevenueToSarGovernment])
    (conclusion := "位于澳门境内且非成立前依法确认私有土地的土地和自然资源，属于国家所有，须由澳门特区政府负责管理、使用、开发、出租或批给，且收入全部归澳门特区政府支配。")
    (scopeNote := "成立前已依法确认的私有土地适用第6条与第103条私有财产权规则，不归入国有土地收入支配分支。")

theorem art7_state_land_regime_iff (f : Art7LandRegimeFacts) :
    (art7StateLandRegime.expected f = .established ↔
      f.withinMacaoTerritory = .established ∧
      f.preHandoverLawfullyRecognizedPrivate = .negated ∧
      f.managedBySarGovernment = .established ∧
      f.allRevenueToSarGovernment = .established) ∧
    (art7StateLandRegime.expected f = .negated ↔
      f.withinMacaoTerritory = .negated ∨
      f.preHandoverLawfullyRecognizedPrivate = .established ∨
      f.managedBySarGovernment = .negated ∨
      f.allRevenueToSarGovernment = .negated) := by
  constructor
  · simp only [art7StateLandRegime, LegalModel.withExpected, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      unlessException_eq_established_iff, and_assoc]
  · simp only [art7StateLandRegime, LegalModel.withExpected, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      unlessException_eq_negated_iff, or_assoc]

theorem art7_pre_handover_private_land_excluded (w m r : FactStatus) :
    art7StateLandRegime.expected ⟨w, .established, m, r⟩ = .negated := by
  cases w <;> cases m <;> cases r <;> decide

/-! ## 第 8 条：澳门原有法律与规范性文件的保留及两类排除 -/

/-- 第 8 条明列的四类澳门原有规范性文件。 -/
@[legal_model, legal_non_action] inductive PreExistingMacaoNormKind where
  | law                     -- 法律
  | decreeLaw               -- 法令
  | administrativeReg       -- 行政法规
  | otherNormativeDocument  -- 其他规范性文件
  deriving DecidableEq, Repr

@[legal_model] def art8PreExistingNormKinds : LegalModel (List PreExistingMacaoNormKind) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 8) "1" "澳门原有的法律、法令、行政法规和其他规范性文件，除同本法相抵触或经澳门特别行政区的立法机关或其他有关机关依照法定程序作出修改者外，予以保留。")
    "第8条明列澳门原有的法律、法令、行政法规和其他规范性文件四类规范。"
    "四类原有规范原则上予以保留，仅在同本法抵触或经法定程序修改时排除原样保留。"
    [.law, .decreeLaw, .administrativeReg, .otherNormativeDocument]

@[legal_model] def art8PreExistingNormKindsMap :
    LegalModel.EnumerationMapping art8PreExistingNormKinds :=
  art8PreExistingNormKinds.mapAtoms [
    ("法律", .law),
    ("法令", .decreeLaw),
    ("行政法规", .administrativeReg),
    ("其他规范性文件", .otherNormativeDocument)
  ]

/-- 第 8 条原有规范性文件是否原样保留的核定事实。 -/
@[legal_model] structure Art8RetentionFacts where
  kind : PreExistingMacaoNormKind
  existedBeforeHandover : FactStatus
  conflictsWithBasicLaw : FactStatus
  amendedByCompetentOrganPerProcedure : FactStatus
  deriving DecidableEq, Repr

/-- 第 8 条：原有规范予以保留，当且仅当属原有规范且既不同本法抵触、亦未经特区立法机关或其他有关机关依法定程序修改。 -/
@[legal_model] def art8NormRetained : LegalModel (Art8RetentionFacts → FactStatus) :=
  art8PreExistingNormKinds.withExpected
    (fun f =>
      if art8PreExistingNormKinds.expected.contains f.kind then
        let excluded := FactStatus.or f.conflictsWithBasicLaw f.amendedByCompetentOrganPerProcedure
        unlessException f.existedBeforeHandover excluded
      else .negated)
    (conclusion := "澳门原有法律、法令、行政法规和其他规范性文件，除同本法相抵触或经特区有权机关依照法定程序作出修改者外，予以保留。")
    (scopeNote := "同本法抵触的初始宣布及后续发现程序另见第145条第1款。")

theorem art8_retention_iff (k : PreExistingMacaoNormKind) (ex conf am : FactStatus) :
    (art8NormRetained.expected ⟨k, ex, conf, am⟩ = .established ↔
      ex = .established ∧ conf = .negated ∧ am = .negated) ∧
    (art8NormRetained.expected ⟨k, ex, conf, am⟩ = .negated ↔
      ex = .negated ∨ conf = .established ∨ am = .established) := by
  cases k <;> cases ex <;> cases conf <;> cases am <;> decide

theorem art8_conflict_or_amendment_excludes_retention (k : PreExistingMacaoNormKind)
    (ex x : FactStatus) :
    art8NormRetained.expected ⟨k, ex, .established, x⟩ = .negated ∧
    art8NormRetained.expected ⟨k, ex, x, .established⟩ = .negated := by
  cases k <;> cases ex <;> cases x <;> decide

/-! ## 第 9 条：中文与葡文双正式语文 -/

/-- 第 9 条明列适用双正式语文的三类机关。 -/
@[legal_model, legal_non_action] inductive Art9Organ where
  | executiveOrgan   -- 行政机关
  | legislativeOrgan -- 立法机关
  | judicialOrgan    -- 司法机关
  deriving DecidableEq, Repr

/-- 第 9 条明列的两种正式语文。 -/
@[legal_model, legal_non_action] inductive OfficialLanguage where
  | chinese    -- 中文
  | portuguese -- 葡文
  deriving DecidableEq, Repr

@[legal_model] def art9Organs : LegalModel (List Art9Organ) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 9) "1" "澳门特别行政区的行政机关、立法机关和司法机关，除使用中文外，还可使用葡文，葡文也是正式语文。")
    "第9条适用主体覆盖澳门特别行政区的行政机关、立法机关和司法机关三类机关。"
    "三类机关均适用中文与葡文作为正式语文。"
    [.executiveOrgan, .legislativeOrgan, .judicialOrgan]

@[legal_model] def art9OrgansMap : LegalModel.EnumerationMapping art9Organs :=
  art9Organs.mapAtoms [
    ("行政机关", .executiveOrgan),
    ("立法机关", .legislativeOrgan),
    ("司法机关", .judicialOrgan)
  ]

@[legal_model] def art9OfficialLanguages : LegalModel (List OfficialLanguage) :=
  art9Organs.withExpected [.chinese, .portuguese]
    (conclusion := "中文和葡文均为澳门特别行政区行政、立法和司法机关的正式语文。")

@[legal_model] def art9OfficialLanguagesMap :
    LegalModel.EnumerationMapping art9OfficialLanguages :=
  art9OfficialLanguages.mapAtoms [
    ("中文", .chinese),
    ("葡文", .portuguese)
  ]

/-- 第 9 条：行政、立法和司法机关均可使用中文或葡文作为正式语文。 -/
@[legal_model] def art9LanguagePermitted : LegalModel (Art9Organ → OfficialLanguage → Bool) :=
  art9Organs.withExpected
    (fun o lang => art9Organs.expected.contains o && art9OfficialLanguages.expected.contains lang)
    (conclusion := "行政、立法、司法三类机关除使用中文外，均可使用葡文作为正式语文。")

theorem art9_both_official_languages_permitted (o : Art9Organ) (l : OfficialLanguage) :
    art9LanguagePermitted.expected o l = true := by
  cases o <;> cases l <;> rfl

/-! ## 第 10 条：国旗国徽与区旗区徽 -/

/-- 第 10 条第 1 款明列可在澳门特区悬挂和使用的四类旗徽。 -/
@[legal_model, legal_non_action] inductive Art10Insignia where
  | nationalFlag   -- 中华人民共和国国旗
  | nationalEmblem -- 国徽
  | regionalFlag   -- 澳门特别行政区区旗
  | regionalEmblem -- 区徽
  deriving DecidableEq, Repr

@[legal_model] def art10InsigniaList : LegalModel (List Art10Insignia) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 10) "1" "澳门特别行政区除悬挂和使用中华人民共和国国旗和国徽外，还可悬挂和使用澳门特别行政区区旗和区徽。")
    "第10条第1款明列中华人民共和国国旗、国徽以及澳门特别行政区区旗、区徽四类旗徽。"
    "区旗和区徽的图案要素分别由第10条第2款和第3款规定。"
    [.nationalFlag, .nationalEmblem, .regionalFlag, .regionalEmblem]

@[legal_model] def art10InsigniaMap : LegalModel.EnumerationMapping art10InsigniaList :=
  art10InsigniaList.mapAtoms [
    ("中华人民共和国国旗", .nationalFlag),
    ("国徽", .nationalEmblem),
    ("澳门特别行政区区旗", .regionalFlag),
    ("区徽", .regionalEmblem)
  ]

/-- 第 10 条第 2–3 款区旗与区徽图案及文字合规核定事实。 -/
@[legal_model] structure Art10DesignFacts where
  insignia : Art10Insignia
  hasFiveStarsLotusBridgeSea : FactStatus
  isGreenFlag : FactStatus
  hasSurroundingChineseAndPortugueseText : FactStatus
  deriving DecidableEq, Repr

/-- 第 10 条：核验旗徽是否属于法定四类且区旗、区徽符合第 2–3 款法定图案和文字要素。
国旗、国徽的图案规范另见附件三《国旗法》《国徽法》，本模型对国旗/国徽仅确认其法定悬挂使用地位（返回 `.established`）。 -/
@[legal_model] def art10InsigniaConformity : LegalModel (Art10DesignFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 10) "2" "澳门特别行政区的区旗是绘有五星、莲花、大桥、海水图案的绿色旗帜。")
    "区旗须为绘有五星、莲花、大桥、海水图案的绿色旗帜；区徽中间须有上述图案且周围写有“中华人民共和国澳门特别行政区”和葡文“澳门”。"
    "国旗、国徽的具体规格另依附件三实施的《国旗法》《国徽法》判定。"
    (fun f =>
      match f.insignia with
      | .nationalFlag | .nationalEmblem => .established
      | .regionalFlag => FactStatus.and f.hasFiveStarsLotusBridgeSea f.isGreenFlag
      | .regionalEmblem =>
        FactStatus.and f.hasFiveStarsLotusBridgeSea f.hasSurroundingChineseAndPortugueseText)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 10) "1" "澳门特别行政区除悬挂和使用中华人民共和国国旗和国徽外，还可悬挂和使用澳门特别行政区区旗和区徽。")
        "第10条第1款确立国旗国徽与区旗区徽并行悬挂使用制度。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 10) "3" "澳门特别行政区的区徽，中间是五星、莲花、大桥、海水，周围写有“中华人民共和国澳门特别行政区”和葡文“澳门”。")
        "第10条第3款规定区徽图案及中葡双语环绕文字要素。"
    ])

theorem art10_regional_flag_and_emblem_requirements (i : Art10Insignia) (p g t : FactStatus) :
    (art10InsigniaConformity.expected ⟨.regionalFlag, p, g, t⟩ = .established ↔
      p = .established ∧ g = .established) ∧
    (art10InsigniaConformity.expected ⟨.regionalFlag, p, g, t⟩ = .negated ↔
      p = .negated ∨ g = .negated) ∧
    (art10InsigniaConformity.expected ⟨.regionalEmblem, p, g, t⟩ = .established ↔
      p = .established ∧ t = .established) ∧
    (art10InsigniaConformity.expected ⟨.regionalEmblem, p, g, t⟩ = .negated ↔
      p = .negated ∨ t = .negated) ∧
    ((i = .nationalFlag ∨ i = .nationalEmblem) →
      art10InsigniaConformity.expected ⟨i, p, g, t⟩ = .established) := by
  cases i <;> cases p <;> cases g <;> cases t <;> decide

/-! ## 第 11 条：宪法第 31 条依据与基本法最高效力 -/

/-- 第 11 条第 2 款不得同本法相抵触的本地规范性文件合规核定事实。 -/
@[legal_model] structure Art11SupremacyFacts where
  normKind : PreExistingMacaoNormKind
  groundedInBasicLawSystem : FactStatus
  conflictsWithBasicLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 11 条：澳门特区的各项制度和政策以本法为依据，任何法律、法令、行政法规和其他规范性文件均不得同本法相抵触。 -/
@[legal_model] def art11BasicLawSupremacy : LegalModel (Art11SupremacyFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 11) "2" "澳门特别行政区的任何法律、法令、行政法规和其他规范性文件均不得同本法相抵触。")
    "澳门特区制度政策须以本法为依据，且任何本地法律、法令、行政法规和其他规范性文件只要同本法相抵触即不合规。"
    "第11条第1款确立宪法第31条作为特区制度依据，第2款确立本法在澳门特区法律体系中的凌驾地位。"
    (fun f =>
      if art8PreExistingNormKinds.expected.contains f.normKind then
        unlessException f.groundedInBasicLawSystem f.conflictsWithBasicLaw
      else .negated)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 11) "1" "根据中华人民共和国宪法第三十一条，澳门特别行政区的制度和政策，包括社会、经济制度，有关保障居民的基本权利和自由的制度，行政管理、立法和司法方面的制度，以及有关政策，均以本法的规定为依据。")
        "第11条第1款确立各项制度与政策以本法规定为依据。"
    ])

theorem art11_conflict_invalidates_any_local_norm (k : PreExistingMacaoNormKind) (g : FactStatus) :
    art11BasicLawSupremacy.expected ⟨k, g, .established⟩ = .negated := by
  cases k <;> cases g <;> decide

theorem art11_supremacy_iff (k : PreExistingMacaoNormKind) (g c : FactStatus) :
    (art11BasicLawSupremacy.expected ⟨k, g, c⟩ = .established ↔
      g = .established ∧ c = .negated) ∧
    (art11BasicLawSupremacy.expected ⟨k, g, c⟩ = .negated ↔
      g = .negated ∨ c = .established) := by
  cases k <;> cases g <;> cases c <;> decide

end CnLaw.Semantics.Constitutional.MacaoBasicLaw.GeneralPrinciples
