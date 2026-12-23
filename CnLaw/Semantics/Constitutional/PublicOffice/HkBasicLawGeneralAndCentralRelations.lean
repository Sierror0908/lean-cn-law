import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitutional.PublicOffice.HkBasicLawCommon

/-!
# 《中华人民共和国香港特别行政区基本法》总则与中央和香港特别行政区的关系（第1至23条）

- **正式法名**：《中华人民共和国香港特别行政区基本法》（全国目录 `cn_02_017`）
- **版本与施行**：1990 年 4 月 4 日第七届全国人民代表大会第三次会议通过，自 1997 年 7 月 1 日起施行
  （版本键 `1997-07-01`；原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/香港特别行政区基本法`）。
- **已建模条款**：第一章总则（第 1 至 11 条）与第二章中央和香港特别行政区的关系（第 12 至 23 条），共 23 条。
- **阅读导航**：
  1. 第一章总则（第 1 至 11 条）：不可分离地位、高度自治授权、行政立法组成、权利保障、五十年不变精确公历边界、
     私有财产、土地和自然资源国家所有与特区支配、原有法律保留与两项例外、中英文正式语文、国旗国徽与区旗区徽、宪法依据与基本法最高效力；
  2. 第二章中央与特区关系（第 12 至 23 条）：直辖地位、外交与授权对外事务、防务治安与驻军协助例外、中央任命权、
     行政管理权、立法备案与全国人大常委会发回权边界（含第 11 条与第 17 条第 3 款作用域不对称证明）、附件三增减与紧急状态全国性法律实施、
     司法独立与国防外交国家行为证明书双层级机制、中央其他授权、中国公民参与国家事务与全国人大代表选举、
     中央各部门及内地省区市不干预/设机构双批/赴港审批与定居名额、第 23 条七类危害国家安全行为自行立法义务。
- **共用计算口径与边界**：
  - 所有需外部认定的事实与法律评价均采用三态 `CnLaw.Organization.FactStatus`（`established` / `negated` / `undetermined`），
    未查明事实绝不静默塌缩为否定值。
  - 第 5 条“五十年不变”采用 `CnLaw.Kernel.TimePeriod.Ymd.addYearsClamped? 50` 自 `1997-07-01` 精确计算至 `2047-07-01`
    （不含边界日即对应至 `2047-06-30` 满五十年，与第 121 条土地契约 `2047-06-30` 上限形成对照）。
  - 本模块忠实刻画基本法正文规则边界，配套全国人大常委会法律解释（如 1999 年第 22 条第 4 款解释、2011 年第 13 条第 1 款和第 19 条解释）
    在注释与适用边界说明中如实标注，不替代具体个案的司法认定或立法审查决定。
-/

namespace CnLaw.Semantics.Constitutional.HongKongBasicLaw.GeneralAndCentralRelations

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Constitutional.HongKongBasicLaw

/-! ## 第一章 总则（第 1 至 11 条） -/

/-- 第 1 条：不可分离部分与分裂禁止要件。 -/
@[legal_model] structure Art1Facts where
  inHkTerritory : FactStatus
  recognizesInalienablePart : FactStatus
  assertsSeparation : FactStatus
  deriving DecidableEq, Repr

/-- 第 1 条判定结果：`(属于中华人民共和国不可分离部分, 是否符合第1条不可分离原则)`。 -/
@[legal_model] structure Art1Outcome where
  partOfPrc : FactStatus
  conformsToArt1 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1InalienableStatus : LegalModel (Art1Facts → Art1Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 1) "1" "香港特别行政区是中华人民共和国不可分离的部分。")
    "香港特别行政区境内区域构成中华人民共和国不可分离部分，任何主张分离的行为均与第1条相抵触。"
    "仅刻画第1条主权归属与不可分离原则的规范核对边界，不替代具体刑事或宪法责任认定。"
    (fun f =>
      let part := f.inHkTerritory
      let conforms := f.inHkTerritory.not.or (f.recognizesInalienablePart.and f.assertsSeparation.not)
      ⟨part, conforms⟩)
    (externalFacts := ["对象地域是否位于香港特别行政区境内", "行为或主张是否承认不可分离地位", "是否存在分裂或脱离主张"])

theorem art1_separation_violates_inalienability (f : Art1Facts)
    (hterr : f.inHkTerritory = .established) (hsep : f.assertsSeparation = .established) :
    (art1InalienableStatus.expected f).partOfPrc = .established ∧
    (art1InalienableStatus.expected f).conformsToArt1 = .negated := by
  simp [art1InalienableStatus, LegalModel.literal, hterr, hsep, FactStatus.not, fs_and_negated, fs_negated_or]

/-- 第 2 条明列的香港特别行政区高度自治四项权力类别。 -/
@[legal_model, legal_non_action] inductive HksarAutonomyPower where
  | executivePower
  | legislativePower
  | independentJudicialPower
  | finalAdjudicationPower
  deriving DecidableEq, Repr

@[legal_model] def art2AutonomyPowers : LegalModel (List HksarAutonomyPower) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 2) "1"
      "全国人民代表大会授权香港特别行政区依照本法的规定实行高度自治，享有行政管理权、立法权、独立的司法权和终审权。")
    "第2条明列香港特别行政区经全国人民代表大会授权享有的四项高度自治核心权力。"
    "各项权力的具体行使限制分别由本法第二章及第四章各条进一步界定。"
    [.executivePower, .legislativePower, .independentJudicialPower, .finalAdjudicationPower]

@[legal_model] def art2AutonomyPowerTerms : LegalModel.EnumerationMapping art2AutonomyPowers :=
  art2AutonomyPowers.mapAtoms [
    ("行政管理权", .executivePower),
    ("立法权", .legislativePower),
    ("独立的司法权", .independentJudicialPower),
    ("终审权", .finalAdjudicationPower)
  ]

/-- 第 2 条：高度自治权力行使的授权与合基本法边界要件。 -/
@[legal_model] structure Art2Facts where
  power : HksarAutonomyPower
  npcAuthorized : FactStatus
  compliesWithBasicLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2HighAutonomyExercise : LegalModel (Art2Facts → FactStatus) :=
  art2AutonomyPowers.withExpected
    (fun f =>
      let inListedPower := FactStatus.ofBool (art2AutonomyPowers.expected.contains f.power)
      FactStatus.all [inListedPower, f.npcAuthorized, f.compliesWithBasicLaw])
    "香港特别行政区行使行政管理权、立法权、独立司法权或终审权，均源于全国人民代表大会授权并须依照本法规定行使。"
    "仅核对第2条授权来源与合基本法总体要件，不替代对第13、14、17、19条专门限制的逐项核查。"

theorem art2_autonomy_requires_npc_authorization_and_basic_law (f : Art2Facts) :
    art2HighAutonomyExercise.expected f = .established ↔
      f.npcAuthorized = .established ∧ f.compliesWithBasicLaw = .established := by
  have hmem : f.power ∈ art2AutonomyPowers.expected := by
    cases h : f.power <;> decide
  simp [art2HighAutonomyExercise, LegalModel.withExpected, hmem, FactStatus.ofBool,
    FactStatus.all_eq_established_iff]

/-- 第 3 条：行政机关和立法机关由香港永久性居民组成要件。 -/
@[legal_model] structure Art3Facts where
  isExecutiveOrLegislature : FactStatus
  composedOfHkPermanentResidents : FactStatus
  compliesWithBasicLawProvisions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art3Outcome where
  subjectToArt3 : FactStatus
  compositionCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3OrganComposition : LegalModel (Art3Facts → Art3Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 3) "1"
      "香港特别行政区的行政机关和立法机关由香港永久性居民依照本法有关规定组成。")
    "香港特别行政区行政机关与立法机关须由香港永久性居民依照本法有关规定组成。"
    "司法机关及公务人员中的非永久性居民例外另由本法第四章第四节、第六节及第99、101条规定，不在第3条直接限定范围内。"
    (fun f =>
      ⟨f.isExecutiveOrLegislature,
       f.isExecutiveOrLegislature.not.or
         (f.composedOfHkPermanentResidents.and f.compliesWithBasicLawProvisions)⟩)
    (externalFacts := ["目标机构是否属于香港特区行政机关或立法机关", "组成人员是否具备香港永久性居民身份", "是否符合本法第四章及附件有关规定"])

theorem art3_executive_or_legislature_requires_permanent_residents (f : Art3Facts)
    (horg : f.isExecutiveOrLegislature = .established) :
    (art3OrganComposition.expected f).compositionCompliant = .established ↔
      f.composedOfHkPermanentResidents = .established ∧
      f.compliesWithBasicLawProvisions = .established := by
  simp [art3OrganComposition, LegalModel.literal, horg, FactStatus.not, fs_negated_or,
    FactStatus.and_eq_established_iff]

/-- 第 4 条：依法保障香港特区居民和其他人权利自由要件。 -/
@[legal_model] structure Art4Facts where
  isHkResident : FactStatus
  isOtherPersonInHk : FactStatus
  rightRecognizedByLaw : FactStatus
  safeguardedInAccordanceWithLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art4Outcome where
  coveredBeneficiary : FactStatus
  safeguardCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4RightsSafeguard : LegalModel (Art4Facts → Art4Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 4) "1"
      "香港特别行政区依法保障香港特别行政区居民和其他人的权利和自由。")
    "香港特别行政区居民及在港其他人的法定权利和自由均受依法保障。"
    "具体权利目录及非居民差别适用（如第26条选举权）见本法第三章第24至42条。"
    (fun f =>
      let beneficiary := f.isHkResident.or f.isOtherPersonInHk
      let compliant := (beneficiary.and f.rightRecognizedByLaw).not.or f.safeguardedInAccordanceWithLaw
      ⟨beneficiary, compliant⟩)
    (externalFacts := ["主体是否为香港特区居民", "主体是否为在港其他人", "主张权利是否依法成立", "特区机关是否依法予以保障"])

theorem art4_covers_both_residents_and_other_persons (f : Art4Facts)
    (hright : f.rightRecognizedByLaw = .established)
    (hfail : f.safeguardedInAccordanceWithLaw = .negated) :
    (f.isHkResident = .established ∨ f.isOtherPersonInHk = .established) →
      (art4RightsSafeguard.expected f).coveredBeneficiary = .established ∧
      (art4RightsSafeguard.expected f).safeguardCompliant = .negated := by
  intro h
  rcases h with hr | ho
  · simp [art4RightsSafeguard, LegalModel.literal, hr, hright, hfail,
      fs_established_or, FactStatus.established_and, fs_not_established, fs_negated_or]
  · simp [art4RightsSafeguard, LegalModel.literal, ho, hright, hfail,
      fs_or_established, FactStatus.established_and, fs_not_established, fs_negated_or]

/-- 第 5 条：五十年不变公历期限与制度保持要件。 -/
@[legal_model] structure Art5Facts where
  checkDate : Ymd
  practicesSocialistSystemOrPolicy : FactStatus
  maintainsCapitalistSystemAndWayOfLife : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art5Outcome where
  withinFiftyYearPeriod : FactStatus
  compliesWithArt5 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5FiftyYearSystemGuarantee : LegalModel (Art5Facts → Art5Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 5) "1"
      "香港特别行政区不实行社会主义制度和政策，保持原有的资本主义制度和生活方式，五十年不变。")
    "自1997年7月1日起五十年内（公历截至2047年6月30日，即满50周年日2047年7月1日之前），香港特区不实行社会主义制度和政策并保持原有资本主义制度和生活方式。"
    "第5条未规定2047年7月1日及之后的制度安排，故满50周年当日及之后返回未决；日期无效或早于1997-07-01亦保持未决。"
    (fun f =>
      if !f.checkDate.valid || f.checkDate.lt hksarEstablishmentDate then
        ⟨.undetermined, .undetermined⟩
      else
        match hksarEstablishmentDate.addYearsClamped? 50 with
        | none => ⟨.undetermined, .undetermined⟩
        | some horizon =>
          if f.checkDate.lt horizon then
            ⟨.established, f.practicesSocialistSystemOrPolicy.not.and f.maintainsCapitalistSystemAndWayOfLife⟩
          else
            ⟨.negated, .undetermined⟩)
    (assumptions := ["五十年期限以 `CnLaw.Kernel.TimePeriod.Ymd.addYearsClamped? 50` 自 1997-07-01 精确计算至 2047-07-01，以 `[1997-07-01, 2047-07-01)` 对应五十年完整区间。"])
    (externalFacts := ["核查公历日期", "是否在香港特区实行社会主义制度或政策", "是否保持原有资本主义制度和生活方式"])

theorem art5_fifty_year_exact_boundary :
    hksarEstablishmentDate.addYearsClamped? 50 = some ⟨2047, 7, 1⟩ ∧
    (art5FiftyYearSystemGuarantee.expected ⟨⟨2047, 6, 30⟩, .negated, .established⟩) =
      ⟨.established, .established⟩ ∧
    (art5FiftyYearSystemGuarantee.expected ⟨⟨2047, 7, 1⟩, .negated, .established⟩) =
      ⟨.negated, .undetermined⟩ := by
  decide

theorem art5_within_period_forbids_socialist_system (f : Art5Facts)
    (hvalid : f.checkDate.valid = true)
    (hafter : f.checkDate.lt hksarEstablishmentDate = false)
    (hbefore : f.checkDate.lt ⟨2047, 7, 1⟩ = true) :
    (art5FiftyYearSystemGuarantee.expected f).compliesWithArt5 = .established ↔
      f.practicesSocialistSystemOrPolicy = .negated ∧
      f.maintainsCapitalistSystemAndWayOfLife = .established := by
  have h50 : hksarEstablishmentDate.addYearsClamped? 50 = some ⟨2047, 7, 1⟩ := by decide
  simp only [art5FiftyYearSystemGuarantee, LegalModel.literal, hvalid, Bool.not_true,
    Bool.false_or, hafter, Bool.false_eq_true, ↓reduceIte, h50, hbefore,
    FactStatus.and_eq_established_iff]
  cases f.practicesSocialistSystemOrPolicy <;> simp [FactStatus.not]

/-- 第 6 条：依法保护私有财产权要件。 -/
@[legal_model] structure Art6Facts where
  isPrivateProperty : FactStatus
  protectedByLaw : FactStatus
  unlawfullyInfringed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6PrivatePropertyProtection : LegalModel (Art6Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 6) "1" "香港特别行政区依法保护私有财产权。")
    "凡属私有财产权的，香港特区须依法予以保护且不得违法侵害。"
    "依法征用与实际价值补偿细则见第105条，本条仅刻画总则私有财产权保护义务。"
    (fun f => f.isPrivateProperty.not.or (f.protectedByLaw.and f.unlawfullyInfringed.not))
    (externalFacts := ["涉案财产是否属于私有财产权客体", "是否依法受到保护", "是否遭受违法侵害"])

theorem art6_private_property_requires_protection_without_infringement (f : Art6Facts)
    (hpriv : f.isPrivateProperty = .established) :
    art6PrivatePropertyProtection.expected f = .established ↔
      f.protectedByLaw = .established ∧ f.unlawfullyInfringed = .negated := by
  simp only [art6PrivatePropertyProtection, LegalModel.literal, hpriv, fs_not_established,
    fs_negated_or, FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 第 7 条：境内土地与自然资源国家所有、特区管理与收入全归特区支配要件。 -/
@[legal_model] structure Art7Facts where
  inHkTerritory : FactStatus
  stateOwned : FactStatus
  managedOrGrantedByHksarGov : FactStatus
  revenueExclusivelyAtHksarGovDisposal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art7Outcome where
  stateOwnershipRequired : FactStatus
  managementAndRevenueCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7LandAndNaturalResources : LegalModel (Art7Facts → Art7Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 7) "1"
      "香港特别行政区境内的土地和自然资源属于国家所有，由香港特别行政区政府负责管理、使用、开发、出租或批给个人、法人或团体使用或开发，其收入全归香港特别行政区政府支配。")
    "香港特区境内土地和自然资源归国家所有，但管理、使用、开发、出租或批给权及全部收入支配权归香港特区政府。"
    "原有土地契约承继与地租细则另见第五章第二节第120至123条。"
    (fun f =>
      ⟨f.inHkTerritory,
       f.inHkTerritory.not.or
         (FactStatus.all [f.stateOwned, f.managedOrGrantedByHksarGov, f.revenueExclusivelyAtHksarGovDisposal])⟩)
    (externalFacts := ["土地或自然资源是否位于香港特区境内", "是否确认属国家所有", "是否由香港特区政府负责管理使用开发出租或批给", "相关收入是否全归香港特区政府支配"])

theorem art7_hk_land_requires_state_ownership_and_hksar_disposal (f : Art7Facts)
    (hterr : f.inHkTerritory = .established) :
    (art7LandAndNaturalResources.expected f).managementAndRevenueCompliant = .established ↔
      f.stateOwned = .established ∧
      f.managedOrGrantedByHksarGov = .established ∧
      f.revenueExclusivelyAtHksarGovDisposal = .established := by
  simp [art7LandAndNaturalResources, LegalModel.literal, hterr, FactStatus.not, fs_negated_or,
    FactStatus.all_eq_established_iff]

/-- 第 8 条明列的五类香港原有法律渊源。 -/
@[legal_model, legal_non_action] inductive PreviousHkLawKind where
  | commonLaw
  | rulesOfEquity
  | ordinances
  | subordinateLegislation
  | customaryLaw
  deriving DecidableEq, Repr

@[legal_model] def art8PreviousLawKinds : LegalModel (List PreviousHkLawKind) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 8) "1"
      "香港原有法律，即普通法、衡平法、条例、附属立法和习惯法，除同本法相抵触或经香港特别行政区的立法机关作出修改者外，予以保留。")
    "第8条明列普通法、衡平法、条例、附属立法和习惯法五类香港原有法律，并确立不抵触基本法且未经特区立法机关修改的保留规则。"
    "成立时经全国人大常委会宣布抵触之原有法律不予采用，详见第160条。"
    [.commonLaw, .rulesOfEquity, .ordinances, .subordinateLegislation, .customaryLaw]

@[legal_model] def art8PreviousLawKindTerms : LegalModel.EnumerationMapping art8PreviousLawKinds :=
  art8PreviousLawKinds.mapAtoms [
    ("普通法", .commonLaw),
    ("衡平法", .rulesOfEquity),
    ("条例", .ordinances),
    ("附属立法", .subordinateLegislation),
    ("习惯法", .customaryLaw)
  ]

/-- 第 8 条：香港原有法律保留判定要件。 -/
@[legal_model] structure Art8Facts where
  lawKind : PreviousHkLawKind
  existedBeforeEstablishment : FactStatus
  contravenesBasicLaw : FactStatus
  amendedByHksarLegislature : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8PreviousLawRetention : LegalModel (Art8Facts → FactStatus) :=
  art8PreviousLawKinds.withExpected
    (fun f =>
      let kindListed := FactStatus.ofBool (art8PreviousLawKinds.expected.contains f.lawKind)
      FactStatus.all [kindListed, f.existedBeforeEstablishment, f.contravenesBasicLaw.not,
        f.amendedByHksarLegislature.not])
    "香港原有五类法律在未同基本法抵触且未经香港特区立法机关修改时予以保留；两项例外任一成立即排除原样保留。"
    "仅刻画第8条一般保留条件；与第160条常委会宣布抵触及事后发现抵触程序的衔接另见第160条。"

theorem art8_retention_blocked_by_contravention_or_amendment (f : Art8Facts) :
    art8PreviousLawRetention.expected f = .established ↔
      f.existedBeforeEstablishment = .established ∧
      f.contravenesBasicLaw = .negated ∧
      f.amendedByHksarLegislature = .negated := by
  have hmem : FactStatus.ofBool (art8PreviousLawKinds.expected.contains f.lawKind) = .established := by
    cases f.lawKind <;> decide
  simp only [art8PreviousLawRetention, LegalModel.withExpected, hmem,
    FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, true_and, fs_not_eq_established_iff]

/-- 第 9 条：行政、立法、司法机关中英文正式语文使用要件。 -/
@[legal_model] structure Art9Facts where
  isExecutiveLegOrJudicialOrgan : FactStatus
  usesChinese : FactStatus
  usesEnglish : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9OfficialLanguages : LegalModel (Art9Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 9) "1"
      "香港特别行政区的行政机关、立法机关和司法机关，除使用中文外，还可使用英文，英文也是正式语文。")
    "香港特区行政、立法、司法机关使用中文或英文均属使用正式语文。"
    "不限定特定程序文书须同时出具双语文本，仅确认中英文同具正式语文地位。"
    (fun f => f.isExecutiveLegOrJudicialOrgan.not.or (f.usesChinese.or f.usesEnglish))
    (externalFacts := ["是否属于香港特区行政机关、立法机关或司法机关", "是否使用中文", "是否使用英文"])

theorem art9_chinese_or_english_is_official (f : Art9Facts)
    (horg : f.isExecutiveLegOrJudicialOrgan = .established) :
    art9OfficialLanguages.expected f = .established ↔
      f.usesChinese = .established ∨ f.usesEnglish = .established := by
  simp [art9OfficialLanguages, LegalModel.literal, horg, FactStatus.not, fs_negated_or,
    fs_or_eq_established_iff]

/-- 第 10 条：国旗国徽与区旗区徽使用及规格要件。 -/
@[legal_model] structure Art10Facts where
  displaysNationalFlagAndEmblem : FactStatus
  usesRegionalFlag : FactStatus
  regionalFlagFiveStarBauhiniaRed : FactStatus
  usesRegionalEmblem : FactStatus
  regionalEmblemCenterAndRingTextValid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art10Outcome where
  regionalFlagValid : FactStatus
  regionalEmblemValid : FactStatus
  overallCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10FlagsAndEmblems : LegalModel (Art10Facts → Art10Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 10) "1"
      "香港特别行政区除悬挂中华人民共和国国旗和国徽外，还可使用香港特别行政区区旗和区徽。")
    "香港特区在悬挂国旗国徽之外可使用符合第2、3款法定图案文字规格的区旗与区徽。"
    "具体悬挂场合、升挂礼仪与保护罚则由全国性国旗法国徽法及特区区旗区徽条例规定。"
    (fun f =>
      let flagOk := f.usesRegionalFlag.not.or f.regionalFlagFiveStarBauhiniaRed
      let emblemOk := f.usesRegionalEmblem.not.or f.regionalEmblemCenterAndRingTextValid
      ⟨flagOk, emblemOk, FactStatus.all [f.displaysNationalFlagAndEmblem, flagOk, emblemOk]⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 10) "2" "香港特别行政区的区旗是五星花蕊的紫荆花红旗。")
        "第2款规定区旗的五星花蕊紫荆花红旗法定图案。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 10) "3"
        "香港特别行政区的区徽，中间是五星花蕊的紫荆花，周围写有“中华人民共和国香港特别行政区”和英文“香港”。")
        "第3款规定区徽图案与中英文环绕文字规格。"
    ])
    (externalFacts := ["是否依法悬挂中华人民共和国国旗和国徽", "是否使用特区区旗及其图案是否符合第2款", "是否使用特区区徽及其图案文字是否符合第3款"])

theorem art10_regional_symbols_must_match_spec (f : Art10Facts)
    (huseF : f.usesRegionalFlag = .established) (hbadF : f.regionalFlagFiveStarBauhiniaRed = .negated) :
    (art10FlagsAndEmblems.expected f).regionalFlagValid = .negated ∧
    (art10FlagsAndEmblems.expected f).overallCompliant = .negated := by
  simp [art10FlagsAndEmblems, LegalModel.literal, huseF, hbadF, FactStatus.not, fs_negated_or,
    FactStatus.all, fs_and_negated, fs_negated_and]

/-- 第 11 条：宪法第 31 条依据与特区立法不得同基本法抵触要件。 -/
@[legal_model] structure Art11Facts where
  isHksarSystemOrPolicy : FactStatus
  basedOnBasicLaw : FactStatus
  enactedByHksarLegislature : FactStatus
  contravenesBasicLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art11Outcome where
  systemAndPolicyValid : FactStatus
  legislationValid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11BasicLawSupremacy : LegalModel (Art11Facts → Art11Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 11) "1"
      "根据中华人民共和国宪法第三十一条，香港特别行政区的制度和政策，包括社会、经济制度，有关保障居民的基本权利和自由的制度，行政管理、立法和司法方面的制度，以及有关政策，均以本法的规定为依据。")
    "香港特区的各项制度和政策均以基本法为依据，且香港特区立法机关制定的任何法律均不得同基本法任何条款相抵触。"
    "第11条第2款适用于基本法全法所有条款，宽于第17条第3款全国人大常委会发回权所限定的中央管理事务及中央与特区关系条款。"
    (fun f =>
      ⟨f.isHksarSystemOrPolicy.not.or f.basedOnBasicLaw,
       f.enactedByHksarLegislature.not.or f.contravenesBasicLaw.not⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 11) "2"
        "香港特别行政区立法机关制定的任何法律，均不得同本法相抵触。")
        "第2款确立特区立法不得同基本法相抵触的最高效力红线。"
    ])
    (externalFacts := ["是否属香港特区制度或政策及是否以基本法为依据", "是否由香港特区立法机关制定及是否同基本法相抵触"])

theorem art11_contravening_hksar_law_invalid (f : Art11Facts)
    (henact : f.enactedByHksarLegislature = .established)
    (hcontra : f.contravenesBasicLaw = .established) :
    (art11BasicLawSupremacy.expected f).legislationValid = .negated := by
  simp [art11BasicLawSupremacy, LegalModel.literal, henact, hcontra, FactStatus.not, FactStatus.or]

/-! ## 第二章 中央和香港特别行政区的关系（第 12 至 23 条） -/

/-- 第 12 条：享有高度自治权并直辖于中央人民政府的地方行政区域地位要件。 -/
@[legal_model] structure Art12Facts where
  isLocalAdminRegionOfPrc : FactStatus
  enjoysHighAutonomy : FactStatus
  directlyUnderCpg : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12DirectSubordinationStatus : LegalModel (Art12Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 12) "1"
      "香港特别行政区是中华人民共和国的一个享有高度自治权的地方行政区域，直辖于中央人民政府。")
    "香港特别行政区的宪法定位须同时满足中华人民共和国地方行政区域、享有高度自治权及直辖于中央人民政府三项要素。"
    "不涉及中央人民政府所属各部门及内地省区市的不干预义务（另见第22条）。"
    (fun f => FactStatus.all [f.isLocalAdminRegionOfPrc, f.enjoysHighAutonomy, f.directlyUnderCpg])
    (externalFacts := ["是否为中华人民共和国地方行政区域", "是否享有高度自治权", "是否直辖于中央人民政府"])

theorem art12_three_status_elements_conjunctive (f : Art12Facts) :
    art12DirectSubordinationStatus.expected f = .established ↔
      f.isLocalAdminRegionOfPrc = .established ∧
      f.enjoysHighAutonomy = .established ∧
      f.directlyUnderCpg = .established := by
  simp [art12DirectSubordinationStatus, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 13 条：中央外交管理权与特区授权自行处理对外事务划分要件。 -/
@[legal_model] structure Art13Facts where
  isForeignAffairsConcerningHk : FactStatus
  handledByCpgOrMfaOffice : FactStatus
  isExternalAffairsUnderBasicLaw : FactStatus
  authorizedByCpg : FactStatus
  handledByHksarPerBasicLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art13Outcome where
  foreignAffairsCompliant : FactStatus
  externalAffairsCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13ForeignAndExternalAffairs : LegalModel (Art13Facts → Art13Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 13) "1" "中央人民政府负责管理与香港特别行政区有关的外交事务。")
    "外交事务由中央人民政府负责管理并由外交部驻港机构处理；香港特区仅可在中央授权下依照基本法自行处理有关对外事务。"
    "2011年全国人大常委会关于第13条第1款和第19条的解释进一步确认国家豁免规则属于外交事务范畴，由中央人民政府决定。"
    (fun f =>
      ⟨f.isForeignAffairsConcerningHk.not.or f.handledByCpgOrMfaOffice,
       f.isExternalAffairsUnderBasicLaw.not.or (f.authorizedByCpg.and f.handledByHksarPerBasicLaw)⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 13) "2" "中华人民共和国外交部在香港设立机构处理外交事务。")
        "第2款明确外交部驻港机构处理外交事务。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 13) "3" "中央人民政府授权香港特别行政区依照本法自行处理有关的对外事务。")
        "第3款确立特区对外事务权的中央授权属性与基本法边界。"
    ])
    (externalFacts := ["是否属于外交事务及是否由中央人民政府或外交部驻港机构管理", "是否属于基本法第七章等规定的对外事务、是否获中央授权及是否依基本法办理"])

theorem art13_external_affairs_require_cpg_authorization (f : Art13Facts)
    (hext : f.isExternalAffairsUnderBasicLaw = .established)
    (hnoauth : f.authorizedByCpg = .negated) :
    (art13ForeignAndExternalAffairs.expected f).externalAffairsCompliant = .negated := by
  simp [art13ForeignAndExternalAffairs, LegalModel.literal, hext, hnoauth,
    FactStatus.not, fs_negated_or, fs_negated_and]

/-- 第 14 条：防务、社会治安、驻军不干预与应请求经批准奉命协助、双守法及军费负担要件。 -/
@[legal_model] structure Art14Facts where
  defenceManagedByCpg : FactStatus
  publicOrderManagedByHksarGov : FactStatus
  garrisonIntervenesLocalAffairs : FactStatus
  hksarGovRequestedCpgForOrderOrDisaster : FactStatus
  cpgApprovedAssistance : FactStatus
  cmcOrderedAssistance : FactStatus
  garrisonObeysNationalLaw : FactStatus
  garrisonObeysHksarLaw : FactStatus
  garrisonExpenseBorneByCpg : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art14Outcome where
  competenceSplitCompliant : FactStatus
  lawfulAssistanceAuthorized : FactStatus
  garrisonNonInterferenceCompliant : FactStatus
  garrisonDualComplianceAndFundingOk : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14DefenceAndGarrison : LegalModel (Art14Facts → Art14Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 14) "3"
      "中央人民政府派驻香港特别行政区负责防务的军队不干预香港特别行政区的地方事务。香港特别行政区政府在必要时，可向中央人民政府请求驻军协助维持社会治安和救助灾害。")
    "中央人民政府负责防务并负担驻军费用，香港特区政府负责社会治安；驻军原则上不干预地方事务，仅在特区政府必要时向中央人民政府请求协助维持社会治安或救助灾害、经中央人民政府批准并由中央军事委员会下令派出部队时方构成依法协助；驻军人员须同时遵守全国性法律和香港特区法律。"
    "特区政府提出请求本身并不等同于驻军自行介入授权；依《香港特别行政区驻军法》（`cn_02_030`）第9条、第14条，驻军协助维持社会治安和救助灾害须同时满足特区请求、中央人民政府批准及中央军事委员会命令三项要件，未获批准或未奉命时介入不合规，批准或命令未明时保持未决。"
    (fun f =>
      let lawfulAssist := FactStatus.all [f.hksarGovRequestedCpgForOrderOrDisaster,
        f.cpgApprovedAssistance, f.cmcOrderedAssistance]
      ⟨f.defenceManagedByCpg.and f.publicOrderManagedByHksarGov,
       lawfulAssist,
       f.garrisonIntervenesLocalAffairs.not.or lawfulAssist,
       FactStatus.all [f.garrisonObeysNationalLaw, f.garrisonObeysHksarLaw, f.garrisonExpenseBorneByCpg]⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 14) "1" "中央人民政府负责管理香港特别行政区的防务。")
        "第1款规定防务由中央人民政府管理。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 14) "2" "香港特别行政区政府负责维持香港特别行政区的社会治安。")
        "第2款规定社会治安由特区政府维持。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 14) "4" "驻军人员除须遵守全国性的法律外，还须遵守香港特别行政区的法律。")
        "第4款规定驻军人员双重守法义务。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 14) "5" "驻军费用由中央人民政府负担。")
        "第5款规定驻军费用由中央人民政府负担。"
    ])
    (externalFacts := ["防务与社会治安管理分工状态", "驻军是否介入地方事务，以及特区政府请求协助、中央人民政府批准与中央军委下令三项要件核定结果", "驻军人员守法及军费负担核定结果"])

theorem art14_garrison_intervention_requires_hksar_request (f : Art14Facts)
    (hint : f.garrisonIntervenesLocalAffairs = .established) :
    (art14DefenceAndGarrison.expected f).garrisonNonInterferenceCompliant = .established ↔
      f.hksarGovRequestedCpgForOrderOrDisaster = .established ∧
      f.cpgApprovedAssistance = .established ∧
      f.cmcOrderedAssistance = .established := by
  simp [art14DefenceAndGarrison, LegalModel.literal, hint, FactStatus.not, fs_negated_or,
    FactStatus.all_eq_established_iff]

/-- 第 14 条第 3 款区分“仅提出请求”与“经中央批准并奉军委命令依法协助”：
未介入时合规；介入且仅请求而遭拒批或未奉命时明确不合规；介入且请求成立但批准未明、军委命令未否定时保持未决；三要件齐备时合规。 -/
theorem art14_request_alone_without_approval_or_order_not_compliant (f : Art14Facts) :
    (f.garrisonIntervenesLocalAffairs = .negated →
      (art14DefenceAndGarrison.expected f).garrisonNonInterferenceCompliant = .established) ∧
    (f.garrisonIntervenesLocalAffairs = .established →
      f.hksarGovRequestedCpgForOrderOrDisaster = .established →
      (f.cpgApprovedAssistance = .negated ∨ f.cmcOrderedAssistance = .negated) →
      (art14DefenceAndGarrison.expected f).garrisonNonInterferenceCompliant = .negated) ∧
    (f.garrisonIntervenesLocalAffairs = .established →
      f.hksarGovRequestedCpgForOrderOrDisaster = .established →
      f.cpgApprovedAssistance = .undetermined →
      f.cmcOrderedAssistance ≠ .negated →
      (art14DefenceAndGarrison.expected f).garrisonNonInterferenceCompliant = .undetermined) ∧
    (f.garrisonIntervenesLocalAffairs = .established →
      f.hksarGovRequestedCpgForOrderOrDisaster = .established →
      f.cpgApprovedAssistance = .established →
      f.cmcOrderedAssistance = .established →
      (art14DefenceAndGarrison.expected f).garrisonNonInterferenceCompliant = .established) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hno
    simp [art14DefenceAndGarrison, LegalModel.literal, hno, FactStatus.not, fs_established_or]
  · intro hint hreq hfail
    rcases hfail with hnoapp | hnoord
    · simp [art14DefenceAndGarrison, LegalModel.literal, hint, hreq, hnoapp,
        FactStatus.all, FactStatus.not, fs_negated_or, fs_negated_and, fs_and_negated]
    · simp [art14DefenceAndGarrison, LegalModel.literal, hint, hreq, hnoord,
        FactStatus.all, FactStatus.not, fs_negated_or, fs_negated_and, fs_and_negated]
  · intro hint hreq hund hord
    cases hc : f.cmcOrderedAssistance with
    | negated => exact absurd hc hord
    | established =>
      simp [art14DefenceAndGarrison, LegalModel.literal, hint, hreq, hund, hc,
        FactStatus.all, FactStatus.and, FactStatus.not, FactStatus.or]
    | undetermined =>
      simp [art14DefenceAndGarrison, LegalModel.literal, hint, hreq, hund, hc,
        FactStatus.all, FactStatus.and, FactStatus.not, FactStatus.or]
  · intro hint hreq happ hord
    simp [art14DefenceAndGarrison, LegalModel.literal, hint, hreq, happ, hord,
      FactStatus.all, FactStatus.and, FactStatus.not, FactStatus.or]

/-- 第 15 条：中央人民政府任命行政长官与主要官员要件。 -/
@[legal_model] structure Art15Facts where
  isChiefExecutiveOrPrincipalOfficial : FactStatus
  appointedByCpg : FactStatus
  selectedPerChapter4 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15CpgAppointment : LegalModel (Art15Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 15) "1"
      "中央人民政府依照本法第四章的规定任命香港特别行政区行政长官和行政机关的主要官员。")
    "行政长官与行政机关主要官员的任职须经依照第四章规定产生并由中央人民政府任命。"
    "具体任职资格与提名程序见第44、45、48条第5项及第61条。"
    (fun f => f.isChiefExecutiveOrPrincipalOfficial.not.or (f.appointedByCpg.and f.selectedPerChapter4))
    (externalFacts := ["职务是否为行政长官或行政机关主要官员", "是否获得中央人民政府任命", "产生或提名程序是否符合本法第四章"])

theorem art15_requires_cpg_appointment_and_ch4 (f : Art15Facts)
    (ho : f.isChiefExecutiveOrPrincipalOfficial = .established) :
    art15CpgAppointment.expected f = .established ↔
      f.appointedByCpg = .established ∧ f.selectedPerChapter4 = .established := by
  simp [art15CpgAppointment, LegalModel.literal, ho, FactStatus.not, fs_negated_or,
    FactStatus.and_eq_established_iff]

/-- 第 16 条：香港特别行政区行政管理权要件。 -/
@[legal_model] structure Art16Facts where
  isHksarAdministrativeAffair : FactStatus
  handledAutonomouslyByHksar : FactStatus
  compliesWithBasicLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16AdministrativePower : LegalModel (Art16Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 16) "1"
      "香港特别行政区享有行政管理权，依照本法的有关规定自行处理香港特别行政区的行政事务。")
    "属于香港特区行政事务范围内的事项，由香港特区依照基本法有关规定自行处理。"
    "中央管理的外交与防务事务（第13、14条）不在特区自行处理行政事务范围之内。"
    (fun f => f.isHksarAdministrativeAffair.not.or (f.handledAutonomouslyByHksar.and f.compliesWithBasicLaw))
    (externalFacts := ["事项是否属于香港特区行政事务", "是否由香港特区自行处理", "是否符合基本法有关规定"])

theorem art16_administrative_autonomy_iff (f : Art16Facts)
    (ha : f.isHksarAdministrativeAffair = .established) :
    art16AdministrativePower.expected f = .established ↔
      f.handledAutonomouslyByHksar = .established ∧ f.compliesWithBasicLaw = .established := by
  simp [art16AdministrativePower, LegalModel.literal, ha, FactStatus.not, fs_negated_or,
    FactStatus.and_eq_established_iff]

/-- 第 17 条：立法备案、生效独立性与全国人大常委会发回权边界要件。 -/
@[legal_model] structure Art17Facts where
  enactedByHksarLegislature : FactStatus
  reportedToNpcsc : FactStatus
  consultedBasicLawCommittee : FactStatus
  nonConformCentralOrRelationsProvision : FactStatus
  npcscReturnedWithoutModifying : FactStatus
  hksarLawProvidesRetroactivity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art17Outcome where
  filingRequired : FactStatus
  effectiveBeforeFiling : FactStatus
  npcscReturnAuthorized : FactStatus
  immediatelyInvalidated : FactStatus
  invalidationHasRetroactivity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17LegislativeFilingAndReturn : LegalModel (Art17Facts → Art17Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 17) "3"
      "全国人民代表大会常务委员会在征询其所属的香港特别行政区基本法委员会后，如认为香港特别行政区立法机关制定的任何法律不符合本法关于中央管理的事务及中央和香港特别行政区的关系的条款，可将有关法律发回，但不作修改。经全国人民代表大会常务委员会发回的法律立即失效。该法律的失效，除香港特别行政区的法律另有规定外，无溯及力。")
    "特区立法须报全国人大常委会备案但不影响生效；常委会发回权严格限定于经征询香港基本法委员会且认为不符合中央管理事务或中央与特区关系条款之情形，发回不作修改并立即失效，原则上无溯及力（特区法律另有规定除外）。"
    "发回对象不涵盖仅涉及特区自治范围内条款的抵触争议（与第11条第2款全法不抵触红线存在权限分工不对称，见下方定理 `art11_art17_return_scope_asymmetry`）。"
    (fun f =>
      let returnAuth := FactStatus.all [f.enactedByHksarLegislature, f.consultedBasicLawCommittee,
        f.nonConformCentralOrRelationsProvision]
      let invalidated := returnAuth.and f.npcscReturnedWithoutModifying
      let retro := invalidated.and f.hksarLawProvidesRetroactivity
      ⟨f.enactedByHksarLegislature, f.enactedByHksarLegislature, returnAuth, invalidated, retro⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 17) "1" "香港特别行政区享有立法权。")
        "第1款确认特区享有立法权。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 17) "2"
        "香港特别行政区的立法机关制定的法律须报全国人民代表大会常务委员会备案。备案不影响该法律的生效。")
        "第2款确立备案义务与生效独立性。"
    ])
    (externalFacts := ["是否由香港特区立法机关制定", "是否已报全国人大常委会备案", "常委会是否已征询香港基本法委员会", "是否不符合中央管理事务或中央与特区关系条款", "常委会是否未作修改予以发回", "特区法律是否另规定溯及力"])

/-- 第 11 条第 2 款与第 17 条第 3 款的规范审查分工不对称定理：
当特区立法抵触基本法（仅涉及特区自治范围内条款而不涉及中央管理事务或中央与特区关系条款）时，
该法违反第 11 条第 2 款，但并不落入第 17 条第 3 款全国人大常委会发回权的法定触发范围。
该不对称体现一国两制下中央发回审查与特区本地司法审查的权限分工（待法学复核确认属立法有意制度安排 `constructiveLeave`）。 -/
theorem art11_art17_return_scope_asymmetry
    (f11 : Art11Facts) (f17 : Art17Facts)
    (henact11 : f11.enactedByHksarLegislature = .established)
    (hcontra : f11.contravenesBasicLaw = .established)
    (henact17 : f17.enactedByHksarLegislature = .established)
    (hnonCentral : f17.nonConformCentralOrRelationsProvision = .negated) :
    (art11BasicLawSupremacy.expected f11).legislationValid = .negated ∧
    (art17LegislativeFilingAndReturn.expected f17).npcscReturnAuthorized = .negated := by
  simp [art11BasicLawSupremacy, art17LegislativeFilingAndReturn, LegalModel.literal,
    henact11, hcontra, henact17, hnonCentral, FactStatus.not, fs_negated_or, FactStatus.all,
    fs_and_negated, fs_negated_and]

theorem art17_filing_does_not_block_entry_into_force (f : Art17Facts)
    (henact : f.enactedByHksarLegislature = .established)
    (_hnotfiled : f.reportedToNpcsc = .negated) :
    (art17LegislativeFilingAndReturn.expected f).effectiveBeforeFiling = .established ∧
    (art17LegislativeFilingAndReturn.expected f).filingRequired = .established := by
  simp [art17LegislativeFilingAndReturn, LegalModel.literal, henact]

/-- 第 18 条：特区法律渊源、附件三全国性法律增减与紧急状态实施要件。 -/
@[legal_model] structure Art18Facts where
  isNationalLaw : FactStatus
  listedInAnnexIII : FactStatus
  promulgatedOrLegislatedLocally : FactStatus
  consultedBasicLawCommittee : FactStatus
  consultedHksarGov : FactStatus
  limitedToDefenceForeignOrNonAutonomy : FactStatus
  npcscDeclaredWar : FactStatus
  npcscDeclaredEmergencyDueToUncontrollableTurmoil : FactStatus
  cpgIssuedEmergencyOrder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art18Outcome where
  annexIIIApplicable : FactStatus
  annexIIIAmendmentValid : FactStatus
  emergencyApplicationAuthorized : FactStatus
  nationalLawApplicableInHksar : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18NationalLawAndEmergency : LegalModel (Art18Facts → Art18Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 18) "2"
      "全国性法律除列于本法附件三者外，不在香港特别行政区实施。凡列于本法附件三之法律，由香港特别行政区在当地公布或立法实施。")
    "全国性法律原则上不在香港特区实施，仅两路例外：（一）列入附件三并经当地公布或立法实施（增减附件三须征询基本法委员会与特区政府并限于国防、外交及其他非特区自治范围法律）；（二）经全国人大常委会宣布战争状态或因特区政府不能控制的危及国家统一或安全动乱宣布紧急状态后由中央人民政府发布命令实施。"
    "不涵盖第18条第1款中基本法自身、第8条原有法律及特区立法机关法律（已由第8、11、17条分别刻画）。"
    (fun f =>
      let annexApp := FactStatus.all [f.isNationalLaw, f.listedInAnnexIII, f.promulgatedOrLegislatedLocally]
      let amendOk := FactStatus.all [f.consultedBasicLawCommittee, f.consultedHksarGov,
        f.limitedToDefenceForeignOrNonAutonomy]
      let emergTrigger := f.npcscDeclaredWar.or f.npcscDeclaredEmergencyDueToUncontrollableTurmoil
      let emergApp := FactStatus.all [f.isNationalLaw, emergTrigger, f.cpgIssuedEmergencyOrder]
      ⟨annexApp, amendOk, emergApp, annexApp.or emergApp⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 18) "1"
        "在香港特别行政区实行的法律为本法以及本法第八条规定的香港原有法律和香港特别行政区立法机关制定的法律。")
        "第1款明确在香港特区实行的三类基础法律渊源。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 18) "3"
        "全国人民代表大会常务委员会在征询其所属的香港特别行政区基本法委员会和香港特别行政区政府的意见后，可对列于本法附件三的法律作出增减，任何列入附件三的法律，限于有关国防、外交和其他按本法规定不属于香港特别行政区自治范围的法律。")
        "第3款规定附件三增减的双重征询程序与实质范围限制。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 18) "4"
        "全国人民代表大会常务委员会决定宣布战争状态或因香港特别行政区内发生香港特别行政区政府不能控制的危及国家统一或安全的动乱而决定香港特别行政区进入紧急状态，中央人民政府可发布命令将有关全国性法律在香港特别行政区实施。")
        "第4款规定战争状态或紧急状态下中央人民政府发令实施全国性法律的条件。"
    ])
    (externalFacts := ["规范是否为全国性法律及是否列于附件三", "是否已在港公布或立法实施", "增减附件三前是否征询基本法委员会与特区政府意见及内容是否限于非自治范围", "全国人大常委会是否宣布战争或紧急状态及中央人民政府是否发令"])

theorem art18_non_annex_national_law_blocked_absent_emergency (f : Art18Facts)
    (hnat : f.isNationalLaw = .established)
    (hnoAnnex : f.listedInAnnexIII = .negated)
    (hnoWar : f.npcscDeclaredWar = .negated)
    (hnoEmerg : f.npcscDeclaredEmergencyDueToUncontrollableTurmoil = .negated) :
    (art18NationalLawAndEmergency.expected f).nationalLawApplicableInHksar = .negated := by
  simp [art18NationalLawAndEmergency, LegalModel.literal, hnat, hnoAnnex, hnoWar, hnoEmerg,
    FactStatus.all, fs_negated_and, fs_and_negated, fs_negated_or]

theorem art18_annex_amendment_requires_dual_consultation_and_scope (f : Art18Facts) :
    (art18NationalLawAndEmergency.expected f).annexIIIAmendmentValid = .established ↔
      f.consultedBasicLawCommittee = .established ∧
      f.consultedHksarGov = .established ∧
      f.limitedToDefenceForeignOrNonAutonomy = .established := by
  simp [art18NationalLawAndEmergency, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 19 条：法院审判权边界、国家行为无管辖权及行政长官—中央人民政府双层证明书要件。 -/
@[legal_model] structure Art19Facts where
  isCaseInHksar : FactStatus
  excludedByPreviousSystemRestriction : FactStatus
  involvesActOfStateDefenceOrForeign : FactStatus
  hasFactualQuestionOnActOfState : FactStatus
  ceObtainedCpgCertificateBeforehand : FactStatus
  courtObtainedCeCertificate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art19Outcome where
  courtHasJurisdiction : FactStatus
  ceCertificateValidAndBinding : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19JudicialJurisdictionAndActOfState : LegalModel (Art19Facts → Art19Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 19) "3"
      "香港特别行政区法院对国防、外交等国家行为无管辖权。香港特别行政区法院在审理案件中遇有涉及国防、外交等国家行为的事实问题，应取得行政长官就该等问题发出的证明文件，上述文件对法院有约束力。行政长官在发出证明文件前，须取得中央人民政府的证明书。")
    "香港特区法院原则上对境内一切案件享有审判权，但受原有法律制度和原则限制且对国防、外交等国家行为无管辖权；审理中遇国家行为事实问题须取得对法院具约束力的行政长官证明文件，而行政长官发证前必须先取得中央人民政府证明书。"
    "2011年全国人大常委会解释明确中央人民政府决定国家豁免规则或政策属于第19条第3款所称国家行为。"
    (fun f =>
      let juris := FactStatus.all [f.isCaseInHksar, f.excludedByPreviousSystemRestriction.not,
        f.involvesActOfStateDefenceOrForeign.not]
      let certValid := f.hasFactualQuestionOnActOfState.not.or
        (f.ceObtainedCpgCertificateBeforehand.and f.courtObtainedCeCertificate)
      ⟨juris, certValid⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 19) "1" "香港特别行政区享有独立的司法权和终审权。")
        "第1款确立独立司法权和终审权。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 19) "2"
        "香港特别行政区法院除继续保持香港原有法律制度和原则对法院审判权所作的限制外，对香港特别行政区所有的案件均有审判权。")
        "第2款确立一般审判权及原有制度原则限制例外。"
    ])
    (externalFacts := ["案件是否属香港特区案件", "是否落入原有法律制度和原则对审判权的限制", "是否涉及国防外交等国家行为", "是否涉及国家行为事实问题及行政长官与中央证明书取得顺序"])

theorem art19_act_of_state_bars_jurisdiction_and_requires_two_tier_cert (f : Art19Facts)
    (hact : f.involvesActOfStateDefenceOrForeign = .established)
    (hfact : f.hasFactualQuestionOnActOfState = .established)
    (hnocpg : f.ceObtainedCpgCertificateBeforehand = .negated) :
    (art19JudicialJurisdictionAndActOfState.expected f).courtHasJurisdiction = .negated ∧
    (art19JudicialJurisdictionAndActOfState.expected f).ceCertificateValidAndBinding = .negated := by
  simp [art19JudicialJurisdictionAndActOfState, LegalModel.literal, hact, hfact, hnocpg,
    FactStatus.all, FactStatus.not, fs_and_negated, fs_negated_and, fs_negated_or]

/-- 第 20 条：全国人大、全国人大常委会或中央人民政府另行授予其他权力要件。 -/
@[legal_model] structure Art20Facts where
  grantedByNpc : FactStatus
  grantedByNpcsc : FactStatus
  grantedByCpg : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20OtherCentralGrants : LegalModel (Art20Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 20) "1"
      "香港特别行政区可享有全国人民代表大会和全国人民代表大会常务委员会及中央人民政府授予的其他权力。")
    "香港特区可享有来自全国人民代表大会、全国人民代表大会常务委员会或中央人民政府任一主体依法授予的其他权力。"
    "三类中央机关之间为或关系授权来源；具体授权范围与期限由各具体授权决定界定。"
    (fun f => f.grantedByNpc.or (f.grantedByNpcsc.or f.grantedByCpg))
    (externalFacts := ["是否获全国人大授予", "是否获全国人大常委会授予", "是否获中央人民政府授予"])

theorem art20_any_central_grantor_suffices (f : Art20Facts) :
    art20OtherCentralGrants.expected f = .established ↔
      f.grantedByNpc = .established ∨
      f.grantedByNpcsc = .established ∨
      f.grantedByCpg = .established := by
  simp [art20OtherCentralGrants, LegalModel.literal, fs_or_eq_established_iff]

/-- 第 21 条：香港居民中的中国公民参与国家事务管理与选出全国人大代表要件。 -/
@[legal_model] structure Art21Facts where
  isHkResident : FactStatus
  isChineseCitizen : FactStatus
  electedInHkPerNpcQuotaAndMethod : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art21Outcome where
  eligibleStateAffairsParticipation : FactStatus
  validHkNpcDeputy : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21NpcParticipation : LegalModel (Art21Facts → Art21Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 21) "1"
      "香港特别行政区居民中的中国公民依法参与国家事务的管理。")
    "仅香港特区居民中的中国公民依法参与国家事务管理；香港特区全国人大代表须由该群体在香港依全国人大确定的名额和产生办法选出。"
    "非中国籍香港居民不具第21条项下选出香港全国人大代表的主体资格。"
    (fun f =>
      let base := f.isHkResident.and f.isChineseCitizen
      ⟨base, base.and f.electedInHkPerNpcQuotaAndMethod⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 21) "2"
        "根据全国人民代表大会确定的名额和代表产生办法，由香港特别行政区居民中的中国公民在香港选出香港特别行政区的全国人民代表大会代表，参加最高国家权力机关的工作。")
        "第2款明确代表产生地点、名额和办法来源。"
    ])
    (externalFacts := ["是否为香港特区居民", "是否具有中国公民身份", "是否在港依全国人大确定的名额和办法当选"])

theorem art21_requires_hk_resident_chinese_citizen (f : Art21Facts)
    (hnoncit : f.isChineseCitizen = .negated) :
    (art21NpcParticipation.expected f).eligibleStateAffairsParticipation = .negated ∧
    (art21NpcParticipation.expected f).validHkNpcDeputy = .negated := by
  simp [art21NpcParticipation, LegalModel.literal, hnoncit, fs_and_negated, fs_negated_and]

/-- 第 22 条：中央各部门与省区市不干预、拟设在港机构双批、已在港设立机构持续守法、内地赴港审批及北京办事机构要件。 -/
@[legal_model] structure Art22Facts where
  centralDeptOrProvinceInterferes : FactStatus
  wantsOfficeInHk : FactStatus
  hasEstablishedOfficeInHk : FactStatus
  hksarGovConsentedOffice : FactStatus
  cpgApprovedOffice : FactStatus
  officeAndPersonnelObeyHkLaw : FactStatus
  mainlandPersonEnteringHk : FactStatus
  entryApprovalObtained : FactStatus
  isSettlementEntry : FactStatus
  quotaSetByCpgAfterConsultingHksar : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art22Outcome where
  nonInterferenceCompliant : FactStatus
  hkOfficeSetupApprovalOk : FactStatus
  hkOfficeLawComplianceOk : FactStatus
  hkOfficeSetupAndComplianceOk : FactStatus
  mainlandEntryLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22CentralDepartmentsAndEntry : LegalModel (Art22Facts → Art22Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 22) "2"
      "中央各部门、各省、自治区、直辖市如需在香港特别行政区设立机构，须征得香港特别行政区政府同意并经中央人民政府批准。")
    "中央各部门及各省区市不得干预特区自行管理事务；拟在港设立机构须同时征得特区政府同意并经中央人民政府批准；已在港设立的一切机构及其人员须持续遵守香港法律（仅由实际已设机构触发，不将尚处于拟设审批阶段的机构提前纳入持续守法判定）；中国其他地区人员赴港须办批准手续，定居人数须由中央主管部门征求特区政府意见后确定。"
    "第2款拟设机构双批与第3款已在港设立机构人员持续守法分别独立判定；1999年全国人大常委会解释明确第22条第4款适用于香港永久性居民在内地所生的中国籍子女；第5款另赋予香港特区在北京设立办事机构的权利。"
    (fun f =>
      let setupOk := f.wantsOfficeInHk.not.or
        (f.hksarGovConsentedOffice.and f.cpgApprovedOffice)
      let lawOk := f.hasEstablishedOfficeInHk.not.or f.officeAndPersonnelObeyHkLaw
      let officeOk := setupOk.and lawOk
      let settleGate := f.isSettlementEntry.not.or f.quotaSetByCpgAfterConsultingHksar
      let entryOk := f.mainlandPersonEnteringHk.not.or (f.entryApprovalObtained.and settleGate)
      ⟨f.centralDeptOrProvinceInterferes.not, setupOk, lawOk, officeOk, entryOk⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 22) "1"
        "中央人民政府所属各部门、各省、自治区、直辖市均不得干预香港特别行政区根据本法自行管理的事务。")
        "第1款规定中央各部门及省区市不干预义务。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 22) "3"
        "中央各部门、各省、自治区、直辖市在香港特别行政区设立的一切机构及其人员均须遵守香港特别行政区的法律。")
        "第3款规定驻港机构及人员遵守香港法律义务。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 22) "4"
        "中国其他地区的人进入香港特别行政区须办理批准手续，其中进入香港特别行政区定居的人数由中央人民政府主管部门征求香港特别行政区政府的意见后确定。")
        "第4款规定内地居民赴港批准手续及定居人数征求意见程序。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 22) "5" "香港特别行政区可在北京设立办事机构。")
        "第5款规定香港特区可在北京设立办事机构。"
    ])
    (externalFacts := ["是否存在部门或省区市干预行为", "是否拟在港新设机构、是否已有在港存量机构，以及特区同意、中央批准与机构人员持续守法状态", "是否涉及内地人员入港、是否办理批准手续及定居名额确定程序"])

theorem art22_hk_office_requires_both_consent_and_approval (f : Art22Facts)
    (hwants : f.wantsOfficeInHk = .established) :
    ((art22CentralDepartmentsAndEntry.expected f).hkOfficeSetupApprovalOk = .established ↔
      f.hksarGovConsentedOffice = .established ∧
      f.cpgApprovedOffice = .established) ∧
    ((art22CentralDepartmentsAndEntry.expected f).hkOfficeSetupAndComplianceOk = .established ↔
      f.hksarGovConsentedOffice = .established ∧
      f.cpgApprovedOffice = .established ∧
      (f.hasEstablishedOfficeInHk = .negated ∨ f.officeAndPersonnelObeyHkLaw = .established)) := by
  simp [art22CentralDepartmentsAndEntry, LegalModel.literal, hwants,
    fs_or_eq_established_iff, fs_not_eq_established_iff,
    FactStatus.and_eq_established_iff, and_assoc]

/-- 第 22 条第 3 款存量机构独立守法定理：
即使当前不拟新设机构（`wantsOfficeInHk = .negated`），只要存在已在港设立的存量机构（`hasEstablishedOfficeInHk = .established`），
其机构或人员违反香港法律即直接使守法项与综合项为 `.negated`，守法状态未明则保持 `.undetermined`，守法时为 `.established`。 -/
theorem art22_existing_office_must_obey_hk_law_independently (f : Art22Facts)
    (hnowant : f.wantsOfficeInHk = .negated)
    (hexist : f.hasEstablishedOfficeInHk = .established) :
    (art22CentralDepartmentsAndEntry.expected f).hkOfficeSetupApprovalOk = .established ∧
    (art22CentralDepartmentsAndEntry.expected f).hkOfficeLawComplianceOk = f.officeAndPersonnelObeyHkLaw ∧
    (art22CentralDepartmentsAndEntry.expected f).hkOfficeSetupAndComplianceOk = f.officeAndPersonnelObeyHkLaw := by
  simp [art22CentralDepartmentsAndEntry, LegalModel.literal, hnowant, hexist,
    FactStatus.not, fs_established_or, fs_negated_or, FactStatus.established_and]

/-- 第 22 条拟设阶段与存量机构对照回归：
1. 拟设且尚无存量机构、双批齐备、未来人员守法未定时，设立审批、守法项与综合项均为 `.established`；
2. 拟设缺批准时设立审批与综合项为 `.negated`；
3. 不拟新设但已有存量机构违法时守法项与综合项为 `.negated`，存量机构守法未明时守法项与综合项保持 `.undetermined`。 -/
example :
    let proposedOnly := art22CentralDepartmentsAndEntry.expected
      ⟨.negated, .established, .negated, .established, .established, .undetermined,
       .negated, .negated, .negated, .negated⟩
    let proposedMissingApproval := art22CentralDepartmentsAndEntry.expected
      ⟨.negated, .established, .negated, .established, .negated, .undetermined,
       .negated, .negated, .negated, .negated⟩
    let existingViolating := art22CentralDepartmentsAndEntry.expected
      ⟨.negated, .negated, .established, .negated, .negated, .negated,
       .negated, .negated, .negated, .negated⟩
    let existingUnknown := art22CentralDepartmentsAndEntry.expected
      ⟨.negated, .negated, .established, .negated, .negated, .undetermined,
       .negated, .negated, .negated, .negated⟩
    (proposedOnly.hkOfficeSetupApprovalOk = .established ∧
     proposedOnly.hkOfficeLawComplianceOk = .established ∧
     proposedOnly.hkOfficeSetupAndComplianceOk = .established) ∧
    (proposedMissingApproval.hkOfficeSetupApprovalOk = .negated ∧
     proposedMissingApproval.hkOfficeLawComplianceOk = .established ∧
     proposedMissingApproval.hkOfficeSetupAndComplianceOk = .negated) ∧
    (existingViolating.hkOfficeSetupApprovalOk = .established ∧
     existingViolating.hkOfficeLawComplianceOk = .negated ∧
     existingViolating.hkOfficeSetupAndComplianceOk = .negated) ∧
    (existingUnknown.hkOfficeSetupApprovalOk = .established ∧
     existingUnknown.hkOfficeLawComplianceOk = .undetermined ∧
     existingUnknown.hkOfficeSetupAndComplianceOk = .undetermined) := by
  decide

/-- 第 23 条明列的香港特别行政区应自行立法禁止的七类行为。 -/
@[legal_model, legal_non_action] inductive Art23ProhibitedAct where
  | treason
  | secession
  | sedition
  | subversionAgainstCpg
  | theftOfStateSecrets
  | foreignPoliticalOrgActivityInHk
  | hkPoliticalOrgTiesWithForeignPoliticalOrg
  deriving DecidableEq, Repr

@[legal_model] def art23ProhibitedActs : LegalModel (List Art23ProhibitedAct) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 23) "1"
      "香港特别行政区应自行立法禁止任何叛国、分裂国家、煽动叛乱、颠覆中央人民政府及窃取国家机密的行为，禁止外国的政治性组织或团体在香港特别行政区进行政治活动，禁止香港特别行政区的政治性组织或团体与外国的政治性组织或团体建立联系。")
    "第23条明列香港特区应自行立法禁止的七类危害国家安全行为与政治组织禁令。"
    "国家层面另可依第18条附件三制定维护国家安全全国性法律，本模型仅刻画第23条项下特区自行立法覆盖义务。"
    [.treason, .secession, .sedition, .subversionAgainstCpg, .theftOfStateSecrets,
     .foreignPoliticalOrgActivityInHk, .hkPoliticalOrgTiesWithForeignPoliticalOrg]

@[legal_model] def art23ProhibitedActTerms : LegalModel.EnumerationMapping art23ProhibitedActs :=
  art23ProhibitedActs.mapAtoms [
    ("叛国", .treason),
    ("分裂国家", .secession),
    ("煽动叛乱", .sedition),
    ("颠覆中央人民政府", .subversionAgainstCpg),
    ("窃取国家机密", .theftOfStateSecrets),
    ("外国的政治性组织或团体在香港特别行政区进行政治活动", .foreignPoliticalOrgActivityInHk),
    ("香港特别行政区的政治性组织或团体与外国的政治性组织或团体建立联系", .hkPoliticalOrgTiesWithForeignPoliticalOrg)
  ]

/-- 第 23 条：七类行为本地立法覆盖完备性核验要件。 -/
@[legal_model] structure Art23Facts where
  prohibits : Art23ProhibitedAct → FactStatus

@[legal_model] def art23SelfLegislationDuty : LegalModel (Art23Facts → FactStatus) :=
  art23ProhibitedActs.withExpected
    (fun f => FactStatus.all (art23ProhibitedActs.expected.map f.prohibits))
    "香港特区履行第23条自行立法义务，须对全部七类明列行为均设定本地法律禁止，缺任一类即未完全履行。"
    "不审查具体罪名量刑幅度，仅核对七类法定禁止对象的全覆盖条件。"

theorem art23_all_seven_categories_required (f : Art23Facts) :
    art23SelfLegislationDuty.expected f = .established ↔
      ∀ act : Art23ProhibitedAct, f.prohibits act = .established := by
  simp only [art23SelfLegislationDuty, LegalModel.withExpected, art23ProhibitedActs,
    LegalModel.literal, FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · intro h act
    apply h (f.prohibits act)
    exact ⟨act, by cases act <;> decide, rfl⟩
  · intro h _ ⟨act, _, heq⟩
    rw [← heq]
    exact h act

/-! ## 全输出字段三态普遍刻画定理（覆盖第 1 至 23 条全部输入与输出分量及未决态保真） -/

theorem art1_full_tristate_spec (f : Art1Facts) :
    ((art1InalienableStatus.expected f).partOfPrc = .established ↔ f.inHkTerritory = .established) ∧
    ((art1InalienableStatus.expected f).partOfPrc = .negated ↔ f.inHkTerritory = .negated) ∧
    ((art1InalienableStatus.expected f).conformsToArt1 = .established ↔
      f.inHkTerritory = .negated ∨
        (f.recognizesInalienablePart = .established ∧ f.assertsSeparation = .negated)) ∧
    ((art1InalienableStatus.expected f).conformsToArt1 = .negated ↔
      f.inHkTerritory = .established ∧
        (f.recognizesInalienablePart = .negated ∨ f.assertsSeparation = .established)) := by
  simp [art1InalienableStatus, LegalModel.literal, fs_or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art2_full_tristate_spec (f : Art2Facts) :
    (art2HighAutonomyExercise.expected f = .established ↔
      f.npcAuthorized = .established ∧ f.compliesWithBasicLaw = .established) ∧
    (art2HighAutonomyExercise.expected f = .negated ↔
      f.npcAuthorized = .negated ∨ f.compliesWithBasicLaw = .negated) := by
  have hmem : f.power ∈ art2AutonomyPowers.expected := by cases h : f.power <;> decide
  simp [art2HighAutonomyExercise, LegalModel.withExpected, hmem, FactStatus.ofBool,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

theorem art3_full_tristate_spec (f : Art3Facts) :
    ((art3OrganComposition.expected f).subjectToArt3 = .established ↔
      f.isExecutiveOrLegislature = .established) ∧
    ((art3OrganComposition.expected f).subjectToArt3 = .negated ↔
      f.isExecutiveOrLegislature = .negated) ∧
    ((art3OrganComposition.expected f).compositionCompliant = .established ↔
      f.isExecutiveOrLegislature = .negated ∨
        (f.composedOfHkPermanentResidents = .established ∧ f.compliesWithBasicLawProvisions = .established)) ∧
    ((art3OrganComposition.expected f).compositionCompliant = .negated ↔
      f.isExecutiveOrLegislature = .established ∧
        (f.composedOfHkPermanentResidents = .negated ∨ f.compliesWithBasicLawProvisions = .negated)) := by
  simp [art3OrganComposition, LegalModel.literal, fs_or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art4_full_tristate_spec (f : Art4Facts) :
    ((art4RightsSafeguard.expected f).coveredBeneficiary = .established ↔
      f.isHkResident = .established ∨ f.isOtherPersonInHk = .established) ∧
    ((art4RightsSafeguard.expected f).coveredBeneficiary = .negated ↔
      f.isHkResident = .negated ∧ f.isOtherPersonInHk = .negated) ∧
    ((art4RightsSafeguard.expected f).safeguardCompliant = .established ↔
      ((f.isHkResident = .negated ∧ f.isOtherPersonInHk = .negated) ∨
        f.rightRecognizedByLaw = .negated) ∨
      f.safeguardedInAccordanceWithLaw = .established) ∧
    ((art4RightsSafeguard.expected f).safeguardCompliant = .negated ↔
      ((f.isHkResident = .established ∨ f.isOtherPersonInHk = .established) ∧
        f.rightRecognizedByLaw = .established) ∧
      f.safeguardedInAccordanceWithLaw = .negated) := by
  simp [art4RightsSafeguard, LegalModel.literal, fs_or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art5_full_tristate_spec (f : Art5Facts) :
    ((art5FiftyYearSystemGuarantee.expected f).withinFiftyYearPeriod = .established ↔
      f.checkDate.valid = true ∧ f.checkDate.lt hksarEstablishmentDate = false ∧
      f.checkDate.lt ⟨2047, 7, 1⟩ = true) ∧
    ((art5FiftyYearSystemGuarantee.expected f).withinFiftyYearPeriod = .negated ↔
      f.checkDate.valid = true ∧ f.checkDate.lt hksarEstablishmentDate = false ∧
      f.checkDate.lt ⟨2047, 7, 1⟩ = false) ∧
    ((art5FiftyYearSystemGuarantee.expected f).compliesWithArt5 = .established ↔
      f.checkDate.valid = true ∧ f.checkDate.lt hksarEstablishmentDate = false ∧
      f.checkDate.lt ⟨2047, 7, 1⟩ = true ∧
      f.practicesSocialistSystemOrPolicy = .negated ∧
      f.maintainsCapitalistSystemAndWayOfLife = .established) ∧
    ((art5FiftyYearSystemGuarantee.expected f).compliesWithArt5 = .negated ↔
      f.checkDate.valid = true ∧ f.checkDate.lt hksarEstablishmentDate = false ∧
      f.checkDate.lt ⟨2047, 7, 1⟩ = true ∧
      (f.practicesSocialistSystemOrPolicy = .established ∨
        f.maintainsCapitalistSystemAndWayOfLife = .negated)) := by
  have h50 : hksarEstablishmentDate.addYearsClamped? 50 = some ⟨2047, 7, 1⟩ := by decide
  simp only [art5FiftyYearSystemGuarantee, LegalModel.literal, h50]
  by_cases hv : f.checkDate.valid = true
  · by_cases ha : f.checkDate.lt hksarEstablishmentDate = false
    · by_cases hb : f.checkDate.lt ⟨2047, 7, 1⟩ = true
      · simp [hv, ha, hb, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
          fs_not_eq_established_iff, fs_not_eq_negated_iff]
      · have hb' : f.checkDate.lt ⟨2047, 7, 1⟩ = false := by cases h : f.checkDate.lt ⟨2047, 7, 1⟩ <;> simp_all
        simp [hv, ha, hb']
    · have ha' : f.checkDate.lt hksarEstablishmentDate = true := by
        cases h : f.checkDate.lt hksarEstablishmentDate <;> simp_all
      simp [hv, ha']
  · have hv' : f.checkDate.valid = false := by cases h : f.checkDate.valid <;> simp_all
    simp [hv']

theorem art6_full_tristate_spec (f : Art6Facts) :
    (art6PrivatePropertyProtection.expected f = .established ↔
      f.isPrivateProperty = .negated ∨
        (f.protectedByLaw = .established ∧ f.unlawfullyInfringed = .negated)) ∧
    (art6PrivatePropertyProtection.expected f = .negated ↔
      f.isPrivateProperty = .established ∧
        (f.protectedByLaw = .negated ∨ f.unlawfullyInfringed = .established)) := by
  simp [art6PrivatePropertyProtection, LegalModel.literal, fs_or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art7_full_tristate_spec (f : Art7Facts) :
    ((art7LandAndNaturalResources.expected f).stateOwnershipRequired = .established ↔
      f.inHkTerritory = .established) ∧
    ((art7LandAndNaturalResources.expected f).stateOwnershipRequired = .negated ↔
      f.inHkTerritory = .negated) ∧
    ((art7LandAndNaturalResources.expected f).managementAndRevenueCompliant = .established ↔
      f.inHkTerritory = .negated ∨
        (f.stateOwned = .established ∧ f.managedOrGrantedByHksarGov = .established ∧
          f.revenueExclusivelyAtHksarGovDisposal = .established)) ∧
    ((art7LandAndNaturalResources.expected f).managementAndRevenueCompliant = .negated ↔
      f.inHkTerritory = .established ∧
        (f.stateOwned = .negated ∨ f.managedOrGrantedByHksarGov = .negated ∨
          f.revenueExclusivelyAtHksarGovDisposal = .negated)) := by
  simp [art7LandAndNaturalResources, LegalModel.literal, fs_or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.all_eq_established_iff,
    fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art8_full_tristate_spec (f : Art8Facts) :
    (art8PreviousLawRetention.expected f = .established ↔
      f.existedBeforeEstablishment = .established ∧
      f.contravenesBasicLaw = .negated ∧
      f.amendedByHksarLegislature = .negated) ∧
    (art8PreviousLawRetention.expected f = .negated ↔
      f.existedBeforeEstablishment = .negated ∨
      f.contravenesBasicLaw = .established ∨
      f.amendedByHksarLegislature = .established) := by
  have hmem : f.lawKind ∈ art8PreviousLawKinds.expected := by cases h : f.lawKind <;> decide
  simp [art8PreviousLawRetention, LegalModel.withExpected, hmem, FactStatus.ofBool,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art9_full_tristate_spec (f : Art9Facts) :
    (art9OfficialLanguages.expected f = .established ↔
      f.isExecutiveLegOrJudicialOrgan = .negated ∨
      f.usesChinese = .established ∨ f.usesEnglish = .established) ∧
    (art9OfficialLanguages.expected f = .negated ↔
      f.isExecutiveLegOrJudicialOrgan = .established ∧
      f.usesChinese = .negated ∧ f.usesEnglish = .negated) := by
  simp [art9OfficialLanguages, LegalModel.literal, fs_or_eq_established_iff,
    FactStatus.or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art10_full_tristate_spec (f : Art10Facts) :
    ((art10FlagsAndEmblems.expected f).regionalFlagValid = .established ↔
      f.usesRegionalFlag = .negated ∨ f.regionalFlagFiveStarBauhiniaRed = .established) ∧
    ((art10FlagsAndEmblems.expected f).regionalFlagValid = .negated ↔
      f.usesRegionalFlag = .established ∧ f.regionalFlagFiveStarBauhiniaRed = .negated) ∧
    ((art10FlagsAndEmblems.expected f).regionalEmblemValid = .established ↔
      f.usesRegionalEmblem = .negated ∨ f.regionalEmblemCenterAndRingTextValid = .established) ∧
    ((art10FlagsAndEmblems.expected f).regionalEmblemValid = .negated ↔
      f.usesRegionalEmblem = .established ∧ f.regionalEmblemCenterAndRingTextValid = .negated) ∧
    ((art10FlagsAndEmblems.expected f).overallCompliant = .established ↔
      f.displaysNationalFlagAndEmblem = .established ∧
      (f.usesRegionalFlag = .negated ∨ f.regionalFlagFiveStarBauhiniaRed = .established) ∧
      (f.usesRegionalEmblem = .negated ∨ f.regionalEmblemCenterAndRingTextValid = .established)) ∧
    ((art10FlagsAndEmblems.expected f).overallCompliant = .negated ↔
      f.displaysNationalFlagAndEmblem = .negated ∨
      (f.usesRegionalFlag = .established ∧ f.regionalFlagFiveStarBauhiniaRed = .negated) ∨
      (f.usesRegionalEmblem = .established ∧ f.regionalEmblemCenterAndRingTextValid = .negated)) := by
  simp [art10FlagsAndEmblems, LegalModel.literal, fs_or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.all_eq_established_iff,
    fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art11_full_tristate_spec (f : Art11Facts) :
    ((art11BasicLawSupremacy.expected f).systemAndPolicyValid = .established ↔
      f.isHksarSystemOrPolicy = .negated ∨ f.basedOnBasicLaw = .established) ∧
    ((art11BasicLawSupremacy.expected f).systemAndPolicyValid = .negated ↔
      f.isHksarSystemOrPolicy = .established ∧ f.basedOnBasicLaw = .negated) ∧
    ((art11BasicLawSupremacy.expected f).legislationValid = .established ↔
      f.enactedByHksarLegislature = .negated ∨ f.contravenesBasicLaw = .negated) ∧
    ((art11BasicLawSupremacy.expected f).legislationValid = .negated ↔
      f.enactedByHksarLegislature = .established ∧ f.contravenesBasicLaw = .established) := by
  simp [art11BasicLawSupremacy, LegalModel.literal, fs_or_eq_established_iff,
    FactStatus.or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art12_full_tristate_spec (f : Art12Facts) :
    (art12DirectSubordinationStatus.expected f = .established ↔
      f.isLocalAdminRegionOfPrc = .established ∧
      f.enjoysHighAutonomy = .established ∧
      f.directlyUnderCpg = .established) ∧
    (art12DirectSubordinationStatus.expected f = .negated ↔
      f.isLocalAdminRegionOfPrc = .negated ∨
      f.enjoysHighAutonomy = .negated ∨
      f.directlyUnderCpg = .negated) := by
  simp [art12DirectSubordinationStatus, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

theorem art13_full_tristate_spec (f : Art13Facts) :
    ((art13ForeignAndExternalAffairs.expected f).foreignAffairsCompliant = .established ↔
      f.isForeignAffairsConcerningHk = .negated ∨ f.handledByCpgOrMfaOffice = .established) ∧
    ((art13ForeignAndExternalAffairs.expected f).foreignAffairsCompliant = .negated ↔
      f.isForeignAffairsConcerningHk = .established ∧ f.handledByCpgOrMfaOffice = .negated) ∧
    ((art13ForeignAndExternalAffairs.expected f).externalAffairsCompliant = .established ↔
      f.isExternalAffairsUnderBasicLaw = .negated ∨
        (f.authorizedByCpg = .established ∧ f.handledByHksarPerBasicLaw = .established)) ∧
    ((art13ForeignAndExternalAffairs.expected f).externalAffairsCompliant = .negated ↔
      f.isExternalAffairsUnderBasicLaw = .established ∧
        (f.authorizedByCpg = .negated ∨ f.handledByHksarPerBasicLaw = .negated)) := by
  simp [art13ForeignAndExternalAffairs, LegalModel.literal, fs_or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art14_full_tristate_spec (f : Art14Facts) :
    ((art14DefenceAndGarrison.expected f).competenceSplitCompliant = .established ↔
      f.defenceManagedByCpg = .established ∧ f.publicOrderManagedByHksarGov = .established) ∧
    ((art14DefenceAndGarrison.expected f).competenceSplitCompliant = .negated ↔
      f.defenceManagedByCpg = .negated ∨ f.publicOrderManagedByHksarGov = .negated) ∧
    ((art14DefenceAndGarrison.expected f).lawfulAssistanceAuthorized = .established ↔
      f.hksarGovRequestedCpgForOrderOrDisaster = .established ∧
      f.cpgApprovedAssistance = .established ∧
      f.cmcOrderedAssistance = .established) ∧
    ((art14DefenceAndGarrison.expected f).lawfulAssistanceAuthorized = .negated ↔
      f.hksarGovRequestedCpgForOrderOrDisaster = .negated ∨
      f.cpgApprovedAssistance = .negated ∨
      f.cmcOrderedAssistance = .negated) ∧
    ((art14DefenceAndGarrison.expected f).garrisonNonInterferenceCompliant = .established ↔
      f.garrisonIntervenesLocalAffairs = .negated ∨
      (f.hksarGovRequestedCpgForOrderOrDisaster = .established ∧
       f.cpgApprovedAssistance = .established ∧
       f.cmcOrderedAssistance = .established)) ∧
    ((art14DefenceAndGarrison.expected f).garrisonNonInterferenceCompliant = .negated ↔
      f.garrisonIntervenesLocalAffairs = .established ∧
      (f.hksarGovRequestedCpgForOrderOrDisaster = .negated ∨
       f.cpgApprovedAssistance = .negated ∨
       f.cmcOrderedAssistance = .negated)) ∧
    ((art14DefenceAndGarrison.expected f).garrisonDualComplianceAndFundingOk = .established ↔
      f.garrisonObeysNationalLaw = .established ∧ f.garrisonObeysHksarLaw = .established ∧
      f.garrisonExpenseBorneByCpg = .established) ∧
    ((art14DefenceAndGarrison.expected f).garrisonDualComplianceAndFundingOk = .negated ↔
      f.garrisonObeysNationalLaw = .negated ∨ f.garrisonObeysHksarLaw = .negated ∨
      f.garrisonExpenseBorneByCpg = .negated) := by
  simp [art14DefenceAndGarrison, LegalModel.literal, fs_or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art15_full_tristate_spec (f : Art15Facts) :
    (art15CpgAppointment.expected f = .established ↔
      f.isChiefExecutiveOrPrincipalOfficial = .negated ∨
        (f.appointedByCpg = .established ∧ f.selectedPerChapter4 = .established)) ∧
    (art15CpgAppointment.expected f = .negated ↔
      f.isChiefExecutiveOrPrincipalOfficial = .established ∧
        (f.appointedByCpg = .negated ∨ f.selectedPerChapter4 = .negated)) := by
  simp [art15CpgAppointment, LegalModel.literal, fs_or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art16_full_tristate_spec (f : Art16Facts) :
    (art16AdministrativePower.expected f = .established ↔
      f.isHksarAdministrativeAffair = .negated ∨
        (f.handledAutonomouslyByHksar = .established ∧ f.compliesWithBasicLaw = .established)) ∧
    (art16AdministrativePower.expected f = .negated ↔
      f.isHksarAdministrativeAffair = .established ∧
        (f.handledAutonomouslyByHksar = .negated ∨ f.compliesWithBasicLaw = .negated)) := by
  simp [art16AdministrativePower, LegalModel.literal, fs_or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art17_full_tristate_spec (f : Art17Facts) :
    ((art17LegislativeFilingAndReturn.expected f).filingRequired = f.enactedByHksarLegislature) ∧
    ((art17LegislativeFilingAndReturn.expected f).effectiveBeforeFiling = f.enactedByHksarLegislature) ∧
    ((art17LegislativeFilingAndReturn.expected f).npcscReturnAuthorized = .established ↔
      f.enactedByHksarLegislature = .established ∧ f.consultedBasicLawCommittee = .established ∧
      f.nonConformCentralOrRelationsProvision = .established) ∧
    ((art17LegislativeFilingAndReturn.expected f).npcscReturnAuthorized = .negated ↔
      f.enactedByHksarLegislature = .negated ∨ f.consultedBasicLawCommittee = .negated ∨
      f.nonConformCentralOrRelationsProvision = .negated) ∧
    ((art17LegislativeFilingAndReturn.expected f).immediatelyInvalidated = .established ↔
      (f.enactedByHksarLegislature = .established ∧ f.consultedBasicLawCommittee = .established ∧
        f.nonConformCentralOrRelationsProvision = .established) ∧
      f.npcscReturnedWithoutModifying = .established) ∧
    ((art17LegislativeFilingAndReturn.expected f).immediatelyInvalidated = .negated ↔
      (f.enactedByHksarLegislature = .negated ∨ f.consultedBasicLawCommittee = .negated ∨
        f.nonConformCentralOrRelationsProvision = .negated) ∨
      f.npcscReturnedWithoutModifying = .negated) ∧
    ((art17LegislativeFilingAndReturn.expected f).invalidationHasRetroactivity = .established ↔
      ((f.enactedByHksarLegislature = .established ∧ f.consultedBasicLawCommittee = .established ∧
        f.nonConformCentralOrRelationsProvision = .established) ∧
        f.npcscReturnedWithoutModifying = .established) ∧
      f.hksarLawProvidesRetroactivity = .established) ∧
    ((art17LegislativeFilingAndReturn.expected f).invalidationHasRetroactivity = .negated ↔
      ((f.enactedByHksarLegislature = .negated ∨ f.consultedBasicLawCommittee = .negated ∨
        f.nonConformCentralOrRelationsProvision = .negated) ∨
        f.npcscReturnedWithoutModifying = .negated) ∨
      f.hksarLawProvidesRetroactivity = .negated) := by
  simp [art17LegislativeFilingAndReturn, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

theorem art18_full_tristate_spec (f : Art18Facts) :
    ((art18NationalLawAndEmergency.expected f).annexIIIApplicable = .established ↔
      f.isNationalLaw = .established ∧ f.listedInAnnexIII = .established ∧
      f.promulgatedOrLegislatedLocally = .established) ∧
    ((art18NationalLawAndEmergency.expected f).annexIIIApplicable = .negated ↔
      f.isNationalLaw = .negated ∨ f.listedInAnnexIII = .negated ∨
      f.promulgatedOrLegislatedLocally = .negated) ∧
    ((art18NationalLawAndEmergency.expected f).annexIIIAmendmentValid = .established ↔
      f.consultedBasicLawCommittee = .established ∧ f.consultedHksarGov = .established ∧
      f.limitedToDefenceForeignOrNonAutonomy = .established) ∧
    ((art18NationalLawAndEmergency.expected f).annexIIIAmendmentValid = .negated ↔
      f.consultedBasicLawCommittee = .negated ∨ f.consultedHksarGov = .negated ∨
      f.limitedToDefenceForeignOrNonAutonomy = .negated) ∧
    ((art18NationalLawAndEmergency.expected f).emergencyApplicationAuthorized = .established ↔
      f.isNationalLaw = .established ∧
      (f.npcscDeclaredWar = .established ∨ f.npcscDeclaredEmergencyDueToUncontrollableTurmoil = .established) ∧
      f.cpgIssuedEmergencyOrder = .established) ∧
    ((art18NationalLawAndEmergency.expected f).emergencyApplicationAuthorized = .negated ↔
      f.isNationalLaw = .negated ∨
      (f.npcscDeclaredWar = .negated ∧ f.npcscDeclaredEmergencyDueToUncontrollableTurmoil = .negated) ∨
      f.cpgIssuedEmergencyOrder = .negated) ∧
    ((art18NationalLawAndEmergency.expected f).nationalLawApplicableInHksar =
      (art18NationalLawAndEmergency.expected f).annexIIIApplicable.or
        (art18NationalLawAndEmergency.expected f).emergencyApplicationAuthorized) := by
  simp [art18NationalLawAndEmergency, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art19_full_tristate_spec (f : Art19Facts) :
    ((art19JudicialJurisdictionAndActOfState.expected f).courtHasJurisdiction = .established ↔
      f.isCaseInHksar = .established ∧ f.excludedByPreviousSystemRestriction = .negated ∧
      f.involvesActOfStateDefenceOrForeign = .negated) ∧
    ((art19JudicialJurisdictionAndActOfState.expected f).courtHasJurisdiction = .negated ↔
      f.isCaseInHksar = .negated ∨ f.excludedByPreviousSystemRestriction = .established ∨
      f.involvesActOfStateDefenceOrForeign = .established) ∧
    ((art19JudicialJurisdictionAndActOfState.expected f).ceCertificateValidAndBinding = .established ↔
      f.hasFactualQuestionOnActOfState = .negated ∨
        (f.ceObtainedCpgCertificateBeforehand = .established ∧ f.courtObtainedCeCertificate = .established)) ∧
    ((art19JudicialJurisdictionAndActOfState.expected f).ceCertificateValidAndBinding = .negated ↔
      f.hasFactualQuestionOnActOfState = .established ∧
        (f.ceObtainedCpgCertificateBeforehand = .negated ∨ f.courtObtainedCeCertificate = .negated)) := by
  simp [art19JudicialJurisdictionAndActOfState, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art20_full_tristate_spec (f : Art20Facts) :
    (art20OtherCentralGrants.expected f = .established ↔
      f.grantedByNpc = .established ∨ f.grantedByNpcsc = .established ∨ f.grantedByCpg = .established) ∧
    (art20OtherCentralGrants.expected f = .negated ↔
      f.grantedByNpc = .negated ∧ f.grantedByNpcsc = .negated ∧ f.grantedByCpg = .negated) := by
  simp [art20OtherCentralGrants, LegalModel.literal,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art21_full_tristate_spec (f : Art21Facts) :
    ((art21NpcParticipation.expected f).eligibleStateAffairsParticipation = .established ↔
      f.isHkResident = .established ∧ f.isChineseCitizen = .established) ∧
    ((art21NpcParticipation.expected f).eligibleStateAffairsParticipation = .negated ↔
      f.isHkResident = .negated ∨ f.isChineseCitizen = .negated) ∧
    ((art21NpcParticipation.expected f).validHkNpcDeputy = .established ↔
      (f.isHkResident = .established ∧ f.isChineseCitizen = .established) ∧
      f.electedInHkPerNpcQuotaAndMethod = .established) ∧
    ((art21NpcParticipation.expected f).validHkNpcDeputy = .negated ↔
      (f.isHkResident = .negated ∨ f.isChineseCitizen = .negated) ∨
      f.electedInHkPerNpcQuotaAndMethod = .negated) := by
  simp [art21NpcParticipation, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

theorem art22_full_tristate_spec (f : Art22Facts) :
    ((art22CentralDepartmentsAndEntry.expected f).nonInterferenceCompliant = .established ↔
      f.centralDeptOrProvinceInterferes = .negated) ∧
    ((art22CentralDepartmentsAndEntry.expected f).nonInterferenceCompliant = .negated ↔
      f.centralDeptOrProvinceInterferes = .established) ∧
    ((art22CentralDepartmentsAndEntry.expected f).hkOfficeSetupApprovalOk = .established ↔
      f.wantsOfficeInHk = .negated ∨
        (f.hksarGovConsentedOffice = .established ∧ f.cpgApprovedOffice = .established)) ∧
    ((art22CentralDepartmentsAndEntry.expected f).hkOfficeSetupApprovalOk = .negated ↔
      f.wantsOfficeInHk = .established ∧
        (f.hksarGovConsentedOffice = .negated ∨ f.cpgApprovedOffice = .negated)) ∧
    ((art22CentralDepartmentsAndEntry.expected f).hkOfficeLawComplianceOk = .established ↔
      f.hasEstablishedOfficeInHk = .negated ∨
        f.officeAndPersonnelObeyHkLaw = .established) ∧
    ((art22CentralDepartmentsAndEntry.expected f).hkOfficeLawComplianceOk = .negated ↔
      f.hasEstablishedOfficeInHk = .established ∧
        f.officeAndPersonnelObeyHkLaw = .negated) ∧
    ((art22CentralDepartmentsAndEntry.expected f).hkOfficeSetupAndComplianceOk =
      (art22CentralDepartmentsAndEntry.expected f).hkOfficeSetupApprovalOk.and
        (art22CentralDepartmentsAndEntry.expected f).hkOfficeLawComplianceOk) ∧
    ((art22CentralDepartmentsAndEntry.expected f).mainlandEntryLawful = .established ↔
      f.mainlandPersonEnteringHk = .negated ∨
        (f.entryApprovalObtained = .established ∧
          (f.isSettlementEntry = .negated ∨ f.quotaSetByCpgAfterConsultingHksar = .established))) ∧
    ((art22CentralDepartmentsAndEntry.expected f).mainlandEntryLawful = .negated ↔
      f.mainlandPersonEnteringHk = .established ∧
        (f.entryApprovalObtained = .negated ∨
          (f.isSettlementEntry = .established ∧ f.quotaSetByCpgAfterConsultingHksar = .negated))) := by
  simp [art22CentralDepartmentsAndEntry, LegalModel.literal,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

theorem art23_full_tristate_spec (f : Art23Facts) :
    (art23SelfLegislationDuty.expected f = .established ↔
      ∀ act : Art23ProhibitedAct, f.prohibits act = .established) ∧
    (art23SelfLegislationDuty.expected f = .negated ↔
      ∃ act : Art23ProhibitedAct, f.prohibits act = .negated) := by
  refine ⟨art23_all_seven_categories_required f, ?_⟩
  simp only [art23SelfLegislationDuty, LegalModel.withExpected, art23ProhibitedActs,
    LegalModel.literal, fs_all_eq_negated_iff, List.mem_map]
  constructor
  · rintro ⟨_, ⟨act, _, rfl⟩, hneg⟩
    exact ⟨act, hneg⟩
  · rintro ⟨act, hneg⟩
    exact ⟨f.prohibits act, ⟨act, by cases act <;> decide, rfl⟩, hneg⟩

/-! ## 匿名临界回归样例 -/

example : (art1InalienableStatus.expected ⟨.established, .established, .negated⟩).conformsToArt1 = .established := by decide
example : (art1InalienableStatus.expected ⟨.established, .undetermined, .negated⟩).conformsToArt1 = .undetermined := by decide
example : (art18NationalLawAndEmergency.expected
    ⟨.established, .established, .established, .established, .established, .established,
     .negated, .negated, .negated⟩).nationalLawApplicableInHksar = .established := by decide
example : (art22CentralDepartmentsAndEntry.expected
    ⟨.negated, .established, .negated, .established, .undetermined, .established,
     .negated, .negated, .negated, .negated⟩).hkOfficeSetupAndComplianceOk = .undetermined := by decide
example : (art22CentralDepartmentsAndEntry.expected
    ⟨.negated, .negated, .established, .established, .established, .negated,
     .negated, .negated, .negated, .negated⟩).hkOfficeSetupAndComplianceOk = .negated := by decide

end CnLaw.Semantics.Constitutional.HongKongBasicLaw.GeneralAndCentralRelations
