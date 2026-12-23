import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers

/-!
# 《中华人民共和国香港特别行政区维护国家安全法》总则与香港特区维护国家安全职责及机构（第 1–19 条）

- 正式法名：《中华人民共和国香港特别行政区维护国家安全法》（全国目录 `cn_02_047`）
- 版本与生效：2020 年 6 月 30 日第十三届全国人民代表大会常务委员会第二十次会议通过，同日公布施行（香港刊宪 2020 年第 136 号法律公告，2020-06-30 23 时起施行）
  （官方全文见中国人大网 `http://www.npc.gov.cn/npc/c2/c30834/202007/t20200701_306793.html`，固定镜像 `lexifina/china-law@8cfb75cf/法律/香港特别行政区维护国家安全法`）
- 已建模条款：第一章总则（第 1–6 条）与第二章香港特别行政区维护国家安全的职责和机构（第 7–19 条），共 19 条；与既有 `JurisdictionAndProcedure.lean`（第 36–42、44、46–47、55–57、62、66 条）零重叠。
- 阅读导航：
  1. 立法目的、基本法根本性条款红线、三级宪制责任、人权保障、罪刑法定/无罪推定/一事不再理与公职宣誓确认（第 1–6 条）
  2. 基本法第 23 条立法、执法司法执行、学校社团媒体网络监管教育与行政长官年度/特定事项报告（第 7–11 条）
  3. 维护国家安全委员会（10 人法定组成、秘书长任命、三项职责、不受干涉/不公开/不受司法复核三重屏障、国家安全事务顾问列席）与警务处国安部门、律政司国安检控部门、专项经费及年度立法会报告（第 12–19 条）
  4. 跨条文任免程序对照：第 16 条第 2 款与第 18 条第 2 款部门负责人须行政长官任命前书面征求驻港国安公署意见，而第 18 条第 1 款部门检控官须律政司长征得国安委同意后任命。
- 共用计算口径与边界：
  - 所有需外部认定的事实均采用三态 `CnLaw.Organization.FactStatus`，各条定理同步刻画 `= .established` 与 `= .negated` 充要条件以数学锁定 `.undetermined` 不塌缩。
  - 第 14 条模型按 2020-06-30 法律原文绑定，并在 `scopeNote` 中注明 2022 年 12 月 30 日全国人大常委会关于第 14 条和第 47 条的解释（就海外律师担任辩护人/诉讼代理人未取得证明书时由国安委依第 14 条作出判断和决定）。
-/

namespace CnLaw.Semantics.Constitutional.HongKongNationalSecurity.GeneralAndOrgans

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.LawSource

/-! ## 三值逻辑辅助引理 -/

@[legal_auxiliary "三值列表合取为 negated 的充要条件（数学锁定 undetermined 不塌缩）"]
private theorem all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, List.mem_cons, exists_eq_or_imp]
    rw [← all_eq_negated_iff xs]
    cases x <;> cases FactStatus.all xs <;> simp [FactStatus.and]

@[legal_auxiliary "三值二元合取为 negated 的充要条件"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值二元析取为 established 的充要条件"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定为 established 的充要条件"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值否定为 negated 的充要条件"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-! ## 一、总则：宪制地位、人权保障、刑事法治原则与公职宣誓（第 1–6 条） -/

/-- 第 1 条明列的四类危害国家安全犯罪。 -/
@[legal_model, legal_non_action] inductive NslOffenceCategory where
  | secession
  | subversion
  | terroristActivities
  | collusionWithForeignForces
  deriving DecidableEq, Repr

@[legal_model] def art1OffenceCategories : LegalModel (List NslOffenceCategory) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 1 "1"
    "为坚定不移并全面准确贯彻“一国两制”、“港人治港”、高度自治的方针，维护国家安全，防范、制止和惩治与香港特别行政区有关的分裂国家、颠覆国家政权、组织实施恐怖活动和勾结外国或者境外势力危害国家安全等犯罪，保持香港特别行政区的繁荣和稳定，保障香港特别行政区居民的合法权益，根据中华人民共和国宪法、中华人民共和国香港特别行政区基本法和全国人民代表大会关于建立健全香港特别行政区维护国家安全的法律制度和执行机制的决定，制定本法。").literalModel
    "第 1 条明列本法重点防范、制止和惩治的四类危害国家安全犯罪及三项制定依据（宪法、基本法、全国人大决定）。"
    "具体罪行构成要件与量刑梯度由第三章第 20–30 条分别规定。"
    [.secession, .subversion, .terroristActivities, .collusionWithForeignForces]

@[legal_model] def art1OffenceCategoriesMapping : EnumerationMapping art1OffenceCategories :=
  art1OffenceCategories.mapAtoms
    [("分裂国家", .secession),
     ("颠覆国家政权", .subversion),
     ("组织实施恐怖活动", .terroristActivities),
     ("勾结外国或者境外势力危害国家安全", .collusionWithForeignForces)]

@[legal_model] structure Art1BasisFacts where
  oneCountryTwoSystemsUpheld : FactStatus
  constitutionalBasicLawNpcDecisionBasis : FactStatus
  prosperityStabilityAndResidentRightsProtected : FactStatus

@[legal_model] def art1LegislativePurpose : LegalModel (Art1BasisFacts → FactStatus) :=
  art1OffenceCategories.withExpected
    (fun f => FactStatus.all [f.oneCountryTwoSystemsUpheld, f.constitutionalBasicLawNpcDecisionBasis,
      f.prosperityStabilityAndResidentRightsProtected])
    (conclusion := "本法目的同时涵盖贯彻一国两制方针、遵循宪法/基本法/全国人大决定依据及维护繁荣稳定与居民合法权益。")
    (scopeNote := "仅刻画第 1 条立法目的框架，不替代具体罪行构成要件。")

theorem art1_purpose_iff (f : Art1BasisFacts) :
    (art1LegislativePurpose.expected f = .established ↔
      f.oneCountryTwoSystemsUpheld = .established ∧
      f.constitutionalBasicLawNpcDecisionBasis = .established ∧
      f.prosperityStabilityAndResidentRightsProtected = .established) ∧
    (art1LegislativePurpose.expected f = .negated ↔
      f.oneCountryTwoSystemsUpheld = .negated ∨
      f.constitutionalBasicLawNpcDecisionBasis = .negated ∨
      f.prosperityStabilityAndResidentRightsProtected = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

@[legal_model] structure Art2RightsLimitFacts where
  isHksarActor : FactStatus
  exercisingRightsOrFreedoms : FactStatus
  contravenesBasicLawArt1 : FactStatus
  contravenesBasicLawArt12 : FactStatus

@[legal_model] def art2FundamentalProvisionsCeiling : LegalModel (Art2RightsLimitFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 2 "1"
    "关于香港特别行政区法律地位的香港特别行政区基本法第一条和第十二条规定是香港特别行政区基本法的根本性条款。香港特别行政区任何机构、组织和个人行使权利和自由，不得违背香港特别行政区基本法第一条和第十二条的规定。").literalModel
    "香港特区任何机构、组织和个人行使权利和自由，违背基本法第 1 条或第 12 条任一根本性条款即不合法（negated），二者均未违背方符合本条红线。"
    "仅检验基本法第 1 条与第 12 条宪制底线，不单独决定刑事构罪。"
    (fun f =>
      FactStatus.all [f.isHksarActor, f.exercisingRightsOrFreedoms,
        (f.contravenesBasicLawArt1.or f.contravenesBasicLawArt12).not])

theorem art2_fundamental_ceiling_iff (f : Art2RightsLimitFacts) :
    (art2FundamentalProvisionsCeiling.expected f = .established ↔
      f.isHksarActor = .established ∧
      f.exercisingRightsOrFreedoms = .established ∧
      f.contravenesBasicLawArt1 = .negated ∧
      f.contravenesBasicLawArt12 = .negated) ∧
    (art2FundamentalProvisionsCeiling.expected f = .negated ↔
      f.isHksarActor = .negated ∨
      f.exercisingRightsOrFreedoms = .negated ∨
      f.contravenesBasicLawArt1 = .established ∨
      f.contravenesBasicLawArt12 = .established) := by
  change (FactStatus.all [f.isHksarActor, f.exercisingRightsOrFreedoms,
      (f.contravenesBasicLawArt1.or f.contravenesBasicLawArt12).not] = .established ↔ _) ∧
    (FactStatus.all [f.isHksarActor, f.exercisingRightsOrFreedoms,
      (f.contravenesBasicLawArt1.or f.contravenesBasicLawArt12).not] = .negated ↔ _)
  constructor
  · rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      not_eq_established_iff, FactStatus.or_eq_negated_iff]
  · rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      not_eq_negated_iff, or_eq_established_iff]

/-- 第 3 条第 3 款履行有效防范、制止和惩治职责的三类香港特区机关。 -/
@[legal_model, legal_non_action] inductive HksarBranch where
  | executiveOrgan
  | legislativeOrgan
  | judicialOrgan
  deriving DecidableEq, Repr

@[legal_model] def art3HksarBranches : LegalModel (List HksarBranch) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 3 "3"
    "香港特别行政区行政机关、立法机关、司法机关应当依据本法和其他有关法律规定有效防范、制止和惩治危害国家安全的行为和活动。").literalModel
    "第 3 条第 3 款明确香港特区行政、立法、司法三类机关共同负有依法防范、制止和惩治职责。"
    "与第 1 款中央人民政府根本责任、第 2 款香港特区宪制责任形成三级架构。"
    [.executiveOrgan, .legislativeOrgan, .judicialOrgan]

@[legal_model] def art3HksarBranchesMapping : EnumerationMapping art3HksarBranches :=
  art3HksarBranches.mapAtoms
    [("香港特别行政区行政机关", .executiveOrgan),
     ("立法机关", .legislativeOrgan),
     ("司法机关", .judicialOrgan)]

@[legal_model] structure Art3ResponsibilityFacts where
  cpgFundamentalResponsibility : FactStatus
  hksarConstitutionalResponsibility : FactStatus
  branchFulfilled : HksarBranch → FactStatus

@[legal_model] def art3ThreeTierResponsibility : LegalModel (Art3ResponsibilityFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 3 "1"
    "中央人民政府对香港特别行政区有关的国家安全事务负有根本责任。").literalModel
    "中央人民政府根本责任、香港特区宪制责任及行政/立法/司法三机关依法履职共同构成第 3 条责任体系。"
    "三类机关具体权限分工仍须遵循香港基本法及本法各章。"
    (fun f =>
      FactStatus.all [f.cpgFundamentalResponsibility, f.hksarConstitutionalResponsibility,
        FactStatus.all (art3HksarBranches.expected.map f.branchFulfilled)])
    (supporting := [
      .related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 3 "2"
        "香港特别行政区负有维护国家安全的宪制责任，应当履行维护国家安全的职责。")
        "第 3 条第 2 款规定香港特区的宪制责任。",
      .related art3HksarBranches.reading.source "第 3 条第 3 款规定行政、立法、司法机关职责。"])

theorem art3_responsibility_iff (f : Art3ResponsibilityFacts) :
    (art3ThreeTierResponsibility.expected f = .established ↔
      f.cpgFundamentalResponsibility = .established ∧
      f.hksarConstitutionalResponsibility = .established ∧
      (∀ b ∈ art3HksarBranches.expected, f.branchFulfilled b = .established)) ∧
    (art3ThreeTierResponsibility.expected f = .negated ↔
      f.cpgFundamentalResponsibility = .negated ∨
      f.hksarConstitutionalResponsibility = .negated ∨
      (∃ b ∈ art3HksarBranches.expected, f.branchFulfilled b = .negated)) := by
  change (FactStatus.all [f.cpgFundamentalResponsibility, f.hksarConstitutionalResponsibility,
      FactStatus.all (art3HksarBranches.expected.map f.branchFulfilled)] = .established ↔ _) ∧
    (FactStatus.all [f.cpgFundamentalResponsibility, f.hksarConstitutionalResponsibility,
      FactStatus.all (art3HksarBranches.expected.map f.branchFulfilled)] = .negated ↔ _)
  constructor
  · rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨hc, hh, hb⟩; exact ⟨hc, hh, fun b hmem => hb _ (List.mem_map_of_mem hmem)⟩
    · rintro ⟨hc, hh, hb⟩; refine ⟨hc, hh, fun x hx => ?_⟩; rcases List.mem_map.mp hx with ⟨b, hmem, rfl⟩; exact hb b hmem
  · rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rw [all_eq_negated_iff]
    constructor
    · rintro (hc | hh | ⟨x, hx, hneg⟩)
      · exact Or.inl hc
      · exact Or.inr (Or.inl hh)
      · rcases List.mem_map.mp hx with ⟨b, hmem, rfl⟩; exact Or.inr (Or.inr ⟨b, hmem, hneg⟩)
    · rintro (hc | hh | ⟨b, hmem, hneg⟩)
      · exact Or.inl hc
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr ⟨_, List.mem_map_of_mem hmem, hneg⟩)

/-- 第 4 条明列依法保护的七项居民权利与自由。 -/
@[legal_model, legal_non_action] inductive ProtectedResidentFreedom where
  | speech
  | press
  | publication
  | association
  | assembly
  | procession
  | demonstration
  deriving DecidableEq, Repr

@[legal_model] def art4ProtectedFreedoms : LegalModel (List ProtectedResidentFreedom) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 4 "1"
    "香港特别行政区维护国家安全应当尊重和保障人权，依法保护香港特别行政区居民根据香港特别行政区基本法和《公民权利和政治权利国际公约》、《经济、社会与文化权利的国际公约》适用于香港的有关规定享有的包括言论、新闻、出版的自由，结社、集会、游行、示威的自由在内的权利和自由。").literalModel
    "第 4 条明列七项受基本法及两项国际公约适用香港规定保护的自由（含“包括……在内的”开放列举）。"
    "权利自由行使受第 2 条基本法根本性条款与依法必要限制约束，二者须协调适用。"
    [.speech, .press, .publication, .association, .assembly, .procession, .demonstration]

@[legal_model] def art4ProtectedFreedomsMapping : EnumerationMapping art4ProtectedFreedoms :=
  art4ProtectedFreedoms.mapAtoms
    [("言论", .speech),
     ("新闻", .press),
     ("出版", .publication),
     ("结社", .association),
     ("集会", .assembly),
     ("游行", .procession),
     ("示威", .demonstration)]

@[legal_model] structure Art4HumanRightsFacts where
  respectsAndProtectsHumanRights : FactStatus
  freedomLawfullyProtected : ProtectedResidentFreedom → FactStatus

@[legal_model] def art4HumanRightsCompliance : LegalModel (Art4HumanRightsFacts → FactStatus) :=
  art4ProtectedFreedoms.withExpected
    (fun f => f.respectsAndProtectsHumanRights.and
      (FactStatus.all (art4ProtectedFreedoms.expected.map f.freedomLawfullyProtected)))
    (conclusion := "香港特区维护国家安全须尊重保障人权并依法保护全部七项明列自由及其他基本法/公约权利。")
    (scopeNote := "仅判定第 4 条人权保护基准符合性。")

theorem art4_human_rights_iff (f : Art4HumanRightsFacts) :
    (art4HumanRightsCompliance.expected f = .established ↔
      f.respectsAndProtectsHumanRights = .established ∧
      (∀ fr ∈ art4ProtectedFreedoms.expected, f.freedomLawfullyProtected fr = .established)) ∧
    (art4HumanRightsCompliance.expected f = .negated ↔
      f.respectsAndProtectsHumanRights = .negated ∨
      (∃ fr ∈ art4ProtectedFreedoms.expected, f.freedomLawfullyProtected fr = .negated)) := by
  change (f.respectsAndProtectsHumanRights.and
      (FactStatus.all (art4ProtectedFreedoms.expected.map f.freedomLawfullyProtected)) = .established ↔ _) ∧
    (f.respectsAndProtectsHumanRights.and
      (FactStatus.all (art4ProtectedFreedoms.expected.map f.freedomLawfullyProtected)) = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨hr, hf⟩; exact ⟨hr, fun fr hmem => hf _ (List.mem_map_of_mem hmem)⟩
    · rintro ⟨hr, hf⟩; refine ⟨hr, fun x hx => ?_⟩; rcases List.mem_map.mp hx with ⟨fr, hmem, rfl⟩; exact hf fr hmem
  · rw [and_eq_negated_iff, all_eq_negated_iff]
    constructor
    · rintro (hr | ⟨x, hx, hneg⟩)
      · exact Or.inl hr
      · rcases List.mem_map.mp hx with ⟨fr, hmem, rfl⟩; exact Or.inr ⟨fr, hmem, hneg⟩
    · rintro (hr | ⟨fr, hmem, hneg⟩)
      · exact Or.inl hr
      · exact Or.inr ⟨_, List.mem_map_of_mem hmem, hneg⟩

/-- 第 5 条刑事法治四项核心保障（罪刑法定、无罪推定、辩护与诉讼权利、一事不再理）。 -/
@[legal_model] structure CriminalRuleOfLawFacts where
  prescribedAsCrimeByLaw : FactStatus
  convictedByJudicialOrgan : FactStatus
  defenceAndProceduralRightsGuaranteed : FactStatus
  finallyConvictedForSameAct : FactStatus
  finallyAcquittedForSameAct : FactStatus

@[legal_model] structure CriminalRuleOfLawOutcome where
  convictionPermittedByArt5p1 : FactStatus
  presumedInnocent : FactStatus
  retrialOrRepunishmentBarred : FactStatus
  proceduralRightsProtected : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5CriminalRuleOfLaw : LegalModel (CriminalRuleOfLawFacts → CriminalRuleOfLawOutcome) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 5 "1"
    "防范、制止和惩治危害国家安全犯罪，应当坚持法治原则。法律规定为犯罪行为的，依照法律定罪处刑；法律没有规定为犯罪行为的，不得定罪处刑。").literalModel
    "第 5 条确立四项独立法治原则：（1）法无明文规定不得定罪处刑；（2）未经司法机关判罪前均假定无罪；（3）保障辩护权和其他诉讼权利；（4）经司法程序最终确定有罪或宣告无罪的，禁止就同一行为再予审判或惩罚。"
    "一事不再理同时覆盖最终有罪判决与最终无罪宣告，且须针对“同一行为”。"
    (fun f =>
      { convictionPermittedByArt5p1 := f.prescribedAsCrimeByLaw
        presumedInnocent := f.convictedByJudicialOrgan.not
        retrialOrRepunishmentBarred := f.finallyConvictedForSameAct.or f.finallyAcquittedForSameAct
        proceduralRightsProtected := f.defenceAndProceduralRightsGuaranteed })
    (supporting := [.related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 5 "2"
      "任何人未经司法机关判罪之前均假定无罪。保障犯罪嫌疑人、被告人和其他诉讼参与人依法享有的辩护权和其他诉讼权利。任何人已经司法程序被最终确定有罪或者宣告无罪的，不得就同一行为再予审判或者惩罚。")
      "第 5 条第 2 款规定无罪推定、辩护权与一事不再理原则。"])

theorem art5_nullum_crimen_and_double_jeopardy (f : CriminalRuleOfLawFacts) :
    (art5CriminalRuleOfLaw.expected f).convictionPermittedByArt5p1 = f.prescribedAsCrimeByLaw ∧
    (art5CriminalRuleOfLaw.expected f).presumedInnocent = f.convictedByJudicialOrgan.not ∧
    ((art5CriminalRuleOfLaw.expected f).retrialOrRepunishmentBarred = .established ↔
      f.finallyConvictedForSameAct = .established ∨ f.finallyAcquittedForSameAct = .established) ∧
    ((art5CriminalRuleOfLaw.expected f).retrialOrRepunishmentBarred = .negated ↔
      f.finallyConvictedForSameAct = .negated ∧ f.finallyAcquittedForSameAct = .negated) ∧
    (art5CriminalRuleOfLaw.expected f).proceduralRightsProtected = f.defenceAndProceduralRightsGuaranteed :=
  ⟨rfl, rfl, or_eq_established_iff _ _, FactStatus.or_eq_negated_iff _ _, rfl⟩

/-- 第 6 条三款义务与香港特区居民参选/就任公职宣誓或签署确认义务。 -/
@[legal_model] structure Art6DutyAndOathFacts where
  isChinesePeopleInclHkCompatriots : FactStatus
  isActorInHksar : FactStatus
  compliesAndNoEndangeringAct : FactStatus
  isHksarResident : FactStatus
  standingForElection : FactStatus
  assumingPublicOffice : FactStatus
  signedConfirmationOrSworeOath : FactStatus

@[legal_model] structure Art6Outcome where
  commonSovereigntyObligation : FactStatus
  hksarComplianceSatisfied : FactStatus
  oathOrConfirmationRequired : FactStatus
  oathOrConfirmationSatisfied : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6DutiesAndOath : LegalModel (Art6DutyAndOathFacts → Art6Outcome) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 6 "3"
    "香港特别行政区居民在参选或者就任公职时应当依法签署文件确认或者宣誓拥护中华人民共和国香港特别行政区基本法，效忠中华人民共和国香港特别行政区。").literalModel
    "第 6 条分三层规定：（1）全中国人民（含香港同胞）维护主权统一领土完整共同义务；（2）在港任何机构组织个人守法且不得危害国家安全义务；（3）香港居民参选或就任公职时依法签署文件确认或宣誓拥护基本法、效忠香港特区。"
    "签署文件确认与宣誓为选择性并列法定形式（“或者”），具体适用公职类别依香港本地选举及宣誓法例核定。"
    (fun f =>
      let oathReq := f.isHksarResident.and (f.standingForElection.or f.assumingPublicOffice)
      { commonSovereigntyObligation := f.isChinesePeopleInclHkCompatriots
        hksarComplianceSatisfied := f.isActorInHksar.and f.compliesAndNoEndangeringAct
        oathOrConfirmationRequired := oathReq
        oathOrConfirmationSatisfied := oathReq.and f.signedConfirmationOrSworeOath })
    (supporting := [
      .related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 6 "1"
        "维护国家主权、统一和领土完整是包括香港同胞在内的全中国人民的共同义务。")
        "第 6 条第 1 款共同义务。",
      .related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 6 "2"
        "在香港特别行政区的任何机构、组织和个人都应当遵守本法和香港特别行政区有关维护国家安全的其他法律，不得从事危害国家安全的行为和活动。")
        "第 6 条第 2 款在港普遍守法与不危害义务。"])

theorem art6_oath_required_iff (f : Art6DutyAndOathFacts) :
    (art6DutiesAndOath.expected f).commonSovereigntyObligation = f.isChinesePeopleInclHkCompatriots ∧
    (art6DutiesAndOath.expected f).hksarComplianceSatisfied = f.isActorInHksar.and f.compliesAndNoEndangeringAct ∧
    ((art6DutiesAndOath.expected f).oathOrConfirmationRequired = .established ↔
      f.isHksarResident = .established ∧
      (f.standingForElection = .established ∨ f.assumingPublicOffice = .established)) ∧
    ((art6DutiesAndOath.expected f).oathOrConfirmationRequired = .negated ↔
      f.isHksarResident = .negated ∨
      (f.standingForElection = .negated ∧ f.assumingPublicOffice = .negated)) ∧
    ((art6DutiesAndOath.expected f).oathOrConfirmationSatisfied = .established ↔
      (art6DutiesAndOath.expected f).oathOrConfirmationRequired = .established ∧
      f.signedConfirmationOrSworeOath = .established) ∧
    ((art6DutiesAndOath.expected f).oathOrConfirmationSatisfied = .negated ↔
      (art6DutiesAndOath.expected f).oathOrConfirmationRequired = .negated ∨
      f.signedConfirmationOrSworeOath = .negated) := by
  refine ⟨rfl, rfl, ?_, ?_, FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩
  · change f.isHksarResident.and (f.standingForElection.or f.assumingPublicOffice) = .established ↔ _
    rw [FactStatus.and_eq_established_iff, or_eq_established_iff]
  · change f.isHksarResident.and (f.standingForElection.or f.assumingPublicOffice) = .negated ↔ _
    rw [and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-! ## 二、香港特区维护国家安全职责（第二章第一节 第 7–11 条） -/

@[legal_model] structure Art7LegislationFacts where
  basicLawArt23Completed : FactStatus
  relatedLawsPerfected : FactStatus

@[legal_model] def art7Art23LegislationDuty : LegalModel (Art7LegislationFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 7 "1"
    "香港特别行政区应当尽早完成香港特别行政区基本法规定的维护国家安全立法，完善相关法律。").literalModel
    "香港特区负有尽早完成基本法第 23 条立法并完善相关法律的法定义务。"
    "原文以“尽早”表述而未设定固定截止日期，不自行虚构截止日。"
    (fun f => f.basicLawArt23Completed.and f.relatedLawsPerfected)

theorem art7_legislation_duty_iff (f : Art7LegislationFacts) :
    (art7Art23LegislationDuty.expected f = .established ↔
      f.basicLawArt23Completed = .established ∧ f.relatedLawsPerfected = .established) ∧
    (art7Art23LegislationDuty.expected f = .negated ↔
      f.basicLawArt23Completed = .negated ∨ f.relatedLawsPerfected = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

@[legal_model] structure Art8EnforcementFacts where
  isHksarEnforcementOrJudicialOrgan : FactStatus
  faithfullyEnforcesNsl : FactStatus
  faithfullyEnforcesExistingHkNsLaws : FactStatus

@[legal_model] def art8EnforcementDuty : LegalModel (Art8EnforcementFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 8 "1"
    "香港特别行政区执法、司法机关应当切实执行本法和香港特别行政区现行法律有关防范、制止和惩治危害国家安全行为和活动的规定，有效维护国家安全。").literalModel
    "香港特区执法、司法机关须同时切实执行本法及香港特区现行有关维护国家安全法律规定。"
    "仅刻画第 8 条执行义务要件。"
    (fun f => FactStatus.all [f.isHksarEnforcementOrJudicialOrgan, f.faithfullyEnforcesNsl, f.faithfullyEnforcesExistingHkNsLaws])

theorem art8_enforcement_duty_iff (f : Art8EnforcementFacts) :
    (art8EnforcementDuty.expected f = .established ↔
      f.isHksarEnforcementOrJudicialOrgan = .established ∧
      f.faithfullyEnforcesNsl = .established ∧
      f.faithfullyEnforcesExistingHkNsLaws = .established) ∧
    (art8EnforcementDuty.expected f = .negated ↔
      f.isHksarEnforcementOrJudicialOrgan = .negated ∨
      f.faithfullyEnforcesNsl = .negated ∨
      f.faithfullyEnforcesExistingHkNsLaws = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 9、10 条共同明列的四类重点监管与国家安全教育场域。 -/
@[legal_model, legal_non_action] inductive SupervisedSector where
  | school
  | socialOrganization
  | media
  | internet
  deriving DecidableEq, Repr

@[legal_model] def art9SupervisedSectors : LegalModel (List SupervisedSector) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 9 "1"
    "香港特别行政区应当加强维护国家安全和防范恐怖活动的工作。对学校、社会团体、媒体、网络等涉及国家安全的事宜，香港特别行政区政府应当采取必要措施，加强宣传、指导、监督和管理。").literalModel
    "第 9 条明列学校、社会团体、媒体、网络四类涉及国家安全事宜的重点宣传、指导、监督和管理领域（含“等”开放列举）。"
    "措施以“涉及国家安全的事宜”与“必要措施”为法定界限，并须符合第 4 条人权保障要求。"
    [.school, .socialOrganization, .media, .internet]

@[legal_model] def art9SupervisedSectorsMapping : EnumerationMapping art9SupervisedSectors :=
  art9SupervisedSectors.mapAtoms
    [("学校", .school),
     ("社会团体", .socialOrganization),
     ("媒体", .media),
     ("网络", .internet)]

@[legal_model, legal_organization_use] def art9SupervisedSectorsOrgRefs :
    OrganizationReferences art9SupervisedSectorsMapping :=
  art9SupervisedSectorsMapping.orgRefs fun
    | .socialOrganization => some (.organizationType CnLaw.Semantics.Constitution.IndependentPowers.socialGroupType)
    | _ => none

@[legal_model] structure Art9SupervisionFacts where
  nsAndCounterTerrorStrengthened : FactStatus
  sectorInvolvesNs : SupervisedSector → FactStatus
  necessaryMeasuresTaken : SupervisedSector → FactStatus

@[legal_model] def art9GovernmentSupervision : LegalModel (Art9SupervisionFacts → FactStatus) :=
  art9SupervisedSectors.withExpected
    (fun f =>
      let sectorsOk := FactStatus.all (art9SupervisedSectors.expected.map fun s =>
        match f.sectorInvolvesNs s with
        | .negated => .established
        | .established => f.necessaryMeasuresTaken s
        | .undetermined =>
          match f.necessaryMeasuresTaken s with
          | .established => .established
          | _ => .undetermined)
      f.nsAndCounterTerrorStrengthened.and sectorsOk)
    (conclusion := "香港特区加强维护国家安全及防恐工作，并对各涉及国家安全事宜的明列领域采取必要宣传、指导、监督与管理措施；不涉国家安全事宜的领域不触发本条特别监管要求。")
    (scopeNote := "对“是否涉及国家安全事宜”保持三值逻辑，未决时不静默免除或强加监管。")

theorem art9_supervision_requires_measures_when_sector_involves_ns (f : Art9SupervisionFacts) :
    (art9GovernmentSupervision.expected f = .established ↔
      f.nsAndCounterTerrorStrengthened = .established ∧
      ∀ s ∈ art9SupervisedSectors.expected,
        f.sectorInvolvesNs s = .negated ∨ f.necessaryMeasuresTaken s = .established) ∧
    (art9GovernmentSupervision.expected f = .negated ↔
      f.nsAndCounterTerrorStrengthened = .negated ∨
      ∃ s ∈ art9SupervisedSectors.expected,
        f.sectorInvolvesNs s = .established ∧ f.necessaryMeasuresTaken s = .negated) := by
  change (f.nsAndCounterTerrorStrengthened.and (FactStatus.all (art9SupervisedSectors.expected.map _)) = .established ↔ _) ∧
    (f.nsAndCounterTerrorStrengthened.and (FactStatus.all (art9SupervisedSectors.expected.map _)) = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨hs, hm⟩
      refine ⟨hs, fun s hmem => ?_⟩
      have h := hm _ (List.mem_map_of_mem hmem)
      cases hi : f.sectorInvolvesNs s <;> cases ht : f.necessaryMeasuresTaken s <;> simp_all
    · rintro ⟨hs, hm⟩
      refine ⟨hs, fun x hx => ?_⟩
      rcases List.mem_map.mp hx with ⟨s, hmem, rfl⟩
      rcases hm s hmem with hi | ht
      · simp [hi]
      · cases f.sectorInvolvesNs s <;> simp [ht]
  · rw [and_eq_negated_iff, all_eq_negated_iff]
    constructor
    · rintro (hs | ⟨x, hx, hneg⟩)
      · exact Or.inl hs
      · rcases List.mem_map.mp hx with ⟨s, hmem, rfl⟩
        cases hi : f.sectorInvolvesNs s <;> cases ht : f.necessaryMeasuresTaken s <;> simp_all
        exact Or.inr ⟨s, hmem, hi, ht⟩
    · rintro (hs | ⟨s, hmem, hi, ht⟩)
      · exact Or.inl hs
      · refine Or.inr ⟨_, List.mem_map_of_mem hmem, ?_⟩
        simp [hi, ht]

@[legal_model] structure Art10EducationFacts where
  sectorEducationConducted : SupervisedSector → FactStatus
  awarenessAndLawAbidingImproved : FactStatus

@[legal_model] def art10SecurityEducation : LegalModel (Art10EducationFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 10 "1"
    "香港特别行政区应当通过学校、社会团体、媒体、网络等开展国家安全教育，提高香港特别行政区居民的国家安全意识和守法意识。").literalModel
    "香港特区通过学校、社会团体、媒体、网络等四类主渠道开展国家安全教育以提高居民国家安全意识与守法意识。"
    "与第 9 条共用四类领域枚举但法律效果独立（教育普及而非行政监管）。"
    (fun f => (FactStatus.all (art9SupervisedSectors.expected.map f.sectorEducationConducted)).and f.awarenessAndLawAbidingImproved)

theorem art10_education_iff (f : Art10EducationFacts) :
    (art10SecurityEducation.expected f = .established ↔
      (∀ s ∈ art9SupervisedSectors.expected, f.sectorEducationConducted s = .established) ∧
      f.awarenessAndLawAbidingImproved = .established) ∧
    (art10SecurityEducation.expected f = .negated ↔
      (∃ s ∈ art9SupervisedSectors.expected, f.sectorEducationConducted s = .negated) ∨
      f.awarenessAndLawAbidingImproved = .negated) := by
  change ((FactStatus.all (art9SupervisedSectors.expected.map f.sectorEducationConducted)).and
      f.awarenessAndLawAbidingImproved = .established ↔ _) ∧
    ((FactStatus.all (art9SupervisedSectors.expected.map f.sectorEducationConducted)).and
      f.awarenessAndLawAbidingImproved = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨he, ha⟩; exact ⟨fun s hmem => he _ (List.mem_map_of_mem hmem), ha⟩
    · rintro ⟨he, ha⟩; refine ⟨fun x hx => ?_, ha⟩; rcases List.mem_map.mp hx with ⟨s, hmem, rfl⟩; exact he s hmem
  · rw [and_eq_negated_iff, all_eq_negated_iff]
    constructor
    · rintro (⟨x, hx, hneg⟩ | ha)
      · rcases List.mem_map.mp hx with ⟨s, hmem, rfl⟩; exact Or.inl ⟨s, hmem, hneg⟩
      · exact Or.inr ha
    · rintro (⟨s, hmem, hneg⟩ | ha)
      · exact Or.inl ⟨_, List.mem_map_of_mem hmem, hneg⟩
      · exact Or.inr ha

@[legal_model] structure Art11ReportFacts where
  annualReportSubmittedToCpg : FactStatus
  cpgRequestedSpecificReport : FactStatus
  timelySpecificReportSubmitted : FactStatus

@[legal_model] def art11ChiefExecutiveReporting : LegalModel (Art11ReportFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 11 "1"
    "香港特别行政区行政长官应当就香港特别行政区维护国家安全事务向中央人民政府负责，并就香港特别行政区履行维护国家安全职责的情况提交年度报告。").literalModel
    "第一分量为行政长官年度报告义务履行；第二分量为中央人民政府提出特定事项报告要求时的及时提交义务（未提出要求时不触发特定报告违约，是否提出要求待核时按三值处理）。"
    "2022 年 12 月 30 日全国人大常委会释法即源于行政长官依本条提交的特定事项报告。"
    (fun f =>
      let specificOk := match f.cpgRequestedSpecificReport with
        | .negated => .established
        | .established => f.timelySpecificReportSubmitted
        | .undetermined =>
          match f.timelySpecificReportSubmitted with
          | .established => .established
          | _ => .undetermined
      (f.annualReportSubmittedToCpg, specificOk))
    (supporting := [.related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 11 "2"
      "如中央人民政府提出要求，行政长官应当就维护国家安全特定事项及时提交报告。")
      "第 11 条第 2 款规定特定事项应要求及时报告义务。"])

theorem art11_ce_reporting_iff (ann tim : FactStatus) :
    art11ChiefExecutiveReporting.expected ⟨ann, .established, tim⟩ = (ann, tim) ∧
    art11ChiefExecutiveReporting.expected ⟨ann, .negated, tim⟩ = (ann, .established) ∧
    art11ChiefExecutiveReporting.expected ⟨ann, .undetermined, .established⟩ = (ann, .established) ∧
    art11ChiefExecutiveReporting.expected ⟨ann, .undetermined, .negated⟩ = (ann, .undetermined) ∧
    art11ChiefExecutiveReporting.expected ⟨ann, .undetermined, .undetermined⟩ = (ann, .undetermined) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 三、香港特区维护国家安全机构（第二章第二节 第 12–19 条） -/

@[legal_model] structure Art12CommitteeStatusFacts where
  committeeEstablished : FactStatus
  assumesPrimaryResponsibility : FactStatus
  acceptsCpgSupervisionAndAccountability : FactStatus

@[legal_model] def art12CommitteeEstablishment : LegalModel (Art12CommitteeStatusFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 12 "1"
    "香港特别行政区设立维护国家安全委员会，负责香港特别行政区维护国家安全事务，承担维护国家安全的主要责任，并接受中央人民政府的监督和问责。").literalModel
    "香港特区维护国家安全委员会负责特区国安事务、承担主要责任并接受中央人民政府监督问责。"
    "委员会组成、职责与豁免司法复核分由第 13、14 条规定。"
    (fun f => FactStatus.all [f.committeeEstablished, f.assumesPrimaryResponsibility, f.acceptsCpgSupervisionAndAccountability])

theorem art12_committee_establishment_iff (f : Art12CommitteeStatusFacts) :
    (art12CommitteeEstablishment.expected f = .established ↔
      f.committeeEstablished = .established ∧
      f.assumesPrimaryResponsibility = .established ∧
      f.acceptsCpgSupervisionAndAccountability = .established) ∧
    (art12CommitteeEstablishment.expected f = .negated ↔
      f.committeeEstablished = .negated ∨
      f.assumesPrimaryResponsibility = .negated ∨
      f.acceptsCpgSupervisionAndAccountability = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 13 条第 1 款香港特区维护国家安全委员会全部 10 名法定成员席位（主席 1 人 + 成员 9 人）。 -/
@[legal_model, legal_non_action] inductive CommitteeSeat where
  | chiefExecutiveChair
  | chiefSecretaryForAdministration
  | financialSecretary
  | secretaryForJustice
  | secretaryForSecurity
  | commissionerOfPolice
  | headOfPoliceNsDepartment
  | directorOfImmigration
  | commissionerOfCustomsAndExcise
  | directorOfChiefExecutivesOffice
  deriving DecidableEq, Repr

@[legal_model] def art13CommitteeSeats : LegalModel (List CommitteeSeat) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 13 "1"
    "香港特别行政区维护国家安全委员会由行政长官担任主席，成员包括政务司长、财政司长、律政司长、保安局局长、警务处处长、本法第十六条规定的警务处维护国家安全部门的负责人、入境事务处处长、海关关长和行政长官办公室主任。").literalModel
    "第 13 条第 1 款精确列明维护国家安全委员会 10 名法定成员（含行政长官任主席）。"
    "第 15 条中央指派的国家安全事务顾问系“列席会议”而非本款 10 名成员之一。"
    [.chiefExecutiveChair, .chiefSecretaryForAdministration, .financialSecretary,
     .secretaryForJustice, .secretaryForSecurity, .commissionerOfPolice,
     .headOfPoliceNsDepartment, .directorOfImmigration, .commissionerOfCustomsAndExcise,
     .directorOfChiefExecutivesOffice]

@[legal_model] def art13CommitteeSeatsMapping : EnumerationMapping art13CommitteeSeats :=
  art13CommitteeSeats.mapAtoms
    [("行政长官", .chiefExecutiveChair),
     ("政务司长", .chiefSecretaryForAdministration),
     ("财政司长", .financialSecretary),
     ("律政司长", .secretaryForJustice),
     ("保安局局长", .secretaryForSecurity),
     ("警务处处长", .commissionerOfPolice),
     ("本法第十六条规定的警务处维护国家安全部门的负责人", .headOfPoliceNsDepartment),
     ("入境事务处处长", .directorOfImmigration),
     ("海关关长", .commissionerOfCustomsAndExcise),
     ("行政长官办公室主任", .directorOfChiefExecutivesOffice)]

@[legal_model] structure Art13SecretariatFacts where
  nominatedByChiefExecutive : FactStatus
  appointedByCpg : FactStatus

@[legal_model] def art13SecretaryGeneralAppointment : LegalModel (Art13SecretariatFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 13 "2"
    "香港特别行政区维护国家安全委员会下设秘书处，由秘书长领导。秘书长由行政长官提名，报中央人民政府任命。").literalModel
    "维护国家安全委员会秘书长任命须同时具备行政长官提名与中央人民政府任命两道法定程序。"
    "缺任一程序即不合法；中央人民政府拥有最终任命权。"
    (fun f => f.nominatedByChiefExecutive.and f.appointedByCpg)

theorem art13_seat_count_and_sg_appointment (f : Art13SecretariatFacts) :
    art13CommitteeSeats.expected.length = 10 ∧
    (art13SecretaryGeneralAppointment.expected f = .established ↔
      f.nominatedByChiefExecutive = .established ∧ f.appointedByCpg = .established) ∧
    (art13SecretaryGeneralAppointment.expected f = .negated ↔
      f.nominatedByChiefExecutive = .negated ∨ f.appointedByCpg = .negated) :=
  ⟨rfl, FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

/-- 第 14 条第 1 款维护国家安全委员会三项法定职责。 -/
@[legal_model, legal_non_action] inductive CommitteeDuty where
  | analyzeSituationPlanAndFormulatePolicy
  | advanceLegalSystemAndEnforcementMechanism
  | coordinateKeyWorkAndMajorOperations
  deriving DecidableEq, Repr

@[legal_model] def art14CommitteeDuties : LegalModel (List CommitteeDuty) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 14 "1"
    "香港特别行政区维护国家安全委员会的职责为：\n（一）分析研判香港特别行政区维护国家安全形势，规划有关工作，制定香港特别行政区维护国家安全政策；\n（二）推进香港特别行政区维护国家安全的法律制度和执行机制建设；\n（三）协调香港特别行政区维护国家安全的重点工作和重大行动。").literalModel
    "第 14 条第 1 款明列维护国家安全委员会三项职责。"
    "2022 年 12 月 30 日全国人大常委会关于第 14 条和第 47 条的解释进一步明确：香港特区法院在审理危害国家安全犯罪案件中，就不具有香港特别行政区全面执业资格的海外律师是否可以担任辩护人或者诉讼代理人问题未向行政长官提出并取得证明书时，由香港特区维护国家安全委员会依第 14 条作出判断和决定，具有可执行法律效力。"
    [.analyzeSituationPlanAndFormulatePolicy, .advanceLegalSystemAndEnforcementMechanism,
     .coordinateKeyWorkAndMajorOperations]

@[legal_model] def art14CommitteeDutiesMapping : EnumerationMapping art14CommitteeDuties :=
  art14CommitteeDuties.mapAtoms
    [("分析研判香港特别行政区维护国家安全形势，规划有关工作，制定香港特别行政区维护国家安全政策", .analyzeSituationPlanAndFormulatePolicy),
     ("推进香港特别行政区维护国家安全的法律制度和执行机制建设", .advanceLegalSystemAndEnforcementMechanism),
     ("协调香港特别行政区维护国家安全的重点工作和重大行动", .coordinateKeyWorkAndMajorOperations)]

@[legal_model] structure Art14ShieldFacts where
  isCommitteeWorkOrInfo : FactStatus
  isCommitteeDecision : FactStatus

@[legal_model] structure Art14ShieldOutcome where
  localInterferenceBarred : FactStatus
  publicDisclosureBarred : FactStatus
  judicialReviewBarred : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14InstitutionalShield : LegalModel (Art14ShieldFacts → Art14ShieldOutcome) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 14 "2"
    "香港特别行政区维护国家安全委员会的工作不受香港特别行政区任何其他机构、组织和个人的干涉，工作信息不予公开。香港特别行政区维护国家安全委员会作出的决定不受司法复核。").literalModel
    "维护国家安全委员会工作不受香港特区任何其他机构、组织和个人干涉且工作信息不予公开；委员会作出的决定不受司法复核。"
    "“不受干涉”的排除对象明文限定为“香港特别行政区任何其他机构、组织和个人”，不影响第 12 条中央人民政府的监督和问责与第 53 条驻港国安公署的监督指导。"
    (fun f =>
      { localInterferenceBarred := f.isCommitteeWorkOrInfo
        publicDisclosureBarred := f.isCommitteeWorkOrInfo
        judicialReviewBarred := f.isCommitteeDecision })

theorem art14_shield_iff (f : Art14ShieldFacts) :
    (art14InstitutionalShield.expected f).localInterferenceBarred = f.isCommitteeWorkOrInfo ∧
    (art14InstitutionalShield.expected f).publicDisclosureBarred = f.isCommitteeWorkOrInfo ∧
    (art14InstitutionalShield.expected f).judicialReviewBarred = f.isCommitteeDecision :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] structure Art15AdviserFacts where
  designatedByCpg : FactStatus
  attendsCommitteeMeetings : FactStatus
  advisesOnCommitteeDuties : FactStatus

@[legal_model] def art15NationalSecurityAdviser : LegalModel (Art15AdviserFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 15 "1"
    "香港特别行政区维护国家安全委员会设立国家安全事务顾问，由中央人民政府指派，就香港特别行政区维护国家安全委员会履行职责相关事务提供意见。国家安全事务顾问列席香港特别行政区维护国家安全委员会会议。").literalModel
    "国家安全事务顾问由中央人民政府指派，列席维护国家安全委员会会议并提供意见。"
    "顾问身份为“列席”与“提供意见”，区别于第 13 条第 1 款 10 名委员会成员。"
    (fun f => FactStatus.all [f.designatedByCpg, f.attendsCommitteeMeetings, f.advisesOnCommitteeDuties])

theorem art15_adviser_iff (f : Art15AdviserFacts) :
    (art15NationalSecurityAdviser.expected f = .established ↔
      f.designatedByCpg = .established ∧ f.attendsCommitteeMeetings = .established ∧ f.advisesOnCommitteeDuties = .established) ∧
    (art15NationalSecurityAdviser.expected f = .negated ↔
      f.designatedByCpg = .negated ∨ f.attendsCommitteeMeetings = .negated ∨ f.advisesOnCommitteeDuties = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 16 条第 2 款与第 18 条第 2 款国安部门负责人就职宣誓四项内容。 -/
@[legal_model, legal_non_action] inductive NsDeptHeadOathElement where
  | upholdBasicLaw
  | bearAllegianceToHksar
  | abideByLaw
  | upholdConfidentiality
  deriving DecidableEq, Repr

@[legal_model] def art16HeadOathElements : LegalModel (List NsDeptHeadOathElement) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 16 "2"
    "警务处维护国家安全部门负责人由行政长官任命，行政长官任命前须书面征求本法第四十八条规定的机构的意见。警务处维护国家安全部门负责人在就职时应当宣誓拥护中华人民共和国香港特别行政区基本法，效忠中华人民共和国香港特别行政区，遵守法律，保守秘密。").literalModel
    "第 16 条第 2 款规定警务处国安部门负责人就职宣誓须包含拥护基本法、效忠香港特区、遵守法律、保守秘密四项内容（比第 6 条第 3 款一般公职宣誓增加“遵守法律，保守秘密”）。"
    "律政司国安检控部门负责人（第 18 条第 2 款）适用完全相同的四项宣誓内容与任命前书面征求公署意见程序。"
    [.upholdBasicLaw, .bearAllegianceToHksar, .abideByLaw, .upholdConfidentiality]

@[legal_model] def art16HeadOathElementsMapping : EnumerationMapping art16HeadOathElements :=
  art16HeadOathElements.mapAtoms
    [("拥护中华人民共和国香港特别行政区基本法", .upholdBasicLaw),
     ("效忠中华人民共和国香港特别行政区", .bearAllegianceToHksar),
     ("遵守法律", .abideByLaw),
     ("保守秘密", .upholdConfidentiality)]

@[legal_model] structure Art16PoliceNsDeptFacts where
  deptEstablishedInPoliceForce : FactStatus
  appointedByChiefExecutive : FactStatus
  priorWrittenConsultationWithOsns : FactStatus
  oathElementTaken : NsDeptHeadOathElement → FactStatus
  externalRecruitQualifiedSpecialistOrTech : FactStatus

@[legal_model] def art16PoliceNsDepartment : LegalModel (Art16PoliceNsDeptFacts → FactStatus × FactStatus) :=
  art16HeadOathElements.withExpected
    (fun f =>
      let headValid := FactStatus.all [f.deptEstablishedInPoliceForce, f.appointedByChiefExecutive,
        f.priorWrittenConsultationWithOsns, FactStatus.all (art16HeadOathElements.expected.map f.oathElementTaken)]
      let externalHirePermitted := f.deptEstablishedInPoliceForce.and f.externalRecruitQualifiedSpecialistOrTech
      (headValid, externalHirePermitted))
    (conclusion := "第一分量为警务处国安部门设立及负责人合法就职（须行政长官任命、任命前书面征求第 48 条驻港国安公署意见、就职时完成四项宣誓）；第二分量为从香港特区以外聘请合格专门人员和技术人员的许可条件。")
    (scopeNote := "整合第 16 条第 1、2、3 款，未征求公署书面意见即不满足任命前置程序。")

theorem art16_police_ns_head_requires_osns_consultation (f : Art16PoliceNsDeptFacts) :
    ((art16PoliceNsDepartment.expected f).1 = .established ↔
      f.deptEstablishedInPoliceForce = .established ∧
      f.appointedByChiefExecutive = .established ∧
      f.priorWrittenConsultationWithOsns = .established ∧
      (∀ e ∈ art16HeadOathElements.expected, f.oathElementTaken e = .established)) ∧
    ((art16PoliceNsDepartment.expected f).1 = .negated ↔
      f.deptEstablishedInPoliceForce = .negated ∨
      f.appointedByChiefExecutive = .negated ∨
      f.priorWrittenConsultationWithOsns = .negated ∨
      (∃ e ∈ art16HeadOathElements.expected, f.oathElementTaken e = .negated)) ∧
    ((art16PoliceNsDepartment.expected f).2 = .established ↔
      f.deptEstablishedInPoliceForce = .established ∧ f.externalRecruitQualifiedSpecialistOrTech = .established) ∧
    ((art16PoliceNsDepartment.expected f).2 = .negated ↔
      f.deptEstablishedInPoliceForce = .negated ∨ f.externalRecruitQualifiedSpecialistOrTech = .negated) := by
  refine ⟨?_, ?_, FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩
  · change FactStatus.all [f.deptEstablishedInPoliceForce, f.appointedByChiefExecutive,
        f.priorWrittenConsultationWithOsns, FactStatus.all (art16HeadOathElements.expected.map f.oathElementTaken)] = .established ↔ _
    rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨hd, ha, hc, ho⟩; exact ⟨hd, ha, hc, fun e hmem => ho _ (List.mem_map_of_mem hmem)⟩
    · rintro ⟨hd, ha, hc, ho⟩; refine ⟨hd, ha, hc, fun x hx => ?_⟩; rcases List.mem_map.mp hx with ⟨e, hmem, rfl⟩; exact ho e hmem
  · change FactStatus.all [f.deptEstablishedInPoliceForce, f.appointedByChiefExecutive,
        f.priorWrittenConsultationWithOsns, FactStatus.all (art16HeadOathElements.expected.map f.oathElementTaken)] = .negated ↔ _
    rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rw [all_eq_negated_iff]
    constructor
    · rintro (hd | ha | hc | ⟨x, hx, hneg⟩)
      · exact Or.inl hd
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr (Or.inl hc))
      · rcases List.mem_map.mp hx with ⟨e, hmem, rfl⟩; exact Or.inr (Or.inr (Or.inr ⟨e, hmem, hneg⟩))
    · rintro (hd | ha | hc | ⟨e, hmem, hneg⟩)
      · exact Or.inl hd
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inr (Or.inr (Or.inr ⟨_, List.mem_map_of_mem hmem, hneg⟩))

/-- 第 17 条警务处维护国家安全部门的六项法定职责。 -/
@[legal_model, legal_non_action] inductive PoliceNsDeptDuty where
  | collectAnalyzeIntel
  | deployCoordinateAdvanceMeasures
  | investigateNsCrimes
  | counterInterferenceAndNsReview
  | executeCommitteeAssignments
  | otherDutiesUnderNsl
  deriving DecidableEq, Repr

@[legal_model] def art17PoliceNsDuties : LegalModel (List PoliceNsDeptDuty) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 17 "1"
    "警务处维护国家安全部门的职责为：\n（一）收集分析涉及国家安全的情报信息；\n（二）部署、协调、推进维护国家安全的措施和行动；\n（三）调查危害国家安全犯罪案件；\n（四）进行反干预调查和开展国家安全审查；\n（五）承办香港特别行政区维护国家安全委员会交办的维护国家安全工作；\n（六）执行本法所需的其他职责。").literalModel
    "第 17 条明列警务处维护国家安全部门的六项职责。"
    "办理犯罪案件具体特别措施权限另由第 43 条规制。"
    [.collectAnalyzeIntel, .deployCoordinateAdvanceMeasures, .investigateNsCrimes,
     .counterInterferenceAndNsReview, .executeCommitteeAssignments, .otherDutiesUnderNsl]

@[legal_model] def art17PoliceNsDutiesMapping : EnumerationMapping art17PoliceNsDuties :=
  art17PoliceNsDuties.mapAtoms
    [("收集分析涉及国家安全的情报信息", .collectAnalyzeIntel),
     ("部署、协调、推进维护国家安全的措施和行动", .deployCoordinateAdvanceMeasures),
     ("调查危害国家安全犯罪案件", .investigateNsCrimes),
     ("进行反干预调查和开展国家安全审查", .counterInterferenceAndNsReview),
     ("承办香港特别行政区维护国家安全委员会交办的维护国家安全工作", .executeCommitteeAssignments),
     ("执行本法所需的其他职责", .otherDutiesUnderNsl)]

@[legal_model] structure Art17DutyCheckFacts where
  isPoliceNsDept : FactStatus
  duty : PoliceNsDeptDuty

@[legal_model] def art17PoliceNsDeptCompetence : LegalModel (Art17DutyCheckFacts → FactStatus) :=
  art17PoliceNsDuties.withExpected
    (fun f => f.isPoliceNsDept.and (FactStatus.ofBool (art17PoliceNsDuties.expected.contains f.duty)))
    (conclusion := "警务处维护国家安全部门对全部六项明列职责具备法定职权。")
    (scopeNote := "不替代第 43 条具体措施的附加审批要件（如截取通讯须行政长官批准）。")

theorem art17_police_ns_competence_iff (f : Art17DutyCheckFacts) :
    art17PoliceNsDeptCompetence.expected f = f.isPoliceNsDept := by
  have hmem : art17PoliceNsDuties.expected.contains f.duty = true := by cases f.duty <;> decide
  change f.isPoliceNsDept.and (FactStatus.ofBool (art17PoliceNsDuties.expected.contains f.duty)) = f.isPoliceNsDept
  rw [hmem]
  exact FactStatus.and_established f.isPoliceNsDept

/-- 第 18 条律政司国安检控部门双轨任命程序：检控官须律政司长征得国安委同意；部门负责人须行政长官任命前书面征求驻港国安公署意见并完成四项宣誓。 -/
@[legal_model] structure Art18DojProsecutionFacts where
  appointedBySecretaryForJustice : FactStatus
  committeeConsentObtained : FactStatus
  headAppointedByChiefExecutive : FactStatus
  headPriorWrittenConsultationWithOsns : FactStatus
  headOathElementTaken : NsDeptHeadOathElement → FactStatus

@[legal_model] def art18DojNsProsecution : LegalModel (Art18DojProsecutionFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 18 "1"
    "香港特别行政区律政司设立专门的国家安全犯罪案件检控部门，负责危害国家安全犯罪案件的检控工作和其他相关法律事务。该部门检控官由律政司长征得香港特别行政区维护国家安全委员会同意后任命。").literalModel
    "第一分量为律政司国安检控部门检控官的合法任命（律政司长任命 + 任命时已事前征得香港特区维护国家安全委员会同意）；第二分量为该部门负责人的合法任命就职（行政长官任命 + 任命前书面征求第 48 条驻港国安公署意见 + 四项就职宣誓）。"
    "显性区分两类任命的审批对象：检控官须在任命前征得香港国安委同意（`committeeConsentObtained` 按任命时点是否已取得事前同意核定：事后补同意录为 `.negated`，时序不清录为 `.undetermined`，不将补同意视作有效事前同意）；负责人须事前书面征求驻港国安公署意见。"
    (fun f =>
      let prosecutorValid := f.appointedBySecretaryForJustice.and f.committeeConsentObtained
      let headValid := FactStatus.all [f.headAppointedByChiefExecutive, f.headPriorWrittenConsultationWithOsns,
        FactStatus.all (art16HeadOathElements.expected.map f.headOathElementTaken)]
      (prosecutorValid, headValid))
    (supporting := [.related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 18 "2"
      "律政司国家安全犯罪案件检控部门负责人由行政长官任命，行政长官任命前须书面征求本法第四十八条规定的机构的意见。律政司国家安全犯罪案件检控部门负责人在就职时应当宣誓拥护中华人民共和国香港特别行政区基本法，效忠中华人民共和国香港特别行政区，遵守法律，保守秘密。")
      "第 18 条第 2 款规定律政司国安检控部门负责人的任命程序与宣誓内容。"])

theorem art18_prosecutor_vs_head_appointment_iff (f : Art18DojProsecutionFacts) :
    ((art18DojNsProsecution.expected f).1 = .established ↔
      f.appointedBySecretaryForJustice = .established ∧ f.committeeConsentObtained = .established) ∧
    ((art18DojNsProsecution.expected f).1 = .negated ↔
      f.appointedBySecretaryForJustice = .negated ∨ f.committeeConsentObtained = .negated) ∧
    ((art18DojNsProsecution.expected f).2 = .established ↔
      f.headAppointedByChiefExecutive = .established ∧
      f.headPriorWrittenConsultationWithOsns = .established ∧
      (∀ e ∈ art16HeadOathElements.expected, f.headOathElementTaken e = .established)) ∧
    ((art18DojNsProsecution.expected f).2 = .negated ↔
      f.headAppointedByChiefExecutive = .negated ∨
      f.headPriorWrittenConsultationWithOsns = .negated ∨
      (∃ e ∈ art16HeadOathElements.expected, f.headOathElementTaken e = .negated)) := by
  refine ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _, ?_, ?_⟩
  · change FactStatus.all [f.headAppointedByChiefExecutive, f.headPriorWrittenConsultationWithOsns,
        FactStatus.all (art16HeadOathElements.expected.map f.headOathElementTaken)] = .established ↔ _
    rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨ha, hc, ho⟩; exact ⟨ha, hc, fun e hmem => ho _ (List.mem_map_of_mem hmem)⟩
    · rintro ⟨ha, hc, ho⟩; refine ⟨ha, hc, fun x hx => ?_⟩; rcases List.mem_map.mp hx with ⟨e, hmem, rfl⟩; exact ho e hmem
  · change FactStatus.all [f.headAppointedByChiefExecutive, f.headPriorWrittenConsultationWithOsns,
        FactStatus.all (art16HeadOathElements.expected.map f.headOathElementTaken)] = .negated ↔ _
    rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rw [all_eq_negated_iff]
    constructor
    · rintro (ha | hc | ⟨x, hx, hneg⟩)
      · exact Or.inl ha
      · exact Or.inr (Or.inl hc)
      · rcases List.mem_map.mp hx with ⟨e, hmem, rfl⟩; exact Or.inr (Or.inr ⟨e, hmem, hneg⟩)
    · rintro (ha | hc | ⟨e, hmem, hneg⟩)
      · exact Or.inl ha
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr ⟨_, List.mem_map_of_mem hmem, hneg⟩)

@[legal_model] structure Art19FundingFacts where
  approvedByChiefExecutive : FactStatus
  dedicatedAppropriationAndStaffingIssued : FactStatus
  annualReportSubmittedToLegCo : FactStatus

@[legal_model] structure Art19FundingOutcome where
  specialAppropriationExemptFromLocalLimits : FactStatus
  legCoAnnualReportCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19DedicatedFunding : LegalModel (Art19FundingFacts → Art19FundingOutcome) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 19 "1"
    "经行政长官批准，香港特别行政区政府财政司长应当从政府一般收入中拨出专门款项支付关于维护国家安全的开支并核准所涉及的人员编制，不受香港特别行政区现行有关法律规定的限制。财政司长须每年就该款项的控制和管理向立法会提交报告。").literalModel
    "经行政长官批准后，财政司长从政府一般收入拨出维护国家安全专门款项并核准人员编制不受香港现行有关法律限制，同时财政司长负有每年向立法会提交该款项控制和管理报告的独立法定义务。"
    "豁免现行本地财务审批限制不免除每年向立法会提交控制和管理报告的义务。"
    (fun f =>
      { specialAppropriationExemptFromLocalLimits := f.approvedByChiefExecutive.and f.dedicatedAppropriationAndStaffingIssued
        legCoAnnualReportCompliant := f.annualReportSubmittedToLegCo })

theorem art19_funding_and_annual_report_iff (f : Art19FundingFacts) :
    ((art19DedicatedFunding.expected f).specialAppropriationExemptFromLocalLimits = .established ↔
      f.approvedByChiefExecutive = .established ∧ f.dedicatedAppropriationAndStaffingIssued = .established) ∧
    ((art19DedicatedFunding.expected f).specialAppropriationExemptFromLocalLimits = .negated ↔
      f.approvedByChiefExecutive = .negated ∨ f.dedicatedAppropriationAndStaffingIssued = .negated) ∧
    ((art19DedicatedFunding.expected f).legCoAnnualReportCompliant = f.annualReportSubmittedToLegCo) :=
  ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _, rfl⟩

/-! ## 四、匿名临界回归样例 -/

example :
    (art5CriminalRuleOfLaw.expected ⟨.negated, .negated, .established, .negated, .established⟩) =
      ⟨.negated, .established, .established, .established⟩ := rfl

example :
    (art18DojNsProsecution.expected ⟨.established, .negated, .established, .established, fun _ => .established⟩) =
      (.negated, .established) := rfl

end CnLaw.Semantics.Constitutional.HongKongNationalSecurity.GeneralAndOrgans
