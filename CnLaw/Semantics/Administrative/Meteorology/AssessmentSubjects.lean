import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国气象法》大气环境影响评价资料义务与第 38 条第 3 项

全国骨架现行文本（`cn_04_037`，2016-11-07 施行，核对日期 2026-12-15）。
公开官方来源：国家法律法规数据库 https://flk.npc.gov.cn/

本模块核对统一缺陷线索 `21fb88910902` 所涉第 34 条第 2 款与第 38 条第 3 项
义务主体与处罚对象的衔接，并建模第 34 条第 1 款气候可行性论证及第 38 条
引言责令改正、警告与罚款上限。既有 `Meteorology/Media.lean` 覆盖第 24、25、
38 条第 2 项，本模块不修改该文件，聚焦第 34 条与第 38 条第 3 项。
- 第 34 条第 1 款：各级气象主管机构应组织对城市规划、国家重点建设工程、
  重大区域性经济开发项目和大型太阳能、风能等气候资源开发利用项目进行气候可行性论证。
- 第 34 条第 2 款：具有大气环境影响评价资质的单位进行工程建设项目大气环境
  影响评价时，应使用符合国家气象技术标准的气象资料。
- 第 38 条第 3 项：从事大气环境影响评价的单位进行工程建设项目大气环境影响
  评价时，使用的气象资料不符合国家气象技术标准的。
- 第 38 条引言：由有关气象主管机构按照权限责令改正，给予警告，可以并处
  五万元以下的罚款。

共用口径：金额以整数“分”计，五万元为 5,000,000 分；不以零元表示不处罚。
“具有资质”“符合标准”等事实由外部核定，未查明与已否定分开。候选解释均为
待法学复核的未定性线索，不进入现行规则集。
-/

namespace CnLaw.Semantics.Meteorology.AssessmentSubjects
open CnLaw CnLaw.Organization CnLaw.Interpretation

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_est_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_est_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem ofBool_est (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> simp [FactStatus.ofBool]

/-! ## 第 34 条第 1 款：气候可行性论证 -/

@[legal_source] def art34p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_037", "2016-11-07", ArticleId.ordinary 34, "1"⟩
  quotation := "各级气象主管机构应当组织对城市规划、国家重点建设工程、重大区域性经济开发项目和大型太阳能、风能等气候资源开发利用项目进行气候可行性论证。"

@[legal_model] structure ClimateProjectFacts where
  /-- 四类项目分别核实：城市规划、国家重点建设工程、重大区域性经济开发项目、
  大型太阳能、风能等气候资源开发利用项目。 -/
  urbanPlanning : FactStatus
  nationalKeyProject : FactStatus
  majorRegionalDevelopment : FactStatus
  largeSolarWindProject : FactStatus
  /-- 气象主管机构已组织气候可行性论证。 -/
  organizedDemonstration : FactStatus

@[legal_model] def coveredClimateProject (f : ClimateProjectFacts) : FactStatus :=
  ((f.urbanPlanning.or f.nationalKeyProject).or f.majorRegionalDevelopment).or
    f.largeSolarWindProject

/-- 属于四类项目时应组织气候可行性论证；不属于则不触发。 -/
@[legal_model] def demonstrationChain (f : ClimateProjectFacts) : FactStatus :=
  (coveredClimateProject f).not.or f.organizedDemonstration

@[legal_model] def climateDemonstrationModel :
    LegalModel (ClimateProjectFacts → FactStatus) :=
  ⟨{ source := art34p1
     methods := [.literal]
     conclusion := "四类列明项目属于气候可行性论证范围；属于范围时应由各级气象主管机构组织论证。"
     scopeNote := "仅核对第 34 条第 1 款项目范围与组织义务，不判断论证内容、程序或实际完成质量。"
     externalFacts := ["项目是否属于四类范围及气象主管机构是否实际组织论证。"] },
   demonstrationChain⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem climateProject_covered_iff (f : ClimateProjectFacts) :
    coveredClimateProject f = .established ↔
      f.urbanPlanning = .established ∨ f.nationalKeyProject = .established ∨
        f.majorRegionalDevelopment = .established ∨
        f.largeSolarWindProject = .established := by
  unfold coveredClimateProject
  simp only [or_est_iff]
  grind

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem demonstrationChain_iff (f : ClimateProjectFacts) :
    demonstrationChain f = .established ↔
      coveredClimateProject f = .negated ∨ f.organizedDemonstration = .established := by
  unfold demonstrationChain
  rw [or_est_iff, not_est_iff]

/-! ## 第 34 条第 2 款与第 38 条第 3 项：环评单位资料义务及处罚对象 -/

@[legal_source] def art34p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_037", "2016-11-07", ArticleId.ordinary 34, "2"⟩
  quotation := "具有大气环境影响评价资质的单位进行工程建设项目大气环境影响评价时，应当使用符合国家气象技术标准的气象资料。"

@[legal_source] def art38Intro : LawSource.SourceText where
  provision := ⟨.registered "cn_04_037", "2016-11-07", ArticleId.ordinary 38, "1"⟩
  quotation := "违反本法规定，有下列行为之一的，由有关气象主管机构按照权限责令改正，给予警告，可以并处五万元以下的罚款：\n（一）非法向社会发布公众气象预报、灾害性天气警报的；\n（二）广播、电视、报纸、电信等媒体向社会传播公众气象预报、灾害性天气警报，不使用气象主管机构所属的气象台站提供的适时气象信息的；\n（三）从事大气环境影响评价的单位进行工程建设项目大气环境影响评价时，使用的气象资料不符合国家气象技术标准的。"

@[legal_source] def art38p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_037", "2016-11-07", ArticleId.ordinary 38, "1.3"⟩
  quotation := "（三）从事大气环境影响评价的单位进行工程建设项目大气环境影响评价时，使用的气象资料不符合国家气象技术标准的。"

/-- 环评单位资料义务与处罚对象相关事实，全部为外部核定输入。 -/
@[legal_model] structure EIAFacts where
  /-- 从事工程建设项目大气环境影响评价。 -/
  engagedInAtmosphericEIA : FactStatus
  /-- 具有大气环境影响评价资质。 -/
  hasQualification : FactStatus
  /-- 具备相应技术能力（仅用于解释“资质”的候选对照）。 -/
  hasTechnicalCapability : FactStatus
  /-- 使用的气象资料符合国家气象技术标准。 -/
  usesStandardData : FactStatus
  /-- 有关气象主管机构按照权限处理。 -/
  competentAuthority : FactStatus

/-- 第 34 条第 2 款形式资质主体的义务违反：有资质、从事环评并使用不合标准资料。 -/
@[legal_model] def formalDutyViolation (f : EIAFacts) : FactStatus :=
  (f.engagedInAtmosphericEIA.and f.hasQualification).and f.usesStandardData.not

/-- 将“资质”替换为“具备相应技术能力”的候选义务违反（非原文表述）。 -/
@[legal_model] def capabilityDutyViolation (f : EIAFacts) : FactStatus :=
  (f.engagedInAtmosphericEIA.and f.hasTechnicalCapability).and f.usesStandardData.not

/-- 第 38 条第 3 项字面对象：从事环评且使用的资料不符合标准。 -/
@[legal_model] def penalty38Literal (f : EIAFacts) : FactStatus :=
  f.engagedInAtmosphericEIA.and f.usesStandardData.not

/-- 将第 38 条第 3 项对象限缩为第 34 条第 2 款形式资质主体的候选读法。 -/
@[legal_model] def penalty38Linked (f : EIAFacts) : FactStatus :=
  (f.engagedInAtmosphericEIA.and f.hasQualification).and f.usesStandardData.not

@[legal_model] def eiaDutyModel :
    LegalModel ((EIAFacts → FactStatus) × (EIAFacts → FactStatus)) :=
  ⟨{ source := art34p2
     methods := [.literal]
     conclusion := "第 34 条第 2 款义务主体限于具有大气环境影响评价资质的单位，且以进行工程建设项目大气环境影响评价为适用情形，要求使用符合国家气象技术标准的气象资料。"
     scopeNote := "仅核对第 34 条第 2 款列明主体、行为与资料标准，不判断第 38 条处罚或其他法律处罚。"
     externalFacts := ["单位是否从事工程建设项目大气环境影响评价、是否具有该资质及所用资料是否符合国家气象技术标准。"] },
   (formalDutyViolation, capabilityDutyViolation)⟩

/-- 第 38 条引言：责令改正、警告与五万元以下罚款权限；罚款可并处而非必须。 -/
@[legal_model] def fineCapFen : Nat := 5000000

@[legal_model] def fineCapModel : LegalModel Nat :=
  ⟨{ source := art38Intro
     methods := [.literal]
     conclusion := "五万元换算为整数分：5,000,000 分。"
     scopeNote := "仅登记罚款上限数额，不决定具体罚款额或是否并处罚款。"
     assumptions := ["一元等于一百分。"] },
   fineCapFen⟩

@[legal_model] def finePermissible (triggered : FactStatus) (amountFen : Nat) : FactStatus :=
  triggered.and (.ofBool (decide (amountFen ≤ fineCapFen)))

@[legal_model] def penalty38Model :
    LegalModel (FactStatus → Nat → FactStatus) :=
  ⟨{ source := art38Intro
     methods := [.literal]
     conclusion := "违反本法规定且由有关气象主管机构按照权限处理的，责令改正、给予警告，可以并处五万元以下的罚款；五万元换算为 5,000,000 分。"
     scopeNote := "仅核对罚款上限的许可范围，不判断是否应当罚款、最低额或其他处罚种类；零元不表示实际处罚。"
     assumptions := ["罚款金额以非负整数分计，五万元等于 5,000,000 分。"]
     externalFacts := ["违法行为成立、有权气象主管机构及拟处罚金额。"] },
   finePermissible⟩

@[legal_model] def penaltyItemModel :
    LegalModel ((EIAFacts → FactStatus) × (EIAFacts → FactStatus)) :=
  ⟨{ source := art38p3
     methods := [.literal, .systematic]
     supporting := [⟨art38Intro, .relatedProvision, "第 38 条引言规定处理机关及共同法律后果。"⟩,
       ⟨art34p2, .relatedProvision, "第 34 条第 2 款以具有资质的单位为义务主体。"⟩]
     conclusion := "第 38 条第 3 项字面处罚对象为从事大气环境影响评价并使用不合标准气象资料的单位；是否须与第 34 条第 2 款资质主体一致，条文存在并列解释空间。"
     scopeNote := "仅比较第 38 条第 3 项字面对象与限缩衔接两种读法，不判断处罚是否合法或是否属于立法瑕疵。"
     externalFacts := ["是否从事工程建设项目大气环境影响评价、是否具有资质及所用资料是否符合国家气象技术标准。"] },
   (penalty38Literal, penalty38Linked)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem formalDutyViolation_iff (f : EIAFacts) :
    formalDutyViolation f = .established ↔
      f.engagedInAtmosphericEIA = .established ∧ f.hasQualification = .established ∧
        f.usesStandardData = .negated := by
  unfold formalDutyViolation
  simp only [FactStatus.and_eq_established_iff, not_est_iff]
  constructor
  · rintro ⟨⟨he, hq⟩, hs⟩
    exact ⟨he, hq, hs⟩
  · rintro ⟨he, hq, hs⟩
    exact ⟨⟨he, hq⟩, hs⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem capabilityDutyViolation_iff (f : EIAFacts) :
    capabilityDutyViolation f = .established ↔
      f.engagedInAtmosphericEIA = .established ∧
        f.hasTechnicalCapability = .established ∧ f.usesStandardData = .negated := by
  unfold capabilityDutyViolation
  simp only [FactStatus.and_eq_established_iff, not_est_iff]
  constructor
  · rintro ⟨⟨he, hq⟩, hs⟩
    exact ⟨he, hq, hs⟩
  · rintro ⟨he, hq, hs⟩
    exact ⟨⟨he, hq⟩, hs⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem penalty38Literal_iff (f : EIAFacts) :
    penalty38Literal f = .established ↔
      f.engagedInAtmosphericEIA = .established ∧ f.usesStandardData = .negated := by
  unfold penalty38Literal
  simp only [FactStatus.and_eq_established_iff, not_est_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem penalty38Linked_iff (f : EIAFacts) :
    penalty38Linked f = .established ↔
      f.engagedInAtmosphericEIA = .established ∧ f.hasQualification = .established ∧
        f.usesStandardData = .negated := by
  unfold penalty38Linked
  simp only [FactStatus.and_eq_established_iff, not_est_iff]
  constructor
  · rintro ⟨⟨he, hq⟩, hs⟩
    exact ⟨he, hq, hs⟩
  · rintro ⟨he, hq, hs⟩
    exact ⟨⟨he, hq⟩, hs⟩

/-- 义务主体与处罚对象字面范围不一致：无形式资质时第 34 条第 2 款义务不成立，
第 38 条第 3 项字面要件仍可成立。防误报；不作为缺陷入库；待法学复核。 -/
theorem subject_scope_separation (f : EIAFacts)
    (hq : f.hasQualification = .negated)
    (he : f.engagedInAtmosphericEIA = .established)
    (hs : f.usesStandardData = .negated) :
    formalDutyViolation f = .negated ∧ penalty38Literal f = .established := by
  constructor
  · unfold formalDutyViolation
    rw [hq]
    cases f.engagedInAtmosphericEIA <;> rfl
  · exact (penalty38Literal_iff f).mpr ⟨he, hs⟩

/-- 在无形式资质、从事环评且资料不合标准的合成场景上，字面处罚对象与限缩衔接读法相反。
防误报；不作为缺陷入库；待法学复核。 -/
theorem penalty_scope_readings_disagree :
    DisagreeOn
      (fun f : EIAFacts =>
        f.hasQualification = .negated ∧
        f.engagedInAtmosphericEIA = .established ∧
        f.usesStandardData = .negated)
      (fun f => penalty38Literal f = .established)
      (fun f => penalty38Linked f = .established) := by
  refine ⟨{ engagedInAtmosphericEIA := .established, hasQualification := .negated,
            hasTechnicalCapability := .negated, usesStandardData := .negated,
            competentAuthority := .established }, ?_, Or.inl ⟨?_, ?_⟩⟩
  · simp
  · simp [penalty38Literal, FactStatus.and, FactStatus.not]
  · intro h
    simp [penalty38Linked, FactStatus.and, FactStatus.not] at h

/-- 第 34 条第 2 款：在无形式资质但具备技术能力的合成场景上，形式资质义务违反读法与
能力替代义务违反读法相反，不涉及第 38 条处罚对象。防误报；不作为缺陷入库；待法学复核。 -/
theorem capability_reading_disagree :
    DisagreeOn
      (fun f : EIAFacts =>
        f.hasQualification = .negated ∧ f.hasTechnicalCapability = .established ∧
        f.engagedInAtmosphericEIA = .established ∧ f.usesStandardData = .negated)
      (fun f => formalDutyViolation f = .established)
      (fun f => capabilityDutyViolation f = .established) := by
  refine ⟨{ engagedInAtmosphericEIA := .established, hasQualification := .negated,
            hasTechnicalCapability := .established, usesStandardData := .negated,
            competentAuthority := .established }, ?_, Or.inr ⟨?_, ?_⟩⟩
  · simp
  · simp [capabilityDutyViolation, FactStatus.and, FactStatus.not]
  · intro h
    simp [formalDutyViolation, FactStatus.and, FactStatus.not] at h

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem finePermissible_iff (t : FactStatus) (n : Nat) :
    finePermissible t n = .established ↔
      t = .established ∧ n ≤ fineCapFen := by
  unfold finePermissible
  rw [FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨ht, hb⟩
    rw [ofBool_est] at hb
    exact ⟨ht, by simpa using hb⟩
  · rintro ⟨ht, hn⟩
    refine ⟨ht, ?_⟩
    rw [ofBool_est]
    simpa using hn

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem fine_boundary (t : FactStatus) :
    finePermissible t 5000000 = t ∧
    finePermissible t 5000001 = .negated := by
  cases t <;> decide

/-! 并列候选解释：均标记为 `unverified`，仅作线索复核对照。 -/

/-- 形式资质义务读法：第 34 条第 2 款限于具有资质的主体。 -/
@[legal_model] def formalQualificationCandidate : Interpretation.Candidate EIAFacts where
  id := "meteorology-34-formal-qualification"
  provisionId := "cn_04_037#art34p2"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国气象法第 34 条第 2 款"
             effectiveDate := some 20161107
             scopeNote := "按条文原文将具有大气环境影响评价资质作为义务主体条件。" }
  status := .unverified
  applies := fun f => f.engagedInAtmosphericEIA = .established
  holds := fun f => formalDutyViolation f = .established

/-- 能力替代读法：把“资质”理解为“具备相应技术能力”（实质改写候选）。 -/
@[legal_model] def capabilitySubstituteCandidate : Interpretation.Candidate EIAFacts where
  id := "meteorology-34-capability-substitute"
  provisionId := "cn_04_037#art34p2"
  methods := [.purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "以技术能力替换法定资质条件的待复核假设"
             effectiveDate := some 20161107
             scopeNote := "将资质替换为技术能力属于实质改写，并非条文原文字面含义。" }
  status := .unverified
  applies := fun f => f.engagedInAtmosphericEIA = .established
  holds := fun f => capabilityDutyViolation f = .established

/-- 第 38 条第 3 项字面对象读法：处罚对象为所有从事环评的单位。 -/
@[legal_model] def literalPenaltyCandidate : Interpretation.Candidate EIAFacts where
  id := "meteorology-38-literal-subject"
  provisionId := "cn_04_037#art38p3"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国气象法第 38 条第 3 项"
             effectiveDate := some 20161107
             scopeNote := "按第 38 条第 3 项原文以从事大气环境影响评价的单位为对象。" }
  status := .unverified
  applies := fun f => f.engagedInAtmosphericEIA = .established
  holds := fun f => penalty38Literal f = .established

/-- 第 38 条第 3 项限缩衔接读法：将资质主体条件借入处罚对象。 -/
@[legal_model] def linkedPenaltyCandidate : Interpretation.Candidate EIAFacts where
  id := "meteorology-38-linked-subject"
  provisionId := "cn_04_037#art38p3"
  methods := [.systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "将第 34 条第 2 款资质条件衔接至第 38 条第 3 项的待复核假设"
             effectiveDate := some 20161107
             scopeNote := "以体系解释限缩第 38 条第 3 项对象，条文本身未重复资质要件。" }
  status := .unverified
  applies := fun f => f.engagedInAtmosphericEIA = .established
  holds := fun f => penalty38Linked f = .established

@[legal_model] def eiaCandidates (_ : Unit) : List (Interpretation.Candidate EIAFacts) :=
  [formalQualificationCandidate, capabilitySubstituteCandidate,
    literalPenaltyCandidate, linkedPenaltyCandidate]

@[legal_model] def eiaCandidatesModel :
    LegalModel (Unit → List (Interpretation.Candidate EIAFacts)) :=
  ⟨{ source := art34p2
     methods := [.literal, .systematic, .purposive]
     supporting := [⟨art38p3, .relatedProvision, "第 38 条第 3 项的处罚对象表述。"⟩,
       ⟨art38Intro, .relatedProvision, "第 38 条共同处理机关与后果。"⟩]
     conclusion := "就资质主体与第 38 条第 3 项处罚对象衔接并列形式资质、能力替代、字面对象与限缩衔接四项待复核解释。"
     scopeNote := "候选解释均不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。"
     externalFacts := ["是否从事环评、是否具有法定资质、技术能力及所用资料是否符合标准。"] },
   eiaCandidates⟩

/-- 四项候选均不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem readingCandidates_pending :
    (eiaCandidatesModel.expected ()).all (fun c => c.status = .unverified) = true ∧
    formalQualificationCandidate.isCurrent = false ∧
    capabilitySubstituteCandidate.isCurrent = false ∧
    literalPenaltyCandidate.isCurrent = false ∧
    linkedPenaltyCandidate.isCurrent = false := by
  simp [eiaCandidatesModel, eiaCandidates, formalQualificationCandidate, capabilitySubstituteCandidate,
    literalPenaltyCandidate, linkedPenaltyCandidate,
    Interpretation.Candidate.isCurrent, Interpretation.CandidateStatus.inCurrentRuleSet]

section NormVerifyProjections

@[legal_model, legal_non_action] inductive AssessmentSubjectsNormClause where
  | nvArt34P1R1
  | nvArt34P2R1
  | nvArt38P1R1
  | nvArt38P1R2
  | nvArt38P1R3
  | nvArt38P1R4
  | nvArt38P1FullItem1
  | nvArt38P1FullItem2
  | nvArt38P1FullItem3
  deriving DecidableEq

@[legal_model] def nvArt34P1R1Model : LegalModel (List AssessmentSubjectsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 34 "1"
    "各级气象主管机构应当组织对城市规划、国家重点建设工程、重大区域性经济开发项目和大型太阳能、风能等气候资源开发利用项目进行气候可行性论证。").literalModel
    "第34条（1）条文规范语义映射。"
    "仅承接第34条（1）对应条文原文。"
    [.nvArt34P1R1]
@[legal_model] def nvArt34P1R1Map : LegalModel.EnumerationMapping nvArt34P1R1Model :=
  nvArt34P1R1Model.mapSingleExplicit "各级气象主管机构应当组织对城市规划、国家重点建设工程、重大区域性经济开发项目和大型太阳能、风能等气候资源开发利用项目进行气候可行性论证"
  [.nvArt34P1R1]
@[norm_projection] def nvArt34P1R1Projection : LegalModel.EnumerationProjection nvArt34P1R1Model :=
  nvArt34P1R1Map.statement .duty "各级气象主管机构"
    (decode := nvArt34P1R1Map.decodeExact "应当组织对城市规划、国家重点建设工程、重大区域性经济开发项目和大型太阳能、风能等气候资源开发利用项目进行气候可行性论证" "各级气象主管机构应当组织对城市规划、国家重点建设工程、重大区域性经济开发项目和大型太阳能、风能等气候资源开发利用项目进行气候可行性论证")

@[legal_model] def nvArt34P2R1Model : LegalModel (List AssessmentSubjectsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 34 "2"
    "具有大气环境影响评价资质的单位进行工程建设项目大气环境影响评价时，应当使用符合国家气象技术标准的气象资料。").literalModel
    "第34条（2）条文规范语义映射。"
    "仅承接第34条（2）对应条文原文。"
    [.nvArt34P2R1]
@[legal_model] def nvArt34P2R1Map : LegalModel.EnumerationMapping nvArt34P2R1Model :=
  nvArt34P2R1Model.mapSingleExplicit "具有大气环境影响评价资质的单位进行工程建设项目大气环境影响评价时，应当使用符合国家气象技术标准的气象资料" [.nvArt34P2R1]
@[norm_projection] def nvArt34P2R1Projection : LegalModel.EnumerationProjection nvArt34P2R1Model :=
  nvArt34P2R1Map.statement .duty "具有大气环境影响评价资质的单位"
    (decode := nvArt34P2R1Map.decodeExact "进行工程建设项目大气环境影响评价时，应当使用符合国家气象技术标准的气象资料" "具有大气环境影响评价资质的单位进行工程建设项目大气环境影响评价时，应当使用符合国家气象技术标准的气象资料")
    (prerequisites := ["进行工程建设项目大气环境影响评价"])

@[legal_model] def nvArt38P1R1Model : LegalModel (List AssessmentSubjectsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 38 "1"
    "违反本法规定，有下列行为之一的，由有关气象主管机构按照权限责令改正，给予警告，可以并处五万元以下的罚款：").literalModel
    "第38条（1）条文规范语义映射。"
    "仅承接第38条（1）对应条文原文。"
    [.nvArt38P1R1]
@[legal_model] def nvArt38P1R1Map : LegalModel.EnumerationMapping nvArt38P1R1Model :=
  nvArt38P1R1Model.mapSingleExplicit "违反本法规定，有下列行为之一的，由有关气象主管机构按照权限责令改正，给予警告，可以并处五万元以下的罚款" [.nvArt38P1R1]
@[norm_projection] def nvArt38P1R1Projection : LegalModel.EnumerationProjection nvArt38P1R1Model :=
  nvArt38P1R1Map.statement .penalty "有关气象主管机构"
    (decode := nvArt38P1R1Map.decodeExact "按照权限责令改正，给予警告，可以并处五万元以下的罚款" "违反本法规定，有下列行为之一的，由有关气象主管机构按照权限责令改正，给予警告，可以并处五万元以下的罚款")
    (prerequisites := ["违反本法规定", "有本条所列行为之一"])
    (quantityConstraint := some "五万元以下")

@[legal_model] def nvArt38P1R2Model : LegalModel (List AssessmentSubjectsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 38 "1.1"
    "（一）非法向社会发布公众气象预报、灾害性天气警报的；").literalModel
    "第38条（1.1）条文规范语义映射。"
    "仅承接第38条（1.1）对应条文原文。"
    [.nvArt38P1R2]
@[legal_model] def nvArt38P1R2Map : LegalModel.EnumerationMapping nvArt38P1R2Model :=
  nvArt38P1R2Model.mapSingleExplicit "非法向社会发布公众气象预报、灾害性天气警报的" [.nvArt38P1R2]
@[norm_projection] def nvArt38P1R2Projection : LegalModel.EnumerationProjection nvArt38P1R2Model :=
  nvArt38P1R2Map.statement .prohibition "任何单位或个人"
    (decode := nvArt38P1R2Map.decodeExact "不得非法向社会发布公众气象预报、灾害性天气警报" "非法向社会发布公众气象预报、灾害性天气警报的")

@[legal_model] def nvArt38P1R3Model : LegalModel (List AssessmentSubjectsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 38 "1.2"
    "（二）广播、电视、报纸、电信等媒体向社会传播公众气象预报、灾害性天气警报，不使用气象主管机构所属的气象台站提供的适时气象信息的；").literalModel
    "第38条（1.2）条文规范语义映射。"
    "仅承接第38条（1.2）对应条文原文。"
    [.nvArt38P1R3]
@[legal_model] def nvArt38P1R3Map : LegalModel.EnumerationMapping nvArt38P1R3Model :=
  nvArt38P1R3Model.mapSingleExplicit "广播、电视、报纸、电信等媒体向社会传播公众气象预报、灾害性天气警报，不使用气象主管机构所属的气象台站提供的适时气象信息的" [.nvArt38P1R3]
@[norm_projection] def nvArt38P1R3Projection : LegalModel.EnumerationProjection nvArt38P1R3Model :=
  nvArt38P1R3Map.statement .duty "广播、电视、报纸、电信等媒体"
    (decode := nvArt38P1R3Map.decodeExact "向社会传播公众气象预报、灾害性天气警报时，应当使用气象主管机构所属的气象台站提供的适时气象信息" "广播、电视、报纸、电信等媒体向社会传播公众气象预报、灾害性天气警报，不使用气象主管机构所属的气象台站提供的适时气象信息的")
    (prerequisites := ["向社会传播公众气象预报、灾害性天气警报"])

@[legal_model] def nvArt38P1R4Model : LegalModel (List AssessmentSubjectsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 38 "1.3"
    "（三）从事大气环境影响评价的单位进行工程建设项目大气环境影响评价时，使用的气象资料不符合国家气象技术标准的。").literalModel
    "第38条（1.3）条文规范语义映射。"
    "仅承接第38条（1.3）对应条文原文。"
    [.nvArt38P1R4]
@[legal_model] def nvArt38P1R4Map : LegalModel.EnumerationMapping nvArt38P1R4Model :=
  nvArt38P1R4Model.mapSingleExplicit "从事大气环境影响评价的单位进行工程建设项目大气环境影响评价时，使用的气象资料不符合国家气象技术标准的" [.nvArt38P1R4]
@[norm_projection] def nvArt38P1R4Projection : LegalModel.EnumerationProjection nvArt38P1R4Model :=
  nvArt38P1R4Map.statement .duty "从事大气环境影响评价的单位"
    (decode := nvArt38P1R4Map.decodeExact "进行工程建设项目大气环境影响评价时，使用的气象资料应当符合国家气象技术标准" "从事大气环境影响评价的单位进行工程建设项目大气环境影响评价时，使用的气象资料不符合国家气象技术标准的")
    (prerequisites := ["进行工程建设项目大气环境影响评价"])

@[legal_model] def nvArt38P1FullItemsModel : LegalModel (List AssessmentSubjectsNormClause) :=
  art38Intro.literalModel
    "第38条第1款三项列举违法行为完整映射。"
    "仅承接第38条第1款全段三项列举原文映射。"
    [.nvArt38P1FullItem1, .nvArt38P1FullItem2, .nvArt38P1FullItem3]
@[legal_model] def nvArt38P1FullItemsMap : LegalModel.EnumerationMapping nvArt38P1FullItemsModel :=
  nvArt38P1FullItemsModel.mapAtoms [
    ("（一）非法向社会发布公众气象预报、灾害性天气警报的", .nvArt38P1FullItem1),
    ("（二）广播、电视、报纸、电信等媒体向社会传播公众气象预报、灾害性天气警报，不使用气象主管机构所属的气象台站提供的适时气象信息的", .nvArt38P1FullItem2),
    ("（三）从事大气环境影响评价的单位进行工程建设项目大气环境影响评价时，使用的气象资料不符合国家气象技术标准的", .nvArt38P1FullItem3)
  ]

end NormVerifyProjections

end CnLaw.Semantics.Meteorology.AssessmentSubjects
