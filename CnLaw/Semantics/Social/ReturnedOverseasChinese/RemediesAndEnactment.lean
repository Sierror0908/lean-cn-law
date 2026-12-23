import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Social.ReturnedOverseasChinese.WelfareAndRights
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国归侨侨眷权益保护法》救济、法律责任与附则（第23、24、25、26、29、30条）

对应 2009-08-27 第二次修正文本（`cn_06_003`，固定镜像 `lexifina/china-law@8cfb75cfc5`）。
本模块覆盖全法其余 6 条：
- 第23条：被侵害人行政处理请求权、人民法院起诉权及侨联支持帮助义务；
- 第24条：国家机关工作人员玩忽职守或滥用职权的行政改正/处分及刑事责任；
- 第25条：任何组织或个人侵权造成财产损失或其他损害的民事责任及刑事责任；
- 第26条：违反第9条第1款非法占用土地的退还与赔偿责任，并显式并列建构“字面仅限农场、林场”与“体系承接第9条第1款农场、林场等企业”两种未核验候选读法（`Interpretation.Candidate`）并证出分歧；
- 第29条：国务院及省级人大常委会两级实施办法制定权（排斥省级以下人大常委会及地方政府）；
- 第30条：原文“本法自1991年1月1日起施行”的历史留存施行日与 2009-08-27 修正文本生效边界（采用 `TimePeriod.Ymd` 精确公历核对）。
-/

namespace CnLaw.Semantics.Social.ReturnedOverseasChinese.RemediesAndEnactment

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod
open CnLaw.Semantics.ReturnedOverseasChinese.Safeguards
open CnLaw.Semantics.Social.ReturnedOverseasChinese.WelfareAndRights
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "展开三值析取的成立充要条件"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第23条：侵害救济双路径与侨联支持帮助义务 -/

/-- 第23条明列的两种救济受理渠道。 -/
@[legal_model, legal_non_action] inductive Art23RemedyChannel where
  | relevantCompetentDepartment
  | peoplesCourt
  deriving DecidableEq, Repr

@[legal_model] def art23RemedyChannels : LegalModel (List Art23RemedyChannel) :=
  LegalModel.literal
    ⟨⟨.registered "cn_06_003", "2009-08-27", .ordinary 23, "1"⟩,
      "归侨、侨眷合法权益受到侵害时，被侵害人有权要求有关主管部门依法处理，或者向人民法院提起诉讼。归国华侨联合会应当给予支持和帮助。"⟩
    "被侵害人可择一或并行启动有关主管部门依法处理与人民法院诉讼两条救济渠道。"
    "本条不设定行政复议前置，亦不替代具体诉讼受案范围或时效审查。"
    [.relevantCompetentDepartment, .peoplesCourt]

@[legal_model] def art23RemedyChannelTerms : EnumerationMapping art23RemedyChannels :=
  art23RemedyChannels.mapAtoms
    [("有关主管部门", .relevantCompetentDepartment), ("人民法院", .peoplesCourt)]

@[legal_model, legal_organization_use] def art23RemedyChannelRefs :
    OrganizationReferences art23RemedyChannelTerms :=
  art23RemedyChannelTerms.orgRefs fun
    | .relevantCompetentDepartment => none
    | .peoplesCourt => some (.organizationType peopleCourtType)

/-- 第23条核验输入。 -/
@[legal_model] structure Art23RemedyCase where
  person : Person
  lawfulRightsInfringed : FactStatus
  chosenChannel : Option Art23RemedyChannel

/-- 第23条核验结果：行政处理请求权、法院起诉权及侨联支持帮助义务（后者不以当事人选定特定渠道为前提）。 -/
@[legal_model] structure Art23RemedyOutcome where
  canRequestDepartment : FactStatus
  canSueInCourt : FactStatus
  chosenChannelAvailable : FactStatus
  federationSupportDuty : FactStatus
  deriving DecidableEq, Repr

/-- 第23条：归侨侨眷合法权益受侵害时享有行政请求与诉讼救济权，侨联负支持和帮助义务。 -/
@[legal_model] def art23Remedies : LegalModel (Art23RemedyCase → Art23RemedyOutcome) :=
  LegalModel.literal
    art23RemedyChannels.reading.source
    "一旦确属归侨或侨眷且合法权益受侵害，主管部门处理权、法院起诉权及侨联支持帮助义务同步触发。"
    "未指明已选渠道时仅 `chosenChannelAvailable` 保持未决，不影响两项救济权及侨联义务本身。"
    (fun c =>
      let trigger := (protectedPerson.expected c.person).and c.lawfulRightsInfringed
      let chosen := match c.chosenChannel with
        | some _ => trigger
        | none => .undetermined
      ⟨trigger, trigger, chosen, trigger⟩)
    (methods := [.literal, .systematic])
    (supporting := [.related federationLevels.reading.source "第8条明确归国华侨联合会维护合法权益职责。"])
    (externalFacts := ["归侨侨眷身份、合法权益受侵害事实、当事人是否已选定救济渠道。"])

theorem art23_federation_duty_independent_of_channel (p : Person) (inf : FactStatus) :
    (art23Remedies.expected ⟨p, inf, none⟩).federationSupportDuty = (protectedPerson.expected p).and inf ∧
    (art23Remedies.expected ⟨p, inf, some .peoplesCourt⟩).canSueInCourt = (protectedPerson.expected p).and inf ∧
    (art23Remedies.expected ⟨p, inf, none⟩).chosenChannelAvailable = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第23条四字段全称刻画：同时锁定行政处理请求权、起诉权、选定渠道可用性与侨联支持义务。 -/
theorem art23_full_outcome_spec (c : Art23RemedyCase) :
    let t := (protectedPerson.expected c.person).and c.lawfulRightsInfringed
    art23Remedies.expected c =
      ⟨t, t, (match c.chosenChannel with | some _ => t | none => .undetermined), t⟩ := by
  cases c with
  | mk p inf ch => cases ch <;> rfl

/-! ## 第24条：国家机关工作人员玩忽职守或滥用职权责任 -/

/-- 第24条明列的两类职务违法行为。 -/
@[legal_model, legal_action] inductive Art24OfficialMisconduct where
  | neglectOfDuty
  | abuseOfPower
  deriving DecidableEq, Repr

@[legal_model] def art24OfficialMisconducts : LegalModel (List Art24OfficialMisconduct) :=
  art23RemedyChannels.atSource
    (art23RemedyChannels.reading.source.atPosition (.ordinary 24) "1"
      "国家机关工作人员玩忽职守或者滥用职权，致使归侨、侨眷合法权益受到损害的，其所在单位或者上级主管机关应当责令改正或者给予行政处分；构成犯罪的，依法追究刑事责任。")
    [.neglectOfDuty, .abuseOfPower]
    "国家机关工作人员实施玩忽职守或者滥用职权任一行为并致害的，即满足第24条行为要件。"
    "共享动作映射仅保留履职违失或滥用职权抽象动作，具体定性由外部核定。"

@[legal_model] def art24OfficialMisconductTerms : EnumerationMapping art24OfficialMisconducts :=
  art24OfficialMisconducts.mapAtoms
    [("玩忽职守", .neglectOfDuty), ("滥用职权", .abuseOfPower)]

@[legal_model] def art24OfficialMisconductActions :
    LegalModel (Art24OfficialMisconduct → List Shared.ActionVocabulary.Action) :=
  art24OfficialMisconducts.withExpected fun
    | .neglectOfDuty => [.beResponsible]
    | .abuseOfPower => [.exerciseAuthority]

/-- 第24条核验输入。 -/
@[legal_model] structure Art24LiabilityCase where
  isStateOrganStaff : FactStatus
  neglectOfDuty : FactStatus
  abuseOfPower : FactStatus
  victim : Person
  causedHarmToLawfulRights : FactStatus
  constitutesCrime : FactStatus

/-- 第24条核验结果：所在单位或上级主管机关责令改正/行政处分触发，与刑事责任独立分层。 -/
@[legal_model] structure Art24LiabilityOutcome where
  administrativeAccountability : FactStatus
  criminalLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第24条：国家机关工作人员玩忽职守或滥用职权致害归侨侨眷合法权益的行政与刑事责任。 -/
@[legal_model] def art24OfficialLiability :
    LegalModel (Art24LiabilityCase → Art24LiabilityOutcome) :=
  LegalModel.literal
    art24OfficialMisconducts.reading.source
    "主体须为国家机关工作人员，行为须有玩忽职守或滥用职权且致使归侨侨眷合法权益受损；刑事责任另须构成犯罪。"
    "非国家机关工作人员不适用本条（但仍可依第25条核查民事与刑事责任）。"
    (fun c =>
      let admin := FactStatus.all
        [c.isStateOrganStaff, c.neglectOfDuty.or c.abuseOfPower,
         protectedPerson.expected c.victim, c.causedHarmToLawfulRights]
      ⟨admin, admin.and c.constitutesCrime⟩)
    (externalFacts := ["国家机关工作人员身份、玩忽职守或滥用职权事实、受害人身份与致害因果、是否构成犯罪。"])

theorem art24_liability_iff (c : Art24LiabilityCase) :
    (art24OfficialLiability.expected c).administrativeAccountability = .established ↔
      c.isStateOrganStaff = .established ∧
      (c.neglectOfDuty = .established ∨ c.abuseOfPower = .established) ∧
      (c.victim.returnedStatus = .established ∨ c.victim.familyStatus = .established) ∧
      c.causedHarmToLawfulRights = .established := by
  simp only [art24OfficialLiability, LegalModel.literal, protectedPerson,
    FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, or_eq_established_iff]

theorem art24_criminal_gate_preserves_undetermined (p : Person)
    (hp : protectedPerson.expected p = .established) :
    art24OfficialLiability.expected ⟨.established, .established, .negated, p, .established, .undetermined⟩ =
      ⟨.established, .undetermined⟩ := by
  simp [art24OfficialLiability, LegalModel.literal, hp, FactStatus.all, FactStatus.and, FactStatus.or]

/-- 第24条双字段全称刻画：行政问责与刑事责任在任意输入下均严格按三值门控展开。 -/
theorem art24_full_outcome_spec (c : Art24LiabilityCase) :
    let admin := FactStatus.all
      [c.isStateOrganStaff, c.neglectOfDuty.or c.abuseOfPower,
       protectedPerson.expected c.victim, c.causedHarmToLawfulRights]
    art24OfficialLiability.expected c = ⟨admin, admin.and c.constitutesCrime⟩ := by
  rfl

/-! ## 第25条：任何组织或个人侵害合法权益的民事与刑事责任 -/

/-- 第25条核验输入。 -/
@[legal_model] structure Art25LiabilityCase where
  victim : Person
  infringedLawfulRights : FactStatus
  propertyLoss : FactStatus
  otherDamage : FactStatus
  constitutesCrime : FactStatus

/-- 第25条核验结果：民事责任与刑事责任分层输出。 -/
@[legal_model] structure Art25LiabilityOutcome where
  civilLiability : FactStatus
  criminalLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第25条：任何组织或者个人侵害归侨侨眷合法权益造成财产损失或者其他损害的民事与刑事责任。 -/
@[legal_model] def art25GeneralInfringement :
    LegalModel (Art25LiabilityCase → Art25LiabilityOutcome) :=
  LegalModel.literal
    (art23RemedyChannels.reading.source.atPosition (.ordinary 25) "1"
      "任何组织或者个人侵害归侨、侨眷的合法权益，造成归侨、侨眷财产损失或者其他损害的，依法承担民事责任；构成犯罪的，依法追究刑事责任。")
    "适用主体不限国家机关，须同时核对归侨侨眷身份、侵害合法权益以及造成财产损失或其他损害任一后果；构成犯罪另行追究刑责。"
    "无财产损失亦无其他损害时不触发本条损害赔偿类民事责任，但不影响第23条救济路径或民法典停止侵害请求权。"
    (fun c =>
      let civil := FactStatus.all
        [protectedPerson.expected c.victim, c.infringedLawfulRights,
         c.propertyLoss.or c.otherDamage]
      ⟨civil, civil.and c.constitutesCrime⟩)
    (externalFacts := ["归侨侨眷身份、侵权事实、财产损失或其他损害事实、是否构成犯罪。"])

theorem art25_civil_requires_damage (p : Person)
    (hp : protectedPerson.expected p = .established) (crime : FactStatus) :
    (art25GeneralInfringement.expected ⟨p, .established, .negated, .negated, crime⟩).civilLiability = .negated ∧
    (art25GeneralInfringement.expected ⟨p, .established, .negated, .established, .negated⟩) =
      ⟨.established, .negated⟩ := by
  simp [art25GeneralInfringement, LegalModel.literal, hp, FactStatus.all, FactStatus.and, FactStatus.or]

/-- 第25条双字段全称刻画：民事责任与刑事责任在任意输入下均严格遵循三值逻辑，未决事实不塌缩。 -/
theorem art25_full_outcome_spec (c : Art25LiabilityCase) :
    let civil := FactStatus.all
      [protectedPerson.expected c.victim, c.infringedLawfulRights,
       c.propertyLoss.or c.otherDamage]
    art25GeneralInfringement.expected c = ⟨civil, civil.and c.constitutesCrime⟩ := by
  rfl

/-! ## 第26条：违反第9条第1款非法占用土地责任及跨条范围分歧（双候选读法） -/

/-- 第26条核验输入：与第9条第1款的企业类型和合法使用土地要件直接对接。 -/
@[legal_model] structure Art26LandOccupationCase where
  enterpriseKind : Option ResettlementEnterpriseKind
  resettlesReturnedChinese : FactStatus
  lawfulLandUse : FactStatus
  illegalOccupation : FactStatus
  causedLoss : FactStatus
  deriving DecidableEq, Repr

/-- 第26条单一读法下的两级后果：责令退还与造成损失时的赔偿责任。 -/
@[legal_model] structure Art26ReadingOutcome where
  orderReturnLand : FactStatus
  compensationLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第26条双读法并列输出：
- `literalFarmOrForestOnly`：严格按第26条字面“安置归侨的农场、林场”，不含“等企业”；
- `systematicArt9Scope`：按第26条句首“违反本法第九条第一款规定”体系承接第9条第1款“农场、林场等企业”。 -/
@[legal_model] structure Art26DualOutcome where
  literalFarmOrForestOnly : Art26ReadingOutcome
  systematicArt9Scope : Art26ReadingOutcome
  deriving DecidableEq, Repr

/-- 第26条：违反第9条第1款非法占用土地的退还与赔偿责任（并列展示字面范围与体系承接范围的分歧）。 -/
@[legal_model] def art26LandOccupation :
    LegalModel (Art26LandOccupationCase → Art26DualOutcome) :=
  LegalModel.literal
    (art23RemedyChannels.reading.source.atPosition (.ordinary 26) "1"
      "违反本法第九条第一款规定，非法占用安置归侨的农场、林场合法使用的土地，有关主管部门应当责令退还；造成损失的，依法承担赔偿责任。")
    "非法占用合法使用土地触发主管部门责令退还，造成损失另触发赔偿责任。第9条第1款保护“农场、林场等企业”，而第26条字面仅写“农场、林场”，对其他安置归侨企业形成两种待复核读法。"
    "本模型如实并列字面读法与体系承接读法，不擅自裁断；两读法在农场和林场情形下完全一致，仅在“其他安置归侨企业”上分歧，交由法学复核定性。"
    (fun c =>
      let core := FactStatus.all [c.resettlesReturnedChinese, c.lawfulLandUse, c.illegalOccupation]
      let literalTrigger := match c.enterpriseKind with
        | some .farm | some .forestFarm => core
        | some .otherResettlementEnterprise => .negated
        | none => .undetermined
      let systematicTrigger := match c.enterpriseKind with
        | some _ => core
        | none => .undetermined
      ⟨⟨literalTrigger, literalTrigger.and c.causedLoss⟩,
       ⟨systematicTrigger, systematicTrigger.and c.causedLoss⟩⟩)
    (methods := [.literal, .systematic])
    (supporting := [.related resettlementEnterpriseKinds.reading.source
      "第9条第1款明文保护“安置归侨的农场、林场等企业”合法使用的土地。"])
    (externalFacts := ["企业类型、是否安置归侨、土地合法使用权属、非法占用事实及是否造成损失。"])

/-- 第26条双候选读法的共同核验域：确属安置归侨企业、合法使用土地且遭非法占用。 -/
@[legal_auxiliary "第26条双读法对照的共同适用域谓词"]
private def art26CommonDomain (c : Art26LandOccupationCase) : Prop :=
  c.enterpriseKind.isSome = true ∧
  c.resettlesReturnedChinese = .established ∧
  c.lawfulLandUse = .established ∧
  c.illegalOccupation = .established

/-- 第26条字面读法候选（`unverified`，待法学复核）。 -/
@[legal_model] def art26LiteralCandidate : Interpretation.Candidate Art26LandOccupationCase :=
  { id := "cn_06_003-art26-literal-farm-forest-only"
    provisionId := "cn_06_003:26.1"
    methods := [.literal]
    basis :=
      { kind := .statutoryText
        sourceTitle := "《归侨侨眷权益保护法》第26条字面仅列“农场、林场”"
        effectiveDate := some 20090827
        scopeNote := "严格文义读法，待法学复核；尚未获有权解释确认。" }
    status := .unverified
    applies := art26CommonDomain
    holds := fun c => (art26LandOccupation.expected c).literalFarmOrForestOnly.orderReturnLand = .established }

@[legal_model] def art26LiteralCandidateBinding :
    LegalModel (Interpretation.Candidate Art26LandOccupationCase) :=
  art26LandOccupation.withExpected art26LiteralCandidate

/-- 第26条体系承接读法候选（`unverified`，待法学复核）。 -/
@[legal_model] def art26SystematicCandidate : Interpretation.Candidate Art26LandOccupationCase :=
  { id := "cn_06_003-art26-systematic-art9-enterprises"
    provisionId := "cn_06_003:26.1"
    methods := [.systematic]
    basis :=
      { kind := .statutoryText
        sourceTitle := "《归侨侨眷权益保护法》第26条承接第9条第1款“农场、林场等企业”"
        effectiveDate := some 20090827
        scopeNote := "体系承接读法，待法学复核；尚未获有权解释确认。" }
    status := .unverified
    applies := art26CommonDomain
    holds := fun c => (art26LandOccupation.expected c).systematicArt9Scope.orderReturnLand = .established }

@[legal_model] def art26SystematicCandidateBinding :
    LegalModel (Interpretation.Candidate Art26LandOccupationCase) :=
  art26LandOccupation.withExpected art26SystematicCandidate

/-- 第26条跨条范围分歧定理：对于“农场、林场”之外的其他安置归侨企业，两候选读法对第26条责令退还给出相反结论。 -/
theorem art26_farm_forest_vs_other_enterprise_disagree :
    Interpretation.DisagreeOn art26CommonDomain
      art26LiteralCandidate.holds art26SystematicCandidate.holds := by
  refine ⟨⟨some .otherResettlementEnterprise, .established, .established, .established, .negated⟩,
    ⟨rfl, rfl, rfl, rfl⟩, Or.inr ⟨rfl, by intro h; cases h⟩⟩

/-- 对于农场与林场，两种读法完全一致，且赔偿责任独立取决于造成损失与否。 -/
theorem art26_farm_and_forest_agree (loss : FactStatus) :
    let cFarm : Art26LandOccupationCase := ⟨some .farm, .established, .established, .established, loss⟩
    let cForest : Art26LandOccupationCase := ⟨some .forestFarm, .established, .established, .established, loss⟩
    (art26LandOccupation.expected cFarm).literalFarmOrForestOnly = ⟨.established, loss⟩ ∧
    (art26LandOccupation.expected cFarm).systematicArt9Scope = ⟨.established, loss⟩ ∧
    (art26LandOccupation.expected cForest).literalFarmOrForestOnly = ⟨.established, loss⟩ ∧
    (art26LandOccupation.expected cForest).systematicArt9Scope = ⟨.established, loss⟩ := by
  cases loss <;> decide

/-- 第26条双读法四字段全称刻画与精确分歧域定理：
全称锁定任意输入下字面与体系两读法的全部四项输出（含 `resettlesReturnedChinese`、`lawfulLandUse`、`illegalOccupation`、`causedLoss` 与全部企业类别），
并在共同域内精确证出两读法一致当且仅当企业并非“其他安置归侨企业”。 -/
theorem art26_full_dual_outcome_and_exact_disagreement (c : Art26LandOccupationCase) :
    let core := FactStatus.all [c.resettlesReturnedChinese, c.lawfulLandUse, c.illegalOccupation]
    let lit := match c.enterpriseKind with
      | some .farm | some .forestFarm => core
      | some .otherResettlementEnterprise => .negated
      | none => .undetermined
    let sys := match c.enterpriseKind with
      | some _ => core
      | none => .undetermined
    art26LandOccupation.expected c =
      ⟨⟨lit, lit.and c.causedLoss⟩, ⟨sys, sys.and c.causedLoss⟩⟩ ∧
    (art26CommonDomain c →
      ((art26LiteralCandidate.holds c ↔ art26SystematicCandidate.holds c) ↔
        c.enterpriseKind ≠ some .otherResettlementEnterprise)) ∧
    (c.enterpriseKind = none →
      art26LandOccupation.expected c =
        ⟨⟨.undetermined, (.undetermined : FactStatus).and c.causedLoss⟩,
         ⟨.undetermined, (.undetermined : FactStatus).and c.causedLoss⟩⟩) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    rcases h with ⟨hk, hr, hl, hi⟩
    cases c with
    | mk k r l i loss =>
      simp only at hk hr hl hi
      cases k with
      | none => cases hk
      | some k =>
        cases k <;>
          simp [art26LiteralCandidate, art26SystematicCandidate, art26LandOccupation,
            LegalModel.literal, hr, hl, hi, FactStatus.all, FactStatus.and]
  · intro hnone
    cases c with
    | mk k r l i loss =>
      simp only at hnone
      subst hnone
      rfl

/-! ## 第29条：国务院与省级人大常委会实施办法制定权 -/

/-- 第29条及常见越权对照的制定机关类别。 -/
@[legal_model, legal_non_action] inductive Art29ImplementingMaker where
  | stateCouncil
  | provincialPCSC
  deriving DecidableEq, Repr

@[legal_model] def art29ImplementingMakers : LegalModel (List Art29ImplementingMaker) :=
  art23RemedyChannels.atSource
    (art23RemedyChannels.reading.source.atPosition (.ordinary 29) "1"
      "国务院根据本法制定实施办法。")
    [.stateCouncil, .provincialPCSC]
    "第1款授予国务院制定实施办法权；第2款授予省、自治区、直辖市人大常委会根据本法和国务院实施办法制定实施办法权。"
    "省级以下人大常委会及地方人民政府不在本条两款明列制定主体之列。"
    (supporting := [.related
      (art23RemedyChannels.reading.source.atPosition (.ordinary 29) "2"
        "省、自治区、直辖市的人民代表大会常务委员会可以根据本法和国务院的实施办法，制定实施办法。")
      "第2款明确省级人大常委会的实施办法制定权限与双重上位法约束。"])

@[legal_model] def art29ImplementingMakerTerms : EnumerationMapping art29ImplementingMakers :=
  art29ImplementingMakers.mapAtoms
    [("国务院", .stateCouncil),
     ("省、自治区、直辖市的人民代表大会常务委员会", .provincialPCSC)]

@[legal_model, legal_organization_use] def art29ImplementingMakerRefs :
    OrganizationReferences art29ImplementingMakerTerms :=
  art29ImplementingMakerTerms.orgRefs fun
    | .stateCouncil => some (.organization stateCouncilOrgId)
    | .provincialPCSC => some (.organizationType localStandingCommitteeType)

/-- 第29条核验输入：区分制定主体、是否符合本法及是否符合国务院实施办法。 -/
@[legal_model] structure Art29RulemakingCase where
  maker : Option Art29ImplementingMaker
  isProvincialOrNationalLevel : FactStatus
  conformsToThisLaw : FactStatus
  conformsToStateCouncilMeasures : FactStatus
  deriving DecidableEq, Repr

/-- 第29条：国务院依据本法制定实施办法；省级人大常委会可依据本法和国务院实施办法制定实施办法。 -/
@[legal_model] def art29ImplementingMeasures : LegalModel (Art29RulemakingCase → FactStatus) :=
  LegalModel.literal
    art29ImplementingMakers.reading.source
    "国务院实施办法须根据本法；省级人大常委会实施办法须具备省级人大常委会身份且同时符合本法与国务院实施办法。"
    "省级以下人大常委会不具备本条第2款制定权（`isProvincialOrNationalLevel = .negated` 导出否定）。"
    (fun c =>
      match c.maker with
      | some .stateCouncil => c.conformsToThisLaw
      | some .provincialPCSC =>
          FactStatus.all
            [c.isProvincialOrNationalLevel, c.conformsToThisLaw, c.conformsToStateCouncilMeasures]
      | none => .undetermined)
    (methods := [.literal, .systematic])
    (supporting := art29ImplementingMakers.reading.supporting)
    (externalFacts := ["制定主体及其层级、与本法的一致性、与国务院实施办法的一致性。"])

theorem art29_provincial_requires_both_bases (c : Art29RulemakingCase) :
    art29ImplementingMeasures.expected { c with maker := some .provincialPCSC } = .established ↔
      c.isProvincialOrNationalLevel = .established ∧
      c.conformsToThisLaw = .established ∧
      c.conformsToStateCouncilMeasures = .established := by
  simp only [art29ImplementingMeasures, LegalModel.literal, FactStatus.all_eq_established_iff,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

theorem art29_subprovincial_barred (lawOk scOk : FactStatus) :
    art29ImplementingMeasures.expected ⟨some .provincialPCSC, .negated, lawOk, scOk⟩ = .negated := by
  simp [art29ImplementingMeasures, LegalModel.literal, FactStatus.all, FactStatus.and]

/-- 第29条全称刻画：覆盖国务院、省级人大常委会及主体不明全部三分支并保持三值未决传播。 -/
theorem art29_full_scope_spec (c : Art29RulemakingCase) :
    art29ImplementingMeasures.expected c =
      (match c.maker with
        | some .stateCouncil => c.conformsToThisLaw
        | some .provincialPCSC =>
            FactStatus.all [c.isProvincialOrNationalLevel, c.conformsToThisLaw, c.conformsToStateCouncilMeasures]
        | none => .undetermined) := by
  cases c with
  | mk m lv lw sc => cases m <;> rfl

/-! ## 第30条：原文施行日期与 2009 年修正文本生效边界 -/

/-- 第30条核验结果：分别刻画原文 1991-01-01 施行边界与 2009-08-27 第二次修正文本生效边界。 -/
@[legal_model] structure Art30CommencementOutcome where
  onOrAfterOriginal1991 : FactStatus
  onOrAfter2009Amendment : FactStatus
  deriving DecidableEq, Repr

/-- 第30条：2009年修正文本第30条保留原文“本法自1991年1月1日起施行。”；模型用精确公历 `Ymd` 区分两道时间边界。 -/
@[legal_model] def art30CommencementBoundary : LegalModel (Ymd → Art30CommencementOutcome) :=
  LegalModel.literal
    (art23RemedyChannels.reading.source.atPosition (.ordinary 30) "1"
      "本法自1991年1月1日起施行。")
    "本条原文记载首次制定施行日 1991-01-01；现行 2009 年第二次修正文本则自 2009-08-27 起施行。非法公历日期双项均返回未决。"
    "本模型仅提供精确公历边界核对，不替代未在 `ValidityEvents` 登记的整法效力事件，亦不裁判溯及力。"
    (fun d =>
      if !d.valid then
        ⟨.undetermined, .undetermined⟩
      else
        ⟨FactStatus.ofBool ((⟨1991, 1, 1⟩ : Ymd).le d),
         FactStatus.ofBool ((⟨2009, 8, 27⟩ : Ymd).le d)⟩)
    (methods := [.literal, .historical])
    (assumptions := ["公历有效日期采用 `CnLaw.TimePeriod.Ymd.valid` 严格校核；起算日当日计入已施行。"])

theorem art30_commencement_boundaries :
    art30CommencementBoundary.expected ⟨1990, 12, 31⟩ = ⟨.negated, .negated⟩ ∧
    art30CommencementBoundary.expected ⟨1991, 1, 1⟩ = ⟨.established, .negated⟩ ∧
    art30CommencementBoundary.expected ⟨2009, 8, 26⟩ = ⟨.established, .negated⟩ ∧
    art30CommencementBoundary.expected ⟨2009, 8, 27⟩ = ⟨.established, .established⟩ ∧
    art30CommencementBoundary.expected ⟨1991, 2, 29⟩ = ⟨.undetermined, .undetermined⟩ := by
  decide

/-- 第30条全称公历刻画：任意非法公历日期均双项返回未决；合法日期严格对应 1991-01-01 与 2009-08-27 两道有序边界。 -/
theorem art30_full_calendar_spec (d : Ymd) :
    (d.valid = false → art30CommencementBoundary.expected d = ⟨.undetermined, .undetermined⟩) ∧
    (d.valid = true →
      art30CommencementBoundary.expected d =
        ⟨FactStatus.ofBool ((⟨1991, 1, 1⟩ : Ymd).le d),
         FactStatus.ofBool ((⟨2009, 8, 27⟩ : Ymd).le d)⟩) := by
  constructor
  · intro hv; simp [art30CommencementBoundary, LegalModel.literal, hv]
  · intro hv; simp [art30CommencementBoundary, LegalModel.literal, hv]

example :
    [art23RemedyChannels.reading.source, art24OfficialMisconducts.reading.source,
     art25GeneralInfringement.reading.source, art26LandOccupation.reading.source,
     art29ImplementingMakers.reading.source, art30CommencementBoundary.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(.ordinary 23, "1"), (.ordinary 24, "1"), (.ordinary 25, "1"),
     (.ordinary 26, "1"), (.ordinary 29, "1"), (.ordinary 30, "1")] := rfl

end CnLaw.Semantics.Social.ReturnedOverseasChinese.RemediesAndEnactment
