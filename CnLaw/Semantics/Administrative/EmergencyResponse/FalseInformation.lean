import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国突发事件应对法（2024-06-28 修订，2024-11-01 施行）
商务部中国商务法规 https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=100335

第7条第二款第一句的禁令 → 第97条的传播条件 → 责令改正、警告及两项附加后果。
逐人或逐单位核定同一信息、同一行为。版别日按全国目录施行日。
只判断条文触发条件，不代替事实认定、个案处罚决定或其他法律的适用。
-/

namespace CnLaw.Semantics.EmergencyResponse
open CnLaw CnLaw.Organization
@[legal_auxiliary "固定镜像版本元数据，不判断个案时际适用"] def revision2024 : Edition.Version :=
  ⟨"cn_04_049", "法律/突发事件应对法",
   "6144f1630e0c5567955ad01cd95c9ae1e5be9ee4e192b72b915a3ea58eb8d8a8", 20241101, none⟩
inductive LawEdition where | revised2024 deriving DecidableEq
@[legal_edition_family] def family : Edition.Family LawEdition :=
  ⟨"cn_04_049", [(.revised2024, ⟨⟨"cn_04_049", "2024-06-28"⟩, "中华人民共和国突发事件应对法"⟩)],
   by decide, by decide, by decide, by decide,
   [(.revised2024, ⟨⟨"cn_04_049", "2024-06-28"⟩, revision2024⟩)]⟩
example : Edition.lookup [revision2024] "cn_04_049" 20241031 = .outsideRecordedPeriods ∧
    Edition.lookup [revision2024] "cn_04_049" 20241101 = .unique revision2024 := by decide

@[legal_source] def art7p2 : LawSource.SourceText where
  provision := .fromFamily family .revised2024 7 "2"
  quotation := "任何单位和个人不得编造、故意传播有关突发事件的虚假信息。有关人民政府和部门发现影响或者可能影响社会稳定、扰乱社会和经济管理秩序的虚假或者不完整信息的，应当及时发布准确的信息予以澄清。"

/-- 第一项为单位，第二项为个人；均指行为主体，不是澄清义务主体。 -/
@[legal_model, legal_non_action] inductive Actor where
  | entity
  | individual
  deriving DecidableEq

@[legal_model] def actors : LegalModel (List Actor) :=
  ⟨{ source := art7p2
     methods := [.literal]
     conclusion := "任何修饰两类主体，各自受禁令约束。"
     scopeNote := "限第一句，不推定单位行为可归责于特定个人。" },
   [.entity, .individual]⟩

@[legal_model] def actorMapping : LegalModel.EnumerationMapping actors :=
  { entries := [("单位", [.entity]), ("个人", [.individual])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 同一主体对同一信息的行为。故意传播中的故意与传播时明知虚假分别取证。 -/
@[legal_model] structure Conduct where
  actor : Actor
  concernsEmergency : FactStatus
  isFalse : FactStatus
  fabricated : FactStatus
  spread : FactStatus
  intentional : FactStatus
  knewFalse : FactStatus

/-- 编造本身可触及禁令，传播分支则要求故意。 -/
@[legal_model] def prohibited (c : Conduct) : FactStatus :=
  (c.concernsEmergency.and c.isFalse).and (c.fabricated.or (c.spread.and c.intentional))

@[legal_model] def ban : LegalModel (Conduct → FactStatus) :=
  ⟨{ source := art7p2
     methods := [.literal]
     conclusion := "编造与故意传播并列，故意只在传播分支单独核定。"
     scopeNote := "单位和个人适用同一禁令。仅不完整不能直接认定为虚假，不处理第二句澄清义务。"
     externalFacts := ["主体、事件关联、虚假性、编造、传播及故意分别核实。"] }, prohibited⟩

@[legal_auxiliary "三值析取的通用成立条件，供两条规则化简"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 禁令的两条独立路径。 -/
theorem ban_iff (c : Conduct) :
    ban.expected c = .established ↔
      (c.concernsEmergency = .established ∧ c.isFalse = .established) ∧
      (c.fabricated = .established ∨ c.spread = .established ∧ c.intentional = .established) := by
  change prohibited c = _ ↔ _
  simp only [prohibited, FactStatus.and_eq_established_iff, or_established]

@[legal_source] def art97 : LawSource.SourceText where
  provision := .fromFamily family .revised2024 97 "1"
  quotation := "违反本法规定，编造并传播有关突发事件的虚假信息，或者明知是有关突发事件的虚假信息而进行传播的，责令改正，给予警告；造成严重后果的，依法暂停其业务活动或者吊销其许可证件；负有直接责任的人员是公职人员的，还应当依法给予处分。"

/-- 责令改正与警告共同触发。违法性由外部依法核定，可传入第7条的判断。 -/
@[legal_model] def basic (c : Conduct) (violatesLaw : FactStatus) : FactStatus :=
  (violatesLaw.and (c.concernsEmergency.and c.isFalse)).and
    (c.spread.and (c.fabricated.or c.knewFalse))

@[legal_model] def correctionAndWarning : LegalModel (Conduct → FactStatus → FactStatus) :=
  ⟨{ source := art97
     methods := [.literal, .systematic]
     supporting := [⟨art7p2, .relatedProvision, "同版第7条第二款第一句提供相关禁令。"⟩]
     conclusion := "两支均要求传播，编造与明知择一；责令改正与警告并列，不要求严重后果。"
     scopeNote := "只判断第97条基础后果，不把故意与明知自动等同。"
     externalFacts := ["违反本法规定、信息属性、编造、传播及传播时明知。"] }, basic⟩

/-- 任一路径都不能省略传播，也不要求传播者必为编造者。 -/
theorem warning_iff (c : Conduct) (v : FactStatus) :
    correctionAndWarning.expected c v = .established ↔
      (v = .established ∧ c.concernsEmergency = .established ∧ c.isFalse = .established) ∧
      c.spread = .established ∧ (c.fabricated = .established ∨ c.knewFalse = .established) := by
  change basic c v = _ ↔ _
  simp only [basic, FactStatus.and_eq_established_iff, or_established]

/-- 同一主体仅编造未传播，触及禁令但不满足第97条。包括明知未核定的情形。 -/
theorem fabrication_without_spread (a : Actor) (intent knowledge : FactStatus) :
    let c : Conduct := ⟨a, .established, .established, .established, .negated, intent, knowledge⟩
    ban.expected c = .established ∧
      correctionAndWarning.expected c (ban.expected c) = .negated := by
  exact ⟨rfl, rfl⟩

/-- 已确认编造时，传播从否定到未定再到成立，基础后果随之改变。 -/
theorem spread_boundary (a : Actor) (spread intent knowledge : FactStatus) :
    let c : Conduct := ⟨a, .established, .established, .established, spread, intent, knowledge⟩
    correctionAndWarning.expected c (ban.expected c) = spread := by
  cases spread <;> rfl

/-- 非编造者故意传播，其他条件已核实，明知未决时警告条件也未决。 -/
theorem knowledge_boundary (a : Actor) (k : FactStatus) :
    let c : Conduct := ⟨a, .established, .established, .negated, .established, .established, k⟩
    correctionAndWarning.expected c (ban.expected c) = k := by
  cases k <;> rfl

/-- 严重后果须由本行为造成。直接责任和公职身份针对同一待处分人员。 -/
@[legal_model] structure Circumstances where
  causedSeriousConsequences : FactStatus
  directlyResponsible : FactStatus
  publicOfficial : FactStatus

/-- 两个字段各为一项法定条件判断，不在暂停业务和吊证之间代选。 -/
@[legal_model] structure Additional where
  suspendOrRevoke : FactStatus
  discipline : FactStatus
  deriving DecidableEq

@[legal_model] def additionalEffects (c : Conduct) (v : FactStatus) (s : Circumstances) :
    Additional :=
  let trigger := basic c v
  ⟨trigger.and s.causedSeriousConsequences,
   trigger.and (s.directlyResponsible.and s.publicOfficial)⟩

@[legal_model] def additional : LegalModel (Conduct → FactStatus → Circumstances → Additional) :=
  ⟨{ source := art97
     methods := [.literal]
     conclusion := "分号后两个条件分别承接基础违法行为，严重后果限定暂停业务或吊证，处分另看直接责任及公职身份。"
     scopeNote := "只识别依法处理的入口，不确定许可状况、具体处分或执行程序。"
     externalFacts := ["基础违法事实、严重后果及因果关系、具体人员的直接责任与公职身份。"] },
   additionalEffects⟩

theorem suspension_or_revocation_iff (c : Conduct) (v : FactStatus) (s : Circumstances) :
    (additional.expected c v s).suspendOrRevoke = .established ↔
      correctionAndWarning.expected c v = .established ∧
      s.causedSeriousConsequences = .established :=
  FactStatus.and_eq_established_iff _ _

theorem discipline_iff (c : Conduct) (v : FactStatus) (s : Circumstances) :
    (additional.expected c v s).discipline = .established ↔
      correctionAndWarning.expected c v = .established ∧
      s.directlyResponsible = .established ∧ s.publicOfficial = .established := by
  change (basic c v).and (s.directlyResponsible.and s.publicOfficial) = _ ↔ _
  simp only [FactStatus.and_eq_established_iff]
  rfl

/-- 基础条件未成立时，两项附加后果均不能确定触发。 -/
theorem no_additional_without_basis (c : Conduct) (v : FactStatus) (s : Circumstances)
    (h : correctionAndWarning.expected c v ≠ .established) :
    (additional.expected c v s).suspendOrRevoke ≠ .established ∧
    (additional.expected c v s).discipline ≠ .established :=
  ⟨fun e => h ((suspension_or_revocation_iff c v s).mp e).1,
   fun e => h ((discipline_iff c v s).mp e).1⟩

/-- 编造后传播：严重后果与公职人员处分可各自单独触发。 -/
example :
    let c : Conduct := ⟨.entity, .established, .established, .established, .established,
      .undetermined, .undetermined⟩
    additional.expected c (ban.expected c) ⟨.negated, .established, .established⟩ =
      ⟨.negated, .established⟩ ∧
    additional.expected c (ban.expected c) ⟨.established, .negated, .established⟩ =
      ⟨.established, .negated⟩ := by decide


/-! ## NormVerify 逐条原文—规则对照投影（第 7、97 条） -/

/-- 第 7、97 条逐条机器核验规范项。 -/
@[legal_model, legal_non_action] inductive EmergencyFalseInfoNormClause where
  | art7p1r0
  | art7p2r0
  | art7p2r1
  | art7p1TruncSeg0
  | art97p1r0
  deriving DecidableEq

-- 第 7 条
@[legal_model] def nvart7p1r0Model : LegalModel (List EmergencyFalseInfoNormClause) :=
  (family.source .revised2024 7 "1" "有关人民政府和部门应当及时向社会公布突发事件相关信息和有关突发事件应对的决定、命令、措施等信息。").literalModel
    "第 7 条第 1 款/项规范（记录 0）。"
    "仅核对第 7 条第 1 款/项对应规范。"
    [.art7p1r0]

@[legal_model] def nvart7p1r0Mapping : LegalModel.EnumerationMapping nvart7p1r0Model :=
  nvart7p1r0Model.mapSingleExplicit "有关人民政府和部门应当及时向社会公布突发事件相关信息和有关突发事件应对的决定、命令、措施等信息" [.art7p1r0]

@[norm_projection] def nvart7p1r0Projection : LegalModel.EnumerationProjection nvart7p1r0Model :=
  nvart7p1r0Mapping.statement .duty "有关人民政府和部门"
    (decode := nvart7p1r0Mapping.decodeExact "及时向社会公布突发事件相关信息和有关突发事件应对的决定、命令、措施等信息" "有关人民政府和部门应当及时向社会公布突发事件相关信息和有关突发事件应对的决定、命令、措施等信息")
    (proceduralTiming := some "及时")

@[legal_model] def nvart7p2r0Model : LegalModel (List EmergencyFalseInfoNormClause) :=
  (family.source .revised2024 7 "2" "任何单位和个人不得编造、故意传播有关突发事件的虚假信息。").literalModel
    "第 7 条第 2 款/项规范（记录 0）。"
    "仅核对第 7 条第 2 款/项对应规范。"
    [.art7p2r0]

@[legal_model] def nvart7p2r0Mapping : LegalModel.EnumerationMapping nvart7p2r0Model :=
  nvart7p2r0Model.mapSingleExplicit "任何单位和个人不得编造、故意传播有关突发事件的虚假信息" [.art7p2r0]

@[norm_projection] def nvart7p2r0Projection : LegalModel.EnumerationProjection nvart7p2r0Model :=
  nvart7p2r0Mapping.statement .prohibition "任何单位和个人"
    (decode := nvart7p2r0Mapping.decodeExact "不得编造、故意传播有关突发事件的虚假信息" "任何单位和个人不得编造、故意传播有关突发事件的虚假信息")

@[legal_model] def nvart7p2r1Model : LegalModel (List EmergencyFalseInfoNormClause) :=
  (family.source .revised2024 7 "2" "有关人民政府和部门发现影响或者可能影响社会稳定、扰乱社会和经济管理秩序的虚假或者不完整信息的，应当及时发布准确的信息予以澄清。").literalModel
    "第 7 条第 2 款/项规范（记录 1）。"
    "仅核对第 7 条第 2 款/项对应规范。"
    [.art7p2r1]

@[legal_model] def nvart7p2r1Mapping : LegalModel.EnumerationMapping nvart7p2r1Model :=
  nvart7p2r1Model.mapSingleExplicit "有关人民政府和部门发现影响或者可能影响社会稳定、扰乱社会和经济管理秩序的虚假或者不完整信息的，应当及时发布准确的信息予以澄清" [.art7p2r1]

@[norm_projection] def nvart7p2r1Projection : LegalModel.EnumerationProjection nvart7p2r1Model :=
  nvart7p2r1Mapping.statement .duty "有关人民政府和部门"
    (decode := nvart7p2r1Mapping.decodeExact "发现影响或者可能影响社会稳定、扰乱社会和经济管理秩序的虚假或者不完整信息的，应当及时发布准确的信息予以澄清" "有关人民政府和部门发现影响或者可能影响社会稳定、扰乱社会和经济管理秩序的虚假或者不完整信息的，应当及时发布准确的信息予以澄清")
    (prerequisites := ["发现影响或者可能影响社会稳定、扰乱社会和经济管理秩序的虚假或者不完整信息"])
    (proceduralTiming := some "及时")

@[legal_model] def nvart7p1TruncSeg0Model : LegalModel (List EmergencyFalseInfoNormClause) :=
  (family.source .revised2024 7 "1" "国家建立健全突发事件信息发布制度。").literalModel
    "第 7 条第 1 款上游抽取截断片段的本地完整映射。"
    "仅核对第 7 条第 1 款上游抽取截断正文。"
    [.art7p1TruncSeg0]

@[legal_model] def nvart7p1TruncSeg0Mapping : LegalModel.EnumerationMapping nvart7p1TruncSeg0Model :=
  nvart7p1TruncSeg0Model.mapSingleExplicit "国家建立健全突发事件信息发布制度" [.art7p1TruncSeg0]

-- 第 97 条
@[legal_model] def nvart97p1r0Model : LegalModel (List EmergencyFalseInfoNormClause) :=
  (family.source .revised2024 97 "1" "违反本法规定，编造并传播有关突发事件的虚假信息，或者明知是有关突发事件的虚假信息而进行传播的，责令改正，给予警告；造成严重后果的，依法暂停其业务活动或者吊销其许可证件；负有直接责任的人员是公职人员的，还应当依法给予处分。").literalModel
    "第 97 条第 1 款/项规范（记录 0）。"
    "仅核对第 97 条第 1 款/项对应规范。"
    [.art97p1r0]

@[legal_model] def nvart97p1r0Mapping : LegalModel.EnumerationMapping nvart97p1r0Model :=
  nvart97p1r0Model.mapSingleExplicit "违反本法规定，编造并传播有关突发事件的虚假信息，或者明知是有关突发事件的虚假信息而进行传播的，责令改正，给予警告；造成严重后果的，依法暂停其业务活动或者吊销其许可证件；负有直接责任的人员是公职人员的，还应当依法给予处分"
  [.art97p1r0]

@[norm_projection] def nvart97p1r0Projection : LegalModel.EnumerationProjection nvart97p1r0Model :=
  nvart97p1r0Mapping.statement .penalty "违反本法规定编造并传播虚假信息或明知虚假信息而传播的单位或个人"
    (decode := nvart97p1r0Mapping.decodeExact "责令改正，给予警告；造成严重后果的，依法暂停其业务活动或者吊销其许可证件；负有直接责任的人员是公职人员的，还应当依法给予处分" "违反本法规定，编造并传播有关突发事件的虚假信息，或者明知是有关突发事件的虚假信息而进行传播的，责令改正，给予警告；造成严重后果的，依法暂停其业务活动或者吊销其许可证件；负有直接责任的人员是公职人员的，还应当依法给予处分")
    (prerequisites := ["违反本法规定", "编造并传播有关突发事件的虚假信息，或者明知是有关突发事件的虚假信息而进行传播"])

end CnLaw.Semantics.EmergencyResponse
