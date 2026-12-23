import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民事诉讼法》裁定上诉形式、撤回上诉期限与民事行为能力判决衔接

全国骨架现行文本（`cn_09_003`，2024-01-01 施行，核对日期 2026-12-15）。
公开官方来源：国家法律法规数据库 https://flk.npc.gov.cn/

本模块核对统一缺陷线索 `d73bfd5204f3` 与 `18e8d539d02d`：
- 第 178 条：第二审人民法院对不服第一审人民法院裁定的上诉案件的处理，一律使用裁定。
- 第 180 条：第二审人民法院判决宣告前，上诉人申请撤回上诉的，是否准许，由第二审人民法院裁定。
- 第 201 条：根据被认定为无民事行为能力人、限制民事行为能力人本人、利害关系人或者
  有关组织的申请，证实原因已经消除的，应作出新判决，撤销原判决。
并建模紧邻的第 198 条申请主体与第 200 条第 2 款判决结果：
- 第 198 条：申请认定无民事行为能力或者限制民事行为能力，由利害关系人或者有关组织
  向该公民住所地基层人民法院提出。
- 第 200 条第 2 款：经审理认定申请有事实根据的判决认定，没有事实根据的判决驳回。

共用口径：上诉对象为第一审判决或裁定作为外部已核定类型；撤回上诉的准许与否属于
法院裁定权，不以申请本身推定准许。民事行为能力程度变更的申请事实与经证实的恢复、
反向加重事实分别取证，原因消除另作为独立外部事实；申请本身不等于程度变化已经成立。
候选解释均为待法学复核的未定性线索，不进入现行规则集，不擅自认定缺陷类型。
-/

namespace CnLaw.Semantics.CivilProcedure.AppealAndCapacity
open CnLaw CnLaw.Organization CnLaw.Interpretation

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_est_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_est_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第 178 条：不服第一审裁定的上诉一律使用裁定 -/

@[legal_source] def art178 : LawSource.SourceText where
  provision := ⟨.registered "cn_09_003", "2023-09-01", ArticleId.ordinary 178, "1"⟩
  quotation := "第二审人民法院对不服第一审人民法院裁定的上诉案件的处理，一律使用裁定。"

@[legal_model] structure RulingAppealForm where
  /-- 上诉对象为第一审裁定。 -/
  againstRuling : Bool
  /-- 处理方式为裁定。 -/
  disposedByRuling : FactStatus
  /-- 处理方式为判决。 -/
  disposedByJudgment : FactStatus

/-- 对裁定上诉的处理应使用裁定而非判决；非裁定上诉不由本条约束。 -/
@[legal_model] def conforms178 (f : RulingAppealForm) : FactStatus :=
  if f.againstRuling then
    f.disposedByRuling.and f.disposedByJudgment.not
  else .established

@[legal_model] def art178Model : LegalModel (RulingAppealForm → FactStatus) :=
  ⟨{ source := art178
     methods := [.literal]
     conclusion := "第二审人民法院对不服第一审人民法院裁定的上诉案件一律以裁定处理，不得以判决处理。"
     scopeNote := "仅核对第 178 条处理文书形式，不判断裁定内容、终局性或其他程序。"
     externalFacts := ["上诉对象是否为第一审裁定、实际处理文书为裁定或判决。"] },
   conforms178⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem conforms178_ruling_iff (f : RulingAppealForm)
    (h : f.againstRuling = true) :
    conforms178 f = .established ↔
      f.disposedByRuling = .established ∧ f.disposedByJudgment = .negated := by
  unfold conforms178
  rw [h]
  simp only [ite_true, FactStatus.and_eq_established_iff, not_est_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem conforms178_other (f : RulingAppealForm)
    (h : f.againstRuling = false) :
    conforms178 f = .established := by
  unfold conforms178
  rw [h]
  rfl

/-! ## 第 180 条：撤回上诉的期限节点与裁定上诉对象 -/

@[legal_source] def art180 : LawSource.SourceText where
  provision := ⟨.registered "cn_09_003", "2023-09-01", ArticleId.ordinary 180, "1"⟩
  quotation := "第二审人民法院判决宣告前，上诉人申请撤回上诉的，是否准许，由第二审人民法院裁定。"

@[legal_model] structure AppealWithdrawalFacts where
  /-- 上诉对象为第一审裁定（否则为第一审判决）。 -/
  againstRuling : Bool
  /-- 申请时第二审判决尚未宣告；否定表示申请时判决已经宣告。 -/
  beforeJudgmentDeclared : FactStatus
  /-- 申请时第二审终局裁定尚未作出（用于候选扩张读法对照）；否定表示已经作出。 -/
  beforeRulingIssued : FactStatus
  /-- 上诉人已申请撤回上诉。 -/
  applicationFiled : FactStatus
  /-- 第二审人民法院准许撤回上诉。 -/
  courtPermitted : FactStatus

/-- 字面期限节点：仅判决上诉以“判决宣告前”为节点；裁定上诉无此节点，保留未定。 -/
@[legal_model] def withdrawalGateLiteral (f : AppealWithdrawalFacts) : FactStatus :=
  if f.againstRuling then .undetermined else f.beforeJudgmentDeclared

/-- 扩张节点候选：将节点读为第二审终局裁判作出前，裁定上诉以终局裁定作出前为节点。 -/
@[legal_model] def withdrawalGateExtension (f : AppealWithdrawalFacts) : FactStatus :=
  if f.againstRuling then f.beforeRulingIssued else f.beforeJudgmentDeclared

/-- 字面读法下的准许结果：期限节点成立且法院准许；申请已提出作为适用前提另行核对。 -/
@[legal_model] def withdrawalOutcomeLiteral (f : AppealWithdrawalFacts) : FactStatus :=
  FactStatus.all [withdrawalGateLiteral f, f.applicationFiled, f.courtPermitted]

/-- 扩张节点读法下的准许结果。 -/
@[legal_model] def withdrawalOutcomeExtension (f : AppealWithdrawalFacts) : FactStatus :=
  FactStatus.all [withdrawalGateExtension f, f.applicationFiled, f.courtPermitted]

@[legal_model] def art180GateModel :
    LegalModel ((AppealWithdrawalFacts → FactStatus) × (AppealWithdrawalFacts → FactStatus)) :=
  ⟨{ source := art180
     methods := [.literal, .systematic]
     supporting := [⟨art178, .relatedProvision, "第 178 条规定对第一审裁定的上诉处理一律使用裁定。"⟩]
     conclusion := "判决宣告前申请撤回上诉者由第二审法院裁定是否准许；第 180 条使用判决宣告节点，而第 178 条规定裁定上诉以裁定处理，二者对象衔接存在并列读法。"
     scopeNote := "仅比较撤回上诉期限节点，不判断应否准许、裁定内容或终审效力。"
     externalFacts := ["上诉对象、判决宣告或终局裁定作出事实、申请行为及法院准许。"] },
   (withdrawalGateLiteral, withdrawalGateExtension)⟩

@[legal_model] def art180OutcomeModel :
    LegalModel ((AppealWithdrawalFacts → FactStatus) × (AppealWithdrawalFacts → FactStatus)) :=
  ⟨{ source := art180
     methods := [.literal, .systematic]
     supporting := [⟨art178, .relatedProvision, "对第一审裁定的上诉处理一律使用裁定。"⟩,
       ⟨art180, .relatedProvision, "撤回上诉是否准许由第二审人民法院裁定。"⟩]
     conclusion := "撤回上诉的准许须在相应期限内提出申请并由第二审法院裁定准许，申请本身不等于准许。"
     scopeNote := "仅核对期限节点与法院准许的组合结果，不判断申请是否实际提出或裁定理由。"
     externalFacts := ["上诉对象、期限节点事实、撤回上诉申请及法院准许。"] },
   (withdrawalOutcomeLiteral, withdrawalOutcomeExtension)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem withdrawalGateLiteral_judgment (f : AppealWithdrawalFacts)
    (h : f.againstRuling = false) :
    withdrawalGateLiteral f = f.beforeJudgmentDeclared := by
  unfold withdrawalGateLiteral
  rw [h]
  rfl

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem withdrawalGateLiteral_ruling (f : AppealWithdrawalFacts)
    (h : f.againstRuling = true) :
    withdrawalGateLiteral f = .undetermined := by
  unfold withdrawalGateLiteral
  rw [h]
  rfl

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem withdrawalOutcomeLiteral_ruling_pending (f : AppealWithdrawalFacts)
    (h : f.againstRuling = true)
    (ha : f.applicationFiled = .established)
    (hp : f.courtPermitted = .established) :
    withdrawalOutcomeLiteral f = .undetermined := by
  unfold withdrawalOutcomeLiteral withdrawalGateLiteral
  simp [h, ha, hp, FactStatus.all, FactStatus.and]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem withdrawalOutcomeExtension_iff (f : AppealWithdrawalFacts) :
    withdrawalOutcomeExtension f = .established ↔
      withdrawalGateExtension f = .established ∧
        f.applicationFiled = .established ∧ f.courtPermitted = .established := by
  unfold withdrawalOutcomeExtension
  simp [FactStatus.all_eq_established_iff]

/-- 对裁定上诉在终局裁定作出前申请撤回且法院准许时，字面期限节点未定而扩张节点成立。
防误报；不作为缺陷入库；待法学复核。 -/
theorem ruling_appeal_withdrawal_contrast :
    let f : AppealWithdrawalFacts :=
      { againstRuling := true, beforeJudgmentDeclared := .established,
        beforeRulingIssued := .established, applicationFiled := .established,
        courtPermitted := .established }
    withdrawalGateLiteral f = .undetermined ∧
      withdrawalGateExtension f = .established ∧
      withdrawalOutcomeLiteral f = .undetermined ∧
      withdrawalOutcomeExtension f = .established := by
  decide

/-! ## 第 198、200、201 条：民事行为能力认定申请、判决与撤销衔接 -/

@[legal_source] def art198p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_09_003", "2023-09-01", ArticleId.ordinary 198, "1"⟩
  quotation := "申请认定公民无民事行为能力或者限制民事行为能力，由利害关系人或者有关组织向该公民住所地基层人民法院提出。"

@[legal_source] def art200p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_09_003", "2023-09-01", ArticleId.ordinary 200, "2"⟩
  quotation := "人民法院经审理认定申请有事实根据的，判决该公民为无民事行为能力或者限制民事行为能力人；认定申请没有事实根据的，应当判决予以驳回。"

@[legal_source] def art201 : LawSource.SourceText where
  provision := ⟨.registered "cn_09_003", "2023-09-01", ArticleId.ordinary 201, "1"⟩
  quotation := "人民法院根据被认定为无民事行为能力人、限制民事行为能力人本人、利害关系人或者有关组织的申请，证实该公民无民事行为能力或者限制民事行为能力的原因已经消除的，应当作出新判决，撤销原判决。"

@[legal_model] structure CapacityFacts where
  /-- 申请主体分别取证：被认定人本人、利害关系人、有关组织。 -/
  thePersonHimself : FactStatus
  interestedPerson : FactStatus
  relevantOrganization : FactStatus
  /-- 原判决为无民事行为能力或限制民事行为能力认定。 -/
  priorNoCapacity : FactStatus
  priorLimitedCapacity : FactStatus
  /-- 证实无民事行为能力或限制民事行为能力的原因已经消除。 -/
  causeEliminatedProven : FactStatus
  /-- 申请由无民事行为能力变更为限制民事行为能力。 -/
  seekNoToLimited : FactStatus
  /-- 申请由限制民事行为能力变更为无民事行为能力。 -/
  seekLimitedToNo : FactStatus
  /-- 经证实被认定人已恢复至限制民事行为能力（无→限制）的状况。 -/
  recoveryProven : FactStatus
  /-- 经证实被认定人反向加重为无民事行为能力（限制→无）的状况。 -/
  aggravationProven : FactStatus
  /-- 原判决仍存在、新判决已作出，用于核对并行风险。 -/
  oldJudgmentExists : FactStatus
  newJudgmentIssued : FactStatus

@[legal_model] def applicant198 (f : CapacityFacts) : FactStatus :=
  f.interestedPerson.or f.relevantOrganization

@[legal_model] def applicant201 (f : CapacityFacts) : FactStatus :=
  f.thePersonHimself.or (f.interestedPerson.or f.relevantOrganization)

/-- 第 201 条字面撤销路径：合格申请人、原认定判决及原因消除。 -/
@[legal_model] def art201Duty (f : CapacityFacts) : FactStatus :=
  FactStatus.all [applicant201 f, f.priorNoCapacity.or f.priorLimitedCapacity,
    f.causeEliminatedProven]

/-- 无民事行为能力与限制民事行为能力之间的程度变更申请；仅记录申请事实，不表示
程度变化已经成立。 -/
@[legal_model] def degreeChangeRequest (f : CapacityFacts) : FactStatus :=
  (applicant201 f).and
    ((f.priorNoCapacity.and f.seekNoToLimited).or
      (f.priorLimitedCapacity.and f.seekLimitedToNo))

/-- 经证实的程度变化：申请存在，且恢复（无→限制）或反向加重（限制→无）事实分别
经证实。恢复与反向加重采用不同外部事实，不把申请本身当作程度变化。 -/
@[legal_model] def degreeChangeProven (f : CapacityFacts) : FactStatus :=
  (applicant201 f).and
    (((f.priorNoCapacity.and f.seekNoToLimited).and f.recoveryProven).or
      ((f.priorLimitedCapacity.and f.seekLimitedToNo).and f.aggravationProven))

/-- 扩张候选读法：把经证实的程度变化亦视为应作新判决撤销原判决的情形（无明文）。 -/
@[legal_model] def revocationDutyExtended (f : CapacityFacts) : FactStatus :=
  (art201Duty f).or (degreeChangeProven f)

/-- 旧判决未按第 201 条撤销而新判决已作出时的并存风险；仅组合两个判决状态与第 201 条
路径，不推断新判决是否依第 198 条程序作出。 -/
@[legal_model] def coexistenceRisk (f : CapacityFacts) : FactStatus :=
  FactStatus.all [f.oldJudgmentExists, f.newJudgmentIssued, (art201Duty f).not]

@[legal_model] structure CapacityJudgmentFacts where
  factsFounded : FactStatus
  declaredIncapacitated : FactStatus
  dismissed : FactStatus

/-- 第 200 条第 2 款：有事实根据应判决认定，无事实根据应判决驳回，二者互斥。 -/
@[legal_model] def conforms200 (f : CapacityJudgmentFacts) : FactStatus :=
  (FactStatus.all [f.factsFounded, f.declaredIncapacitated, f.dismissed.not]).or
    (FactStatus.all [f.factsFounded.not, f.dismissed, f.declaredIncapacitated.not])

@[legal_model] def art198Model : LegalModel (CapacityFacts → FactStatus) :=
  ⟨{ source := art198p1
     methods := [.literal]
     conclusion := "认定无民事行为能力或者限制民事行为能力的申请由利害关系人或者有关组织提出。"
     scopeNote := "仅核对第 198 条申请主体，不判断管辖法院及申请书内容。"
     externalFacts := ["申请人是否属于利害关系人或者有关组织。"] },
   applicant198⟩

@[legal_model] def art201Model :
    LegalModel ((CapacityFacts → FactStatus) × (CapacityFacts → FactStatus) ×
      (CapacityFacts → FactStatus)) :=
  ⟨{ source := art201
     methods := [.literal, .systematic]
     supporting := [⟨art198p1, .relatedProvision, "第 198 条规定认定申请由利害关系人或有关组织提出。"⟩,
       ⟨art200p2, .relatedProvision, "第 200 条第 2 款有事实根据的判决认定，无事实根据的判决驳回。"⟩]
     conclusion := "第 201 条以本人、利害关系人或有关组织申请且证实原因消除为要件，应作新判决撤销原判决；经证实的程度变更（无↔限制）未在条文明列，仅作扩张候选。申请事实与经证实的程度变化分别列出。"
     scopeNote := "仅比较第 201 条撤销路径与经证实的程度变更扩张候选，不判断应如何变更能力程度及新旧判决效力。"
     externalFacts := ["申请主体、原认定判决、原因是否消除、程度变更申请、恢复或加重事实是否经证实及新旧判决状态。"] },
   (art201Duty, revocationDutyExtended, degreeChangeRequest)⟩

@[legal_model] def coexistenceModel : LegalModel (CapacityFacts → FactStatus) :=
  ⟨{ source := art201
     methods := [.literal, .systematic]
     supporting := [⟨art200p2, .relatedProvision, "经审理有事实根据的判决认定，无事实根据的判决驳回。"⟩]
     conclusion := "原判决仍存在、新判决已作出且第 201 条撤销原判决路径不成立时，新旧判决并存风险成立；本模型不推断新判决是否经第 198 条程序作出。"
     scopeNote := "仅核对原判决、新判决与第 201 条路径的组合状态，不判断程序违法、效力优先或其他申请路径。"
     externalFacts := ["原判决存在、新判决作出及第 201 条路径是否成立。"] },
   coexistenceRisk⟩

@[legal_model] def art200Model : LegalModel (CapacityJudgmentFacts → FactStatus) :=
  ⟨{ source := art200p2
     methods := [.literal]
     conclusion := "申请有事实根据的判决认定为无或限制民事行为能力人；没有事实根据的判决驳回。"
     scopeNote := "仅核对第 200 条第 2 款两种判决结果，不判断近亲属代理及询问本人程序。"
     externalFacts := ["申请是否有事实根据、是否判决认定及是否判决驳回。"] },
   conforms200⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem applicant198_iff (f : CapacityFacts) :
    applicant198 f = .established ↔
      f.interestedPerson = .established ∨ f.relevantOrganization = .established := by
  unfold applicant198
  exact or_est_iff _ _

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem applicant201_iff (f : CapacityFacts) :
    applicant201 f = .established ↔
      f.thePersonHimself = .established ∨ f.interestedPerson = .established ∨
        f.relevantOrganization = .established := by
  unfold applicant201
  rw [or_est_iff, or_est_iff]

/-- 第 201 条允许本人申请而第 198 条仅列利害关系人或者有关组织：仅本人申请时
两处申请主体范围不同。防误报；不作为缺陷入库；待法学复核。 -/
theorem applicant201_broader_than_198 (f : CapacityFacts)
    (hself : f.thePersonHimself = .established)
    (hint : f.interestedPerson = .negated)
    (horg : f.relevantOrganization = .negated) :
    applicant201 f = .established ∧ applicant198 f = .negated := by
  constructor
  · exact (applicant201_iff f).mpr (Or.inl hself)
  · unfold applicant198
    rw [hint, horg]
    rfl

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art201Duty_iff (f : CapacityFacts) :
    art201Duty f = .established ↔
      applicant201 f = .established ∧
        (f.priorNoCapacity = .established ∨ f.priorLimitedCapacity = .established) ∧
        f.causeEliminatedProven = .established := by
  unfold art201Duty
  rw [FactStatus.all_eq_established_iff]
  simp [List.mem_cons, or_est_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem revocationDutyExtended_iff (f : CapacityFacts) :
    revocationDutyExtended f = .established ↔
      art201Duty f = .established ∨ degreeChangeProven f = .established := by
  unfold revocationDutyExtended
  exact or_est_iff _ _

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem coexistenceRisk_iff (f : CapacityFacts) :
    coexistenceRisk f = .established ↔
      f.oldJudgmentExists = .established ∧ f.newJudgmentIssued = .established ∧
        art201Duty f = .negated := by
  unfold coexistenceRisk
  simp [FactStatus.all_eq_established_iff, not_est_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem conforms200_iff (f : CapacityJudgmentFacts) :
    conforms200 f = .established ↔
      (f.factsFounded = .established ∧ f.declaredIncapacitated = .established ∧
          f.dismissed = .negated) ∨
        (f.factsFounded = .negated ∧ f.dismissed = .established ∧
          f.declaredIncapacitated = .negated) := by
  unfold conforms200
  simp [or_est_iff, FactStatus.all_eq_established_iff, not_est_iff]

/-- 申请由无民事行为能力变更为限制民事行为能力、恢复事实经证实而原因消除未获证实时，
第 201 条字面撤销义务不成立，但经证实的程度变化扩张读法成立；并存风险仅由两个判决
状态与第 201 条路径组合得出。防误报；不作为缺陷入库；待法学复核。 -/
theorem degree_change_contrast :
    let f : CapacityFacts :=
      { thePersonHimself := .established, interestedPerson := .negated,
        relevantOrganization := .negated, priorNoCapacity := .established,
        priorLimitedCapacity := .negated, causeEliminatedProven := .negated,
        seekNoToLimited := .established, seekLimitedToNo := .negated,
        recoveryProven := .established, aggravationProven := .negated,
        oldJudgmentExists := .established, newJudgmentIssued := .established }
    art201Duty f = .negated ∧ degreeChangeRequest f = .established ∧
      revocationDutyExtended f = .established ∧ coexistenceRisk f = .established := by
  simp [art201Duty, degreeChangeRequest, degreeChangeProven, revocationDutyExtended,
    coexistenceRisk, applicant201, FactStatus.all, FactStatus.and, FactStatus.or,
    FactStatus.not]

/-- 申请程度变更但恢复事实分别未定、否定时，经证实的程度变化不成立，扩张撤销义务
因此分别为未定与否定；申请本身不等于程度变化。防误报；不作为缺陷入库；待法学复核。 -/
theorem degree_change_unproven_not_revoked :
    let undeterminedCase : CapacityFacts :=
      { thePersonHimself := .established, interestedPerson := .negated,
        relevantOrganization := .negated, priorNoCapacity := .established,
        priorLimitedCapacity := .negated, causeEliminatedProven := .negated,
        seekNoToLimited := .established, seekLimitedToNo := .negated,
        recoveryProven := .undetermined, aggravationProven := .negated,
        oldJudgmentExists := .established, newJudgmentIssued := .established }
    let negatedCase : CapacityFacts :=
      { thePersonHimself := .established, interestedPerson := .negated,
        relevantOrganization := .negated, priorNoCapacity := .established,
        priorLimitedCapacity := .negated, causeEliminatedProven := .negated,
        seekNoToLimited := .established, seekLimitedToNo := .negated,
        recoveryProven := .negated, aggravationProven := .negated,
        oldJudgmentExists := .established, newJudgmentIssued := .established }
    revocationDutyExtended undeterminedCase = .undetermined ∧
      revocationDutyExtended negatedCase = .negated := by
  simp [revocationDutyExtended, degreeChangeProven, art201Duty, applicant201,
    FactStatus.all, FactStatus.and, FactStatus.or]

/-- 期限节点已过（申请时判决已宣告或终局裁定已作出）时，撤回上诉的期限条件不成立，
相应的准许结果亦不成立。防误报；不作为缺陷入库；待法学复核。 -/
theorem withdrawal_after_deadline_negated :
    let judgmentCase : AppealWithdrawalFacts :=
      { againstRuling := false, beforeJudgmentDeclared := .negated,
        beforeRulingIssued := .negated, applicationFiled := .established,
        courtPermitted := .established }
    let rulingCase : AppealWithdrawalFacts :=
      { againstRuling := true, beforeJudgmentDeclared := .negated,
        beforeRulingIssued := .negated, applicationFiled := .established,
        courtPermitted := .established }
    withdrawalOutcomeLiteral judgmentCase = .negated ∧
      withdrawalOutcomeExtension rulingCase = .negated := by
  decide

/-! 并列候选解释：均标记为 `unverified`，仅作线索复核对照。 -/

/-- 撤回上诉字面节点候选：仅判决上诉适用判决宣告前节点。 -/
@[legal_model] def literalWithdrawalCandidate :
    Interpretation.Candidate AppealWithdrawalFacts where
  id := "civil-procedure-180-literal-node"
  provisionId := "cn_09_003#art180"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国民事诉讼法第 180 条"
             effectiveDate := some 20240101
             scopeNote := "按第 180 条原文以判决宣告前为撤回上诉期限节点。" }
  status := .unverified
  applies := fun _ => True
  holds := fun f => withdrawalOutcomeLiteral f = .established

/-- 撤回上诉扩张节点候选：将节点读为第二审终局裁判作出前（无明文）。 -/
@[legal_model] def extensionWithdrawalCandidate :
    Interpretation.Candidate AppealWithdrawalFacts where
  id := "civil-procedure-180-extension-node"
  provisionId := "cn_09_003#art180"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "将第 180 条判决宣告前扩张至裁定终局前"
             effectiveDate := some 20240101
             scopeNote := "结合第 178 条裁定上诉以裁定处理所作的扩张假设，条文未明文。" }
  status := .unverified
  applies := fun _ => True
  holds := fun f => withdrawalOutcomeExtension f = .established

/-- 第 201 条字面撤销候选：仅原因消除触发新判决撤销原判决。 -/
@[legal_model] def literal201Candidate :
    Interpretation.Candidate CapacityFacts where
  id := "civil-procedure-201-literal-elimination"
  provisionId := "cn_09_003#art201"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国民事诉讼法第 201 条"
             effectiveDate := some 20240101
             scopeNote := "按第 201 条原文以原因已经消除为撤销原判决要件。" }
  status := .unverified
  applies := fun _ => True
  holds := fun f => art201Duty f = .established

/-- 第 201 条程度变更扩张候选：将无↔限制变更亦纳入撤销原判决路径（无明文）。 -/
@[legal_model] def extension201Candidate :
    Interpretation.Candidate CapacityFacts where
  id := "civil-procedure-201-degree-change-extension"
  provisionId := "cn_09_003#art201"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "将经证实的无民事行为能力与限制之间程度变更纳入第 201 条撤销路径"
             effectiveDate := some 20240101
             scopeNote := "以经证实的程度变化（申请加恢复或加重事实）避免新旧判决并存而扩张第 201 条的假设，条文未明文；仅申请本身不足以触发。" }
  status := .unverified
  applies := fun _ => True
  holds := fun f => revocationDutyExtended f = .established

@[legal_model] def withdrawalCandidates (_ : Unit) :
    List (Interpretation.Candidate AppealWithdrawalFacts) :=
  [literalWithdrawalCandidate, extensionWithdrawalCandidate]

@[legal_model] def capacityCandidates (_ : Unit) :
    List (Interpretation.Candidate CapacityFacts) :=
  [literal201Candidate, extension201Candidate]

@[legal_model] def withdrawalCandidatesModel :
    LegalModel (Unit → List (Interpretation.Candidate AppealWithdrawalFacts)) :=
  ⟨{ source := art180
     methods := [.literal, .systematic]
     supporting := [⟨art178, .relatedProvision, "对第一审裁定的上诉处理一律使用裁定。"⟩]
     conclusion := "就裁定上诉撤回上诉的期限节点并列字面判决宣告前与扩张至终局裁定前两项待复核解释。"
     scopeNote := "候选解释均不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。"
     externalFacts := ["上诉对象、判决宣告或裁定作出事实、撤回申请及法院准许。"] },
   withdrawalCandidates⟩

@[legal_model] def capacityCandidatesModel :
    LegalModel (Unit → List (Interpretation.Candidate CapacityFacts)) :=
  ⟨{ source := art201
     methods := [.literal, .systematic]
     supporting := [⟨art198p1, .relatedProvision, "第 198 条另规定认定申请主体。"⟩]
     conclusion := "就无与限制民事行为能力间经证实的程度变化的判决衔接并列字面原因消除与扩张程度变更两项待复核解释。"
     scopeNote := "候选解释均不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。"
     externalFacts := ["申请主体、原判决、原因消除、程度变更申请及恢复或加重事实是否经证实。"] },
   capacityCandidates⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem withdrawal_candidates_pending :
    (withdrawalCandidatesModel.expected ()).all (fun c => c.status = .unverified) = true ∧
    literalWithdrawalCandidate.isCurrent = false ∧
    extensionWithdrawalCandidate.isCurrent = false := by
  simp [withdrawalCandidatesModel, withdrawalCandidates, literalWithdrawalCandidate, extensionWithdrawalCandidate,
    Interpretation.Candidate.isCurrent, Interpretation.CandidateStatus.inCurrentRuleSet]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem capacity_candidates_pending :
    (capacityCandidatesModel.expected ()).all (fun c => c.status = .unverified) = true ∧
    literal201Candidate.isCurrent = false ∧ extension201Candidate.isCurrent = false := by
  simp [capacityCandidatesModel, capacityCandidates, literal201Candidate, extension201Candidate,
    Interpretation.Candidate.isCurrent, Interpretation.CandidateStatus.inCurrentRuleSet]

/-- 在裁定上诉且法院准许的合成场景上，字面节点读法与扩张节点读法相反。
防误报；不作为缺陷入库；待法学复核。 -/
theorem withdrawal_scope_readings_disagree :
    DisagreeOn
      (fun f : AppealWithdrawalFacts =>
        f.againstRuling = true ∧ f.beforeRulingIssued = .established ∧
          f.applicationFiled = .established ∧ f.courtPermitted = .established)
      literalWithdrawalCandidate.holds extensionWithdrawalCandidate.holds := by
  refine ⟨{ againstRuling := true, beforeJudgmentDeclared := .established,
            beforeRulingIssued := .established, applicationFiled := .established,
            courtPermitted := .established }, ?_, Or.inr ⟨?_, ?_⟩⟩
  · decide
  · simp [extensionWithdrawalCandidate, withdrawalOutcomeExtension,
      withdrawalGateExtension, FactStatus.all, FactStatus.and]
  · intro h
    simp [literalWithdrawalCandidate, withdrawalOutcomeLiteral,
      withdrawalGateLiteral, FactStatus.all, FactStatus.and] at h

/-- 在请求程度变更、恢复事实经证实且原因消除未证实的合成场景上，字面撤销读法与扩张
读法相反。防误报；不作为缺陷入库；待法学复核。 -/
theorem capacity_scope_readings_disagree :
    DisagreeOn
      (fun f : CapacityFacts =>
        f.priorNoCapacity = .established ∧ f.seekNoToLimited = .established ∧
          f.recoveryProven = .established ∧
          f.causeEliminatedProven = .negated ∧
          f.thePersonHimself = .established)
      literal201Candidate.holds extension201Candidate.holds := by
  refine ⟨{ thePersonHimself := .established, interestedPerson := .negated,
            relevantOrganization := .negated, priorNoCapacity := .established,
            priorLimitedCapacity := .negated, causeEliminatedProven := .negated,
            seekNoToLimited := .established, seekLimitedToNo := .negated,
            recoveryProven := .established, aggravationProven := .negated,
            oldJudgmentExists := .established, newJudgmentIssued := .established },
          ?_, Or.inr ⟨?_, ?_⟩⟩
  · decide
  · simp [extension201Candidate, revocationDutyExtended, art201Duty,
      degreeChangeProven, applicant201, FactStatus.all, FactStatus.and,
      FactStatus.or]
  · intro h
    simp [literal201Candidate, art201Duty, applicant201, FactStatus.all,
      FactStatus.and, FactStatus.or] at h


/-! ## NormVerify 逐条结构化对照投影 -/

/-- 本模块已建模条款的逐条结构化规范分句索引（供 NormVerify 机器对照核验）。 -/
@[legal_model, legal_non_action] inductive AppealCapacityNormClause where
  | art178_r0
  | art180_r0
  | art198_r0
  | art198_r1
  | art200_r0
  | art200_r1
  | art201_r0
  deriving DecidableEq

@[legal_model] def cpacArt178R0Model : LegalModel (List AppealCapacityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 178 "1"
    "第二审人民法院对不服第一审人民法院裁定的上诉案件的处理，一律使用裁定。").literalModel
    "第178条第1款规定：第二审人民法院——对不服第一审人民法院裁定的上诉案件的处理，一律使用裁定。"
    "仅核对第178条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art178_r0]

@[legal_model] def cpacArt178R0Mapping : LegalModel.EnumerationMapping cpacArt178R0Model :=
  cpacArt178R0Model.mapSingleExplicit "第二审人民法院对不服第一审人民法院裁定的上诉案件的处理，一律使用裁定" [.art178_r0]

@[norm_projection] def cpacArt178R0Projection : LegalModel.EnumerationProjection cpacArt178R0Model :=
  cpacArt178R0Mapping.statement .procedure "第二审人民法院"
    (decode := cpacArt178R0Mapping.decodeExact "对不服第一审人民法院裁定的上诉案件的处理，一律使用裁定"
      "第二审人民法院对不服第一审人民法院裁定的上诉案件的处理，一律使用裁定")
    (prerequisites := ["处理不服第一审人民法院裁定的上诉案件"])

@[legal_model] def cpacArt180R0Model : LegalModel (List AppealCapacityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 180 "1"
    "第二审人民法院判决宣告前，上诉人申请撤回上诉的，是否准许，由第二审人民法院裁定。").literalModel
    "第180条第1款规定：第二审人民法院——第二审人民法院判决宣告前，上诉人申请撤回上诉的，是否准许，由第二审人民法院裁定。"
    "仅核对第180条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art180_r0]

@[legal_model] def cpacArt180R0Mapping : LegalModel.EnumerationMapping cpacArt180R0Model :=
  cpacArt180R0Model.mapSingleExplicit "第二审人民法院判决宣告前，上诉人申请撤回上诉的，是否准许，由第二审人民法院裁定" [.art180_r0]

@[norm_projection] def cpacArt180R0Projection : LegalModel.EnumerationProjection cpacArt180R0Model :=
  cpacArt180R0Mapping.statement .procedure "第二审人民法院"
    (decode := cpacArt180R0Mapping.decodeExact "第二审人民法院判决宣告前，上诉人申请撤回上诉的，是否准许，由第二审人民法院裁定"
      "第二审人民法院判决宣告前，上诉人申请撤回上诉的，是否准许，由第二审人民法院裁定")
    (prerequisites := ["第二审人民法院判决宣告前", "上诉人申请撤回上诉"])
    (proceduralTiming := some "第二审人民法院判决宣告前")

@[legal_model] def cpacArt198R0Model : LegalModel (List AppealCapacityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 198 "1"
    "申请认定公民无民事行为能力或者限制民事行为能力，由利害关系人或者有关组织向该公民住所地基层人民法院提出。").literalModel
    "第198条第1款规定：利害关系人或者有关组织——向该公民住所地基层人民法院提出申请认定公民无民事行为能力或者限制民事行为能力。"
    "仅核对第198条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art198_r0]

@[legal_model] def cpacArt198R0Mapping : LegalModel.EnumerationMapping cpacArt198R0Model :=
  cpacArt198R0Model.mapSingleExplicit "申请认定公民无民事行为能力或者限制民事行为能力，由利害关系人或者有关组织向该公民住所地基层人民法院提出" [.art198_r0]

@[norm_projection] def cpacArt198R0Projection : LegalModel.EnumerationProjection cpacArt198R0Model :=
  cpacArt198R0Mapping.statement .procedure "利害关系人或者有关组织"
    (decode := cpacArt198R0Mapping.decodeExact "向该公民住所地基层人民法院提出申请认定公民无民事行为能力或者限制民事行为能力"
      "申请认定公民无民事行为能力或者限制民事行为能力，由利害关系人或者有关组织向该公民住所地基层人民法院提出")

@[legal_model] def cpacArt198R1Model : LegalModel (List AppealCapacityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 198 "2"
    "申请书应当写明该公民无民事行为能力或者限制民事行为能力的事实和根据。").literalModel
    "第198条第2款规定：申请人——在申请书中写明该公民无民事行为能力或者限制民事行为能力的事实和根据。"
    "仅核对第198条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art198_r1]

@[legal_model] def cpacArt198R1Mapping : LegalModel.EnumerationMapping cpacArt198R1Model :=
  cpacArt198R1Model.mapSingleExplicit "申请书应当写明该公民无民事行为能力或者限制民事行为能力的事实和根据" [.art198_r1]

@[norm_projection] def cpacArt198R1Projection : LegalModel.EnumerationProjection cpacArt198R1Model :=
  cpacArt198R1Mapping.statement .duty "申请人"
    (decode := cpacArt198R1Mapping.decodeExact "在申请书中写明该公民无民事行为能力或者限制民事行为能力的事实和根据"
      "申请书应当写明该公民无民事行为能力或者限制民事行为能力的事实和根据")

@[legal_model] def cpacArt200R0Model : LegalModel (List AppealCapacityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 200 "1"
    "人民法院审理认定公民无民事行为能力或者限制民事行为能力的案件，应当由该公民的近亲属为代理人，但申请人除外。近亲属互相推诿的，由人民法院指定其中一人为代理人。该公民健康情况许可的，还应当询问本人的意见。").literalModel
    "第200条第1款规定：人民法院——由该公民的近亲属为代理人，但申请人除外；近亲属互相推诿的，由人民法院指定其中一人为代理人；该公民健康情况许可的，还应当询问本人的意见。"
    "仅核对第200条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art200_r0]

@[legal_model] def cpacArt200R0Mapping : LegalModel.EnumerationMapping cpacArt200R0Model :=
  cpacArt200R0Model.mapSingleExplicit "人民法院审理认定公民无民事行为能力或者限制民事行为能力的案件，应当由该公民的近亲属为代理人，但申请人除外。近亲属互相推诿的，由人民法院指定其中一人为代理人。该公民健康情况许可的，还应当询问本人的意见"
  [.art200_r0]

@[norm_projection] def cpacArt200R0Projection : LegalModel.EnumerationProjection cpacArt200R0Model :=
  cpacArt200R0Mapping.statement .duty "人民法院"
    (decode := cpacArt200R0Mapping.decodeExact "由该公民的近亲属为代理人，但申请人除外；近亲属互相推诿的，由人民法院指定其中一人为代理人；该公民健康情况许可的，还应当询问本人的意见"
      "人民法院审理认定公民无民事行为能力或者限制民事行为能力的案件，应当由该公民的近亲属为代理人，但申请人除外。近亲属互相推诿的，由人民法院指定其中一人为代理人。该公民健康情况许可的，还应当询问本人的意见")
    (prerequisites := ["审理认定公民无民事行为能力或者限制民事行为能力的案件"])
    (exceptions := ["申请人除外"])

@[legal_model] def cpacArt200R1Model : LegalModel (List AppealCapacityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 200 "2"
    "人民法院经审理认定申请有事实根据的，判决该公民为无民事行为能力或者限制民事行为能力人；认定申请没有事实根据的，应当判决予以驳回。").literalModel
    "第200条第2款规定：人民法院——经审理认定申请有事实根据的，判决该公民为无民事行为能力或者限制民事行为能力人；认定申请没有事实根据的，应当判决予以驳回。"
    "仅核对第200条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art200_r1]

@[legal_model] def cpacArt200R1Mapping : LegalModel.EnumerationMapping cpacArt200R1Model :=
  cpacArt200R1Model.mapSingleExplicit "人民法院经审理认定申请有事实根据的，判决该公民为无民事行为能力或者限制民事行为能力人；认定申请没有事实根据的，应当判决予以驳回" [.art200_r1]

@[norm_projection] def cpacArt200R1Projection : LegalModel.EnumerationProjection cpacArt200R1Model :=
  cpacArt200R1Mapping.statement .procedure "人民法院"
    (decode := cpacArt200R1Mapping.decodeExact "经审理认定申请有事实根据的，判决该公民为无民事行为能力或者限制民事行为能力人；认定申请没有事实根据的，应当判决予以驳回"
      "人民法院经审理认定申请有事实根据的，判决该公民为无民事行为能力或者限制民事行为能力人；认定申请没有事实根据的，应当判决予以驳回")

@[legal_model] def cpacArt201R0Model : LegalModel (List AppealCapacityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 201 "1"
    "人民法院根据被认定为无民事行为能力人、限制民事行为能力人本人、利害关系人或者有关组织的申请，证实该公民无民事行为能力或者限制民事行为能力的原因已经消除的，应当作出新判决，撤销原判决。").literalModel
    "第201条第1款规定：人民法院——作出新判决，撤销原判决。"
    "仅核对第201条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art201_r0]

@[legal_model] def cpacArt201R0Mapping : LegalModel.EnumerationMapping cpacArt201R0Model :=
  cpacArt201R0Model.mapSingleExplicit "人民法院根据被认定为无民事行为能力人、限制民事行为能力人本人、利害关系人或者有关组织的申请，证实该公民无民事行为能力或者限制民事行为能力的原因已经消除的，应当作出新判决，撤销原判决"
  [.art201_r0]

@[norm_projection] def cpacArt201R0Projection : LegalModel.EnumerationProjection cpacArt201R0Model :=
  cpacArt201R0Mapping.statement .duty "人民法院"
    (decode := cpacArt201R0Mapping.decodeExact "作出新判决，撤销原判决"
      "人民法院根据被认定为无民事行为能力人、限制民事行为能力人本人、利害关系人或者有关组织的申请，证实该公民无民事行为能力或者限制民事行为能力的原因已经消除的，应当作出新判决，撤销原判决")
    (prerequisites := ["根据被认定为无民事行为能力人、限制民事行为能力人本人、利害关系人或者有关组织的申请", "证实该公民无民事行为能力或者限制民事行为能力的原因已经消除"])

end CnLaw.Semantics.CivilProcedure.AppealAndCapacity
