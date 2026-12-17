import CnLaw.Semantics.Economic.Audit.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国审计法》查询、保全、实施与决定救济
2021年修正，2022年1月1日起施行。联读2026年12月1日起施行的实施条例。
https://www.audit.gov.cn/n10018889/n10137162/n10137201/c10191187/content.html
https://www.mee.gov.cn/zcwj/gwywj/202609/t20260929_1175434.shtml

第37、38条查权限，第42、43条查通知与实际调查，第45、51、53条查决定。
逐行为、逐决定核定主体及对象，主体错置或材料矛盾时保留未决。
-/
namespace CnLaw.Semantics.Economic.Audit.Procedure
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans CnLaw.Semantics.Shared.ActionVocabulary

/-- 主体和事实记录适用才报告该项判断。否定只说明本项条件未满足。 -/
@[legal_auxiliary "按三值核验状态控制是否可报告输入结果"]
def checked (valid result : FactStatus) : FactStatus :=
  match valid with
  | .established => result
  | _ => .undetermined

/-- 同一拟议措施，分别核查县级以上人民政府审计机关主要负责人和其他负责人的批准。
两者都批准也可表示。 -/
@[legal_model] structure Approval where
  principal : FactStatus
  otherHead : FactStatus

@[legal_model] def account : LegalModel (FactStatus → Approval → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 37 "2"
        "审计机关经县级以上人民政府审计机关负责人批准，有权查询被审计单位在金融机构的账户。"
     methods := [.literal]
     conclusion := "负责人包括主要负责人，任一合格负责人批准即可满足本款批准条件。"
     scopeNote := "审计机关查询被审计单位在金融机构的账户。另核查询手续。"
     externalFacts := ["首项核主体、账户归属及记录一致性。两项批准均须核实机关层级。"] },
   fun valid a => checked valid (a.principal.or a.otherHead)⟩

/-- 第三款中的收款人类型。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | otherUnit | individual
  deriving DecidableEq, Repr

@[legal_model] def recipients : LegalModel (List Recipient) :=
  ⟨{ source := auditFamily.source .amended2021 37 "3"
        "审计机关有证据证明被审计单位违反国家规定将公款转入其他单位、个人在金融机构账户的，经县级以上人民政府审计机关主要负责人批准，有权查询有关单位、个人在金融机构与审计事项相关的存款。"
     methods := [.literal]
     conclusion := "公款流向包括其他单位与个人两类。"
     scopeNote := "限与转入证据相对应的对象。" },
   [.otherUnit, .individual]⟩

@[legal_model] def recipientMapping : LegalModel.EnumerationMapping recipients :=
  { entries := [("其他单位", [.otherUnit]), ("个人", [.individual])] }

@[legal_model] def deposit : LegalModel (FactStatus → Recipient → Approval → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := recipients.reading.source
     methods := [.literal]
     conclusion := "对两类对象均须有违规转入公款的证据、存款与事项相关且经主要负责人批准。"
     scopeNote := "只判本款查询权，不推定协助查询通知书已签发。"
     externalFacts := ["首项核审计机关和同一对象的金融机构存款及材料一致性。末两项核违规转入该对象账户的证据与存款关联。"] },
   fun valid who a evidence related =>
     checked valid ((.ofBool (decide (who ∈ recipients.expected)) : FactStatus).and
       ((a.principal.and evidence).and related))⟩

theorem approval_split (who : Recipient) (e r : FactStatus) :
    account.expected .established ⟨.negated, .established⟩ = .established ∧
    deposit.expected .established who ⟨.negated, .established⟩ e r = .negated := by
  cases who <;> cases e <;> cases r <;> decide

theorem deposit_iff (who : Recipient) (a : Approval) (e r : FactStatus) :
    deposit.expected .established who a e r = .established ↔
      (a.principal = .established ∧ e = .established) ∧ r = .established := by
  cases who <;> simp [deposit, checked, recipients, FactStatus.ofBool, FactStatus.and_eq_established_iff]

example : deposit.expected .established .individual ⟨.established, .negated⟩
    .undetermined .established = .undetermined := by decide

/-! ## 第38条第二款的两个分句 -/

@[legal_model] def freezeCourt : LegalModel (List OrgType) :=
  ⟨{ source := auditFamily.source .amended2021 38 "2"
        "审计机关对被审计单位违反前款规定的行为，有权予以制止；必要时，经县级以上人民政府审计机关负责人批准，有权封存有关资料和违反国家规定取得的资产；对其中在金融机构的有关存款需要予以冻结的，应当向人民法院提出申请。"
     methods := [.literal]
     conclusion := "冻结申请须向人民法院提出。"
     scopeNote := "不判断具体管辖或准予冻结。" },
   [peopleCourtType]⟩

@[legal_model] def courtMapping : LegalModel.EnumerationMapping freezeCourt :=
  { entries := [("人民法院", [peopleCourtType])] }

@[legal_model, legal_organization_use] def courtRefs : OrganizationReferences courtMapping :=
  ⟨fun t => some (.organizationType t)⟩

/-- 只列第二款的封存对象，不扩大第一款对资料的范围。 -/
@[legal_model, legal_non_action] inductive SealObject where
  | material | unlawfulAsset
  deriving DecidableEq

@[legal_model] def sealObjects : LegalModel (List SealObject) :=
  ⟨{ source := freezeCourt.reading.source
     methods := [.literal]
     conclusion := "相关资料与违规取得的资产分别列入封存范围。"
     scopeNote := "具体资料关联性和资产取得方式另核。" },
   [.material, .unlawfulAsset]⟩

@[legal_model] def sealObjectMapping : LegalModel.EnumerationMapping sealObjects :=
  { entries := [("有关资料", [.material]), ("违反国家规定取得的资产", [.unlawfulAsset])] }

/-- 分别输出封存授权条件、向法院申请的义务和申请对象是否正确。 -/
@[legal_model] structure Preservation where
  maySeal : FactStatus
  mustApply : FactStatus
  properForum : FactStatus
  deriving DecidableEq

@[legal_model] def preserve : LegalModel (FactStatus → FactStatus → FactStatus → Approval → FactStatus → Option OrgType → Preservation) :=
  ⟨{ source := freezeCourt.reading.source
     methods := [.literal, .systematic]
     conclusion := "违反第一款后，封存另须必要性和负责人批准。有关存款需要冻结时应申请，封存批准不能代替申请。"
     scopeNote := "限有关资料、违规取得的资产和其中相关存款。仅查第二款条件，第四款不影响合法活动的限制另核。"
     externalFacts := ["依次核审计主体与对象及材料一致性、第一款违反、封存必要、批准、其中金融机构有关存款需要冻结、拟申请机关类别。"]
     supporting := [⟨auditFamily.source .amended2021 38 "1"
        "审计机关进行审计时，被审计单位不得转移、隐匿、篡改、毁弃财务、会计资料以及与财政收支、财务收支有关的业务、管理等资料，不得转移、隐匿、故意毁损所持有的违反国家规定取得的资产。", .relatedProvision, "违反行为的范围。"⟩,
       ⟨auditFamily.source .amended2021 38 "4"
        "审计机关采取前两款规定的措施不得影响被审计单位合法的业务活动和生产经营活动。", .relatedProvision, "实施措施另受合法活动保护限制。"⟩] },
   fun valid breach necessary a need forum =>
     ⟨checked valid ((breach.and necessary).and (a.principal.or a.otherHead)),
      checked valid (breach.and need),
      checked valid (match forum with
        | none => .undetermined
        | some t => .ofBool (decide (t ∈ freezeCourt.expected)))⟩⟩

theorem seal_iff (b n f : FactStatus) (a : Approval) (t : Option OrgType) :
    (preserve.expected .established b n a f t).maySeal = .established ↔
      (b = .established ∧ n = .established) ∧
      (a.principal = .established ∨ a.otherHead = .established) := by
  simp only [preserve, checked, FactStatus.and_eq_established_iff]
  cases a with
  | mk p o => cases p <;> cases o <;> simp [FactStatus.or]

theorem application_independent (n : FactStatus) (a : Approval) (t : OrgType) :
    (preserve.expected .established .established n a .established (some t)).mustApply = .established ∧
    ((preserve.expected .established .established n a .established (some t)).properForum =
      .established ↔ t = peopleCourtType) ∧
    (preserve.expected .established .established n a .established none).properForum =
      .undetermined := by
  by_cases h : t = peopleCourtType <;> simp [preserve, checked, freezeCourt, FactStatus.ofBool, FactStatus.and, h]

example : preserve.expected .established .established .established ⟨.negated, .negated⟩
    .established (some nationalAuditType) = ⟨.negated, .established, .negated⟩ := by decide

@[legal_model] def unaffected : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 38 "4"
        "审计机关采取前两款规定的措施不得影响被审计单位合法的业务活动和生产经营活动。"
     methods := [.literal]
     conclusion := "影响任一种合法活动即不满足该限制。"
     scopeNote := "独立检查采取第二、三款措施的方式，不据此免除向法院申请的义务。"
     externalFacts := ["核主体及措施适用范围、是否影响合法业务活动、是否影响合法生产经营活动。"] },
   fun valid business operations => checked valid (business.or operations).not⟩

theorem protection_iff (b o : FactStatus) :
    unaffected.expected .established b o = .established ↔ b = .negated ∧ o = .negated := by
  cases b <;> cases o <;> decide

/-! ## 通知与调查。提前量按实施审计前依法计入的工作日计算，负数表示迟于实施。 -/

@[legal_model] def notice : LegalModel (FactStatus → Option Int → FactStatus → Approval → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 42 "1"
        "审计机关根据经批准的审计项目计划确定的审计事项组成审计组，并应当在实施审计三日前，向被审计单位送达审计通知书；遇有特殊情况，经县级以上人民政府审计机关负责人批准，可以直接持审计通知书实施审计。"
     methods := [.literal, .systematic]
     conclusion := "通常至少提前三个工作日送达。特殊情况且获批准并直接持书实施可满足另一分支。"
     scopeNote := "仅核通知程序。未提前送达可记零，未知用空值，不从通知推定组建合规。"
     externalFacts := ["核主体与记录、向被审计单位送达的提前量、特殊情况、批准及直接持通知书实施。"]
     supporting := [⟨⟨⟨.pending "audit-regulation" "中华人民共和国审计法实施条例", "2026-09-19", 62, "2"⟩,
        "本条例第五十八条规定的期间的最后一日是法定节假日的，以节假日后的第一个工作日为期间届满日。审计法和本条例规定的其他期间以工作日计算，不含法定节假日。"⟩, .companionNorm, "条例第五十八条以外期间的工作日口径。"⟩] },
   fun valid days special a carrying =>
     let ordinary := match days with
       | none => FactStatus.undetermined
       | some d => .ofBool (decide (3 ≤ d))
     checked valid (ordinary.or ((special.and (a.principal.or a.otherHead)).and carrying))⟩

theorem ordinary_notice_iff (d : Int) (a : Approval) (c : FactStatus) :
    notice.expected .established (some d) .negated a c = .established ↔ 3 ≤ d := by
  by_cases h : 3 ≤ d <;> simp [notice, checked, FactStatus.and, FactStatus.or, FactStatus.ofBool, h]

theorem notice_edges (a : Approval) (c : FactStatus) :
    notice.expected .established (some 2) .negated a c = .negated ∧
    notice.expected .established (some 3) .negated a c = .established ∧
    notice.expected .established (some 4) .negated a c = .established ∧
    notice.expected .established none .negated a c = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem direct_notice (d : Option Int) :
    notice.expected .established d .established ⟨.negated, .established⟩ .established =
      .established := by
  cases d with
  | none => rfl
  | some n => by_cases h : 3 ≤ n <;> simp [notice, checked, FactStatus.and, FactStatus.or,
      FactStatus.ofBool, h]

example : notice.expected .established (some 2) .established ⟨.negated, .negated⟩
    .established = .negated := by decide
example : notice.expected .established (some 2) .established ⟨.established, .negated⟩
    .negated = .negated := by decide

@[legal_model] def investigation : LegalModel (FactStatus → Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 43 "2"
        "向有关单位和个人进行调查时，审计人员应当不少于二人，并出示其工作证件和审计通知书副本。"
     methods := [.literal]
     conclusion := "不少于含二人，出示工作证件与审计通知书副本须同时满足。"
     scopeNote := "限向有关单位和个人进行调查，不能推为审计组编制。"
     externalFacts := ["核调查场景和主体、实际审计人员数、两类文件的出示。"] },
   fun valid count credentials copy =>
     let staffed := match count with
       | none => FactStatus.undetermined
       | some n => .ofBool (decide (2 ≤ n))
     checked valid (staffed.and (credentials.and copy))⟩

theorem investigators_iff (n : Nat) (id copy : FactStatus) :
    investigation.expected .established (some n) id copy = .established ↔
      2 ≤ n ∧ id = .established ∧ copy = .established := by
  by_cases h : 2 ≤ n <;>
    simp [investigation, checked, FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem staffing_edges (id copy : FactStatus) :
    investigation.expected .established (some 0) id copy = .negated ∧
    investigation.expected .established (some 1) id copy = .negated ∧
    investigation.expected .established (some 2) id copy = id.and copy ∧
    investigation.expected .established (some 3) id copy = id.and copy ∧
    investigation.expected .established none id copy = FactStatus.undetermined.and (id.and copy) := by
  cases id <;> cases copy <;> decide

/-! ## 审计决定的送达、生效、执行与通报 -/

@[legal_model] def effective : LegalModel (FactStatus → Option Int → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 45 "2"
        "审计机关应当将审计机关的审计报告和审计决定送达被审计单位和有关主管机关、单位，并报上一级审计机关。审计决定自送达之日起生效。"
     methods := [.literal]
     conclusion := "以依法核定的送达日为零，送达当日即生效。"
     scopeNote := "只判断初始生效时点。另行报上一级的义务不改变这个起点。"
     externalFacts := ["核主体与决定同一性。输入观察日减送达日的日差，尚未送达可用负值表示，送达先后不明用空值。"] },
   fun valid offset => checked valid (match offset with
     | none => .undetermined
     | some d => .ofBool (decide (0 ≤ d)))⟩

theorem service_iff (d : Int) :
    effective.expected .established (some d) = .established ↔ 0 ≤ d := by
  by_cases h : 0 ≤ d <;> simp [effective, checked, FactStatus.ofBool, h]

@[legal_model] def execution : LegalModel (FactStatus → Option Int → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 51 "1"
        "审计机关在法定职权范围内作出的审计决定，被审计单位应当执行。"
     methods := [.literal, .systematic]
     conclusion := "法定职权内作出的决定自送达日起应执行。另有停止执行时不据本款认定当下须执行。"
     scopeNote := "仅核同一仍有效力基础的决定。是否实际停止须另查，不从申请救济推定。"
     externalFacts := ["主体和材料一致性、送达日差、法定职权、依法已停止执行。"]
     supporting := [⟨effective.reading.source, .relatedProvision, "决定的生效时点。"⟩,
       ⟨⟨⟨.pending "audit-regulation" "中华人民共和国审计法实施条例", "2026-09-19", 58, "3"⟩,
         "裁决期间，审计决定不停止执行。"⟩, .companionNorm, "裁决期间的一般规则。同款例外下是否已停止另核。"⟩] },
   fun valid offset competence stayed =>
     checked valid (((effective.expected valid offset).and competence).and stayed.not)⟩

theorem execution_edges (c s : FactStatus) :
    execution.expected .established (some (-1)) c s = .negated ∧
    execution.expected .established (some 0) c s = c.and s.not ∧
    execution.expected .established (some 1) c s = c.and s.not ∧
    execution.expected .established none c s = FactStatus.undetermined.and (c.and s.not) := by
  cases c <;> cases s <;> decide

theorem execution_iff (d : Int) (c s : FactStatus) :
    execution.expected .established (some d) c s = .established ↔
      (0 ≤ d ∧ c = .established) ∧ s = .negated := by
  simp only [execution, checked, FactStatus.and_eq_established_iff, service_iff]
  cases s <;> simp [FactStatus.not]

@[legal_model] def notify : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 51 "2"
        "审计机关依法责令被审计单位缴纳应当上缴的款项，被审计单位拒不执行的，审计机关应当通报有关主管机关、单位，有关主管机关、单位应当依照有关法律、行政法规的规定予以扣缴或者采取其他处理措施，并将处理结果书面告知审计机关。"
     methods := [.literal]
     conclusion := "依法责令缴纳应上缴款项且拒不执行，才触发审计机关向有关主管机关、单位的通报义务。"
     scopeNote := "不把一般未执行直接等同拒缴，不推定审计机关可以自行扣缴。"
     externalFacts := ["主体及记录一致性、依法作出该缴款命令、对该命令拒不执行。"] },
   fun valid order refusal => checked valid (order.and refusal)⟩

theorem notification_iff (v o r : FactStatus) :
    notify.expected v o r = .established ↔
      v = .established ∧ o = .established ∧ r = .established := by
  cases v <;> cases o <;> cases r <;> decide

/-! ## 第53条。分别保留两款文义触发结果，再对同一决定核对条例适用依据。 -/

@[legal_model] def ordinaryRoutes : LegalModel (List Action) :=
  ⟨{ source := auditFamily.source .amended2021 53 "1"
        "被审计单位对审计机关作出的有关财务收支的审计决定不服的，可以依法申请行政复议或者提起行政诉讼。"
     methods := [.literal]
     conclusion := "申请行政复议和提起行政诉讼是两种选择，分别取申请与起诉的动作。"
     scopeNote := "限财务收支决定。不判断个案受理或程序先后。" },
   [.request, .file]⟩

@[legal_model] def ordinaryMapping : LegalModel.EnumerationMapping ordinaryRoutes :=
  { entries := [("申请行政复议", [.request]), ("提起行政诉讼", [.file])] }

@[legal_model] def governments : LegalModel (List OrgRef) :=
  ⟨{ source := auditFamily.source .amended2021 53 "2"
        "被审计单位对审计机关作出的有关财政收支的审计决定不服的，可以提请审计机关的本级人民政府裁决，本级人民政府的裁决为最终决定。"
     methods := [.literal, .systematic]
     conclusion := "本级人民政府按审计机关层级对应中央人民政府或地方人民政府，裁决为最终决定。"
     scopeNote := "这里只列可对应的组织范围。具体同级关系须另核。"
     supporting := [⟨stateCouncilIdentity.reading.source, .relatedProvision, "中央人民政府。"⟩,
       ⟨localGovernmentClass.reading.source, .relatedProvision, "地方人民政府。"⟩] },
   [.organization stateCouncilIdentity.expected, .organizationType localGovernmentType]⟩

@[legal_model] def governmentMapping : LegalModel.EnumerationMapping governments :=
  { entries := [("本级人民政府",
      [.organization stateCouncilIdentity.expected, .organizationType localGovernmentType])] }

@[legal_model, legal_organization_use] def governmentRefs : OrganizationReferences governmentMapping :=
  ⟨some⟩

/-- 前两项是两款的文字条件，后两项是按条例核对后的路径，均不判断是否逾期。 -/
@[legal_model] structure Routes where
  financialText : FactStatus
  fiscalText : FactStatus
  reviewOrSuit : FactStatus
  finalRuling : FactStatus
  deriving DecidableEq

@[legal_model] def remedy : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Routes) :=
  ⟨{ source := ordinaryRoutes.reading.source
     methods := [.literal, .systematic]
     conclusion := "按收支内容分别检验两款。联读条例时以整项决定是否属于第五十八条为分界，其他决定走第五十九条。若所选路径的本法依据未能确认，暂不合并定论。"
     scopeNote := "限被审计单位对审计机关所作决定的救济种类。混合内容本身不决定监督依据，也不自动拆分文书。"
     externalFacts := ["依次核主体和记录一致性、不服、涉及财务、涉及财政、整项决定属于条例第五十八条列明监督依据。"]
     supporting := [⟨auditFamily.source .amended2021 53 "2"
        "被审计单位对审计机关作出的有关财政收支的审计决定不服的，可以提请审计机关的本级人民政府裁决，本级人民政府的裁决为最终决定。", .relatedProvision, "财政收支的本级政府最终裁决。"⟩,
       ⟨⟨⟨.pending "audit-regulation" "中华人民共和国审计法实施条例", "2026-09-19", 58, "1"⟩,
        "被审计单位对审计机关依照审计法第十八条、第十九条和本条例第十九条规定进行审计监督作出的审计决定不服的，可以自审计决定送达之日起60日内，提请审计机关的本级人民政府裁决，本级人民政府的裁决为最终决定。"⟩, .companionNorm, "列明监督依据，期间另查。"⟩,
       ⟨⟨⟨.pending "audit-regulation" "中华人民共和国审计法实施条例", "2026-09-19", 59, "1"⟩,
        "除本条例第五十八条规定的可以提请裁决的审计决定外，被审计单位对审计机关作出的其他审计决定不服的，可以依法申请行政复议或者提起行政诉讼。"⟩, .companionNorm, "排除可提请裁决的决定。"⟩] },
   fun valid disputed financial fiscal basis =>
     let financialText := checked valid (disputed.and financial)
     let fiscalText := checked valid (disputed.and fiscal)
     let aligned := match basis with
       | .established => fiscal
       | .negated => financial
       | .undetermined => .undetermined
     ⟨financialText, fiscalText, checked (valid.and aligned) (disputed.and basis.not),
       checked (valid.and aligned) (disputed.and basis)⟩⟩

/-- 同一混合决定的两个文字条件可同时成立。仅变动监督依据，合并判断即分流。 -/
theorem mixed_decision (basis : FactStatus) :
    remedy.expected .established .established .established .established basis =
      ⟨.established, .established, basis.not, basis⟩ := by
  cases basis <;> decide

theorem ruling_iff (d financial fiscal basis : FactStatus) :
    (remedy.expected .established d financial fiscal basis).finalRuling = .established ↔
      d = .established ∧ fiscal = .established ∧ basis = .established := by
  cases basis <;> cases d <;> cases fiscal <;> cases financial <;> decide

theorem review_iff (d financial fiscal basis : FactStatus) :
    (remedy.expected .established d financial fiscal basis).reviewOrSuit = .established ↔
      d = .established ∧ financial = .established ∧ basis = .negated := by
  cases basis <;> cases d <;> cases financial <;> cases fiscal <;> decide

theorem wrong_party (d f p b : FactStatus) :
    remedy.expected .negated d f p b =
      ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ := by rfl

example : remedy.expected .established .established .negated .established .negated =
    ⟨.negated, .established, .undetermined, .undetermined⟩ := by decide

-- 分开核验主款与配套条号，防止规则计算仍正确而引错同法相邻款。
example : [account.provision, recipients.provision, freezeCourt.provision, unaffected.provision,
    notice.provision,
    investigation.provision, effective.provision, execution.provision, notify.provision,
    ordinaryRoutes.provision, governments.provision].map (fun p => (p.article, p.paragraph)) =
    [(37,"2"), (37,"3"), (38,"2"), (38,"4"), (42,"1"), (43,"2"), (45,"2"), (51,"1"), (51,"2"),
     (53,"1"), (53,"2")] := by decide

example : (preserve.supporting ++ notice.supporting ++ execution.supporting ++ remedy.supporting).map
    (fun s => (s.provision.article, s.provision.paragraph)) =
    [(38,"1"), (38,"4"), (62,"2"), (45,"2"), (58,"3"), (53,"2"), (58,"1"), (59,"1")] := by decide

example : courtRefs.referent peopleCourtType = some (.organizationType peopleCourtType) := by decide

end CnLaw.Semantics.Economic.Audit.Procedure
