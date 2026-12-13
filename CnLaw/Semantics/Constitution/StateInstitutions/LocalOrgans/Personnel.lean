import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment

/-!
# 形式化范围：中华人民共和国宪法第101条（2004、2018年修正文本）

第一款：地方各级人大选举、罢免本级政府的明列正副职。第二款：县级以上人大选举、罢免本级法院院长、
检察院检察长，以及2018年增列的监察委员会主任；检察长另须由上级检察长提请该级人大常委会批准。
不把提出、选举、罢免和批准合并为同一机关的职权。具体机关身份、职务和程序事实由调用者核实。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.Personnel
open CnLaw CnLaw.Organization

/-! ## 第101条第一款：政府职务 -/

/-- 仅表示本款列举的职务；具体人员是否处于本级政府及相应层级是外部事实。 -/
@[legal_model, legal_non_action] inductive GovernmentOffice where
  | governor | deputyGovernor | mayor | deputyMayor | countyHead | deputyCountyHead
  | districtHead | deputyDistrictHead | townshipHead | deputyTownshipHead | townHead | deputyTownHead
  deriving DecidableEq, Repr

/-- 两种行为虽属同一机关的职权，但仍分别表示；不判断具体表决是否已完成。 -/
@[legal_model, legal_action] inductive Action where | elect | remove deriving DecidableEq, Repr

@[legal_model] def governmentOffices : List GovernmentOffice :=
  [.governor,.deputyGovernor,.mayor,.deputyMayor,.countyHead,.deputyCountyHead,
   .districtHead,.deputyDistrictHead,.townshipHead,.deputyTownshipHead,.townHead,.deputyTownHead]

@[legal_model] def governmentActions : List Action := [.elect,.remove]

/-- 本级关系与法定机关身份缺证时不推定具有该项职权。 -/
@[legal_model] def governmentAuthority (office : GovernmentOffice) (action : Action)
    (localCongress sameLevel : FactStatus) : FactStatus :=
  FactStatus.all [.ofBool (governmentOffices.contains office), .ofBool (governmentActions.contains action),
    localCongress, sameLevel]

@[legal_source] def source2018Art101p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨101,0⟩,"1"⟩
  quotation := "地方各级人民代表大会分别选举并且有权罢免本级人民政府的省长和副省长、市长和副市长、县长和副县长、区长和副区长、乡长和副乡长、镇长和副镇长。"

@[legal_source] def source2004Art101p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨101,0⟩,"1"⟩
  quotation := "地方各级人民代表大会分别选举并且有权罢免本级人民政府的省长和副省长、市长和副市长、县长和副县长、区长和副区长、乡长和副乡长、镇长和副镇长。"

@[legal_model] def governmentOfficeBinding : LegalModel (List GovernmentOffice) :=
  ⟨{ source := source2018Art101p1, methods := [.literal]
     conclusion := "地方各级人大对本级政府明列的十二类正副职拥有选举及罢免职权。"
     scopeNote := "仅明列政府职位，不推定某一人大有权选择其他层级职位。"
     supporting := [⟨source2004Art101p1,.relatedProvision,"2004版同款保留同一明列范围。"⟩]
     externalFacts := ["相应政府、职务所属层级及地方人大机关身份。"] }, governmentOffices⟩

@[legal_model] def historicGovernmentOfficeBinding : LegalModel (List GovernmentOffice) :=
  ⟨{ source := source2004Art101p1, methods := [.literal]
     conclusion := "2004年修正文本保留同一明列政府职务。"
     scopeNote := "仅历史原文见证，无独立历史 Norm 对照。" }, governmentOffices⟩

/-- 2018年政府职务原文的六组明列词项，恰好对应十二类正副职。 -/
@[legal_model] def governmentOfficeMapping : LegalModel.EnumerationMapping governmentOfficeBinding :=
  { entries := [("省长和副省长",[.governor,.deputyGovernor]),
      ("市长和副市长",[.mayor,.deputyMayor]), ("县长和副县长",[.countyHead,.deputyCountyHead]),
      ("区长和副区长",[.districtHead,.deputyDistrictHead]),
      ("乡长和副乡长",[.townshipHead,.deputyTownshipHead]), ("镇长和副镇长",[.townHead,.deputyTownHead])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 同款旧版词组不变，共用映射资料但保留独立版别覆盖证明。 -/
@[legal_model] def historicGovernmentOfficeMapping : LegalModel.EnumerationMapping historicGovernmentOfficeBinding :=
  { entries := governmentOfficeMapping.entries
    termsPresent := governmentOfficeMapping.termsPresent
    distinctTerms := governmentOfficeMapping.distinctTerms
    distinctValues := governmentOfficeMapping.distinctValues
    complete := by decide }

@[legal_model] def governmentActionBinding : LegalModel (List Action) :=
  LegalModel.mk governmentOfficeBinding.reading governmentActions

@[legal_model] def governmentActionMapping : LegalModel.EnumerationMapping governmentActionBinding :=
  { entries := [("选举",[.elect]), ("罢免",[.remove])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def governmentAuthorityBinding :=
  LegalModel.mk governmentOfficeBinding.reading (governmentAuthority, governmentActions)

theorem governmentAuthority_iff (o : GovernmentOffice) (a : Action) (c l : FactStatus) :
    governmentAuthority o a c l = .established ↔ c = .established ∧ l = .established := by
  cases o <;> cases a <;> cases c <;> cases l <;> decide

/-! ## 第101条第二款：县级以上人大的人事职权及检察长批准程序 -/

/-- 统一版别，仅接收本专题已核对的两个修正文本。 -/
@[legal_auxiliary "使用统一宪法版本身份，限制在已核对的2004、2018版"]
abbrev Edition := CnLaw.Semantics.Constitution.ScopedEdition [.amended2004,.amended2018]

@[legal_model, legal_non_action] inductive JudicialOffice where
  | supervisionDirector | courtPresident | procuratorGeneral
  deriving DecidableEq, Repr

/-- 2004版没有本款明列的监察委员会主任；不由此判断其他法源或某一案件。 -/
@[legal_model] def judicialOffices (e : Edition) : List JudicialOffice :=
  if e == .amended2018 then [.supervisionDirector,.courtPresident,.procuratorGeneral]
  else [.courtPresident,.procuratorGeneral]

/-- 第101条第二款要求县级及以上且本级；层级未知须保留待定。 -/
@[legal_model] def judicialAuthority (e : Edition) (office : JudicialOffice)
    (action : Action) (level : Option LocalOrgans.Level)
    (localCongress sameLevel : FactStatus) : FactStatus :=
  FactStatus.all [.ofBool ((judicialOffices e).contains office), .ofBool (governmentActions.contains action),
    (match level with | none => .undetermined | some .belowCounty => .negated | some _ => .established),
    localCongress, sameLevel]

/-- 上级检察院检察长提请，与该级人大常委会批准，是两个独立程序角色。 -/
@[legal_model, legal_action] inductive ApprovalStage where | upperProcuratorSubmission | correspondingCommitteeApproval
  deriving DecidableEq, Repr

/-- 只对本条明列的检察长选举和罢免返回追加程序；空列表不排除其他法源程序。 -/
@[legal_model] def approvalStages (office : JudicialOffice) (_action : Action) : List ApprovalStage :=
  if office == .procuratorGeneral then [.upperProcuratorSubmission,.correspondingCommitteeApproval] else []

/-- 这里只核查本条追加程序，不能代替对原选举、罢免权限和事实的核查。 -/
@[legal_model] def approvalEvidence (office : JudicialOffice) (action : Action)
    (evidence : ApprovalStage → FactStatus) : FactStatus :=
  FactStatus.all ((approvalStages office action).map evidence)

@[legal_source] def source2018Art101p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨101,0⟩,"2"⟩
  quotation := "县级以上的地方各级人民代表大会选举并且有权罢免本级监察委员会主任、本级人民法院院长和本级人民检察院检察长。选出或者罢免人民检察院检察长，须报上级人民检察院检察长提请该级人民代表大会常务委员会批准。"

@[legal_source] def source2004Art101p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨101,0⟩,"2"⟩
  quotation := "县级以上的地方各级人民代表大会选举并且有权罢免本级人民法院院长和本级人民检察院检察长。选出或者罢免人民检察院检察长，须报上级人民检察院检察长提请该级人民代表大会常务委员会批准。"

@[legal_model] def judicialOfficeBinding : LegalModel (List JudicialOffice) :=
  ⟨{ source := source2018Art101p2, methods := [.literal,.historical]
     conclusion := "县级以上的本级人大选举及罢免三类明列职务；2004版仅两类。"
     scopeNote := "明列权限，具体层级及身份须核定；不从未列出推导一般禁止。"
     supporting := [⟨source2004Art101p2,.relatedProvision,"旧版对照，2018年新增监察委员会主任。"⟩] },
   judicialOffices .amended2018⟩

@[legal_model] def historicJudicialOfficeBinding : LegalModel (List JudicialOffice) :=
  ⟨{ source := source2004Art101p2, methods := [.literal]
     conclusion := "本版明列法院院长及检察院检察长两类。"
     scopeNote := "限2004修正文本，历史结构化抽取未核验。" }, judicialOffices .amended2004⟩

/-- 两版按各自正文和同一类型区分明列范围，而非从现行类型全集推断旧版权限。 -/
@[legal_model] def judicialOfficeMapping : LegalModel.EnumerationMapping judicialOfficeBinding :=
  { entries := [("本级监察委员会主任",[.supervisionDirector]), ("本级人民法院院长",[.courtPresident]),
      ("本级人民检察院检察长",[.procuratorGeneral])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicJudicialOfficeMapping : LegalModel.EnumerationMapping historicJudicialOfficeBinding :=
  { entries := judicialOfficeMapping.entries.drop 1
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def judicialAuthorityBinding := LegalModel.mk judicialOfficeBinding.reading judicialAuthority

@[legal_model] def procuratorApprovalBinding : LegalModel (JudicialOffice → Action → List ApprovalStage) :=
  ⟨{ source := source2018Art101p2, methods := [.literal]
     conclusion := "选出或罢免检察长，须报上级检察长提请该级人大常委会批准。"
     scopeNote := "两动作均须追加程序，提请者和批准者不同；其他职务不由本款推定相同程序。"
     supporting := [⟨source2004Art101p2,.relatedProvision,"旧版同一程序。"⟩]
     externalFacts := ["上级检察长是否实际提请、该级人大常委会是否批准。"] }, approvalStages⟩

/-- 第101条的检察长追加程序为两阶段。同一追加程序也用于罢免。 -/
@[legal_model] def procuratorStagesBinding : LegalModel (List ApprovalStage) :=
  LegalModel.mk procuratorApprovalBinding.reading (approvalStages .procuratorGeneral .elect)

@[legal_model] def procuratorStagesMapping : LegalModel.EnumerationMapping procuratorStagesBinding :=
  { entries := [("上级人民检察院检察长提请",[.upperProcuratorSubmission]),
      ("该级人民代表大会常务委员会批准",[.correspondingCommitteeApproval])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

theorem sameProcuratorStages : procuratorStagesBinding.expected =
    procuratorApprovalBinding.expected .procuratorGeneral .remove := rfl

@[legal_model] def approvalEvidenceBinding := LegalModel.mk procuratorApprovalBinding.reading approvalEvidence

theorem procuratorApproval_iff (a : Action) (e : ApprovalStage → FactStatus) :
    approvalEvidence .procuratorGeneral a e = .established ↔
      e .upperProcuratorSubmission = .established ∧ e .correspondingCommitteeApproval = .established := by
  simp [approvalEvidence, approvalStages, FactStatus.all, FactStatus.and_eq_established_iff]

example : judicialAuthority .amended2018 .supervisionDirector .elect (some .county) .established .established = .established := by decide
example : judicialAuthority .amended2004 .supervisionDirector .elect (some .county) .established .established = .negated := by decide
example : judicialAuthority .amended2018 .courtPresident .remove (some .belowCounty) .established .established = .negated := by decide
example : judicialAuthority .amended2018 .courtPresident .remove none .established .established = .undetermined := by decide
example : approvalEvidence .procuratorGeneral .remove (fun s => if s == .upperProcuratorSubmission then .established else .undetermined) = .undetermined := by decide


/-! ## 第101条第二款：从按日机构记录核对本级 -/

/-- 分类是本条适用的机构职能，不是机构名称或真实任职人的身份。 -/
@[legal_model, legal_non_action] inductive InstitutionalRole where
  | localCongress | localSupervisionCommission | localCourt | localProcuratorate | other
  deriving DecidableEq, Repr

/- other 仅是已核定不在本条机关范围的分类标签，不能作为原文明列对象。 -/
attribute [legal_auxiliary "本条机关范围外的已核定分类，不是宪法明列机关"] InstitutionalRole.other

/-- 2018年本款涉及的四类机关；不推定真实机关身份。 -/
@[legal_model] def institutionRoleBinding : LegalModel (List InstitutionalRole) :=
  ⟨{ source := source2018Art101p2, methods := [.literal]
     conclusion := "县级以上地方人大与明列三类本级职务所属机关。"
     scopeNote := "仅为本款机关身份类别；范围外分类不是原文明列。" },
   [.localCongress,.localSupervisionCommission,.localCourt,.localProcuratorate]⟩

@[legal_model] def institutionRoleMapping : LegalModel.EnumerationMapping institutionRoleBinding :=
  { entries := [("地方各级人民代表大会",[.localCongress]),
      ("本级监察委员会",[.localSupervisionCommission]), ("本级人民法院",[.localCourt]),
      ("本级人民检察院",[.localProcuratorate])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 法定职务所属的机构类别；机构类别本身不证明本级。 -/
@[legal_model] def officeInstitutionRole : JudicialOffice → InstitutionalRole
  | .supervisionDirector => .localSupervisionCommission
  | .courtPresident => .localCourt
  | .procuratorGeneral => .localProcuratorate

/-- 已复核的机构类型、行政区分类：不能从名称猜类型或从同名区县猜地域。
没有可采分类时返回 none；已知不属于本条的机关标记为 other。 -/
@[legal_auxiliary "接入既有带日期的机构与辖区记录，由经核定的分类字典提供类型投影"]
structure InstitutionalClassification where
  roleOf : OrgType → Option InstitutionalRole
  levelOf : TerritoryRecord → Option LocalOrgans.Level

/-- 通过共用宪法版本记录按日选版；不补造未纳入本专题的历史版本。 -/
@[legal_model] def judicialEditionAt (day : CnLaw.DatedReference.Day) : Option Edition :=
  match CnLaw.Edition.lookup [CnLaw.Semantics.Constitution.edition2004,
      CnLaw.Semantics.Constitution.edition2018] "cn_01_001" day with
  | .unique v =>
    if v == CnLaw.Semantics.Constitution.edition2004 then some .amended2004
    else if v == CnLaw.Semantics.Constitution.edition2018 then some .amended2018 else none
  | _ => none

/-- 对提出选举或罢免的人大与职务所属机关，解析同一日期的有效记录。
同级行政区的抽象层级相同仍不够：须是同一行政区身份，并且机关类别适当。
不认定真实人事行为或检察长追加批准已经完成。 -/
@[legal_model] def judicialAuthorityFromOrganizations
    (classify : InstitutionalClassification) (orgs : List OrgRecord)
    (territories : List TerritoryRecord) (day : CnLaw.DatedReference.Day)
    (congress target : OrgId) (office : JudicialOffice) (action : Action) : FactStatus :=
  match judicialEditionAt day, resolveOrgAt orgs congress day, resolveOrgAt orgs target day with
  | some edition, .active actor, .active institution =>
    let actorRole := (classify.roleOf actor.orgType).map
      (fun role => FactStatus.ofBool (role == .localCongress))
    let targetRole := (classify.roleOf institution.orgType).map
      (fun role => FactStatus.ofBool (role == officeInstitutionRole office))
    match resolveTerritoryAt territories actor.territory day,
        resolveTerritoryAt territories institution.territory day with
    | .active actorArea, .active institutionArea =>
      let sameTerritory := FactStatus.ofBool (actorArea.territory == institutionArea.territory)
      judicialAuthority edition office action (classify.levelOf actorArea)
        (actorRole.getD .undetermined) (sameTerritory.and (targetRole.getD .undetermined))
    | _, _ => .undetermined
  | none, _, _ => .undetermined
  | _, .unknown, _ | _, .conflict, _ | _, _, .unknown | _, _, .conflict => .undetermined
  | _, _, _ => .negated

@[legal_model] def judicialInstitutionBinding :=
  LegalModel.mk
    { source := source2018Art101p2, methods := [.literal,.systematic]
      conclusion := "本级的职权须同时核对县级以上的地方人大、目标机关类别及同一行政区身份。"
      scopeNote := "不以抽象行政层级相同代替同一辖区；不将修正前后机关身份混同，不判断具体人事行为。"
      supporting := [⟨source2004Art101p2,.relatedProvision,"2004版保留本级限制但尚未列入监察委员会主任。"⟩]
      externalFacts := ["已复核的机构类型和行政区分类、查询日期与两个机关的机构记录。"] }
    (officeInstitutionRole, judicialEditionAt, judicialAuthorityFromOrganizations)

/-- With two resolved institutions and jurisdictions, established authority
forces equal jurisdiction identities, not simply a matching rank. -/
theorem jurisdiction_eq_of_judicialAuthority_established
    {classify : InstitutionalClassification} {orgs : List OrgRecord}
    {territories : List TerritoryRecord} {day : CnLaw.DatedReference.Day}
    {congress target : OrgId} {edition : Edition} {office : JudicialOffice} {action : Action}
    {actor institution : OrgRecord} {actorArea institutionArea : TerritoryRecord}
    (hv : judicialEditionAt day = some edition)
    (ha : resolveOrgAt orgs congress day = .active actor)
    (hi : resolveOrgAt orgs target day = .active institution)
    (hta : resolveTerritoryAt territories actor.territory day = .active actorArea)
    (hti : resolveTerritoryAt territories institution.territory day = .active institutionArea)
    (h : judicialAuthorityFromOrganizations classify orgs territories day congress target office action =
      .established) : actorArea.territory = institutionArea.territory := by
  simp only [judicialAuthorityFromOrganizations, hv, ha, hi, hta, hti, judicialAuthority] at h
  rw [FactStatus.all_eq_established_iff] at h
  let targetFact := ((classify.roleOf institution.orgType).map
    (fun role => FactStatus.ofBool (role == officeInstitutionRole office))).getD .undetermined
  have pair := h ((FactStatus.ofBool (actorArea.territory == institutionArea.territory)).and
    targetFact) (by simp [targetFact])
  have same := (FactStatus.and_eq_established_iff _ _).mp pair |>.1
  cases hEq : actorArea.territory == institutionArea.territory
  · simp [hEq, FactStatus.ofBool] at same
  · exact beq_iff_eq.mp hEq

/-! ## 第101条的术语解释：只映射本条核对过的表达，不解释 Norm 字段 -/

/-- 所列同级政府正副职的成对表述对应两个独立职务，不扩展到其他职务。 -/
@[legal_model] def governmentPair : String → Option (List GovernmentOffice) :=
  governmentOfficeMapping.decode

/-- 本条用语分别表达地方人大主体及本级政府职务的选任和罢免。 -/
@[legal_model] def localCongressPhrase : String := "地方各级人民代表大会"
@[legal_model] def governmentActionPhrase : String := "选举并且有权罢免本级人民政府的"

/-- 本款明列成对政府职务的表达，只识别已核对的连接及词组。 -/
@[legal_model] def governmentOfficeWords (text : String) : Option (List GovernmentOffice) := do
  guard (text.startsWith governmentActionPhrase)
  let lists ← ((text.drop governmentActionPhrase.length).toString.splitOn "、").mapM governmentPair
  return lists.flatten

@[legal_model] def governmentTerminologyBinding :=
  LegalModel.mk
    { source := source2018Art101p1, methods := [.literal]
      conclusion := "将本级政府职务的成对列举逐一识别为不同的正职、副职。"
      scopeNote := "只识别本款核对过的主体、行为和职务词项，不认定个案的同级关系。" }
    (governmentPair, localCongressPhrase, governmentActionPhrase, governmentOfficeWords)

/-- 明列职务词项只识别职务；具体是否本级仍由司法职务模型核对。 -/
@[legal_model] def judicialOffice (text : String) : Option JudicialOffice := do
  let [office] ← judicialOfficeMapping.decode text | none
  return office

@[legal_model] def countyOrHigherCongressPhrase : String := "县级以上的地方各级人民代表大会"
@[legal_model] def judicialActionPhrase : String := "选举并且有权罢免"

/-- 本款三类职务的列举允许原文中的顿号、和字连接；不猜测未核对的词形。 -/
@[legal_model] def judicialOfficeWords (text : String) : Option (List JudicialOffice) := do
  guard (text.startsWith judicialActionPhrase)
  let tokens := ((text.drop judicialActionPhrase.length).toString.replace "和" "、").splitOn "、"
  tokens.mapM judicialOffice

@[legal_model] def judicialTerminologyBinding :=
  LegalModel.mk
    { source := source2018Art101p2, methods := [.literal]
      conclusion := "县级以上地方人大及三个本级司法监察职务的术语分别识别。"
      scopeNote := "按2018版解释；不能从词项识别推出真实身份、同级关系或个案权限。" }
    (judicialOffice, countyOrHigherCongressPhrase, judicialActionPhrase, judicialOfficeWords)

@[legal_model] def approvalTriggerPhrase : String := "选出或者罢免人民检察院检察长"

@[legal_model] def approvalTerminologyBinding :=
  LegalModel.mk
    { source := source2018Art101p2, methods := [.literal]
      conclusion := "提请与批准是不同程序阶段；仅识别到提请不等于已含批准。"
      scopeNote := "限定于本款检察长选任、罢免和明列阶段；不推定实际完成。" }
    approvalTriggerPhrase

/-! ## 术语对照的纯接口与模型回归
仅声明本条解释所识别的原文主体、前提及语句改写，不读取抽取数据。 -/

@[norm_projection] def governmentProjection : LegalModel.EnumerationProjection governmentOfficeBinding :=
  { relation := .authority, paragraphRelations := [.authority], actor := localCongressPhrase, prerequisites := []
    decode := governmentOfficeWords
    variants := [(fun s => s.replace "省长和副省长、市长和副市长" "市长和副市长、省长和副省长", some true),
      (fun s => s.replace "、镇长和副镇长" "", some false)]
    wrongActors := ["全国人民代表大会"] }

@[norm_projection] def judicialProjection : LegalModel.EnumerationProjection judicialOfficeBinding :=
  { relation := .authority, paragraphRelations := [.authority,.procedure], actor := countyOrHigherCongressPhrase, prerequisites := []
    decode := judicialOfficeWords
    variants := [(fun s => s.replace "本级监察委员会主任、" "", some false),
      (fun s => s.replace "本级人民法院院长" "本级监察委员会主任", some false),
      (fun s => s.replace "本级人民法院院长" "本级人民法院副院长", none)]
    wrongActors := ["地方各级人民代表大会"] }

@[norm_projection] def approvalProjection : LegalModel.EnumerationProjection procuratorStagesBinding :=
  { relation := .procedure, paragraphRelations := [.authority,.procedure], actor := countyOrHigherCongressPhrase
    prerequisites := [approvalTriggerPhrase]
    decode := fun text => match text with
      | "选出或者罢免人民检察院检察长，须报上级人民检察院检察长提请该级人民代表大会常务委员会批准" => do
        let submission ← procuratorStagesMapping.decode "上级人民检察院检察长提请"
        let approval ← procuratorStagesMapping.decode "该级人民代表大会常务委员会批准"
        return submission ++ approval
      | "选出或者罢免人民检察院检察长，须报上级人民检察院检察长提请" =>
        procuratorStagesMapping.decode "上级人民检察院检察长提请"
      | _ => none
    variants := [(fun s => s.replace "该级人民代表大会常务委员会批准" "", some false)] }

/-- 版别正文见证的原文标题只用于定位；具体法源仍由模型源对象识别。 -/
@[legal_auxiliary "2018版正文条号定位，不是法律判断"]
def governmentText2018 : LegalModel.HistoricalQuotation := ⟨source2018Art101p1,"第一百零一条　"⟩
@[legal_auxiliary "2018版正文条号定位，不是法律判断"]
def judicialText2018 : LegalModel.HistoricalQuotation := ⟨source2018Art101p2,"第一百零一条　"⟩
@[legal_auxiliary "2004版正文条号定位，不是法律判断"]
def governmentText2004 : LegalModel.HistoricalQuotation := ⟨source2004Art101p1,"第一百零一条 "⟩
@[legal_auxiliary "2004版正文条号定位，不是法律判断"]
def judicialText2004 : LegalModel.HistoricalQuotation := ⟨source2004Art101p2,"第一百零一条 "⟩

/-! 合成机构回归。标识与日期不描述实际机关或证明实际任免。 -/
example :
    (let fixtureTerritory (id kind : String) : TerritoryRecord :=
       ⟨⟨id⟩, id, kind, none, ⟨id ++ "-boundary"⟩, 20040101, none, none, "synthetic"⟩
     let fixtureOrg (id kind area : String) : OrgRecord :=
       ⟨⟨id⟩, id, ⟨kind⟩, none, ⟨area⟩, [], 20040101, none, none, "synthetic"⟩
     let fixtureClassification : InstitutionalClassification :=
       { roleOf := fun t => match t.key with
           | "fixture-congress" => some .localCongress
           | "fixture-commission" => some .localSupervisionCommission
           | "fixture-court" => some .localCourt
           | _ => none
         levelOf := fun t => match t.kind with
           | "fixture-county" => some .county
           | "fixture-below-county" => some .belowCounty
           | _ => none }
     let a := fixtureTerritory "a" "fixture-county"
     let b := fixtureTerritory "b" "fixture-county"
     let congress := fixtureOrg "congress" "fixture-congress" "a"
     let commission := fixtureOrg "commission" "fixture-commission" "a"
     let foreign := { commission with territory := ⟨"b"⟩ }
     let court := { commission with orgType := ⟨"fixture-court"⟩ }
     let unknown := { commission with orgType := ⟨"fixture-unknown"⟩ }
     let check (orgs : List OrgRecord) (areas : List TerritoryRecord) (day : CnLaw.DatedReference.Day) :=
       judicialAuthorityFromOrganizations fixtureClassification orgs areas day
         congress.org commission.org .supervisionDirector .elect
     let results := [check [congress, commission] [a, b] 20180311 == .established,
       check [congress, foreign] [a, b] 20180311 == .negated,
       check [congress, court] [a, b] 20180311 == .negated,
       check [congress, commission] [{ a with kind := "fixture-below-county" }, b] 20180311 == .negated,
       check [congress, unknown] [a, b] 20180311 == .undetermined,
       check [congress, commission] [b] 20180311 == .undetermined,
       check [congress, commission, foreign] [a, b] 20180311 == .undetermined,
       check [congress] [a, b] 20180311 == .undetermined,
       check [congress, commission] [a, b] 20180310 == .negated,
       check [congress, commission] [a, b] 20040313 == .undetermined]
     results.length == 10 && results.all id) = true := by decide

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def localPersonnelActionConcepts : CnLaw.LegalModel (Action → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk governmentActionBinding.reading
    (fun
      | .elect => [.elect]
      | .remove => [.remove])

@[legal_model] def approvalStageConcepts : CnLaw.LegalModel (ApprovalStage → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk procuratorStagesBinding.reading
    (fun
      | .upperProcuratorSubmission => [.request]
      | .correspondingCommitteeApproval => [.approve])


end CnLaw.Semantics.Constitution.LocalOrgans.Personnel
