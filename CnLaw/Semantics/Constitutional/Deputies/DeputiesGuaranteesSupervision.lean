import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeWork
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitutional.Deputies.Duties
import CnLaw.Semantics.Constitutional.Deputies.DeputiesFoundations
import CnLaw.Semantics.Constitutional.Deputies.DeputiesSessionWork
import CnLaw.Semantics.Constitutional.Deputies.DeputiesRecessActivities

/-!
# 《中华人民共和国全国人民代表大会和地方各级人民代表大会代表法》第四至六章：履职保障、监督与附则

版本：2025年3月11日第四次修正，2025年3月12日施行（全国目录编号 `cn_02_023`）。

## 已建模条款与核心反例/分歧证明导航
本模块覆盖第四至六章中全部尚未建模的 22 条（第42—60、63—65条；第38—41、61—62条由既有 `Deputies.Duties` 与 `PublicOffice.Assembly` 维护，本模块不重复登记）：
- **第42—45条**：代表活动经费预算单列与专款专用（第42条）、年度代表工作计划“委员长会议/主任会议通过 + 通报 + 公布”（第43条）、常委会/乡镇主席副主席联系机制（第44条）、地方条件保障与信息化网络平台（第45条）。
- **第46条（第1—2款）——反隐藏冲突证明（复核线索 `585d3bbcd547`）**：独立输出第1款知情权通报义务（不受第2款统筹条件影响），并就第2款主语“各级人民政府……”与“根据本级人民代表大会常务委员会的统筹安排”条件在乡镇级落空（依《宪法》第96条乡镇不设常委会）以 `CnLaw.Interpretation.Candidate` 严格证明文义读法与体系类推主席团候选读法的 `DisagreeOn` 分歧（明确不由此推出乡镇违反邀请义务或免除第1款通报）。
- **第47—50条**：按三款主体分立输出代表学习培训（第1款县以上常委会组织、第2款全体代表学习、第3款专对乡镇代表参训，第47条）、集体服务机构（第48条）、代表证制发（第49条）、专委会审议代表议案沟通通报（第50条）。
- **第51条（第1—3款）与第52条——`TimePeriod` 公历月期限全称证明与延期认定主体空白**：严格调用 `CnLaw.Kernel.TimePeriod`（`PeriodSpec.months 3` / `months 6`、`computePeriodEnd`）计算自交办之日起三个月/六个月答复期限，全称连接自判说与核准说两入口（含无效日、倒序、止日及次日），并明确该分歧限全国《代表法》文本（不推广至已有明确地方规定如北京市2026年修订条例第23、37条之情形）；同时覆盖第51条第3款分级报告与公开义务及第52条督促办理与重点督办机制。
- **第53—56条**：少数民族代表（第53条）与残疾/行动不便代表（第54条）照顾义务、**第55条完整16组三分量法律责任矩阵**（明确第3款按情节可选处分或治安处罚路径、第4款明示追刑须同时满足国家工作人员且构罪并限定与《刑法》第93、254条的跨法衔接边界）、代表典型事迹宣传（第56条）。
- **第57—60条**：政治责任与形象维护（第57条）、**第58条第2款“县级以上的地方各级常委会与乡镇主席团”记录公示义务遗漏全国人大常委会的层级不对称定理**、第59条三类禁令与第9条第3款及14组已建模跨条张力候选的真实函数联合相容定理（同时诚实界定第13.2↔59、15.1↔38两组未在本 PR 机证联合）、第60条区分机关可用渠道与代表自主选择的申辩权保障定理。
- **第63—65条**：代表资格终止报请与公告主体区分（第63条）、省级人大及其常委会实施办法制定权（第64条）、第65条通用“自公布之日起施行”规则与1992-04-03原法施行、2025-03-11主席令第四十五号公布/2025-03-12第四次修正施行的时间界分（第65条）。
-/

namespace CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.DeputiesGuaranteesSupervision

open CnLaw
open CnLaw.Organization
open CnLaw.TimePeriod
open CnLaw.Interpretation

/-! ## 通用层级类型 -/

/-- 第四至六章区分的三类人大层级。 -/
@[legal_model, legal_non_action] inductive GuaranteeLevel where
  | national
  | localCountyPlus
  | township
  deriving DecidableEq, Repr

@[legal_model] def guaranteeLevelLocalAndTownship : LegalModel (List GuaranteeLevel) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 58) "2"
       "代表应当以多种方式向原选区选民或者原选举单位报告履职情况。县级以上的地方各级人民代表大会常务委员会和乡、民族乡、镇的人民代表大会主席团应当记录代表履职情况，定期组织本级人民代表大会代表向原选区选民或者原选举单位报告履职情况，并公示代表基本信息和履职信息。"
     methods := [.literal]
     conclusion := "第58条第2款明列县级以上地方各级人大常委会与乡、民族乡、镇人大主席团两类地方层级主体。"
     scopeNote := "本句不含全国人民代表大会常务委员会。" },
   [.localCountyPlus, .township]⟩

@[legal_model] def guaranteeLevelLocalAndTownshipMapping :
    LegalModel.EnumerationMapping guaranteeLevelLocalAndTownship where
  entries := [
    ("县级以上的地方各级人民代表大会常务委员会", [.localCountyPlus]),
    ("乡、民族乡、镇的人民代表大会主席团", [.township])]

@[legal_model, legal_organization_use] def guaranteeLevelLocalAndTownshipRefs :
    OrganizationReferences guaranteeLevelLocalAndTownshipMapping :=
  ⟨fun
    | .localCountyPlus => some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localStandingCommitteeType)
    | _ => none⟩

@[legal_model] def guaranteeLevelNational : LegalModel (List GuaranteeLevel) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 43) "2"
       "年度代表工作计划由委员长会议或者主任会议通过，向本级人民代表大会代表通报，并向社会公布。"
     methods := [.literal]
     conclusion := "“委员长会议”对应全国人大常委会层级，“主任会议”对应县级以上地方人大常委会层级。"
     scopeNote := "仅在县级以上层级设立委员长会议或主任会议。" },
   [.national]⟩

@[legal_model] def guaranteeLevelNationalMapping :
    LegalModel.EnumerationMapping guaranteeLevelNational where
  entries := [("委员长会议", [.national])]

@[legal_model, legal_organization_use] def guaranteeLevelNationalRefs :
    OrganizationReferences guaranteeLevelNationalMapping :=
  ⟨fun
    | .national => some (.organizationType CnLaw.Semantics.Constitution.CommitteeWork.chairMeetingType)
    | _ => none⟩

@[legal_auxiliary "判断该层级是否设有本级人民代表大会常务委员会"]
def GuaranteeLevel.hasStandingCommittee : GuaranteeLevel → Bool
  | .national | .localCountyPlus => true
  | .township => false

/-! ## 第42—45条：经费保障、年度计划、联系机制与信息化平台 -/

/-- 第42条：代表活动经费须列入本级财政预算保障且专款专用。 -/
@[legal_model] def art42ActivityBudget : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 42) "1"
       "代表的活动经费，应当列入本级财政预算予以保障，专款专用。"
     methods := [.literal]
     conclusion := "代表活动经费必须同时满足列入本级财政预算保障与专款专用两项要件。"
     scopeNote := "挪作他用即使已入预算仍不合规。"
     externalFacts := ["经费是否列入本级财政预算、是否专款专用。"] },
   fun budgeted earmarked => budgeted.and earmarked⟩

theorem art42_budget_iff (b e : FactStatus) :
    art42ActivityBudget.expected b e = .established ↔ b = .established ∧ e = .established := by
  cases b <;> cases e <;> decide

/-- 第43条：县级以上常委会年度代表工作计划须由委员长会议（全国）或主任会议（地方）通过、通报本级代表并向社会公布。 -/
@[legal_model] structure Art43PlanFacts where
  level : GuaranteeLevel
  approvedByCouncilOfChairpersons : FactStatus
  approvedByDirectorsMeeting : FactStatus
  notifiedToDeputies : FactStatus
  publishedToPublic : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43AnnualWorkPlan : LegalModel (Art43PlanFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 43) "2"
       "年度代表工作计划由委员长会议或者主任会议通过，向本级人民代表大会代表通报，并向社会公布。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 43) "1"
          "县级以上的各级人民代表大会常务委员会制定年度代表工作计划，依法统筹组织和安排代表履职活动，增强代表履职活动的计划性、组织性和规范性。",
        .relatedProvision, "第1款限定制定主体为县级以上各级人大常委会。"⟩]
     conclusion := "全国层面须由委员长会议通过、县级以上地方层面须由主任会议通过，且均须向本级代表通报并向社会公布；乡镇无常委会不适用本条。"
     scopeNote := "公开与通报缺一不可。"
     externalFacts := ["人大层级、对应通过会议决议、向本级代表通报事实及向社会公布事实。"] },
   fun f =>
     let approved :=
       match f.level with
       | .national => f.approvedByCouncilOfChairpersons
       | .localCountyPlus => f.approvedByDirectorsMeeting
       | .township => .negated
     FactStatus.all [approved, f.notifiedToDeputies, f.publishedToPublic]⟩

theorem art43_plan_approval_split (f : Art43PlanFacts) :
    art43AnnualWorkPlan.expected f = .established ↔
      ((f.level = .national ∧ f.approvedByCouncilOfChairpersons = .established) ∨
       (f.level = .localCountyPlus ∧ f.approvedByDirectorsMeeting = .established)) ∧
      f.notifiedToDeputies = .established ∧ f.publishedToPublic = .established := by
  rcases f with ⟨l, c, d, n, p⟩
  cases l <;> cases c <;> cases d <;> cases n <;> cases p <;> decide

/-- 第44条：县级以上常委会建立联系机制、扩大立法监督参与；乡镇由主席、副主席在闭会期间负责联系本级代表。 -/
@[legal_model] def art44ContactMechanism :
    LegalModel (GuaranteeLevel → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 44) "1"
       "县级以上的各级人民代表大会常务委员会应当采取多种方式同本级人民代表大会代表保持联系，建立健全常务委员会组成人员、各专门委员会和常务委员会办事机构、工作机构联系代表的工作机制，扩大代表对立法、监督等各项工作的参与。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 44) "2"
          "乡、民族乡、镇的人民代表大会主席、副主席在本级人民代表大会闭会期间负责联系本级人民代表大会代表。",
        .relatedProvision, "第2款规定乡镇闭会期间由主席、副主席负责联系本级代表。"⟩]
     conclusion := "县级以上由常委会建立多主体联系机制并扩大参与；乡镇在闭会期间由主席、副主席负责联系代表。"
     scopeNote := "第2款适用于本级闭会期间；未在闭会期间时不触发第2款违约。"
     externalFacts := ["人大层级、常委会联系机制建设、是否处于乡镇闭会期间、乡镇主席/副主席履责情况。"] },
   fun level scMechanismBuilt inRecess townshipChairsLiaison =>
     if level.hasStandingCommittee then scMechanismBuilt
     else inRecess.not.or townshipChairsLiaison⟩

theorem art44_township_recess_duty (m l : FactStatus) :
    art44ContactMechanism.expected .township m .established l = l := by
  cases l <;> rfl

theorem art44_contact_mechanism_complete (level : GuaranteeLevel) (m r l : FactStatus) :
    art44ContactMechanism.expected level m r l =
      if level.hasStandingCommittee then m else r.not.or l := by
  cases level <;> rfl

/-- 第45条：县级以上地方常委会联系本行政区域内代表并提供必要条件（义务）；县级以上常委会可建代表履职网络平台（许可）。 -/
@[legal_model] def art45ConditionsAndPlatform :
    LegalModel (GuaranteeLevel → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 45) "1"
       "县级以上的地方各级人民代表大会常务委员会应当加强同本行政区域内的代表的联系，为代表依法履职提供必要的条件。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 45) "2"
          "县级以上的各级人民代表大会常务委员会可以运用现代信息技术，建立健全代表履职网络平台，为代表依法履职、加强履职学习培训等提供便利和服务。",
        .relatedProvision, "第2款授权县级以上各级常委会建立健全代表履职网络平台。"⟩]
     conclusion := "第一项核查第1款县级以上地方常委会提供必要条件的强制义务；第二项核查第2款县级以上常委会运用现代信息技术建设网络平台的授权资格。"
     scopeNote := "第2款为“可以”授权条款，未建平台不直接构成违法。"
     externalFacts := ["人大层级、地方常委会是否提供必要条件、是否建立履职网络平台。"] },
   fun level providedConditions builtPlatform =>
     let duty :=
       match level with
       | .localCountyPlus => providedConditions
       | .national | .township => .negated
     let platformPermitted := if level.hasStandingCommittee then builtPlatform.or .established else .negated
     (duty, platformPermitted)⟩

theorem art45_local_duty_vs_platform_auth (c p : FactStatus) :
    (art45ConditionsAndPlatform.expected .localCountyPlus c p).1 = c ∧
    (art45ConditionsAndPlatform.expected .national c p).2 = .established ∧
    (art45ConditionsAndPlatform.expected .township c p).2 = .negated := by
  cases c <;> cases p <;> decide

theorem art45_conditions_and_platform_complete (l : GuaranteeLevel) (c p : FactStatus) :
    art45ConditionsAndPlatform.expected l c p =
      match l with
      | .localCountyPlus => (c, .established)
      | .national => (.negated, .established)
      | .township => (.negated, .negated) := by
  cases l <;> cases c <;> cases p <;> decide

/-! ## 第46条：知情权通报与第2款乡镇人大常委会统筹前提落空（复核线索 `585d3bbcd547`） -/

/-- 第46条第2款核验事实：邀请主体所在行政层级、是否获得本级人大常委会统筹安排、是否获得乡镇人大主席团统筹安排。 -/
@[legal_model] structure Art46InvitationFacts where
  level : GuaranteeLevel
  notifiedWorkAndProvidedInfo : FactStatus
  scCoordinated : FactStatus
  townshipPresidiumCoordinated : FactStatus
  invitedDeputyAndHeardViews : FactStatus
  deriving DecidableEq, Repr

/-- 第46条第1款独立输出：知情权通报与信息资料提供义务，不附带第2款“本级人大常委会统筹安排”前提。
即便乡镇级在第2款文义读法下统筹前提落空，也绝不因此免除第1款向本级代表通报工作情况的义务。 -/
@[legal_model] def art46Para1Notification : LegalModel (Art46InvitationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 46) "1"
       "县级以上的各级人民代表大会常务委员会和各级人民政府及其所属各部门、监察委员会、人民法院、人民检察院，应当及时向本级人民代表大会代表通报工作情况，提供信息资料，保障代表的知情权。"
     methods := [.literal]
     conclusion := "各级人民政府（包括乡镇人民政府）均负有第1款及时通报工作情况、提供信息资料、保障代表知情权的独立义务，不受第2款常委会统筹前提影响。"
     scopeNote := "独立于第2款邀请条件输出，防止将第2款乡镇统筹空缺误推为免除第1款通报义务。"
     externalFacts := ["是否及时向本级代表通报工作情况并提供信息资料。"] },
   fun f => f.notifiedWorkAndProvidedInfo⟩

/-- 第46条第2款文义读法。
第46条第2款原文写“各级人民政府……根据本级人民代表大会常务委员会的统筹安排，邀请代表参与相关工作和活动”：
按《宪法》第96条，县级以上地方各级人大设立常务委员会，乡镇不设本级人大常委会（`level.hasStandingCommittee = false`），
导致乡镇人民政府在严格文义下无法满足第2款“根据本级常委会统筹安排”的前提。
注意：该项为 `.negated` 仅表示第2款字面统筹条件不成立，绝不推出乡镇人民政府违反邀请义务，亦不免除第1款通报义务。 -/
@[legal_model] def art46LiteralInvitation :
    LegalModel (Art46InvitationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 46) "2"
       "各级人民政府及其所属各部门、监察委员会、人民法院、人民检察院，根据本级人民代表大会常务委员会的统筹安排，邀请代表参与相关工作和活动，听取代表的意见和建议。"
     methods := [.literal]
     supporting := [
       ⟨art46Para1Notification.reading.source,
        .relatedProvision, "第1款同样使用“各级人民政府”并无常委会统筹前提，反衬第2款条件遗漏乡镇主席团，且第1款义务独立持续有效。"⟩]
     conclusion := "按第2款严格文义，统筹前提要求存在“本级人民代表大会常务委员会的统筹安排”；依《宪法》第96条乡镇不设常委会，故乡镇级该文义条件恒不成立。但这仅表明条文统筹前提落空，不能由此推出乡镇违反邀请义务或免除第1款通报义务。"
     scopeNote := "本模型忠实呈现第2款文义下的衔接空白（对应复核线索 `585d3bbcd547`，定性为待法学复核的解释空白；主席团替代读法仍属开放候选解释）。"
     externalFacts := ["机关层级、第1款通报事实、是否存在本级常委会统筹安排及实际邀请听取意见情况。"] },
   fun f =>
     if f.level.hasStandingCommittee then
       f.scCoordinated.and f.invitedDeputyAndHeardViews
     else .negated⟩

/-- 第46条第2款体系补足读法（类推第28、30、51、52、58条，由乡镇人大主席团承担统筹安排职责，仍属开放候选解释）。 -/
@[legal_model] def art46SystematicPresidiumInvitation :
    LegalModel (Art46InvitationFacts → FactStatus) :=
  ⟨{ source := art46LiteralInvitation.reading.source
     methods := [.systematic, .purposive]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 51) "1"
          "代表对各方面工作提出的建议、批评和意见，由本级人民代表大会常务委员会办事机构、工作机构或者乡、民族乡、镇的人民代表大会主席团交有关机关、组织研究办理。",
        .relatedProvision, "同法第28、30、51、52、58条均在县级以上常委会之外并列规定乡镇人大主席团。"⟩]
     conclusion := "按体系类推读法，乡镇级统筹安排可由乡、民族乡、镇人大主席团替代履行，从而使“各级人民政府”包含乡镇政府的文义得以落地。"
     scopeNote := "属于开放候选解释，须经立法解释、实施办法或法学复核确认，不冒充第46条第2款明文。"
     externalFacts := ["机关层级、本级常委会或乡镇主席团统筹安排及实际邀请情况。"] },
   fun f =>
     let coordinated :=
       if f.level.hasStandingCommittee then f.scCoordinated else f.townshipPresidiumCoordinated
     coordinated.and f.invitedDeputyAndHeardViews⟩

/-- 第46条第2款候选解释集合（文义读法 vs. 体系类推主席团读法）。 -/
@[legal_auxiliary "第46条第2款并列候选解释集合（对照已绑定的文义读法与体系类推读法两套法律模型，非原文明列范围）"]
def art46Candidates : List (Candidate Art46InvitationFacts) :=
   [ { id := "art46_literal_sc_only"
       provisionId := "cn_02_023#art46.2"
       methods := [.literal]
       basis := { kind := .statutoryText
                  sourceTitle := "中华人民共和国全国人民代表大会和地方各级人民代表大会代表法（2025年修正）第46条第2款"
                  effectiveDate := some 20250312
                  scopeNote := "严格依条文“本级人民代表大会常务委员会的统筹安排”字面适用。" }
       status := .admissibleOpen
       applies := fun _ => True
       holds := fun f => art46LiteralInvitation.expected f = .established },
     { id := "art46_systematic_presidium_substitute"
       provisionId := "cn_02_023#art46.2"
       methods := [.systematic, .purposive]
       basis := { kind := .doctrinalOpinion
                  sourceTitle := "体系类推《代表法》第28、30、51、52、58条乡镇主席团统筹机制"
                  effectiveDate := some 20250312
                  scopeNote := "以乡镇人大主席团填补第46条第2款乡镇统筹主体空缺（候选解释）。" }
       status := .admissibleOpen
       applies := fun _ => True
       holds := fun f => art46SystematicPresidiumInvitation.expected f = .established } ]

/-- 第46条第1—2款核心边界与反例定理（复核线索 `585d3bbcd547`）：
1. 第1款通报义务对全部层级（含乡镇）独立成立，不受第2款统筹前提落空影响；
2. 在文义读法下，对乡镇人民政府而言，第2款统筹邀请前提恒为否定（但不据此推定乡镇违反邀请义务）；
3. 在乡镇主席团已统筹安排且乡政府已邀请代表的情形下，文义读法与体系类推读法严格分歧（`DisagreeOn`）。 -/
theorem art46_township_vacuum_and_divergence (n sc pr inv : FactStatus) :
    art46Para1Notification.expected ⟨.township, n, sc, pr, inv⟩ = n ∧
    art46LiteralInvitation.expected ⟨.township, n, sc, pr, inv⟩ = .negated ∧
    DisagreeOn (fun f => f.level = .township)
      (fun f => art46LiteralInvitation.expected f = .established)
      (fun f => art46SystematicPresidiumInvitation.expected f = .established) := by
  refine ⟨rfl, rfl, ?_⟩
  refine ⟨⟨.township, .established, .negated, .established, .established⟩, rfl, ?_⟩
  right
  constructor <;> decide

/-! ## 第47—50条：学习培训、服务机构、代表证与议案沟通 -/

/-- 第47条：按三款主体分立核验事实（第1款县以上常委会组织、第2款全体代表学习、第3款乡镇代表参加上级常委会与乡镇主席团组织的履职学习培训）。 -/
@[legal_model] structure Art47TrainingFacts where
  level : GuaranteeLevel
  sameLevelScOrganized : FactStatus
  upperScAndPresidiumOrganized : FactStatus
  deputyStudiedConstitutionAndLaw : FactStatus
  deputyAttendedTraining : FactStatus
  deriving DecidableEq, Repr

/-- 第47条按主体分立输出：
- `organizerDutyOk`：县级以上核第1款本级常委会组织义务；乡镇核第3款前提之上级常委会与乡镇主席团组织事实；
- `deputyStudyDutyOk`：核第2款全体代表学习义务；
- `townshipTrainingAttendance`：仅对乡镇代表返回 `some deputyAttendedTraining`（应参加而未参加为 `some .negated`）；对县级以上代表返回 `none`（不单据第3款要求县代表必须参训）。 -/
@[legal_model] structure Art47TrainingOutcome where
  organizerDutyOk : FactStatus
  deputyStudyDutyOk : FactStatus
  townshipTrainingAttendance : Option FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47TrainingCompliance : LegalModel (Art47TrainingFacts → Art47TrainingOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 47) "3"
       "乡、民族乡、镇的人民代表大会代表应当参加上级人民代表大会常务委员会和乡、民族乡、镇的人民代表大会主席团组织的代表履职学习培训。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 47) "1"
          "县级以上的各级人民代表大会常务委员会应当有计划地组织代表参加履职学习培训和交流，提高代表履职能力。",
        .relatedProvision, "第1款规定县级以上常委会的培训组织义务。"⟩,
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 47) "2"
          "代表应当学习贯彻中国共产党的理论和路线、方针、政策，熟悉宪法和人民代表大会制度，掌握履职所需的法律知识和其他专业知识。",
        .relatedProvision, "第2款规定全体代表的学习义务。"⟩]
     conclusion := "按三款主体分别输出：组织义务（县以上本级常委会 vs. 乡镇上级常委会和主席团）、全体代表学习义务、以及第3款专对乡镇代表的参训义务；县级以上代表不因未参训而单据第47条第3款被判违约，乡镇代表应参加而未参加仍判否定。"
     scopeNote := "三款主体与义务分立输出，不将第3款乡镇代表参训义务强加于县级以上代表。"
     externalFacts := ["代表层级、培训组织情况、代表学习情况与乡镇代表参训情况。"] },
   fun f =>
     { organizerDutyOk :=
         if f.level.hasStandingCommittee then f.sameLevelScOrganized else f.upperScAndPresidiumOrganized
       deputyStudyDutyOk := f.deputyStudiedConstitutionAndLaw
       townshipTrainingAttendance :=
         if f.level.hasStandingCommittee then none else some f.deputyAttendedTraining }⟩

theorem art47_township_dual_organizer_iff (f : Art47TrainingFacts) :
    let out := art47TrainingCompliance.expected { f with level := .township }
    out.organizerDutyOk = f.upperScAndPresidiumOrganized ∧
    out.deputyStudyDutyOk = f.deputyStudiedConstitutionAndLaw ∧
    out.townshipTrainingAttendance = some f.deputyAttendedTraining := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第47条按主体分立完整定理及县乡对照：
1. 县级常委会已组织且县代表已完成学习，即使 `deputyAttendedTraining = .negated`，前两项均为 `.established`，第3款专项为 `none`（不判否）；
2. 乡镇代表应参加而未参加时，`townshipTrainingAttendance = some .negated`；
3. 全称锁定全部三个输出分量。 -/
theorem art47_training_compliance_complete_iff (f : Art47TrainingFacts) :
    (art47TrainingCompliance.expected f).organizerDutyOk =
      (if f.level.hasStandingCommittee then f.sameLevelScOrganized else f.upperScAndPresidiumOrganized) ∧
    (art47TrainingCompliance.expected f).deputyStudyDutyOk = f.deputyStudiedConstitutionAndLaw ∧
    (art47TrainingCompliance.expected f).townshipTrainingAttendance =
      (if f.level.hasStandingCommittee then none else some f.deputyAttendedTraining) ∧
    art47TrainingCompliance.expected ⟨.localCountyPlus, .established, .negated, .established, .negated⟩ =
      ⟨.established, .established, none⟩ ∧
    art47TrainingCompliance.expected ⟨.township, .negated, .established, .established, .negated⟩ =
      ⟨.established, .established, some .negated⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 第48条：县级以上人大常委会办事机构和工作机构作为代表执行代表职务的集体服务机构提供服务保障。 -/
@[legal_model] def art48CollectiveServiceOrgan :
    LegalModel (GuaranteeLevel → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 48) "1"
       "县级以上的各级人民代表大会常务委员会的办事机构和工作机构是代表执行代表职务的集体服务机构，为代表执行代表职务提供服务保障。"
     methods := [.literal]
     conclusion := "县级以上常委会办事机构和工作机构负有集体服务保障职责；乡镇不设常委会，无此机构配置。"
     scopeNote := "仅核第48条集体服务机构定位与履职状态。"
     externalFacts := ["人大层级及办事/工作机构服务保障事实。"] },
   fun level providedService => if level.hasStandingCommittee then providedService else .negated⟩

theorem art48_county_plus_only (l : GuaranteeLevel) (p : FactStatus) :
    art48CollectiveServiceOrgan.expected l p = .established ↔ l ≠ .township ∧ p = .established := by
  cases l <;> cases p <;> decide

/-- 第49条：各级人民代表大会均应当为本级代表制发代表证。 -/
@[legal_model] def art49DeputyCertificate :
    LegalModel (GuaranteeLevel → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 49) "1"
       "为了便于代表执行代表职务，各级人民代表大会应当为本级人民代表大会代表制发代表证。"
     methods := [.literal]
     conclusion := "包括全国、县级以上地方及乡镇在内的全部层级人大均负有为本级代表制发代表证的义务。"
     scopeNote := "代表证为第29条第3款持证就地视察的法定凭证。"
     externalFacts := ["是否已由本级人大制发代表证。"] },
   fun _ issued => issued⟩

theorem art49_all_levels_must_issue (l : GuaranteeLevel) (i : FactStatus) :
    art49DeputyCertificate.expected l i = .established ↔ i = .established := by
  cases l <;> cases i <;> decide

/-- 第50条：县级以上人大专门委员会审议主席团交付的代表议案时，须联系沟通、充分听取意见并及时通报情况。 -/
@[legal_model] structure Art50BillDeliberationFacts where
  level : GuaranteeLevel
  referredByPresidium : FactStatus
  communicatedWithDeputy : FactStatus
  heardOpinionsFully : FactStatus
  notifiedProgressTimely : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50SpecialCommitteeCommunication :
    LegalModel (Art50BillDeliberationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 50) "1"
       "县级以上的各级人民代表大会专门委员会审议本级人民代表大会主席团交付的代表议案，应当与代表联系沟通，充分听取意见，并及时通报情况。"
     methods := [.literal]
     conclusion := "县级以上专委会受理主席团交付的代表议案时，须同时做到联系沟通、充分听取意见与及时通报情况三项程序义务。"
     scopeNote := "乡镇人大不设专门委员会，不适用本条。"
     externalFacts := ["人大层级、主席团交付事实、沟通听取意见与通报事实。"] },
   fun f =>
     if f.level.hasStandingCommittee then
       f.referredByPresidium.not.or
         (FactStatus.all [f.communicatedWithDeputy, f.heardOpinionsFully, f.notifiedProgressTimely])
     else .negated⟩

theorem art50_referred_requires_three_steps (l : GuaranteeLevel) (hl : l ≠ .township)
    (c h t : FactStatus) :
    art50SpecialCommitteeCommunication.expected ⟨l, .established, c, h, t⟩ = .established ↔
      c = .established ∧ h = .established ∧ t = .established := by
  cases l with
  | township => contradiction
  | _ => cases c <;> cases h <;> cases t <;> decide

theorem art50_special_committee_complete_iff (f : Art50BillDeliberationFacts) :
    art50SpecialCommitteeCommunication.expected f = .established ↔
      f.level ≠ .township ∧
      (f.referredByPresidium = .negated ∨
       (f.communicatedWithDeputy = .established ∧
        f.heardOpinionsFully = .established ∧
        f.notifiedProgressTimely = .established)) := by
  rcases f with ⟨l, r, c, h, t⟩
  cases l <;> cases r <;> cases c <;> cases h <;> cases t <;> decide

/-! ## 第51条与第52条：三个月/六个月精确公历月期限、延期主体空白与重点督办 -/

/-- 第51条第2款建议答复期限核验输入（严格使用 `CnLaw.Kernel.TimePeriod.Ymd` 公历日期）。 -/
@[legal_model] structure Art51DeadlineQuery where
  handoverDate : Ymd
  replyDate : Ymd
  wideScopeAndDifficult : Bool
  referringOrganApprovedExtension : Bool
  deriving DecidableEq, Repr

/-- 第51条第2款按交办之日起精确公历三个月（一般）或六个月（涉及面广、处理难度大）计算截止日，
严格调用 `CnLaw.Kernel.TimePeriod.computePeriodEnd`，杜绝固定天数近似。 -/
@[legal_model] def art51ReplyDeadline : LegalModel (Ymd → Bool → TimeOutcome Ymd) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 51) "2"
       "有关机关、组织应当认真研究办理代表建议、批评和意见，与代表联系沟通，充分听取意见，并自交办之日起三个月内答复。涉及面广、处理难度大的建议、批评和意见，应当自交办之日起六个月内答复。"
     methods := [.literal]
     conclusion := "一般代表建议答复期限为自交办之日起三个公历月；涉及面广、处理难度大的为自交办之日起六个公历月，月底无对应日自动截齐至目标月最后一日。"
     scopeNote := "仅计算法定公历月止日，不作90日或180日固定天数折算，亦不推定节假日顺延。"
     assumptions := ["按民法典及通用公历月对应日规则（起算日不计入、无对应日取月末日）。"]
     externalFacts := ["交办日期与该建议是否属于涉及面广、处理难度大情形。"] },
   fun handover isComplex =>
     computePeriodEnd handover (if isComplex then .months 6 else .months 3)
       .excludeStartDay .noRollover (fun _ => .unknown)⟩

/-- 第51条第2款读法一（承办机关自判读法）：只要实质符合“涉及面广、处理难度大”，无需交办机关另行核准即可适用六个月期限。 -/
@[legal_model] def art51TimelySelfDetermined : LegalModel (Art51DeadlineQuery → TimeOutcome Bool) :=
  ⟨{ source := art51ReplyDeadline.reading.source
     methods := [.literal]
     conclusion := "条文未规定六个月延期须经交办机关批准；按字面自判读法，实质符合涉及面广、处理难度大即适用六个月期限。"
     scopeNote := "答复日早于交办日或日期无效时返回未决错误。"
     externalFacts := ["交办日、实际答复日、是否涉及面广且处理难度大。"] },
   fun q =>
     if !q.handoverDate.valid || !q.replyDate.valid then .unknown .invalidDate
     else if q.replyDate.lt q.handoverDate then .unknown .chronologyViolation
     else
       match art51ReplyDeadline.expected q.handoverDate q.wideScopeAndDifficult with
       | .unknown r => .unknown r
       | .determined due => .determined (q.replyDate.le due)⟩

/-- 第51条第2款读法二（交办机关核准读法）：须经交办机关（常委会办事/工作机构或乡镇主席团）核准延期，方得由三个月延至六个月。 -/
@[legal_model] def art51TimelyApprovalRequired : LegalModel (Art51DeadlineQuery → TimeOutcome Bool) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 51) "1"
       "代表对各方面工作提出的建议、批评和意见，由本级人民代表大会常务委员会办事机构、工作机构或者乡、民族乡、镇的人民代表大会主席团交有关机关、组织研究办理。"
     methods := [.systematic, .purposive]
     supporting := [
       ⟨art51ReplyDeadline.reading.source, .relatedProvision, "第2款规定三个月与六个月两档答复期限但未指定延期认定主体。"⟩]
     conclusion := "按体系防拖延读法，承办机关不得单方将三个月延长至六个月，须经第1款交办机关核准后方可适用六个月期限。"
     scopeNote := "属于体系候选解释，与自判读法在“第3至第6个月且未经交办机关核准”区间严格分歧。注意：该分歧严格限于全国《代表法》文本本身，不宜推广到已有明确地方性法规规定的情形（例如北京市代表建议办理条例2026年修订文本第23、37条已明定须经交办机关同意），具体地方适用须另核并交法学复核。"
     externalFacts := ["交办日、实际答复日、是否涉及面广处理难度大及是否获交办机关核准。"] },
   fun q =>
     if !q.handoverDate.valid || !q.replyDate.valid then .unknown .invalidDate
     else if q.replyDate.lt q.handoverDate then .unknown .chronologyViolation
     else
       let useSix := q.wideScopeAndDifficult && q.referringOrganApprovedExtension
       match art51ReplyDeadline.expected q.handoverDate useSix with
       | .unknown r => .unknown r
       | .determined due => .determined (q.replyDate.le due)⟩

/-- 第51条第3款办理情况报告与公开义务核验。 -/
@[legal_model] structure Art51ReportFacts where
  level : GuaranteeLevel
  reportedToScAndPrintedNextSession : FactStatus
  reportedToTownshipCongress : FactStatus
  madePublic : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51ReportingAndDisclosure : LegalModel (Art51ReportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 51) "3"
       "代表建议、批评和意见的办理情况，由常务委员会办事机构、工作机构或者有关机关、组织向本级人民代表大会常务委员会报告，并印发下一次人民代表大会会议；或者由乡、民族乡、镇的人民代表大会主席团或者有关机关、组织向乡、民族乡、镇的人民代表大会报告。代表建议、批评和意见办理情况的报告，应当予以公开。"
     methods := [.literal]
     conclusion := "县级以上须向本级常委会报告并印发下一次人大会议，乡镇须向乡镇人大报告；且全部层级办理情况报告均必须向社会公开。"
     scopeNote := "公开义务对全部层级均为强制要件。"
     externalFacts := ["人大层级、法定报告与印发完成事实、报告是否公开。"] },
   fun f =>
     let reportOk :=
       if f.level.hasStandingCommittee then f.reportedToScAndPrintedNextSession
       else f.reportedToTownshipCongress
     reportOk.and f.madePublic⟩

/-- 公历月月末截齐定理：2025-11-30 交办的三个月止日为 2026-02-28，闰年 2023-11-30 为 2024-02-29，
2025-08-31 交办的六个月止日为 2026-02-28（非固定天数折算结果）。 -/
theorem art51_calendar_month_clamping :
    art51ReplyDeadline.expected ⟨2025, 11, 30⟩ false = .determined ⟨2026, 2, 28⟩ ∧
    art51ReplyDeadline.expected ⟨2023, 11, 30⟩ false = .determined ⟨2024, 2, 29⟩ ∧
    art51ReplyDeadline.expected ⟨2025, 8, 31⟩ true = .determined ⟨2026, 2, 28⟩ := by
  decide

/-- 第51条第2款双读法全称完整定理：
将自判读法与交办机关核准读法两个入口全称连接至独立的三／六公历月 `computePeriodEnd` 判据，
覆盖任意无效日期、任意倒序日期（答复日早于交办日）、以及任意有效非倒序日期下两种复杂性与核准组合，
彻底封死把核准分支恒改为三个月等错误实现。 -/
theorem art51_both_readings_complete (q : Art51DeadlineQuery) :
    ((q.handoverDate.valid = false ∨ q.replyDate.valid = false) →
      art51TimelySelfDetermined.expected q = .unknown .invalidDate ∧
      art51TimelyApprovalRequired.expected q = .unknown .invalidDate) ∧
    (q.handoverDate.valid = true → q.replyDate.valid = true → q.replyDate.lt q.handoverDate = true →
      art51TimelySelfDetermined.expected q = .unknown .chronologyViolation ∧
      art51TimelyApprovalRequired.expected q = .unknown .chronologyViolation) ∧
    (q.handoverDate.valid = true → q.replyDate.valid = true → q.replyDate.lt q.handoverDate = false →
      art51TimelySelfDetermined.expected q =
        (match computePeriodEnd q.handoverDate
            (if q.wideScopeAndDifficult then .months 6 else .months 3)
            .excludeStartDay .noRollover (fun _ => .unknown) with
         | .unknown r => .unknown r
         | .determined due => .determined (q.replyDate.le due)) ∧
      art51TimelyApprovalRequired.expected q =
        (match computePeriodEnd q.handoverDate
            (if q.wideScopeAndDifficult && q.referringOrganApprovedExtension then .months 6 else .months 3)
            .excludeStartDay .noRollover (fun _ => .unknown) with
         | .unknown r => .unknown r
         | .determined due => .determined (q.replyDate.le due))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (hh | hr)
    · simp [art51TimelySelfDetermined, art51TimelyApprovalRequired, hh]
    · simp [art51TimelySelfDetermined, art51TimelyApprovalRequired, hr]
  · intro hh hr hlt
    simp [art51TimelySelfDetermined, art51TimelyApprovalRequired, hh, hr, hlt]
  · intro hh hr hle
    simp [art51TimelySelfDetermined, art51TimelyApprovalRequired, art51ReplyDeadline, hh, hr, hle]

/-- 第51条第2款核准说与自判说关键止日、次日、无效日及倒序对照定理：
2025-03-15交办复杂建议，获准时两说均在2025-09-15按期、2025-09-16逾期；未获准时2025-09-15仅自判说按期、核准说逾期；
一般建议2025-06-15按期、2025-06-16逾期；无效日期与答复早于交办均返回未决错误。 -/
theorem art51_approval_and_deadline_boundaries :
    art51TimelyApprovalRequired.expected ⟨⟨2025, 3, 15⟩, ⟨2025, 9, 15⟩, true, true⟩ = .determined true ∧
    art51TimelyApprovalRequired.expected ⟨⟨2025, 3, 15⟩, ⟨2025, 9, 16⟩, true, true⟩ = .determined false ∧
    art51TimelySelfDetermined.expected ⟨⟨2025, 3, 15⟩, ⟨2025, 9, 15⟩, true, false⟩ = .determined true ∧
    art51TimelyApprovalRequired.expected ⟨⟨2025, 3, 15⟩, ⟨2025, 9, 15⟩, true, false⟩ = .determined false ∧
    art51TimelyApprovalRequired.expected ⟨⟨2025, 3, 15⟩, ⟨2025, 6, 15⟩, false, true⟩ = .determined true ∧
    art51TimelyApprovalRequired.expected ⟨⟨2025, 3, 15⟩, ⟨2025, 6, 16⟩, false, true⟩ = .determined false ∧
    art51TimelyApprovalRequired.expected ⟨⟨2025, 2, 30⟩, ⟨2025, 6, 15⟩, false, false⟩ = .unknown .invalidDate ∧
    art51TimelyApprovalRequired.expected ⟨⟨2025, 3, 15⟩, ⟨2025, 3, 14⟩, true, true⟩ = .unknown .chronologyViolation := by
  decide

/-- 第51条第2款延期主体解释分歧定理（限全国《代表法》文本本身）：当建议“涉及面广、处理难度大”但未经交办机关核准，于交办后第4个月答复时，
承办机关自判读法认定按期，交办机关核准读法认定逾期，两读法严格分歧（`DisagreeOn`）。 -/
theorem art51_extension_authority_divergence :
    DisagreeOn
      (fun q => q.handoverDate.valid = true ∧ q.replyDate.valid = true ∧ q.replyDate.lt q.handoverDate = false)
      (fun q => art51TimelySelfDetermined.expected q = .determined true)
      (fun q => art51TimelyApprovalRequired.expected q = .determined true) := by
  refine ⟨⟨⟨2025, 3, 15⟩, ⟨2025, 7, 15⟩, true, false⟩, ?_, ?_⟩
  · decide
  · left
    constructor <;> decide

theorem art51_disclosure_mandatory (f : Art51ReportFacts) :
    art51ReportingAndDisclosure.expected { f with madePublic := .negated } = .negated := by
  rcases f with ⟨l, s, t, _⟩
  cases l <;> cases s <;> cases t <;> simp [art51ReportingAndDisclosure, GuaranteeLevel.hasStandingCommittee, FactStatus.and]

theorem art51_reporting_and_disclosure_complete_iff (f : Art51ReportFacts) :
    art51ReportingAndDisclosure.expected f = .established ↔
      (if f.level.hasStandingCommittee then f.reportedToScAndPrintedNextSession
       else f.reportedToTownshipCongress) = .established ∧
      f.madePublic = .established := by
  rcases f with ⟨l, s, t, p⟩
  cases l <;> cases s <;> cases t <;> cases p <;> decide

/-- 第52条：督促办理义务（全部层级）与重点督办确定权限（全国由委员长会议、地方由主任会议）。 -/
@[legal_model] def art52SupervisionAndKeySuggestions :
    LegalModel (GuaranteeLevel → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 52) "2"
       "委员长会议或者主任会议可以围绕经济社会发展和关系人民群众切身利益、社会普遍关注的问题，确定重点督促办理的代表建议、批评和意见。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 52) "1"
          "县级以上的各级人民代表大会有关专门委员会和常务委员会办事机构、工作机构，乡、民族乡、镇的人民代表大会主席团，应当加强对代表建议、批评和意见的督促办理。",
        .relatedProvision, "第1款规定各级对应机关的督促办理义务。"⟩]
     conclusion := "第一项核查督促办理义务；第二项核查确定重点督办建议的权限归属（全国归委员长会议，县级以上地方归主任会议，乡镇不设该机构）。"
     scopeNote := "第2款为“可以”授权条款，此处判断授权机关是否匹配。"
     externalFacts := ["人大层级、督促办理履行事实、委员长会议或主任会议决定事实。"] },
   fun level supervised councilDecided directorsDecided =>
     let keyDesignated :=
       match level with
       | .national => councilDecided
       | .localCountyPlus => directorsDecided
       | .township => .negated
     (supervised, keyDesignated)⟩

theorem art52_key_designation_split (l : GuaranteeLevel) (s c d : FactStatus) :
    (art52SupervisionAndKeySuggestions.expected l s c d).1 = s ∧
    ((art52SupervisionAndKeySuggestions.expected l s c d).2 = .established ↔
      (l = .national ∧ c = .established) ∨ (l = .localCountyPlus ∧ d = .established)) := by
  refine ⟨rfl, ?_⟩
  cases l <;> cases c <;> cases d <;> simp [art52SupervisionAndKeySuggestions]

/-! ## 第53—56条：特殊保障照顾、三档法律责任不对称与典型宣传 -/

/-- 第53条：少数民族代表履职时的语言文字、生活习惯必要帮助和照顾义务。 -/
@[legal_model] def art53EthnicMinorityCare :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 53) "1"
       "少数民族代表执行代表职务时，有关部门应当在语言文字、生活习惯等方面给予必要的帮助和照顾。"
     methods := [.literal]
     conclusion := "当少数民族代表执行代表职务时，有关部门负有在语言文字、生活习惯等方面给予必要帮助和照顾的强制义务。"
     scopeNote := "非少数民族代表或非执行代表职务时不触发本条特别义务。"
     externalFacts := ["是否为少数民族代表、是否正在执行代表职务、有关部门是否提供必要帮助照顾。"] },
   fun isMinorityDeputy performingDuty careProvided =>
     (isMinorityDeputy.and performingDuty).not.or careProvided⟩

theorem art53_care_required_iff (c : FactStatus) :
    art53EthnicMinorityCare.expected .established .established c = c := by
  cases c <;> rfl

theorem art53_ethnic_minority_care_complete_iff (m d c : FactStatus) :
    art53EthnicMinorityCare.expected m d c = .established ↔
      m = .negated ∨ d = .negated ∨ c = .established := by
  cases m <;> cases d <;> cases c <;> decide

/-- 第54条：身体残疾或其他行动不便代表履职时的必要帮助和照顾义务。 -/
@[legal_model] def art54DisabilityCare :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 54) "1"
       "身体残疾或者其他行动不便的代表执行代表职务时，有关部门应当根据需要给予必要的帮助和照顾。"
     methods := [.literal]
     conclusion := "身体残疾或其他行动不便的代表履职且确有需要时，有关部门应当给予必要帮助和照顾。"
     scopeNote := "以存在履职实际需要为触发要件。"
     externalFacts := ["是否残疾或行动不便、是否执行代表职务、是否存在实际需要、是否给予必要帮助照顾。"] },
   fun mobilityImpaired performingDuty needed careProvided =>
     (FactStatus.all [mobilityImpaired, performingDuty, needed]).not.or careProvided⟩

theorem art54_care_when_needed (c : FactStatus) :
    art54DisabilityCare.expected .established .established .established c = c := by
  cases c <;> rfl

theorem art54_disability_care_complete_iff (m d n c : FactStatus) :
    art54DisabilityCare.expected m d n c = .established ↔
      m = .negated ∨ d = .negated ∨ n = .negated ∨ c = .established := by
  cases m <;> cases d <;> cases n <;> cases c <;> decide

/-- 第55条第2—4款违法行为类别。 -/
@[legal_model, legal_non_action] inductive Art55ViolationKind where
  | refuseObligatedAssistance
  | obstructLawfulDuty
  | obstructByViolenceOrThreat
  | retaliateAgainstLawfulDuty
  deriving DecidableEq, Repr

@[legal_model] def art55RefuseList : LegalModel (List Art55ViolationKind) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 55) "2"
       "有义务协助代表执行代表职务而拒绝履行义务的，有关单位应当予以批评教育，直至给予处分。"
     methods := [.literal]
     conclusion := "第2款针对负有协助义务而拒绝履行义务的行为。"
     scopeNote := "须以负有法定协助义务为前提。" },
   [.refuseObligatedAssistance]⟩

@[legal_model] def art55RefuseMapping : LegalModel.EnumerationMapping art55RefuseList where
  entries := [("有义务协助代表执行代表职务而拒绝履行义务", [.refuseObligatedAssistance])]

@[legal_model] def art55ObstructList : LegalModel (List Art55ViolationKind) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 55) "3"
       "阻碍代表依法执行代表职务的，根据情节，由所在单位或者有关机关给予处分，或者适用《中华人民共和国治安管理处罚法》的有关规定给予处罚；以暴力、威胁方法阻碍代表依法执行代表职务的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "第3款区分一般阻碍与以暴力、威胁方法阻碍两档。"
     scopeNote := "暴力、威胁方法阻碍不限定行为人是否为国家工作人员。" },
   [.obstructLawfulDuty, .obstructByViolenceOrThreat]⟩

@[legal_model] def art55ObstructMapping : LegalModel.EnumerationMapping art55ObstructList where
  entries := [
    ("阻碍代表依法执行代表职务", [.obstructLawfulDuty]),
    ("以暴力、威胁方法阻碍代表依法执行代表职务", [.obstructByViolenceOrThreat])]

@[legal_model] def art55RetaliateList : LegalModel (List Art55ViolationKind) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 55) "4"
       "对代表依法执行代表职务进行打击报复的，由所在单位或者有关机关责令改正或者给予处分；国家工作人员进行打击报复构成犯罪的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "第4款针对对代表依法执行职务进行打击报复的行为，并仅就国家工作人员构成犯罪明示追刑。"
     scopeNote := "仅核《代表法》第55条第4款自身主体措辞（“国家工作人员”）；提示与《刑法》第93条、第254条报复陷害罪的跨法衔接边界——依《刑法》第93条，国有公司等单位中从事公务的人员属于国家工作人员但并非当然属于第254条的“国家机关工作人员”，不可仅凭本款身份直接推定满足刑法第254条构罪主体，另须依刑法核定对象与行为。" },
   [.retaliateAgainstLawfulDuty]⟩

@[legal_model] def art55RetaliateMapping : LegalModel.EnumerationMapping art55RetaliateList where
  entries := [("对代表依法执行代表职务进行打击报复", [.retaliateAgainstLawfulDuty])]

/-- 第55条责任判定事实。 -/
@[legal_model] structure Art55LiabilityFacts where
  kind : Art55ViolationKind
  isStateFunctionary : Bool
  constitutesCrime : Bool
  deriving DecidableEq, Repr

/-- 第55条法定责任后果结构。
注意：各布尔分量刻画的是“本条明示可适用/可走的法定责任路径”，而非当然同时叠加科处。
特别是第 3 款“根据情节，由所在单位或者有关机关给予处分，或者适用《中华人民共和国治安管理处罚法》的有关规定给予处罚”，
`criticismOrRectificationOrDiscipline = true` 与 `publicSecurityPenaltyRoute = true` 共同为真仅表示
这两条路径均属第 3 款按情节可选的法定处分/处罚路径，不可解读为对同一行为必然同时科处两项制裁。 -/
@[legal_model] structure Art55LiabilityOutcome where
  /-- 第 2 款批评教育/处分、第 3 款按情节可走的处分路径、第 4 款责令改正/处分路径是否属本款明示路径。 -/
  criticismOrRectificationOrDiscipline : Bool
  /-- 第 3 款按情节可走的治安管理处罚路径是否属本款明示路径（与处分路径系“或者”择一/按情节适用关系，非必然同时科处）。 -/
  publicSecurityPenaltyRoute : Bool
  /-- 本条自身是否明示触发“依照刑法有关规定追究刑事责任”（第 3 款不限主体、第 4 款限国家工作人员且构成犯罪）。 -/
  expressCriminalClauseTriggered : Bool
  deriving DecidableEq, Repr

/-- 第55条第1—4款三档法律责任模型：精确区分行政/处分救济、治安管理处罚与条文明示刑事责任条款触发条件。
第 3 款前两分量同时为真表示“根据情节”可分别走处分路径或者治安管理处罚路径，不可将两个 `true` 误读为同时科处；
第 4 款前段责令改正或处分不要求构罪，后段明示追刑须同时满足“国家工作人员”与“构成犯罪”两项要件。 -/
@[legal_model] def art55LiabilityMatrix :
    LegalModel (Art55LiabilityFacts → Art55LiabilityOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 55) "3"
       "阻碍代表依法执行代表职务的，根据情节，由所在单位或者有关机关给予处分，或者适用《中华人民共和国治安管理处罚法》的有关规定给予处罚；以暴力、威胁方法阻碍代表依法执行代表职务的，依照刑法有关规定追究刑事责任。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 55) "1"
          "一切组织和个人都必须尊重代表的权利，支持代表执行代表职务。",
        .relatedProvision, "第1款确立一切组织和个人尊重支持代表的普遍义务。"⟩,
       ⟨art55RefuseList.reading.source, .relatedProvision, "第2款规定拒绝协助的批评教育至处分。"⟩,
       ⟨art55RetaliateList.reading.source, .relatedProvision, "第4款规定打击报复的责令改正、处分及国家工作人员刑事责任。"⟩]
     conclusion := "第3款前两路为按情节可走的处分或者治安管理处罚路径（两个true表示法定可选路径而非必然同时科处），暴力或威胁阻碍构成犯罪时对任何行为人均触发第3款明示刑责条款；第4款打击报复前段责令改正或处分不以构罪为前提，后段明示刑责条款须同时具备“国家工作人员”与“构成犯罪”两项要件（跨法衔接提示：不能仅凭本款“国家工作人员”身份推出满足《刑法》第254条“国家机关工作人员”特殊主体要件，须结合《刑法》第93条及具体对象、行为另核），非国家工作人员实施打击报复若构成其他犯罪须另依刑法普通罪名追责。"
     scopeNote := "仅忠实刻画第55条自身明示的可走责任路径：第3款两项true系“根据情节，……或者……”之可选路径，不等于同时科处；亦不否定非国家工作人员打击报复构成其他普通犯罪时直接适用刑法。"
     externalFacts := ["行为类别、行为人是否为国家工作人员、行为是否构成犯罪。"] },
   fun f =>
     match f.kind with
     | .refuseObligatedAssistance => ⟨true, false, false⟩
     | .obstructLawfulDuty => ⟨true, true, false⟩
     | .obstructByViolenceOrThreat => ⟨true, true, f.constitutesCrime⟩
     | .retaliateAgainstLawfulDuty => ⟨true, false, f.isStateFunctionary && f.constitutesCrime⟩⟩

/-- 第55条第3款与第4款刑责主体不对称定理：对非国家工作人员且构成犯罪的情形，暴力威胁阻碍触发第3款明示刑责条款，
而打击报复不触发第4款明示刑责条款（仅国家工作人员且构成犯罪时触发第4款刑责条款）。 -/
theorem art55_criminal_subject_asymmetry :
    (art55LiabilityMatrix.expected ⟨.obstructByViolenceOrThreat, false, true⟩).expressCriminalClauseTriggered = true ∧
    (art55LiabilityMatrix.expected ⟨.retaliateAgainstLawfulDuty, false, true⟩).expressCriminalClauseTriggered = false ∧
    (art55LiabilityMatrix.expected ⟨.retaliateAgainstLawfulDuty, true, true⟩).expressCriminalClauseTriggered = true := by
  decide

/-- 第55条四种行为、两种主体与构罪与否完整三分量矩阵全称定理：
全称锁定全部 4×2×2 = 16 种输入组合下的完整三分量结果；第 3 款两个 `true` 仅表示按情节可走的处分或治安处罚路径（非同时科处）；
同时严格证出第 4 款打击报复的明示追刑须同时满足 `isStateFunctionary = true` 且 `constitutesCrime = true`——
仅保留主体（国家工作人员但尚不构罪）或仅保留构罪（非国家工作人员但构罪）均被拒绝（三分量均为 `(true, false, false)`）。 -/
theorem art55_liability_matrix_complete (f : Art55LiabilityFacts) :
    art55LiabilityMatrix.expected f =
      (match f.kind with
       | .refuseObligatedAssistance => ⟨true, false, false⟩
       | .obstructLawfulDuty => ⟨true, true, false⟩
       | .obstructByViolenceOrThreat => ⟨true, true, f.constitutesCrime⟩
       | .retaliateAgainstLawfulDuty => ⟨true, false, f.isStateFunctionary && f.constitutesCrime⟩) ∧
    (art55LiabilityMatrix.expected f).criticismOrRectificationOrDiscipline = true ∧
    ((art55LiabilityMatrix.expected f).publicSecurityPenaltyRoute = true ↔
      f.kind = .obstructLawfulDuty ∨ f.kind = .obstructByViolenceOrThreat) ∧
    ((art55LiabilityMatrix.expected f).expressCriminalClauseTriggered = true ↔
      (f.kind = .obstructByViolenceOrThreat ∧ f.constitutesCrime = true) ∨
      (f.kind = .retaliateAgainstLawfulDuty ∧ f.isStateFunctionary = true ∧ f.constitutesCrime = true)) := by
  rcases f with ⟨k, s, c⟩
  cases k <;> cases s <;> cases c <;> decide

/-- 第55条第4款双要件反事实复验定理：显性核验国家工作人员构罪、国家工作人员尚不构罪、非国家工作人员构罪及非国家工作人员不构罪四点完整三分量，
排斥仅保留主体或仅保留构罪的错误实现。 -/
theorem art55_retaliation_conjunction_counterfactuals :
    art55LiabilityMatrix.expected ⟨.retaliateAgainstLawfulDuty, true, true⟩ = ⟨true, false, true⟩ ∧
    art55LiabilityMatrix.expected ⟨.retaliateAgainstLawfulDuty, true, false⟩ = ⟨true, false, false⟩ ∧
    art55LiabilityMatrix.expected ⟨.retaliateAgainstLawfulDuty, false, true⟩ = ⟨true, false, false⟩ ∧
    art55LiabilityMatrix.expected ⟨.retaliateAgainstLawfulDuty, false, false⟩ = ⟨true, false, false⟩ ∧
    art55LiabilityMatrix.expected ⟨.obstructByViolenceOrThreat, false, true⟩ = ⟨true, true, true⟩ ∧
    art55LiabilityMatrix.expected ⟨.obstructByViolenceOrThreat, false, false⟩ = ⟨true, true, false⟩ := by
  decide

/-- 第56条：县级以上常委会与乡镇主席团宣传代表依法履职典型事迹义务。 -/
@[legal_model] def art56PublicityDuty :
    LegalModel (GuaranteeLevel → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 56) "1"
       "县级以上的各级人民代表大会常务委员会和乡、民族乡、镇的人民代表大会主席团应当通过多种方式宣传代表依法履职、发挥作用的典型事迹，展现代表践行全过程人民民主的生动实践。"
     methods := [.literal]
     conclusion := "县级以上由常委会、乡镇由主席团履行多方式宣传代表履职典型事迹的职责。"
     scopeNote := "仅核对应主体是否履行宣传职责。"
     externalFacts := ["人大层级、常委会或主席团宣传履职事迹情况。"] },
   fun level scPublicized presidiumPublicized =>
     if level.hasStandingCommittee then scPublicized else presidiumPublicized⟩

theorem art56_publicity_channel_split (sc pr : FactStatus) :
    art56PublicityDuty.expected .national sc pr = sc ∧
    art56PublicityDuty.expected .localCountyPlus sc pr = sc ∧
    art56PublicityDuty.expected .township sc pr = pr := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第57—60条：代表监督、第58条第2款层级不对称、第59条禁令与第60条申辩权 -/

/-- 第57条：代表政治立场、政治责任、思想作风、自觉接受监督与维护代表形象义务。 -/
@[legal_model] structure Art57IntegrityFacts where
  firmPoliticalStanceAndResponsibility : FactStatus
  strengthensWorkStyle : FactStatus
  acceptsSupervision : FactStatus
  upholdsDeputyImage : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art57PoliticalIntegrity : LegalModel (Art57IntegrityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 57) "1"
       "代表应当坚定政治立场，履行政治责任，加强思想作风建设，自觉接受监督，自觉维护代表形象。"
     methods := [.literal]
     conclusion := "第57条规定四项并列的代表自律与接受监督义务。"
     scopeNote := "四项要件全部核实成立方构成整体履行。"
     externalFacts := ["代表在政治立场、作风建设、接受监督与形象维护方面的实际表现。"] },
   fun f => FactStatus.all [f.firmPoliticalStanceAndResponsibility, f.strengthensWorkStyle,
     f.acceptsSupervision, f.upholdsDeputyImage]⟩

theorem art57_integrity_iff (f : Art57IntegrityFacts) :
    art57PoliticalIntegrity.expected f = .established ↔
      f.firmPoliticalStanceAndResponsibility = .established ∧
      f.strengthensWorkStyle = .established ∧
      f.acceptsSupervision = .established ∧
      f.upholdsDeputyImage = .established := by
  rcases f with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第58条第1—2款核验事实。 -/
@[legal_model] structure Art58SupervisionFacts where
  level : GuaranteeLevel
  heardPublicOpinionsAndAnsweredInquiries : FactStatus
  deputyReportedPerformance : FactStatus
  organRecordedOrganizedAndDisclosed : FactStatus
  deriving DecidableEq, Repr

/-- 第58条第1—2款模型：第一项核查全部层级代表听取群众意见、回答询问并报告履职的义务；
第二项核查第2款第二句“记录履职、定期组织报告并公示基本信息和履职信息”的机关法定覆盖范围——
原文严格限定“县级以上的地方各级人民代表大会常务委员会和乡、民族乡、镇的人民代表大会主席团”，未将全国人大常委会写入该句。 -/
@[legal_model] def art58SupervisionAndDisclosure :
    LegalModel (Art58SupervisionFacts → FactStatus × FactStatus) :=
  ⟨{ source := guaranteeLevelLocalAndTownship.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 58) "1"
          "代表应当采取多种方式经常听取人民群众对代表履职的意见，回答原选区选民或者原选举单位对代表工作和代表活动的询问，接受监督。",
        .relatedProvision, "第1款适用于全国及地方全部层级代表。"⟩]
     conclusion := "全体代表（含全国人大代表）均负有听取意见、回答询问和报告履职义务；但第2款第二句记录履职、定期组织报告与公示代表信息的法定主体明文仅列县级以上地方各级常委会和乡镇主席团，未覆盖全国人大常委会。"
     scopeNote := "此层级不对称可能属立法留白（如由各省级选举单位分别组织公示），不直接断言违法，交由法学复核评估。"
     externalFacts := ["人大层级、代表听取意见回答询问与报告履职事实、地方机关记录组织公示事实。"] },
   fun f =>
     let deputyDuty := f.heardPublicOpinionsAndAnsweredInquiries.and f.deputyReportedPerformance
     let organDisclosureDuty :=
       match f.level with
       | .national => .negated
       | .localCountyPlus | .township => f.organRecordedOrganizedAndDisclosed
     (deputyDuty, organDisclosureDuty)⟩

/-- 第58条第2款全国与地方公示义务不对称定理：即使全国人大代表完整履行报告义务，第58条第2款第二句对全国人大常委会不设强制公示归责，
而对县级以上地方与乡镇则严格要求对应机关记录、组织并公示。 -/
theorem art58_national_disclosure_asymmetry (o : FactStatus) :
    (art58SupervisionAndDisclosure.expected ⟨.national, .established, .established, o⟩) = (.established, .negated) ∧
    (art58SupervisionAndDisclosure.expected ⟨.localCountyPlus, .established, .established, o⟩) = (.established, o) ∧
    (art58SupervisionAndDisclosure.expected ⟨.township, .established, .established, o⟩) = (.established, o) := by
  exact ⟨rfl, rfl, rfl⟩

theorem art58_supervision_and_disclosure_complete (f : Art58SupervisionFacts) :
    art58SupervisionAndDisclosure.expected f =
      (f.heardPublicOpinionsAndAnsweredInquiries.and f.deputyReportedPerformance,
       match f.level with
       | .national => .negated
       | .localCountyPlus | .township => f.organRecordedOrganizedAndDisclosed) := by
  rcases f with ⟨l, h, r, o⟩
  cases l <;> rfl

/-- 第59条禁止行为与第9条第3款个人职业/优先履职联合核验事实。 -/
@[legal_model] structure Art59ConflictFacts where
  engagesInPersonalProfession : FactStatus
  prioritizesDeputyDutyWhenScheduled : FactStatus
  intervenesInEnforcementOrJudicialCase : FactStatus
  meddlesInBiddingOrEconomicActivity : FactStatus
  disguisedCommerceForPersonalGain : FactStatus
  deriving DecidableEq, Repr

/-- 第59条：正确处理个人职业活动与执行代表职务的关系，严格禁止利用代表职务干预具体执法司法案件、插手招投标等经济活动或变相从事商业活动牟取个人利益。 -/
@[legal_model] def art59ProhibitedAbuse : LegalModel (Art59ConflictFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 59) "1"
       "代表应当正确处理从事个人职业活动与执行代表职务的关系，不得利用执行代表职务干预具体执法、司法案件，插手招标投标等经济活动或者变相从事商业活动牟取个人利益。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 9) "3"
          "代表不脱离各自的生产和工作。代表出席本级人民代表大会会议，参加闭会期间统一组织的履职活动，应当安排好本人的生产和工作，优先执行代表职务。",
        .relatedProvision, "第9条第3款允许代表不脱离本职工作并要求会期/统一活动时优先履职，与第59条反滥用禁令相辅相成。"⟩]
     conclusion := "从事正常个人职业并在统一安排时优先履职，与遵守第59条三项绝对禁令完全相容；一旦触犯三项禁令中任一项即构成违法。"
     scopeNote := "单独调用本入口仅核优先履职与三类滥用禁令，不代核第9条第3款“安排好本人的生产和工作”要件；与第9条第3款真实函数联合相容性及未安排本职反事实对照见 `art9_and_art59_joint_compatibility_and_counterfactual`。"
     externalFacts := ["是否从事个人职业、是否优先履职及是否存在三类禁止滥用行为。"] },
   fun f =>
     FactStatus.all [
       f.prioritizesDeputyDutyWhenScheduled,
       f.intervenesInEnforcementOrJudicialCase.not,
       f.meddlesInBiddingOrEconomicActivity.not,
       f.disguisedCommerceForPersonalGain.not]⟩

/-- 第59条与第9条第3款联合相容及禁令触碰定理：正常兼业且优先履职、无三类滥用行为时合规；任一滥用行为即违规。 -/
theorem art59_compatible_with_personal_work_and_forbids_abuse (p : FactStatus) :
    art59ProhibitedAbuse.expected ⟨.established, .established, .negated, .negated, .negated⟩ = .established ∧
    art59ProhibitedAbuse.expected ⟨p, .established, .established, .negated, .negated⟩ = .negated ∧
    art59ProhibitedAbuse.expected ⟨p, .established, .negated, .established, .negated⟩ = .negated ∧
    art59ProhibitedAbuse.expected ⟨p, .established, .negated, .negated, .established⟩ = .negated := by
  cases p <;> decide

theorem art59_prohibited_abuse_complete_iff (f : Art59ConflictFacts) :
    art59ProhibitedAbuse.expected f = .established ↔
      f.prioritizesDeputyDutyWhenScheduled = .established ∧
      f.intervenesInEnforcementOrJudicialCase = .negated ∧
      f.meddlesInBiddingOrEconomicActivity = .negated ∧
      f.disguisedCommerceForPersonalGain = .negated := by
  rcases f with ⟨e, p, i, m, d⟩
  cases p <;> cases i <;> cases m <;> cases d <;>
    simp [art59ProhibitedAbuse, FactStatus.all, FactStatus.and, FactStatus.not]

/-- 第59条第1款与第9条第3款真实跨条联合相容及反事实对照定理（对应自动张力候选 L493）：
1. 正例联合见证：实际调用 `DeputiesFoundations.art9PerformingDuty` 与本条 `art59ProhibitedAbuse`，
   证明“安排好本职工作 + 优先履职 + 无三类滥用”同时满足第9条第3款与第59条；
2. 反事实对照：若“优先履职且无滥用”但“未安排好本职工作（`arrangedOwnWork = .negated`）”，
   第59条输出仍为 `.established`，而第9条第二项为 `.negated`——明确区分第59条模型与第9条本职安排要件，不以前者替代后者证明。 -/
theorem art9_and_art59_joint_compatibility_and_counterfactual :
    let art9Ok := DeputiesFoundations.art9PerformingDuty.expected
      ⟨.inSessionWork, .established, .established, .established, .established⟩
    let art9MissingWork := DeputiesFoundations.art9PerformingDuty.expected
      ⟨.inSessionWork, .established, .established, .negated, .established⟩
    let art59Ok := art59ProhibitedAbuse.expected
      ⟨.established, .established, .negated, .negated, .negated⟩
    art9Ok = (.established, .established) ∧
    art59Ok = .established ∧
    art9MissingWork = (.established, .negated) := by
  decide

/-- 《代表法》自动规范张力候选（与第38条第1款配对的 11 组已建模条款：其中 9 组直接对应独立目标行为入口，2 组依赖第8条第2项合并履行事实）联合相容定理：
逐一调用 `CnLaw.Semantics.Deputies.Duties.immunity`（第38条第1款）与以下条款入口：
- 9 组直接对应真实入口：L222（第8.1条）、L492（第32.1条）、L754（第23.1条）、L756（第47.2条）、L757（第7.1条）、L758（第9.3条）、L1274（第24.1条）、L1275（第30.1条）、L1276（第36.1条）；
- 2 组依赖第8条第2项合并履行事实构造相容场景（不计为独立目标行为入口的直接核验）：L751（第13.1条按时出席——既有 `Deputies.Duties.leaveRequest` 仅建模请假条件，无特殊原因未请假时不区分按时出席与无故迟到）与 L1273（第17.1条参加各项选举——`art17ElectionParticipation` 第二输出仅核定提意见权，不单独核验是否漏参加某次选举）。
（注：与本定理及 `art9_and_art59_joint_compatibility_and_counterfactual`（1组）、`deputies_art39_joint_compatibility_with_3_modeled_pairs`（3组）合计：17 组《代表法》自动张力候选中 13 组直接对应真实入口机证、2 组依赖第8条合并事实、2 组——L752 第13.2条↔第59条与 L753 第15.1条↔第38条——因既有 `Deputies.Duties` 分别仅建模第13.1条与第15.3条且本 PR 不修改既有模块而未纳入机证联合范围，严格区分“未机证联合”与“存在真实法律冲突”。） -/
theorem deputies_art38_joint_compatibility_with_11_modeled_pairs :
    CnLaw.Semantics.Deputies.Duties.immunity.expected .established .established (some .speak) = .established ∧
    CnLaw.Semantics.Deputies.Duties.immunity.expected .established .established (some .vote) = .established ∧
    DeputiesFoundations.art8ComplianceAndImmunityBoundary.expected ⟨fun _ => .established, .established⟩ =
      (.established, .negated) ∧
    DeputiesRecessActivities.art32InterimSessionProposal.expected .county .established = .established ∧
    CnLaw.Semantics.Deputies.Duties.leaveRequest.expected .negated .negated = (.negated, .negated) ∧
    DeputiesSessionWork.art23GeneralVoteValid.expected .approve false = true ∧
    (art47TrainingCompliance.expected ⟨.localCountyPlus, .established, .negated, .established, .negated⟩).deputyStudyDutyOk =
      .established ∧
    DeputiesFoundations.art7RightEntitlement.expected .established .established .attendAndDeliberate .negated =
      .established ∧
    (DeputiesFoundations.art9PerformingDuty.expected
      ⟨.inSessionWork, .established, .established, .established, .established⟩).2 = .established ∧
    (DeputiesSessionWork.art17ElectionParticipation.expected
      .localCountyPlus .localCountyPlusOfficesAndHigherDeputies .established).2 = .established ∧
    DeputiesSessionWork.art24SessionSuggestion.expected ⟨.established, .established, .established⟩ = .established ∧
    DeputiesRecessActivities.art30ThematicResearch.expected .county false .established .established .established =
      .established ∧
    DeputiesRecessActivities.art36RecessSuggestion.expected
      ⟨.county, .established, .negated, .established, .established⟩ = .established := by
  decide

/-- 《代表法》自动规范张力候选（与第39条第1款配对的 3 组已建模条款）真实跨条联合相容定理：
逐一直接调用 `CnLaw.Semantics.Deputies.Duties.safeguards`（第39条第1款）与 L69（第33.1条列席）、
L221（第18.2条专委会人选表决）、L755（第27.2条参加下级代表小组）的真实入口函数，
证明在未触发逮捕/刑事审判强制措施（`exposure = none`）或经法定许可情形下，三项权利/职责均可正常行使。 -/
theorem deputies_art39_joint_compatibility_with_3_modeled_pairs :
    let proc : CnLaw.Semantics.Deputies.Duties.Procedure :=
      ⟨.established, .established, .established, .established, .negated, .negated⟩
    CnLaw.Semantics.Deputies.Duties.safeguards.expected proc none = (.undetermined, .undetermined) ∧
    CnLaw.Semantics.Deputies.Duties.safeguards.expected proc (some .underArrest) = (.established, .negated) ∧
    (DeputiesRecessActivities.art33CommitteeAttendanceAndInspection.expected .county .established .established).1 =
      .established ∧
    DeputiesSessionWork.art18DecisionAndApproval.expected .localCountyPlus .specialCommitteeMembers = .established ∧
    (DeputiesRecessActivities.art27DeputyGroups.expected .county .established .established).2 = .established := by
  decide

/-- 第60条被提出罢免代表依法可自主选择的两种申辩方式。 -/
@[legal_model, legal_non_action] inductive RecallDefenseChoice where
  | oralAtMeeting
  | written
  deriving DecidableEq, Repr

@[legal_model] def art60DefenseChoiceList : LegalModel (List RecallDefenseChoice) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 60) "1"
       "选民或者选举单位有权依法罢免自己选出的代表。被提出罢免的代表有权出席罢免该代表的会议提出申辩意见，或者书面提出申辩意见。"
     methods := [.literal]
     conclusion := "第60条明列出席罢免会议口头提出申辩意见与书面提出申辩意见两种法定申辩方式，由被提出罢免的代表自主选择。"
     scopeNote := "参看《选举法》第50、51条，组织机关不得单方剥夺代表所选合法申辩方式。" },
   [.oralAtMeeting, .written]⟩

@[legal_model] def art60DefenseChoiceMapping :
    LegalModel.EnumerationMapping art60DefenseChoiceList where
  entries := [
    ("出席罢免该代表的会议提出申辩意见", [.oralAtMeeting]),
    ("书面提出申辩意见", [.written])]

/-- 第60条申辩选择权核验事实：严格区分机关是否开放各申辩渠道与被提出罢免代表实际选择的合法方式。 -/
@[legal_model] structure Art60RecallDefenseFacts where
  lawfulRecallInitiated : FactStatus
  deputyChoice : RecallDefenseChoice
  oralChannelAllowed : FactStatus
  writtenChannelAllowed : FactStatus
  deriving DecidableEq, Repr

/-- 第60条：被提出罢免代表自主选择出席会议口头申辩或书面申辩的保障核验。
代表选择到会口头申辩时，组织者拒绝到会而仅允许书面申辩，不能据此认定已保障其申辩权（返回 `.negated`）；
反之，若代表自愿选择书面申辩且书面渠道获保障，即使未到会口头申辩，亦认定已保障其申辩权（保留自愿书面正例）。 -/
@[legal_model] def art60RecallDefenseRight : LegalModel (Art60RecallDefenseFacts → FactStatus) :=
  ⟨{ source := art60DefenseChoiceList.reading.source
     methods := [.literal, .systematic]
     conclusion := "依法启动罢免程序时，须按代表自主选择的法定方式保障其申辩权：选择到会口头申辩被拒而仅许书面不能补足；选择书面申辩被拒而仅许口头亦不能补足；代表自愿仅提交书面申辩且书面渠道获保障的为合法。"
     scopeNote := "区分机关可用渠道与代表自主选择（参看《选举法》第50、51条）；具体罢免表决通过比例由《选举法》另定。"
     externalFacts := ["是否依法启动罢免、被提出罢免代表选择的申辩方式、机关是否允许出席会议口头申辩与是否允许书面申辩。"] },
   fun f =>
     let chosenAllowed :=
       match f.deputyChoice with
       | .oralAtMeeting => f.oralChannelAllowed
       | .written => f.writtenChannelAllowed
     f.lawfulRecallInitiated.and chosenAllowed⟩

/-- 第60条申辩选择权完整充要定理及拒绝所选方式不可替代对照：
1. 任意事实下，已保障申辩权当且仅当依法启动罢免且代表所选合法方式获机关保障；
2. 县级代表要求到会申辩而组织者拒绝到会、只许书面，判定为 `.negated`（不得以另一方式补足）；
3. 代表自愿仅选书面申辩且书面获允许，判定为 `.established`（保留自愿书面正例）。 -/
theorem art60_defense_disjunction_iff (f : Art60RecallDefenseFacts) :
    (art60RecallDefenseRight.expected f = .established ↔
      f.lawfulRecallInitiated = .established ∧
      (match f.deputyChoice with
       | .oralAtMeeting => f.oralChannelAllowed = .established
       | .written => f.writtenChannelAllowed = .established)) ∧
    art60RecallDefenseRight.expected ⟨.established, .oralAtMeeting, .negated, .established⟩ = .negated ∧
    art60RecallDefenseRight.expected ⟨.established, .written, .established, .negated⟩ = .negated ∧
    art60RecallDefenseRight.expected ⟨.established, .written, .established, .established⟩ = .established ∧
    art60RecallDefenseRight.expected ⟨.established, .written, .negated, .established⟩ = .established := by
  rcases f with ⟨r, c, o, w⟩
  cases r <;> cases c <;> cases o <;> cases w <;> decide

/-! ## 第63—65条：资格终止公告、省级实施办法与施行规则 -/

/-- 第63条：代表资格终止的报请与公告程序（县级以上报本级常委会公告；乡镇报本级人大公告，闭会期间须核实接收与公告时点）。 -/
@[legal_model] structure Art63AnnouncementFacts where
  level : GuaranteeLevel
  reportedByQualificationReviewCommittee : FactStatus
  announcedBySc : FactStatus
  announcedByTownshipCongress : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art63TerminationAnnouncement :
    LegalModel (Art63AnnouncementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 63) "1"
       "县级以上的各级人民代表大会代表资格的终止，由代表资格审查委员会报本级人民代表大会常务委员会，由本级人民代表大会常务委员会予以公告。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 63) "2"
          "乡、民族乡、镇的人民代表大会代表资格的终止，由代表资格审查委员会报本级人民代表大会，由本级人民代表大会予以公告。",
        .relatedProvision, "第2款规定乡镇代表资格终止须报本级人大并由本级人大公告。"⟩]
     conclusion := "代表资格终止均须经代表资格审查委员会报请，县级以上由本级常委会公告，乡镇由本级人民代表大会公告。"
     scopeNote := "乡镇人大非常设机关，闭会期间资格终止公告与第39条第4款类似存在待下一次会议或地方细则衔接的窗口，此处不虚构常委会替代公告。"
     externalFacts := ["人大层级、代表资格审查委员会报请事实及对应有权机关公告事实。"] },
   fun f =>
     let announced :=
       if f.level.hasStandingCommittee then f.announcedBySc else f.announcedByTownshipCongress
     f.reportedByQualificationReviewCommittee.and announced⟩

theorem art63_announcement_organ_split (f : Art63AnnouncementFacts) :
    art63TerminationAnnouncement.expected f = .established ↔
      f.reportedByQualificationReviewCommittee = .established ∧
      (if f.level.hasStandingCommittee then f.announcedBySc else f.announcedByTownshipCongress) = .established := by
  rcases f with ⟨l, r, s, t⟩
  cases l <;> cases r <;> cases s <;> cases t <;> decide

/-- 第64条明列的省级实施办法制定主体类别（含非省级排除对照项）。 -/
@[legal_model, legal_non_action] inductive ImplementingJurisdiction where
  | province
  | autonomousRegion
  | municipality
  | subProvincialOrLower
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于刻画第64条明列省级主体之外的设区的市及以下层级排除边界，非本条原文明列项"]
  ImplementingJurisdiction.subProvincialOrLower

@[legal_model] def art64ProvincialList : LegalModel (List ImplementingJurisdiction) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 64) "1"
       "省、自治区、直辖市的人民代表大会及其常务委员会可以根据本法和本行政区域的实际情况，制定实施办法。"
     methods := [.literal]
     conclusion := "仅省、自治区、直辖市人大及其常委会享有依据本条制定实施办法的授权。"
     scopeNote := "设区的市及以下层级不在本条明列主体范围内。" },
   [.province, .autonomousRegion, .municipality]⟩

@[legal_model] def art64ProvincialMapping : LegalModel.EnumerationMapping art64ProvincialList where
  entries := [
    ("省", [.province]),
    ("自治区", [.autonomousRegion]),
    ("直辖市", [.municipality])]

/-- 第64条：省、自治区、直辖市人大及其常委会根据本法和当地实际制定实施办法权限核验。 -/
@[legal_model] def art64ImplementingMeasures :
    LegalModel (ImplementingJurisdiction → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art64ProvincialList.reading.source
     methods := [.literal]
     conclusion := "仅省、自治区、直辖市人大及其常委会在依据本法并结合本行政区域实际时具备第64条实施办法制定权。"
     scopeNote := "设区的市及以下层级不可直接援引本条制定代表法实施办法。"
     externalFacts := ["行政区划层级、是否依据本法、是否结合本行政区域实际情况。"] },
   fun j basedOnLaw localReality =>
     if art64ProvincialList.expected.contains j then basedOnLaw.and localReality else .negated⟩

theorem art64_provincial_only_iff (j : ImplementingJurisdiction) (b r : FactStatus) :
    art64ImplementingMeasures.expected j b r = .established ↔
      (j = .province ∨ j = .autonomousRegion ∨ j = .municipality) ∧
      b = .established ∧ r = .established := by
  cases j <;> cases b <;> cases r <;> decide

/-- 第65条：通用“自公布之日起施行”日期比较规则（适用于原1992年法自1992-04-03公布之日起施行等情形）。
注意：2025年第四次修正由中华人民共和国主席令第四十五号于2025-03-11公布、另定自2025-03-12起施行，
并非公布当日施行，故与本条原法正文留存区分建模（见 `art65OriginalVsFourthAmendmentEffective`）。 -/
@[legal_model] def art65CommencementRule : LegalModel (Ymd → Ymd → TimeOutcome Bool) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 65) "1"
       "本法自公布之日起施行。"
     methods := [.literal]
     conclusion := "对“自公布之日起施行”的规范文本（如1992年4月3日原《代表法》），生效起算日即公布日当天（`promulgationDate ≤ queryDate`），公布前一日尚未生效。"
     scopeNote := "仅刻画公布即施行条文的通用日期比较式；2025年第四次修正决定系2025-03-11由主席令第四十五号公布、自2025-03-12起施行，另由 `art65OriginalVsFourthAmendmentEffective` 精确分开建模。"
     externalFacts := ["公布即施行文本的正式公布日期与待查询日期。"] },
   fun promulgationDate queryDate =>
     if !promulgationDate.valid || !queryDate.valid then .unknown .invalidDate
     else .determined (promulgationDate.le queryDate)⟩

/-- 第65条与2025年第四次修正决定时间界分模型：
返回 `(原1992年法是否已达公布施行日 1992-04-03, 2025年第四次修正是否已达施行日 2025-03-12)`。
2025-03-11 为中华人民共和国主席令第四十五号公布《关于修改〈代表法〉的决定》之日：
当日旧版仍有效（第一项为 `true`），而第四次修正尚未施行（第二项为 `false`）；
自 2025-03-12 起第四次修正施行（两项均为 `true`）。 -/
@[legal_model] def art65OriginalVsFourthAmendmentEffective :
    LegalModel (Ymd → TimeOutcome (Bool × Bool)) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 65) "1"
       "本法自公布之日起施行。"
     methods := [.literal, .historical]
     conclusion := "严格区分原法1992-04-03公布施行与2025年第四次修正决定（2025-03-11主席令第四十五号公布、2025-03-12起施行）：在2025-03-11当日旧版仍有效而第四次修正尚未施行（`(true, false)`），自2025-03-12起第四次修正施行（`(true, true)`）。"
     scopeNote := "防止将2025-03-12施行日误记为公布日，亦防止对2025-03-11公布当日误判第四次修正已施行；不替代独立核定的全库版本效力事件登记。"
     externalFacts := ["待核查的公历日期。"] },
   fun queryDate =>
     if !queryDate.valid then .unknown .invalidDate
     else
       let original1992 : Ymd := ⟨1992, 4, 3⟩
       let fourthAmendmentEffective : Ymd := ⟨2025, 3, 12⟩
       .determined (original1992.le queryDate, fourthAmendmentEffective.le queryDate)⟩

theorem art65_promulgation_day_boundary :
    art65CommencementRule.expected ⟨1992, 4, 3⟩ ⟨1992, 4, 2⟩ = .determined false ∧
    art65CommencementRule.expected ⟨1992, 4, 3⟩ ⟨1992, 4, 3⟩ = .determined true ∧
    art65OriginalVsFourthAmendmentEffective.expected ⟨1992, 4, 2⟩ = .determined (false, false) ∧
    art65OriginalVsFourthAmendmentEffective.expected ⟨1992, 4, 3⟩ = .determined (true, false) ∧
    art65OriginalVsFourthAmendmentEffective.expected ⟨2025, 3, 11⟩ = .determined (true, false) ∧
    art65OriginalVsFourthAmendmentEffective.expected ⟨2025, 3, 12⟩ = .determined (true, true) := by
  decide

theorem art65_commencement_rule_complete (p q : Ymd) :
    ((p.valid = false ∨ q.valid = false) → art65CommencementRule.expected p q = .unknown .invalidDate) ∧
    (p.valid = true → q.valid = true → art65CommencementRule.expected p q = .determined (p.le q)) ∧
    (q.valid = false → art65OriginalVsFourthAmendmentEffective.expected q = .unknown .invalidDate) ∧
    (q.valid = true →
      art65OriginalVsFourthAmendmentEffective.expected q =
        .determined ((Ymd.mk 1992 4 3).le q, (Ymd.mk 2025 3 12).le q)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (hp | hq)
    · simp [art65CommencementRule, hp]
    · simp [art65CommencementRule, hq]
  · intro hp hq; simp [art65CommencementRule, hp, hq]
  · intro hq; simp [art65OriginalVsFourthAmendmentEffective, hq]
  · intro hq; simp [art65OriginalVsFourthAmendmentEffective, hq]

-- 回归检验
example : art42ActivityBudget.expected .established .negated = .negated := by decide
example : art51TimelySelfDetermined.expected ⟨⟨2025, 3, 15⟩, ⟨2025, 6, 15⟩, false, false⟩ = .determined true := by decide
example : art51TimelySelfDetermined.expected ⟨⟨2025, 3, 15⟩, ⟨2025, 6, 16⟩, false, false⟩ = .determined false := by decide
example : art51TimelyApprovalRequired.expected ⟨⟨2025, 3, 15⟩, ⟨2025, 9, 15⟩, true, true⟩ = .determined true := by decide
example : art51TimelyApprovalRequired.expected ⟨⟨2025, 3, 15⟩, ⟨2025, 9, 16⟩, true, true⟩ = .determined false := by decide
example : art60RecallDefenseRight.expected ⟨.established, .oralAtMeeting, .negated, .established⟩ = .negated := by decide
example : art60RecallDefenseRight.expected ⟨.established, .written, .negated, .established⟩ = .established := by decide

end CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.DeputiesGuaranteesSupervision
