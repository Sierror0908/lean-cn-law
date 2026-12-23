import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国全国人民代表大会和地方各级人民代表大会代表法》第三章：闭会期间活动与四级分层权限

版本：2025年3月11日第四次修正，2025年3月12日施行（全国目录编号 `cn_02_023`）。

## 已建模条款与阅读导航
本模块完整覆盖第三章全部 13 条（第25—37条）：
- **第25条（第1—3款）**：闭会期间活动的三轨组织主体（县级以上本级常委会、受委托的下级常委会组织本级选出的上一级代表、乡镇人大主席/副主席依主席团安排组织）。
- **第26—28条**：集体活动为主与代表小组基本形式（第26条）、县级以上代表小组组建及参加下级代表小组活动权（第27条）、就地就近定期联系群众活动（第28条）。
- **第29条（第1—3款）与第30条**：**设区的市级以上**跨原选举单位视察与专题调研阈值（精确区分设区的市级以上 vs. 县级 vs. 乡镇）、视察约见国家机关负责人答复义务、持代表证就地视察。
- **第31条（第1—2款）**：视察调研报告转交反馈机制，以及**“不直接处理问题”的法定行为禁止边界**。
- **第32条**：依法提议临时召集本级人大会议权。
- **第33—35条**：应邀列席本级常委会/专委会会议与执法检查（第33条）、**第34条第1款（间接选举列席原选举单位人大及常委会）与第2款（县级列席原选区乡镇人大）的层级映射分流**、县级以上代表参加特定问题调查委员会（第35条）。
- **第36—37条**：闭会期间提出建议批评意见的渠道与实质标准（第36条）、乡镇代表闭会期间调研与分组联系选民（第37条）。
-/

namespace CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.DeputiesRecessActivities

open CnLaw
open CnLaw.Organization

/-! ## 第三章五级精细层级（支撑“设区的市级以上”“县级以上”“乡镇”三档阈值） -/

/-- 本法第三章（特别是第29、30、33、34、35条）区分的五类人大层级。 -/
@[legal_model, legal_non_action] inductive RecessLevel where
  | national
  | provincial
  | prefectureWithDistricts
  | county
  | township
  deriving DecidableEq, Repr

@[legal_model] def indirectElectionLevels : LegalModel (List RecessLevel) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 34) "1"
       "全国人民代表大会代表，省、自治区、直辖市、自治州、设区的市的人民代表大会代表可以列席原选举单位的人民代表大会会议，并可以应邀列席原选举单位的人民代表大会常务委员会会议。"
     methods := [.literal]
     conclusion := "第34条第1款明列间接选举产生的三级层级：全国、省级（省/自治区/直辖市）、设区的市级（自治州/设区的市）。"
     scopeNote := "此三级亦对应第29、30条所称“设区的市级以上”。" },
   [.national, .provincial, .prefectureWithDistricts]⟩

@[legal_model] def indirectElectionLevelMapping :
    LegalModel.EnumerationMapping indirectElectionLevels where
  entries := [
    ("全国", [.national]),
    ("省、自治区、直辖市", [.provincial]),
    ("自治州、设区的市", [.prefectureWithDistricts])]

@[legal_model] def directElectionLevels : LegalModel (List RecessLevel) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 34) "2"
       "县、自治县、不设区的市、市辖区的人民代表大会代表可以列席原选区所在的乡、民族乡、镇的人民代表大会会议。"
     methods := [.literal]
     conclusion := "第34条第2款明列直接选举产生的两级地方层级：县级（县/自治县/不设区的市/市辖区）与乡镇级（乡/民族乡/镇）。"
     scopeNote := "县级属县级以上但低于设区的市级；乡镇无下级人大。" },
   [.county, .township]⟩

@[legal_model] def directElectionLevelMapping :
    LegalModel.EnumerationMapping directElectionLevels where
  entries := [
    ("县、自治县、不设区的市、市辖区", [.county]),
    ("乡、民族乡、镇", [.township])]

@[legal_auxiliary "判断层级是否达到县级以上（不含乡镇）"]
def RecessLevel.isCountyPlus : RecessLevel → Bool
  | .township => false
  | _ => true

@[legal_auxiliary "判断层级是否达到设区的市级以上（全国、省级、自治州/设区的市）"]
def RecessLevel.isPrefecturePlus : RecessLevel → Bool
  | .national | .provincial | .prefectureWithDistricts => true
  | .county | .township => false

/-! ## 第25条：闭会期间活动三轨组织主体 -/

/-- 第25条第1—3款明列的闭会期间活动组织主体。 -/
@[legal_model, legal_non_action] inductive RecessOrganizer where
  | sameLevelSc
  | lowerCountyPlusScByDelegation
  | townshipChairOrViceByPresidium
  deriving DecidableEq, Repr

@[legal_model] def art25OrganizerSameSc : LegalModel (List RecessOrganizer) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 25) "1"
       "县级以上的各级人民代表大会常务委员会组织本级人民代表大会代表开展闭会期间的活动。"
     methods := [.literal]
     conclusion := "县级以上本级人大常委会组织本级代表闭会活动。"
     scopeNote := "不含乡镇代表。" },
   [.sameLevelSc]⟩

@[legal_model] def art25OrganizerSameScMapping : LegalModel.EnumerationMapping art25OrganizerSameSc where
  entries := [("县级以上的各级人民代表大会常务委员会", [.sameLevelSc])]

@[legal_model] def art25OrganizerDelegatedSc : LegalModel (List RecessOrganizer) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 25) "2"
       "县级以上的地方各级人民代表大会常务委员会受上一级人民代表大会常务委员会的委托，组织本级人民代表大会选举产生的上一级人民代表大会代表开展闭会期间的活动。"
     methods := [.literal]
     conclusion := "县级以上地方人大常委会受上一级常委会委托，组织本级人大选出的上一级代表开展闭会活动。"
     scopeNote := "须同时满足上一级常委会委托及代表由本级人大选举产生两项前提。" },
   [.lowerCountyPlusScByDelegation]⟩

@[legal_model] def art25OrganizerDelegatedScMapping :
    LegalModel.EnumerationMapping art25OrganizerDelegatedSc where
  entries := [("受上一级人民代表大会常务委员会的委托", [.lowerCountyPlusScByDelegation])]

@[legal_model] def art25OrganizerTownship : LegalModel (List RecessOrganizer) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 25) "3"
       "乡、民族乡、镇的人民代表大会主席、副主席根据主席团的安排，组织本级人民代表大会代表开展闭会期间的活动。"
     methods := [.literal]
     conclusion := "乡镇人大主席、副主席根据主席团安排组织本级代表开展闭会活动。"
     scopeNote := "须依据主席团安排。" },
   [.townshipChairOrViceByPresidium]⟩

@[legal_model] def art25OrganizerTownshipMapping : LegalModel.EnumerationMapping art25OrganizerTownship where
  entries := [("乡、民族乡、镇的人民代表大会主席、副主席根据主席团的安排", [.townshipChairOrViceByPresidium])]

/-- 第25条：核验闭会期间活动组织主体是否具备对应层级的法定授权。 -/
@[legal_model] def art25RecessOrganization :
    LegalModel (RecessLevel → RecessOrganizer → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 25) "1"
       "县级以上的各级人民代表大会常务委员会组织本级人民代表大会代表开展闭会期间的活动。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨art25OrganizerDelegatedSc.reading.source, .relatedProvision, "第2款规定受上一级常委会委托的组织路径。"⟩,
       ⟨art25OrganizerTownship.reading.source, .relatedProvision, "第3款规定乡镇主席、副主席根据主席团安排组织。"⟩]
     conclusion := "县级以上代表由本级常委会组织；间接选举产生的上一级代表可由原选举单位常委会受上一级常委会委托组织；乡镇代表由主席、副主席根据主席团安排组织。"
     scopeNote := "直接选举产生的县级代表无“下级人大选举产生”前提，故不适用第2款委托组织。"
     externalFacts := ["代表层级、组织者类别、是否取得上一级常委会委托（及由该级人大选出）、是否依据主席团安排。"] },
   fun level organizer delegatedFromUpper arrangedByPresidium =>
     match level, organizer with
     | .township, .townshipChairOrViceByPresidium => arrangedByPresidium
     | .township, _ => .negated
     | _, .sameLevelSc => .established
     | .county, .lowerCountyPlusScByDelegation => .negated
     | _, .lowerCountyPlusScByDelegation => delegatedFromUpper
     | _, .townshipChairOrViceByPresidium => .negated⟩

theorem art25_delegated_requires_indirect_and_mandate (l : RecessLevel) (d p : FactStatus) :
    art25RecessOrganization.expected l .lowerCountyPlusScByDelegation d p = .established ↔
      l.isPrefecturePlus = true ∧ d = .established := by
  cases l <;> cases d <;> simp [art25RecessOrganization, RecessLevel.isPrefecturePlus]

theorem art25_township_organizer_iff (o : RecessOrganizer) (d p : FactStatus) :
    art25RecessOrganization.expected .township o d p = .established ↔
      o = .townshipChairOrViceByPresidium ∧ p = .established := by
  cases o <;> cases p <;> simp [art25RecessOrganization]

theorem art25_recess_organization_complete_iff (l : RecessLevel) (o : RecessOrganizer) (d p : FactStatus) :
    art25RecessOrganization.expected l o d p = .established ↔
      (l.isCountyPlus = true ∧ o = .sameLevelSc) ∨
      (l.isPrefecturePlus = true ∧ o = .lowerCountyPlusScByDelegation ∧ d = .established) ∨
      (l = .township ∧ o = .townshipChairOrViceByPresidium ∧ p = .established) := by
  cases l <;> cases o <;> cases d <;> cases p <;> decide

/-! ## 第26—28条：集体活动与代表小组、就地就近联系群众 -/

/-- 第26条：闭会期间活动形式要求（以集体活动为主、以代表小组活动为基本形式）与“可以通过多种方式听取、反映意见要求”的许可路径分立核验。 -/
@[legal_model] structure Art26ActivityFacts where
  primarilyCollective : FactStatus
  usesDeputyGroupAsBasicForm : FactStatus
  hearsAndReflectsConstituentViews : FactStatus
  deriving DecidableEq, Repr

/-- 第26条核验结果：第一项核查活动组织形式（以集体活动为主且以代表小组活动为基本形式）；
第二项独立记录该次活动是否行使第2句“可以通过多种方式听取、反映原选区选民或者原选举单位意见和要求”的许可途径。
单次集体活动未当场开展听取反映意见，不因此否定第一项活动形式合规性（代表可在其他履职活动中履行第8条一般联系群众义务）。 -/
@[legal_model] def art26RecessForm : LegalModel (Art26ActivityFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 26) "1"
       "代表在闭会期间的活动以集体活动为主，以代表小组活动为基本形式。代表可以通过多种方式听取、反映原选区选民或者原选举单位的意见和要求。"
     methods := [.literal]
     conclusion := "第一项核查闭会期间活动以集体活动为主、以代表小组活动为基本形式；第二项独立反映代表通过多种方式听取反映意见要求的许可行使情况，不将单次活动听取反映意见强加为集体活动形式合规的前提条件。"
     scopeNote := "“以集体活动为主”不禁止第29条第3款持代表证就地视察等个别活动；第2句系“可以”许可条款，区别于第8条全任期密切联系群众义务。"
     externalFacts := ["活动是否以集体和代表小组形式为主，以及本次活动是否开展了听取反映意见。"] },
   fun f => (f.primarilyCollective.and f.usesDeputyGroupAsBasicForm, f.hearsAndReflectsConstituentViews)⟩

theorem art26_recess_form_iff (f : Art26ActivityFacts) :
    ((art26RecessForm.expected f).1 = .established ↔
      f.primarilyCollective = .established ∧
      f.usesDeputyGroupAsBasicForm = .established) ∧
    (art26RecessForm.expected f).2 = f.hearsAndReflectsConstituentViews ∧
    (art26RecessForm.expected ⟨.established, .established, .negated⟩).1 = .established := by
  rcases f with ⟨a, b, c⟩
  refine ⟨?_, rfl, rfl⟩
  cases a <;> cases b <;> simp [art26RecessForm, FactStatus.and]

/-- 第27条：县级以上代表组建代表小组及参加下级代表小组活动权（乡镇代表小组另由第37条规定）。 -/
@[legal_model] def art27DeputyGroups :
    LegalModel (RecessLevel → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 27) "1"
       "县级以上的各级人民代表大会代表，在本级或者下级人民代表大会常务委员会协助下，可以按照便于组织和开展活动的原则，根据地域、领域等组成代表小组。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 27) "2"
          "县级以上的各级人民代表大会代表，可以参加下级人民代表大会代表的代表小组活动。",
        .relatedProvision, "第2款赋予县级以上代表参加下级代表小组活动的权利。"⟩]
     conclusion := "第一项核查县级以上代表在同级或下级常委会协助下按地域/领域等组建代表小组；第二项核查其参加下级代表小组活动权（乡镇级无下级人大，不适用本条）。"
     scopeNote := "乡镇代表组建代表小组依据第37条，不适用本条常委会协助路径。"
     externalFacts := ["代表层级、是否获得本级或下级常委会协助、是否按便于组织原则组建。"] },
   fun level scAssisted convenientGrouping =>
     if level.isCountyPlus then (scAssisted.and convenientGrouping, .established)
     else (.negated, .negated)⟩

theorem art27_county_plus_group_iff (l : RecessLevel) (a c : FactStatus) :
    ((art27DeputyGroups.expected l a c).1 = .established ↔
      l ≠ .township ∧ a = .established ∧ c = .established) ∧
    ((art27DeputyGroups.expected l a c).2 = .established ↔ l ≠ .township) := by
  cases l <;> cases a <;> cases c <;> decide

/-- 第28条：县级以上地方常委会与乡镇人大主席团按就地就近原则定期组织协助本行政区域内代表联系群众。 -/
@[legal_model] structure Art28LiaisonFacts where
  level : RecessLevel
  withinAdministrativeRegion : FactStatus
  nearbyPrinciple : FactStatus
  regularlyOrganized : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28NearbyLiaison : LegalModel (Art28LiaisonFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 28) "1"
       "县级以上的地方各级人民代表大会常务委员会和乡、民族乡、镇的人民代表大会主席团按照就地就近的原则，定期组织和协助本行政区域内的代表开展联系人民群众的活动，听取和反映人民群众的意见和要求。"
     methods := [.literal]
     conclusion := "地方各级（县级以上地方常委会与乡镇主席团）负有按就地就近原则定期组织协助本行政区域内代表联系群众的义务；全国人大常委会并非本条文义主语。"
     scopeNote := "全国人大代表可作为驻地行政区域内的代表由地方组织协助联系群众，此处核验组织机关义务主体。"
     externalFacts := ["组织机关层级、是否针对本行政区域内代表、是否遵循就地就近原则及是否定期开展。"] },
   fun f =>
     match f.level with
     | .national => .negated
     | _ => FactStatus.all [f.withinAdministrativeRegion, f.nearbyPrinciple, f.regularlyOrganized]⟩

theorem art28_local_organs_only (f : Art28LiaisonFacts) :
    art28NearbyLiaison.expected f = .established ↔
      f.level ≠ .national ∧ f.withinAdministrativeRegion = .established ∧
      f.nearbyPrinciple = .established ∧ f.regularlyOrganized = .established := by
  rcases f with ⟨l, w, n, r⟩
  cases l <;> cases w <;> cases n <;> cases r <;> decide

/-! ## 第29条与第30条：视察、约见、持证就地视察与“设区的市级以上”跨单位门槛 -/

/-- 第29条第1—3款明列的视察方式类别。 -/
@[legal_model, legal_non_action] inductive InspectionMode where
  | arrangedGeneral
  | arrangedCrossElectoralUnit
  | localWithDeputyCard
  deriving DecidableEq, Repr

@[legal_model] def art29ModeGeneralAndCross : LegalModel (List InspectionMode) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 29) "1"
       "县级以上的各级人民代表大会代表根据本级人民代表大会常务委员会的安排，对本级或者下级国家机关和有关单位的工作进行视察。乡、民族乡、镇的人民代表大会代表根据本级人民代表大会主席团的安排，对本级人民政府和有关单位的工作进行视察。根据安排，设区的市级以上的各级人民代表大会代表也可以在本行政区域内跨原选举单位进行视察。"
     methods := [.literal]
     conclusion := "第1款区分一般安排视察（县级以上含下级机关，乡镇限本级政府及有关单位）与跨原选举单位视察（限设区的市级以上代表在本行政区域内）。"
     scopeNote := "县级与乡镇代表不得依据本款第三句开展跨原选举单位视察。" },
   [.arrangedGeneral, .arrangedCrossElectoralUnit]⟩

@[legal_model] def art29ModeGeneralAndCrossMapping :
    LegalModel.EnumerationMapping art29ModeGeneralAndCross where
  entries := [
    ("对本级或者下级国家机关和有关单位的工作进行视察", [.arrangedGeneral]),
    ("在本行政区域内跨原选举单位进行视察", [.arrangedCrossElectoralUnit])]

@[legal_model] def art29ModeCard : LegalModel (List InspectionMode) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 29) "3"
       "代表可以持代表证就地进行视察。县级以上的地方各级人民代表大会常务委员会或者乡、民族乡、镇的人民代表大会主席团根据代表的要求，联系安排本级或者上级的代表持代表证就地进行视察。"
     methods := [.literal]
     conclusion := "各级代表均可持代表证就地进行视察。"
     scopeNote := "地方常委会或乡镇主席团应根据代表要求联系安排。" },
   [.localWithDeputyCard]⟩

@[legal_model] def art29ModeCardMapping : LegalModel.EnumerationMapping art29ModeCard where
  entries := [("持代表证就地进行视察", [.localWithDeputyCard])]

/-- 第29条视察与约见核验事实。 -/
@[legal_model] structure Art29InspectionFacts where
  level : RecessLevel
  mode : InspectionMode
  arrangedByCompetentOrgan : FactStatus
  withinAdministrativeArea : FactStatus
  holdsDeputyCard : FactStatus
  requestedInterview : FactStatus
  headOrDelegatedOfficialHeard : FactStatus
  deriving DecidableEq, Repr

/-- 第29条第1—3款核验：返回 `(视察方式合法, 约见听取意见义务履行)`。
精确刻画：跨原选举单位视察严格限定 `设区的市级以上`（`level.isPrefecturePlus`），县级代表（直接选举无下级选举单位）与乡镇代表不具备该权限。 -/
@[legal_model] def art29InspectionAndInterview :
    LegalModel (Art29InspectionFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 29) "1"
       "县级以上的各级人民代表大会代表根据本级人民代表大会常务委员会的安排，对本级或者下级国家机关和有关单位的工作进行视察。乡、民族乡、镇的人民代表大会代表根据本级人民代表大会主席团的安排，对本级人民政府和有关单位的工作进行视察。根据安排，设区的市级以上的各级人民代表大会代表也可以在本行政区域内跨原选举单位进行视察。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 29) "2"
          "代表按前款规定进行视察，可以提出约见本级或者下级有关国家机关负责人。被约见的有关国家机关负责人或者由他委托的负责人员应当听取代表的建议、批评和意见。",
        .relatedProvision, "第2款规定按第1款视察时可约见负责人，被约见人或其委托负责人员须听取意见。"⟩,
       ⟨art29ModeCard.reading.source, .relatedProvision, "第3款规定持代表证就地视察。"⟩]
     conclusion := "跨原选举单位视察仅对设区的市级以上代表开放且须根据安排在本行政区域内进行；持代表证就地视察向各级代表开放；按第1款视察提出约见时，被约见机关负责人或其委托负责人员负有听取意见的强制义务。"
     scopeNote := "第2款约见限于“按前款规定进行视察”，故须先核第1款视察合法。"
     externalFacts := ["代表层级、视察模式、是否经有权机关安排、是否在本行政区域内、是否持代表证、是否提出约见及负责人听取情况。"] },
   fun f =>
     let inspectionOk :=
       match f.mode with
       | .arrangedGeneral => f.arrangedByCompetentOrgan
       | .arrangedCrossElectoralUnit =>
         if f.level.isPrefecturePlus then
           f.arrangedByCompetentOrgan.and f.withinAdministrativeArea
         else .negated
       | .localWithDeputyCard => f.holdsDeputyCard
     let interviewOk :=
       match f.mode with
       | .localWithDeputyCard => .established
       | _ => (inspectionOk.and f.requestedInterview).not.or f.headOrDelegatedOfficialHeard
     (inspectionOk, interviewOk)⟩

/-- 设区的市级以上门槛定理：跨原选举单位视察对设区的市级以上合法，对县级和乡镇级一律否定。 -/
theorem art29_cross_unit_threshold (l : RecessLevel) (arr area card req heard : FactStatus) :
    (art29InspectionAndInterview.expected ⟨l, .arrangedCrossElectoralUnit, arr, area, card, req, heard⟩).1 =
        .established ↔
      (l = .national ∨ l = .provincial ∨ l = .prefectureWithDistricts) ∧
      arr = .established ∧ area = .established := by
  cases l <;> cases arr <;> cases area <;> simp [art29InspectionAndInterview, RecessLevel.isPrefecturePlus, FactStatus.and]

theorem art29_inspection_and_interview_complete_iff (f : Art29InspectionFacts) :
    ((art29InspectionAndInterview.expected f).1 = .established ↔
      match f.mode with
      | .arrangedGeneral => f.arrangedByCompetentOrgan = .established
      | .arrangedCrossElectoralUnit =>
        f.level.isPrefecturePlus = true ∧
        f.arrangedByCompetentOrgan = .established ∧
        f.withinAdministrativeArea = .established
      | .localWithDeputyCard => f.holdsDeputyCard = .established) ∧
    ((art29InspectionAndInterview.expected f).2 = .established ↔
      f.mode = .localWithDeputyCard ∨
      (art29InspectionAndInterview.expected f).1 = .negated ∨
      f.requestedInterview = .negated ∨
      f.headOrDelegatedOfficialHeard = .established) := by
  rcases f with ⟨l, m, arr, area, card, req, heard⟩
  cases m with
  | arrangedGeneral =>
    cases arr <;> cases req <;> cases heard <;>
      simp [art29InspectionAndInterview, FactStatus.and, FactStatus.or, FactStatus.not]
  | arrangedCrossElectoralUnit =>
    cases l <;> cases arr <;> cases area <;> cases req <;> cases heard <;>
      simp [art29InspectionAndInterview, RecessLevel.isPrefecturePlus,
        FactStatus.and, FactStatus.or, FactStatus.not]
  | localWithDeputyCard =>
    cases card <;> simp [art29InspectionAndInterview]

/-- 第30条：专题调研与跨原选举单位专题调研的相同“设区的市级以上”门槛。 -/
@[legal_model] def art30ThematicResearch :
    LegalModel (RecessLevel → Bool → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 30) "1"
       "代表根据本级人民代表大会常务委员会或者乡、民族乡、镇的人民代表大会主席团的安排，围绕经济社会发展和关系人民群众切身利益、社会普遍关注的重大问题、重大事项，以及本级人民代表大会常务委员会重点工作，开展专题调研。根据安排，设区的市级以上的各级人民代表大会代表也可以在本行政区域内跨原选举单位开展专题调研。"
     methods := [.literal]
     conclusion := "本级常委会或乡镇主席团安排的常规专题调研向全部层级开放；跨原选举单位专题调研同样严格限于设区的市级以上代表在本行政区域内开展。"
     scopeNote := "与第29条第1款保持完全一致的设区的市级以上层级界限。"
     externalFacts := ["代表层级、是否跨原选举单位、是否经安排、是否围绕法定调研主题、是否在本行政区域内。"] },
   fun level crossUnit arranged onStatutoryTopic withinArea =>
     if crossUnit then
       if level.isPrefecturePlus then
         FactStatus.all [arranged, onStatutoryTopic, withinArea]
       else .negated
     else arranged.and onStatutoryTopic⟩

theorem art30_cross_unit_research_iff (l : RecessLevel) (arr top area : FactStatus) :
    art30ThematicResearch.expected l true arr top area = .established ↔
      l.isPrefecturePlus = true ∧ arr = .established ∧ top = .established ∧ area = .established := by
  cases l <;> cases arr <;> cases top <;> cases area <;> decide

theorem art30_thematic_research_complete_iff (l : RecessLevel) (cu : Bool) (arr top area : FactStatus) :
    art30ThematicResearch.expected l cu arr top area = .established ↔
      if cu then
        l.isPrefecturePlus = true ∧ arr = .established ∧ top = .established ∧ area = .established
      else
        arr = .established ∧ top = .established := by
  cases cu <;> cases l <;> cases arr <;> cases top <;> cases area <;> decide

/-! ## 第31条：报告转交反馈与“不直接处理问题”禁止边界 -/

/-- 第31条核验事实。 -/
@[legal_model] structure Art31Facts where
  reportForwardedByCompetentBody : FactStatus
  timelyFeedbackToDeputy : FactStatus
  submittedAdviceOrCriticism : FactStatus
  attemptedDirectCaseHandling : FactStatus
  deriving DecidableEq, Repr

/-- 第31条第1—2款核验：第一项为报告转交与及时反馈义务是否完整履行；第二项为代表行为是否遵守第2款“不直接处理问题”禁止规则。 -/
@[legal_model] def art31ReportAndNoDirectHandling :
    LegalModel (Art31Facts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 31) "2"
       "代表参加视察、专题调研活动时，可以向有关机关、组织提出建议、批评和意见，但不直接处理问题。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 31) "1"
          "代表参加视察、专题调研活动形成的报告，由本级人民代表大会常务委员会办事机构、工作机构或者乡、民族乡、镇的人民代表大会主席团转交有关机关、组织。有关机关、组织对报告中提出的意见和建议的研究处理情况应当及时向代表反馈。",
        .relatedProvision, "第1款规定视察调研报告转交有关机关、组织及研究处理情况及时反馈。"⟩]
     conclusion := "代表参加视察、专题调研时仅可提出建议、批评和意见，绝对禁止直接处理具体问题；报告经本级常委会办事/工作机构或乡镇主席团转交后，承办单位须及时反馈。"
     scopeNote := "即使代表同时提出合法建议，只要直接处理具体问题即违反第2款禁止性规定。"
     externalFacts := ["报告转交与反馈事实、代表是否提出建议批评意见、是否直接处理具体问题。"] },
   fun f =>
     (f.reportForwardedByCompetentBody.and f.timelyFeedbackToDeputy,
      f.attemptedDirectCaseHandling.not)⟩

theorem art31_direct_handling_prohibited (fwd fb adv : FactStatus) :
    (art31ReportAndNoDirectHandling.expected ⟨fwd, fb, adv, .established⟩).2 = .negated ∧
    (art31ReportAndNoDirectHandling.expected ⟨fwd, fb, adv, .negated⟩).2 = .established := by
  exact ⟨rfl, rfl⟩

theorem art31_report_and_no_direct_handling_complete_iff (f : Art31Facts) :
    ((art31ReportAndNoDirectHandling.expected f).1 = .established ↔
      f.reportForwardedByCompetentBody = .established ∧ f.timelyFeedbackToDeputy = .established) ∧
    (art31ReportAndNoDirectHandling.expected f).2 = f.attemptedDirectCaseHandling.not := by
  rcases f with ⟨fwd, fb, adv, dir⟩
  refine ⟨?_, rfl⟩
  cases fwd <;> cases fb <;> simp [art31ReportAndNoDirectHandling, FactStatus.and]

/-! ## 第32—37条：临时召集提议、跨级列席与乡镇闭会活动 -/

/-- 第32条：各级代表均有权依照法律规定的程序提议临时召集本级人民代表大会会议。 -/
@[legal_model] def art32InterimSessionProposal :
    LegalModel (RecessLevel → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 32) "1"
       "代表有权依照法律规定的程序提议临时召集本级人民代表大会会议。"
     methods := [.literal]
     conclusion := "全部五级代表均享有依法提议临时召集本级人大会议的权利，须符合法定提议程序（如宪法第61条或地方组织法五分之一以上代表提议门槛）。"
     scopeNote := "本条不设层级排斥，具体法定联名人数由宪法与组织法另定。"
     externalFacts := ["代表层级及是否符合法定提议临时召集程序。"] },
   fun _ followsLawProcedure => followsLawProcedure⟩

theorem art32_all_levels_eligible (l : RecessLevel) (p : FactStatus) :
    art32InterimSessionProposal.expected l p = .established ↔ p = .established := by
  cases p <;> simp [art32InterimSessionProposal]

/-- 第33条：县级以上代表应邀列席本级常委会/专委会会议及参加常委会执法检查等活动；乡镇代表参加本级主席团组织的执法检查和其他活动。 -/
@[legal_model] def art33CommitteeAttendanceAndInspection :
    LegalModel (RecessLevel → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 33) "1"
       "县级以上的各级人民代表大会代表可以应邀列席本级人民代表大会常务委员会会议、本级人民代表大会各专门委员会会议，并可以应邀参加本级人民代表大会常务委员会、各专门委员会和常务委员会办事机构、工作机构组织的有关会议；根据安排参加本级人民代表大会常务委员会组织的执法检查、专题询问和其他活动。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 33) "2"
          "乡、民族乡、镇的人民代表大会代表参加本级人民代表大会主席团组织的执法检查和其他活动。",
        .relatedProvision, "第2款规定乡镇代表参加本级主席团组织的执法检查和其他活动。"⟩]
     conclusion := "第一项核查应邀列席本级常委会/专委会会议权（仅县级以上存在该机构）；第二项核查按安排参加执法检查等活动（县级以上由常委会组织，乡镇由主席团组织）。"
     scopeNote := "乡镇不设常委会与专门委员会，故第一项对乡镇为否定。"
     externalFacts := ["代表层级、是否收到本级常委会/专委会邀请、是否获得有权机关（常委会或主席团）安排。"] },
   fun level invited arranged =>
     if level.isCountyPlus then (invited, arranged) else (.negated, arranged)⟩

theorem art33_township_no_sc_attendance (inv arr : FactStatus) :
    art33CommitteeAttendanceAndInspection.expected .township inv arr = (.negated, arr) := by
  rfl

theorem art33_committee_attendance_complete (l : RecessLevel) (inv arr : FactStatus) :
    art33CommitteeAttendanceAndInspection.expected l inv arr =
      if l.isCountyPlus then (inv, arr) else (.negated, arr) := by
  cases l <;> rfl

/-- 第34条明列的下级列席会议对象类别。 -/
@[legal_model, legal_non_action] inductive LowerMeetingKind where
  | originalElectoralUnitCongress
  | originalElectoralUnitSc
  | originalConstituencyTownshipCongress
  deriving DecidableEq, Repr

@[legal_model] def art34IndirectMeetings : LegalModel (List LowerMeetingKind) :=
  ⟨{ source := indirectElectionLevels.reading.source
     methods := [.literal]
     conclusion := "间接选举产生的代表可列席原选举单位人大会议，并可应邀列席原选举单位人大常委会会议。"
     scopeNote := "列席常委会会议须经“应邀”，列席人大会议不附加“应邀”前提。" },
   [.originalElectoralUnitCongress, .originalElectoralUnitSc]⟩

@[legal_model] def art34IndirectMeetingMapping :
    LegalModel.EnumerationMapping art34IndirectMeetings where
  entries := [
    ("原选举单位的人民代表大会会议", [.originalElectoralUnitCongress]),
    ("原选举单位的人民代表大会常务委员会会议", [.originalElectoralUnitSc])]

@[legal_model] def art34DirectMeetings : LegalModel (List LowerMeetingKind) :=
  ⟨{ source := directElectionLevels.reading.source
     methods := [.literal]
     conclusion := "县级代表可列席原选区所在的乡、民族乡、镇人大会议。"
     scopeNote := "乡镇无常委会，亦无更低层级人大。" },
   [.originalConstituencyTownshipCongress]⟩

@[legal_model] def art34DirectMeetingMapping :
    LegalModel.EnumerationMapping art34DirectMeetings where
  entries := [("原选区所在的乡、民族乡、镇的人民代表大会会议", [.originalConstituencyTownshipCongress])]

/-- 第34条第1—2款跨级列席规则：精确区分间接选举代表（全国/省级/设区的市级）列席原选举单位人大（直接可列席）与原选举单位常委会（须应邀），
以及直接选举的县级代表列席原选区乡镇人大；乡镇代表无下级人大可列席。 -/
@[legal_model] def art34CrossLevelAttendance :
    LegalModel (RecessLevel → LowerMeetingKind → FactStatus → FactStatus) :=
  ⟨{ source := indirectElectionLevels.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨directElectionLevels.reading.source, .relatedProvision, "第2款规定县级代表列席原选区所在乡镇人大会议。"⟩]
     conclusion := "设区的市级以上代表可直接列席原选举单位人大会议，须应邀列席原选举单位常委会会议；县级代表可列席原选区乡镇人大会议；乡镇代表无下级人大列席路径。"
     scopeNote := "本条明确区分“可以列席”与“可以应邀列席”两项程序前提。"
     externalFacts := ["代表层级、拟列席会议类型、是否收到原选举单位人大常委会邀请。"] },
   fun level meeting invitedToUnitSc =>
     match level, meeting with
     | .national, .originalElectoralUnitCongress
     | .provincial, .originalElectoralUnitCongress
     | .prefectureWithDistricts, .originalElectoralUnitCongress => .established
     | .national, .originalElectoralUnitSc
     | .provincial, .originalElectoralUnitSc
     | .prefectureWithDistricts, .originalElectoralUnitSc => invitedToUnitSc
     | .county, .originalConstituencyTownshipCongress => .established
     | _, _ => .negated⟩

theorem art34_sc_requires_invitation_unlike_congress (l : RecessLevel) (hl : l.isPrefecturePlus = true) :
    art34CrossLevelAttendance.expected l .originalElectoralUnitCongress .negated = .established ∧
    art34CrossLevelAttendance.expected l .originalElectoralUnitSc .negated = .negated ∧
    art34CrossLevelAttendance.expected l .originalElectoralUnitSc .established = .established := by
  cases l <;> simp [RecessLevel.isPrefecturePlus] at hl <;> decide

theorem art34_county_vs_township_split (m : LowerMeetingKind) (inv : FactStatus) :
    art34CrossLevelAttendance.expected .township m inv = .negated ∧
    (art34CrossLevelAttendance.expected .county m inv = .established ↔
      m = .originalConstituencyTownshipCongress) := by
  cases m <;> simp [art34CrossLevelAttendance]

theorem art34_cross_level_attendance_complete (l : RecessLevel) (m : LowerMeetingKind) (inv : FactStatus) :
    art34CrossLevelAttendance.expected l m inv =
      match l, m with
      | .national, .originalElectoralUnitCongress
      | .provincial, .originalElectoralUnitCongress
      | .prefectureWithDistricts, .originalElectoralUnitCongress => .established
      | .national, .originalElectoralUnitSc
      | .provincial, .originalElectoralUnitSc
      | .prefectureWithDistricts, .originalElectoralUnitSc => inv
      | .county, .originalConstituencyTownshipCongress => .established
      | _, _ => .negated := by
  cases l <;> cases m <;> rfl

/-- 第35条：县级以上代表根据本级人大或本级常委会的决定，参加特定问题调查委员会。 -/
@[legal_model] def art35JoinInquiryCommittee :
    LegalModel (RecessLevel → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 35) "1"
       "县级以上的各级人民代表大会代表根据本级人民代表大会或者本级人民代表大会常务委员会的决定，参加关于特定问题的调查委员会。"
     methods := [.literal]
     conclusion := "县级以上代表凭本级人大或本级常委会任一决定即可参加特定问题调查委员会；乡镇代表不适用。"
     scopeNote := "与第22条提议权保持同一县级以上主体边界。"
     externalFacts := ["代表层级、本级人大决定、本级常委会决定。"] },
   fun level congressDecision scDecision =>
     if level.isCountyPlus then congressDecision.or scDecision else .negated⟩

theorem art35_join_inquiry_iff (l : RecessLevel) (c s : FactStatus) :
    art35JoinInquiryCommittee.expected l c s = .established ↔
      l ≠ .township ∧ (c = .established ∨ s = .established) := by
  cases l <;> cases c <;> cases s <;> decide

/-- 第36条：闭会期间提出建议、批评和意见的接收渠道匹配及明确具体实质要求。 -/
@[legal_model] structure Art36SuggestionFacts where
  level : RecessLevel
  submittedToSc : FactStatus
  submittedToTownshipPresidium : FactStatus
  clearAndSpecific : FactStatus
  reflectsActualConditions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36RecessSuggestion : LegalModel (Art36SuggestionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 36) "1"
       "代表在本级人民代表大会闭会期间，有权向本级人民代表大会常务委员会或者乡、民族乡、镇的人民代表大会主席团提出对各方面工作的建议、批评和意见。建议、批评和意见应当明确具体，注重反映实际情况和问题。"
     methods := [.literal]
     conclusion := "闭会期间建议须按层级向本级常委会（县级以上）或本级主席团（乡镇）提出，并满足明确具体与注重反映实际情况的要求。"
     scopeNote := "交办办理与三/六个月答复期限见第51条。"
     externalFacts := ["代表层级、接收渠道及建议内容质量核验结果。"] },
   fun f =>
     let channel := if f.level.isCountyPlus then f.submittedToSc else f.submittedToTownshipPresidium
     FactStatus.all [channel, f.clearAndSpecific, f.reflectsActualConditions]⟩

theorem art36_channel_matches_level (f : Art36SuggestionFacts) :
    art36RecessSuggestion.expected f = .established ↔
      (if f.level.isCountyPlus then f.submittedToSc else f.submittedToTownshipPresidium) = .established ∧
      f.clearAndSpecific = .established ∧ f.reflectsActualConditions = .established := by
  rcases f with ⟨l, sc, pr, cl, re⟩
  cases l <;> cases sc <;> cases pr <;> cases cl <;> cases re <;> decide

/-- 第37条：乡镇代表闭会期间根据统一安排开展调研，并组成代表小组分工联系选民、反映群众意见要求。 -/
@[legal_model] structure Art37TownshipFacts where
  level : RecessLevel
  followsUnifiedArrangementForResearch : FactStatus
  formedDeputyGroup : FactStatus
  dividedConstituentLiaisonAndReflectedViews : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37TownshipRecessDuty : LegalModel (Art37TownshipFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 37) "1"
       "乡、民族乡、镇的人民代表大会代表在本级人民代表大会闭会期间，根据统一安排，开展调研等活动；组成代表小组，分工联系选民，反映人民群众的意见和要求。"
     methods := [.literal]
     conclusion := "本条专适于乡、民族乡、镇人大代表闭会期间履职，涵盖按统一安排调研及组成代表小组分工联系选民反映群众意见。"
     scopeNote := "非乡镇层级代表适用第25—30条规则。"
     externalFacts := ["代表层级、是否按统一安排开展调研、是否组成代表小组并分工联系选民。"] },
   fun f =>
     match f.level with
     | .township =>
       FactStatus.all [f.followsUnifiedArrangementForResearch, f.formedDeputyGroup,
         f.dividedConstituentLiaisonAndReflectedViews]
     | _ => .negated⟩

theorem art37_township_only_iff (f : Art37TownshipFacts) :
    art37TownshipRecessDuty.expected f = .established ↔
      f.level = .township ∧ f.followsUnifiedArrangementForResearch = .established ∧
      f.formedDeputyGroup = .established ∧ f.dividedConstituentLiaisonAndReflectedViews = .established := by
  rcases f with ⟨l, u, g, d⟩
  cases l <;> cases u <;> cases g <;> cases d <;> decide

-- 回归检验
example : (art29InspectionAndInterview.expected ⟨.county, .arrangedCrossElectoralUnit, .established, .established, .established, .negated, .established⟩).1 = .negated := by decide
example : (art29InspectionAndInterview.expected ⟨.prefectureWithDistricts, .arrangedCrossElectoralUnit, .established, .established, .established, .negated, .established⟩).1 = .established := by decide
example : art34CrossLevelAttendance.expected .county .originalConstituencyTownshipCongress .negated = .established := by decide

end CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.DeputiesRecessActivities
