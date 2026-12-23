import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国民族区域自治法》第三章（下）、第四章与第五章：社会文化、司法机关与民族关系

版本：1984年5月31日通过，2001年2月28日修正施行（全国目录编号 `cn_02_009`）。

## 已建模条款与核心不对称/阈值证明导航
本模块完整覆盖第36—53条全部 18 条：
- **第36—41条**：教育规划与教学用语（第36条）、**九年义务教育、牧区山区寄宿助学公办民族学校及“当地财政困难 -> 上级财政应当给予补助”的条件补助触发（第37条）**、民族文化与遗产保护（第38条）、科技规划（第39条）、医疗卫生与现代/民族传统医药（第40条）、体育与民族传统体育（第41条）。
- **第42条（第1—2款）——自治县对外交流层级排除定理**：第1款国内交流覆盖全部三级民族自治地方（自治区、自治州、自治县），而第2款**国外交流仅授予自治区与自治州，明确排除自治县**。
- **第43—45条**：流动人口管理办法（第43条）、计划生育办法（第44条）、生活环境与生态环境保护及防治污染（第45条）。
- **第46条（第1—3款）——法院与检察院负责关系及“监督 vs. 领导”不对称定理**：民族自治地方人民法院仅对本级人大及其常委会负责、受上级法院**监督**；人民检察院实行双重负责（本级人大及其常委会 + 上级人民检察院）、受上级检察院**领导**；两院领导成员和工作人员均须配备实行区域自治的民族人员。
- **第47条**：当地通用语言审理检察、双语人员配备、**不通晓当地通用语言文字的诉讼参与人强制翻译保障**、法律文书文字选择与各民族公民本民族语言诉讼权。
- **第48—53条**：各民族平等权利（第48条）、**第49条第2款熟练使用两种以上（`2 ≤ n`）当地通用语言文字国家工作人员的强制奖励阈值定理**、帮助聚居其他少数民族建制与照顾散居民族（第50条）、**第51条处理各民族特殊问题必须与代表充分协商并尊重意见强制规则**、宪法公民权利义务保障（第52条）、公德与民族团结教育（第53条）。
-/

namespace CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.AutonomySocialJudicialRelations

open CnLaw
open CnLaw.Organization

/-! ## 三级民族自治地方与两类司法机关 -/

/-- 第42条区分的三级民族自治地方。 -/
@[legal_model, legal_non_action] inductive ExchangeTier where
  | autonomousRegion
  | autonomousPrefecture
  | autonomousCounty
  deriving DecidableEq, Repr

@[legal_model] def art42ForeignEligibleList : LegalModel (List ExchangeTier) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 42) "2"
       "自治区、自治州的自治机关依照国家规定，可以和国外进行教育、科学技术、文化艺术、卫生、体育等方面的交流。"
     methods := [.literal]
     conclusion := "第42条第2款仅列明自治区和自治州具备对外交流授权，不含自治县。"
     scopeNote := "自治县仅享有第1款国内交流与协作权。" },
   [.autonomousRegion, .autonomousPrefecture]⟩

@[legal_model] def art42ForeignEligibleMapping :
    LegalModel.EnumerationMapping art42ForeignEligibleList where
  entries := [
    ("自治区", [.autonomousRegion]),
    ("自治州", [.autonomousPrefecture])]

@[legal_model] def art42AllTiersList : LegalModel (List ExchangeTier) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 2) "2"
       "民族自治地方分为自治区、自治州、自治县。"
     methods := [.literal]
     conclusion := "第42条第1款所称民族自治地方涵盖自治区、自治州、自治县全部三级，第2款对外交流仅列自治区与自治州。"
     scopeNote := "引第2条第2款明定全部三级范围，用于与第42条第2款两级范围对照。" },
   [.autonomousRegion, .autonomousPrefecture, .autonomousCounty]⟩

@[legal_model] def art42AllTiersMapping : LegalModel.EnumerationMapping art42AllTiersList where
  entries := [
    ("自治区", [.autonomousRegion]),
    ("自治州", [.autonomousPrefecture]),
    ("自治县", [.autonomousCounty])]

/-- 第46条明列的两类民族自治地方司法机关。 -/
@[legal_model, legal_non_action] inductive JudicialOrgan where
  | peoplesCourt
  | peoplesProcuratorate
  deriving DecidableEq, Repr

@[legal_model] def art46JudicialOrganList : LegalModel (List JudicialOrgan) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 46) "1"
       "民族自治地方的人民法院和人民检察院对本级人民代表大会及其常务委员会负责。民族自治地方的人民检察院并对上级人民检察院负责。"
     methods := [.literal]
     conclusion := "第46条将民族自治地方人民法院与人民检察院分列，对两者设定不对称的负责与上下级关系。"
     scopeNote := "法院与检察院均非第15条所称“自治机关”。" },
   [.peoplesCourt, .peoplesProcuratorate]⟩

@[legal_model] def art46JudicialOrganMapping : LegalModel.EnumerationMapping art46JudicialOrganList where
  entries := [
    ("人民法院", [.peoplesCourt]),
    ("人民检察院", [.peoplesProcuratorate])]

@[legal_model, legal_organization_use] def art46JudicialOrganRefs :
    OrganizationReferences art46JudicialOrganMapping :=
  ⟨fun
    | .peoplesCourt => some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleCourtType)
    | .peoplesProcuratorate => some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleProcuratorateType)⟩

/-- 第46条第2款明列的上级司法机关关系模式：监督（法院）与领导（检察院）。 -/
@[legal_model, legal_non_action] inductive HigherJudicialRelation where
  | supervision
  | leadership
  deriving DecidableEq, Repr

@[legal_model] def art46RelationList : LegalModel (List HigherJudicialRelation) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 46) "2"
       "民族自治地方人民法院的审判工作，受最高人民法院和上级人民法院监督。民族自治地方的人民检察院的工作，受最高人民检察院和上级人民检察院领导。"
     methods := [.literal]
     conclusion := "上级法院对下级法院审判工作为“监督”关系，上级检察院对下级检察院工作为“领导”关系。"
     scopeNote := "两类关系具有宪法与组织法上的严格界分，不可混同。" },
   [.supervision, .leadership]⟩

@[legal_model] def art46RelationMapping : LegalModel.EnumerationMapping art46RelationList where
  entries := [
    ("监督", [.supervision]),
    ("领导", [.leadership])]

/-! ## 第36—45条：教育、文化、科技、卫生、体育、对外交流不对称与人口环保 -/

/-- 第36条：根据国家教育方针并依照法律规定决定本地教育规划、学校设置、学制、办学形式、教学内容、教学用语和招生办法。 -/
@[legal_model] def art36EducationAutonomy :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 36) "1"
       "民族自治地方的自治机关根据国家的教育方针，依照法律规定，决定本地方的教育规划，各级各类学校的设置、学制、办学形式、教学内容、教学用语和招生办法。"
     methods := [.literal]
     conclusion := "自主决定本地方教育规划、学校设置与教学用语等事项须以遵循国家教育方针和法律规定为前提。"
     scopeNote := "具体语言教学要求衔接第37条第3款。"
     externalFacts := ["是否符合国家教育方针、是否符合法律规定、是否属本地教育规划决定事项。"] },
   fun followsPolicy followsLaw localScope => FactStatus.all [followsPolicy, followsLaw, localScope]⟩

theorem art36_education_iff (p l s : FactStatus) :
    art36EducationAutonomy.expected p l s = .established ↔
      p = .established ∧ l = .established ∧ s = .established := by
  cases p <;> cases l <;> cases s <;> decide

/-- 第37条民族教育、九年义务教育与上级财政补助触发核验事实。 -/
@[legal_model] structure Art37EducationFacts where
  compulsoryYears : Nat
  pastoralOrDifficultMountainArea : FactStatus
  boardingAndGrantSchoolsEstablished : FactStatus
  localFinanceDifficult : FactStatus
  superiorFinanceSubsidized : FactStatus
  promotesPutonghuaAndStandardChars : FactStatus
  fiscalSupportForMinorityTextbooks : FactStatus
  deriving DecidableEq, Repr

/-- 第37条第1—4款核验：返回 `(九年义务教育与推广普通话及教材扶持合规, 牧区山区寄宿助学与财政困难时上级补助合规)`。 -/
@[legal_model] def art37EthnicEducationAndSubsidy :
    LegalModel (Art37EducationFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 37) "2"
       "民族自治地方的自治机关为少数民族牧区和经济困难、居住分散的少数民族山区，设立以寄宿为主和助学金为主的公办民族小学和民族中学，保障就读学生完成义务教育阶段的学业。办学经费和助学金由当地财政解决，当地财政困难的，上级财政应当给予补助。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 37) "1"
          "民族自治地方的自治机关自主地发展民族教育，扫除文盲，举办各类学校，普及九年义务教育，采取多种形式发展普通高级中等教育和中等职业技术教育，根据条件和需要发展高等教育，培养各少数民族专业人才。",
        .relatedProvision, "第1款明示普及九年义务教育。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 37) "3"
          "招收少数民族学生为主的学校（班级）和其他教育机构，有条件的应当采用少数民族文字的课本，并用少数民族语言讲课；根据情况从小学低年级或者高年级起开设汉语文课程，推广全国通用的普通话和规范汉字。",
        .relatedProvision, "第3款规定双语教学与推广全国通用普通话和规范汉字。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 37) "4"
          "各级人民政府要在财政方面扶持少数民族文字的教材和出版物的编译和出版工作。",
        .relatedProvision, "第4款规定各级政府财政扶持少数民族文字教材出版。"⟩]
     conclusion := "义务教育阶段须达9年（`9 ≤ compulsoryYears`）并落实推广普通话规范汉字与教材财政扶持；在少数民族牧区和经济困难分散山区须设立寄宿助学公办民族中小学，且当地财政困难时上级财政负有强制补助义务。"
     scopeNote := "仅核验9年门槛与条件补助触发，不预设补助具体金额。"
     externalFacts := ["义务教育年限、是否属牧区或困难山区、是否设寄宿助学学校、当地财政是否困难及上级是否补助。"] },
   fun f =>
     let baseEdu := FactStatus.all [FactStatus.ofBool (decide (9 ≤ f.compulsoryYears)),
       f.promotesPutonghuaAndStandardChars, f.fiscalSupportForMinorityTextbooks]
     let boardingAndSubsidy :=
       f.pastoralOrDifficultMountainArea.not.or
         (f.boardingAndGrantSchoolsEstablished.and
           (f.localFinanceDifficult.not.or f.superiorFinanceSubsidized))
     (baseEdu, boardingAndSubsidy)⟩

theorem art37_nine_year_and_subsidy_trigger (y : Nat) (s p t : FactStatus) :
    (art37EthnicEducationAndSubsidy.expected ⟨y, .established, .established, .established, s, p, t⟩).2 = s ∧
    (art37EthnicEducationAndSubsidy.expected ⟨8, .negated, .established, .negated, s, .established, .established⟩).1 = .negated ∧
    (art37EthnicEducationAndSubsidy.expected ⟨9, .negated, .established, .negated, s, .established, .established⟩).1 = .established := by
  cases s <;> exact ⟨rfl, rfl, rfl⟩

theorem art37_ethnic_education_complete_iff (f : Art37EducationFacts) :
    ((art37EthnicEducationAndSubsidy.expected f).1 = .established ↔
      9 ≤ f.compulsoryYears ∧
      f.promotesPutonghuaAndStandardChars = .established ∧
      f.fiscalSupportForMinorityTextbooks = .established) ∧
    ((art37EthnicEducationAndSubsidy.expected f).2 = .established ↔
      f.pastoralOrDifficultMountainArea = .negated ∨
      (f.boardingAndGrantSchoolsEstablished = .established ∧
       (f.localFinanceDifficult = .negated ∨ f.superiorFinanceSubsidized = .established))) := by
  rcases f with ⟨y, pm, bg, lf, sf, pu, tb⟩
  constructor
  · by_cases hy : 9 ≤ y <;> cases pu <;> cases tb <;>
      simp [art37EthnicEducationAndSubsidy, hy, FactStatus.ofBool, FactStatus.all, FactStatus.and]
  · cases pm <;> cases bg <;> cases lf <;> cases sf <;>
      simp [art37EthnicEducationAndSubsidy, FactStatus.or, FactStatus.not, FactStatus.and]

/-- 第38条：自主发展民族文化事业、加大投入、收集整理翻译出版民族历史文化书籍及保护名胜古迹文物遗产。 -/
@[legal_model] def art38CultureAndHeritage : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 38) "2"
       "民族自治地方的自治机关组织、支持有关单位和部门收集、整理、翻译和出版民族历史文化书籍，保护民族的名胜古迹、珍贵文物和其他重要历史文化遗产，继承和发展优秀的民族传统文化。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 38) "1"
          "民族自治地方的自治机关自主地发展具有民族形式和民族特点的文学、艺术、新闻、出版、广播、电影、电视等民族文化事业，加大对文化事业的投入，加强文化设施建设，加快各项文化事业的发展。",
        .relatedProvision, "第1款规定自主发展民族文化事业与加大投入。"⟩]
     conclusion := "第38条兼含发展现代民族文化设施事业与收集出版民族古籍、保护历史文化遗产两重职责。"
     scopeNote := "两款职责并行核验。"
     externalFacts := ["文化事业建设投入情况及民族历史文化书籍与文物遗产保护情况。"] },
   fun developsCulturalUndertakings protectsHeritageAndBooks =>
     developsCulturalUndertakings.and protectsHeritageAndBooks⟩

theorem art38_culture_iff (d p : FactStatus) :
    art38CultureAndHeritage.expected d p = .established ↔ d = .established ∧ p = .established := by
  cases d <;> cases p <;> decide

/-- 第39条：自主决定本地方科学技术发展规划并普及科学技术知识。 -/
@[legal_model] def art39ScienceAndTech : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 39) "1"
       "民族自治地方的自治机关自主地决定本地方的科学技术发展规划，普及科学技术知识。"
     methods := [.literal]
     conclusion := "自治机关同时负责自主决定本地方科技发展规划与普及科技知识。"
     scopeNote := "须与国家科技发展总体要求协调。"
     externalFacts := ["本地科技规划制定情况及科技普及开展情况。"] },
   fun decidesLocalPlan popularizesScience => decidesLocalPlan.and popularizesScience⟩

theorem art39_science_iff (d p : FactStatus) :
    art39ScienceAndTech.expected d p = .established ↔ d = .established ∧ p = .established := by
  cases d <;> cases p <;> decide

/-- 第40条：医疗卫生事业发展规划、发展现代医药与民族传统医药、传染病地方病防控及妇幼保健。 -/
@[legal_model] def art40MedicalAndHealth :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 40) "1"
       "民族自治地方的自治机关，自主地决定本地方的医疗卫生事业的发展规划，发展现代医药和民族传统医药。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 40) "2"
          "民族自治地方的自治机关加强对传染病、地方病的预防控制工作和妇幼卫生保健，改善医疗卫生条件。",
        .relatedProvision, "第2款规定传染病地方病防控与妇幼保健。"⟩]
     conclusion := "自治机关须并行推进现代医药与民族传统医药发展，并加强传染病地方病防控与妇幼卫生保健。"
     scopeNote := "不得偏废现代医药或民族传统医药。"
     externalFacts := ["医疗规划实施、现代及传统医药发展、传染病地方病防控及妇幼保健事实。"] },
   fun developsModernAndTraditional controlsDiseases maternalChildHealth =>
     FactStatus.all [developsModernAndTraditional, controlsDiseases, maternalChildHealth]⟩

theorem art40_health_iff (m d mc : FactStatus) :
    art40MedicalAndHealth.expected m d mc = .established ↔
      m = .established ∧ d = .established ∧ mc = .established := by
  cases m <;> cases d <;> cases mc <;> decide

/-- 第41条：自主发展体育事业与开展民族传统体育活动以增强各族人民体质。 -/
@[legal_model] def art41SportsAutonomy : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 41) "1"
       "民族自治地方的自治机关自主地发展体育事业，开展民族传统体育活动，增强各族人民的体质。"
     methods := [.literal]
     conclusion := "自治机关自主发展一般体育事业并开展民族传统体育活动，共同服务增强各族人民体质目标。"
     scopeNote := "仅核验两项体育事业推进状态。"
     externalFacts := ["一般体育事业发展与民族传统体育活动开展情况。"] },
   fun developsSports holdsTraditionalSports => developsSports.and holdsTraditionalSports⟩

theorem art41_sports_iff (s t : FactStatus) :
    art41SportsAutonomy.expected s t = .established ↔ s = .established ∧ t = .established := by
  cases s <;> cases t <;> decide

/-- 第42条第1—2款：国内交流向自治区、自治州、自治县全部三级开放；
国外交流（依照国家规定）仅向自治区、自治州开放，**自治县被明文排除在第2款对外交流授权之外**。 -/
@[legal_model] def art42DomesticAndForeignExchange :
    LegalModel (ExchangeTier → Bool → FactStatus → FactStatus) :=
  ⟨{ source := art42ForeignEligibleList.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 42) "1"
          "民族自治地方的自治机关积极开展和其他地方的教育、科学技术、文化艺术、卫生、体育等方面的交流和协作。",
        .relatedProvision, "第1款规定全部民族自治地方积极开展国内交流协作。"⟩]
     conclusion := "国内交流协作覆盖三级自治地方；国外交流须依照国家规定且主体严格限定为自治区、自治州的自治机关，自治县不享有第42条第2款直接对外交流授权。"
     scopeNote := "自治县是否可通过上级安排参与外事活动由其他外事法规决定，本条第2款未予直接授权。"
     externalFacts := ["自治地方层级、是否属于国外交流、是否依照国家规定开展。"] },
   fun tier isForeign followsStateRules =>
     if isForeign then
       if art42ForeignEligibleList.expected.contains tier then followsStateRules else .negated
     else .established⟩

/-- 自治县对外交流排除定理：自治县在国内交流为已证实，但在第42条第2款国外交流上恒为否定；
自治区和自治州在遵循国家规定时均为已证实。 -/
theorem art42_county_excluded_from_foreign_exchange (s : FactStatus) :
    art42DomesticAndForeignExchange.expected .autonomousCounty false s = .established ∧
    art42DomesticAndForeignExchange.expected .autonomousCounty true s = .negated ∧
    art42DomesticAndForeignExchange.expected .autonomousRegion true .established = .established ∧
    art42DomesticAndForeignExchange.expected .autonomousPrefecture true .established = .established := by
  cases s <;> decide

theorem art42_domestic_and_foreign_exchange_complete_iff (t : ExchangeTier) (isF : Bool) (s : FactStatus) :
    art42DomesticAndForeignExchange.expected t isF s = .established ↔
      isF = false ∨ (t ≠ .autonomousCounty ∧ s = .established) := by
  cases t <;> cases isF <;> cases s <;> decide

/-- 第43条：根据法律规定制定管理流动人口的办法。 -/
@[legal_model] def art43FloatingPopulationMeasures : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 43) "1"
       "民族自治地方的自治机关根据法律规定，制定管理流动人口的办法。"
     methods := [.literal]
     conclusion := "制定流动人口管理办法须依据法律规定并在自治地方辖区范围内适用。"
     scopeNote := "不得创设违背上位法律的户籍或迁徙限制。"
     externalFacts := ["是否依据法律规定制定、是否适用于本自治地方辖区。"] },
   fun basedOnLaw withinLocalArea => basedOnLaw.and withinLocalArea⟩

theorem art43_floating_pop_iff (b w : FactStatus) :
    art43FloatingPopulationMeasures.expected b w = .established ↔
      b = .established ∧ w = .established := by
  cases b <;> cases w <;> decide

/-- 第44条：根据法律规定并结合本地方实际情况制定实行计划生育的办法。 -/
@[legal_model] def art44FamilyPlanningMeasures : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 44) "2"
       "民族自治地方的自治机关根据法律规定，结合本地方的实际情况，制定实行计划生育的办法。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 44) "1"
          "民族自治地方实行计划生育和优生优育，提高各民族人口素质。",
        .relatedProvision, "第1款确立优生优育与提高人口素质原则。"⟩]
     conclusion := "制定计划生育办法须同时遵循上位法律规定（含最新人口与计划生育法政策）并结合本地实际情况。"
     scopeNote := "随国家人口政策调整，本条“根据法律规定”动态衔接现行《人口与计划生育法》。"
     externalFacts := ["是否遵循现行法律规定、是否结合本地实际情况。"] },
   fun followsLaw fitsLocalReality => followsLaw.and fitsLocalReality⟩

theorem art44_family_planning_iff (l r : FactStatus) :
    art44FamilyPlanningMeasures.expected l r = .established ↔
      l = .established ∧ r = .established := by
  cases l <;> cases r <;> decide

/-- 第45条：保护和改善生活环境与生态环境，防治污染和其他公害。 -/
@[legal_model] def art45EnvironmentProtection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 45) "1"
       "民族自治地方的自治机关保护和改善生活环境和生态环境，防治污染和其他公害，实现人口、资源和环境的协调发展。"
     methods := [.literal]
     conclusion := "自治机关须同时履行保护改善生活环境、保护改善生态环境及防治污染和其他公害三项环境治理义务。"
     scopeNote := "开发建设者的普遍环保义务另见第66条第3款。"
     externalFacts := ["生活环境保护、生态环境保护及污染公害防治履职情况。"] },
   fun livingEnv ecologicalEnv pollutionControl =>
     FactStatus.all [livingEnv, ecologicalEnv, pollutionControl]⟩

theorem art45_environment_iff (l e p : FactStatus) :
    art45EnvironmentProtection.expected l e p = .established ↔
      l = .established ∧ e = .established ∧ p = .established := by
  cases l <;> cases e <;> cases p <;> decide

/-! ## 第46条与第47条：自治地方司法机关不对称体制与诉讼语言翻译保障 -/

/-- 第46条司法机关组织与上下级关系核验事实。 -/
@[legal_model] structure Art46JudicialFacts where
  organ : JudicialOrgan
  accountableToLocalCongressAndSc : FactStatus
  accountableToHigherProcuratorate : FactStatus
  higherRelation : HigherJudicialRelation
  leadershipIncludesAutonomousEthnic : FactStatus
  staffIncludesAutonomousEthnic : FactStatus
  deriving DecidableEq, Repr

/-- 第46条第1—3款核验：
- 法院：仅对本级人大及其常委会负责，受上级法院**监督**（不实行“领导”，不对上级法院负责）；
- 检察院：对本级人大及其常委会**并且**对上级人民检察院负责，受上级检察院**领导**；
- 两者领导成员与工作人员中均须有实行区域自治的民族的人员。 -/
@[legal_model] def art46JudicialAccountabilityAndStaffing :
    LegalModel (Art46JudicialFacts → FactStatus) :=
  ⟨{ source := art46JudicialOrganList.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨art46RelationList.reading.source, .relatedProvision, "第2款严格区分法院受上级“监督”与检察院受上级“领导”。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 46) "3"
          "民族自治地方的人民法院和人民检察院的领导成员和工作人员中，应当有实行区域自治的民族的人员。",
        .relatedProvision, "第3款要求领导成员与工作人员均配备实行区域自治的民族人员。"⟩]
     conclusion := "法院实行本级负责 + 上级监督体制；检察院实行双重负责 + 上级领导体制；且两院领导成员和工作人员两类群体均须有实行区域自治的民族人员。"
     scopeNote := "领导成员与工作人员缺一未配备即不完整符合第3款。"
     externalFacts := ["机关类别、负责对象、上下级关系模式及领导成员/工作人员民族配备事实。"] },
   fun f =>
     let governanceOk :=
       match f.organ with
       | .peoplesCourt =>
         f.accountableToLocalCongressAndSc.and (FactStatus.ofBool (decide (f.higherRelation = .supervision)))
       | .peoplesProcuratorate =>
         FactStatus.all [f.accountableToLocalCongressAndSc, f.accountableToHigherProcuratorate,
           FactStatus.ofBool (decide (f.higherRelation = .leadership))]
     FactStatus.all [governanceOk, f.leadershipIncludesAutonomousEthnic, f.staffIncludesAutonomousEthnic]⟩

/-- 法院“监督”与检察院“领导”及双重负责不对称定理。 -/
theorem art46_court_vs_procuratorate_asymmetry (hp : FactStatus) :
    art46JudicialAccountabilityAndStaffing.expected
      ⟨.peoplesCourt, .established, hp, .leadership, .established, .established⟩ = .negated ∧
    art46JudicialAccountabilityAndStaffing.expected
      ⟨.peoplesCourt, .established, .negated, .supervision, .established, .established⟩ = .established ∧
    art46JudicialAccountabilityAndStaffing.expected
      ⟨.peoplesProcuratorate, .established, .negated, .leadership, .established, .established⟩ = .negated ∧
    art46JudicialAccountabilityAndStaffing.expected
      ⟨.peoplesProcuratorate, .established, .established, .supervision, .established, .established⟩ = .negated ∧
    art46JudicialAccountabilityAndStaffing.expected
      ⟨.peoplesProcuratorate, .established, .established, .leadership, .established, .established⟩ = .established := by
  cases hp <;> decide

theorem art46_judicial_accountability_complete_iff (f : Art46JudicialFacts) :
    art46JudicialAccountabilityAndStaffing.expected f = .established ↔
      f.accountableToLocalCongressAndSc = .established ∧
      f.leadershipIncludesAutonomousEthnic = .established ∧
      f.staffIncludesAutonomousEthnic = .established ∧
      ((f.organ = .peoplesCourt ∧ f.higherRelation = .supervision) ∨
       (f.organ = .peoplesProcuratorate ∧
        f.accountableToHigherProcuratorate = .established ∧
        f.higherRelation = .leadership)) := by
  rcases f with ⟨o, al, ah, hr, le, st⟩
  cases o <;> cases al <;> cases ah <;> cases hr <;> cases le <;> cases st <;> decide

/-- 第47条司法语言与强制翻译保障核验事实。 -/
@[legal_model] structure Art47LitigationLanguageFacts where
  usesLocalCommonLanguage : FactStatus
  bilingualStaffReasonablyEquipped : FactStatus
  participantNotProficientInLocalLanguage : FactStatus
  translationProvided : FactStatus
  citizenOwnEthnicLanguageGuaranteed : FactStatus
  deriving DecidableEq, Repr

/-- 第47条：当地通用语言审理检察、合理配备双语人员、对不通晓当地通用语言文字的诉讼参与人强制提供翻译、保障本民族语言诉讼权。 -/
@[legal_model] def art47JudicialLanguageAndTranslation :
    LegalModel (Art47LitigationLanguageFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 47) "1"
       "民族自治地方的人民法院和人民检察院应当用当地通用的语言审理和检察案件，并合理配备通晓当地通用的少数民族语言文字的人员。对于不通晓当地通用的语言文字的诉讼参与人，应当为他们提供翻译。法律文书应当根据实际需要，使用当地通用的一种或者几种文字。保障各民族公民都有使用本民族语言文字进行诉讼的权利。"
     methods := [.literal]
     conclusion := "对不通晓当地通用语言文字的诉讼参与人，提供翻译系绝对强制程序保障；同时须落实当地通用语言办案、合理配备双语人员及保障各民族公民使用本民族语言诉讼权。"
     scopeNote := "不通晓当地通用语言文字而未提供翻译的，直接构成程序违法。"
     externalFacts := ["办案用语、双语人员配备、诉讼参与人语言熟练度、是否提供翻译及本民族语言诉讼权保障情况。"] },
   fun f =>
     let translationOk := f.participantNotProficientInLocalLanguage.not.or f.translationProvided
     FactStatus.all [f.usesLocalCommonLanguage, f.bilingualStaffReasonablyEquipped,
       translationOk, f.citizenOwnEthnicLanguageGuaranteed]⟩

theorem art47_missing_translation_breaches (u b c : FactStatus) :
    art47JudicialLanguageAndTranslation.expected ⟨u, b, .established, .negated, c⟩ = .negated := by
  cases u <;> cases b <;> cases c <;> decide

theorem art47_judicial_language_complete_iff (f : Art47LitigationLanguageFacts) :
    art47JudicialLanguageAndTranslation.expected f = .established ↔
      f.usesLocalCommonLanguage = .established ∧
      f.bilingualStaffReasonablyEquipped = .established ∧
      (f.participantNotProficientInLocalLanguage = .negated ∨ f.translationProvided = .established) ∧
      f.citizenOwnEthnicLanguageGuaranteed = .established := by
  rcases f with ⟨u, b, p, t, c⟩
  cases u <;> cases b <;> cases p <;> cases t <;> cases c <;> decide

/-! ## 第48—53条：自治地方内民族关系、双语奖励阈值与特殊问题强制协商 -/

/-- 第48条：保障本地方内各民族平等权利并团结各民族干部群众共同建设。 -/
@[legal_model] def art48EqualRightsAndUnity : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 48) "1"
       "民族自治地方的自治机关保障本地方内各民族都享有平等权利。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 48) "2"
          "民族自治地方的自治机关团结各民族的干部和群众，充分调动他们的积极性，共同建设民族自治地方。",
        .relatedProvision, "第2款规定团结各民族干部和群众共同建设。"⟩]
     conclusion := "保障本地方各民族平等权利与团结各民族干部群众两项义务并行。"
     scopeNote := "涵盖本地方内全部民族。"
     externalFacts := ["平等权利保障情况与民族团结动员情况。"] },
   fun equalRights unitedConstruction => equalRights.and unitedConstruction⟩

theorem art48_equal_rights_iff (e u : FactStatus) :
    art48EqualRightsAndUnity.expected e u = .established ↔ e = .established ∧ u = .established := by
  cases e <;> cases u <;> decide

/-- 第49条第2款：民族自治地方国家工作人员熟练使用两种以上（`2 ≤ n`）当地通用语言文字的，应当予以奖励。 -/
@[legal_model] def art49BilingualRewardThreshold :
    LegalModel (FactStatus → Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 49) "2"
       "民族自治地方的国家工作人员，能够熟练使用两种以上当地通用的语言文字的，应当予以奖励。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 49) "1"
          "民族自治地方的自治机关教育和鼓励各民族的干部互相学习语言文字。汉族干部要学习当地少数民族的语言文字，少数民族干部在学习、使用本民族语言文字的同时，也要学习全国通用的普通话和规范汉字。",
        .relatedProvision, "第1款规定各民族干部互相学习语言文字。"⟩]
     conclusion := "“两种以上”含本数（即熟练掌握的当地通用语言文字种数 `2 ≤ n`）；具备民族自治地方国家工作人员身份且达到2种及以上者触发应当予以奖励的法定后果。"
     scopeNote := "仅掌握0种或1种当地通用语言文字不触发本款强制奖励义务。"
     externalFacts := ["是否属民族自治地方国家工作人员、熟练使用的当地通用语言文字种数。"] },
   fun isLocalStateFunctionary proficientLocalLanguages =>
     isLocalStateFunctionary.and (FactStatus.ofBool (decide (2 ≤ proficientLocalLanguages)))⟩

/-- 双语奖励精确边界定理：0种、1种不达标，2种、3种达标。 -/
theorem art49_bilingual_threshold_iff (s : FactStatus) (n : Nat) :
    art49BilingualRewardThreshold.expected s n = .established ↔
      s = .established ∧ 2 ≤ n := by
  by_cases h : 2 ≤ n <;> cases s <;> simp [art49BilingualRewardThreshold, h, FactStatus.ofBool, FactStatus.and]

example : [0, 1, 2, 3].map (art49BilingualRewardThreshold.expected .established) =
    [.negated, .negated, .established, .established] := by decide

/-- 第50条：帮助本地方其他聚居少数民族建制、帮助各民族发展各项事业、照顾散居民族特点和需要。 -/
@[legal_model] def art50NestedAndScatteredMinorities :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 50) "3"
       "民族自治地方的自治机关照顾本地方散居民族的特点和需要。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 50) "1"
          "民族自治地方的自治机关帮助聚居在本地方的其他少数民族，建立相应的自治地方或者民族乡。",
        .relatedProvision, "第1款规定帮助其他聚居少数民族建制。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 50) "2"
          "民族自治地方的自治机关帮助本地方各民族发展经济、教育、科学技术、文化、卫生、体育事业。",
        .relatedProvision, "第2款规定帮助各民族发展经济社会文化各项事业。"⟩]
     conclusion := "自治机关同时兼顾区内其他聚居少数民族建制、各民族共同发展与散居民族特点照顾三项职责。"
     scopeNote := "兼顾聚居与散居两类非自治主体民族。"
     externalFacts := ["帮助嵌套建制、促进各民族共同发展与照顾散居民族实施情况。"] },
   fun helpsNested helpsAllDev caresScattered => FactStatus.all [helpsNested, helpsAllDev, caresScattered]⟩

theorem art50_three_duties_iff (a b c : FactStatus) :
    art50NestedAndScatteredMinorities.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第51条：处理涉及本地方各民族的特殊问题时，必须与他们的代表充分协商、尊重他们的意见。 -/
@[legal_model] def art51MandatoryEthnicConsultation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 51) "1"
       "民族自治地方的自治机关在处理涉及本地方各民族的特殊问题的时候，必须与他们的代表充分协商，尊重他们的意见。"
     methods := [.literal]
     conclusion := "只要处理涉及本地方各民族的特殊问题，就必须同时做到与相关民族代表充分协商并尊重其意见，不得单方绕过协商。"
     scopeNote := "一般非涉民族特殊问题不触发本条特别协商义务。"
     externalFacts := ["是否涉及本地方各民族特殊问题、是否与代表充分协商、是否尊重其意见。"] },
   fun involvesSpecialEthnicIssue fullyConsultedReps respectedOpinions =>
     involvesSpecialEthnicIssue.not.or (fullyConsultedReps.and respectedOpinions)⟩

theorem art51_special_issue_requires_consultation (c r : FactStatus) :
    art51MandatoryEthnicConsultation.expected .established c r = .established ↔
      c = .established ∧ r = .established := by
  cases c <;> cases r <;> decide

theorem art51_mandatory_ethnic_consultation_complete_iff (s c r : FactStatus) :
    art51MandatoryEthnicConsultation.expected s c r = .established ↔
      s = .negated ∨ (c = .established ∧ r = .established) := by
  cases s <;> cases c <;> cases r <;> decide

/-- 第52条：保障本地方内各民族公民享有宪法规定的公民权利并教育其履行公民应尽义务。 -/
@[legal_model] def art52CitizenRightsAndDuties : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 52) "1"
       "民族自治地方的自治机关保障本地方内各民族公民都享有宪法规定的公民权利，并且教育他们履行公民应尽的义务。"
     methods := [.literal]
     conclusion := "权利保障与义务教育并重，适用于本地方全部民族公民。"
     scopeNote := "仅核验两项义务并行状态。"
     externalFacts := ["宪法公民权利保障与公民义务教育落实情况。"] },
   fun guaranteesRights educatesDuties => guaranteesRights.and educatesDuties⟩

theorem art52_citizen_rights_iff (r d : FactStatus) :
    art52CitizenRightsAndDuties.expected r d = .established ↔ r = .established ∧ d = .established := by
  cases r <;> cases d <;> decide

/-- 第53条：公德、爱国主义与民族政策教育及促进各民族互信互学互助互敬。 -/
@[legal_model] def art53CivicAndUnityEducation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 53) "1"
       "民族自治地方的自治机关提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德，对本地方内各民族公民进行爱国主义、共产主义和民族政策的教育。教育各民族的干部和群众互相信任，互相学习，互相帮助，互相尊重语言文字、风俗习惯和宗教信仰，共同维护国家的统一和各民族的团结。"
     methods := [.literal]
     conclusion := "自治机关须开展公德、爱国主义与民族政策教育，并推动各民族在语言文字、风俗习惯与宗教信仰上互相尊重。"
     scopeNote := "仅形式化本条两层教育职责的并行满足。"
     externalFacts := ["公德与民族政策教育开展情况及相互尊重团结教育情况。"] },
   fun policyEducation mutualRespectEducation => policyEducation.and mutualRespectEducation⟩

theorem art53_education_iff (p m : FactStatus) :
    art53CivicAndUnityEducation.expected p m = .established ↔ p = .established ∧ m = .established := by
  cases p <;> cases m <;> decide

end CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.AutonomySocialJudicialRelations
