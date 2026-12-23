import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公共文化服务保障法》设施变更与公众使用
2016年通过，2017-03-01施行。https://zwgk.mct.gov.cn/zfxxgkml/zcfg/fl/202012/t20201204_905423.html
第15、16、19条核选址、用地和设施，第28、29条核服务供给，第61、62条分查管理单位责任。
每次核同一对象、同一事项。相互抵触的证据在对应事实处记未定。
-/

namespace CnLaw.Semantics.PublicCulture.FacilityAccess
open CnLaw CnLaw.Organization

@[legal_auxiliary "化简三值析取的确证条件"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_model] def siting : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ 15 "2"
       "公共文化设施的选址，应当征求公众意见，符合公共文化设施的功能和特点，有利于发挥其作用。"
     methods := [.literal]
     conclusion := "征求意见与两项实质要求并列，不能相互替代。"
     scopeNote := "仅查公共文化设施选址，不要求公众一致同意。"
     externalFacts := ["是否征求公众意见、是否符合功能和特点、是否有利于发挥作用。"] },
   fun consulted fits useful => consulted.and (fits.and useful)⟩

theorem siting_iff (c f u : FactStatus) :
    siting.expected c f u = .established ↔
      c = .established ∧ f = .established ∧ u = .established := by
  simp only [siting, FactStatus.and_eq_established_iff]

/-- 同一对象调整前后的面积按同一精确单位换算为整数，任一面积缺证则整对缺证。 -/
@[legal_auxiliary "比较同量纲整数对，比较对象与法定标准由调用方指定"]
private def noDecrease : Option (Nat × Nat) → FactStatus
  | none => .undetermined
  | some (old, current) => .ofBool (decide (old ≤ current))

/-- 分别返回特殊情况引起的重新确定义务未履行、已调整土地的面积要求满足情况。 -/
@[legal_model] def land :
    LegalModel (FactStatus → FactStatus → Option (Nat × Nat) → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ 16 "2"
       "因特殊情况需要调整公共文化设施建设用地的，应当重新确定建设用地。调整后的公共文化设施建设用地不得少于原有面积。"
     methods := [.literal]
     conclusion := "特殊情况需要调整即应重新确定用地，调整后的面积允许持平。"
     scopeNote := "第二项只核调整前后用地面积，不据此推定调整获批。"
     externalFacts := ["因特殊情况需要调整、已重新确定、调整前后用地面积。"] },
   fun need reassigned areas => (need.and reassigned.not, noDecrease areas)⟩

theorem land_limits (n : Nat) (need r : FactStatus) :
    (land.expected need r (some (n+1, n))).2 = .negated ∧
    (land.expected need r (some (n, n))).2 = .established ∧
    (land.expected need r (some (n, n+1))).2 = .established ∧
    (land.expected need r none).2 = .undetermined := by
  simp [land, noDecrease, FactStatus.ofBool, show ¬ n + 1 ≤ n by omega]

theorem area_cannot_replace_redesignation (n m : Nat) (h : n ≤ m) :
    land.expected .established .negated (some (n,m)) = (.established, .established) := by
  simp [land, noDecrease, h, FactStatus.ofBool, FactStatus.and, FactStatus.not]

/-- 核对第一款后两项禁令。商业用途与公共文化服务的关联独立取证。 -/
@[legal_model] def misuse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ 19 "1"
       "不得侵占、挪用公共文化设施，不得将公共文化设施用于与公共文化服务无关的商业经营活动。"
     methods := [.literal]
     conclusion := "侵占或挪用独立命中。商业经营还要查与公共文化服务无关。"
     scopeNote := "任何单位和个人。未命中这两项不授予经营许可。"
     externalFacts := ["侵占、挪用、商业经营及经营与公共文化服务的关联。"] },
   fun occupied diverted business related =>
     (occupied.or diverted).or (business.and related.not)⟩

theorem business_distinction (r : FactStatus) :
    misuse.expected .negated .negated .established r = r.not ∧
    misuse.expected .negated .established .established r = .established := by
  cases r <;> decide

/-- 三项均指因城乡建设确有必要，不从实际发生倒推必要性。 -/
@[legal_model] def rebuildDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ 19 "2"
       "因城乡建设确需拆除公共文化设施，或者改变其功能、用途的，应当依照有关法律、行政法规的规定重建、改建，并坚持先建设后拆除或者建设拆除同时进行的原则。"
     methods := [.literal]
     conclusion := "拆除、改变功能、改变用途均可触发依法重建、改建义务。"
     scopeNote := "不推定已获许可，未拆除时不虚构拆除时点。"
     externalFacts := ["城乡建设中拆除、改变功能、改变用途各自的确需事实。"] },
   fun demolition functionChange useChange => demolition.or (functionChange.or useChange)⟩

theorem duty_iff (d f u : FactStatus) :
    rebuildDuty.expected d f u = .established ↔
      d = .established ∨ f = .established ∨ u = .established := by
  simp only [rebuildDuty, either]

/-- 对同一次实际拆除，授权和城乡建设必要性分别查证。 -/
@[legal_model] def demolitionCheck : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ 19 "1"
       "任何单位和个人不得擅自拆除公共文化设施，"
     methods := [.literal]
     supporting := [⟨rebuildDuty.reading.source, .relatedProvision, "核对拆除本身触发的重建、改建义务。"⟩]
     conclusion := "擅自拆除禁令与重建改建义务各有依据，确需拆除不等于已有授权。"
     scopeNote := "只看拆除路径，不判其他改动、审批程序或责任。"
     externalFacts := ["是否具备拆除所需的合法授权、城乡建设确需拆除。"] },
   fun authorized need =>
     (authorized.not, rebuildDuty.expected need .negated .negated)⟩

theorem necessity_not_authorization (a : FactStatus) :
    demolitionCheck.expected a .established = (a.not, .established) ∧
    demolitionCheck.expected .negated a = (.established, a) := by
  cases a <;> decide

/-- 在确需拆除的项目中，lt 表示先建后拆，eq 表示同时进行，gt 表示先拆后建。
这是对施工过程的核定，不以同日开工替代同时进行。 -/
@[legal_model] def sequenceCheck : LegalModel (FactStatus → Option Ordering → FactStatus) :=
  ⟨{ source := rebuildDuty.reading.source
     methods := [.literal]
     conclusion := "依法重建或改建与工序原则须同时满足，先拆后建不符合该原则。"
     scopeNote := "仅查有拆除的工程，不评判审批效力。"
     externalFacts := ["依有关法律、行政法规重建或改建的履行事实与施工先后关系。"] },
   fun built order => built.and (match order with
     | some .lt | some .eq => .established
     | some .gt => .negated
     | none => .undetermined)⟩

theorem sequence_cases (b : FactStatus) :
    sequenceCheck.expected b (some .lt) = b ∧ sequenceCheck.expected b (some .eq) = b ∧
    sequenceCheck.expected b (some .gt) = .negated ∧
    sequenceCheck.expected b none = (if b = .negated then .negated else .undetermined) := by
  cases b <;> decide

/-- 返回明列两项是否达标及连同其他适用指标的结果。 -/
@[legal_model] def quality :
    LegalModel (Option (Nat × Nat) → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ 19 "2"
       "重建、改建的公共文化设施的设施配置标准、建筑面积等不得降低。"
     methods := [.literal]
     conclusion := "建筑面积允许相等。配置标准不得以面积增加抵销，等字所及其他指标另核。"
     scopeNote := "重建、改建均查，不以用地面积代替建筑面积。"
     externalFacts := ["建筑面积对、配置标准未降低、其余适用指标均未降低。"] },
   fun areas equipment others =>
     let named := (noDecrease areas).and equipment
     (named, named.and others)⟩

theorem floor_limits (n : Nat) (other : FactStatus) :
    quality.expected (some (n+1,n)) .established other = (.negated,.negated) ∧
    quality.expected (some (n,n)) .established other = (.established,other) ∧
    quality.expected (some (n,n+1)) .negated other = (.negated,.negated) := by
  cases other <;> simp [quality, noDecrease, FactStatus.ofBool, FactStatus.and,
    show ¬ n + 1 ≤ n by omega]

theorem missing_floor (e o : FactStatus) :
    (quality.expected none e o).2 =
      (if e = .negated ∨ o = .negated then .negated else .undetermined) := by
  cases e <;> cases o <;> decide

/-- 主体资格指设区的市级或县级地方人民政府。按同一行政区域核对两级标准和履行环节。 -/
@[legal_model] structure Catalogue where
  competent : FactStatus
  nationalGuidance : FactStatus
  provincialStandard : FactStatus
  localConditions : FactStatus
  formulated : FactStatus
  published : FactStatus
  implementationOrganized : FactStatus

@[legal_model] def catalogueCheck : LegalModel (Catalogue → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ 28 "1"
       "设区的市级、县级地方人民政府应当根据国家基本公共文化服务指导标准和省、自治区、直辖市基本公共文化服务实施标准，结合当地实际，制定公布本行政区域公共文化服务目录并组织实施。"
     methods := [.literal]
     conclusion := "国家指导标准和省级实施标准均为依据，还须结合当地实际。制定、公布、组织实施缺一不可。"
     scopeNote := "主体不符或未核定时不评价履行，不推定其他政府免责。"
     externalFacts := ["政府层级和辖区、两级标准适用、当地实际及三个履行环节。"] },
   fun c => if c.competent = .established then
     (c.nationalGuidance.and (c.provincialStandard.and c.localConditions)).and
       (c.formulated.and (c.published.and c.implementationOrganized))
   else .undetermined⟩

theorem catalogue_iff (c : Catalogue) :
    catalogueCheck.expected c = .established ↔ c.competent = .established ∧
      (c.nationalGuidance = .established ∧ c.provincialStandard = .established ∧
       c.localConditions = .established) ∧ c.formulated = .established ∧
       c.published = .established ∧ c.implementationOrganized = .established := by
  unfold catalogueCheck
  dsimp
  split <;> simp_all [FactStatus.and_eq_established_iff]

theorem catalogue_scope (c : Catalogue) (h : c.competent ≠ .established) :
    catalogueCheck.expected c = .undetermined := by simp [catalogueCheck, h]

/-- 第29条明列的服务类别，不封闭“等”的范围。 -/
@[legal_model, legal_non_action] inductive Service where
  | performance | exhibition | cinema | broadcast | reading | artsTraining
  deriving DecidableEq, Repr

@[legal_model] def namedServices : LegalModel (List Service) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ 29 "1"
       "创造条件向公众提供免费或者优惠的文艺演出、陈列展览、电影放映、广播电视节目收听收看、阅读服务、艺术培训等"
     methods := [.literal]
     conclusion := "列出明确提到的服务类型，广播电视节目收听收看作为一类。"
     scopeNote := "仅列明示实例，未列明服务须另核。" },
   [.performance, .exhibition, .cinema, .broadcast, .reading, .artsTraining]⟩

@[legal_model] def serviceTerms : LegalModel.EnumerationMapping namedServices :=
  { entries := [("文艺演出", [.performance]), ("陈列展览", [.exhibition]),
      ("电影放映", [.cinema]), ("广播电视节目收听收看", [.broadcast]),
      ("阅读服务", [.reading]), ("艺术培训", [.artsTraining])] }

/-- 分别核查服务完善、免费或优惠供给的条件及公众文化活动支持。 -/
@[legal_model] structure ProvisionFacts where
  publicInterestUnit : FactStatus
  improvedProjects : FactStatus
  enrichedContent : FactStatus
  enabledFree : FactStatus
  enabledConcession : FactStatus
  supportedActivities : FactStatus

@[legal_model] def provisionCheck : LegalModel (ProvisionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ 29 "1"
       "公益性文化单位应当完善服务项目、丰富服务内容，创造条件向公众提供免费或者优惠的文艺演出、陈列展览、电影放映、广播电视节目收听收看、阅读服务、艺术培训等，并为公众开展文化活动提供支持和帮助。"
     methods := [.literal]
     conclusion := "创造免费或优惠供给条件可择一满足，完善项目、丰富内容和提供支持帮助仍须核对。"
     scopeNote := "按公益性文化单位的整体服务核对，不要求每项免费，不推定收费合法。"
     externalFacts := ["单位性质、服务改进、面向公众的两种供给条件及活动支持帮助。"] },
   fun p => if p.publicInterestUnit = .established then
     (p.improvedProjects.and p.enrichedContent).and
       ((p.enabledFree.or p.enabledConcession).and p.supportedActivities)
   else .undetermined⟩

theorem provision_iff (p : ProvisionFacts) :
    provisionCheck.expected p = .established ↔ p.publicInterestUnit = .established ∧
      (p.improvedProjects = .established ∧ p.enrichedContent = .established) ∧
      (p.enabledFree = .established ∨ p.enabledConcession = .established) ∧
      p.supportedActivities = .established := by
  unfold provisionCheck
  dsimp
  split <;> simp_all [FactStatus.and_eq_established_iff, either]

/-- 第61条前两项均为已按适用规定认定的违反事实。严重后果须由本次违反造成。 -/
@[legal_model] structure AccessCase where
  manager : FactStatus
  openingBreach : FactStatus
  disclosureBreach : FactStatus
  seriousResult : FactStatus
  directlyResponsible : FactStatus

/-- 返回主管部门责令限期改正的条件和所查人员依法受处分的条件。 -/
@[legal_model] def access : LegalModel (AccessCase → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ 61 "1"
       "违反本法规定，公共文化设施管理单位有下列情形之一的，由其主管部门责令限期改正；造成严重后果的，对直接负责的主管人员和其他直接责任人员，依法给予处分："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 61 "1.1"
       "（一）未按照规定对公众开放的；", .relatedProvision, "开放违规。"⟩,
       ⟨.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 61 "1.2"
       "（二）未公示服务项目、开放时间等事项的；", .relatedProvision, "公示违规。"⟩]
     conclusion := "两项任一违反即可责令限期改正，个人处分另须严重后果与直接责任。"
     scopeNote := "只核前两项，不推定第三、四项不成立。"
     externalFacts := ["管理单位身份、开放与公示违规、因果关系和严重程度、直接负责的主管人员或其他直接责任人员身份。"] },
   fun c => if c.manager = .established then
     let breach := c.openingBreach.or c.disclosureBreach
     (breach, breach.and (c.seriousResult.and c.directlyResponsible))
   else (.undetermined, .undetermined)⟩

theorem discipline_iff (c : AccessCase) :
    (access.expected c).2 = .established ↔ c.manager = .established ∧
      (c.openingBreach = .established ∨ c.disclosureBreach = .established) ∧
      c.seriousResult = .established ∧ c.directlyResponsible = .established := by
  unfold access
  dsimp
  split <;> simp_all [FactStatus.and_eq_established_iff, either]

theorem correction_without_discipline (o r : FactStatus) :
    access.expected ⟨.established,o,.established,.negated,r⟩ =
      (.established,.negated) := by
  cases o <;> cases r <;> decide

/-- 免费义务须独立查明。只返回第二项行为条件，不运算罚款档次。 -/
@[legal_model] def feeBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ 62 "1.2"
       "（二）对应当免费开放的公共文化设施收费或者变相收费的；"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 62 "1"
       "违反本法规定，公共文化设施管理单位有下列行为之一的，", .relatedProvision, "限定违法主体。"⟩]
     conclusion := "应当免费开放与直接或变相收费须同时成立。"
     scopeNote := "限公共文化设施管理单位。未命中该项不推定收费获准。"
     externalFacts := ["管理单位身份、本次开放的强制免费依据、直接收费、变相收费。"] },
   fun manager mandatory direct hidden =>
     if manager = .established then mandatory.and (direct.or hidden) else .undetermined⟩

theorem fee_iff (m f d h : FactStatus) :
    feeBreach.expected m f d h = .established ↔ m = .established ∧
      f = .established ∧ (d = .established ∨ h = .established) := by
  unfold feeBreach
  dsimp
  split <;> simp_all [FactStatus.and_eq_established_iff, either]

theorem manager_scope (c : AccessCase) (h : c.manager ≠ .established) (f d i : FactStatus) :
    access.expected c = (.undetermined,.undetermined) ∧
    feeBreach.expected c.manager f d i = .undetermined := by
  simp [access, feeBreach, h]

/-- 纵已为优惠供给创造条件，也不能据此排除应免费设施变相收费。 -/
theorem concession_not_defence (d : FactStatus) :
    provisionCheck.expected ⟨.established,.established,.established,.negated,
      .established,.established⟩ = .established ∧
    feeBreach.expected .established .established d .established = .established ∧
    feeBreach.expected .established .undetermined d .established = .undetermined := by
  cases d <;> decide

example : catalogueCheck.expected ⟨.established,.established,.established,.established,
    .established,.established,.negated⟩ = .negated := by decide

example : quality.expected (some (100,101)) .established .undetermined =
    (.established,.undetermined) := by decide

-- 固定主引与辅引的位置，防止改动条号后计算结果不变而漏检。
example :
    [siting.reading, land.reading, misuse.reading, rebuildDuty.reading,
     demolitionCheck.reading, sequenceCheck.reading, quality.reading, catalogueCheck.reading,
     namedServices.reading, provisionCheck.reading, access.reading, feeBreach.reading].flatMap
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun s => (s.provision.article, s.provision.paragraph))) =
    [(15,"2"), (16,"2"), (19,"1"), (19,"2"), (19,"1"), (19,"2"), (19,"2"),
     (19,"2"), (28,"1"), (29,"1"), (29,"1"), (61,"1"), (61,"1.1"), (61,"1.2"),
     (62,"1.2"), (62,"1")] := by rfl

/-! ### 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive FacilityAccessClause where
  | art15Para1UrbanPlanning
  | art15Para2SitingConsult
  | art16Para1LandPlanning
  | art16Para2NoOccupyLand
  | art16Para2LandReassign
  | art16Para3ResidentialFacilities
  | art19Para1ProhibitedActs
  | art19Para2RebuildPrinciple
  | art28Para1ServiceCatalogue
  | art29Para1PublicInterestUnit
  | art29Para2CommercialUnitEncouragement
  | art61Para1PenaltyStem
  | art61Item1OpeningBreach
  | art61Item2DisclosureBreach
  | art61Item3SafetySystem
  | art61Item4ManagementLoss
  | art62Para1PenaltyStem
  | art62Item1ImproperService
  | art62Item2IllegalFee
  | art62Item3FeeMisuse
  deriving DecidableEq

@[legal_model] def art15Para1Model : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 15 "1"
    "县级以上地方人民政府应当将公共文化设施建设纳入本级城乡规划，根据国家基本公共文化服务指导标准、省级基本公共文化服务实施标准，结合当地经济社会发展水平、人口状况、环境条件、文化特色，合理确定公共文化设施的种类、数量、规模以及布局，形成场馆服务、流动服务和数字服务相结合的公共文化设施网络。").literalModel
    "县级以上地方人民政府将公共文化设施建设纳入城乡规划并合理确定布局网络。"
    "仅核对第 15 条第 1 款。"
    [.art15Para1UrbanPlanning]
@[legal_model] def art15Para1Map : LegalModel.EnumerationMapping art15Para1Model :=
  art15Para1Model.mapSingleExplicit
    "县级以上地方人民政府应当将公共文化设施建设纳入本级城乡规划，根据国家基本公共文化服务指导标准、省级基本公共文化服务实施标准，结合当地经济社会发展水平、人口状况、环境条件、文化特色，合理确定公共文化设施的种类、数量、规模以及布局，形成场馆服务、流动服务和数字服务相结合的公共文化设施网络"
    [.art15Para1UrbanPlanning]
@[norm_projection] def art15Para1Projection : LegalModel.EnumerationProjection art15Para1Model :=
  art15Para1Map.statement .duty "县级以上地方人民政府"
    (decode := art15Para1Map.decodeExact
      "将公共文化设施建设纳入本级城乡规划，根据国家基本公共文化服务指导标准、省级基本公共文化服务实施标准，结合当地经济社会发展水平、人口状况、环境条件、文化特色，合理确定公共文化设施的种类、数量、规模以及布局，形成场馆服务、流动服务和数字服务相结合的公共文化设施网络"
      "县级以上地方人民政府应当将公共文化设施建设纳入本级城乡规划，根据国家基本公共文化服务指导标准、省级基本公共文化服务实施标准，结合当地经济社会发展水平、人口状况、环境条件、文化特色，合理确定公共文化设施的种类、数量、规模以及布局，形成场馆服务、流动服务和数字服务相结合的公共文化设施网络")

@[legal_model] def art15Para2Model : LegalModel (List FacilityAccessClause) :=
  siting.reading.source.literalModel
    "公共文化设施选址须征求公众意见并符合功能特点有利于发挥作用。"
    "仅核对第 15 条第 2 款。"
    [.art15Para2SitingConsult]
@[legal_model] def art15Para2Map : LegalModel.EnumerationMapping art15Para2Model :=
  art15Para2Model.mapSingleExplicit "公共文化设施的选址，应当征求公众意见，符合公共文化设施的功能和特点，有利于发挥其作用" [.art15Para2SitingConsult]
@[norm_projection] def art15Para2Projection : LegalModel.EnumerationProjection art15Para2Model :=
  art15Para2Map.statement .duty "公共文化设施的选址"
    (decode := art15Para2Map.decodeExact
      "征求公众意见，符合公共文化设施的功能和特点，有利于发挥其作用"
      "公共文化设施的选址，应当征求公众意见，符合公共文化设施的功能和特点，有利于发挥其作用")

@[legal_model] def art16Para1Model : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 16 "1"
    "公共文化设施的建设用地，应当符合土地利用总体规划和城乡规划，并依照法定程序审批。").literalModel
    "公共文化设施建设用地须符合两类规划并依法审批。"
    "仅核对第 16 条第 1 款。"
    [.art16Para1LandPlanning]
@[legal_model] def art16Para1Map : LegalModel.EnumerationMapping art16Para1Model :=
  art16Para1Model.mapSingleExplicit "公共文化设施的建设用地，应当符合土地利用总体规划和城乡规划，并依照法定程序审批" [.art16Para1LandPlanning]
@[norm_projection] def art16Para1Projection : LegalModel.EnumerationProjection art16Para1Model :=
  art16Para1Map.statement .duty "公共文化设施的建设用地"
    (decode := art16Para1Map.decodeExact
      "符合土地利用总体规划和城乡规划，并依照法定程序审批"
      "公共文化设施的建设用地，应当符合土地利用总体规划和城乡规划，并依照法定程序审批")

@[legal_model] def art16Para2NoOccupyModel : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 16 "2"
    "任何单位和个人不得侵占公共文化设施建设用地或者擅自改变其用途。").literalModel
    "禁止任何单位和个人侵占公共文化设施建设用地或擅自改变用途。"
    "仅核对第 16 条第 2 款第 1 句。"
    [.art16Para2NoOccupyLand]
@[legal_model] def art16Para2NoOccupyMap : LegalModel.EnumerationMapping art16Para2NoOccupyModel :=
  art16Para2NoOccupyModel.mapSingleExplicit "任何单位和个人不得侵占公共文化设施建设用地或者擅自改变其用途" [.art16Para2NoOccupyLand]
@[norm_projection] def art16Para2NoOccupyProjection : LegalModel.EnumerationProjection art16Para2NoOccupyModel :=
  art16Para2NoOccupyMap.statement .prohibition "任何单位和个人"
    (decode := art16Para2NoOccupyMap.decodeExact
      "侵占公共文化设施建设用地或者擅自改变其用途"
      "任何单位和个人不得侵占公共文化设施建设用地或者擅自改变其用途")

@[legal_model] def art16Para2ReassignModel : LegalModel (List FacilityAccessClause) :=
  land.reading.source.literalModel
    "因特殊情况需要调整公共文化设施建设用地的须重新确定用地且面积不少于原有面积。"
    "仅核对第 16 条第 2 款第 2、3 句。"
    [.art16Para2LandReassign]
@[legal_model] def art16Para2ReassignMap : LegalModel.EnumerationMapping art16Para2ReassignModel :=
  art16Para2ReassignModel.mapSingleExplicit
    "因特殊情况需要调整公共文化设施建设用地的，应当重新确定建设用地。调整后的公共文化设施建设用地不得少于原有面积"
    [.art16Para2LandReassign]
@[norm_projection] def art16Para2ReassignProjection : LegalModel.EnumerationProjection art16Para2ReassignModel :=
  art16Para2ReassignMap.statement .duty "因特殊情况需要调整公共文化设施建设用地的单位"
    (decode := art16Para2ReassignMap.decodeExact
      "重新确定建设用地，调整后的公共文化设施建设用地不得少于原有面积"
      "因特殊情况需要调整公共文化设施建设用地的，应当重新确定建设用地。调整后的公共文化设施建设用地不得少于原有面积")
    (prerequisites := ["因特殊情况需要调整公共文化设施建设用地"])

@[legal_model] def art16Para3Model : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 16 "3"
    "新建、改建、扩建居民住宅区，应当按照有关规定、标准，规划和建设配套的公共文化设施。").literalModel
    "新建、改建、扩建居民住宅区按规定标准规划建设配套公共文化设施。"
    "仅核对第 16 条第 3 款。"
    [.art16Para3ResidentialFacilities]
@[legal_model] def art16Para3Map : LegalModel.EnumerationMapping art16Para3Model :=
  art16Para3Model.mapSingleExplicit "新建、改建、扩建居民住宅区，应当按照有关规定、标准，规划和建设配套的公共文化设施" [.art16Para3ResidentialFacilities]
@[norm_projection] def art16Para3Projection : LegalModel.EnumerationProjection art16Para3Model :=
  art16Para3Map.statement .duty "新建、改建、扩建居民住宅区的单位"
    (decode := art16Para3Map.decodeExact
      "按照有关规定、标准，规划和建设配套的公共文化设施"
      "新建、改建、扩建居民住宅区，应当按照有关规定、标准，规划和建设配套的公共文化设施")

@[legal_model] def art19Para1Model : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 19 "1"
    "任何单位和个人不得擅自拆除公共文化设施，不得擅自改变公共文化设施的功能、用途或者妨碍其正常运行，不得侵占、挪用公共文化设施，不得将公共文化设施用于与公共文化服务无关的商业经营活动。").literalModel
    "禁止擅自拆除、擅改功能用途、妨碍运行、侵占挪用公共文化设施或用于无关商业经营。"
    "仅核对第 19 条第 1 款。"
    [.art19Para1ProhibitedActs]
@[legal_model] def art19Para1Map : LegalModel.EnumerationMapping art19Para1Model :=
  art19Para1Model.mapSingleExplicit
    "任何单位和个人不得擅自拆除公共文化设施，不得擅自改变公共文化设施的功能、用途或者妨碍其正常运行，不得侵占、挪用公共文化设施，不得将公共文化设施用于与公共文化服务无关的商业经营活动"
    [.art19Para1ProhibitedActs]
@[norm_projection] def art19Para1Projection : LegalModel.EnumerationProjection art19Para1Model :=
  art19Para1Map.statement .prohibition "任何单位和个人"
    (decode := art19Para1Map.decodeExact
      "擅自拆除公共文化设施，擅自改变公共文化设施的功能、用途或者妨碍其正常运行，侵占、挪用公共文化设施，将公共文化设施用于与公共文化服务无关的商业经营活动"
      "任何单位和个人不得擅自拆除公共文化设施，不得擅自改变公共文化设施的功能、用途或者妨碍其正常运行，不得侵占、挪用公共文化设施，不得将公共文化设施用于与公共文化服务无关的商业经营活动")

@[legal_model] def art19Para2Model : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 19 "2"
    "因城乡建设确需拆除公共文化设施，或者改变其功能、用途的，应当依照有关法律、行政法规的规定重建、改建，并坚持先建设后拆除或者建设拆除同时进行的原则。重建、改建的公共文化设施的设施配置标准、建筑面积等不得降低。").literalModel
    "因城乡建设确需拆除或改变功能用途须依法重建改建、遵守工序原则且不降低标准面积。"
    "仅核对第 19 条第 2 款。"
    [.art19Para2RebuildPrinciple]
@[legal_model] def art19Para2Map : LegalModel.EnumerationMapping art19Para2Model :=
  art19Para2Model.mapSingleExplicit
    "因城乡建设确需拆除公共文化设施，或者改变其功能、用途的，应当依照有关法律、行政法规的规定重建、改建，并坚持先建设后拆除或者建设拆除同时进行的原则。重建、改建的公共文化设施的设施配置标准、建筑面积等不得降低"
    [.art19Para2RebuildPrinciple]
@[norm_projection] def art19Para2Projection : LegalModel.EnumerationProjection art19Para2Model :=
  art19Para2Map.statement .duty "因城乡建设确需拆除公共文化设施或者改变其功能、用途的单位"
    (decode := art19Para2Map.decodeExact
      "依照有关法律、行政法规的规定重建、改建，并坚持先建设后拆除或者建设拆除同时进行的原则，重建、改建的公共文化设施的设施配置标准、建筑面积等不得降低"
      "因城乡建设确需拆除公共文化设施，或者改变其功能、用途的，应当依照有关法律、行政法规的规定重建、改建，并坚持先建设后拆除或者建设拆除同时进行的原则。重建、改建的公共文化设施的设施配置标准、建筑面积等不得降低")
    (prerequisites := ["因城乡建设确需拆除公共文化设施，或者改变其功能、用途"])

@[legal_model] def art28Para1Model : LegalModel (List FacilityAccessClause) :=
  catalogueCheck.reading.source.literalModel
    "设区的市级、县级地方人民政府依据国家和省级标准结合实际制定公布服务目录并组织实施。"
    "仅核对第 28 条第 1 款。"
    [.art28Para1ServiceCatalogue]
@[legal_model] def art28Para1Map : LegalModel.EnumerationMapping art28Para1Model :=
  art28Para1Model.mapSingleExplicit
    "设区的市级、县级地方人民政府应当根据国家基本公共文化服务指导标准和省、自治区、直辖市基本公共文化服务实施标准，结合当地实际，制定公布本行政区域公共文化服务目录并组织实施"
    [.art28Para1ServiceCatalogue]
@[norm_projection] def art28Para1Projection : LegalModel.EnumerationProjection art28Para1Model :=
  art28Para1Map.statement .duty "设区的市级、县级地方人民政府"
    (decode := art28Para1Map.decodeExact
      "制定公布本行政区域公共文化服务目录并组织实施"
      "设区的市级、县级地方人民政府应当根据国家基本公共文化服务指导标准和省、自治区、直辖市基本公共文化服务实施标准，结合当地实际，制定公布本行政区域公共文化服务目录并组织实施")
    (prerequisites := ["根据国家基本公共文化服务指导标准和省、自治区、直辖市基本公共文化服务实施标准，结合当地实际"])

@[legal_model] def art29Para1Model : LegalModel (List FacilityAccessClause) :=
  provisionCheck.reading.source.literalModel
    "公益性文化单位完善项目丰富内容、提供免费或优惠服务并支持公众文化活动。"
    "仅核对第 29 条第 1 款。"
    [.art29Para1PublicInterestUnit]
@[legal_model] def art29Para1Map : LegalModel.EnumerationMapping art29Para1Model :=
  art29Para1Model.mapSingleExplicit
    "公益性文化单位应当完善服务项目、丰富服务内容，创造条件向公众提供免费或者优惠的文艺演出、陈列展览、电影放映、广播电视节目收听收看、阅读服务、艺术培训等，并为公众开展文化活动提供支持和帮助"
    [.art29Para1PublicInterestUnit]
@[norm_projection] def art29Para1Projection : LegalModel.EnumerationProjection art29Para1Model :=
  art29Para1Map.statement .duty "公益性文化单位"
    (decode := art29Para1Map.decodeExact
      "完善服务项目、丰富服务内容，创造条件向公众提供免费或者优惠的文艺演出、陈列展览、电影放映、广播电视节目收听收看、阅读服务、艺术培训等，并为公众开展文化活动提供支持和帮助"
      "公益性文化单位应当完善服务项目、丰富服务内容，创造条件向公众提供免费或者优惠的文艺演出、陈列展览、电影放映、广播电视节目收听收看、阅读服务、艺术培训等，并为公众开展文化活动提供支持和帮助")

@[legal_model] def art29Para2Model : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 29 "2"
    "国家鼓励经营性文化单位提供免费或者优惠的公共文化产品和文化活动。").literalModel
    "国家鼓励经营性文化单位提供免费或优惠公共文化产品和活动。"
    "仅核对第 29 条第 2 款。"
    [.art29Para2CommercialUnitEncouragement]
@[legal_model] def art29Para2Map : LegalModel.EnumerationMapping art29Para2Model :=
  art29Para2Model.mapSingleExplicit "国家鼓励经营性文化单位提供免费或者优惠的公共文化产品和文化活动" [.art29Para2CommercialUnitEncouragement]
@[norm_projection] def art29Para2Projection : LegalModel.EnumerationProjection art29Para2Model :=
  art29Para2Map.statement .purpose "国家"
    (decode := art29Para2Map.decodeExact
      "鼓励经营性文化单位提供免费或者优惠的公共文化产品和文化活动"
      "国家鼓励经营性文化单位提供免费或者优惠的公共文化产品和文化活动")

@[legal_model] def art61Para1StemModel : LegalModel (List FacilityAccessClause) :=
  access.reading.source.literalModel
    "公共文化设施管理单位有列举情形之一的责令限期改正，造成严重后果的依法处分责任人员。"
    "仅核对第 61 条第 1 款统领句。"
    [.art61Para1PenaltyStem]
@[legal_model] def art61Para1StemMap : LegalModel.EnumerationMapping art61Para1StemModel :=
  art61Para1StemModel.mapSingleExplicit
    "违反本法规定，公共文化设施管理单位有下列情形之一的，由其主管部门责令限期改正；造成严重后果的，对直接负责的主管人员和其他直接责任人员，依法给予处分"
    [.art61Para1PenaltyStem]
@[norm_projection] def art61Para1StemProjection : LegalModel.EnumerationProjection art61Para1StemModel :=
  art61Para1StemMap.statement .penalty "公共文化设施管理单位"
    (decode := art61Para1StemMap.decodeExact
      "责令限期改正；造成严重后果的，对直接负责的主管人员和其他直接责任人员依法给予处分"
      "违反本法规定，公共文化设施管理单位有下列情形之一的，由其主管部门责令限期改正；造成严重后果的，对直接负责的主管人员和其他直接责任人员，依法给予处分")
    (prerequisites := ["违反本法规定", "有列举情形之一"])

@[legal_model] def art61Item1Model : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 61 "1.1"
    "（一）未按照规定对公众开放的；").literalModel
    "公共文化设施管理单位未按规定对公众开放。"
    "仅核对第 61 条第 1 项。"
    [.art61Item1OpeningBreach]
@[legal_model] def art61Item1Map : LegalModel.EnumerationMapping art61Item1Model :=
  art61Item1Model.mapSingleExplicit "（一）未按照规定对公众开放的" [.art61Item1OpeningBreach]
@[norm_projection] def art61Item1Projection : LegalModel.EnumerationProjection art61Item1Model :=
  art61Item1Map.statement .duty "公共文化设施管理单位"
    (decode := art61Item1Map.decodeExact "按照规定对公众开放" "（一）未按照规定对公众开放的")

@[legal_model] def art61Item2Model : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 61 "1.2"
    "（二）未公示服务项目、开放时间等事项的；").literalModel
    "公共文化设施管理单位未公示服务项目、开放时间等事项。"
    "仅核对第 61 条第 2 项。"
    [.art61Item2DisclosureBreach]
@[legal_model] def art61Item2Map : LegalModel.EnumerationMapping art61Item2Model :=
  art61Item2Model.mapSingleExplicit "（二）未公示服务项目、开放时间等事项的" [.art61Item2DisclosureBreach]
@[norm_projection] def art61Item2Projection : LegalModel.EnumerationProjection art61Item2Model :=
  art61Item2Map.statement .duty "公共文化设施管理单位"
    (decode := art61Item2Map.decodeExact "公示服务项目、开放时间等事项" "（二）未公示服务项目、开放时间等事项的")

@[legal_model] def art61Item3Model : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 61 "1.3"
    "（三）未建立安全管理制度的；").literalModel
    "公共文化设施管理单位未建立安全管理制度。"
    "仅核对第 61 条第 3 项。"
    [.art61Item3SafetySystem]
@[legal_model] def art61Item3Map : LegalModel.EnumerationMapping art61Item3Model :=
  art61Item3Model.mapSingleExplicit "（三）未建立安全管理制度的" [.art61Item3SafetySystem]
@[norm_projection] def art61Item3Projection : LegalModel.EnumerationProjection art61Item3Model :=
  art61Item3Map.statement .duty "公共文化设施管理单位"
    (decode := art61Item3Map.decodeExact "建立安全管理制度" "（三）未建立安全管理制度的")

@[legal_model] def art61Item4Model : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 61 "1.4"
    "（四）因管理不善造成损失的。").literalModel
    "公共文化设施管理单位因管理不善造成损失。"
    "仅核对第 61 条第 4 项。"
    [.art61Item4ManagementLoss]
@[legal_model] def art61Item4Map : LegalModel.EnumerationMapping art61Item4Model :=
  art61Item4Model.mapSingleExplicit "（四）因管理不善造成损失的" [.art61Item4ManagementLoss]
@[norm_projection] def art61Item4Projection : LegalModel.EnumerationProjection art61Item4Model :=
  art61Item4Map.statement .duty "公共文化设施管理单位"
    (decode := art61Item4Map.decodeExact "加强管理，避免因管理不善造成损失" "（四）因管理不善造成损失的")

@[legal_model] def art62Para1StemModel : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 62 "1"
    "违反本法规定，公共文化设施管理单位有下列行为之一的，由其主管部门或者价格主管部门责令限期改正，没收违法所得，违法所得五千元以上的，并处违法所得两倍以上五倍以下罚款；没有违法所得或者违法所得五千元以下的，可以处一万元以下的罚款；对直接负责的主管人员和其他直接责任人员，依法给予处分：").literalModel
    "公共文化设施管理单位有列举违法行为之一的，由主管部门或者价格主管部门责令限期改正、没收违法所得，对直接负责的主管人员和其他直接责任人员依法给予处分，并按违法所得分档适用罚款：违法所得五千元以上的，并处违法所得两倍以上五倍以下罚款；没有违法所得或者违法所得五千元以下的，可以处一万元以下罚款（低档保留不罚款裁量，非一律并罚）；恰为五千元时原文“以上”与“以下”字面交界留待解释核定。"
    "仅核对第 62 条第 1 款统领句。投影动作短语“并处罚款”系逐字对齐上游锁定抽取记录，实际效力须严格依数量约束字段及法条原文分档理解，禁止将其当作无条件一律并罚；没有违法所得或不足五千元时主管部门可以决定不罚款，超过五千元时并处违法所得两倍以上五倍以下罚款，恰为五千元时的“以上/以下”字面交界不擅改不等号消解，另作解释待核。"
    [.art62Para1PenaltyStem]
@[legal_model] def art62Para1StemMap : LegalModel.EnumerationMapping art62Para1StemModel :=
  art62Para1StemModel.mapSingleExplicit
    "违反本法规定，公共文化设施管理单位有下列行为之一的，由其主管部门或者价格主管部门责令限期改正，没收违法所得，违法所得五千元以上的，并处违法所得两倍以上五倍以下罚款；没有违法所得或者违法所得五千元以下的，可以处一万元以下的罚款；对直接负责的主管人员和其他直接责任人员，依法给予处分"
    [.art62Para1PenaltyStem]
@[norm_projection] def art62Para1StemProjection : LegalModel.EnumerationProjection art62Para1StemModel :=
  art62Para1StemMap.statement .penalty "公共文化设施管理单位"
    -- “并处罚款”系逐字对齐上游锁定抽取动作短语，实际须依 quantityConstraint 与法条原文分档适用，禁止读作无条件一律并罚。
    (decode := art62Para1StemMap.decodeExact
      "责令限期改正，没收违法所得，并处罚款；对直接负责的主管人员和其他直接责任人员依法给予处分"
      "违反本法规定，公共文化设施管理单位有下列行为之一的，由其主管部门或者价格主管部门责令限期改正，没收违法所得，违法所得五千元以上的，并处违法所得两倍以上五倍以下罚款；没有违法所得或者违法所得五千元以下的，可以处一万元以下的罚款；对直接负责的主管人员和其他直接责任人员，依法给予处分")
    (prerequisites := ["违反本法规定", "有列举行为之一"])
    (quantityConstraint := some "违法所得五千元以上的，并处违法所得二倍以上五倍以下罚款；没有违法所得或者违法所得五千元以下的，可以处一万元以下的罚款")

@[legal_model] def art62Item1Model : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 62 "1.1"
    "（一）开展与公共文化设施功能、用途不符的服务活动的；").literalModel
    "禁止开展与公共文化设施功能、用途不符的服务活动。"
    "仅核对第 62 条第 1 项。"
    [.art62Item1ImproperService]
@[legal_model] def art62Item1Map : LegalModel.EnumerationMapping art62Item1Model :=
  art62Item1Model.mapSingleExplicit "（一）开展与公共文化设施功能、用途不符的服务活动的" [.art62Item1ImproperService]
@[norm_projection] def art62Item1Projection : LegalModel.EnumerationProjection art62Item1Model :=
  art62Item1Map.statement .prohibition "公共文化设施管理单位"
    (decode := art62Item1Map.decodeExact
      "开展与公共文化设施功能、用途不符的服务活动"
      "（一）开展与公共文化设施功能、用途不符的服务活动的")

@[legal_model] def art62Item2Model : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 62 "1.2"
    "（二）对应当免费开放的公共文化设施收费或者变相收费的；").literalModel
    "禁止对应当免费开放的公共文化设施收费或者变相收费。"
    "仅核对第 62 条第 2 项。"
    [.art62Item2IllegalFee]
@[legal_model] def art62Item2Map : LegalModel.EnumerationMapping art62Item2Model :=
  art62Item2Model.mapSingleExplicit "（二）对应当免费开放的公共文化设施收费或者变相收费的" [.art62Item2IllegalFee]
@[norm_projection] def art62Item2Projection : LegalModel.EnumerationProjection art62Item2Model :=
  art62Item2Map.statement .prohibition "公共文化设施管理单位"
    (decode := art62Item2Map.decodeExact
      "对应当免费开放的公共文化设施收费或者变相收费"
      "（二）对应当免费开放的公共文化设施收费或者变相收费的")

@[legal_model] def art62Item3Model : LegalModel (List FacilityAccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_064", "2016-12-25"⟩ 62 "1.3"
    "（三）收取费用未用于公共文化设施的维护、管理和事业发展，挪作他用的。").literalModel
    "禁止将收取费用未用于设施维护管理发展而挪作他用。"
    "仅核对第 62 条第 3 项。"
    [.art62Item3FeeMisuse]
@[legal_model] def art62Item3Map : LegalModel.EnumerationMapping art62Item3Model :=
  art62Item3Model.mapSingleExplicit "（三）收取费用未用于公共文化设施的维护、管理和事业发展，挪作他用的" [.art62Item3FeeMisuse]
@[norm_projection] def art62Item3Projection : LegalModel.EnumerationProjection art62Item3Model :=
  art62Item3Map.statement .prohibition "公共文化设施管理单位"
    (decode := art62Item3Map.decodeExact
      "收取费用未用于公共文化设施的维护、管理和事业发展，挪作他用"
      "（三）收取费用未用于公共文化设施的维护、管理和事业发展，挪作他用的")

end CnLaw.Semantics.PublicCulture.FacilityAccess
