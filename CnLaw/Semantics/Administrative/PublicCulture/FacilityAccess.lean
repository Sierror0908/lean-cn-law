import CnLaw.Kernel.LegalModel.Attributes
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
  ⟨{ source := .inEdition ⟨"cn_04_064", "2017-03-01"⟩ 15 "2"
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
  ⟨{ source := .inEdition ⟨"cn_04_064", "2017-03-01"⟩ 16 "2"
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
  ⟨{ source := .inEdition ⟨"cn_04_064", "2017-03-01"⟩ 19 "1"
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
  ⟨{ source := .inEdition ⟨"cn_04_064", "2017-03-01"⟩ 19 "2"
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
  ⟨{ source := .inEdition ⟨"cn_04_064", "2017-03-01"⟩ 19 "1"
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
  ⟨{ source := .inEdition ⟨"cn_04_064", "2017-03-01"⟩ 19 "2"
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
  ⟨{ source := .inEdition ⟨"cn_04_064", "2017-03-01"⟩ 28 "1"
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
  ⟨{ source := .inEdition ⟨"cn_04_064", "2017-03-01"⟩ 29 "1"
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
  ⟨{ source := .inEdition ⟨"cn_04_064", "2017-03-01"⟩ 29 "1"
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
  ⟨{ source := .inEdition ⟨"cn_04_064", "2017-03-01"⟩ 61 "1"
       "违反本法规定，公共文化设施管理单位有下列情形之一的，由其主管部门责令限期改正；造成严重后果的，对直接负责的主管人员和其他直接责任人员，依法给予处分："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_064", "2017-03-01"⟩ 61 "1.1"
       "（一）未按照规定对公众开放的；", .relatedProvision, "开放违规。"⟩,
       ⟨.inEdition ⟨"cn_04_064", "2017-03-01"⟩ 61 "1.2"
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
  ⟨{ source := .inEdition ⟨"cn_04_064", "2017-03-01"⟩ 62 "1.2"
       "（二）对应当免费开放的公共文化设施收费或者变相收费的；"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_064", "2017-03-01"⟩ 62 "1"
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

end CnLaw.Semantics.PublicCulture.FacilityAccess
