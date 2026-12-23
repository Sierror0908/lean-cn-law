import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国人民防空法》平时管理与试鸣公告（2009-08-27 修正）
第4、5条区分预算与投资收益，第25至28条核对维护、利用、作业和拆除，
第35条核对所在单位职责与地方政府试鸣程序。每次核对同一事项。
事实未核定或证据相互冲突用 undetermined。各项结果只回答所列问题，不裁定处罚。
-/

namespace CnLaw.Semantics.CivilAirDefense.Peacetime
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans (Level localGovernmentType)
open FactStatus

@[legal_auxiliary "三值析取的确证条件"]
private theorem either (a b : FactStatus) :
    a.or b = established ↔ a = established ∨ b = established := by
  cases a <;> cases b <;> decide

/-- 仅在主体适格或范围已确认时评价后续问题。 -/
@[legal_auxiliary "通用三值条件求值，保留尚不可评价的分支"]
private def withinScope (scope result : FactStatus) : FactStatus :=
  if scope = established then result else undetermined

/-- 两条分别核对地方政府与县级起点，不能单凭层级推断机关身份。 -/
@[legal_model] def budgetActors : LegalModel (List (OrgType × Level)) :=
  ⟨{ source := .inEdition ⟨"cn_04_031", "2009-08-27"⟩ 4 "2"
       "县级以上地方各级人民政府负担的人民防空经费，列入地方各级预算。"
     methods := [.literal]
     conclusion := "以上包含县级，地方限定机关类别。"
     scopeNote := "地方负担部分的预算归属，不决定分担比例。" },
   [(localGovernmentType, .county), (localGovernmentType, .aboveCounty)]⟩

@[legal_model] def budgetTerms : LegalModel.EnumerationMapping budgetActors :=
  { entries := [("县级以上地方各级人民政府", [(localGovernmentType, .county),
      (localGovernmentType, .aboveCounty)])] }

@[legal_model, legal_organization_use] def budgetRefs :
    OrganizationReferences budgetTerms := ⟨fun x => some (.organizationType x.1)⟩

/-- 只判断机关与层级是否落在指定集合内。 -/
@[legal_model] def qualifies (actors : List (OrgType × Level))
    (who : Option OrgType) (level : Option Level) : FactStatus :=
  match who, level with
  | some t, some l => ofBool (decide ((t, l) ∈ actors))
  | _, _ => undetermined

/-- 同一项目可分列两笔负担。分别核对中央和指定地方政府所负担的部分。 -/
@[legal_model] def budgets :
    LegalModel (FactStatus → FactStatus → Option OrgType → Option Level →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_031", "2009-08-27"⟩ 4 "2"
       "中央负担的人民防空经费，列入中央预算；县级以上地方各级人民政府负担的人民防空经费，列入地方各级预算。"
     methods := [.literal]
     conclusion := "按各自负担部分分别判断列入中央预算和相应地方预算的要求。"
     scopeNote := "不判断实际是否入账。主体超出地方分句时不推断其经费去向。"
     externalFacts := ["中央负担、所查机关负担、机关类别和层级。"] },
   fun central localShare who level =>
     (central, withinScope (qualifies budgetActors.expected who level) localShare)⟩

theorem budget_split (c l : FactStatus) :
    budgets.expected c l (some localGovernmentType) (some .county) = (c, l) ∧
    budgets.expected c l (some localGovernmentType) (some .aboveCounty) = (c, l) ∧
    budgets.expected c l (some localGovernmentType) (some .belowCounty) = (c, undetermined) ∧
    budgets.expected c l (some localGovernmentType) none = (c, undetermined) := by
  cases c <;> cases l <;> decide

/-- 核对同一人能否依本句使用管理、取得该工程收益。第二问另核收益来源。 -/
@[legal_model] def investorRights :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_031", "2009-08-27"⟩ 5 "2"
       "人民防空工程平时由投资者使用管理，收益归投资者所有。"
     methods := [.literal]
     conclusion := "平时使用管理和由此所得收益同归投资者，收益归属另须对应本工程。"
     scopeNote := "不推定工程所有权、非投资者的合同权利或多人分配比例。"
     externalFacts := ["是否平时、是否为本工程投资者、所查款项是否为该工程平时利用收益。"] },
   fun peace investor proceeds =>
     let right := withinScope (peace.and investor) established
     (right, withinScope right proceeds)⟩

theorem proceeds_iff (p i r : FactStatus) :
    (investorRights.expected p i r).2 = established ↔
      p = established ∧ i = established ∧ r = established := by
  cases p <;> cases i <;> cases r <;> decide

/-- 有关单位承担维护管理义务的条件，与其履行情况分开。 -/
@[legal_model] def upkeep :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_031", "2009-08-27"⟩ 25 "3"
       "有关单位应当按照国家规定对已经修建或者使用的人民防空工程进行维护管理，使其保持良好使用状态。"
     methods := [.literal]
     conclusion := "修建或使用任一路径即可，具体单位的责任范围依国家规定核实。"
     scopeNote := "仅查有关单位的维护管理义务，不据此排除主管部门职责。"
     externalFacts := ["有关单位身份、依国家规定的责任范围、工程已经修建或使用的事实。"] },
   fun unit assigned built used => withinScope unit (assigned.and (built.or used))⟩

theorem upkeep_iff (u a b s : FactStatus) :
    upkeep.expected u a b s = established ↔ u = established ∧ a = established ∧
      (b = established ∨ s = established) := by
  cases u <;> simp [upkeep, withinScope, and_eq_established_iff, either]

/-- 已建但尚未投入使用也可产生维护义务。 -/
theorem unused_project (a : FactStatus) :
    upkeep.expected established a established negated = a ∧
    upkeep.expected undetermined a established negated = undetermined := by
  cases a <;> decide

/-- 是否触及平时利用的效能禁限。 -/
@[legal_model] def impaired : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_031", "2009-08-27"⟩ 26 "1"
       "平时利用人民防空工程，不得影响其防空效能。"
     methods := [.literal]
     conclusion := "平时利用只要影响防空效能就触及禁止，不以利用者身份为例外。"
     scopeNote := "仅核本句，不从未影响推导全面合法。"
     externalFacts := ["平时利用事实及对防空效能的影响。"] },
   fun peacetimeUse effect => peacetimeUse.and effect⟩

theorem impairment_iff (u e : FactStatus) :
    impaired.expected u e = established ↔ u = established ∧ e = established :=
  and_eq_established_iff _ _

/-- 投资者享有使用管理和收益权，仍可能触及利用限制。 -/
theorem rights_with_limit (effect : FactStatus) :
    investorRights.expected established established established = (established, established) ∧
    impaired.expected established effect = effect := by
  cases effect <;> decide

/-- 同一作业分别核定两种后果，不限平时。 -/
@[legal_model] def prohibitedWork : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_031", "2009-08-27"⟩ 27 "1"
       "任何组织或者个人不得进行影响人民防空工程使用或者降低人民防空工程防护能力的作业"
     methods := [.literal]
     conclusion := "作业影响使用或降低防护能力任一成立即受禁止。"
     scopeNote := "组织和个人均适用。只核第一分句。"
     externalFacts := ["是否进行该作业、作业是否影响使用、是否降低防护能力。"] },
   fun work useImpact reduced => work.and (useImpact.or reduced)⟩

theorem work_iff (w i r : FactStatus) :
    prohibitedWork.expected w i r = established ↔ w = established ∧
      (i = established ∨ r = established) := by
  simp only [prohibitedWork, and_eq_established_iff, either]

/-- 第一项核确需与事前批准，第二项单独核拆除单位的补建或补偿。
后者输入指依适用规范认可的履行，未核实能否用补偿替代补建时不得填肯定。 -/
@[legal_model] def removal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_031", "2009-08-27"⟩ 28 "1"
       "任何组织或者个人不得擅自拆除本法第二十一条规定的人民防空工程；确需拆除的，必须报经人民防空主管部门批准，并由拆除单位负责补建或者补偿。"
     methods := [.literal]
     conclusion := "确需与报经批准均须具备。补建或者补偿属拆除单位的另一责任，不能补正审批。"
     scopeNote := "对同一拆除事件分查两组要件，未认定为拆除单位时不判断该主体履责。"
     externalFacts := ["第21条工程、确需拆除、事先报经人防主管部门批准、拆除单位身份、合规补建、合规补偿。"] },
   fun covered necessary prior unit rebuilt compensated =>
     (withinScope covered (necessary.and prior),
      withinScope (covered.and unit) (rebuilt.or compensated))⟩

theorem removal_iff (s n p u b c : FactStatus) :
    removal.expected s n p u b c = (established, established) ↔
      s = established ∧ n = established ∧ p = established ∧ u = established ∧
      (b = established ∨ c = established) := by
  cases s <;> cases u <;> simp [removal, withinScope, FactStatus.and,
    either] <;> cases n <;> cases p <;> simp

theorem payment_without_approval (b : FactStatus) :
    removal.expected established established negated established b established =
      (negated, established) ∧
    removal.expected established established undetermined established b established =
      (undetermined, established) := by
  cases b <;> decide

theorem approval_without_performance (u : FactStatus) :
    removal.expected established established established u negated negated =
      (established, if u = established then negated else undetermined) := by
  cases u <;> decide

/-- 设施位于有关单位时，第一项指所在单位维护职责，第二项指是否触及擅拆禁令。 -/
@[legal_model] def facility :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_031", "2009-08-27"⟩ 35 "2"
       "设置在有关单位的人民防空警报设施，由其所在单位维护管理，不得擅自拆除。"
     methods := [.literal]
     conclusion := "维护职责不附带自行拆除的权限，擅拆须另查拆除和授权。"
     scopeNote := "限该款设置情形，授权须针对本次拆除。"
     externalFacts := ["是否设在所查有关单位、实际拆除、有无合法授权。"] },
   fun hosted removed authorized =>
     (withinScope hosted established, withinScope hosted (removed.and authorized.not))⟩

theorem host_cannot_self_authorize (r a : FactStatus) :
    facility.expected established r a = (established, established) ↔
      r = established ∧ a = negated := by
  cases r <;> cases a <;> decide

@[legal_model] def organizers : LegalModel (List (OrgType × Level)) :=
  ⟨{ source := .inEdition ⟨"cn_04_031", "2009-08-27"⟩ 35 "3"
       "县级以上地方各级人民政府根据需要可以组织试鸣防空警报"
     methods := [.literal]
     conclusion := "地方政府须达县级，以上包含县级。"
     scopeNote := "只列机关类别和层级，需要及公告另核。" },
   [(localGovernmentType, .county), (localGovernmentType, .aboveCounty)]⟩

@[legal_model] def organizerTerms : LegalModel.EnumerationMapping organizers :=
  { entries := [("县级以上地方各级人民政府", [(localGovernmentType, .county),
      (localGovernmentType, .aboveCounty)])] }

@[legal_model, legal_organization_use] def organizerRefs :
    OrganizationReferences organizerTerms := ⟨fun x => some (.organizationType x.1)⟩

/-- 针对一次实际试鸣。日差为按适用口径核定的试鸣日减公告日，负数表示事后。
未公告且无日差为明确欠缺，否认公告却提供日差为证据矛盾。 -/
@[legal_model] def notice : LegalModel (FactStatus → Option Int → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_031", "2009-08-27"⟩ 35 "3"
       "并在试鸣的五日以前发布公告。"
     methods := [.literal]
     conclusion := "公告以试鸣为参照，按至少提前五日核对。"
     assumptions := ["将第五日作为最迟公告日，计入本数。"]
     scopeNote := "只检查公告与提前量，不换算小时或选定日历。"
     externalFacts := ["是否发布本次公告，按适用计日规则核定的有符号日差。"] },
   fun published lead => match published, lead with
     | established, some d => ofBool (decide (5 ≤ d))
     | negated, none => negated
     | _, _ => undetermined⟩

/-- 分列机关范围、按需组织权限、公告条件。公告独立评价，不能补足权限。 -/
@[legal_model] def testSignal :
    LegalModel (Option OrgType → Option Level → FactStatus → FactStatus → Option Int →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_031", "2009-08-27"⟩ 35 "3"
       "县级以上地方各级人民政府根据需要可以组织试鸣防空警报；并在试鸣的五日以前发布公告。"
     methods := [.literal]
     conclusion := "可以组织表示按需授权，实际试鸣另须公告，二者分别判断。"
     scopeNote := "不裁定其他主体有无其他授权或试鸣效力。"
     externalFacts := ["组织者类别及层级、需要、公告事实及提前日数。"] },
   fun who level need published lead =>
     let actor := qualifies organizers.expected who level
     (actor, withinScope actor need, notice.expected published lead)⟩

theorem notice_iff (published : FactStatus) (d : Int) :
    notice.expected published (some d) = established ↔
      published = established ∧ 4 < d := by
  cases published <;> simp [notice, ofBool]
  split <;> simp_all <;> omega

/-- 公告已发布时，所有不足五日的日差均明确不合限，含同日与事后。 -/
theorem short_notice (d : Int) :
    notice.expected established (some d) = negated ↔ d ≤ 4 := by
  simp [notice, ofBool]
  split <;> simp_all <;> omega

theorem no_interval (p : FactStatus) (d : Int) :
    notice.expected p none = (if p = negated then negated else undetermined) ∧
    notice.expected negated (some d) = undetermined ∧
    notice.expected undetermined (some d) = undetermined := by
  cases p <;> exact ⟨rfl, rfl, rfl⟩

theorem notice_edges (who : Option OrgType) (l : Option Level) (need : FactStatus) :
    (testSignal.expected who l need established (some 4)).2.2 = negated ∧
    (testSignal.expected who l need established (some 5)).2.2 = established ∧
    (testSignal.expected who l need established (some 6)).2.2 = established := by
  exact ⟨rfl, rfl, rfl⟩

theorem organizer_edges (n p : FactStatus) (d : Option Int) :
    let check := fun l => testSignal.expected (some localGovernmentType) l n p d
    let result := notice.expected p d
    check (some .belowCounty) = (negated, undetermined, result) ∧
    check (some .county) = (established, n, result) ∧
    check (some .aboveCounty) = (established, n, result) ∧
    check none = (undetermined, undetermined, result) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem unknown_actor (l : Option Level) (n p : FactStatus) (d : Option Int) :
    testSignal.expected none l n p d = (undetermined, undetermined, notice.expected p d) ∧
    budgets.expected n p none l = (n, undetermined) := by
  cases l <;> exact ⟨rfl, rfl⟩

-- 合成回归。其他机关即便按时公告也不能据此取得本款权限。
example :
    testSignal.expected (some CnLaw.Semantics.Constitution.LocalOrgans.localCongressType)
      (some .county) established established (some 5) = (negated, undetermined, established) ∧
    testSignal.expected (some localGovernmentType) (some .county) established established
      (some (-1)) = (established, established, negated) ∧
    facility.expected established established undetermined = (established, undetermined) ∧
    prohibitedWork.expected established undetermined established = established ∧
    investorRights.expected established negated established = (undetermined, undetermined) ∧
    removal.expected undetermined established established established established negated =
      (undetermined, undetermined) := by decide

-- 条号相邻且两处使用同一机关类别。单独检查误引与丢失机关引用。
example :
    [budgetActors.reading.source, budgets.reading.source, investorRights.reading.source,
     upkeep.reading.source, impaired.reading.source, prohibitedWork.reading.source,
     removal.reading.source, facility.reading.source, organizers.reading.source,
     notice.reading.source, testSignal.reading.source].map (fun s =>
       (s.provision.article, s.provision.paragraph)) =
      [(4,"2"), (4,"2"), (5,"2"), (25,"3"), (26,"1"), (27,"1"), (28,"1"),
       (35,"2"), (35,"3"), (35,"3"), (35,"3")] := rfl

example (l : Level) :
    budgetRefs.referent (localGovernmentType, l) = some (.organizationType localGovernmentType) ∧
    organizerRefs.referent (localGovernmentType, l) = some (.organizationType localGovernmentType) :=
  ⟨rfl, rfl⟩

/-! ## 逐条原文—规则机器核验投影（第 4、5、25、26、27、28、35 条） -/

/-- 第 4、5、25、26、27、28、35 条各规范分句的语义枚举。 -/
@[legal_model, legal_non_action] inductive PeacetimeClause where
  | art4p1JointFunding
  | art4p2BudgetInclusion
  | art4p3UnitCostDuty
  | art5p1PreferentialTreatment
  | art5p2EncourageInvestment
  | art5p2InvestorUseAndProceeds
  | art25p1AuthoritySupervision
  | art25p2PublicWorksMaintenance
  | art25p3UnitMaintenance
  | art26p1EncouragePeacetimeUse
  | art26p1NoDefenseImpairment
  | art27p1NoHarmfulWork
  | art27p1NoWasteDischarge
  | art27p1NoHazardousStorage
  | art28p1NoUnauthorizedDemolition
  | art28p1ApprovedDemolitionProcedure
  | art35p1CommFacilitiesGoodCondition
  | art35p2HostedFacilityDuty
  | art35p3TestAlarmAuthority
  | art35p3FiveDayAdvanceNotice
  deriving DecidableEq, Repr

@[legal_model] def art4p1Model : LegalModel (List PeacetimeClause) :=
  (budgets.reading.source.atPosition 4 "1" "人民防空经费由国家和社会共同负担。").literalModel
    "人民防空经费由国家和社会共同负担。" "仅第 4 条第 1 款。" [.art4p1JointFunding]
@[legal_model] def art4p1Map : LegalModel.EnumerationMapping art4p1Model :=
  art4p1Model.mapSingleExplicit "人民防空经费由国家和社会共同负担" [.art4p1JointFunding]
@[norm_projection] def art4p1Projection : LegalModel.EnumerationProjection art4p1Model :=
  art4p1Map.statement .other "国家和社会"
    (decode := art4p1Map.decodeExact "共同负担人民防空经费" "人民防空经费由国家和社会共同负担")

@[legal_model] def art4p2Model : LegalModel (List PeacetimeClause) :=
  budgets.reading.source.literalModel
    "中央和县级以上地方各级人民政府负担的人民防空经费分别列入中央预算和地方各级预算。"
    "仅第 4 条第 2 款。" [.art4p2BudgetInclusion]
@[legal_model] def art4p2Map : LegalModel.EnumerationMapping art4p2Model :=
  art4p2Model.mapSingleExplicit "中央负担的人民防空经费，列入中央预算；县级以上地方各级人民政府负担的人民防空经费，列入地方各级预算" [.art4p2BudgetInclusion]
@[norm_projection] def art4p2Projection : LegalModel.EnumerationProjection art4p2Model :=
  art4p2Map.statement .duty "中央和县级以上地方各级人民政府"
    (decode := art4p2Map.decodeExact "将负担的人民防空经费列入中央预算或地方各级预算"
      "中央负担的人民防空经费，列入中央预算；县级以上地方各级人民政府负担的人民防空经费，列入地方各级预算")

@[legal_model] def art4p3Model : LegalModel (List PeacetimeClause) :=
  (budgets.reading.source.atPosition 4 "3" "有关单位应当按照国家规定负担人民防空费用。").literalModel
    "有关单位应当按照国家规定负担人民防空费用。" "仅第 4 条第 3 款。" [.art4p3UnitCostDuty]
@[legal_model] def art4p3Map : LegalModel.EnumerationMapping art4p3Model :=
  art4p3Model.mapSingleExplicit "有关单位应当按照国家规定负担人民防空费用" [.art4p3UnitCostDuty]
@[norm_projection] def art4p3Projection : LegalModel.EnumerationProjection art4p3Model :=
  art4p3Map.statement .duty "有关单位"
    (decode := art4p3Map.decodeExact "按照国家规定负担人民防空费用" "有关单位应当按照国家规定负担人民防空费用")

@[legal_model] def art5p1Model : LegalModel (List PeacetimeClause) :=
  (budgets.reading.source.atPosition 5 "1" "国家对人民防空设施建设按照有关规定给予优惠。").literalModel
    "国家对人民防空设施建设按有关规定给予优惠。" "仅第 5 条第 1 款。" [.art5p1PreferentialTreatment]
@[legal_model] def art5p1Map : LegalModel.EnumerationMapping art5p1Model :=
  art5p1Model.mapSingleExplicit "国家对人民防空设施建设按照有关规定给予优惠" [.art5p1PreferentialTreatment]
@[norm_projection] def art5p1Projection : LegalModel.EnumerationProjection art5p1Model :=
  art5p1Map.statement .other "国家"
    (decode := art5p1Map.decodeExact "对人民防空设施建设按照有关规定给予优惠"
      "国家对人民防空设施建设按照有关规定给予优惠")

@[legal_model] def art5p2EncourageModel : LegalModel (List PeacetimeClause) :=
  (budgets.reading.source.atPosition 5 "2"
    "国家鼓励、支持企业事业组织、社会团体和个人，通过多种途径，投资进行人民防空工程建设；").literalModel
    "国家鼓励、支持多主体多途径投资人民防空工程建设。" "仅第 5 条第 2 款前句。" [.art5p2EncourageInvestment]
@[legal_model] def art5p2EncourageMap : LegalModel.EnumerationMapping art5p2EncourageModel :=
  art5p2EncourageModel.mapSingleExplicit "国家鼓励、支持企业事业组织、社会团体和个人，通过多种途径，投资进行人民防空工程建设" [.art5p2EncourageInvestment]

@[legal_model] def art5p2RightsModel : LegalModel (List PeacetimeClause) :=
  investorRights.reading.source.literalModel
    "人民防空工程平时由投资者使用管理，收益归投资者所有。" "仅第 5 条第 2 款后句。" [.art5p2InvestorUseAndProceeds]
@[legal_model] def art5p2RightsMap : LegalModel.EnumerationMapping art5p2RightsModel :=
  art5p2RightsModel.mapSingleExplicit "人民防空工程平时由投资者使用管理，收益归投资者所有" [.art5p2InvestorUseAndProceeds]
@[norm_projection] def art5p2RightsProjection : LegalModel.EnumerationProjection art5p2RightsModel :=
  art5p2RightsMap.statement .right "投资者"
    (decode := art5p2RightsMap.decodeExact "人民防空工程平时由投资者使用管理，收益归投资者所有"
      "人民防空工程平时由投资者使用管理，收益归投资者所有")
    (prerequisites := ["通过多种途径投资进行人民防空工程建设"])
    (proceduralTiming := some "平时")

@[legal_model] def art25p1Model : LegalModel (List PeacetimeClause) :=
  (upkeep.reading.source.atPosition 25 "1" "人民防空主管部门对人民防空工程的维护管理进行监督检查。").literalModel
    "人民防空主管部门对人防工程维护管理进行监督检查。" "仅第 25 条第 1 款。" [.art25p1AuthoritySupervision]
@[legal_model] def art25p1Map : LegalModel.EnumerationMapping art25p1Model :=
  art25p1Model.mapSingleExplicit "人民防空主管部门对人民防空工程的维护管理进行监督检查" [.art25p1AuthoritySupervision]
@[norm_projection] def art25p1Projection : LegalModel.EnumerationProjection art25p1Model :=
  art25p1Map.statement .authority "人民防空主管部门"
    (decode := art25p1Map.decodeExact "对人民防空工程的维护管理进行监督检查"
      "人民防空主管部门对人民防空工程的维护管理进行监督检查")

@[legal_model] def art25p2Model : LegalModel (List PeacetimeClause) :=
  (upkeep.reading.source.atPosition 25 "2" "公用的人民防空工程的维护管理由人民防空主管部门负责。").literalModel
    "公用的人民防空工程维护管理由人民防空主管部门负责。" "仅第 25 条第 2 款。" [.art25p2PublicWorksMaintenance]
@[legal_model] def art25p2Map : LegalModel.EnumerationMapping art25p2Model :=
  art25p2Model.mapSingleExplicit "公用的人民防空工程的维护管理由人民防空主管部门负责" [.art25p2PublicWorksMaintenance]
@[norm_projection] def art25p2Projection : LegalModel.EnumerationProjection art25p2Model :=
  art25p2Map.statement .duty "人民防空主管部门"
    (decode := art25p2Map.decodeExact "负责公用的人民防空工程的维护管理"
      "公用的人民防空工程的维护管理由人民防空主管部门负责")

@[legal_model] def art25p3Model : LegalModel (List PeacetimeClause) :=
  upkeep.reading.source.literalModel
    "有关单位按照国家规定对已修建或使用的人防工程维护管理并保持良好使用状态。" "仅第 25 条第 3 款。" [.art25p3UnitMaintenance]
@[legal_model] def art25p3Map : LegalModel.EnumerationMapping art25p3Model :=
  art25p3Model.mapSingleExplicit "有关单位应当按照国家规定对已经修建或者使用的人民防空工程进行维护管理，使其保持良好使用状态" [.art25p3UnitMaintenance]
@[norm_projection] def art25p3Projection : LegalModel.EnumerationProjection art25p3Model :=
  art25p3Map.statement .duty "有关单位"
    (decode := art25p3Map.decodeExact "按照国家规定对已经修建或者使用的人民防空工程进行维护管理，使其保持良好使用状态"
      "有关单位应当按照国家规定对已经修建或者使用的人民防空工程进行维护管理，使其保持良好使用状态")

@[legal_model] def art26p1EncourageModel : LegalModel (List PeacetimeClause) :=
  (impaired.reading.source.atPosition 26 "1" "国家鼓励平时利用人民防空工程为经济建设和人民生活服务。").literalModel
    "国家鼓励平时利用人防工程服务经济建设和人民生活。" "仅第 26 条前句。" [.art26p1EncouragePeacetimeUse]
@[legal_model] def art26p1EncourageMap : LegalModel.EnumerationMapping art26p1EncourageModel :=
  art26p1EncourageModel.mapSingleExplicit "国家鼓励平时利用人民防空工程为经济建设和人民生活服务" [.art26p1EncouragePeacetimeUse]
@[norm_projection] def art26p1EncourageProjection : LegalModel.EnumerationProjection art26p1EncourageModel :=
  art26p1EncourageMap.statement .permission "国家"
    (decode := art26p1EncourageMap.decodeExact "鼓励平时利用人民防空工程为经济建设和人民生活服务"
      "国家鼓励平时利用人民防空工程为经济建设和人民生活服务")
    (proceduralTiming := some "平时")

@[legal_model] def art26p1LimitModel : LegalModel (List PeacetimeClause) :=
  impaired.reading.source.literalModel
    "平时利用人民防空工程不得影响其防空效能。" "仅第 26 条后句。" [.art26p1NoDefenseImpairment]
@[legal_model] def art26p1LimitMap : LegalModel.EnumerationMapping art26p1LimitModel :=
  art26p1LimitModel.mapSingleExplicit "平时利用人民防空工程，不得影响其防空效能" [.art26p1NoDefenseImpairment]
@[norm_projection] def art26p1LimitProjection : LegalModel.EnumerationProjection art26p1LimitModel :=
  art26p1LimitMap.statement .prohibition "任何组织或者个人"
    (decode := art26p1LimitMap.decodeExact "不得影响人民防空工程的防空效能"
      "平时利用人民防空工程，不得影响其防空效能")
    (prerequisites := ["平时利用人民防空工程"])

@[legal_model] def art27p1WorkModel : LegalModel (List PeacetimeClause) :=
  prohibitedWork.reading.source.literalModel
    "禁止进行影响人防工程使用或降低防护能力的作业。" "仅第 27 条第一分句。" [.art27p1NoHarmfulWork]
@[legal_model] def art27p1WorkMap : LegalModel.EnumerationMapping art27p1WorkModel :=
  art27p1WorkModel.mapSingleExplicit "任何组织或者个人不得进行影响人民防空工程使用或者降低人民防空工程防护能力的作业" [.art27p1NoHarmfulWork]
@[norm_projection] def art27p1WorkProjection : LegalModel.EnumerationProjection art27p1WorkModel :=
  art27p1WorkMap.statement .prohibition "任何组织或者个人"
    (decode := art27p1WorkMap.decodeExact "不得进行影响人民防空工程使用或者降低人民防空工程防护能力的作业"
      "任何组织或者个人不得进行影响人民防空工程使用或者降低人民防空工程防护能力的作业")

@[legal_model] def art27p1WasteModel : LegalModel (List PeacetimeClause) :=
  (prohibitedWork.reading.source.atPosition 27 "1" "不得向人民防空工程内排入废水、废气和倾倒废弃物").literalModel
    "禁止向人防工程内排入废水、废气和倾倒废弃物。" "仅第 27 条第二分句。" [.art27p1NoWasteDischarge]
@[legal_model] def art27p1WasteMap : LegalModel.EnumerationMapping art27p1WasteModel :=
  art27p1WasteModel.mapSingleExplicit "不得向人民防空工程内排入废水、废气和倾倒废弃物" [.art27p1NoWasteDischarge]
@[norm_projection] def art27p1WasteProjection : LegalModel.EnumerationProjection art27p1WasteModel :=
  art27p1WasteMap.statement .prohibition "任何组织或者个人"
    (decode := art27p1WasteMap.decodeExact "不得向人民防空工程内排入废水、废气和倾倒废弃物"
      "不得向人民防空工程内排入废水、废气和倾倒废弃物")

@[legal_model] def art27p1HazardModel : LegalModel (List PeacetimeClause) :=
  (prohibitedWork.reading.source.atPosition 27 "1" "不得在人民防空工程内生产、储存爆炸、剧毒、易燃、放射性和腐蚀性物品。").literalModel
    "禁止在人防工程内生产、储存爆炸、剧毒、易燃、放射性和腐蚀性物品。" "仅第 27 条第三分句。" [.art27p1NoHazardousStorage]
@[legal_model] def art27p1HazardMap : LegalModel.EnumerationMapping art27p1HazardModel :=
  art27p1HazardModel.mapSingleExplicit "不得在人民防空工程内生产、储存爆炸、剧毒、易燃、放射性和腐蚀性物品" [.art27p1NoHazardousStorage]
@[norm_projection] def art27p1HazardProjection : LegalModel.EnumerationProjection art27p1HazardModel :=
  art27p1HazardMap.statement .prohibition "任何组织或者个人"
    (decode := art27p1HazardMap.decodeExact "不得在人民防空工程内生产、储存爆炸、剧毒、易燃、放射性和腐蚀性物品"
      "不得在人民防空工程内生产、储存爆炸、剧毒、易燃、放射性和腐蚀性物品")

@[legal_model] def art28p1BanModel : LegalModel (List PeacetimeClause) :=
  (removal.reading.source.atPosition 28 "1" "任何组织或者个人不得擅自拆除本法第二十一条规定的人民防空工程").literalModel
    "禁止任何组织或个人擅自拆除第 21 条规定的人防工程。" "仅第 28 条前句。" [.art28p1NoUnauthorizedDemolition]
@[legal_model] def art28p1BanMap : LegalModel.EnumerationMapping art28p1BanModel :=
  art28p1BanModel.mapSingleExplicit "任何组织或者个人不得擅自拆除本法第二十一条规定的人民防空工程" [.art28p1NoUnauthorizedDemolition]
@[norm_projection] def art28p1BanProjection : LegalModel.EnumerationProjection art28p1BanModel :=
  art28p1BanMap.statement .prohibition "任何组织或者个人"
    (decode := art28p1BanMap.decodeExact "不得擅自拆除本法第二十一条规定的人民防空工程"
      "任何组织或者个人不得擅自拆除本法第二十一条规定的人民防空工程")

@[legal_model] def art28p1ApproveModel : LegalModel (List PeacetimeClause) :=
  (removal.reading.source.atPosition 28 "1" "确需拆除的，必须报经人民防空主管部门批准，并由拆除单位负责补建或者补偿。").literalModel
    "确需拆除必须报经人防主管部门批准并由拆除单位补建或补偿。" "仅第 28 条后句。" [.art28p1ApprovedDemolitionProcedure]
@[legal_model] def art28p1ApproveMap : LegalModel.EnumerationMapping art28p1ApproveModel :=
  art28p1ApproveModel.mapSingleExplicit "确需拆除的，必须报经人民防空主管部门批准，并由拆除单位负责补建或者补偿" [.art28p1ApprovedDemolitionProcedure]
@[norm_projection] def art28p1ApproveProjection : LegalModel.EnumerationProjection art28p1ApproveModel :=
  art28p1ApproveMap.statement .procedure "拆除单位"
    (decode := art28p1ApproveMap.decodeExact "确需拆除的，必须报经人民防空主管部门批准，并由拆除单位负责补建或者补偿"
      "确需拆除的，必须报经人民防空主管部门批准，并由拆除单位负责补建或者补偿")
    (prerequisites := ["确需拆除"])

@[legal_model] def art35p1Model : LegalModel (List PeacetimeClause) :=
  (facility.reading.source.atPosition 35 "1" "人民防空通信、警报设施必须保持良好使用状态。").literalModel
    "人防通信、警报设施必须保持良好使用状态。" "仅第 35 条第 1 款。" [.art35p1CommFacilitiesGoodCondition]
@[legal_model] def art35p1Map : LegalModel.EnumerationMapping art35p1Model :=
  art35p1Model.mapSingleExplicit "人民防空通信、警报设施必须保持良好使用状态" [.art35p1CommFacilitiesGoodCondition]
@[norm_projection] def art35p1Projection : LegalModel.EnumerationProjection art35p1Model :=
  art35p1Map.statement .duty "人民防空通信、警报设施的管理单位"
    (decode := art35p1Map.decodeExact "必须保持人民防空通信、警报设施良好使用状态"
      "人民防空通信、警报设施必须保持良好使用状态")

@[legal_model] def art35p2Model : LegalModel (List PeacetimeClause) :=
  facility.reading.source.literalModel
    "设置在有关单位的警报设施由所在单位维护管理且不得擅自拆除。" "仅第 35 条第 2 款。" [.art35p2HostedFacilityDuty]
@[legal_model] def art35p2Map : LegalModel.EnumerationMapping art35p2Model :=
  art35p2Model.mapSingleExplicit "设置在有关单位的人民防空警报设施，由其所在单位维护管理，不得擅自拆除" [.art35p2HostedFacilityDuty]
@[norm_projection] def art35p2Projection : LegalModel.EnumerationProjection art35p2Model :=
  art35p2Map.statement .duty "所在单位"
    (decode := art35p2Map.decodeExact "对设置在本单位的人民防空警报设施进行维护管理，不得擅自拆除"
      "设置在有关单位的人民防空警报设施，由其所在单位维护管理，不得擅自拆除")

@[legal_model] def art35p3AlarmModel : LegalModel (List PeacetimeClause) :=
  organizers.reading.source.literalModel
    "县级以上地方各级人民政府根据需要可以组织试鸣防空警报。" "仅第 35 条第 3 款前句。" [.art35p3TestAlarmAuthority]
@[legal_model] def art35p3AlarmMap : LegalModel.EnumerationMapping art35p3AlarmModel :=
  art35p3AlarmModel.mapSingleExplicit "县级以上地方各级人民政府根据需要可以组织试鸣防空警报" [.art35p3TestAlarmAuthority]
@[norm_projection] def art35p3AlarmProjection : LegalModel.EnumerationProjection art35p3AlarmModel :=
  art35p3AlarmMap.statement .authority "县级以上地方各级人民政府"
    (decode := art35p3AlarmMap.decodeExact "根据需要组织试鸣防空警报"
      "县级以上地方各级人民政府根据需要可以组织试鸣防空警报")
    (prerequisites := ["根据需要"])

@[legal_model] def art35p3NoticeModel : LegalModel (List PeacetimeClause) :=
  notice.reading.source.literalModel
    "并在试鸣的五日以前发布公告。" "仅第 35 条第 3 款后句。" [.art35p3FiveDayAdvanceNotice]
@[legal_model] def art35p3NoticeMap : LegalModel.EnumerationMapping art35p3NoticeModel :=
  art35p3NoticeModel.mapSingleExplicit "并在试鸣的五日以前发布公告" [.art35p3FiveDayAdvanceNotice]
@[norm_projection] def art35p3NoticeProjection : LegalModel.EnumerationProjection art35p3NoticeModel :=
  art35p3NoticeMap.statement .procedure "县级以上地方各级人民政府"
    (decode := art35p3NoticeMap.decodeExact "在试鸣的五日以前发布公告" "并在试鸣的五日以前发布公告")
    (prerequisites := ["组织试鸣防空警报"])
    (proceduralTiming := some "试鸣的五日以前")

end CnLaw.Semantics.CivilAirDefense.Peacetime
