import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国城乡规划法》选址、用地、建设与规划变动
2019-04-23 第二次修正并施行。https://www.mee.gov.cn/ywgz/fgbz/fl/201906/t20190605_705768.shtml

第36至38条对照取得国有土地使用权的程序，第40、43条比较核发与变更，
第44条核对自行拆除，第50条核对许可后补偿，第64条只查停建及非罚款处置分流。
每次核对同一项目。三值分别表示确证、否定、待核。冲突证据先按待核输入。
-/

namespace CnLaw.Semantics.UrbanPlanning.Permits
open CnLaw CnLaw.Organization

/-- 第36条。依次问是否须报送前申请、是否属于无须申请的其余项目。 -/
@[legal_model] def siting : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_050", "2019-04-23", 36, "1"⟩,
       "按照国家规定需要有关部门批准或者核准的建设项目，以划拨方式提供国有土地使用权的，建设单位在报送有关部门批准或者核准前，应当向城乡规划主管部门申请核发选址意见书。"⟩
     supporting := [⟨⟨⟨.registered "cn_04_050", "2019-04-23", 36, "2"⟩,
       "前款规定以外的建设项目不需要申请选址意见书。"⟩, .relatedProvision, "第二款以第一款范围的补集界定无须申请的项目。"⟩]
     methods := [.literal]
     conclusion := "建设单位须在报送前申请的条件是国家规定须批准或核准且采用划拨。仅备案不满足前一条件。"
     scopeNote := "核对建设项目的选址申请义务，不推断实际取得文书或其他用地手续。"
     externalFacts := ["按国家规定须批准或核准、以划拨方式提供国有土地使用权。"] },
   fun review allocated =>
     let required := review.and allocated
     (required, required.not)⟩

theorem siting_iff (r a : FactStatus) :
    (siting.expected r a).1 = .established ↔ r = .established ∧ a = .established :=
  FactStatus.and_eq_established_iff r a

theorem exemption_iff (r a : FactStatus) :
    (siting.expected r a).2 = .established ↔ r = .negated ∨ a = .negated := by
  cases r <;> cases a <;> decide

/-- 第37条。分别检查申请用地规划许可的义务和向土地主管部门申请时的持证门槛。
后者按实际取得证件核对，不能由项目手续完成推出。 -/
@[legal_model] def allocation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_050", "2019-04-23", 37, "1"⟩,
       "在城市、镇规划区内以划拨方式提供国有土地使用权的建设项目，经有关部门批准、核准、备案后，建设单位应当向城市、县人民政府城乡规划主管部门提出建设用地规划许可申请，由城市、县人民政府城乡规划主管部门依据控制性详细规划核定建设用地的位置、面积、允许建设的范围，核发建设用地规划许可证。"⟩
     supporting := [⟨⟨⟨.registered "cn_04_050", "2019-04-23", 37, "2"⟩,
       "建设单位在取得建设用地规划许可证后，方可向县级以上地方人民政府土地主管部门申请用地，经县级以上人民政府审批后，由土地主管部门划拨土地。"⟩, .relatedProvision, "申请用地以已经取得建设用地规划许可证为前提。"⟩]
     methods := [.literal]
     conclusion := "城市、镇规划区内划拨项目办完相应项目手续后须申请规划许可。另查申请用地前是否持证。"
     scopeNote := "限建设单位。第二项只判断本路径的持证条件，不判断审批或实际划拨。"
     externalFacts := ["城市或镇规划区、划拨国有土地使用权、相应批准核准备案手续已完成、申请用地前已取得用地规划证。"] },
   fun zone allocated cleared licensed =>
     let route := zone.and allocated
     (route.and cleared, route.and licensed)⟩

theorem allocation_steps (z a c l : FactStatus) :
    ((allocation.expected z a c l).1 = .established ↔
      (z = .established ∧ a = .established) ∧ c = .established) ∧
    ((allocation.expected z a c l).2 = .established ↔
      (z = .established ∧ a = .established) ∧ l = .established) := by
  simp only [allocation, FactStatus.and_eq_established_iff, iff_self, and_self]

/-- 仅需备案且已经备案的划拨项目可以同时无须选址申请而须申请用地规划许可。 -/
theorem filing_only (l : FactStatus) :
    siting.expected .negated .established = (.negated, .established) ∧
    allocation.expected .established .established .established l = (.established, l) := by
  cases l <;> decide

/-- 第38条。出让前禁令与取得出让用地项目的领证手续分别核对。 -/
@[legal_model] def grant :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_050", "2019-04-23", 38, "1"⟩,
       "在城市、镇规划区内以出让方式提供国有土地使用权的，在国有土地使用权出让前，城市、县人民政府城乡规划主管部门应当依据控制性详细规划，提出出让地块的位置、使用性质、开发强度等规划条件，作为国有土地使用权出让合同的组成部分。未确定规划条件的地块，不得出让国有土地使用权。"⟩
     supporting := [⟨⟨⟨.registered "cn_04_050", "2019-04-23", 38, "2"⟩,
       "以出让方式取得国有土地使用权的建设项目，建设单位在取得建设项目的批准、核准、备案文件和签订国有土地使用权出让合同后，向城市、县人民政府城乡规划主管部门领取建设用地规划许可证。"⟩, .relatedProvision, "第二款另列领取许可证前的文件与合同条件。"⟩]
     methods := [.literal]
     conclusion := "在城市、镇规划区内，未确定规划条件即禁止出让。领证须已有相应项目文件并已签约。"
     scopeNote := "限建设单位的国有土地使用权出让路径。规划区限定第一项。第二项仅查手续，不推断合同效力。"
     externalFacts := ["是否在城市、镇规划区、出让前规划条件已确定、领证前取得相应项目文件、领证前已签订出让合同。"] },
   fun zone fixed documents signed =>
     (zone.and fixed.not, documents.and signed)⟩

theorem grant_bar (z f d s : FactStatus) :
    (grant.expected z f d s).1 = .established ↔ z = .established ∧ f = .negated := by
  simp only [grant]
  cases z <;> cases f <;> decide

theorem collection_iff (z f d s : FactStatus) :
    (grant.expected z f d s).2 = .established ↔ d = .established ∧ s = .established :=
  FactStatus.and_eq_established_iff d s

example : grant.expected .established .negated .established .established =
    (.established, .established) := by decide

/-- 第40条第2款。分别核对额外材料义务和核发的规划符合性。 -/
@[legal_model] def works :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_050", "2019-04-23", 40, "2"⟩,
       "申请办理建设工程规划许可证，应当提交使用土地的有关证明文件、建设工程设计方案等材料。需要建设单位编制修建性详细规划的建设项目，还应当提交修建性详细规划。对符合控制性详细规划和规划条件的，由城市、县人民政府城乡规划主管部门或者省、自治区、直辖市人民政府确定的镇人民政府核发建设工程规划许可证。"⟩
     methods := [.literal]
     conclusion := "需要编制修建性详细规划才要求加交。核发的符合性须同时满足控制性详细规划和规划条件。"
     scopeNote := "限建设工程规划许可申请。首项为应交而未交，第二项不代替材料齐备或实际核发。"
     externalFacts := ["需建设单位编制、已提交修建性详细规划、符合控制性详细规划、符合规划条件。"] },
   fun needed submitted plan terms => (needed.and submitted.not, plan.and terms)⟩

theorem additional_missing (n s p t : FactStatus) :
    (works.expected n s p t).1 = .established ↔ n = .established ∧ s = .negated := by
  simp only [works]
  cases n <;> cases s <;> decide

theorem conformity_iff (n s p t : FactStatus) :
    (works.expected n s p t).2 = .established ↔ p = .established ∧ t = .established :=
  FactStatus.and_eq_established_iff p t

/-- 第43条。建设单位申请义务和主管部门不得批准的条件独立。 -/
@[legal_model] def change : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_050", "2019-04-23", 43, "1"⟩,
       "建设单位应当按照规划条件进行建设；确需变更的，必须向城市、县人民政府城乡规划主管部门提出申请。变更内容不符合控制性详细规划的，城乡规划主管部门不得批准。城市、县人民政府城乡规划主管部门应当及时将依法变更后的规划条件通报同级土地主管部门并公示。"⟩
     methods := [.literal]
     conclusion := "确需变更即须申请。拟变内容违反控制性详细规划即不得批准，必要性不能消除禁令。"
     scopeNote := "仅查建设单位拟变更规划条件的情形，不推出应予批准。"
     externalFacts := ["确需变更、变更内容符合控制性详细规划。"] },
   fun necessary conforms => (necessary, conforms.not)⟩

theorem necessary_but_barred (n p : FactStatus) :
    change.expected n p = (.established, .established) ↔ n = .established ∧ p = .negated := by
  cases n <;> cases p <;> decide

/-- 第43条两款。对已依法变更的条件，分开核查主管部门和建设单位的及时履行。 -/
@[legal_model] def followUp :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_050", "2019-04-23", 43, "2"⟩,
       "建设单位应当及时将依法变更后的规划条件报有关人民政府土地主管部门备案。"⟩
     supporting := [⟨change.reading.source, .relatedProvision, "第一款末句规定城乡规划主管部门的两项手续。"⟩]
     methods := [.literal]
     conclusion := "城乡规划主管部门须及时通报并公示，建设单位另须及时报备案。二者不能相互替代。"
     scopeNote := "限已经依法变更的规划条件，不判断变更生效时间。"
     externalFacts := ["及时通报同级土地主管部门、及时公示、建设单位及时向有关人民政府土地主管部门报备案。"] },
   fun notified publicized filed => (notified.and publicized, filed)⟩

theorem separate_duties (n p f : FactStatus) :
    followUp.expected n p f = (.established, .established) ↔
    (n = .established ∧ p = .established) ∧ f = .established := by
  simp [followUp, FactStatus.and_eq_established_iff]

example : followUp.expected .established .negated .established = (.negated, .established) := by decide

/-- 第44条。已批准的临时建设。以批准使用期限终点为零，负数表示期内提前完成，
正数表示迟延。未查明完成时间或终点时不计算。 -/
@[legal_model] def removal : LegalModel (FactStatus → Option Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_050", "2019-04-23", 44, "2"⟩,
       "临时建设应当在批准的使用期限内自行拆除。"⟩
     methods := [.literal]
     conclusion := "须自行拆除且在批准的使用期限内完成，终点完成仍属期内。"
     scopeNote := "对已进入使用期的项目查履行，不判断第66条处罚。未自行拆除时无须以假设日期推断。"
     assumptions := ["以核定的最小时间单位计相对差，不把批准期限换算成固定天数。"]
     externalFacts := ["是否已自行拆除、拆除完成相对批准终点的差值。"] },
   fun selfRemoved offset => selfRemoved.and (match offset with
     | none => .undetermined
     | some delta => .ofBool (decide (delta ≤ 0)))⟩

theorem removal_iff (r : FactStatus) (d : Int) :
    removal.expected r (some d) = .established ↔ r = .established ∧ d ≤ 0 := by
  by_cases h : d ≤ 0 <;> simp [removal, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

theorem removal_edges (r : FactStatus) :
    removal.expected r (some (-1)) = r ∧ removal.expected r (some 0) = r ∧
    removal.expected r (some 1) = .negated ∧
    removal.expected r none = (if r = .negated then .negated else .undetermined) := by
  cases r <;> decide

/-- 第50条第1款列举的文书，分别为选址意见书及用地、工程、乡村建设规划许可证。 -/
@[legal_model, legal_non_action] inductive Document where
  | opinion | land | worksPermit | rural
  deriving DecidableEq, Repr

@[legal_model] def documents : LegalModel (List Document) :=
  ⟨{ source := ⟨⟨.registered "cn_04_050", "2019-04-23", 50, "1"⟩,
       "在选址意见书、建设用地规划许可证、建设工程规划许可证或者乡村建设规划许可证发放后，因依法修改城乡规划给被许可人合法权益造成损失的，应当依法给予补偿。"⟩
     methods := [.literal]
     conclusion := "选址意见书与三类许可证并列，任一类即可满足文书种类要求。"
     scopeNote := "限第一款所列文书，不涉及第二款利害关系人。" },
   [.opinion, .land, .worksPermit, .rural]⟩

@[legal_model] def documentTerms : LegalModel.EnumerationMapping documents :=
  { entries := [("选址意见书", [.opinion]), ("建设用地规划许可证", [.land]),
                ("建设工程规划许可证", [.worksPermit]), ("乡村建设规划许可证", [.rural])] }

/-- 对同一被许可人、同一次规划修改，按文书逐一核对修改前发放情况。 -/
@[legal_model] def compensation :
    LegalModel ((Document → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := documents.reading.source
     methods := [.literal]
     conclusion := "至少一种文书先行发放，依法修改城乡规划并因此损害被许可人合法权益，触发依法补偿。"
     scopeNote := "只判断本款补偿条件，不确定补偿金额。"
     externalFacts := ["各类文书是否已在修改前发给该人、是否依法修改、修改与合法权益损失的因果关系。"] },
   fun issued lawful loss =>
     let prior := documents.expected.foldr (fun doc acc => (issued doc).or acc) FactStatus.negated
     prior.and (lawful.and loss)⟩

@[legal_auxiliary "三值析取的确证判据"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

theorem compensation_iff (i : Document → FactStatus) (l h : FactStatus) :
    compensation.expected i l h = .established ↔
    (i .opinion = .established ∨ i .land = .established ∨
     i .worksPermit = .established ∨ i .rural = .established) ∧
    l = .established ∧ h = .established := by
  simp [compensation, documents, FactStatus.and_eq_established_iff, either]

theorem opinion_alone (x : FactStatus) :
    compensation.expected (fun d => if d = .opinion then x else .negated)
      .established .established = x := by
  cases x <;> decide

/-- 第64条。依次记录停建、限期改正、可执行的限期拆除、不能拆除时的没收路径。 -/
@[legal_model] structure Measures where
  stop : FactStatus
  correct : FactStatus
  demolish : FactStatus
  confiscate : FactStatus
  deriving DecidableEq

/-- 分别取证无证建设、持证违规建设。二者同时确证时退回核实。 -/
@[legal_model] def enforcement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Measures) :=
  ⟨{ source := ⟨⟨.registered "cn_04_050", "2019-04-23", 64, "1"⟩,
       "未取得建设工程规划许可证或者未按照建设工程规划许可证的规定进行建设的，由县级以上地方人民政府城乡规划主管部门责令停止建设；尚可采取改正措施消除对规划实施的影响的，限期改正，处建设工程造价百分之五以上百分之十以下的罚款；无法采取改正措施消除影响的，限期拆除，不能拆除的，没收实物或者违法收入，可以并处建设工程造价百分之十以下的罚款。"⟩
     methods := [.literal]
     conclusion := "无证或违反所持证件的规定建设均须停建。能改正消除影响则限期改正，否则按能否拆除区分拆除和没收。"
     scopeNote := "限依法须持建设工程规划许可证的建设。只查非罚款措施，不选择没收实物或违法收入，不判断罚款。"
     externalFacts := ["无证建设、持证违规建设、能否改正消除影响、不能改正时能否拆除。"] },
   fun unlicensed deviation remediable removable =>
     if unlicensed = .established ∧ deviation = .established then
       ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩
     else
       let stop := unlicensed.or deviation
       let irreversible := stop.and remediable.not
       ⟨stop, stop.and remediable, irreversible.and removable, irreversible.and removable.not⟩⟩

theorem conflicting_reports (c r : FactStatus) :
    enforcement.expected .established .established c r =
      ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ := by rfl

theorem stop_iff (u d c r : FactStatus) :
    (enforcement.expected u d c r).stop = .established ↔
    (u = .established ∨ d = .established) ∧ ¬ (u = .established ∧ d = .established) := by
  cases u <;> cases d <;> simp [enforcement] <;> decide

theorem correction_controls (u d r : FactStatus)
    (h : ¬ (u = .established ∧ d = .established)) :
    enforcement.expected u d .established r =
      ⟨u.or d, u.or d, .negated, .negated⟩ := by
  simp only [enforcement, ite_eq_right h]
  cases u <;> cases d <;> cases r <;> rfl

theorem irreversible_routes (u d c r : FactStatus) :
    let m := enforcement.expected u d c r
    (m.demolish = .established ↔
      (m.stop = .established ∧ c = .negated) ∧ r = .established) ∧
    (m.confiscate = .established ↔
      (m.stop = .established ∧ c = .negated) ∧ r = .negated) := by
  have flip (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  by_cases h : u = .established ∧ d = .established <;>
    simp [enforcement, h, FactStatus.and_eq_established_iff, flip]

theorem pending_correction (u d : FactStatus) (h : (u.or d) = .established)
    (hc : ¬ (u = .established ∧ d = .established)) :
    enforcement.expected u d .undetermined .undetermined =
      ⟨.established, .undetermined, .undetermined, .undetermined⟩ := by
  simp only [enforcement, ite_eq_right hc, h]
  rfl

-- 按模型顺序核对主法源，并分别核对各模型的配套条款。
example :
    let position := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
    [siting.reading.source, allocation.reading.source, grant.reading.source, works.reading.source,
      change.reading.source, followUp.reading.source, removal.reading.source, documents.reading.source,
      compensation.reading.source, enforcement.reading.source].map position =
      [(36, "1"), (37, "1"), (38, "1"), (40, "2"), (43, "1"), (43, "2"), (44, "2"),
       (50, "1"), (50, "1"), (64, "1")] ∧
    [siting.reading.supporting, allocation.reading.supporting, grant.reading.supporting,
      followUp.reading.supporting].map (fun refs => refs.map (fun r => position r.source)) =
      [[(36, "2")], [(37, "2")], [(38, "2")], [(43, "1")]] := by decide

/-! ## NormVerify 逐条原文—规则机器对照投影（第36、37、38、40、43、44、50、64条） -/

/-- 第36条第1款申请核发选址意见书义务。 -/
@[legal_model, legal_non_action] inductive Art36p1Duty where
  | applyForSitingOpinion
  deriving DecidableEq, Repr

@[legal_model] def art36p1Scope : LegalModel (List Art36p1Duty) :=
  ⟨siting.reading, [.applyForSitingOpinion]⟩

@[legal_model] def art36p1Mapping : LegalModel.EnumerationMapping art36p1Scope :=
  art36p1Scope.mapSingle
    "按照国家规定需要有关部门批准或者核准的建设项目，以划拨方式提供国有土地使用权的，建设单位在报送有关部门批准或者核准前，应当向城乡规划主管部门申请核发选址意见书"

@[norm_projection] def art36p1Projection :
    LegalModel.EnumerationProjection art36p1Scope :=
  art36p1Mapping.statement .duty "建设单位"
    (decode := art36p1Mapping.decodeWrapped
      "按照国家规定需要有关部门批准或者核准的建设项目，以划拨方式提供国有土地使用权的，建设单位在报送有关部门批准或者核准前，")
    (prerequisites := ["按照国家规定需要有关部门批准或者核准的建设项目，以划拨方式提供国有土地使用权的"])
    (proceduralTiming := some "报送有关部门批准或者核准前")

/-- 第36条第2款豁免申请选址意见书。 -/
@[legal_model, legal_non_action] inductive Art36p2Exemption where
  | exemptFromSitingOpinion
  deriving DecidableEq, Repr

@[legal_model] def art36p2Scope : LegalModel (List Art36p2Exemption) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 36) "2"
    "前款规定以外的建设项目不需要申请选址意见书。").literalModel
    "第一款规定以外的建设项目不需要申请选址意见书。"
    "对应第36条第2款。"
    [.exemptFromSitingOpinion]

@[legal_model] def art36p2Mapping : LegalModel.EnumerationMapping art36p2Scope :=
  art36p2Scope.mapSingle "前款规定以外的建设项目不需要申请选址意见书"

@[norm_projection] def art36p2Projection :
    LegalModel.EnumerationProjection art36p2Scope :=
  art36p2Mapping.statement .exemption "建设单位"
    (decode := art36p2Mapping.decodeWrapped "前款规定以外的建设项目")
    (prerequisites := ["前款规定以外的建设项目"])

/-- 第37条第1款前置适用条件词项映射（补足上游抽取省略句首部分）。 -/
@[legal_model, legal_non_action] inductive Art37p1Premise where
  | urbanTownAllocatedProject
  | approvedOrFiled
  deriving DecidableEq, Repr

@[legal_model] def art37p1PremiseScope : LegalModel (List Art37p1Premise) :=
  ⟨allocation.reading, [.urbanTownAllocatedProject, .approvedOrFiled]⟩

@[legal_model] def art37p1PremiseMapping : LegalModel.EnumerationMapping art37p1PremiseScope :=
  art37p1PremiseScope.mapAtoms
    [("在城市、镇规划区内以划拨方式提供国有土地使用权的建设项目", .urbanTownAllocatedProject),
     ("经有关部门批准、核准、备案后", .approvedOrFiled)]

/-- 第37条第1款前段：划拨项目建设单位申请建设用地规划许可。 -/
@[legal_model, legal_non_action] inductive Art37p1ApplyDuty where
  | applyForLandUsePermit
  deriving DecidableEq, Repr

@[legal_model] def art37p1ApplyScope : LegalModel (List Art37p1ApplyDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 37) "1"
    "建设单位应当向城市、县人民政府城乡规划主管部门提出建设用地规划许可申请").literalModel
    "建设单位须向城市、县人民政府城乡规划主管部门提出建设用地规划许可申请。"
    "对应第37条第1款第1抽取记录。"
    [.applyForLandUsePermit]

@[legal_model] def art37p1ApplyMapping : LegalModel.EnumerationMapping art37p1ApplyScope :=
  art37p1ApplyScope.mapSingle "建设单位应当向城市、县人民政府城乡规划主管部门提出建设用地规划许可申请"

@[norm_projection] def art37p1ApplyProjection :
    LegalModel.EnumerationProjection art37p1ApplyScope :=
  art37p1ApplyMapping.statement .duty "建设单位"
    (decode := art37p1ApplyMapping.decodeWrapped "建设单位应当")
    (prerequisites := ["在城市、镇规划区内以划拨方式提供国有土地使用权的建设项目", "经有关部门批准、核准、备案后"])

/-- 第37条第1款后段：规划主管部门核定用地并核发建设用地规划许可证。 -/
@[legal_model, legal_non_action] inductive Art37p1IssuePower where
  | verifyAndIssueLandUsePermit
  deriving DecidableEq, Repr

@[legal_model] def art37p1IssueScope : LegalModel (List Art37p1IssuePower) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 37) "1"
    "由城市、县人民政府城乡规划主管部门依据控制性详细规划核定建设用地的位置、面积、允许建设的范围，核发建设用地规划许可证").literalModel
    "城市、县人民政府城乡规划主管部门依据控制性详细规划核定用地并核发建设用地规划许可证。"
    "对应第37条第1款第2抽取记录。"
    [.verifyAndIssueLandUsePermit]

@[legal_model] def art37p1IssueMapping : LegalModel.EnumerationMapping art37p1IssueScope :=
  art37p1IssueScope.mapSingle
    "由城市、县人民政府城乡规划主管部门依据控制性详细规划核定建设用地的位置、面积、允许建设的范围，核发建设用地规划许可证"

@[norm_projection] def art37p1IssueProjection :
    LegalModel.EnumerationProjection art37p1IssueScope :=
  art37p1IssueMapping.statement .authority "城市、县人民政府城乡规划主管部门"
    (decode := art37p1IssueMapping.decodeWrapped "由城市、县人民政府城乡规划主管部门")
    (prerequisites := ["建设单位提出申请"])

/-- 第37条第2款前段：取得建设用地规划许可证后方可申请用地。 -/
@[legal_model, legal_non_action] inductive Art37p2ApplyPerm where
  | applyForLandAfterPermit
  deriving DecidableEq, Repr

@[legal_model] def art37p2ApplyScope : LegalModel (List Art37p2ApplyPerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 37) "2"
    "建设单位在取得建设用地规划许可证后，方可向县级以上地方人民政府土地主管部门申请用地").literalModel
    "建设单位在取得建设用地规划许可证后方可向县级以上地方人民政府土地主管部门申请用地。"
    "对应第37条第2款第1抽取记录。"
    [.applyForLandAfterPermit]

@[legal_model] def art37p2ApplyMapping : LegalModel.EnumerationMapping art37p2ApplyScope :=
  art37p2ApplyScope.mapSingle
    "建设单位在取得建设用地规划许可证后，方可向县级以上地方人民政府土地主管部门申请用地"

@[norm_projection] def art37p2ApplyProjection :
    LegalModel.EnumerationProjection art37p2ApplyScope :=
  art37p2ApplyMapping.statement .permission "建设单位"
    (decode := art37p2ApplyMapping.decodeWrapped "建设单位在取得建设用地规划许可证后，方可")
    (prerequisites := ["取得建设用地规划许可证后"])

/-- 第37条第2款中段：县级以上人民政府审批用地。 -/
@[legal_model, legal_non_action] inductive Art37p2ApprovePower where
  | approveLandApplication
  deriving DecidableEq, Repr

@[legal_model] def art37p2ApproveScope : LegalModel (List Art37p2ApprovePower) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 37) "2"
    "经县级以上人民政府审批后").literalModel
    "县级以上人民政府行使划拨用地审批权。"
    "对应第37条第2款第2抽取记录。"
    [.approveLandApplication]

@[legal_model] def art37p2ApproveMapping : LegalModel.EnumerationMapping art37p2ApproveScope :=
  art37p2ApproveScope.mapSingle "经县级以上人民政府审批后"

@[norm_projection] def art37p2ApproveProjection :
    LegalModel.EnumerationProjection art37p2ApproveScope :=
  art37p2ApproveMapping.statement .authority "县级以上人民政府"
    (decode := art37p2ApproveMapping.decodeExact "审批用地" "经县级以上人民政府审批后")
    (prerequisites := ["建设单位申请用地"])

/-- 第37条第2款后段：土地主管部门划拨土地。 -/
@[legal_model, legal_non_action] inductive Art37p2AllocatePower where
  | allocateStateLand
  deriving DecidableEq, Repr

@[legal_model] def art37p2AllocateScope : LegalModel (List Art37p2AllocatePower) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 37) "2"
    "由土地主管部门划拨土地").literalModel
    "经县级以上人民政府审批后，由土地主管部门划拨土地。"
    "对应第37条第2款第3抽取记录。"
    [.allocateStateLand]

@[legal_model] def art37p2AllocateMapping : LegalModel.EnumerationMapping art37p2AllocateScope :=
  art37p2AllocateScope.mapSingle "由土地主管部门划拨土地"

@[norm_projection] def art37p2AllocateProjection :
    LegalModel.EnumerationProjection art37p2AllocateScope :=
  art37p2AllocateMapping.statement .authority "土地主管部门"
    (decode := art37p2AllocateMapping.decodeWrapped "由土地主管部门")
    (prerequisites := ["经县级以上人民政府审批后"])

/-- 第38条第1款前置条件词项映射（补足上游抽取省略句首部分）。 -/
@[legal_model, legal_non_action] inductive Art38p1Premise where
  | urbanTownGrantedLand
  | beforeLandGrant
  deriving DecidableEq, Repr

@[legal_model] def art38p1PremiseScope : LegalModel (List Art38p1Premise) :=
  ⟨grant.reading, [.urbanTownGrantedLand, .beforeLandGrant]⟩

@[legal_model] def art38p1PremiseMapping : LegalModel.EnumerationMapping art38p1PremiseScope :=
  art38p1PremiseScope.mapAtoms
    [("在城市、镇规划区内以出让方式提供国有土地使用权的", .urbanTownGrantedLand),
     ("在国有土地使用权出让前", .beforeLandGrant)]

/-- 第38条第1款前句：出让前提出规划条件作为出让合同组成部分。 -/
@[legal_model, legal_non_action] inductive Art38p1ConditionsDuty where
  | specifyPlanningConditions
  deriving DecidableEq, Repr

@[legal_model] def art38p1ConditionsScope : LegalModel (List Art38p1ConditionsDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 38) "1"
    "城市、县人民政府城乡规划主管部门应当依据控制性详细规划，提出出让地块的位置、使用性质、开发强度等规划条件，作为国有土地使用权出让合同的组成部分").literalModel
    "出让前规划主管部门应当依据控制性详细规划提出规划条件作为出让合同组成部分。"
    "对应第38条第1款第1抽取记录。"
    [.specifyPlanningConditions]

@[legal_model] def art38p1ConditionsMapping : LegalModel.EnumerationMapping art38p1ConditionsScope :=
  art38p1ConditionsScope.mapSingle
    "城市、县人民政府城乡规划主管部门应当依据控制性详细规划，提出出让地块的位置、使用性质、开发强度等规划条件，作为国有土地使用权出让合同的组成部分"

@[norm_projection] def art38p1ConditionsProjection :
    LegalModel.EnumerationProjection art38p1ConditionsScope :=
  art38p1ConditionsMapping.statement .duty "城市、县人民政府城乡规划主管部门"
    (decode := art38p1ConditionsMapping.decodeWrapped "城市、县人民政府城乡规划主管部门应当")
    (prerequisites := ["在城市、镇规划区内以出让方式提供国有土地使用权的", "在国有土地使用权出让前"])
    (proceduralTiming := some "在国有土地使用权出让前")

/-- 第38条第1款后句：未确定规划条件的地块不得出让国有土地使用权。 -/
@[legal_model, legal_non_action] inductive Art38p1GrantBar where
  | noGrantWithoutConditions
  deriving DecidableEq, Repr

@[legal_model] def art38p1BarScope : LegalModel (List Art38p1GrantBar) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 38) "1"
    "未确定规划条件的地块，不得出让国有土地使用权").literalModel
    "未确定规划条件的地块不得出让国有土地使用权。"
    "对应第38条第1款第2抽取记录。"
    [.noGrantWithoutConditions]

@[legal_model] def art38p1BarMapping : LegalModel.EnumerationMapping art38p1BarScope :=
  art38p1BarScope.mapSingle "未确定规划条件的地块，不得出让国有土地使用权"

@[norm_projection] def art38p1BarProjection :
    LegalModel.EnumerationProjection art38p1BarScope :=
  art38p1BarMapping.statement .prohibition "任何单位"
    (decode := art38p1BarMapping.decodeWrapped "未确定规划条件的地块，不得")
    (prerequisites := ["未确定规划条件的地块"])

/-- 第38条第2款前置项目范围词项映射（补足上游抽取省略句首部分）。 -/
@[legal_model, legal_non_action] inductive Art38p2Premise where
  | grantedLandProject
  deriving DecidableEq, Repr

@[legal_model] def art38p2PremiseScope : LegalModel (List Art38p2Premise) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 38) "2"
    "以出让方式取得国有土地使用权的建设项目，建设单位在取得建设项目的批准、核准、备案文件和签订国有土地使用权出让合同后，向城市、县人民政府城乡规划主管部门领取建设用地规划许可证。").literalModel
    "以出让方式取得国有土地使用权的建设项目适用本款领证程序。"
    "对应第38条第2款前置范围。"
    [.grantedLandProject]

@[legal_model] def art38p2PremiseMapping : LegalModel.EnumerationMapping art38p2PremiseScope :=
  art38p2PremiseScope.mapSingle "以出让方式取得国有土地使用权的建设项目"

/-- 第38条第2款：出让用地建设单位领取建设用地规划许可证。 -/
@[legal_model, legal_non_action] inductive Art38p2CollectDuty where
  | collectLandUsePermit
  deriving DecidableEq, Repr

@[legal_model] def art38p2Scope : LegalModel (List Art38p2CollectDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 38) "2"
    "建设单位在取得建设项目的批准、核准、备案文件和签订国有土地使用权出让合同后，向城市、县人民政府城乡规划主管部门领取建设用地规划许可证").literalModel
    "出让用地项目在取得批准、核准、备案文件并签订出让合同后领取建设用地规划许可证。"
    "对应第38条第2款抽取记录。"
    [.collectLandUsePermit]

@[legal_model] def art38p2Mapping : LegalModel.EnumerationMapping art38p2Scope :=
  art38p2Scope.mapSingle
    "建设单位在取得建设项目的批准、核准、备案文件和签订国有土地使用权出让合同后，向城市、县人民政府城乡规划主管部门领取建设用地规划许可证"

@[norm_projection] def art38p2Projection :
    LegalModel.EnumerationProjection art38p2Scope :=
  art38p2Mapping.statement .duty "建设单位"
    (decode := art38p2Mapping.decodeWrapped
      "建设单位在取得建设项目的批准、核准、备案文件和签订国有土地使用权出让合同后，")
    (prerequisites := ["以出让方式取得国有土地使用权的建设项目", "取得建设项目的批准、核准、备案文件和签订国有土地使用权出让合同后"])

/-- 第38条第3款：不得在建设用地规划许可证中擅自改变规划条件。 -/
@[legal_model, legal_non_action] inductive Art38p3NoAlterRule where
  | noUnauthorizedConditionAlteration
  deriving DecidableEq, Repr

@[legal_model] def art38p3Scope : LegalModel (List Art38p3NoAlterRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 38) "3"
    "城市、县人民政府城乡规划主管部门不得在建设用地规划许可证中，擅自改变作为国有土地使用权出让合同组成部分的规划条件").literalModel
    "规划主管部门不得在建设用地规划许可证中擅自改变出让合同组成部分的规划条件。"
    "对应第38条第3款。"
    [.noUnauthorizedConditionAlteration]

@[legal_model] def art38p3Mapping : LegalModel.EnumerationMapping art38p3Scope :=
  art38p3Scope.mapSingle
    "城市、县人民政府城乡规划主管部门不得在建设用地规划许可证中，擅自改变作为国有土地使用权出让合同组成部分的规划条件"

@[norm_projection] def art38p3Projection :
    LegalModel.EnumerationProjection art38p3Scope :=
  art38p3Mapping.statement .prohibition "城市、县人民政府城乡规划主管部门"
    (decode := art38p3Mapping.decodeExact
      "在建设用地规划许可证中擅自改变作为国有土地使用权出让合同组成部分的规划条件"
      "城市、县人民政府城乡规划主管部门不得在建设用地规划许可证中，擅自改变作为国有土地使用权出让合同组成部分的规划条件")

/-- 第40条第1款前置工程范围词项映射（补足上游抽取省略句首部分）。 -/
@[legal_model, legal_non_action] inductive Art40p1Premise where
  | urbanTownEngineeringConstruction
  deriving DecidableEq, Repr

@[legal_model] def art40p1PremiseScope : LegalModel (List Art40p1Premise) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 40) "1"
    "在城市、镇规划区内进行建筑物、构筑物、道路、管线和其他工程建设的，建设单位或者个人应当向城市、县人民政府城乡规划主管部门或者省、自治区、直辖市人民政府确定的镇人民政府申请办理建设工程规划许可证。").literalModel
    "在城市、镇规划区内进行建筑物、构筑物、道路、管线和其他工程建设的适用本款许可申请义务。"
    "对应第40条第1款前置范围。"
    [.urbanTownEngineeringConstruction]

@[legal_model] def art40p1PremiseMapping : LegalModel.EnumerationMapping art40p1PremiseScope :=
  art40p1PremiseScope.mapSingle "在城市、镇规划区内进行建筑物、构筑物、道路、管线和其他工程建设的"

/-- 第40条第1款：申请办理建设工程规划许可证义务。 -/
@[legal_model, legal_non_action] inductive Art40p1ApplyDuty where
  | applyForConstructionPermit
  deriving DecidableEq, Repr

@[legal_model] def art40p1Scope : LegalModel (List Art40p1ApplyDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 40) "1"
    "建设单位或者个人应当向城市、县人民政府城乡规划主管部门或者省、自治区、直辖市人民政府确定的镇人民政府申请办理建设工程规划许可证").literalModel
    "在城市、镇规划区内进行建设工程的建设单位或者个人须申请办理建设工程规划许可证。"
    "对应第40条第1款抽取记录。"
    [.applyForConstructionPermit]

@[legal_model] def art40p1Mapping : LegalModel.EnumerationMapping art40p1Scope :=
  art40p1Scope.mapSingle
    "建设单位或者个人应当向城市、县人民政府城乡规划主管部门或者省、自治区、直辖市人民政府确定的镇人民政府申请办理建设工程规划许可证"

@[norm_projection] def art40p1Projection :
    LegalModel.EnumerationProjection art40p1Scope :=
  art40p1Mapping.statement .duty "建设单位或者个人"
    (decode := art40p1Mapping.decodeWrapped "建设单位或者个人应当")
    (prerequisites := ["在城市、镇规划区内进行建筑物、构筑物、道路、管线和其他工程建设的"])

/-- 第40条第2款前段：申请办理建设工程规划许可证应提交的材料义务。 -/
@[legal_model, legal_non_action] inductive Art40p2MaterialsDuty where
  | submitConstructionMaterials
  deriving DecidableEq, Repr

@[legal_model] def art40p2MaterialsScope : LegalModel (List Art40p2MaterialsDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 40) "2"
    "申请办理建设工程规划许可证，应当提交使用土地的有关证明文件、建设工程设计方案等材料。需要建设单位编制修建性详细规划的建设项目，还应当提交修建性详细规划").literalModel
    "申请办理建设工程规划许可证须提交土地证明、设计方案等材料；需编制修建性详细规划的还须一并提交。"
    "对应第40条第2款第1抽取记录。"
    [.submitConstructionMaterials]

@[legal_model] def art40p2MaterialsMapping : LegalModel.EnumerationMapping art40p2MaterialsScope :=
  art40p2MaterialsScope.mapSingle
    "申请办理建设工程规划许可证，应当提交使用土地的有关证明文件、建设工程设计方案等材料。需要建设单位编制修建性详细规划的建设项目，还应当提交修建性详细规划"

@[norm_projection] def art40p2MaterialsProjection :
    LegalModel.EnumerationProjection art40p2MaterialsScope :=
  art40p2MaterialsMapping.statement .duty "建设单位或者个人"
    (decode := art40p2MaterialsMapping.decodeExact
      "提交使用土地的有关证明文件、建设工程设计方案等材料；需要编制修建性详细规划的，还应当提交修建性详细规划"
      "申请办理建设工程规划许可证，应当提交使用土地的有关证明文件、建设工程设计方案等材料。需要建设单位编制修建性详细规划的建设项目，还应当提交修建性详细规划")
    (prerequisites := ["申请办理建设工程规划许可证"])

/-- 第40条第2款后段：对符合控规与规划条件的核发建设工程规划许可证。 -/
@[legal_model, legal_non_action] inductive Art40p2IssuePower where
  | issueConstructionPermit
  deriving DecidableEq, Repr

@[legal_model] def art40p2IssueScope : LegalModel (List Art40p2IssuePower) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 40) "2"
    "对符合控制性详细规划和规划条件的，由城市、县人民政府城乡规划主管部门或者省、自治区、直辖市人民政府确定的镇人民政府核发建设工程规划许可证").literalModel
    "对符合控制性详细规划和规划条件的，由有权机关核发建设工程规划许可证。"
    "对应第40条第2款第2抽取记录。"
    [.issueConstructionPermit]

@[legal_model] def art40p2IssueMapping : LegalModel.EnumerationMapping art40p2IssueScope :=
  art40p2IssueScope.mapSingle
    "对符合控制性详细规划和规划条件的，由城市、县人民政府城乡规划主管部门或者省、自治区、直辖市人民政府确定的镇人民政府核发建设工程规划许可证"

@[norm_projection] def art40p2IssueProjection :
    LegalModel.EnumerationProjection art40p2IssueScope :=
  art40p2IssueMapping.statement .authority
    "城市、县人民政府城乡规划主管部门或者省、自治区、直辖市人民政府确定的镇人民政府"
    (decode := art40p2IssueMapping.decodeWrapped
      "对符合控制性详细规划和规划条件的，由城市、县人民政府城乡规划主管部门或者省、自治区、直辖市人民政府确定的镇人民政府")
    (prerequisites := ["对符合控制性详细规划和规划条件的"])

/-- 第40条第3款：公布经审定的修建性详细规划、建设工程设计方案总平面图义务。 -/
@[legal_model, legal_non_action] inductive Art40p3PublishDuty where
  | publishApprovedSitePlans
  deriving DecidableEq, Repr

@[legal_model] def art40p3Scope : LegalModel (List Art40p3PublishDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 40) "3"
    "城市、县人民政府城乡规划主管部门或者省、自治区、直辖市人民政府确定的镇人民政府应当依法将经审定的修建性详细规划、建设工程设计方案的总平面图予以公布").literalModel
    "有权机关应当依法公布经审定的修建性详细规划、建设工程设计方案总平面图。"
    "对应第40条第3款。"
    [.publishApprovedSitePlans]

@[legal_model] def art40p3Mapping : LegalModel.EnumerationMapping art40p3Scope :=
  art40p3Scope.mapSingle
    "城市、县人民政府城乡规划主管部门或者省、自治区、直辖市人民政府确定的镇人民政府应当依法将经审定的修建性详细规划、建设工程设计方案的总平面图予以公布"

@[norm_projection] def art40p3Projection :
    LegalModel.EnumerationProjection art40p3Scope :=
  art40p3Mapping.statement .duty
    "城市、县人民政府城乡规划主管部门或者省、自治区、直辖市人民政府确定的镇人民政府"
    (decode := art40p3Mapping.decodeWrapped
      "城市、县人民政府城乡规划主管部门或者省、自治区、直辖市人民政府确定的镇人民政府应当")

/-- 第43条第1款第1句前段：建设单位按照规划条件建设义务。 -/
@[legal_model, legal_non_action] inductive Art43p1BuildDuty where
  | buildPerPlanningConditions
  deriving DecidableEq, Repr

@[legal_model] def art43p1BuildScope : LegalModel (List Art43p1BuildDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 43) "1"
    "建设单位应当按照规划条件进行建设").literalModel
    "建设单位应当按照规划条件进行建设。"
    "对应第43条第1款第1抽取记录。"
    [.buildPerPlanningConditions]

@[legal_model] def art43p1BuildMapping : LegalModel.EnumerationMapping art43p1BuildScope :=
  art43p1BuildScope.mapSingle "建设单位应当按照规划条件进行建设"

@[norm_projection] def art43p1BuildProjection :
    LegalModel.EnumerationProjection art43p1BuildScope :=
  art43p1BuildMapping.statement .duty "建设单位"
    (decode := art43p1BuildMapping.decodeWrapped "建设单位应当")

/-- 第43条第1款第1句后段：确需变更规划条件的申请义务。 -/
@[legal_model, legal_non_action] inductive Art43p1ChangeApplyDuty where
  | applyToChangeConditions
  deriving DecidableEq, Repr

@[legal_model] def art43p1ChangeApplyScope : LegalModel (List Art43p1ChangeApplyDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 43) "1"
    "确需变更的，必须向城市、县人民政府城乡规划主管部门提出申请").literalModel
    "确需变更规划条件的必须向城市、县人民政府城乡规划主管部门提出申请。"
    "对应第43条第1款第2抽取记录。"
    [.applyToChangeConditions]

@[legal_model] def art43p1ChangeApplyMapping : LegalModel.EnumerationMapping art43p1ChangeApplyScope :=
  art43p1ChangeApplyScope.mapSingle "确需变更的，必须向城市、县人民政府城乡规划主管部门提出申请"

@[norm_projection] def art43p1ChangeApplyProjection :
    LegalModel.EnumerationProjection art43p1ChangeApplyScope :=
  art43p1ChangeApplyMapping.statement .duty "建设单位"
    (decode := art43p1ChangeApplyMapping.decodeWrapped "确需变更的，必须")
    (prerequisites := ["确需变更规划条件"])

/-- 第43条第1款第2句：变更内容不符合控规的不得批准。 -/
@[legal_model, legal_non_action] inductive Art43p1NoApproveBar where
  | noApproveNonConformingChange
  deriving DecidableEq, Repr

@[legal_model] def art43p1NoApproveScope : LegalModel (List Art43p1NoApproveBar) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 43) "1"
    "变更内容不符合控制性详细规划的，城乡规划主管部门不得批准").literalModel
    "变更内容不符合控制性详细规划的，城乡规划主管部门不得批准。"
    "对应第43条第1款第3抽取记录。"
    [.noApproveNonConformingChange]

@[legal_model] def art43p1NoApproveMapping : LegalModel.EnumerationMapping art43p1NoApproveScope :=
  art43p1NoApproveScope.mapSingle "变更内容不符合控制性详细规划的，城乡规划主管部门不得批准"

@[norm_projection] def art43p1NoApproveProjection :
    LegalModel.EnumerationProjection art43p1NoApproveScope :=
  art43p1NoApproveMapping.statement .prohibition "城乡规划主管部门"
    (decode := art43p1NoApproveMapping.decodeExact
      "批准变更内容不符合控制性详细规划的申请"
      "变更内容不符合控制性详细规划的，城乡规划主管部门不得批准")
    (prerequisites := ["变更内容不符合控制性详细规划的"])

/-- 第43条第1款第3句：规划主管部门及时通报同级土地主管部门并公示。 -/
@[legal_model, legal_non_action] inductive Art43p1NotifyDuty where
  | notifyAndPublicizeChangedConditions
  deriving DecidableEq, Repr

@[legal_model] def art43p1NotifyScope : LegalModel (List Art43p1NotifyDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 43) "1"
    "城市、县人民政府城乡规划主管部门应当及时将依法变更后的规划条件通报同级土地主管部门并公示").literalModel
    "规划主管部门应当及时将依法变更后的规划条件通报同级土地主管部门并公示。"
    "对应第43条第1款第4抽取记录。"
    [.notifyAndPublicizeChangedConditions]

@[legal_model] def art43p1NotifyMapping : LegalModel.EnumerationMapping art43p1NotifyScope :=
  art43p1NotifyScope.mapSingle
    "城市、县人民政府城乡规划主管部门应当及时将依法变更后的规划条件通报同级土地主管部门并公示"

@[norm_projection] def art43p1NotifyProjection :
    LegalModel.EnumerationProjection art43p1NotifyScope :=
  art43p1NotifyMapping.statement .duty "城市、县人民政府城乡规划主管部门"
    (decode := art43p1NotifyMapping.decodeWrapped "城市、县人民政府城乡规划主管部门应当")
    (prerequisites := ["依法变更规划条件后"])
    (proceduralTiming := some "及时")

/-- 第43条第2款：建设单位及时将变更后规划条件报土地主管部门备案。 -/
@[legal_model, legal_non_action] inductive Art43p2FilingDuty where
  | fileChangedConditionsWithLandDept
  deriving DecidableEq, Repr

@[legal_model] def art43p2Scope : LegalModel (List Art43p2FilingDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 43) "2"
    "建设单位应当及时将依法变更后的规划条件报有关人民政府土地主管部门备案").literalModel
    "建设单位应当及时将依法变更后的规划条件报有关人民政府土地主管部门备案。"
    "对应第43条第2款。"
    [.fileChangedConditionsWithLandDept]

@[legal_model] def art43p2Mapping : LegalModel.EnumerationMapping art43p2Scope :=
  art43p2Scope.mapSingle "建设单位应当及时将依法变更后的规划条件报有关人民政府土地主管部门备案"

@[norm_projection] def art43p2Projection :
    LegalModel.EnumerationProjection art43p2Scope :=
  art43p2Mapping.statement .duty "建设单位"
    (decode := art43p2Mapping.decodeWrapped "建设单位应当")
    (prerequisites := ["依法变更规划条件后"])
    (proceduralTiming := some "及时")

/-- 第44条第1款前句：临时建设须经城乡规划主管部门批准。 -/
@[legal_model, legal_non_action] inductive Art44p1ApprovalDuty where
  | obtainTempConstructionApproval
  deriving DecidableEq, Repr

@[legal_model] def art44p1ApprovalScope : LegalModel (List Art44p1ApprovalDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 44) "1"
    "在城市、镇规划区内进行临时建设的，应当经城市、县人民政府城乡规划主管部门批准").literalModel
    "在城市、镇规划区内进行临时建设的须经城市、县人民政府城乡规划主管部门批准。"
    "对应第44条第1款第1抽取记录。"
    [.obtainTempConstructionApproval]

@[legal_model] def art44p1ApprovalMapping : LegalModel.EnumerationMapping art44p1ApprovalScope :=
  art44p1ApprovalScope.mapSingle
    "在城市、镇规划区内进行临时建设的，应当经城市、县人民政府城乡规划主管部门批准"

@[norm_projection] def art44p1ApprovalProjection :
    LegalModel.EnumerationProjection art44p1ApprovalScope :=
  art44p1ApprovalMapping.statement .duty "建设单位或者个人"
    (decode := art44p1ApprovalMapping.decodeWrapped "在城市、镇规划区内进行临时建设的，应当")
    (prerequisites := ["在城市、镇规划区内进行临时建设的"])

/-- 第44条第1款后句：影响规划实施或交通、市容、安全等的临时建设不得批准。 -/
@[legal_model, legal_non_action] inductive Art44p1NoApproveBar where
  | noApproveHarmfulTempConstruction
  deriving DecidableEq, Repr

@[legal_model] def art44p1BarScope : LegalModel (List Art44p1NoApproveBar) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 44) "1"
    "临时建设影响近期建设规划或者控制性详细规划的实施以及交通、市容、安全等的，不得批准").literalModel
    "影响规划实施及交通、市容、安全等的临时建设不得批准。"
    "对应第44条第1款第2抽取记录。"
    [.noApproveHarmfulTempConstruction]

@[legal_model] def art44p1BarMapping : LegalModel.EnumerationMapping art44p1BarScope :=
  art44p1BarScope.mapSingle
    "临时建设影响近期建设规划或者控制性详细规划的实施以及交通、市容、安全等的，不得批准"

@[norm_projection] def art44p1BarProjection :
    LegalModel.EnumerationProjection art44p1BarScope :=
  art44p1BarMapping.statement .prohibition "城市、县人民政府城乡规划主管部门"
    (decode := art44p1BarMapping.decodeExact
      "批准临时建设"
      "临时建设影响近期建设规划或者控制性详细规划的实施以及交通、市容、安全等的，不得批准")
    (prerequisites := ["临时建设影响近期建设规划或者控制性详细规划的实施以及交通、市容、安全等的"])

/-- 第44条第2款：临时建设在批准使用期限内自行拆除义务。 -/
@[legal_model, legal_non_action] inductive Art44p2RemoveDuty where
  | selfDemolishWithinApprovedTerm
  deriving DecidableEq, Repr

@[legal_model] def art44p2Scope : LegalModel (List Art44p2RemoveDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 44) "2"
    "临时建设应当在批准的使用期限内自行拆除").literalModel
    "临时建设应当在批准的使用期限内自行拆除。"
    "对应第44条第2款。"
    [.selfDemolishWithinApprovedTerm]

@[legal_model] def art44p2Mapping : LegalModel.EnumerationMapping art44p2Scope :=
  art44p2Scope.mapSingle "临时建设应当在批准的使用期限内自行拆除"

@[norm_projection] def art44p2Projection :
    LegalModel.EnumerationProjection art44p2Scope :=
  art44p2Mapping.statement .duty "建设单位或者个人"
    (decode := art44p2Mapping.decodeExact "自行拆除临时建设" "临时建设应当在批准的使用期限内自行拆除")
    (prerequisites := ["临时建设"])
    (proceduralTiming := some "在批准的使用期限内")

/-- 第44条第3款：省级人民政府制定临时建设和临时用地规划管理具体办法权限。 -/
@[legal_model, legal_non_action] inductive Art44p3RulemakingPower where
  | formulateTempManagementRules
  deriving DecidableEq, Repr

@[legal_model] def art44p3Scope : LegalModel (List Art44p3RulemakingPower) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 44) "3"
    "临时建设和临时用地规划管理的具体办法，由省、自治区、直辖市人民政府制定").literalModel
    "临时建设和临时用地规划管理的具体办法由省级人民政府制定。"
    "对应第44条第3款。"
    [.formulateTempManagementRules]

@[legal_model] def art44p3Mapping : LegalModel.EnumerationMapping art44p3Scope :=
  art44p3Scope.mapSingle "临时建设和临时用地规划管理的具体办法，由省、自治区、直辖市人民政府制定"

@[norm_projection] def art44p3Projection :
    LegalModel.EnumerationProjection art44p3Scope :=
  art44p3Mapping.statement .authority "省、自治区、直辖市人民政府"
    (decode := art44p3Mapping.decodeExact
      "制定临时建设和临时用地规划管理的具体办法"
      "临时建设和临时用地规划管理的具体办法，由省、自治区、直辖市人民政府制定")

/-- 第50条第1款前置发放时点词项映射（与既有文书列举共同覆盖上游抽取省略句首部分）。 -/
@[legal_model, legal_non_action] inductive Art50p1IssuancePremise where
  | afterPermitIssued
  deriving DecidableEq, Repr

@[legal_model] def art50p1IssuanceScope : LegalModel (List Art50p1IssuancePremise) :=
  ⟨compensation.reading, [.afterPermitIssued]⟩

@[legal_model] def art50p1IssuanceMapping : LegalModel.EnumerationMapping art50p1IssuanceScope :=
  art50p1IssuanceScope.mapSingle "在选址意见书、建设用地规划许可证、建设工程规划许可证或者乡村建设规划许可证发放后"

/-- 第50条第1款：依法修改城乡规划造成被许可人合法权益损失的依法补偿义务。 -/
@[legal_model, legal_non_action] inductive Art50p1CompDuty where
  | compensateLicenseeLoss
  deriving DecidableEq, Repr

@[legal_model] def art50p1CompScope : LegalModel (List Art50p1CompDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 50) "1"
    "因依法修改城乡规划给被许可人合法权益造成损失的，应当依法给予补偿。").literalModel
    "依法修改城乡规划给被许可人合法权益造成损失的，应当依法给予补偿。"
    "对应第50条第1款抽取记录。"
    [.compensateLicenseeLoss]

@[legal_model] def art50p1CompMapping : LegalModel.EnumerationMapping art50p1CompScope :=
  art50p1CompScope.mapSingle "因依法修改城乡规划给被许可人合法权益造成损失的，应当依法给予补偿"

@[norm_projection] def art50p1CompProjection :
    LegalModel.EnumerationProjection art50p1CompScope :=
  art50p1CompMapping.statement .duty "城乡规划主管部门"
    (decode := art50p1CompMapping.decodeWrapped "因依法修改城乡规划给被许可人合法权益造成损失的，应当")
    (prerequisites := ["依法修改城乡规划给被许可人合法权益造成损失"])

/-- 第50条第2款第1分句：经依法审定的修建性详细规划、总平面图不得随意修改。 -/
@[legal_model, legal_non_action] inductive Art50p2NoArbitraryMod where
  | noArbitrarySitePlanModification
  deriving DecidableEq, Repr

@[legal_model] def art50p2NoModScope : LegalModel (List Art50p2NoArbitraryMod) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 50) "2"
    "经依法审定的修建性详细规划、建设工程设计方案的总平面图不得随意修改").literalModel
    "经依法审定的修建性详细规划、建设工程设计方案总平面图不得随意修改。"
    "对应第50条第2款第1抽取记录。"
    [.noArbitrarySitePlanModification]

@[legal_model] def art50p2NoModMapping : LegalModel.EnumerationMapping art50p2NoModScope :=
  art50p2NoModScope.mapSingle "经依法审定的修建性详细规划、建设工程设计方案的总平面图不得随意修改"

@[norm_projection] def art50p2NoModProjection :
    LegalModel.EnumerationProjection art50p2NoModScope :=
  art50p2NoModMapping.statement .prohibition "任何单位或个人"
    (decode := art50p2NoModMapping.decodeExact
      "随意修改经依法审定的修建性详细规划、建设工程设计方案的总平面图"
      "经依法审定的修建性详细规划、建设工程设计方案的总平面图不得随意修改")

/-- 第50条第2款第2分句：确需修改时听取利害关系人意见程序。 -/
@[legal_model, legal_non_action] inductive Art50p2HearingProc where
  | hearStakeholderOpinions
  deriving DecidableEq, Repr

@[legal_model] def art50p2HearingScope : LegalModel (List Art50p2HearingProc) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 50) "2"
    "确需修改的，城乡规划主管部门应当采取听证会等形式，听取利害关系人的意见").literalModel
    "确需修改的，城乡规划主管部门应当采取听证会等形式听取利害关系人意见。"
    "对应第50条第2款第2抽取记录。"
    [.hearStakeholderOpinions]

@[legal_model] def art50p2HearingMapping : LegalModel.EnumerationMapping art50p2HearingScope :=
  art50p2HearingScope.mapSingle
    "确需修改的，城乡规划主管部门应当采取听证会等形式，听取利害关系人的意见"

@[norm_projection] def art50p2HearingProjection :
    LegalModel.EnumerationProjection art50p2HearingScope :=
  art50p2HearingMapping.statement .procedure "城乡规划主管部门"
    (decode := art50p2HearingMapping.decodeWrapped "确需修改的，城乡规划主管部门应当")
    (prerequisites := ["确需修改经依法审定的修建性详细规划、建设工程设计方案的总平面图"])

/-- 第50条第2款第3分句：因修改给利害关系人造成损失的依法补偿义务。 -/
@[legal_model, legal_non_action] inductive Art50p2CompDuty where
  | compensateStakeholderLoss
  deriving DecidableEq, Repr

@[legal_model] def art50p2CompScope : LegalModel (List Art50p2CompDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_050", "2019-04-23"⟩ (.ordinary 50) "2"
    "因修改给利害关系人合法权益造成损失的，应当依法给予补偿。").literalModel
    "因修改给利害关系人合法权益造成损失的，应当依法给予补偿。"
    "对应第50条第2款第3抽取记录。"
    [.compensateStakeholderLoss]

@[legal_model] def art50p2CompMapping : LegalModel.EnumerationMapping art50p2CompScope :=
  art50p2CompScope.mapSingle "因修改给利害关系人合法权益造成损失的，应当依法给予补偿"

@[norm_projection] def art50p2CompProjection :
    LegalModel.EnumerationProjection art50p2CompScope :=
  art50p2CompMapping.statement .duty "城乡规划主管部门"
    (decode := art50p2CompMapping.decodeWrapped "因修改给利害关系人合法权益造成损失的，应当")
    (prerequisites := ["因修改给利害关系人合法权益造成损失"])

/-- 第64条：无证或违规建设停建、限期改正、限期拆除、没收及罚款责任。 -/
@[legal_model, legal_non_action] inductive Art64Penalty where
  | illegalConstructionSanctions
  deriving DecidableEq, Repr

@[legal_model] def art64Scope : LegalModel (List Art64Penalty) :=
  ⟨enforcement.reading, [.illegalConstructionSanctions]⟩

@[legal_model] def art64Mapping : LegalModel.EnumerationMapping art64Scope :=
  art64Scope.mapSingle
    "未取得建设工程规划许可证或者未按照建设工程规划许可证的规定进行建设的，由县级以上地方人民政府城乡规划主管部门责令停止建设；尚可采取改正措施消除对规划实施的影响的，限期改正，处建设工程造价百分之五以上百分之十以下的罚款；无法采取改正措施消除影响的，限期拆除，不能拆除的，没收实物或者违法收入，可以并处建设工程造价百分之十以下的罚款"

@[norm_projection] def art64Projection :
    LegalModel.EnumerationProjection art64Scope :=
  art64Mapping.statement .penalty
    "未取得建设工程规划许可证或者未按照建设工程规划许可证的规定进行建设的单位或个人"
    (decode := art64Mapping.decodeWrapped
      "未取得建设工程规划许可证或者未按照建设工程规划许可证的规定进行建设的，由县级以上地方人民政府城乡规划主管部门")
    (prerequisites := ["未取得建设工程规划许可证或者未按照建设工程规划许可证的规定进行建设"])
    (quantityConstraint := some "建设工程造价百分之五以上百分之十以下；可以并处建设工程造价百分之十以下")

end CnLaw.Semantics.UrbanPlanning.Permits
