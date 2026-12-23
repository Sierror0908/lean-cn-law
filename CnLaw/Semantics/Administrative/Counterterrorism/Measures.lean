import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反恐怖主义法》认定复核、客运职责与措施权限
2018-04-27 修正施行。第12、15、21、34、35、53、54、61条节选。
https://gzca.miit.gov.cn/zwgk/wlxxaq/zcfg/art/2022/art_a44502d34da84e4c8a635f90b096a062.html

依次查同一次行政认定、同一客运场景中的不同义务、同一约束措施及应对处置权限。
主体不明或不属所查范围时不推断具体义务。单项条件不成立不代表行为合法或免责。
-/
namespace CnLaw.Semantics.Counterterrorism.Measures
open CnLaw CnLaw.Organization

@[legal_model] def announcement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_060", "2018-04-27"⟩ 12 "1"
        "国家反恐怖主义工作领导机构根据本法第三条的规定，认定恐怖活动组织和人员，由国家反恐怖主义工作领导机构的办事机构予以公告。"
     methods := [.literal]
     conclusion := "国家领导机构依法认定后，由其办事机构公告。分别核对认定与公告主体。"
     scopeNote := "仅查行政认定路径，不评价法院认定或公告对外效力。"
     externalFacts := ["是否本条案件、是否由国家领导机构依法认定、其办事机构是否已公告。"] },
    fun inScope designated published =>
      if inScope = .established then designated.and published else .undetermined⟩

theorem announcement_iff (s d p : FactStatus) :
    announcement.expected s d p = .established ↔
      s = .established ∧ d = .established ∧ p = .established := by
  cases s <;> simp [announcement, FactStatus.and_eq_established_iff]

/-- 第一项为可申请复核，第二项为经法定渠道申请后应及时复核。 -/
@[legal_model] def petition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_060", "2018-04-27"⟩ 15 "1"
        "被认定的恐怖活动组织和人员对认定不服的，可以通过国家反恐怖主义工作领导机构的办事机构申请复核。国家反恐怖主义工作领导机构应当及时进行复核，作出维持或者撤销认定的决定。"
     methods := [.literal]
     conclusion := "不服者可以申请，提出申请与享有申请权分开核对。"
     scopeNote := "只查已认定对象本人或本组织，未把公告设为申请前提。明确并无不服却记为已申请时待核。"
     externalFacts := ["申请人是否为被认定者、是否不服、是否通过办事机构申请。"] },
    fun subject objects filed =>
      if subject = .established then
        if objects = .negated ∧ filed = .established then (.undetermined, .undetermined)
        else (objects, objects.and filed)
      else (.undetermined, .undetermined)⟩

theorem petition_steps (s o f : FactStatus) :
    (petition.expected s o f).2 = .established ↔
      s = .established ∧ o = .established ∧ f = .established := by
  cases s <;> cases o <;> cases f <;> decide

theorem right_before_filing (f : FactStatus) :
    petition.expected .established .established f = (.established, f) := by
  cases f <;> rfl

/-- 复核结论的两种内容，不表示作出决定的动作。 -/
@[legal_model, legal_non_action] inductive Outcome where
  | upheld | revoked
  deriving DecidableEq

@[legal_model] def outcomes :
    LegalModel (List Outcome) :=
  ⟨{ source := .inEdition ⟨"cn_04_060", "2018-04-27"⟩ 15 "1" "维持或者撤销认定"
     methods := [.literal]
     conclusion := "维持和撤销是复核决定的两种结论。"
     scopeNote := "同一次复核的单项认定。"
     externalFacts := ["实际复核结论。"] },
    [.upheld, .revoked]⟩

@[legal_model] def outcomeTerms : LegalModel.EnumerationMapping outcomes :=
  { entries := [("维持", [.upheld]), ("撤销认定", [.revoked])] }

@[legal_model] def finality :
    LegalModel (FactStatus → Option Outcome → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_060", "2018-04-27"⟩ 15 "1" "复核决定为最终决定。"
     methods := [.literal, .systematic]
     supporting := [⟨petition.reading.source, .relatedProvision, "限定复核机关与决定内容。"⟩]
     conclusion := "国家领导机构作出的两类复核决定均为最终决定。"
     scopeNote := "仅核对本款最终性，未作出决定时不推定结论，不评价其他救济。"
     externalFacts := ["是否为国家领导机构的复核决定及其结论，缺证或矛盾记为未知。"] },
    fun competent result =>
      match result with
      | none => .undetermined
      | some r => if competent = .established then .ofBool (outcomes.expected.contains r)
                  else .undetermined⟩

theorem finality_iff (c : FactStatus) (r : Option Outcome) :
    finality.expected c r = .established ↔ c = .established ∧ r ≠ none := by
  cases c <;> cases r with
  | none => decide
  | some x => cases x <;> decide

theorem missing_result (c : FactStatus) : finality.expected c none = .undetermined := rfl

/-! ## 同一旅程中的三种责任。主体分别核定，不能以履行一项替代另一项。 -/

/-- 第一项为客户身份查验义务，第二项为本条不得提供服务的条件。 -/
@[legal_model] def passenger :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_060", "2018-04-27"⟩ 21 "1"
        "电信、互联网、金融、住宿、长途客运、机动车租赁等业务经营者、服务提供者，应当对客户身份进行查验。对身份不明或者拒绝身份查验的，不得提供服务。"
     methods := [.literal]
     conclusion := "长途客运经营者或服务提供者须查验客户身份。身份不明、拒绝查验任一即触发禁供。"
     scopeNote := "仅取长途客运客户。身份不明是经核定的事实，区别于证据不足。"
     externalFacts := ["主体和客户关系、身份不明、拒绝查验。"] },
    fun covered unclear refused =>
      if covered = .established then (.established, unclear.or refused)
      else (.undetermined, .undetermined)⟩

theorem refusal_iff (s u r : FactStatus) :
    (passenger.expected s u r).2 = .established ↔
      s = .established ∧ (u = .established ∨ r = .established) := by
  cases s <;> cases u <;> cases r <;> decide

example : passenger.expected .established .undetermined .negated =
    (.established, .undetermined) := by decide

@[legal_model] def station :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_060", "2018-04-27"⟩ 34 "1"
        "大型活动承办单位以及重点目标的管理单位应当依照规定，对进入大型活动场所、机场、火车站、码头、城市轨道交通站、公路长途客运站、口岸等重点目标的人员、物品和交通工具进行安全检查。"
     methods := [.literal]
     conclusion := "对进入公路长途客运站的人员，单独核查该站重点目标管理单位的法定检查义务。"
     scopeNote := "只取人员入站，不判断其他对象、场所及发现后的处置。"
     externalFacts := ["是否为该站管理单位、该站是否为重点目标、人员是否进入。"] },
    fun manager key entering =>
      if manager.and key = .established then entering else .undetermined⟩

theorem station_iff (m k e : FactStatus) :
    station.expected m k e = .established ↔
      m = .established ∧ k = .established ∧ e = .established := by
  cases m <;> cases k <;> cases e <;> decide

@[legal_model] def operator :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_060", "2018-04-27"⟩ 35 "1"
        "对航空器、列车、船舶、城市轨道车辆、公共电汽车等公共交通运输工具，营运单位应当依照规定配备安保人员和相应设备、设施，加强安全检查和保卫工作。"
     methods := [.literal]
     conclusion := "营运单位须同时满足人员、相应设备和设施的配备要求。"
     scopeNote := "限公共交通运输工具的配备部分，不推定其余义务已经履行。"
     externalFacts := ["是否为相关营运单位，三类配备各自是否符合规定。"] },
    fun covered staff equipment facilities =>
      if covered = .established then staff.and (equipment.and facilities) else .undetermined⟩

theorem provision_iff (s a b c : FactStatus) :
    operator.expected s a b c = .established ↔
      s = .established ∧ a = .established ∧ b = .established ∧ c = .established := by
  cases s <;> simp [operator, FactStatus.and_eq_established_iff]

/-! ## 约束措施。批准权限、期间上限与解除事由分别判断。 -/

@[legal_model] def order :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_060", "2018-04-27"⟩ 53 "1"
        "公安机关调查恐怖活动嫌疑，经县级以上公安机关负责人批准，可以根据其危险程度，责令恐怖活动嫌疑人员遵守下列一项或者多项约束措施："
     methods := [.literal]
     conclusion := "县级本级或更高层级的公安机关负责人批准，仍须依危险程度选择至少一项法定措施。"
     scopeNote := "仅查统领句的许可条件，不推定必须采取或各项内容合法。"
     externalFacts := ["是否公安机关调查相应嫌疑人员、县级负责人批准、更高层级负责人批准、依危险程度选择、所选为非空法定组合。"] },
    fun investigation county higher risk selection =>
      if investigation = .established then (county.or higher).and (risk.and selection)
      else .undetermined⟩

theorem order_iff (i c h r s : FactStatus) :
    order.expected i c h r s = .established ↔
      i = .established ∧ (c = .established ∨ h = .established) ∧
      r = .established ∧ s = .established := by
  cases i <;> cases c <;> cases h <;> simp [order, FactStatus.and_eq_established_iff, FactStatus.or]

/-- 仅有低于县级的批准不能满足层级要求，县级本级已足。 -/
theorem county_boundary (r s : FactStatus) :
    order.expected .established .negated .negated r s = .negated ∧
    order.expected .established .established .negated r s = r.and s := by
  cases r <;> cases s <;> decide

/-- 输入为依法核定的整月数与是否另有余日。日期和月末折算由外部核定，未核定用 none。 -/
@[legal_model] def duration :
    LegalModel (Option (Nat × Bool) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_060", "2018-04-27"⟩ 53 "3" "采取前两款规定的约束措施的期限不得超过三个月。"
     methods := [.literal]
     conclusion := "不得超过包含恰满三个月，不包含此后任何余日。"
     scopeNote := "仅查上限，零时长通过不表示措施已获授权。"
     externalFacts := ["已核定的整月数及是否还有余日。"] },
    fun span =>
      match span with
      | none => .undetermined
      | some (m, d) => if m < 3 ∨ (m = 3 ∧ d = false) then .established else .negated⟩

theorem within_limit (m : Nat) (d : Bool) :
    duration.expected (some (m, d)) = .established ↔
      m ≤ 2 ∨ (m = 3 ∧ d = false) := by
  cases d <;> simp [duration] <;> omega

theorem over_limit (m : Nat) (d : Bool) :
    duration.expected (some (m, d)) = .negated ↔
      4 ≤ m ∨ (m = 3 ∧ d = true) := by
  cases d <;> simp [duration] <;> omega

theorem missing_duration (span : Option (Nat × Bool)) :
    duration.expected span = .undetermined ↔ span = none := by
  rcases span with _ | ⟨m, d⟩
  · decide
  · simp [duration] <;> split <;> simp

example : duration.expected (some (0, false)) = .established ∧
    duration.expected (some (2, false)) = .established ∧
    duration.expected (some (3, false)) = .established ∧
    duration.expected (some (3, true)) = .negated ∧
    duration.expected (some (4, false)) = .negated := by decide

@[legal_model] def release :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_060", "2018-04-27"⟩ 54 "1" "本章规定的有关期限届满，公安机关未立案侦查的，应当解除有关措施。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 53 "3"
        "对不需要继续采取约束措施的，应当及时解除。", .relatedProvision, "无需等到届满。"⟩]
     conclusion := "无需继续时应及时解除。届满未立案也须解除，二者独立。"
     scopeNote := "仅就正在采取的第53条约束措施判断两项解除依据，不据此授权续行。"
     externalFacts := ["是否仍需继续、有关期限是否届满、公安机关是否已立案侦查。"] },
    fun needed expired filed => needed.not.or (expired.and filed.not)⟩

theorem release_iff (n e f : FactStatus) :
    release.expected n e f = .established ↔
      n = .negated ∨ (e = .established ∧ f = .negated) := by
  cases n <;> cases e <;> cases f <;> decide

/-- 恰满上限仍可同时触发解除义务。 -/
theorem at_cap_release (n : FactStatus) :
    duration.expected (some (3, false)) = .established ∧
    release.expected n .established .negated = .established := by
  cases n <;> decide

theorem early_release (f : FactStatus) :
    release.expected .negated .negated f = .established := by cases f <;> decide

/-! ## 应对处置。按第61条第二款的转引分组，逐项查权限。 -/

@[legal_model, legal_non_action] inductive Group where
  | thirdToFifth | sixth
  deriving DecidableEq

@[legal_model] def groups :
    LegalModel (List Group) :=
  ⟨{ source := .inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "2"
        "采取前款第三项至第五项规定的应对处置措施，由省级以上反恐怖主义工作领导机构决定或者批准；采取前款第六项规定的应对处置措施，由设区的市级以上反恐怖主义工作领导机构决定。"
     methods := [.literal]
     conclusion := "按第二款转引的两组措施分流。"
     scopeNote := "不列举第一款具体措施。"
     externalFacts := ["逐项核定所属组别。"] },
    [.thirdToFifth, .sixth]⟩

@[legal_model] def groupTerms : LegalModel.EnumerationMapping groups :=
  { entries := [("前款第三项至第五项", [.thirdToFifth]), ("前款第六项", [.sixth])] }

/-- 各输入分别核定同一措施的省级以上决定、省级以上批准、设区的市级决定。 -/
@[legal_model] def competence :
    LegalModel (FactStatus → Option Group → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := groups.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "1"
        "恐怖事件发生后，负责应对处置的反恐怖主义工作领导机构可以决定由有关部门和单位采取下列一项或者多项应对处置措施：", .relatedProvision, "限定事件及负责主体。"⟩]
     conclusion := "省级以上决定对两组均满足层级要求。仅有省级以上批准与仅有设区的市级决定分别只满足一组。"
     scopeNote := "仅核第二款特殊层级和行为形式。须另核事件、负责机关和具体措施归类。"
     externalFacts := ["是否属于负责应对处置的领导机构权限审查场景及相应决定、批准事实。"] },
    fun covered group provincial approval city =>
      if covered = .established then
        match group with
        | some .thirdToFifth => provincial.or approval
        | some .sixth => provincial.or city
        | none => .undetermined
      else .undetermined⟩

theorem split_authority (a c : FactStatus) :
    competence.expected .established (some .thirdToFifth) .negated a c = a ∧
    competence.expected .established (some .sixth) .negated a c = c := by
  cases a <;> cases c <;> decide

theorem provincial_decision (g : Group) (a c : FactStatus) :
    competence.expected .established (some g) .established a c = .established := by
  cases g <;> cases a <;> cases c <;> decide

theorem unknown_group (s p a c : FactStatus) :
    competence.expected s none p a c = .undetermined := by cases s <;> rfl

@[legal_model] def publicity :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "2" "应对处置措施应当明确适用的时间和空间范围，并向社会公布。"
     methods := [.literal]
     conclusion := "明确时间、明确空间和向社会公布缺一不可。"
     scopeNote := "查已采取的应对处置措施，不以权限合格替代公布。"
     externalFacts := ["时间和空间范围是否各自明确、是否向社会公布。"] },
    fun time space publicNotice => time.and (space.and publicNotice)⟩

theorem publicity_iff (t s p : FactStatus) :
    publicity.expected t s p = .established ↔
      t = .established ∧ s = .established ∧ p = .established := by
  simp [publicity, FactStatus.and_eq_established_iff]

-- 防止跨款错引，尤其是复核与解冻、批准与期间、届满与提前解除。
example :
    [announcement.reading.source, petition.reading.source, outcomes.reading.source,
     finality.reading.source, passenger.reading.source, station.reading.source,
     operator.reading.source, order.reading.source, duration.reading.source,
     release.reading.source, groups.reading.source, competence.reading.source,
     publicity.reading.source].map (fun x => (x.provision.article, x.provision.paragraph)) =
      [(12, "1"), (15, "1"), (15, "1"), (15, "1"), (21, "1"), (34, "1"),
       (35, "1"), (53, "1"), (53, "3"), (54, "1"), (61, "2"), (61, "2"), (61, "2")] := by
  decide

example :
    (release.reading.supporting ++ competence.reading.supporting).map
      (fun x => (x.source.provision.article, x.source.provision.paragraph)) =
      [(53, "3"), (61, "1")] := by decide


/-! ## NormVerify 逐条原文—规则对照投影（第 12、15、21、34、35、53、54、61 条） -/

/-- 第 12、15、21、34、35、53、54、61 条逐条机器核验规范项。 -/
@[legal_model, legal_non_action] inductive CounterterrorismMeasuresNormClause where
  | art12p1r0
  | art12p1r1
  | art15p1r0
  | art15p1r1
  | art15p1r2
  | art21p1r0
  | art21p1r1
  | art34p1r0
  | art34p1r1
  | art34p1r2
  | art35p1r0
  | art53p1r0
  | art53p1i1r1
  | art53p1i2r2
  | art53p1i3r3
  | art53p1i4r4
  | art53p1i5r5
  | art53p1i6r6
  | art53p2r0
  | art53p3r0
  | art54p1r0
  | art54p1r1
  | art61p1r0
  | art61p1r1
  | art61p1r2
  | art61p1r3
  | art61p1r4
  | art61p1r5
  | art61p1r6
  | art61p1r7
  | art61p1r8
  | art61p1r9
  | art61p2r0
  | art61p2r1
  | art61p2r2
  deriving DecidableEq

-- 第 12 条
@[legal_model] def nvart12p1r0Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 12 "1" "国家反恐怖主义工作领导机构根据本法第三条的规定，认定恐怖活动组织和人员").literalModel
    "第 12 条第 1 款/项规范（记录 0）。"
    "仅核对第 12 条第 1 款/项对应规范。"
    [.art12p1r0]

@[legal_model] def nvart12p1r0Mapping : LegalModel.EnumerationMapping nvart12p1r0Model :=
  nvart12p1r0Model.mapSingleExplicit "国家反恐怖主义工作领导机构根据本法第三条的规定，认定恐怖活动组织和人员" [.art12p1r0]

@[norm_projection] def nvart12p1r0Projection : LegalModel.EnumerationProjection nvart12p1r0Model :=
  nvart12p1r0Mapping.statement .authority "国家反恐怖主义工作领导机构"
    (decode := nvart12p1r0Mapping.decodeExact "根据本法第三条的规定，认定恐怖活动组织和人员" "国家反恐怖主义工作领导机构根据本法第三条的规定，认定恐怖活动组织和人员")

@[legal_model] def nvart12p1r1Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 12 "1" "由国家反恐怖主义工作领导机构的办事机构予以公告。").literalModel
    "第 12 条第 1 款/项规范（记录 1）。"
    "仅核对第 12 条第 1 款/项对应规范。"
    [.art12p1r1]

@[legal_model] def nvart12p1r1Mapping : LegalModel.EnumerationMapping nvart12p1r1Model :=
  nvart12p1r1Model.mapSingleExplicit "由国家反恐怖主义工作领导机构的办事机构予以公告" [.art12p1r1]

@[norm_projection] def nvart12p1r1Projection : LegalModel.EnumerationProjection nvart12p1r1Model :=
  nvart12p1r1Mapping.statement .procedure "国家反恐怖主义工作领导机构的办事机构"
    (decode := nvart12p1r1Mapping.decodeExact "予以公告" "由国家反恐怖主义工作领导机构的办事机构予以公告")
    (prerequisites := ["国家反恐怖主义工作领导机构认定恐怖活动组织和人员"])

-- 第 15 条
@[legal_model] def nvart15p1r0Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 15 "1" "被认定的恐怖活动组织和人员对认定不服的，可以通过国家反恐怖主义工作领导机构的办事机构申请复核。").literalModel
    "第 15 条第 1 款/项规范（记录 0）。"
    "仅核对第 15 条第 1 款/项对应规范。"
    [.art15p1r0]

@[legal_model] def nvart15p1r0Mapping : LegalModel.EnumerationMapping nvart15p1r0Model :=
  nvart15p1r0Model.mapSingleExplicit "被认定的恐怖活动组织和人员对认定不服的，可以通过国家反恐怖主义工作领导机构的办事机构申请复核" [.art15p1r0]

@[norm_projection] def nvart15p1r0Projection : LegalModel.EnumerationProjection nvart15p1r0Model :=
  nvart15p1r0Mapping.statement .right "被认定的恐怖活动组织和人员"
    (decode := nvart15p1r0Mapping.decodeExact "对认定不服的，可以通过国家反恐怖主义工作领导机构的办事机构申请复核" "被认定的恐怖活动组织和人员对认定不服的，可以通过国家反恐怖主义工作领导机构的办事机构申请复核")
    (prerequisites := ["对认定不服"])

@[legal_model] def nvart15p1r1Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 15 "1" "国家反恐怖主义工作领导机构应当及时进行复核，作出维持或者撤销认定的决定。").literalModel
    "第 15 条第 1 款/项规范（记录 1）。"
    "仅核对第 15 条第 1 款/项对应规范。"
    [.art15p1r1]

@[legal_model] def nvart15p1r1Mapping : LegalModel.EnumerationMapping nvart15p1r1Model :=
  nvart15p1r1Model.mapSingleExplicit "国家反恐怖主义工作领导机构应当及时进行复核，作出维持或者撤销认定的决定" [.art15p1r1]

@[norm_projection] def nvart15p1r1Projection : LegalModel.EnumerationProjection nvart15p1r1Model :=
  nvart15p1r1Mapping.statement .duty "国家反恐怖主义工作领导机构"
    (decode := nvart15p1r1Mapping.decodeExact "及时进行复核，作出维持或者撤销认定的决定" "国家反恐怖主义工作领导机构应当及时进行复核，作出维持或者撤销认定的决定")
    (prerequisites := ["被认定的恐怖活动组织和人员申请复核"])
    (proceduralTiming := some "及时")

@[legal_model] def nvart15p1r2Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 15 "1" "复核决定为最终决定。").literalModel
    "第 15 条第 1 款/项规范（记录 2）。"
    "仅核对第 15 条第 1 款/项对应规范。"
    [.art15p1r2]

@[legal_model] def nvart15p1r2Mapping : LegalModel.EnumerationMapping nvart15p1r2Model :=
  nvart15p1r2Model.mapSingleExplicit "复核决定为最终决定" [.art15p1r2]

@[norm_projection] def nvart15p1r2Projection : LegalModel.EnumerationProjection nvart15p1r2Model :=
  nvart15p1r2Mapping.statement .effect "国家反恐怖主义工作领导机构"

-- 第 21 条
@[legal_model] def nvart21p1r0Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 21 "1" "电信、互联网、金融、住宿、长途客运、机动车租赁等业务经营者、服务提供者，应当对客户身份进行查验。").literalModel
    "第 21 条第 1 款/项规范（记录 0）。"
    "仅核对第 21 条第 1 款/项对应规范。"
    [.art21p1r0]

@[legal_model] def nvart21p1r0Mapping : LegalModel.EnumerationMapping nvart21p1r0Model :=
  nvart21p1r0Model.mapSingleExplicit "电信、互联网、金融、住宿、长途客运、机动车租赁等业务经营者、服务提供者，应当对客户身份进行查验" [.art21p1r0]

@[norm_projection] def nvart21p1r0Projection : LegalModel.EnumerationProjection nvart21p1r0Model :=
  nvart21p1r0Mapping.statement .duty "电信、互联网、金融、住宿、长途客运、机动车租赁等业务经营者、服务提供者"
    (decode := nvart21p1r0Mapping.decodeExact "对客户身份进行查验" "电信、互联网、金融、住宿、长途客运、机动车租赁等业务经营者、服务提供者，应当对客户身份进行查验")

@[legal_model] def nvart21p1r1Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 21 "1" "对身份不明或者拒绝身份查验的，不得提供服务。").literalModel
    "第 21 条第 1 款/项规范（记录 1）。"
    "仅核对第 21 条第 1 款/项对应规范。"
    [.art21p1r1]

@[legal_model] def nvart21p1r1Mapping : LegalModel.EnumerationMapping nvart21p1r1Model :=
  nvart21p1r1Model.mapSingleExplicit "对身份不明或者拒绝身份查验的，不得提供服务" [.art21p1r1]

@[norm_projection] def nvart21p1r1Projection : LegalModel.EnumerationProjection nvart21p1r1Model :=
  nvart21p1r1Mapping.statement .prohibition "业务经营者、服务提供者"
    (decode := nvart21p1r1Mapping.decodeExact "不得提供服务" "对身份不明或者拒绝身份查验的，不得提供服务")
    (prerequisites := ["对身份不明或者拒绝身份查验的"])

-- 第 34 条
@[legal_model] def nvart34p1r0Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 34 "1" "大型活动承办单位以及重点目标的管理单位应当依照规定，对进入大型活动场所、机场、火车站、码头、城市轨道交通站、公路长途客运站、口岸等重点目标的人员、物品和交通工具进行安全检查。").literalModel
    "第 34 条第 1 款/项规范（记录 0）。"
    "仅核对第 34 条第 1 款/项对应规范。"
    [.art34p1r0]

@[legal_model] def nvart34p1r0Mapping : LegalModel.EnumerationMapping nvart34p1r0Model :=
  nvart34p1r0Model.mapSingleExplicit "大型活动承办单位以及重点目标的管理单位应当依照规定，对进入大型活动场所、机场、火车站、码头、城市轨道交通站、公路长途客运站、口岸等重点目标的人员、物品和交通工具进行安全检查"
  [.art34p1r0]

@[norm_projection] def nvart34p1r0Projection : LegalModel.EnumerationProjection nvart34p1r0Model :=
  nvart34p1r0Mapping.statement .duty "大型活动承办单位以及重点目标的管理单位"
    (decode := nvart34p1r0Mapping.decodeExact "依照规定，对进入大型活动场所、机场、火车站、码头、城市轨道交通站、公路长途客运站、口岸等重点目标的人员、物品和交通工具进行安全检查" "大型活动承办单位以及重点目标的管理单位应当依照规定，对进入大型活动场所、机场、火车站、码头、城市轨道交通站、公路长途客运站、口岸等重点目标的人员、物品和交通工具进行安全检查")

@[legal_model] def nvart34p1r1Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 34 "1" "发现违禁品和管制物品，应当予以扣留并立即向公安机关报告；").literalModel
    "第 34 条第 1 款/项规范（记录 1）。"
    "仅核对第 34 条第 1 款/项对应规范。"
    [.art34p1r1]

@[legal_model] def nvart34p1r1Mapping : LegalModel.EnumerationMapping nvart34p1r1Model :=
  nvart34p1r1Model.mapSingleExplicit "发现违禁品和管制物品，应当予以扣留并立即向公安机关报告" [.art34p1r1]

@[norm_projection] def nvart34p1r1Projection : LegalModel.EnumerationProjection nvart34p1r1Model :=
  nvart34p1r1Mapping.statement .duty "大型活动承办单位以及重点目标的管理单位"
    (decode := nvart34p1r1Mapping.decodeExact "予以扣留并立即向公安机关报告" "发现违禁品和管制物品，应当予以扣留并立即向公安机关报告")
    (prerequisites := ["发现违禁品和管制物品"])
    (proceduralTiming := some "立即")

@[legal_model] def nvart34p1r2Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 34 "1" "发现涉嫌违法犯罪人员，应当立即向公安机关报告。").literalModel
    "第 34 条第 1 款/项规范（记录 2）。"
    "仅核对第 34 条第 1 款/项对应规范。"
    [.art34p1r2]

@[legal_model] def nvart34p1r2Mapping : LegalModel.EnumerationMapping nvart34p1r2Model :=
  nvart34p1r2Model.mapSingleExplicit "发现涉嫌违法犯罪人员，应当立即向公安机关报告" [.art34p1r2]

@[norm_projection] def nvart34p1r2Projection : LegalModel.EnumerationProjection nvart34p1r2Model :=
  nvart34p1r2Mapping.statement .duty "大型活动承办单位以及重点目标的管理单位"
    (decode := nvart34p1r2Mapping.decodeExact "立即向公安机关报告" "发现涉嫌违法犯罪人员，应当立即向公安机关报告")
    (prerequisites := ["发现涉嫌违法犯罪人员"])
    (proceduralTiming := some "立即")

-- 第 35 条
@[legal_model] def nvart35p1r0Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 35 "1" "对航空器、列车、船舶、城市轨道车辆、公共电汽车等公共交通运输工具，营运单位应当依照规定配备安保人员和相应设备、设施，加强安全检查和保卫工作。").literalModel
    "第 35 条第 1 款/项规范（记录 0）。"
    "仅核对第 35 条第 1 款/项对应规范。"
    [.art35p1r0]

@[legal_model] def nvart35p1r0Mapping : LegalModel.EnumerationMapping nvart35p1r0Model :=
  nvart35p1r0Model.mapSingleExplicit "对航空器、列车、船舶、城市轨道车辆、公共电汽车等公共交通运输工具，营运单位应当依照规定配备安保人员和相应设备、设施，加强安全检查和保卫工作"
  [.art35p1r0]

@[norm_projection] def nvart35p1r0Projection : LegalModel.EnumerationProjection nvart35p1r0Model :=
  nvart35p1r0Mapping.statement .duty "营运单位"
    (decode := nvart35p1r0Mapping.decodeExact "依照规定配备安保人员和相应设备、设施，加强安全检查和保卫工作" "对航空器、列车、船舶、城市轨道车辆、公共电汽车等公共交通运输工具，营运单位应当依照规定配备安保人员和相应设备、设施，加强安全检查和保卫工作")
    (prerequisites := ["对航空器、列车、船舶、城市轨道车辆、公共电汽车等公共交通运输工具"])

-- 第 53 条
@[legal_model] def nvart53p1r0Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 53 "1" "公安机关调查恐怖活动嫌疑，经县级以上公安机关负责人批准，可以根据其危险程度，责令恐怖活动嫌疑人员遵守下列一项或者多项约束措施：").literalModel
    "第 53 条第 1 款/项规范（记录 0）。"
    "仅核对第 53 条第 1 款/项对应规范。"
    [.art53p1r0]

@[legal_model] def nvart53p1r0Mapping : LegalModel.EnumerationMapping nvart53p1r0Model :=
  nvart53p1r0Model.mapSingleExplicit "公安机关调查恐怖活动嫌疑，经县级以上公安机关负责人批准，可以根据其危险程度，责令恐怖活动嫌疑人员遵守下列一项或者多项约束措施" [.art53p1r0]

@[norm_projection] def nvart53p1r0Projection : LegalModel.EnumerationProjection nvart53p1r0Model :=
  nvart53p1r0Mapping.statement .authority "公安机关"
    (decode := nvart53p1r0Mapping.decodeExact "责令恐怖活动嫌疑人员遵守约束措施" "公安机关调查恐怖活动嫌疑，经县级以上公安机关负责人批准，可以根据其危险程度，责令恐怖活动嫌疑人员遵守下列一项或者多项约束措施")
    (prerequisites := ["调查恐怖活动嫌疑", "经县级以上公安机关负责人批准", "根据其危险程度"])

@[legal_model] def nvart53p1i1r1Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 53 "1.1" "（一）未经公安机关批准不得离开所居住的市、县或者指定的处所；").literalModel
    "第 53 条第 1.1 款/项规范（记录 1）。"
    "仅核对第 53 条第 1.1 款/项对应规范。"
    [.art53p1i1r1]

@[legal_model] def nvart53p1i1r1Mapping : LegalModel.EnumerationMapping nvart53p1i1r1Model :=
  nvart53p1i1r1Model.mapSingleExplicit "未经公安机关批准不得离开所居住的市、县或者指定的处所" [.art53p1i1r1]

@[norm_projection] def nvart53p1i1r1Projection : LegalModel.EnumerationProjection nvart53p1i1r1Model :=
  nvart53p1i1r1Mapping.statement .prohibition "恐怖活动嫌疑人员"
    (prerequisites := ["被责令遵守约束措施"])

@[legal_model] def nvart53p1i2r2Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 53 "1.2" "（二）不得参加大型群众性活动或者从事特定的活动；").literalModel
    "第 53 条第 1.2 款/项规范（记录 2）。"
    "仅核对第 53 条第 1.2 款/项对应规范。"
    [.art53p1i2r2]

@[legal_model] def nvart53p1i2r2Mapping : LegalModel.EnumerationMapping nvart53p1i2r2Model :=
  nvart53p1i2r2Model.mapSingleExplicit "不得参加大型群众性活动或者从事特定的活动" [.art53p1i2r2]

@[norm_projection] def nvart53p1i2r2Projection : LegalModel.EnumerationProjection nvart53p1i2r2Model :=
  nvart53p1i2r2Mapping.statement .prohibition "恐怖活动嫌疑人员"
    (prerequisites := ["被责令遵守约束措施"])

@[legal_model] def nvart53p1i3r3Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 53 "1.3" "（三）未经公安机关批准不得乘坐公共交通工具或者进入特定的场所；").literalModel
    "第 53 条第 1.3 款/项规范（记录 3）。"
    "仅核对第 53 条第 1.3 款/项对应规范。"
    [.art53p1i3r3]

@[legal_model] def nvart53p1i3r3Mapping : LegalModel.EnumerationMapping nvart53p1i3r3Model :=
  nvart53p1i3r3Model.mapSingleExplicit "未经公安机关批准不得乘坐公共交通工具或者进入特定的场所" [.art53p1i3r3]

@[norm_projection] def nvart53p1i3r3Projection : LegalModel.EnumerationProjection nvart53p1i3r3Model :=
  nvart53p1i3r3Mapping.statement .prohibition "恐怖活动嫌疑人员"
    (prerequisites := ["被责令遵守约束措施"])

@[legal_model] def nvart53p1i4r4Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 53 "1.4" "（四）不得与特定的人员会见或者通信；").literalModel
    "第 53 条第 1.4 款/项规范（记录 4）。"
    "仅核对第 53 条第 1.4 款/项对应规范。"
    [.art53p1i4r4]

@[legal_model] def nvart53p1i4r4Mapping : LegalModel.EnumerationMapping nvart53p1i4r4Model :=
  nvart53p1i4r4Model.mapSingleExplicit "不得与特定的人员会见或者通信" [.art53p1i4r4]

@[norm_projection] def nvart53p1i4r4Projection : LegalModel.EnumerationProjection nvart53p1i4r4Model :=
  nvart53p1i4r4Mapping.statement .prohibition "恐怖活动嫌疑人员"
    (prerequisites := ["被责令遵守约束措施"])

@[legal_model] def nvart53p1i5r5Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 53 "1.5" "（五）定期向公安机关报告活动情况；").literalModel
    "第 53 条第 1.5 款/项规范（记录 5）。"
    "仅核对第 53 条第 1.5 款/项对应规范。"
    [.art53p1i5r5]

@[legal_model] def nvart53p1i5r5Mapping : LegalModel.EnumerationMapping nvart53p1i5r5Model :=
  nvart53p1i5r5Model.mapSingleExplicit "定期向公安机关报告活动情况" [.art53p1i5r5]

@[norm_projection] def nvart53p1i5r5Projection : LegalModel.EnumerationProjection nvart53p1i5r5Model :=
  nvart53p1i5r5Mapping.statement .duty "恐怖活动嫌疑人员"
    (prerequisites := ["被责令遵守约束措施"])
    (proceduralTiming := some "定期")

@[legal_model] def nvart53p1i6r6Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 53 "1.6" "（六）将护照等出入境证件、身份证件、驾驶证件交公安机关保存。").literalModel
    "第 53 条第 1.6 款/项规范（记录 6）。"
    "仅核对第 53 条第 1.6 款/项对应规范。"
    [.art53p1i6r6]

@[legal_model] def nvart53p1i6r6Mapping : LegalModel.EnumerationMapping nvart53p1i6r6Model :=
  nvart53p1i6r6Model.mapSingleExplicit "将护照等出入境证件、身份证件、驾驶证件交公安机关保存" [.art53p1i6r6]

@[norm_projection] def nvart53p1i6r6Projection : LegalModel.EnumerationProjection nvart53p1i6r6Model :=
  nvart53p1i6r6Mapping.statement .duty "恐怖活动嫌疑人员"
    (prerequisites := ["被责令遵守约束措施"])

@[legal_model] def nvart53p2r0Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 53 "2" "公安机关可以采取电子监控、不定期检查等方式对其遵守约束措施的情况进行监督。").literalModel
    "第 53 条第 2 款/项规范（记录 0）。"
    "仅核对第 53 条第 2 款/项对应规范。"
    [.art53p2r0]

@[legal_model] def nvart53p2r0Mapping : LegalModel.EnumerationMapping nvart53p2r0Model :=
  nvart53p2r0Model.mapSingleExplicit "公安机关可以采取电子监控、不定期检查等方式对其遵守约束措施的情况进行监督" [.art53p2r0]

@[norm_projection] def nvart53p2r0Projection : LegalModel.EnumerationProjection nvart53p2r0Model :=
  nvart53p2r0Mapping.statement .permission "公安机关"
    (decode := nvart53p2r0Mapping.decodeExact "采取电子监控、不定期检查等方式对遵守约束措施的情况进行监督" "公安机关可以采取电子监控、不定期检查等方式对其遵守约束措施的情况进行监督")
    (prerequisites := ["恐怖活动嫌疑人员被采取约束措施"])

@[legal_model] def nvart53p3r0Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 53 "3" "采取前两款规定的约束措施的期限不得超过三个月。对不需要继续采取约束措施的，应当及时解除。").literalModel
    "第 53 条第 3 款/项规范（记录 0）。"
    "仅核对第 53 条第 3 款/项对应规范。"
    [.art53p3r0]

@[legal_model] def nvart53p3r0Mapping : LegalModel.EnumerationMapping nvart53p3r0Model :=
  nvart53p3r0Model.mapSingleExplicit "采取前两款规定的约束措施的期限不得超过三个月。对不需要继续采取约束措施的，应当及时解除" [.art53p3r0]

@[norm_projection] def nvart53p3r0Projection : LegalModel.EnumerationProjection nvart53p3r0Model :=
  nvart53p3r0Mapping.statement .procedure "公安机关"
    (decode := nvart53p3r0Mapping.decodeExact "约束措施的期限不得超过三个月；对不需要继续采取约束措施的，应当及时解除" "采取前两款规定的约束措施的期限不得超过三个月。对不需要继续采取约束措施的，应当及时解除")
    (prerequisites := ["采取约束措施"])
    (proceduralTiming := some "三个月")
    (quantityConstraint := some "三个月")

-- 第 54 条
@[legal_model] def nvart54p1r0Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 54 "1" "公安机关经调查，发现犯罪事实或者犯罪嫌疑人的，应当依照刑事诉讼法的规定立案侦查。").literalModel
    "第 54 条第 1 款/项规范（记录 0）。"
    "仅核对第 54 条第 1 款/项对应规范。"
    [.art54p1r0]

@[legal_model] def nvart54p1r0Mapping : LegalModel.EnumerationMapping nvart54p1r0Model :=
  nvart54p1r0Model.mapSingleExplicit "公安机关经调查，发现犯罪事实或者犯罪嫌疑人的，应当依照刑事诉讼法的规定立案侦查" [.art54p1r0]

@[norm_projection] def nvart54p1r0Projection : LegalModel.EnumerationProjection nvart54p1r0Model :=
  nvart54p1r0Mapping.statement .duty "公安机关"
    (decode := nvart54p1r0Mapping.decodeExact "依照刑事诉讼法的规定立案侦查" "公安机关经调查，发现犯罪事实或者犯罪嫌疑人的，应当依照刑事诉讼法的规定立案侦查")
    (prerequisites := ["经调查发现犯罪事实或者犯罪嫌疑人"])

@[legal_model] def nvart54p1r1Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 54 "1" "本章规定的有关期限届满，公安机关未立案侦查的，应当解除有关措施。").literalModel
    "第 54 条第 1 款/项规范（记录 1）。"
    "仅核对第 54 条第 1 款/项对应规范。"
    [.art54p1r1]

@[legal_model] def nvart54p1r1Mapping : LegalModel.EnumerationMapping nvart54p1r1Model :=
  nvart54p1r1Model.mapSingleExplicit "本章规定的有关期限届满，公安机关未立案侦查的，应当解除有关措施" [.art54p1r1]

@[norm_projection] def nvart54p1r1Projection : LegalModel.EnumerationProjection nvart54p1r1Model :=
  nvart54p1r1Mapping.statement .duty "公安机关"
    (decode := nvart54p1r1Mapping.decodeExact "解除有关措施" "本章规定的有关期限届满，公安机关未立案侦查的，应当解除有关措施")
    (prerequisites := ["本章规定的有关期限届满", "公安机关未立案侦查"])
    (proceduralTiming := some "期限届满")

-- 第 61 条
@[legal_model] def nvart61p1r0Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "1" "恐怖事件发生后，负责应对处置的反恐怖主义工作领导机构可以决定由有关部门和单位采取下列一项或者多项应对处置措施：").literalModel
    "第 61 条第 1 款/项规范（记录 0）。"
    "仅核对第 61 条第 1 款/项对应规范。"
    [.art61p1r0]

@[legal_model] def nvart61p1r0Mapping : LegalModel.EnumerationMapping nvart61p1r0Model :=
  nvart61p1r0Model.mapSingleExplicit "恐怖事件发生后，负责应对处置的反恐怖主义工作领导机构可以决定由有关部门和单位采取下列一项或者多项应对处置措施" [.art61p1r0]

@[norm_projection] def nvart61p1r0Projection : LegalModel.EnumerationProjection nvart61p1r0Model :=
  nvart61p1r0Mapping.statement .authority "负责应对处置的反恐怖主义工作领导机构"
    (decode := nvart61p1r0Mapping.decodeExact "决定由有关部门和单位采取一项或者多项应对处置措施" "恐怖事件发生后，负责应对处置的反恐怖主义工作领导机构可以决定由有关部门和单位采取下列一项或者多项应对处置措施")
    (prerequisites := ["恐怖事件发生后"])

@[legal_model] def nvart61p1r1Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "1" "组织营救和救治受害人员，疏散、撤离并妥善安置受到威胁的人员以及采取其他救助措施；").literalModel
    "第 61 条第 1 款/项规范（记录 1）。"
    "仅核对第 61 条第 1 款/项对应规范。"
    [.art61p1r1]

@[legal_model] def nvart61p1r1Mapping : LegalModel.EnumerationMapping nvart61p1r1Model :=
  nvart61p1r1Model.mapSingleExplicit "组织营救和救治受害人员，疏散、撤离并妥善安置受到威胁的人员以及采取其他救助措施" [.art61p1r1]

@[norm_projection] def nvart61p1r1Projection : LegalModel.EnumerationProjection nvart61p1r1Model :=
  nvart61p1r1Mapping.statement .duty "有关部门和单位"
    (prerequisites := ["反恐怖主义工作领导机构决定采取应对处置措施"])

@[legal_model] def nvart61p1r2Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "1" "封锁现场和周边道路，查验现场人员的身份证件，在有关场所附近设置临时警戒线；").literalModel
    "第 61 条第 1 款/项规范（记录 2）。"
    "仅核对第 61 条第 1 款/项对应规范。"
    [.art61p1r2]

@[legal_model] def nvart61p1r2Mapping : LegalModel.EnumerationMapping nvart61p1r2Model :=
  nvart61p1r2Model.mapSingleExplicit "封锁现场和周边道路，查验现场人员的身份证件，在有关场所附近设置临时警戒线" [.art61p1r2]

@[norm_projection] def nvart61p1r2Projection : LegalModel.EnumerationProjection nvart61p1r2Model :=
  nvart61p1r2Mapping.statement .duty "有关部门和单位"
    (prerequisites := ["反恐怖主义工作领导机构决定采取应对处置措施"])

@[legal_model] def nvart61p1r3Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "1" "在特定区域内实施空域、海（水）域管制，对特定区域内的交通运输工具进行检查；").literalModel
    "第 61 条第 1 款/项规范（记录 3）。"
    "仅核对第 61 条第 1 款/项对应规范。"
    [.art61p1r3]

@[legal_model] def nvart61p1r3Mapping : LegalModel.EnumerationMapping nvart61p1r3Model :=
  nvart61p1r3Model.mapSingleExplicit "在特定区域内实施空域、海（水）域管制，对特定区域内的交通运输工具进行检查" [.art61p1r3]

@[norm_projection] def nvart61p1r3Projection : LegalModel.EnumerationProjection nvart61p1r3Model :=
  nvart61p1r3Mapping.statement .duty "有关部门和单位"
    (prerequisites := ["反恐怖主义工作领导机构决定采取应对处置措施"])

@[legal_model] def nvart61p1r4Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "1" "在特定区域内实施互联网、无线电、通讯管制；").literalModel
    "第 61 条第 1 款/项规范（记录 4）。"
    "仅核对第 61 条第 1 款/项对应规范。"
    [.art61p1r4]

@[legal_model] def nvart61p1r4Mapping : LegalModel.EnumerationMapping nvart61p1r4Model :=
  nvart61p1r4Model.mapSingleExplicit "在特定区域内实施互联网、无线电、通讯管制" [.art61p1r4]

@[norm_projection] def nvart61p1r4Projection : LegalModel.EnumerationProjection nvart61p1r4Model :=
  nvart61p1r4Mapping.statement .duty "有关部门和单位"
    (prerequisites := ["反恐怖主义工作领导机构决定采取应对处置措施"])

@[legal_model] def nvart61p1r5Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "1" "在特定区域内或者针对特定人员实施出境入境管制；").literalModel
    "第 61 条第 1 款/项规范（记录 5）。"
    "仅核对第 61 条第 1 款/项对应规范。"
    [.art61p1r5]

@[legal_model] def nvart61p1r5Mapping : LegalModel.EnumerationMapping nvart61p1r5Model :=
  nvart61p1r5Model.mapSingleExplicit "在特定区域内或者针对特定人员实施出境入境管制" [.art61p1r5]

@[norm_projection] def nvart61p1r5Projection : LegalModel.EnumerationProjection nvart61p1r5Model :=
  nvart61p1r5Mapping.statement .duty "有关部门和单位"
    (prerequisites := ["反恐怖主义工作领导机构决定采取应对处置措施"])

@[legal_model] def nvart61p1r6Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "1" "禁止或者限制使用有关设备、设施，关闭或者限制使用有关场所，中止人员密集的活动或者可能导致危害扩大的生产经营活动；").literalModel
    "第 61 条第 1 款/项规范（记录 6）。"
    "仅核对第 61 条第 1 款/项对应规范。"
    [.art61p1r6]

@[legal_model] def nvart61p1r6Mapping : LegalModel.EnumerationMapping nvart61p1r6Model :=
  nvart61p1r6Model.mapSingleExplicit "禁止或者限制使用有关设备、设施，关闭或者限制使用有关场所，中止人员密集的活动或者可能导致危害扩大的生产经营活动" [.art61p1r6]

@[norm_projection] def nvart61p1r6Projection : LegalModel.EnumerationProjection nvart61p1r6Model :=
  nvart61p1r6Mapping.statement .duty "有关部门和单位"
    (prerequisites := ["反恐怖主义工作领导机构决定采取应对处置措施"])

@[legal_model] def nvart61p1r7Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "1" "抢修被损坏的交通、电信、互联网、广播电视、供水、排水、供电、供气、供热等公共设施；").literalModel
    "第 61 条第 1 款/项规范（记录 7）。"
    "仅核对第 61 条第 1 款/项对应规范。"
    [.art61p1r7]

@[legal_model] def nvart61p1r7Mapping : LegalModel.EnumerationMapping nvart61p1r7Model :=
  nvart61p1r7Model.mapSingleExplicit "抢修被损坏的交通、电信、互联网、广播电视、供水、排水、供电、供气、供热等公共设施" [.art61p1r7]

@[norm_projection] def nvart61p1r7Projection : LegalModel.EnumerationProjection nvart61p1r7Model :=
  nvart61p1r7Mapping.statement .duty "有关部门和单位"
    (prerequisites := ["反恐怖主义工作领导机构决定采取应对处置措施"])

@[legal_model] def nvart61p1r8Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "1" "组织志愿人员参加反恐怖主义救援工作，要求具有特定专长的人员提供服务；").literalModel
    "第 61 条第 1 款/项规范（记录 8）。"
    "仅核对第 61 条第 1 款/项对应规范。"
    [.art61p1r8]

@[legal_model] def nvart61p1r8Mapping : LegalModel.EnumerationMapping nvart61p1r8Model :=
  nvart61p1r8Model.mapSingleExplicit "组织志愿人员参加反恐怖主义救援工作，要求具有特定专长的人员提供服务" [.art61p1r8]

@[norm_projection] def nvart61p1r8Projection : LegalModel.EnumerationProjection nvart61p1r8Model :=
  nvart61p1r8Mapping.statement .duty "有关部门和单位"
    (prerequisites := ["反恐怖主义工作领导机构决定采取应对处置措施"])

@[legal_model] def nvart61p1r9Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "1" "其他必要的应对处置措施。").literalModel
    "第 61 条第 1 款/项规范（记录 9）。"
    "仅核对第 61 条第 1 款/项对应规范。"
    [.art61p1r9]

@[legal_model] def nvart61p1r9Mapping : LegalModel.EnumerationMapping nvart61p1r9Model :=
  nvart61p1r9Model.mapSingleExplicit "其他必要的应对处置措施" [.art61p1r9]

@[norm_projection] def nvart61p1r9Projection : LegalModel.EnumerationProjection nvart61p1r9Model :=
  nvart61p1r9Mapping.statement .other "有关部门和单位"
    (decode := nvart61p1r9Mapping.decodeExact "采取其他必要的应对处置措施" "其他必要的应对处置措施")
    (prerequisites := ["反恐怖主义工作领导机构决定采取应对处置措施"])

@[legal_model] def nvart61p2r0Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "2" "采取前款第三项至第五项规定的应对处置措施，由省级以上反恐怖主义工作领导机构决定或者批准；").literalModel
    "第 61 条第 2 款/项规范（记录 0）。"
    "仅核对第 61 条第 2 款/项对应规范。"
    [.art61p2r0]

@[legal_model] def nvart61p2r0Mapping : LegalModel.EnumerationMapping nvart61p2r0Model :=
  nvart61p2r0Model.mapSingleExplicit "采取前款第三项至第五项规定的应对处置措施，由省级以上反恐怖主义工作领导机构决定或者批准" [.art61p2r0]

@[norm_projection] def nvart61p2r0Projection : LegalModel.EnumerationProjection nvart61p2r0Model :=
  nvart61p2r0Mapping.statement .procedure "省级以上反恐怖主义工作领导机构"
    (decode := nvart61p2r0Mapping.decodeExact "决定或者批准采取前款第三项至第五项规定的应对处置措施" "采取前款第三项至第五项规定的应对处置措施，由省级以上反恐怖主义工作领导机构决定或者批准")
    (prerequisites := ["采取前款第三项至第五项规定的应对处置措施"])

@[legal_model] def nvart61p2r1Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "2" "采取前款第六项规定的应对处置措施，由设区的市级以上反恐怖主义工作领导机构决定。").literalModel
    "第 61 条第 2 款/项规范（记录 1）。"
    "仅核对第 61 条第 2 款/项对应规范。"
    [.art61p2r1]

@[legal_model] def nvart61p2r1Mapping : LegalModel.EnumerationMapping nvart61p2r1Model :=
  nvart61p2r1Model.mapSingleExplicit "采取前款第六项规定的应对处置措施，由设区的市级以上反恐怖主义工作领导机构决定" [.art61p2r1]

@[norm_projection] def nvart61p2r1Projection : LegalModel.EnumerationProjection nvart61p2r1Model :=
  nvart61p2r1Mapping.statement .procedure "设区的市级以上反恐怖主义工作领导机构"
    (decode := nvart61p2r1Mapping.decodeExact "决定采取前款第六项规定的应对处置措施" "采取前款第六项规定的应对处置措施，由设区的市级以上反恐怖主义工作领导机构决定")
    (prerequisites := ["采取前款第六项规定的应对处置措施"])

@[legal_model] def nvart61p2r2Model : LegalModel (List CounterterrorismMeasuresNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 61 "2" "应对处置措施应当明确适用的时间和空间范围，并向社会公布。").literalModel
    "第 61 条第 2 款/项规范（记录 2）。"
    "仅核对第 61 条第 2 款/项对应规范。"
    [.art61p2r2]

@[legal_model] def nvart61p2r2Mapping : LegalModel.EnumerationMapping nvart61p2r2Model :=
  nvart61p2r2Model.mapSingleExplicit "应对处置措施应当明确适用的时间和空间范围，并向社会公布" [.art61p2r2]

@[norm_projection] def nvart61p2r2Projection : LegalModel.EnumerationProjection nvart61p2r2Model :=
  nvart61p2r2Mapping.statement .duty "反恐怖主义工作领导机构"
    (decode := nvart61p2r2Mapping.decodeExact "明确应对处置措施适用的时间和空间范围，并向社会公布" "应对处置措施应当明确适用的时间和空间范围，并向社会公布")
    (prerequisites := ["采取应对处置措施"])

end CnLaw.Semantics.Counterterrorism.Measures
