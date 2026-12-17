import CnLaw.Kernel.LegalModel.Attributes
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

end CnLaw.Semantics.Counterterrorism.Measures
