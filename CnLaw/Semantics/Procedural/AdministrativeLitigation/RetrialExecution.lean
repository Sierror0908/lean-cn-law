import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政诉讼法》再审申请、履行与执行
2017-06-27 第二次修正，2017-07-01 施行。
https://wb.flk.npc.gov.cn/flfg/PDF/23d1a3847d2440d88dda4ccc34f39ef2.pdf

第90、91条区分申请、再审事由与申请本身的执行效果。第94至96条按同一
文书、同一给付及义务人核对。第97条另查行政行为。各输出指定权利人和
机关，不能移作其他人的授权。事实有冲突时相应输入待核。
-/

namespace CnLaw.Semantics.AdministrativeLitigation.RetrialExecution
open CnLaw CnLaw.Organization

/-- 法院文书种类。调解书是否另有救济途径须另查。 -/
@[legal_model, legal_non_action] inductive Instrument where
  | judgment | ruling | mediation
  deriving DecidableEq

@[legal_model] def reviewDocs : LegalModel (List Instrument) :=
  ⟨{ source := .inEdition ⟨"cn_09_002", "2017-07-01"⟩ 90 "1" "判决、裁定"
     methods := [.literal]
     conclusion := "第90条列举两类裁判。"
     scopeNote := "仅核本条申请对象。" },
   [.judgment, .ruling]⟩

@[legal_model] def reviewTerms : LegalModel.EnumerationMapping reviewDocs :=
  { entries := [("判决", [.judgment]), ("裁定", [.ruling])] }

/-- 依次核当事人可向上一级法院申请，以及已申请时单凭申请不停止执行。
第二问查实际申请，不以第一问的主观判断已查清为前提。 -/
@[legal_model] def petition :
    LegalModel (Option Instrument → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_002", "2017-07-01"⟩ 90 "1"
       "当事人对已经发生法律效力的判决、裁定，认为确有错误的，可以向上一级人民法院申请再审，但判决、裁定不停止执行。"
     methods := [.literal]
     conclusion := "认为确有错误是申请理由。提出申请本身不阻断生效裁判执行。"
     scopeNote := "只核本条，其他中止依据和决定再审后的执行另查。"
     externalFacts := ["文书种类、当事人身份、生效、认为确有错误、已申请。"] },
   fun doc party effective believes filed =>
     match doc with
     | none => (.undetermined, .undetermined)
     | some d =>
       if party = .established ∧ d ∈ reviewDocs.expected then
         (effective.and believes, effective.and filed)
       else (.undetermined, .undetermined)⟩

theorem petition_effects_iff (d : Instrument) (p e b f : FactStatus) :
    let out := petition.expected (some d) p e b f
    (out.1 = .established ↔ d ≠ .mediation ∧ p = .established ∧
      e = .established ∧ b = .established) ∧
    (out.2 = .established ↔ d ≠ .mediation ∧ p = .established ∧
      e = .established ∧ f = .established) := by
  cases d <;> cases p <;> simp [petition, reviewDocs, FactStatus.and_eq_established_iff]

@[legal_auxiliary "三值逻辑合取否定的消去规则"]
private theorem eitherNo (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem petition_effects_negative (d : Instrument) (p e b f : FactStatus) :
    let out := petition.expected (some d) p e b f
    (out.1 = .negated ↔ d ≠ .mediation ∧ p = .established ∧
      (e = .negated ∨ b = .negated)) ∧
    (out.2 = .negated ↔ d ≠ .mediation ∧ p = .established ∧
      (e = .negated ∨ f = .negated)) := by
  cases d <;> cases p <;> simp [petition, reviewDocs, eitherNo]

theorem petition_missing_doc (p e b f : FactStatus) :
    petition.expected none p e b f = (.undetermined, .undetermined) := rfl

/-- 第91条已进入审查的当事人申请。其余六项合并取证，任一成立即肯定，
全部排除才否定。推翻力就所提证据核定，公正审判风险就所指程序问题核定。 -/
@[legal_model] structure Grounds where
  fresh : FactStatus
  sufficient : FactStatus
  breach : FactStatus
  possibleImpact : FactStatus
  otherGround : FactStatus

@[legal_model] def mustRetry : LegalModel (Grounds → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_002", "2017-07-01"⟩ 91 "1"
       "当事人的申请符合下列情形之一的，人民法院应当再审："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_09_002", "2017-07-01"⟩ 91 "1.2"
         "有新的证据，足以推翻原判决、裁定的；", .relatedProvision, "新证据还需有足够推翻力。"⟩,
       ⟨.inEdition ⟨"cn_09_002", "2017-07-01"⟩ 91 "1.5"
         "违反法律规定的诉讼程序，可能影响公正审判的；", .relatedProvision, "核可能影响，无需已造成影响。"⟩]
     conclusion := "项内条件须同时满足，各项独立触发应当再审。"
     scopeNote := "只核法定事由，不判申请程序条件和再审结果。"
     externalFacts := ["新证据及推翻力、程序违法及可能影响、其余项有无成立。"] },
   fun g => ((g.fresh.and g.sufficient).or (g.breach.and g.possibleImpact)).or g.otherGround⟩

@[legal_auxiliary "三值逻辑析取成立的消去规则"]
private theorem eitherYes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem retrial_ground_positive (g : Grounds) :
    mustRetry.expected g = .established ↔
      (g.fresh = .established ∧ g.sufficient = .established) ∨
      (g.breach = .established ∧ g.possibleImpact = .established) ∨
      g.otherGround = .established := by
  simp only [mustRetry, eitherYes, FactStatus.and_eq_established_iff, or_assoc]

theorem retrial_ground_negative (g : Grounds) :
    mustRetry.expected g = .negated ↔
      (g.fresh = .negated ∨ g.sufficient = .negated) ∧
      (g.breach = .negated ∨ g.possibleImpact = .negated) ∧
      g.otherGround = .negated := by
  simp only [mustRetry, FactStatus.or_eq_negated_iff, eitherNo, and_assoc]

@[legal_model] def bindingDocs : LegalModel (List Instrument) :=
  ⟨{ source := .inEdition ⟨"cn_09_002", "2017-07-01"⟩ 94 "1" "判决、裁定、调解书"
     methods := [.literal]
     conclusion := "履行对象还包括调解书。"
     scopeNote := "限人民法院文书。" },
   [.judgment, .ruling, .mediation]⟩

@[legal_model] def bindingTerms : LegalModel.EnumerationMapping bindingDocs :=
  { entries := [("判决", [.judgment]), ("裁定", [.ruling]), ("调解书", [.mediation])] }

/-- 先查该文书是否给所查当事人设定义务，再查生效。 -/
@[legal_model] def performance :
    LegalModel (Option Instrument → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_002", "2017-07-01"⟩ 94 "1"
       "当事人必须履行人民法院发生法律效力的判决、裁定、调解书。"
     methods := [.literal]
     conclusion := "对文书指定的义务当事人，生效触发本条履行要求。"
     scopeNote := "不确定具体履行期，也不从生效推出已拒绝履行。"
     externalFacts := ["文书种类、义务当事人身份和生效状态。"] },
   fun doc bound effective =>
     match doc with
     | none => .undetermined
     | some d => if bound = .established ∧ d ∈ bindingDocs.expected then effective else .undetermined⟩

theorem execution_duty_scope (d : Instrument) (b e : FactStatus) :
    performance.expected (some d) b e =
      if b = .established then e else .undetermined := by
  cases d <;> cases b <;> rfl

theorem petition_and_duty (d : Instrument) (b : FactStatus) :
    performance.expected (some d) .established .established = .established ∧
    (petition.expected (some d) .established .established b .established).2 =
      if d = .mediation then .undetermined else .established := by
  cases d <;> exact ⟨rfl, rfl⟩

/-- 拒履事实针对同一文书确定的义务。先核是否为两条所列义务当事人，
再查本案中是否以行政机关身份负担义务。否指公民、法人或其他组织。
未生效却报拒履该生效文书时，记录相互冲突。 -/
@[legal_model] structure Refusal where
  doc : Option Instrument
  properDebtor : FactStatus
  asAgency : FactStatus
  effective : FactStatus
  refused : FactStatus

@[legal_model] def refusalTrigger (r : Refusal) (extra : FactStatus) : FactStatus :=
  match performance.expected r.doc r.properDebtor r.effective with
  | .established => r.refused.and extra
  | .negated => if r.refused = .established then .undetermined else .negated
  | .undetermined => .undetermined

/-- 两种执行路径分别核对。第一项是法条的共同门槛，第二项核法院申请，
第三项核行政机关自行执行。 -/
@[legal_model] structure Routes where
  trigger : FactStatus
  request : FactStatus
  direct : FactStatus
  deriving DecidableEq

@[legal_model] def privateRefusal :
    LegalModel (Refusal → FactStatus → FactStatus → Routes) :=
  ⟨{ source := .inEdition ⟨"cn_09_002", "2017-07-01"⟩ 95 "1"
       "公民、法人或者其他组织拒绝履行判决、裁定、调解书的，行政机关或者第三人可以向第一审人民法院申请强制执行，或者由行政机关依法强制执行。"
     methods := [.literal, .systematic]
     supporting := [⟨performance.reading.source, .relatedProvision, "先核生效文书履行义务。"⟩]
     conclusion := "行政机关或第三人可向一审法院申请。自行执行另核行政机关的法定权限。"
     scopeNote := "义务人限公民、法人或其他组织。申请人身份未获肯定时不判断其申请权。"
     externalFacts := ["文书及该类当事人拒履事实、申请人是否为适格行政机关或第三人、行政机关自行执行依据。"] },
   fun r applicant authority =>
     if r.asAgency = .negated then
       let t := refusalTrigger r .established
       ⟨t, if applicant = .established then t else .undetermined, refusalTrigger r authority⟩
     else ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem private_execution_routes (d : Instrument) (f a h : FactStatus) :
    privateRefusal.expected ⟨some d, .established, .negated, .established, f⟩ a h =
      ⟨f, if a = .established then f else .undetermined,
       h.and f⟩ := by
  cases d <;> cases f <;> cases h <;> rfl

/-- 第一审法院可公告拒履情况，以及可通知银行从该机关账户划拨。 -/
@[legal_model] def agencyRefusal :
    LegalModel (Refusal → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_002", "2017-07-01"⟩ 96 "1"
       "行政机关拒绝履行判决、裁定、调解书的，第一审人民法院可以采取下列措施："
     methods := [.literal, .systematic]
     supporting := [
       ⟨performance.reading.source, .relatedProvision, "先核生效文书履行义务。"⟩,
       ⟨.inEdition ⟨"cn_09_002", "2017-07-01"⟩ 96 "1.1"
         "对应当归还的罚款或者应当给付的款额，通知银行从该行政机关的账户内划拨；",
         .relatedProvision, "划拨限于本项两类款项。"⟩,
       ⟨.inEdition ⟨"cn_09_002", "2017-07-01"⟩ 96 "1.3"
         "将行政机关拒绝履行的情况予以公告；", .relatedProvision, "公告不以涉及金钱为限。"⟩]
     conclusion := "行政机关拒履时可以公告，划拨另需应退罚款或应付款额。"
     scopeNote := "仅核第一审法院这两项权限，不判断是否实际采取。"
     externalFacts := ["文书及行政机关拒履事实、是否有应退罚款、是否有应付款额。"] },
   fun r refund payment =>
     if r.asAgency = .established then
       (refusalTrigger r .established, refusalTrigger r (refund.or payment))
     else (.undetermined, .undetermined)⟩

theorem agency_execution_measures (d : Instrument) (f x y : FactStatus) :
    agencyRefusal.expected ⟨some d, .established, .established, .established, f⟩ x y =
      (f, (x.or y).and f) := by
  cases d <;> cases f <;> cases x <;> cases y <;> rfl

theorem agency_refund_or_payment (d : Instrument) (x y : FactStatus) :
    (agencyRefusal.expected ⟨some d, .established, .established, .established, .established⟩ x y).2 =
      .established ↔ x = .established ∨ y = .established := by
  rw [agency_execution_measures]
  cases x <;> cases y <;> decide

/-- 同一义务人不能既按第95条被申请执行，又按第96条受公告。 -/
theorem refusal_routes_exclusive (r : Refusal) (a h x y : FactStatus) :
    (privateRefusal.expected r a h).request = .established →
      agencyRefusal.expected r x y = (.undetermined, .undetermined) := by
  cases hr : r.asAgency <;> simp [privateRefusal, agencyRefusal, hr]

theorem execution_unknown_doc (role b e f a h x y : FactStatus) :
    let r : Refusal := ⟨none, b, role, e, f⟩
    performance.expected none b e = .undetermined ∧
    privateRefusal.expected r a h = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    agencyRefusal.expected r x y = (.undetermined, .undetermined) := by
  cases role <;> cases a <;> exact ⟨rfl, rfl, rfl⟩

theorem execution_debtor_unverified (d : Instrument) (role b e f a h x y : FactStatus)
    (hb : b ≠ .established) :
    let r : Refusal := ⟨some d, b, role, e, f⟩
    privateRefusal.expected r a h = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    agencyRefusal.expected r x y = (.undetermined, .undetermined) := by
  cases b <;> cases role <;> cases a <;> first | contradiction | exact ⟨rfl, rfl⟩

theorem execution_inconsistent_refusal (d : Instrument) (role a h x y : FactStatus) :
    let r : Refusal := ⟨some d, .established, role, .negated, .established⟩
    privateRefusal.expected r a h = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    agencyRefusal.expected r x y = (.undetermined, .undetermined) := by
  cases d <;> cases role <;> cases a <;> exact ⟨rfl, rfl⟩

/-- 行政行为的非诉执行。期限内未起诉由外部在法定期间届满后核定。
未届满且尚未起诉为待核。两条路径分别输入依法核实的其他条件。 -/
@[legal_model] def actExecution :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Routes) :=
  ⟨{ source := .inEdition ⟨"cn_09_002", "2017-07-01"⟩ 97 "1"
       "公民、法人或者其他组织对行政行为在法定期限内不提起诉讼又不履行的，行政机关可以申请人民法院强制执行，或者依法强制执行。"
     methods := [.literal]
     conclusion := "逾法定期限未诉和未履行缺一不可。申请法院与自行执行各查依据。"
     scopeNote := "仅行政机关对公民、法人或者其他组织的行政行为，不推定法院准予。"
     externalFacts := ["双方身份、期间内未诉、未履行、法院申请其他条件、自行执行依据。"] },
   fun actors noSuit unperformed court direct =>
     if actors = .established then
       let t := noSuit.and unperformed
       ⟨t, t.and court, t.and direct⟩
     else ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem act_execution_conditions (s u c h : FactStatus) :
    let r := actExecution.expected .established s u c h
    (r.trigger = .established ↔ s = .established ∧ u = .established) ∧
    (r.request = .established ↔ s = .established ∧ u = .established ∧ c = .established) ∧
    (r.direct = .established ↔ s = .established ∧ u = .established ∧ h = .established) := by
  simp [actExecution, FactStatus.and_eq_established_iff, and_assoc]

theorem act_execution_negative (s u c h : FactStatus) :
    let r := actExecution.expected .established s u c h
    (r.trigger = .negated ↔ s = .negated ∨ u = .negated) ∧
    (r.request = .negated ↔ s = .negated ∨ u = .negated ∨ c = .negated) ∧
    (r.direct = .negated ↔ s = .negated ∨ u = .negated ∨ h = .negated) := by
  simp [actExecution, eitherNo, or_assoc]

theorem act_execution_outside (a s u c h : FactStatus) (ha : a ≠ .established) :
    actExecution.expected a s u c h = ⟨.undetermined, .undetermined, .undetermined⟩ := by
  simp [actExecution, ha]

/-- 第95条三项分别取决于拒履、申请资格和自行执行依据。
义务人类别未明或为行政机关时，即使另有执行依据也全部待核。 -/
theorem private_execution_status (doc : Option Instrument) (b role e f a h : FactStatus) :
    privateRefusal.expected ⟨doc, b, role, e, f⟩ a h =
      if doc.isSome ∧ b = .established ∧ role = .negated then
        match e with
        | .established => ⟨f, if a = .established then f else .undetermined, h.and f⟩
        | .negated =>
          let t := if f = .established then FactStatus.undetermined else .negated
          ⟨t, if a = .established then t else .undetermined, t⟩
        | .undetermined => ⟨.undetermined, .undetermined, .undetermined⟩
      else ⟨.undetermined, .undetermined, .undetermined⟩ := by
  cases doc with
  | none => cases role <;> cases a <;> rfl
  | some d =>
    cases role <;> cases b <;> cases e <;>
      first | rfl | exact private_execution_routes d f a h |
        (simp [privateRefusal, refusalTrigger, execution_duty_scope])

/-- 第96条公告不查款项，划拨另查两类款项。身份不符、身份未明或
文书生效待查时，即使有应付款额，两项也均待核。 -/
theorem agency_execution_status (doc : Option Instrument) (b role e f x y : FactStatus) :
    agencyRefusal.expected ⟨doc, b, role, e, f⟩ x y =
      if doc.isSome ∧ b = .established ∧ role = .established then
        match e with
        | .established => (f, (x.or y).and f)
        | .negated =>
          let t := if f = .established then FactStatus.undetermined else .negated
          (t, t)
        | .undetermined => (.undetermined, .undetermined)
      else (.undetermined, .undetermined) := by
  cases doc with
  | none => cases role <;> rfl
  | some d =>
    cases role <;> cases b <;> cases e <;>
      first | rfl | exact agency_execution_measures d f x y |
        (simp [agencyRefusal, refusalTrigger, execution_duty_scope])

-- 身份待查时，既不能推定为第95条的义务人，也不能推定为行政机关。
example : (privateRefusal.expected ⟨some .judgment, .established, .undetermined,
    .established, .established⟩ .established .established).request = .undetermined := rfl

example : (agencyRefusal.expected ⟨some .judgment, .established, .undetermined,
    .established, .established⟩ .negated .established).2 = .undetermined := rfl

-- 行政机关拒履时，不能绕过第95条的身份限制自行执行。
example : (privateRefusal.expected ⟨some .judgment, .established, .established,
    .established, .established⟩ .established .established).direct = .undetermined := rfl

-- 即使行政机关拒履且有应付款额，判决生效待查时仍不能肯定划拨权限。
example : (agencyRefusal.expected ⟨some .judgment, .established, .established,
    .undetermined, .established⟩ .negated .established).2 = .undetermined := rfl

example : mustRetry.expected ⟨.established, .negated, .established, .undetermined,
    .negated⟩ = .undetermined := rfl

example : agencyRefusal.expected ⟨some .mediation, .established, .established, .established,
    .established⟩ .negated .negated = (.established, .negated) := rfl

example :
    let readings := [reviewDocs.reading, petition.reading, mustRetry.reading,
      bindingDocs.reading, performance.reading, privateRefusal.reading,
      agencyRefusal.reading, actExecution.reading]
    readings.map (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun s => (s.provision.article, s.provision.paragraph))) =
      [[(90, "1")], [(90, "1")], [(91, "1"), (91, "1.2"), (91, "1.5")],
       [(94, "1")], [(94, "1")], [(95, "1"), (94, "1")],
       [(96, "1"), (94, "1"), (96, "1.1"), (96, "1.3")], [(97, "1")]] := rfl

end CnLaw.Semantics.AdministrativeLitigation.RetrialExecution
