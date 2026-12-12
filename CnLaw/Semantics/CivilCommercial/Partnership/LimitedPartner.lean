import CnLawNational.S.CivilCommercial.S012

/-!
《中华人民共和国合伙企业法》第六十八条、第七十六条（2006 年修订，2007-06-01 起施行）。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_28f19c7b1d204e69a131292d0b793078.html
限同一有限合伙企业、同一有限合伙人及已查明事实。只核验列举行为及两款责任触发条件。
-/
namespace CnLaw.Semantics.LimitedPartner
open CnLawNational.S.CivilCommercial.S012

/-- 第六十八条第一款的两项限制独立适用。第二款仅排除执行事务的认定。
第五至八项的事实条件不得从行为名称推定。 -/
inductive Act where
  | participateInGeneralPartnerEntryOrExitDecision
  | adviseManagement
  /-- 参与选择承办本企业审计业务的会计师事务所。 -/
  | helpSelectAuditFirm
  | obtainFirmAuditedFinancialReport
  /-- 查阅本企业财务会计账簿等财务资料。 -/
  | inspectFinancialRecords (ownInterest : Bool)
  /-- 在本企业中的利益受侵害时，向有责任的合伙人主张权利或提起诉讼。 -/
  | claimAgainstResponsiblePartnerOrSue (interestInfringed : Bool)
  | urgeExercise (executiveNeglect : Bool)
  | sueToExerciseFirmRight (executiveNeglect ownName forFirm : Bool)
  | guaranteeForFirm (lawful : Bool)
  | other
  deriving DecidableEq, Repr

/-- 第二款项号。未命中仅表示不能据该列举排除，不能反推执行事务或取得代表权。 -/
def excludedItem : Act → Option Nat
  | .participateInGeneralPartnerEntryOrExitDecision => some 1
  | .adviseManagement => some 2
  | .helpSelectAuditFirm => some 3
  | .obtainFirmAuditedFinancialReport => some 4
  | .inspectFinancialRecords true => some 5
  | .claimAgainstResponsiblePartnerOrSue true => some 6
  | .urgeExercise true | .sueToExerciseFirmRight true true true => some 7
  | .guaranteeForFirm true => some 8
  | _ => none

theorem source_locations :
    [Loc.mk s_68 "1" (some 0), ⟨s_68, "2", some 1⟩,
     ⟨s_76, "1", some 0⟩, ⟨s_76, "2", some 1⟩].all Loc.inForce = true ∧
    s_68.childPaths = [[2,1], [2,2], [2,3], [2,4], [2,5], [2,6], [2,7], [2,8]] := by
  decide

theorem excluded_iff (a : Act) :
    (excludedItem a).isSome = true ↔
      a = .participateInGeneralPartnerEntryOrExitDecision ∨ a = .adviseManagement ∨
      a = .helpSelectAuditFirm ∨ a = .obtainFirmAuditedFinancialReport ∨
      a = .inspectFinancialRecords true ∨ a = .claimAgainstResponsiblePartnerOrSue true ∨
      a = .urgeExercise true ∨ a = .sueToExerciseFirmRight true true true ∨ a = .guaranteeForFirm true := by
  cases a <;> decide +revert

/-- 一条记录对应与第三人实际发生的一笔交易，编号由调用方按笔唯一分配。
两项损失均要求该笔交易造成。授权事实不推出代表行为合法。 -/
structure Deal where
  id : Nat
  groundsToBelieveGeneralPartner : Bool
  inFirmName : Bool
  authorized : Bool
  causedFirmLoss : Bool
  causedOtherPartnerLoss : Bool
  deriving Repr

inductive Event where
  | act (a : Act)
  | trade (d : Deal)

/-- 第七十六条第一款，同一笔交易承担与普通合伙人同样的责任。 -/
def external (events : List Event) (id : Nat) : Bool :=
  events.any fun
    | .act _ => false
    | .trade d => d.id == id && d.groundsToBelieveGeneralPartner

/-- 第七十六条第二款，该笔交易产生的内部赔偿责任。 -/
def compensation (events : List Event) (id : Nat) : Bool :=
  events.any fun
    | .act _ => false
    | .trade d => d.id == id && d.inFirmName && !d.authorized &&
        (d.causedFirmLoss || d.causedOtherPartnerLoss)

theorem external_iff (es : List Event) (i : Nat) :
    external es i = true ↔ ∃ d : Deal, .trade d ∈ es ∧ d.id = i ∧
      d.groundsToBelieveGeneralPartner = true := by
  unfold external
  rw [List.any_eq_true]
  constructor
  · rintro ⟨(a | d), h, p⟩
    · contradiction
    · exact ⟨d, h, by simpa using p⟩
  · rintro ⟨d, h, hi, hb⟩
    exact ⟨.trade d, h, by simp [hi, hb]⟩

theorem compensation_iff (es : List Event) (i : Nat) :
    compensation es i = true ↔ ∃ d : Deal, .trade d ∈ es ∧ d.id = i ∧
      d.inFirmName = true ∧ d.authorized = false ∧
      (d.causedFirmLoss = true ∨ d.causedOtherPartnerLoss = true) := by
  unfold compensation
  rw [List.any_eq_true]
  constructor
  · rintro ⟨(a | d), h, p⟩
    · contradiction
    · exact ⟨d, h, by simpa [and_assoc] using p⟩
  · rintro ⟨d, h, hi, hn, ha, hl⟩
    exact ⟨.trade d, h, by simp [hi, hn, ha, hl]⟩

theorem acts_only (as : List Act) (i : Nat) :
    external (as.map Event.act) i = false ∧ compensation (as.map Event.act) i = false := by
  induction as with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih => exact ih

theorem other_deal (es : List Event) (d : Deal) (i : Nat) (h : d.id ≠ i) :
    external (.trade d :: es) i = external es i ∧
    compensation (.trade d :: es) i = compensation es i := by
  simp [external, compensation, h]

/-- 在同一笔未经授权以企业名义进行的交易上，信赖与致损可独立变化。 -/
theorem unauthorized_matrix (i : Nat) (belief firmLoss partnerLoss : Bool) :
    let es := [Event.trade ⟨i, belief, true, false, firmLoss, partnerLoss⟩]
    external es i = belief ∧ compensation es i = (firmLoss || partnerLoss) := by
  simp [external, compensation]

/-- 对外查询拒绝同号多条交易记录。空记录表示已确认没有该笔交易。 -/
def assess (es : List Event) (i : Nat) : Option (Bool × Bool) :=
  let matching := es.filter fun
    | .trade d => d.id == i
    | .act _ => false
  if matching.length ≤ 1 then some (external es i, compensation es i) else none

theorem rejected_iff (es : List Event) (i : Nat) :
    assess es i = none ↔
      1 < (es.filter fun e => match e with
        | .trade d => d.id == i
        | .act _ => false).length := by
  simp [assess]

theorem single_deal (d : Deal) (as : List Act) :
    assess (.trade d :: as.map Event.act) d.id =
      some (d.groundsToBelieveGeneralPartner,
        d.inFirmName && !d.authorized && (d.causedFirmLoss || d.causedOtherPartnerLoss)) := by
  have h := acts_only as d.id
  unfold external compensation at h
  simp [assess, List.filter_map, external, compensation, h.1, h.2]

theorem assess_other_deal (es : List Event) (d : Deal) (i : Nat) (h : d.id ≠ i) :
    assess (.trade d :: es) i = assess es i := by
  obtain ⟨he, hc⟩ := other_deal es d i h
  simp [assess, he, hc, h]

theorem advice_or_lawful_security (as : List Act)
    (h : ∀ a ∈ as, a = .adviseManagement ∨ a = .guaranteeForFirm true) (i : Nat) :
    (∀ a ∈ as, excludedItem a = some 2 ∨ excludedItem a = some 8) ∧
    assess (as.map Event.act) i = some (false, false) := by
  constructor
  · intro a ha
    rcases h a ha with rfl | rfl <;> decide
  · obtain ⟨he, hc⟩ := acts_only as i
    simp [assess, List.filter_map, Function.comp_def, he, hc]
    have empty : as.filter (fun _ => false) = [] := by simp [List.filter_eq_nil_iff]
    simp [empty]

theorem acceptance (i : Nat) :
    let es := [Event.trade ⟨i, true, true, false, false, false⟩]
    external es i = true ∧ compensation es i = false ∧
    compensation [.trade ⟨i, false, true, false, false, true⟩] i = true := by
  simp [external, compensation]

end CnLaw.Semantics.LimitedPartner
