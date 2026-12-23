import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 民事请求权的诉讼时效从哪个事实发生之日起算？

《最高人民法院关于审理民事案件适用诉讼时效制度若干问题的规定》第4至7条，
2020年12月23日修正，修正文本自2021年1月1日起施行。个案时间效力另核。
原文见 corpus/civil_limitation_interp.md。

仅返回起算事由发生日。期间如何计入首日、届满、中止和中断属于后续计算。
所有认知日指经认定最早知道或者应当知道该项事实之日。未查清应知日对
实际知悉日的影响时，不得径以实际知悉日代替。缺证或非法日期不生成日期。
-/

namespace CnLaw.Semantics.LimitationAccrual

open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 共用公历校验，保留未知日期。 -/
@[legal_auxiliary "仅校验输入是否为有效公历日期，不决定选择哪一项起算事实。"]
def checked : Option Ymd → Option Ymd
  | some d => if d.valid then some d else none
  | none => none

@[legal_auxiliary "公历输入校验的正向刻画，与各法律起算事由的选择无关。"]
theorem checked_iff (x : Option Ymd) (d : Ymd) :
    checked x = some d ↔ x = some d ∧ d.valid = true := by
  cases x with
  | none => simp [checked]
  | some t => by_cases h : t.valid = true <;> simp [checked, h] <;> grind

@[legal_auxiliary "仅刻画公历校验缺失或日期非法的分支。"]
theorem checked_none (x : Option Ymd) :
    checked x = none ↔ x = none ∨ ∃ d, x = some d ∧ d.valid = false := by
  cases x with
  | none => simp [checked]
  | some t => cases h : t.valid <;> simp [checked, h]

/-! ## 第4条 未约定履行期限的合同 -/

/-- 能否依法确定履行期限与能否取得具体日期的证据分开。拒绝只问第一次主张时的明确拒绝。 -/
@[legal_model] structure Performance where
  determinable : FactStatus
  termEnd : Option Ymd
  refusedAtFirstDemand : FactStatus
  refusalDay : Option Ymd
  graceEnd : Option Ymd

@[legal_model] def performanceStart : LegalModel (Performance → Option Ymd) :=
  ⟨{ source := { provision := ⟨.registered "civil_limitation_interp", "2020-12-23", .ordinary 4, "1"⟩
                 quotation := "未约定履行期限的合同，依照民法典第五百一十条、第五百一十一条的规定，可以确定履行期限的，诉讼时效期间从履行期限届满之日起计算；不能确定履行期限的，诉讼时效期间从债权人要求债务人履行义务的宽限期届满之日起计算，但债务人在债权人第一次向其主张权利之时明确表示不履行义务的，诉讼时效期间从债务人明确表示不履行义务之日起计算。" }
     methods := [.literal]
     conclusion := "先核能否依法确定履行期限。不能确定时才区分首次主张即明确拒绝与宽限期届满。"
     scopeNote := "限未约定履行期限的合同。不将尚未查明能否确定期限当作法律上不能确定。"
     externalFacts := ["依民法典第510、511条能否确定期限、届满日、第一次主张时的明确拒绝及其日期、宽限期届满日。"] },
   fun p => match p.determinable with
   | .established => checked p.termEnd
   | .negated => match p.refusedAtFirstDemand with
     | .established => checked p.refusalDay
     | .negated => checked p.graceEnd
     | .undetermined => none
   | .undetermined => none⟩

theorem performance_iff (p : Performance) (d : Ymd) :
    performanceStart.expected p = some d ↔
      d.valid = true ∧
      ((p.determinable = .established ∧ p.termEnd = some d) ∨
       (p.determinable = .negated ∧
         ((p.refusedAtFirstDemand = .established ∧ p.refusalDay = some d) ∨
          (p.refusedAtFirstDemand = .negated ∧ p.graceEnd = some d)))) := by
  rcases p with ⟨a, t, b, r, g⟩
  cases a <;> cases b <;> simp [performanceStart, checked_iff, and_comm]

theorem performance_none (p : Performance) :
    performanceStart.expected p = none ↔
      p.determinable = .undetermined ∨
      (p.determinable = .established ∧ checked p.termEnd = none) ∨
      (p.determinable = .negated ∧
        (p.refusedAtFirstDemand = .undetermined ∨
         (p.refusedAtFirstDemand = .established ∧ checked p.refusalDay = none) ∨
         (p.refusedAtFirstDemand = .negated ∧ checked p.graceEnd = none))) := by
  rcases p with ⟨a, t, b, r, g⟩
  cases a <;> cases b <;> simp [performanceStart]

/-- 期限依法可确定但缺失届满日，不会退而采用明确拒绝日或宽限期届满日。 -/
theorem no_fallback (r g : Ymd) :
    performanceStart.expected ⟨.established, none, .established, some r, some g⟩ = none := by
  rfl

/-! ## 第5条 撤销合同与撤销后的给付 -/

/-- 两个字段均为肯定式法律后果。第二项成立表示应排除已提出的抗辩。 -/
@[legal_model] structure AvoidanceEffects where
  extinctionPeriodApplies : FactStatus
  mustRejectLimitationDefence : FactStatus
  deriving DecidableEq


@[legal_model] def avoidance : LegalModel (FactStatus → FactStatus → AvoidanceEffects) :=
  ⟨{ source := { provision := ⟨.registered "civil_limitation_interp", "2020-12-23", .ordinary 5, "1"⟩
                 quotation := "享有撤销权的当事人一方请求撤销合同的，应适用民法典关于除斥期间的规定。对方当事人对撤销合同请求权提出诉讼时效抗辩的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "撤销权人请求撤销合同时适用除斥期间。对方提出诉讼时效抗辩时排除该抗辩。"
     scopeNote := "不处理除斥期间是否届满或合同是否已经撤销。"
     externalFacts := ["享有撤销权者请求撤销合同、对方针对该请求提出诉讼时效抗辩。"] },
   fun request defence => ⟨request, request.and defence⟩⟩

theorem avoidance_components (q b : FactStatus) :
    (avoidance.expected q b).extinctionPeriodApplies = q ∧
    ((avoidance.expected q b).mustRejectLimitationDefence = .established ↔ q = .established ∧ b = .established) ∧
    ((avoidance.expected q b).mustRejectLimitationDefence = .negated ↔ q = .negated ∨ b = .negated) := by
  cases q <;> cases b <;> decide

theorem raised_defence :
    (avoidance.expected .established .established).mustRejectLimitationDefence =
      .established := by decide

theorem no_defence :
    avoidance.expected .established .negated = ⟨.established, .negated⟩ := by decide

@[legal_model] def afterAvoidance : LegalModel (Option Ymd → Option Ymd) :=
  ⟨{ source := { provision := ⟨.registered "civil_limitation_interp", "2020-12-23", .ordinary 5, "2"⟩
                 quotation := "合同被撤销，返还财产、赔偿损失请求权的诉讼时效期间从合同被撤销之日起计算。" }
     methods := [.literal]
     conclusion := "合同被撤销后，返还财产和赔偿损失的请求权都以合同被撤销之日为起算事由日。"
     scopeNote := "仅输入合同实际被撤销的日期，不使用提出撤销请求之日。"
     externalFacts := ["合同已被撤销及其日期。"] },
   checked⟩

theorem after_avoidance_iff (event : Option Ymd) (d : Ymd) :
    afterAvoidance.expected event = some d ↔ event = some d ∧ d.valid = true :=
  checked_iff event d

theorem after_avoidance_none (event : Option Ymd) :
    afterAvoidance.expected event = none ↔
      event = none ∨ ∃ d, event = some d ∧ d.valid = false := checked_none event

/-! ## 第6、7条 两项事实俱备的日期 -/

/-- 两天先分别核验，只有两项事实均查明才比较其先后。 -/
@[legal_model] def bothDays (x y : Option Ymd) : Option Ymd :=
  match checked x, checked y with
  | some a, some b => Ymd.ofOrdinal? (max a.toOrdinal b.toOrdinal)
  | _, _ => none

/-- 同一认知事实的两种日期。查明首日所需的证据不完整时，不采用任一候选日。
完整时，某项为空表示已排除该项更早发生的可能。 -/
@[legal_model] structure Knowledge where
  actual : Option Ymd
  constructive : Option Ymd
  firstDaySettled : FactStatus

@[legal_model] def firstDay (k : Knowledge) : Option Ymd :=
  if k.firstDaySettled = .established then
    match k.actual, k.constructive with
    | some a, some b =>
      if a.valid && b.valid then some (if a.toOrdinal ≤ b.toOrdinal then a else b) else none
    | some a, none => checked (some a)
    | none, some b => checked (some b)
    | none, none => none
  else none

theorem first_unresolved (a c : Option Ymd) (s : FactStatus) (h : s ≠ .established) :
    firstDay ⟨a, c, s⟩ = none := by
  simp [firstDay, h]

theorem first_single (a : Ymd) :
    firstDay ⟨some a, none, .established⟩ = checked (some a) ∧
    firstDay ⟨none, some a, .established⟩ = checked (some a) ∧
    firstDay ⟨none, none, .established⟩ = none := by
  simp [firstDay]

theorem first_pair (a b : Ymd) :
    firstDay ⟨some a, some b, .established⟩ =
      if a.valid && b.valid then some (if a.toOrdinal ≤ b.toOrdinal then a else b) else none := by
  simp [firstDay]

@[legal_model] def enrichment : LegalModel (Knowledge → Knowledge → Option Ymd) :=
  ⟨{ source := { provision := ⟨.registered "civil_limitation_interp", "2020-12-23", .ordinary 6, "1"⟩
                 quotation := "返还不当得利请求权的诉讼时效期间，从当事人一方知道或者应当知道不当得利事实及对方当事人之日起计算。" }
     methods := [.literal]
     conclusion := "不当得利事实与对方当事人均须知道或应当知道，以两项认知俱备之日起算。"
     scopeNote := "只处理返还不当得利请求权。得利发生日不当然等于认知日。"
     externalFacts := ["对不当得利事实、对方当事人分别知道或应当知道的首日。"] },
   fun x y => bothDays (firstDay x) (firstDay y)⟩

@[legal_model] def manager : LegalModel (Option Ymd → Knowledge → Option Ymd) :=
  ⟨{ source := { provision := ⟨.registered "civil_limitation_interp", "2020-12-23", .ordinary 7, "1"⟩
                 quotation := "管理人因无因管理行为产生的给付必要管理费用、赔偿损失请求权的诉讼时效期间，从无因管理行为结束并且管理人知道或者应当知道本人之日起计算。" }
     methods := [.literal]
     conclusion := "无因管理结束且管理人知道或应知本人，两项俱备时管理人的必要管理费用和赔偿损失请求权开始计算时效。"
     scopeNote := "实际管理结束日是独立事实，不以管理人知道管理结束之日替代。"
     externalFacts := ["管理结束日、管理人知道或应当知道本人之日。"] },
   fun x y => bothDays x (firstDay y)⟩

@[legal_model] def principal : LegalModel (Knowledge → Knowledge → Option Ymd) :=
  ⟨{ source := { provision := ⟨.registered "civil_limitation_interp", "2020-12-23", .ordinary 7, "2"⟩
                 quotation := "本人因不当无因管理行为产生的赔偿损失请求权的诉讼时效期间，从其知道或者应当知道管理人及损害事实之日起计算。" }
     methods := [.literal]
     conclusion := "本人因不当无因管理请求赔偿，起点取其知道或应当知道管理人及损害事实之日。"
     scopeNote := "本款不另附管理行为已经结束的条件。"
     externalFacts := ["本人知道或应当知道管理人、损害事实的首日。"] },
   fun x y => bothDays (firstDay x) (firstDay y)⟩

theorem joint_none (x y : Option Ymd) :
    bothDays x y = none ↔ checked x = none ∨ checked y = none := by
  cases hx : checked x with
  | none => simp [bothDays, hx]
  | some a =>
    cases hy : checked y with
    | none => simp [bothDays, hx, hy]
    | some b =>
      have ha := (checked_iff _ _).mp hx
      obtain ⟨d, hd⟩ := ofOrdinal?_pos_exists
        (Nat.le_trans (toOrdinal_pos ha.2) (Nat.le_max_left a.toOrdinal b.toOrdinal))
      simp [bothDays, hx, hy, hd]

theorem joint_exact (a b : Ymd) (ha : a.valid = true) (hb : b.valid = true) :
    (bothDays (some a) (some b)).map Ymd.toOrdinal = some (max a.toOrdinal b.toOrdinal) := by
  obtain ⟨d, hd⟩ := ofOrdinal?_pos_exists
    (Nat.le_trans (toOrdinal_pos ha) (Nat.le_max_left a.toOrdinal b.toOrdinal))
  simp [bothDays, checked, ha, hb, hd, (toOrdinal_ofOrdinal?_eq hd).1]

/-- 输出为较晚的有效原日期，包括两项事实同日俱备的情形。 -/
theorem joint_later (a b : Ymd) (ha : a.valid = true) (hb : b.valid = true) :
    bothDays (some a) (some b) = some (if a.toOrdinal ≤ b.toOrdinal then b else a) := by
  by_cases h : a.toOrdinal ≤ b.toOrdinal
  · simp [bothDays, checked, ha, hb, h, Nat.max_eq_right h, ofOrdinal?_toOrdinal_eq_some hb]
  · simp [bothDays, checked, ha, hb, h, Nat.max_eq_left (Nat.le_of_not_ge h),
      ofOrdinal?_toOrdinal_eq_some ha]

/-- 三种请求共用同一日期运算，法律事实及其认知主体仍按条款分别认定。 -/
theorem joint_models (x y : Knowledge) (ended : Option Ymd) :
    enrichment.expected x y = bothDays (firstDay x) (firstDay y) ∧
    manager.expected ended y = bothDays ended (firstDay y) ∧
    principal.expected x y = bothDays (firstDay x) (firstDay y) := by
  exact ⟨rfl, rfl, rfl⟩

/-- 实际知悉日已知，是否有更早的应知日仍待核。 -/
theorem actual_alone_insufficient (a : Ymd) (other : Knowledge) (ended : Option Ymd) :
    let k : Knowledge := ⟨some a, none, .undetermined⟩
    enrichment.expected k other = none ∧ principal.expected other k = none ∧
      manager.expected ended k = none := by
  simp [enrichment, principal, manager, joint_none, firstDay, checked]

/-- 管理结束日晚于本人知悉两项事实之日，双方的起点不同。 -/
theorem different_starts :
    let x : Knowledge := ⟨some ⟨2024, 2, 28⟩, none, .established⟩
    let y : Knowledge := ⟨some ⟨2024, 3, 1⟩, some ⟨2024, 2, 29⟩, .established⟩
    manager.expected (some ⟨2024, 3, 1⟩) x = some ⟨2024, 3, 1⟩ ∧
    principal.expected x y = some ⟨2024, 2, 29⟩ ∧
    enrichment.expected ⟨some ⟨2023, 2, 29⟩, none, .established⟩ x = none := by
  decide

theorem provision_locations :
    [performanceStart.provision, avoidance.provision, afterAvoidance.provision,
      enrichment.provision, manager.provision, principal.provision].map
      (fun p => (p.article, p.paragraph)) =
    [(.ordinary 4, "1"), (.ordinary 5, "1"), (.ordinary 5, "2"),
     (.ordinary 6, "1"), (.ordinary 7, "1"), (.ordinary 7, "2")] := by decide

end CnLaw.Semantics.LimitationAccrual
