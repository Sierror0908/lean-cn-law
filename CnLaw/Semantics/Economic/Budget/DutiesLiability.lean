import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国预算法》监督履职与违法责任
2018-12-29 第二次修正并施行。第89至91条核监督或保护义务的履行，
第92至95条各取两类事由核本条责任条件，第96条分事项核转致及刑事追责。
https://sjt.ln.gov.cn/sjt/sjzc/flfg/2026092410042787974/index.shtml

每次针对同一事项。事实相互矛盾时相关认定待核。主体不符或未核时不作实体判断。
责任条件成立只表示本条有相应依据，适用前还要逐项核第96条。
-/

namespace CnLaw.Semantics.Budget.DutiesLiability
open CnLaw CnLaw.Organization

/-- 主体范围按各条分别核定，不能从范围外推得免责。 -/
@[legal_model] def withinScope (actor result : FactStatus) : FactStatus :=
  if actor = .established then result else .undetermined

/-- 第89条第1款分别查执行和决算两方面的覆盖。 -/
@[legal_model] def auditCoverage : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 89 "1"
       "县级以上政府审计部门依法对预算执行、决算实行审计监督。"
     methods := [.literal]
     conclusion := "县级在内。两方面均依法监督才算覆盖齐全。"
     scopeNote := "就两项均应接受监督的预算周期核查，不判断报告公开。"
     externalFacts := ["是否县级以上政府审计部门，两方面是否分别依法实行审计监督。"] },
   fun actor execution accounts => withinScope actor (execution.and accounts)⟩

theorem budget_audit_both (a e d : FactStatus) :
    (auditCoverage.expected a e d = .established ↔
      a = .established ∧ e = .established ∧ d = .established) ∧
    (auditCoverage.expected a e d = .negated ↔
      a = .established ∧ (e = .negated ∨ d = .negated)) := by
  cases a <;> cases e <;> cases d <;> decide

/-- 否认前提事件却称已就该事件履行，相关记录须复核。 -/
@[legal_model] def omission (event performed : FactStatus) : FactStatus :=
  if event = .negated ∧ performed = .established then .undetermined
  else event.and performed.not

/-- 第90条。分别查监督检查、及时反映以及有违反预算行为却未依法纠正。 -/
@[legal_model] def departmentReview :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 90 "1"
       "政府各部门负责监督检查所属各单位的预算执行，及时向本级政府财政部门反映本部门预算执行情况，依法纠正违反预算的行为。"
     methods := [.literal]
     conclusion := "前两项履行不以查出违规为前提。纠正遗漏须有违规且未依法纠正。"
     scopeNote := "只核本部门和所属单位，不自行确定及时的天数。"
     externalFacts := ["政府部门身份，是否检查所属各单位，是否及时向本级政府财政部门反映本部门执行情况，违规及依法纠正情况。"] },
   fun actor inspected reported breach corrected =>
     (withinScope actor inspected, withinScope actor reported,
      withinScope actor (omission breach corrected))⟩

theorem budget_duties_scope (a r : FactStatus) :
    withinScope a r = (if a = .established then r else .undetermined) := by
  cases a <;> rfl

theorem budget_duties_omission (e p : FactStatus) :
    omission e p =
      (if e = .negated ∧ p = .established then .undetermined
       else if e = .negated ∨ p = .established then .negated
       else if e = .established ∧ p = .negated then .established else .undetermined) := by
  cases e <;> cases p <;> rfl

theorem budget_department_duties (a i r b c : FactStatus) :
    departmentReview.expected a i r b c =
      (if a = .established then (i, r, omission b c)
       else (.undetermined, .undetermined, .undetermined)) := by
  cases a <;> rfl

/-- 第91条第2款。处理和保密分别查有无遗漏。 -/
@[legal_model] def complaint :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 91 "2"
       "接受检举、控告的国家机关应当依法进行处理，并为检举人、控告人保密。"
     methods := [.literal]
     conclusion := "接受后两项义务并存，履行一项不能抵销另一项。"
     scopeNote := "只核国家机关对本条检举或控告的义务遗漏，不以查实违法为前提。"
     externalFacts := ["国家机关身份，是否接受，是否依法处理，是否就已接受事项为检举人或控告人保密。"] },
   fun actor received handled secret =>
     (withinScope actor (omission received handled), withinScope actor (omission received secret))⟩

theorem budget_complaint_omissions (a r h s : FactStatus) :
    complaint.expected a r h s =
      (if a = .established then (omission r h, omission r s)
       else (.undetermined, .undetermined)) := by
  cases a <;> rfl

/-! 以下每次核一个条文的一组事由。第一分量是责令改正依据，第二分量是
对指定人员追责的依据。direct 表示属于负有直接责任的主管人员或其他直接责任人员。 -/

@[legal_model] def responsibility (actor first second direct : FactStatus) :
    FactStatus × FactStatus :=
  let ground := first.or second
  (withinScope actor ground, withinScope actor (ground.and direct))

/-- 第二事由的限定事实指已发生的具体行为。否认该行为又肯定其限定事实，
两项输出均暂缓。独立的条文条件仍可由 responsibility 核对。 -/
@[legal_model] def assess (a x y z d : FactStatus) : FactStatus × FactStatus :=
  if y = .negated ∧ z = .established then (.undetermined, .undetermined)
  else responsibility a x (y.and z) d

theorem budget_responsibility_cases (a x y d : FactStatus) :
    responsibility a x y d =
      (if a ≠ .established then (.undetermined, .undetermined)
       else if x = .established ∨ y = .established then (.established, d)
       else if x = .negated ∧ y = .negated then (.negated, .negated)
       else (.undetermined, if d = .negated then .negated else .undetermined)) := by
  cases a <;> cases x <;> cases y <;> cases d <;> rfl

@[legal_model] def adjustmentAccount :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 92 "1"
       "各级政府及有关部门有下列行为之一的，责令改正，对负有直接责任的主管人员和其他直接责任人员追究行政责任："
     supporting := [
       ⟨.inEdition ⟨"cn_05_019", "2018-12-29"⟩ 92 "1.2" "（二）违反本法规定，进行预算调整的；", .relatedProvision, "违法调整。"⟩,
       ⟨.inEdition ⟨"cn_05_019", "2018-12-29"⟩ 92 "1.6" "（六）违反本法规定开设财政专户的。", .relatedProvision, "违法开设财政专户。"⟩]
     methods := [.literal]
     conclusion := "调整或开设财政专户违反本法，任一成立即有责令改正依据。对直接责任人员追究行政责任。"
     scopeNote := "仅核这两类事由。未命中不排除其他事由，不选择具体处分。"
     externalFacts := ["主体是否属于各级政府及有关部门，违法调整，开设财政专户，该开户是否违反本法，指定人员是否负直接责任。"] },
   fun a first accountOpened contrary direct =>
     assess a first accountOpened contrary direct⟩

@[legal_model] def diversion :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 93 "1"
       "各级政府及有关部门、单位有下列行为之一的，责令改正，对负有直接责任的主管人员和其他直接责任人员依法给予降级、撤职、开除的处分："
     supporting := [
       ⟨.inEdition ⟨"cn_05_019", "2018-12-29"⟩ 93 "1.4" "（四）违反本法规定，改变预算支出用途的；", .relatedProvision, "违法改变预算支出用途。"⟩,
       ⟨.inEdition ⟨"cn_05_019", "2018-12-29"⟩ 93 "1.5" "（五）擅自改变上级政府专项转移支付资金用途的；", .relatedProvision, "擅改上级政府专项转移支付资金用途。"⟩]
     methods := [.literal]
     conclusion := "违法改变预算支出用途或擅改上级专项转移支付用途，任一成立即有责令改正依据。对直接责任人员依法给予降级、撤职、开除范围内的处分。"
     scopeNote := "仅核这两类事由。未命中不排除其他事由，不选择具体处分。"
     externalFacts := ["主体是否属于各级政府及有关部门、单位，违法改变预算支出用途，改变上级政府专项转移支付资金用途，该改变是否擅自作出，指定人员是否负直接责任。"] },
   fun a first changed unauthorized direct =>
     assess a first changed unauthorized direct⟩

@[legal_model] def debt :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 94 "1"
       "各级政府、各部门、各单位违反本法规定举借债务或者为他人债务提供担保，或者挪用重点支出资金，或者在预算之外及超预算标准建设楼堂馆所的，责令改正，对负有直接责任的主管人员和其他直接责任人员给予撤职、开除的处分。"
     methods := [.literal]
     conclusion := "违反本法举债或为他人债务提供违法担保，任一成立即有责令改正依据。对直接责任人员给予撤职、开除范围内的处分。"
     scopeNote := "本模型将违反本法规定同时用于举债与担保，该修饰范围待法学复核。其他事由另核。"
     externalFacts := ["主体是否属于各级政府、各部门、各单位，违反本法举债，为他人债务提供担保，该担保是否违反本法，指定人员是否负直接责任。"] },
   fun a first guaranteed contrary direct =>
     assess a first guaranteed contrary direct⟩

@[legal_model] def revenueFraud :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 95 "1"
       "各级政府有关部门、单位及其工作人员有下列行为之一的，责令改正，追回骗取、使用的资金，有违法所得的没收违法所得，对单位给予警告或者通报批评；对负有直接责任的主管人员和其他直接责任人员依法给予处分："
     supporting := [
       ⟨.inEdition ⟨"cn_05_019", "2018-12-29"⟩ 95 "1.1" "（一）违反法律、法规的规定，改变预算收入上缴方式的；", .relatedProvision, "违反法律、法规改变预算收入上缴方式。"⟩,
       ⟨.inEdition ⟨"cn_05_019", "2018-12-29"⟩ 95 "1.2" "（二）以虚报、冒领等手段骗取预算资金的；", .relatedProvision, "以虚报、冒领等手段骗取预算资金。"⟩]
     methods := [.literal]
     conclusion := "违法改变上缴方式或骗取预算资金，任一成立即有责令改正依据。对直接责任人员依法给予处分。"
     scopeNote := "仅核这两类事由。未命中不排除其他事由，不选择具体处分。"
     externalFacts := ["主体是否属于各级政府有关部门、单位及其工作人员，违反法律、法规改变预算收入上缴方式，使用虚报、冒领等欺骗手段，是否由该手段取得预算资金，指定人员是否负直接责任。"] },
   fun a first deception obtained direct =>
     assess a first deception obtained direct⟩

/-- 四条的主体、事由分别代入。第二事由必须兼具行为和限定条件。
第一事由已经成立时，第二事由未核不妨碍责令改正。 -/
theorem budget_ground_composition (a x y z d : FactStatus) :
    let second : FactStatus :=
      if y = .negated ∨ z = .negated then .negated
      else if y = .established ∧ z = .established then .established else .undetermined
    let result := if y = .negated ∧ z = .established then (.undetermined, .undetermined)
                  else responsibility a x second d
    assess a x y z d = result ∧
    adjustmentAccount.expected a x y z d = result ∧
    diversion.expected a x y z d = result ∧
    debt.expected a x y z d = result ∧
    revenueFraud.expected a x y z d = result := by
  cases y <;> cases z <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem budget_adjustment_account (x d : FactStatus) :
    adjustmentAccount.expected .established x .established .negated d = (x, x.and d) ∧
    adjustmentAccount.expected .established x .established .established d = (.established, d) := by
  cases x <;> cases d <;> decide

/-- 第93、94条明列的处分种类，供核对候选处分是否列入。 -/
@[legal_model, legal_non_action] inductive Sanction where
  | demotion -- 降级
  | removal -- 撤职
  | dismissal -- 开除
  deriving DecidableEq

@[legal_model] def diversionRange : LegalModel (List Sanction) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 93 "1" "降级、撤职、开除"
     methods := [.literal]
     conclusion := "本条列出三种处分，降级在内。"
     scopeNote := "仅列举处分种类，不推断裁量结果。" },
   [.demotion, .removal, .dismissal]⟩

@[legal_model] def diversionTerms : LegalModel.EnumerationMapping diversionRange :=
  { entries := [("降级", [.demotion]), ("撤职", [.removal]), ("开除", [.dismissal])] }

@[legal_model] def debtRange : LegalModel (List Sanction) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 94 "1" "撤职、开除"
     methods := [.literal]
     conclusion := "本条明列撤职和开除。"
     scopeNote := "不据此排除其他法律的规定。" },
   [.removal, .dismissal]⟩

@[legal_model] def debtTerms : LegalModel.EnumerationMapping debtRange :=
  { entries := [("撤职", [.removal]), ("开除", [.dismissal])] }

/-- 核对拟议处分。个人责任条件未核时先保留未决。 -/
@[legal_model] def diversionCandidate :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Sanction → FactStatus) :=
  ⟨{ source := diversion.reading.source
     supporting := diversion.reading.supporting
     methods := [.literal]
     conclusion := "个人追责条件确定成立且处分在本条范围内，才列作候选。"
     scopeNote := "限第4、5项，未列作候选不表示免责。" },
   fun a x y z d s =>
     let personal := (diversion.expected a x y z d).2
     if personal = .undetermined then .undetermined
     else personal.and (.ofBool (decide (s ∈ diversionRange.expected)))⟩

@[legal_model] def debtCandidate :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Sanction → FactStatus) :=
  ⟨{ source := debt.reading.source
     methods := [.literal]
     conclusion := "个人追责条件确定成立且处分在本条范围内，才列作候选。"
     scopeNote := "限违法举债、违规担保，不判断具体选择。" },
   fun a x y z d s =>
     let personal := (debt.expected a x y z d).2
     if personal = .undetermined then .undetermined
     else personal.and (.ofBool (decide (s ∈ debtRange.expected)))⟩

theorem budget_diversion_grounds (a x y z d : FactStatus) (s : Sanction) :
    diversionCandidate.expected a x y z d s = (diversion.expected a x y z d).2 := by
  change (if (diversion.expected a x y z d).2 = .undetermined then _ else
    (diversion.expected a x y z d).2.and (.ofBool (decide (s ∈ diversionRange.expected)))) = _
  cases (diversion.expected a x y z d).2 <;> cases s <;> rfl

theorem budget_debt_guarantee (a x y z d : FactStatus) (s : Sanction) :
    debtCandidate.expected a x y z d s =
      (if (debt.expected a x y z d).2 = .undetermined then .undetermined
       else if s = .demotion then .negated else (debt.expected a x y z d).2) := by
  change (if (debt.expected a x y z d).2 = .undetermined then _ else
    (debt.expected a x y z d).2.and (.ofBool (decide (s ∈ debtRange.expected)))) = _
  cases (debt.expected a x y z d).2 <;> cases s <;> rfl

/-- 两种违法事实分别成立、直接责任均查实时，降级的列举范围不同。 -/
theorem budget_demotion_difference (x : FactStatus) :
    diversionCandidate.expected .established x .established .established .established .demotion =
      .established ∧
    debtCandidate.expected .established x .established .established .established .demotion =
      .negated := by
  cases x <;> decide

/-- 第95条没收违法所得另有条件，不要求先确定个人直接责任。 -/
@[legal_model] def confiscation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := revenueFraud.reading.source
     supporting := revenueFraud.reading.supporting
     methods := [.literal]
     conclusion := "本条所选事由成立且有违法所得，才确认没收违法所得的依据。"
     scopeNote := "仅第1、2项。追回资金另论，不将骗取的资金自动认作违法所得。"
     externalFacts := ["是否有违法所得。"] },
   fun a x y z gains =>
     if y = .negated ∧ z = .established then .undetermined
     else withinScope a ((x.or (y.and z)).and gains)⟩

theorem budget_remittance_fraud (a x y z g : FactStatus) :
    confiscation.expected a x y z g =
      (if a ≠ .established ∨ (y = .negated ∧ z = .established) then .undetermined
       else if g = .negated ∨ (x = .negated ∧ (y = .negated ∨ z = .negated)) then .negated
       else if g = .established ∧ (x = .established ∨ (y = .established ∧ z = .established))
         then .established else .undetermined) := by
  cases a <;> cases x <;> cases y <;> cases z <;> cases g <;> rfl

theorem budget_gains_independent (d g : FactStatus) :
    revenueFraud.expected .established .negated .established .established d = (.established, d) ∧
    confiscation.expected .established .negated .established .established g = g := by
  cases d <;> cases g <;> decide

@[legal_model] def listedArticles : LegalModel (List ArticleId) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 96 "1"
       "第九十二条、第九十三条、第九十四条、第九十五条"
     methods := [.literal]
     conclusion := "第1款明列四条，以本法条号定位。"
     scopeNote := "只限定本款转致，不限制第2款。" },
   [92, 93, 94, 95]⟩

@[legal_model] def articleTerms : LegalModel.EnumerationMapping listedArticles :=
  { entries := [("第九十二条", [92]), ("第九十三条", [93]),
                ("第九十四条", [94]), ("第九十五条", [95])] }

/-- 每次核同一违法行为的一项处理或处罚。输入为相应条文下该项依据的判定，
以及其他法律是否对同一事项另有规定。输出转依他法、本法依据未被本款转走。 -/
@[legal_model] def referral : LegalModel (ArticleId → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 96 "1"
       "本法第九十二条、第九十三条、第九十四条、第九十五条所列违法行为，其他法律对其处理、处罚另有规定的，依照其规定。"
     methods := [.literal, .systematic]
     conclusion := "本模型逐项核对他法规定，转致范围待法学复核。"
     scopeNote := "仅对第92至95条所列行为的本条候选事项分流。依据未定时不判断去向。"
     externalFacts := ["本条该项依据，其他法律是否对同一事项另有规定。"] },
   fun article basis special =>
     if article ∉ listedArticles.expected then (.undetermined, .undetermined) else
     if basis = .undetermined then (.undetermined, .undetermined)
     else (basis.and special, basis.and special.not)⟩

theorem budget_referral_routes (k : ArticleId) (b s : FactStatus) :
    referral.expected k b s =
      (if k = 92 ∨ k = 93 ∨ k = 94 ∨ k = 95 then
         if b = .negated then (.negated, .negated)
         else if b = .undetermined ∨ s = .undetermined then (.undetermined, .undetermined)
         else if s = .established then (.established, .negated) else (.negated, .established)
       else (.undetermined, .undetermined)) := by
  simp only [referral, listedArticles, List.mem_cons, List.not_mem_nil, or_false]
  by_cases h : k = 92 ∨ k = 93 ∨ k = 94 ∨ k = 95
  · simp only [h, not_true_eq_false, ite_false, ite_true]
    cases b <;> cases s <;> rfl
  · simp [h]

/-- 对同一骗取预算资金行为，没收另有规定与责令改正另有规定分别查。 -/
theorem budget_referral_by_measure (d g s : FactStatus) :
    referral.expected 95 (revenueFraud.expected .established .negated .established .established d).1
      .negated = (.negated, .established) ∧
    referral.expected 95 (confiscation.expected .established .negated .established .established g) s =
      (if g = .negated then (.negated, .negated)
       else if g = .undetermined then (.undetermined, .undetermined) else (s, s.not)) := by
  cases g <;> cases s <;> exact ⟨rfl, rfl⟩

@[legal_model] def criminal : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 96 "2"
       "违反本法规定，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法和构成犯罪共同触发本款，不限于前款四条。"
     scopeNote := "仅判本款追责条件，不自行认定犯罪或刑罚。"
     externalFacts := ["同一行为是否违反本法，是否构成犯罪。"] },
   fun breach crime => breach.and crime⟩

theorem budget_crime_conditions (b c : FactStatus) :
    (criminal.expected b c = .established ↔ b = .established ∧ c = .established) ∧
    (criminal.expected b c = .negated ↔ b = .negated ∨ c = .negated) := by
  cases b <;> cases c <;> decide

-- 执行审计已完成时，漏审决算与尚未核实决算审计的结果不同。
example :
    auditCoverage.expected .established .established .negated = .negated ∧
    auditCoverage.expected .established .established .undetermined = .undetermined := by decide

example :
    departmentReview.expected .established .established .negated .established .undetermined =
      (.established, .negated, .undetermined) ∧
    complaint.expected .established .established .established .negated =
      (.negated, .established) := by decide

example :
    debtCandidate.expected .undetermined .established .negated .negated .established .demotion =
      .undetermined ∧
    referral.expected 95 .negated .undetermined = (.negated, .negated) ∧
    referral.expected 91 .negated .undetermined = (.undetermined, .undetermined) := by decide

-- 固定主引及所有辅助引文的位置，含共享引文。每组以主引开头。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map (fun s =>
        (s.provision.article, s.provision.paragraph))
    [positions auditCoverage.reading, positions departmentReview.reading, positions complaint.reading,
     positions adjustmentAccount.reading, positions diversion.reading, positions diversionRange.reading,
     positions diversionCandidate.reading, positions debt.reading, positions debtRange.reading,
     positions debtCandidate.reading, positions revenueFraud.reading, positions confiscation.reading,
     positions listedArticles.reading, positions referral.reading, positions criminal.reading] =
    [[(89, "1")], [(90, "1")], [(91, "2")],
     [(92, "1"), (92, "1.2"), (92, "1.6")],
     [(93, "1"), (93, "1.4"), (93, "1.5")], [(93, "1")],
     [(93, "1"), (93, "1.4"), (93, "1.5")],
     [(94, "1")], [(94, "1")], [(94, "1")],
     [(95, "1"), (95, "1.1"), (95, "1.2")], [(95, "1"), (95, "1.1"), (95, "1.2")],
     [(96, "1")], [(96, "1")], [(96, "2")]] := by rfl

end CnLaw.Semantics.Budget.DutiesLiability
