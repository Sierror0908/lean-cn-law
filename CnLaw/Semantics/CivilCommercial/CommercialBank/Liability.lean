import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国商业银行法》骗贷与工作人员责任
2015年修正，2015-10-01施行。第82至87条，第83条仅查第82条转入的情形。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_35aff5bda2374572b8eb87cafcd1541a.html

每次查同一主体、同一行为。外部核定构罪与因果关系，不推导罪名。
主体未确认或不符，或构罪肯定与所查行为明确否定相冲突时，责任输出待核。
否定仅限本条本路径。行为事实可独立核对，不由责任结论倒推。
-/

namespace CnLaw.Semantics.CommercialBank.Liability
open CnLaw CnLaw.Organization

/-- 仅在主体已确认时使用行为事实。 -/
@[legal_model] def inScope (actor conduct : FactStatus) : FactStatus :=
  if actor = .established then conduct else .undetermined

/-- 构罪指该项行为构罪。两项证据冲突时不作责任分流。 -/
@[legal_model] def checked (actor conduct crime : FactStatus) : FactStatus :=
  if actor = .established then
    if conduct = .negated ∧ crime = .established then .undetermined else conduct
  else .undetermined

/-- 首项为追究刑责，次项为以不构罪为条件的后果。 -/
@[legal_model] def forkLiability (actor conduct crime : FactStatus) : FactStatus × FactStatus :=
  if actor = .established then
    let base := conduct
    if conduct = .negated ∧ crime = .established then (.undetermined, .undetermined)
    else (base.and crime, base.and crime.not)
  else (.undetermined, .undetermined)

@[legal_model] def loanFraud :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_008", "2015-10-01"⟩ 82 "1"
        "借款人采取欺诈手段骗取贷款，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "欺诈手段与据此取得贷款须兼具。首项核追究刑责，次项仅记录借款人骗贷行为。"
     scopeNote := "不将行为成立等同于构罪。"
     externalFacts := ["借款人身份、欺诈手段（含与获贷的关联）、取得贷款及构罪。"] },
   fun borrower deceit obtained crime =>
     let act := deceit.and obtained
     ((forkLiability borrower act crime).1, inScope borrower act)⟩

theorem bank_fraud_conduct (b d o c : FactStatus) :
    (loanFraud.expected b d o c).2 =
      (if b = .established then d.and o else .undetermined) := by rfl

theorem bank_fraud_prosecution (b d o c : FactStatus) :
    (loanFraud.expected b d o c).1 = .established ↔
      b = .established ∧ d = .established ∧ o = .established ∧ c = .established := by
  cases b <;> cases d <;> cases o <;> cases c <;> decide

@[legal_model] def fraudSanction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat → FactStatus × Option (Nat × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_03_008", "2015-10-01"⟩ 83 "1"
        "有本法第八十一条、第八十二条规定的行为，尚不构成犯罪的，由国务院银行业监督管理机构没收违法所得，违法所得五十万元以上的，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足五十万元的，处五十万元以上二百万元以下罚款。"
     methods := [.literal]
     supporting := [⟨loanFraud.reading.source, .relatedProvision, "转引行为，不承接构罪条件。"⟩]
     conclusion := "首项核监管机构没收违法所得及罚款的适用条件，次项给出罚款上下限（分）。以上、以下含本数，不足不含。"
     scopeNote := "仅核骗贷。零为无所得，没收无标的。缺金额仍可判断适用条件，未确认适用不出金额。"
     externalFacts := ["同一借款人骗贷及构罪事实，违法所得金额（分）。"] },
   fun borrower deceit obtained crime =>
     fun gain =>
       let act := (loanFraud.expected borrower deceit obtained crime).2
       let applies := (forkLiability borrower act crime).2
       (applies, if applies = .established then
          gain.map fun g => if g < 50_000_000 then (50_000_000, 200_000_000) else (g, 5 * g)
        else none)⟩

theorem bank_fraud_admin (b d o c : FactStatus) (g : Option Nat) :
    (fraudSanction.expected b d o c g).1 = .established ↔
      b = .established ∧ d = .established ∧ o = .established ∧ c = .negated := by
  change (fraudSanction.expected b d o c none).1 = .established ↔ _
  cases b <;> cases d <;> cases o <;> cases c <;> decide

/-- 同一笔骗贷的两条路径。尚未查明行为时，构罪结论至多能排除相反路径。 -/
theorem bank_fraud_joint (b d o c : FactStatus) (g : Option Nat) :
    ((loanFraud.expected b d o c).1, (fraudSanction.expected b d o c g).1) =
      (if b ≠ .established ∨ ((d = .negated ∨ o = .negated) ∧ c = .established) then
         (.undetermined, .undetermined)
       else if d = .negated ∨ o = .negated then (.negated, .negated)
       else if d = .established ∧ o = .established then (c, c.not)
       else if c = .established then (.undetermined, .negated)
       else if c = .negated then (.negated, .undetermined)
       else (.undetermined, .undetermined)) := by
  change ((loanFraud.expected b d o c).1, (fraudSanction.expected b d o c none).1) = _
  cases b <;> cases d <;> cases o <;> cases c <;> decide

theorem bank_fraud_no_range (b d o c : FactStatus) (g : Option Nat) :
    (fraudSanction.expected b d o c g).2 = none ↔
      g = none ∨ b ≠ .established ∨ d ≠ .established ∨ o ≠ .established ∨ c ≠ .negated := by
  have h := bank_fraud_admin b d o c g
  simp only [fraudSanction] at h ⊢
  split <;> cases g <;> simp_all <;> grind

/-- 所有已核金额，含零、门槛前后各一分和门槛本身。 -/
theorem bank_fraud_fine (g : Nat) :
    fraudSanction.expected .established .established .established .negated (some g) =
      (.established, some (if 49_999_999 < g then (g, g * 5) else (50_000_000, 200_000_000))) := by
  change (_, some (if g < 50_000_000 then _ else (g, 5 * g))) = _
  rw [Nat.mul_comm 5]
  split <;> split <;> first | rfl | omega

theorem bank_fraud_pending (g : Option Nat) :
    fraudSanction.expected .established .established .established .undetermined g =
      (.undetermined, none) := by rfl

@[legal_model] def benefits :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_008", "2015-10-01"⟩ 84 "1"
        "商业银行工作人员利用职务上的便利，索取、收受贿赂或者违反国家规定收受各种名义的回扣、手续费，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，应当给予纪律处分。"
     methods := [.literal]
     conclusion := "利用职务便利并索取或收受贿赂，或利用该便利违规收受回扣、手续费。依次核主体行为、刑责、纪律处分。"
     scopeNote := "违规收取一项须按国家规定核实，不能以普通收费替代。"
     externalFacts := ["工作人员身份、职务便利、索贿或受贿、违反国家规定收受回扣或手续费、构罪。"] },
   fun staff office bribe illicitFees crime =>
     let act := office.and (bribe.or illicitFees)
     (inScope staff act, forkLiability staff act crime)⟩

theorem bank_benefit_basis (s v b f c : FactStatus) :
    (benefits.expected s v b f c).1 = .established ↔
      s = .established ∧ v = .established ∧ (b = .established ∨ f = .established) := by
  change (benefits.expected s v b f .undetermined).1 = .established ↔ _
  cases s <;> cases v <;> cases b <;> cases f <;> decide

theorem bank_benefit_routes (c : FactStatus) (b f : FactStatus)
    (h : b = .established ∨ f = .established) :
    (benefits.expected .established .established b f c).2 = (c, c.not) := by
  cases b <;> cases f <;> cases c <;> first | rfl | contradiction | simp_all

@[legal_model] def benefitLoss :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_008", "2015-10-01"⟩ 84 "2"
        "有前款行为，发放贷款或者提供担保造成损失的，应当承担全部或者部分赔偿责任。"
     methods := [.literal]
     supporting := [⟨benefits.reading.source, .relatedProvision, "只承接行为。"⟩]
     conclusion := "前款行为与放贷或担保所致损失共同触发全部或部分赔偿。"
     scopeNote := "只取前款行为分量，不要求已认定犯罪，不分配赔偿份额。"
     externalFacts := ["前款主体及行为，以及同一事件中贷款、担保各自造成的损失。"] },
   fun staff office bribe illicitFees loanLoss guaranteeLoss =>
     let act := (benefits.expected staff office bribe illicitFees .undetermined).1
     inScope staff (act.and (loanLoss.or guaranteeLoss))⟩

theorem bank_benefit_damage (v b f l g : FactStatus) :
    benefitLoss.expected .established v b f l g = .established ↔
      v = .established ∧ (b = .established ∨ f = .established) ∧
        (l = .established ∨ g = .established) := by
  change ((v.and (b.or f)).and (l.or g)) = .established ↔ _
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff, and_assoc]
  have hor (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp only [hor]

@[legal_model] def funds :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_008", "2015-10-01"⟩ 85 "1"
        "商业银行工作人员利用职务上的便利，贪污、挪用、侵占本行或者客户资金，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，应当给予纪律处分。"
     methods := [.literal]
     conclusion := "同时核职务便利、资金行为及资金归属，再按构罪与否分流刑责和处分。"
     scopeNote := "只查该行为的两种明示后果。"
     externalFacts := ["工作人员、职务便利、贪污或挪用或侵占、资金属本行或客户、构罪。"] },
   fun staff office diversion covered crime =>
     forkLiability staff (office.and (diversion.and covered)) crime⟩

theorem bank_funds_discipline (v a t c : FactStatus) :
    (funds.expected .established v a t c).2 = .established ↔
      v = .established ∧ a = .established ∧ t = .established ∧ c = .negated := by
  cases v <;> cases a <;> cases t <;> cases c <;> decide

theorem bank_funds_conflict (c : FactStatus) :
    funds.expected .established .negated .established .established c =
      (if c = .established then (.undetermined, .undetermined) else (.negated, .negated)) := by
  cases c <;> rfl

/-- 处分不以未构罪为条件时，依次输出刑责与处分。 -/
@[legal_model] def cumulative (staff act crime : FactStatus) : FactStatus × FactStatus :=
  ((forkLiability staff act crime).1, checked staff act crime)

@[legal_model] def neglect :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_008", "2015-10-01"⟩ 86 "1"
        "商业银行工作人员违反本法规定玩忽职守造成损失的，应当给予纪律处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法玩忽职守造成损失即应处分，追究刑责另须构罪。"
     scopeNote := "仅核本款，损失须由该行为造成。"
     externalFacts := ["工作人员、违反本法、玩忽职守、所致损失及构罪。"] },
   fun staff breach neglectOfDuty loss crime =>
     cumulative staff (breach.and (neglectOfDuty.and loss)) crime⟩

theorem bank_neglect_discipline (b n l c : FactStatus) :
    (neglect.expected .established b n l c).2 = .established ↔
      b = .established ∧ n = .established ∧ l = .established := by
  cases b <;> cases n <;> cases l <;> cases c <;> decide

@[legal_model] def favorLoss :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_008", "2015-10-01"⟩ 86 "2"
        "违反规定徇私向亲属、朋友发放贷款或者提供担保造成损失的，应当承担全部或者部分赔偿责任。"
     methods := [.literal]
     supporting := [⟨neglect.reading.source, .relatedProvision, "本条首款指明工作人员主体。"⟩]
     conclusion := "承接本条工作人员主体，违规徇私向亲属或朋友放贷或担保造成损失触发全部或部分赔偿。"
     scopeNote := "不以第一款玩忽职守为要件，不定份额。"
     externalFacts := ["工作人员、违规、徇私、对象系亲属或朋友、该笔贷款或担保所致损失。"] },
   fun staff breach favor related loanLoss guaranteeLoss =>
     inScope staff (breach.and (favor.and (related.and (loanLoss.or guaranteeLoss))))⟩

theorem bank_favor_damage (b f r l g : FactStatus) :
    favorLoss.expected .established b f r l g = .established ↔
      b = .established ∧ f = .established ∧ r = .established ∧
        (l = .established ∨ g = .established) := by
  change b.and (f.and (r.and (l.or g))) = .established ↔ _
  simp only [FactStatus.and_eq_established_iff]
  have hor (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp only [hor]

@[legal_model] def disclosure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_008", "2015-10-01"⟩ 87 "1"
        "商业银行工作人员泄露在任职期间知悉的国家秘密、商业秘密的，应当给予纪律处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "泄露任职期间知悉的国家秘密或商业秘密即应处分，追究刑责另须构罪。"
     scopeNote := "任职期间限定知悉时间。离职后主体资格仍交外部核实。"
     externalFacts := ["工作人员、泄露、任职期间知悉、属于国家秘密或商业秘密、构罪。"] },
   fun staff leaked learnedInOffice protectedSecret crime =>
     cumulative staff (leaked.and (learnedInOffice.and protectedSecret)) crime⟩

theorem bank_secret_discipline (l t p c : FactStatus) :
    (disclosure.expected .established l t p c).2 = .established ↔
      l = .established ∧ t = .established ∧ p = .established := by
  cases l <;> cases t <;> cases p <;> cases c <;> decide

/-- 同样核实行为后，构罪待核仅使前两条的处分也待核。 -/
theorem bank_staff_routes (c : FactStatus) :
    (benefits.expected .established .established .negated .established c).2 = (c, c.not) ∧
    funds.expected .established .established .established .established c = (c, c.not) ∧
    neglect.expected .established .established .established .established c = (c, .established) ∧
    disclosure.expected .established .established .established .established c =
      (c, .established) := by
  cases c <;> decide

theorem bank_staff_unconfirmed (s a b c d e : FactStatus) (h : s ≠ .established) :
    benefitLoss.expected s a b c d e = .undetermined ∧
    favorLoss.expected s a b c d e = .undetermined ∧
    disclosure.expected s a b c d = (.undetermined, .undetermined) := by
  cases s <;> first | contradiction | exact ⟨rfl, rfl, rfl⟩

/-- 身份未获确认或行为否定与构罪肯定冲突时，刑责待核。其余情形须合看行为和构罪。 -/
private theorem bank_staff_criminal_rule (s act c : FactStatus) :
    (forkLiability s act c).1 =
      (if s ≠ .established ∨ (act = .negated ∧ c = .established) then
        .undetermined else act.and c) := by
  cases s <;> cases act <;> cases c <;> decide

/-- 第84条第1款。职务便利明确为否时，即使构罪输入为肯定，刑责仍待核。 -/
theorem bank_benefit_criminal_status (s v b f c : FactStatus) :
    (benefits.expected s v b f c).2.1 =
      (if s ≠ .established ∨ ((v.and (b.or f)) = .negated ∧ c = .established) then
        .undetermined else (v.and (b.or f)).and c) := by
  exact bank_staff_criminal_rule s (v.and (b.or f)) c

example : (benefits.expected .established .negated .established .negated .established).2.1 =
    .undetermined := by rfl

/-- 第85条。本行或客户资金归属明确为否时，即使构罪输入为肯定，刑责仍待核。 -/
theorem bank_funds_criminal_status (s v a t c : FactStatus) :
    (funds.expected s v a t c).1 =
      (if s ≠ .established ∨ ((v.and (a.and t)) = .negated ∧ c = .established) then
        .undetermined else (v.and (a.and t)).and c) := by
  exact bank_staff_criminal_rule s (v.and (a.and t)) c

example : (funds.expected .established .established .established .negated .established).1 =
    .undetermined := by rfl

/-- 第86条第1款。玩忽职守所致损失明确为否时，即使构罪输入为肯定，刑责仍待核。 -/
theorem bank_neglect_criminal_status (s b n l c : FactStatus) :
    (neglect.expected s b n l c).1 =
      (if s ≠ .established ∨ ((b.and (n.and l)) = .negated ∧ c = .established) then
        .undetermined else (b.and (n.and l)).and c) := by
  exact bank_staff_criminal_rule s (b.and (n.and l)) c

example : (neglect.expected .established .established .established .negated .established).1 =
    .undetermined := by rfl

/-- 第87条。任职期间知悉明确为否时，即使构罪输入为肯定，刑责仍待核。 -/
theorem bank_secret_criminal_status (s l t p c : FactStatus) :
    (disclosure.expected s l t p c).1 =
      (if s ≠ .established ∨ ((l.and (t.and p)) = .negated ∧ c = .established) then
        .undetermined else (l.and (t.and p)).and c) := by
  exact bank_staff_criminal_rule s (l.and (t.and p)) c

example : (disclosure.expected .established .established .negated .established .established).1 =
    .undetermined := by rfl

/-- 各分量直接按主体、行为和构罪事实取值。并行处分无须先排除犯罪。 -/
theorem bank_liability_core_status (s a c : FactStatus) :
    let pending := s ≠ .established ∨ (a = .negated ∧ c = .established)
    inScope s a = (if s = .established then a else .undetermined) ∧
    checked s a c = (if pending then .undetermined else a) ∧
    (forkLiability s a c).1 = (if pending then .undetermined else a.and c) ∧
    (forkLiability s a c).2 = (if pending then .undetermined else a.and c.not) ∧
    (cumulative s a c).1 = (if pending then .undetermined else a.and c) ∧
    (cumulative s a c).2 = (if pending then .undetermined else a) := by
  cases s <;> cases a <;> cases c <;> decide

/-- 第82、83条。两条路径各自只看借款人、骗贷事实和构罪，不受所得金额影响。 -/
theorem bank_fraud_status (b d o c : FactStatus) (g : Option Nat) :
    let act := d.and o
    let pending := b ≠ .established ∨ (act = .negated ∧ c = .established)
    (loanFraud.expected b d o c).1 = (if pending then .undetermined else act.and c) ∧
    (fraudSanction.expected b d o c g).1 = (if pending then .undetermined else act.and c.not) := by
  have h := (bank_liability_core_status b (d.and o) c).2.2
  refine ⟨h.1, ?_⟩
  cases b <;> exact h.2.1

/-- 第83条。缺金额或任一适用条件未确认时无区间，达到门槛时上下限均随所得变化。 -/
theorem bank_sanction_range (b d o c : FactStatus) (g : Option Nat) :
    (fraudSanction.expected b d o c g).2 =
      (if b = .established ∧ d = .established ∧ o = .established ∧ c = .negated then
        g.map fun n => if 49_999_999 < n then (n, n * 5) else (50_000_000, 200_000_000)
       else none) := by
  split
  · next h =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      cases g with
      | none => rfl
      | some n => exact congrArg Prod.snd (bank_fraud_fine n)
  · next h =>
      apply (bank_fraud_no_range b d o c g).2
      exact Or.inr (by grind)

/-- 第84条第1款。构罪输入不改变行为认定，主体未核或事实冲突时处分待核。 -/
theorem bank_benefit_status (s v b f c : FactStatus) :
    let act := v.and (b.or f)
    (benefits.expected s v b f c).1 = (if s = .established then act else .undetermined) ∧
    (benefits.expected s v b f c).2.2 =
      (if s ≠ .established ∨ (act = .negated ∧ c = .established) then
        .undetermined else act.and c.not) := by
  have h := bank_liability_core_status s (v.and (b.or f)) c
  exact ⟨h.1, h.2.2.2.1⟩

/-- 第84条第2款。赔偿只核前款主体、行为和贷款或担保所致损失。 -/
theorem bank_benefit_loss_status (s v b f l g : FactStatus) :
    benefitLoss.expected s v b f l g =
      (if s = .established then (v.and (b.or f)).and (l.or g) else .undetermined) := by
  cases s <;> rfl

/-- 第85条。资金归属等要件与构罪认定冲突时，处分也待核。 -/
theorem bank_funds_discipline_status (s v a t c : FactStatus) :
    let act := v.and (a.and t)
    (funds.expected s v a t c).2 =
      (if s ≠ .established ∨ (act = .negated ∧ c = .established) then
        .undetermined else act.and c.not) := by
  exact (bank_liability_core_status s (v.and (a.and t)) c).2.2.2.1

/-- 第86条第1款。失职致损成立即应处分，损失已否却称构罪则待核。 -/
theorem bank_neglect_discipline_status (s b n l c : FactStatus) :
    let act := b.and (n.and l)
    (neglect.expected s b n l c).2 =
      (if s ≠ .established ∨ (act = .negated ∧ c = .established) then
        .undetermined else act) := by
  exact (bank_liability_core_status s (b.and (n.and l)) c).2.2.2.2.2

/-- 第86条第2款。独立核对违规、徇私、亲友关系及贷款或担保致损。 -/
theorem bank_favor_loss_status (s b f r l g : FactStatus) :
    favorLoss.expected s b f r l g =
      (if s = .established then b.and (f.and (r.and (l.or g))) else .undetermined) := by
  cases s <;> rfl

/-- 第87条。泄密成立即应处分，知悉时间等要件与构罪认定冲突则待核。 -/
theorem bank_secret_discipline_status (s l t p c : FactStatus) :
    let act := l.and (t.and p)
    (disclosure.expected s l t p c).2 =
      (if s ≠ .established ∨ (act = .negated ∧ c = .established) then
        .undetermined else act) := by
  exact (bank_liability_core_status s (l.and (t.and p)) c).2.2.2.2.2

-- 身份未明，即使其余受贿事实已核且明确未构罪，处分仍待核。
example : (benefits.expected .undetermined .established .established .negated .negated).2.2 =
    .undetermined := by rfl

-- 资金归属已核且未构罪应处分。归属已否却称构罪，两项均待核。
example : (funds.expected .established .established .established .established .negated).2 =
    .established := by rfl
example : funds.expected .established .established .established .negated .established =
    (.undetermined, .undetermined) := by rfl

-- 仅否定失职所致损失或任职期间知悉，却称构罪，均不能把处分改判为否。
example : (neglect.expected .established .established .established .negated .established).2 =
    .undetermined := by rfl
example : (disclosure.expected .established .established .negated .established .established).2 =
    .undetermined := by rfl

example : fraudSanction.expected .established .established .established .negated
    (some 50_000_000) = (.established, some (50_000_000, 250_000_000)) := by rfl

example : benefitLoss.expected .established .established .established .undetermined
    .negated .established = .established := by rfl

example : favorLoss.expected .established .established .negated .established
    .established .negated = .negated := by rfl

example :
    let loc := fun x : LawSource.SourceText => (x.provision.article, x.provision.paragraph)
    [(loc loanFraud.reading.source, loanFraud.reading.supporting.map (fun x => loc x.source)),
     (loc fraudSanction.reading.source, fraudSanction.reading.supporting.map (fun x => loc x.source)),
     (loc benefits.reading.source, benefits.reading.supporting.map (fun x => loc x.source)),
     (loc benefitLoss.reading.source, benefitLoss.reading.supporting.map (fun x => loc x.source)),
     (loc funds.reading.source, funds.reading.supporting.map (fun x => loc x.source)),
     (loc neglect.reading.source, neglect.reading.supporting.map (fun x => loc x.source)),
     (loc favorLoss.reading.source, favorLoss.reading.supporting.map (fun x => loc x.source)),
     (loc disclosure.reading.source, disclosure.reading.supporting.map (fun x => loc x.source))] =
    [((82, "1"), []),
     ((83, "1"), [(82, "1")]),
     ((84, "1"), []),
     ((84, "2"), [(84, "1")]),
     ((85, "1"), []),
     ((86, "1"), []),
     ((86, "2"), [(86, "1")]),
     ((87, "1"), [])] := by rfl

end CnLaw.Semantics.CommercialBank.Liability
