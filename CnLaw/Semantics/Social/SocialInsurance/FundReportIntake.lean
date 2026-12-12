import CnLaw.Kernel.DatedReference

/-!
《社会保险基金监督举报工作管理办法》（人力资源社会保障部令第49号，2023-05-01施行）
https://app.www.gov.cn/govdata/gov/202304/27/500241/article.html
第7–10、20–22条。输入限于已排除第11条分流、相关事实已核定的举报。
-/
namespace CnLaw.Semantics.FundReportIntake

open CnLaw.DatedReference (Day)

/-- 已按主体及涉嫌行为核定的适用项。多项命中时任选一个见证。 -/
inductive Scope where
  | outside
  | art7 (item : Fin 5)
  | art8 (item : Fin 3)
  | art9 (item : Fin 4)
  | art10 (item : Fin 5)
  deriving DecidableEq, Repr

/-- 线索均指本次提供的线索。新有效线索必为有效线索。 -/
inductive Leads where
  | ineffective | effective | newEffective
  deriving DecidableEq, Repr

inductive History where
  | first | samePending | sameClosed
  deriving DecidableEq, Repr

structure Report where
  scope : Scope
  identifiable : Bool
  leads : Leads
  history : History
  realName : Bool -- 按第15条核验，含证件形式与联系方式
  requested : Bool
  deriving Repr

/-- 第20条。属地、层级、主管关系和必要时上级受理等由外部核定。
同级竞合以最先受理为准，争议未决不推定为无管辖权。 -/
inductive Authority where
  | determined (localCompetent : Bool)
  | peers (localAcceptedFirst : Bool)
  | disputed
  deriving Repr

inductive Route where
  | refuse | transfer | accept | overlap | unresolved
  deriving DecidableEq, Repr

def deficient (r : Report) : Bool :=
  !r.identifiable || r.leads == .ineffective ||
    (r.history == .sameClosed && r.leads != .newEffective)

def route (r : Report) (a : Authority) : Route :=
  if r.scope == .outside then .refuse
  else match a with
    | .disputed => .unresolved
    | .determined here | .peers here =>
      if deficient r then (if here then .refuse else .overlap)
      else if here then .accept else .transfer

/-- 接收日为已核定日期。none 表示本模型未给出本部门受理日。 -/
def acceptedOn (r : Report) (a : Authority) (receipt : Day) : Option Day :=
  if route r a == .accept then some receipt else none

inductive Notice where
  | noDuty | destination | decision | unresolved
  deriving DecidableEq, Repr

def notice (r : Report) (a : Authority) : Notice :=
  if !r.realName then .noDuty
  else match route r a with
    | .transfer => .destination
    | .accept | .refuse => if r.requested then .decision else .noDuty
    | .overlap | .unresolved => .unresolved

/-- 各自起算事件后依法核定的工作日序数，0 表示当日。仅评价已发生的行为。 -/
inductive Act where
  | review (fromReceipt : Nat)
  | decisionNotice (fromReceipt : Nat)
  | negotiate (fromDispute : Nat)
  | designate (fromSuperiorReceipt : Nat)
  deriving Repr

def timely : Act → Bool
  | .decisionNotice d => d ≤ 10
  | .review d | .negotiate d | .designate d => d ≤ 5

theorem deficient_iff (r : Report) :
    deficient r = true ↔ r.identifiable = false ∨ r.leads = .ineffective ∨
      (r.history = .sameClosed ∧ r.leads ≠ .newEffective) := by
  simp [deficient, bne_iff_ne, or_assoc]

theorem peer_first (r : Report) (first : Bool) :
    route r (.peers first) = route r (.determined first) := by
  simp [route]

theorem disputed_route (r : Report) :
    route r .disputed = if r.scope = .outside then .refuse else .unresolved := by
  simp [route]

theorem refusal_iff (r : Report) (here : Bool) :
    route r (.determined here) = .refuse ↔
      r.scope = .outside ∨ (deficient r = true ∧ here = true) := by
  cases here <;> cases h : deficient r <;> by_cases s : r.scope = .outside <;>
    simp [route, h, s]

theorem transfer_iff (r : Report) (here : Bool) :
    route r (.determined here) = .transfer ↔
      r.scope ≠ .outside ∧ deficient r = false ∧ here = false := by
  cases here <;> cases h : deficient r <;> by_cases s : r.scope = .outside <;>
    simp [route, h, s]

theorem overlap_iff (r : Report) (here : Bool) :
    route r (.determined here) = .overlap ↔
      r.scope ≠ .outside ∧ deficient r = true ∧ here = false := by
  cases here <;> cases h : deficient r <;> by_cases s : r.scope = .outside <;>
    simp [route, h, s]

theorem accepted_iff (r : Report) (here : Bool) (receipt day : Day) :
    acceptedOn r (.determined here) receipt = some day ↔
      r.scope ≠ .outside ∧ deficient r = false ∧ here = true ∧ receipt = day := by
  cases here <;> cases h : deficient r <;> by_cases s : r.scope = .outside <;>
    simp [acceptedOn, route, h, s]

theorem no_date_iff (r : Report) (a : Authority) (receipt : Day) :
    acceptedOn r a receipt = none ↔ route r a ≠ .accept := by
  simp [acceptedOn]

theorem closed_repeat (r : Report) (s : r.scope ≠ .outside)
    (i : r.identifiable = true) (h : r.history = .sameClosed) :
    route r (.determined true) =
      if r.leads = .newEffective then .accept else .refuse := by
  cases l : r.leads <;> simp [route, deficient, s, i, h, l]

theorem pending_repeat (r : Report) :
    route {r with history := .samePending} = route {r with history := .first} := by
  funext a
  simp [route, deficient]

theorem destination_iff (r : Report) (a : Authority) :
    notice r a = .destination ↔ r.realName = true ∧ route r a = .transfer := by
  cases h : route r a <;> cases n : r.realName <;> simp [notice, h, n] <;> split <;> simp

theorem decision_iff (r : Report) (a : Authority) :
    notice r a = .decision ↔ r.realName = true ∧ r.requested = true ∧
      (route r a = .accept ∨ route r a = .refuse) := by
  cases h : route r a <;> cases n : r.realName <;> simp [notice, h, n]

/-- 只对第22条要求的决定告知评价期限，其他情形不作判断。 -/
def decisionTimely (r : Report) (a : Authority) (fromReceipt : Nat) : Option Bool :=
  if notice r a == .decision then some (timely (.decisionNotice fromReceipt)) else none

theorem not_assessed_iff (r : Report) (a : Authority) (d : Nat) :
    decisionTimely r a d = none ↔ notice r a ≠ .decision := by
  simp [decisionTimely]

theorem overdue_iff (r : Report) (a : Authority) (d : Nat) :
    decisionTimely r a d = some false ↔
      r.realName = true ∧ r.requested = true ∧
      (route r a = .accept ∨ route r a = .refuse) ∧ 10 < d := by
  by_cases h : notice r a = .decision <;>
    simp [decisionTimely, h, timely] <;>
    grind [decision_iff]

theorem five_day_limits (d : Nat) :
    (timely (.review d) = true ↔ d ≤ 5) ∧
    (timely (.negotiate d) = true ↔ d ≤ 5) ∧
    (timely (.designate d) = true ↔ d ≤ 5) := by
  simp [timely]

/-- 分别从争议发生、共同上一级收到报请起算；不可用一段节余抵另一段超期。 -/
theorem dispute_late_iff (negotiation designation : Nat) :
    (timely (.negotiate negotiation) && timely (.designate designation)) = false ↔
      5 < negotiation ∨ 5 < designation := by
  simp [timely] <;> omega

/-- 已按时审查，从审查到决定告知还可用的工作日数。 -/
theorem remaining_iff (review delay : Nat) (h : timely (.review review) = true) :
    timely (.decisionNotice (review + delay)) = true ↔ delay ≤ 10 - review := by
  simp [timely] at *
  omega

theorem late_notice_iff (d : Nat) :
    timely (.decisionNotice d) = false ↔ 10 < d := by
  simp [timely]

/-- 第7条第（四）项（项号从零编码），相关受益人涉嫌隐瞒资格丧失、违规续领。 -/
def pension : Report := ⟨.art7 3, true, .effective, .first, true, true⟩

theorem pension_boundaries (receipt : Day) :
    acceptedOn pension (.determined true) receipt = some receipt ∧
    notice pension (.determined true) = .decision ∧
    timely (.review 5) = true ∧ timely (.review 6) = false ∧
    decisionTimely pension (.determined true) 10 = some true ∧
    decisionTimely pension (.determined true) 11 = some false ∧
    route pension (.determined false) = .transfer ∧
    decisionTimely pension (.determined false) 11 = none ∧
    notice { pension with requested := false } (.determined false) = .destination := by
  exact ⟨rfl, by decide⟩

end CnLaw.Semantics.FundReportIntake
