import CnLaw.Semantics.CivilCommercial.Company.CompanyLaw

/-!
《公司法》（2023 年修订，2024-07-01 施行）第188条、第189条第1、2、4款。
限有董事会、监事会且机关可能起诉的通常治理情形，针对董监高。
股东不含适用《证券法》第94条第3款持股特例的投资者保护机构。
仅检验为受损公司利益以自己名义起诉的法定路径，不判断受理或胜诉。
-/
namespace CnLaw.Semantics.CompanyLaw.DerivativeSuit

/-- 股东身份在所持股公司判断。股份数为同一申请人组去重后连续持有的数量。
全资子公司案件仍使用母公司数据。 -/
inductive Applicant where
  | outsider
  | llcMember
  | stockMembers (days held total : Nat)

def eligible : Applicant → Bool
  | .outsider => false
  | .llcMember => true
  | .stockMembers days held total =>
    decide (0 < held ∧ held ≤ total ∧ 180 ≤ days ∧ total ≤ 100 * held)

inductive Entity where
  | company | whollyOwned
  deriving DecidableEq

inductive Officer where
  | director | executive | supervisor

inductive Board where
  | directors | supervisors
  deriving DecidableEq

abbrev Recipient := Entity × Board

def recipient (e : Entity) : Officer → Recipient
  | .director | .executive => (e, .supervisors)
  | .supervisor => (e, .directors)

/-- 第188条。违反法律、行政法规或章程之一，损失须由该行为造成。 -/
structure Conduct where
  onDuty : Bool
  violatesLaw : Bool
  violatesRegulation : Bool
  violatesCharter : Bool
  causedLoss : Bool

def liable (c : Conduct) : Bool :=
  c.onDuty && (c.violatesLaw || c.violatesRegulation || c.violatesCharter) && c.causedLoss

def canRequest (a : Applicant) (c : Conduct) : Bool := eligible a && liable c

/-- 同一案件、同一组股东的请求记录。未收到（含仅发出）归 absent。
pending 仅指仍未诉，参数为收件后依法已届满的日数。 -/
inductive Response where
  | refused | pending (days : Nat) | filed

inductive History where
  | absent
  | received (atRequest : Applicant) (toBoard : Recipient) (written : Bool) (reply : Response)

def matured : Response → Bool
  | .refused => true
  | .pending days => decide (30 ≤ days)
  | .filed => false

def sameForm : Applicant → Applicant → Bool
  | .llcMember, .llcMember => true
  | .stockMembers .., .stockMembers .. => true
  | _, _ => false

def ordinary (now : Applicant) (target : Recipient) : History → Bool
  | .absent => false
  | .received a dest written reply =>
    sameForm now a && eligible a && decide (dest = target) && written && matured reply

/-- 两项紧急事实分别输入。只检验第189条的触发条件，不处理重复诉讼。 -/
def direct (e : Entity) (o : Officer) (c : Conduct) (now : Applicant)
    (h : History) (urgent irreparableIfDelayed : Bool) : Bool :=
  canRequest now c && (ordinary now (recipient e o) h || (urgent && irreparableIfDelayed))

theorem liability_iff (c : Conduct) :
    liable c = true ↔ c.onDuty = true ∧
      (c.violatesLaw = true ∨ c.violatesRegulation = true ∨ c.violatesCharter = true) ∧
      c.causedLoss = true := by
  simp [liable, and_assoc, or_assoc]

theorem llc_request (c : Conduct) : canRequest .llcMember c = liable c := by
  simp [canRequest, eligible]

theorem stock_iff (d n t : Nat) :
    eligible (.stockMembers d n t) = true ↔
      0 < t ∧ n ≤ t ∧ 180 ≤ d ∧ t ≤ 100 * n := by
  simp [eligible]
  omega

theorem exact_percent (d n : Nat) (hn : 0 < n) :
    eligible (.stockMembers d n (100 * n)) = true ↔ 180 ≤ d := by
  rw [stock_iff]
  omega

theorem one_share_short (d n : Nat) :
    eligible (.stockMembers d n (100 * (n + 1))) = false := by
  simp [eligible]

theorem routes (e : Entity) :
    recipient e .director = (e, .supervisors) ∧
    recipient e .executive = (e, .supervisors) ∧
    recipient e .supervisor = (e, .directors) := ⟨rfl, rfl, rfl⟩

variable (e : Entity) (o : Officer) (c : Conduct) (now prior : Applicant)

theorem received_iff (dest : Recipient) (w u i : Bool) (r : Response) :
    direct e o c now (.received prior dest w r) u i = true ↔
      eligible now = true ∧ liable c = true ∧
        ((sameForm now prior = true ∧ eligible prior = true ∧ dest = recipient e o ∧ w = true ∧
          (r = .refused ∨ ∃ d, r = .pending d ∧ 30 ≤ d)) ∨
          (u = true ∧ i = true)) := by
  cases r <;> simp [direct, canRequest, ordinary, matured, and_assoc]

theorem emergency_without_request (u i : Bool) :
    direct e o c now .absent u i = true ↔
      eligible now = true ∧ liable c = true ∧ u = true ∧ i = true := by
  simp [direct, canRequest, ordinary, and_assoc]

theorem ineligible_bar (h : History) (u i : Bool) (ha : eligible now = false) :
    direct e o c now h u i = false := by simp [direct, canRequest, ha]

theorem refusal_alone (hs : sameForm now prior = true) (ha : eligible prior = true) :
    direct e o c now (.received prior (recipient e o) true .refused) false false =
      canRequest now c := by simp [direct, ordinary, matured, hs, ha]

theorem waiting_iff (d : Nat) (hs : sameForm now prior = true) (ha : eligible prior = true) :
    direct e o c now (.received prior (recipient e o) true (.pending d)) false false = true ↔
      canRequest now c = true ∧ 30 ≤ d := by
  simp [direct, ordinary, matured, hs, ha]

theorem wrong_recipient (dest : Recipient) (r : Response) (hne : dest ≠ recipient e o) :
    direct e o c now (.received prior dest true r) false false = false := by
  simp [direct, ordinary, hne]

theorem parent_cannot_receive (b : Board) (r : Response) :
    direct .whollyOwned o c now (.received prior (.company, b) true r) false false = false := by
  apply wrong_recipient
  cases o <;> simp [recipient]

/-- 收件时已满180日，继续维持恰好1%，收件后第29、30个完整日届满。 -/
theorem director_boundary (n : Nat) (hn : 0 < n) (hc : liable c = true) :
    let test := fun d => direct e .director c (.stockMembers (180 + d) n (100 * n))
      (.received (.stockMembers 180 n (100 * n)) (e, .supervisors) true (.pending d)) false false
    test 29 = false ∧ test 30 = true := by
  simp [direct, ordinary, sameForm, recipient, matured, canRequest, hc, (exact_percent 180 n hn).2
    (by decide), (exact_percent (180 + 30) n hn).2 (by decide)]

end CnLaw.Semantics.CompanyLaw.DerivativeSuit
