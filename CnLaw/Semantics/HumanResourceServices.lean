import Init

/-!
经营性人力资源服务机构，逐项按实际业务核验。仅适用已查明事实。
《人力资源市场暂行条例》（国务院令第700号，2018-10-01施行）第18、42条
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d0f9fd2e7dcb4286a55c87b188f38bbc.html
《人力资源服务机构管理规定》（人社部令第50号，2023-08-01施行）第5、9、21、39条
https://credit.mot.gov.cn/zhengcefagui/202408/t20240807_4146994.html
-/
namespace CnLaw.Semantics.HumanResourceServices

/-- 第18条第2款明列的业务。信息发布中实际提供职业中介的，另按中介核验。 -/
inductive FilingService where
  | information | guidance | consulting | assessment | training | outsourcing

/-- 只收及时备案或仍未备案的快照。day 为已核定的期间日序，拒不改正须已有责令。 -/
inductive FilingState where
  | timely
  | outstanding (day : Nat) (refusedAfterOrder : Bool)

inductive Activity where
  | licensedPlacement
  | unlicensedPlacement (unlawfulGainsFen : Nat)
  | filing (service : FilingService) (state : FilingState)
  | laborDispatch | overseasLaborCooperation

/-- 第42条两款各自的法定罚款区间，单位为分。 -/
inductive Band where
  | placement | refusal
  deriving DecidableEq, Repr

def Band.contains (band : Band) (fen : Nat) : Bool :=
  match band with
  | .placement => 1000000 ≤ fen && fen ≤ 5000000
  | .refusal => 500000 ≤ fen && fen ≤ 1000000

inductive Response where
  | compliant | filingPeriodOpen | separateRules | invalidFacts
  | closeOrStop
  | closeOrStopAndConfiscate (fen : Nat)
  | orderCorrection | correctionRefused
  deriving DecidableEq, Repr

def assess : Activity → Response
  | .licensedPlacement | .filing _ .timely => .compliant
  | .unlicensedPlacement 0 => .closeOrStop
  | .unlicensedPlacement (n+1) => .closeOrStopAndConfiscate (n+1)
  | .filing _ (.outstanding day refused) =>
    if day = 0 then .invalidFacts
    else if day ≤ 15 then
      if refused then .invalidFacts else .filingPeriodOpen
    else if refused then .correctionRefused else .orderCorrection
  | .laborDispatch | .overseasLaborCooperation => .separateRules

def fine (a : Activity) : Option Band :=
  match assess a with
  | .closeOrStopAndConfiscate _ => some .placement
  | .correctionRefused => some .refusal
  | _ => none

theorem placement_gains (g : Nat) (h : 0 < g) :
    assess (.unlicensedPlacement g) = .closeOrStopAndConfiscate g ∧
    fine (.unlicensedPlacement g) = some .placement := by
  cases g with
  | zero => omega
  | succ => exact ⟨rfl, rfl⟩

theorem placement_threshold :
    assess (.unlicensedPlacement 0) = .closeOrStop ∧
    fine (.unlicensedPlacement 0) = none ∧
    assess (.unlicensedPlacement 1) = .closeOrStopAndConfiscate 1 ∧
    fine (.unlicensedPlacement 1) = some .placement := by decide

theorem compliant_and_separate (s : FilingService) :
    assess .licensedPlacement = .compliant ∧ assess (.filing s .timely) = .compliant ∧
    assess .laborDispatch = .separateRules ∧ assess .overseasLaborCooperation = .separateRules :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem invalid_iff (s : FilingService) (d : Nat) (r : Bool) :
    assess (.filing s (.outstanding d r)) = .invalidFacts ↔
      d = 0 ∨ (d ≤ 15 ∧ r = true) := by
  cases r <;> by_cases h : d = 0 <;> by_cases k : d ≤ 15 <;> simp [assess, h, k] <;> omega

theorem period_open_iff (s : FilingService) (d : Nat) :
    assess (.filing s (.outstanding d false)) = .filingPeriodOpen ↔ 1 ≤ d ∧ d ≤ 15 := by
  by_cases h : d = 0 <;> by_cases k : d ≤ 15 <;> simp [assess, h, k] <;> omega

theorem correction_iff (s : FilingService) (d : Nat) :
    assess (.filing s (.outstanding d false)) = .orderCorrection ↔ 15 < d := by
  by_cases h : d = 0 <;> by_cases k : d ≤ 15 <;> simp [assess, h, k] <;> omega

theorem refusal_fine_iff (s : FilingService) (d : Nat) (r : Bool) :
    fine (.filing s (.outstanding d r)) = some .refusal ↔ 15 < d ∧ r = true := by
  cases r <;> by_cases h : d = 0 <;> by_cases k : d ≤ 15 <;> simp [fine, assess, h, k] <;> omega

theorem filing_never_placement (s : FilingService) (f : FilingState) :
    fine (.filing s f) ≠ some .placement ∧ assess (.filing s f) ≠ .closeOrStop ∧
    ∀ g, assess (.filing s f) ≠ .closeOrStopAndConfiscate g := by
  cases f with
  | timely => simp [fine, assess]
  | outstanding d r => cases r <;> by_cases h : d = 0 <;> by_cases k : d ≤ 15 <;> simp [fine, assess, h, k] <;> omega

theorem no_fine_iff (a : Activity) :
    fine a = none ↔ assess a ≠ .correctionRefused ∧
      ∀ g, assess a ≠ .closeOrStopAndConfiscate g := by
  unfold fine
  cases assess a <;> simp

theorem fine_ranges (n : Nat) :
    (Band.placement.contains n = true ↔ 1000000 ≤ n ∧ n ≤ 5000000) ∧
    (Band.refusal.contains n = true ↔ 500000 ≤ n ∧ n ≤ 1000000) := by
  simp [Band.contains]

theorem fine_edges :
    Band.refusal.contains 499999 = false ∧ Band.refusal.contains 500000 = true ∧
    Band.refusal.contains 1000000 = true ∧ Band.refusal.contains 1000001 = false ∧
    Band.placement.contains 999999 = false ∧ Band.placement.contains 1000000 = true ∧
    Band.placement.contains 5000000 = true ∧ Band.placement.contains 5000001 = false := by
  decide

theorem consulting_deadline :
    assess (.filing .consulting (.outstanding 15 false)) = .filingPeriodOpen ∧
    assess (.filing .consulting (.outstanding 16 false)) = .orderCorrection ∧
    fine (.filing .consulting (.outstanding 16 false)) = none := by decide

def demoOutput : IO Unit := do
  let a := Activity.filing .consulting (.outstanding 16 false)
  IO.println s!"《人力资源市场暂行条例》第18、42条：管理咨询第16日未备案，未拒不改正：{repr (assess a)}，罚款档 {repr (fine a)}"

end CnLaw.Semantics.HumanResourceServices
