import Init

/-!
财社〔2026〕1号《就业补助资金管理办法》第7条第（二）项、第9、10条。
财政部发布页 https://sbs.mof.gov.cn/zxzyzf/jybzzj/202601/t20260119_3982161.htm
第26条自发布日起施行（页面标注 2026-01-19），财社〔2023〕181号同时废止。
只核验本办法下的再次安置和资金限制。既有就业困难人员身份及适用版本由外部核定。
-/
namespace CnLaw.Semantics.PublicPost

/-- 初次核定岗位补贴时距法定退休的完整月数。仅处理月界对齐的正期间。 -/
abbrev Horizon := { n : Nat // 0 < n }

inductive PostLimit where
  | ordinary (months : Nat)
  | mayExtendToRetirement (months : Nat)
  deriving DecidableEq

def postLimit (first : Horizon) : PostLimit :=
  if first.val < 60 then .mayExtendToRetirement first.val else .ordinary 36

theorem extension_iff (first : Horizon) (n : Nat) :
    postLimit first = .mayExtendToRetirement n ↔ first.val < 60 ∧ n = first.val := by
  unfold postLimit
  split <;> simp_all [eq_comm] <;> omega

theorem ordinary_iff (first : Horizon) :
    postLimit first = .ordinary 36 ↔ 60 ≤ first.val := by
  simp [postLimit]

/-- 已认定属于再安置范围的其他对象保留开放入口。“等”的范围由外部核定。 -/
inductive Group where
  | older | zeroEmploymentHousehold | severeDisability | otherRecognized | outside
  deriving DecidableEq

/-- 本期两项补贴各自已计月数。期满依实际核定期限另行查明。 -/
structure Record where
  first : Horizon
  placements : Nat
  postMonths : Nat
  insuranceMonths : Nat
  deriving DecidableEq

structure Facts where
  postExpired : Bool
  stillHardViaOtherChannels : Bool
  group : Group
  procedureComplete : Bool
  placedAgain : Bool

def inScope (r : Record) (f : Facts) : Bool :=
  r.placements == 1 && f.postExpired && f.stillHardViaOtherChannels && f.group != .outside

/-- 只记录本条支持的实际再安置。未触发时保留原记录。 -/
def update (r : Record) (f : Facts) : Record :=
  if inScope r f && f.procedureComplete && f.placedAgain then
    { r with placements := r.placements + 1, postMonths := 0, insuranceMonths := 0 }
  else r

theorem changes_iff (r : Record) (f : Facts) :
    update r f ≠ r ↔ r.placements = 1 ∧ f.postExpired ∧ f.stillHardViaOtherChannels ∧
      f.group ≠ .outside ∧ f.procedureComplete ∧ f.placedAgain := by
  unfold update
  split <;> rename_i h
  · have ne : ({ r with placements := r.placements + 1, postMonths := 0, insuranceMonths := 0 } : Record) ≠ r := by
      intro he
      have := congrArg Record.placements he
      simp at this
    simp [inScope, and_assoc] at h
    exact iff_of_true ne h
  · simp [inScope, and_assoc] at h
    simpa using h

theorem reset_both (r : Record) (f : Facts) (h : update r f ≠ r) :
    (update r f).placements = 2 ∧ (update r f).postMonths = 0 ∧
    (update r f).insuranceMonths = 0 ∧ (update r f).first = r.first := by
  have one := ((changes_iff r f).mp h).1
  unfold update at *
  split <;> simp_all

theorem no_prior_or_capped (r : Record) (f : Facts)
    (h : r.placements = 0 ∨ 2 ≤ r.placements) : update r f = r := by
  apply Classical.byContradiction
  intro changed
  have := ((changes_iff r f).mp changed).1
  omega

theorem no_third (r : Record) (f g : Facts) (h : update r f ≠ r) (p s : Nat) :
    let later := { update r f with postMonths := p, insuranceMonths := s }
    update later g = later := by
  apply no_prior_or_capped
  exact Or.inr (Nat.le_of_eq (reset_both r f h).1.symm)

/-- 第9、10条的发放限制。重复特指同一项目与失业保险补贴重复享受。
禁支由经办方按第10条第1款八项核定。 -/
structure Funding where
  duplicate : Bool
  onPublicPayrollEstablishment : Bool
  prohibitedOutlay : Bool

/-- 领款后的用途即使属于财政端禁支类别，也不进入发放审查。 -/
def clearsRestrictions (a : Funding) (_recipientUseInListedCategory : Bool) : Bool :=
  !(a.duplicate || a.onPublicPayrollEstablishment || a.prohibitedOutlay)

theorem blocked_iff (a : Funding) (use : Bool) :
    clearsRestrictions a use = false ↔
      a.duplicate ∨ a.onPublicPayrollEstablishment ∨ a.prohibitedOutlay := by
  obtain ⟨d, b, p⟩ := a
  cases d <;> cases b <;> cases p <;> simp [clearsRestrictions]

theorem recipient_use (a : Funding) (u v : Bool) :
    clearsRestrictions a u = clearsRestrictions a v := rfl

/-- 初核距退休11年，三年期满时尚有8年。社保计月单独记录。 -/
def firstTerm : Record := ⟨⟨132, by decide⟩, 1, 36, 30⟩
def household : Facts := ⟨true, true, .zeroEmploymentHousehold, true, true⟩
def secondTerm : Record := update firstTerm household

theorem household_example :
    firstTerm.first.val - firstTerm.postMonths = 96 ∧
    postLimit firstTerm.first = .ordinary 36 ∧
    secondTerm = ⟨firstTerm.first, 2, 0, 0⟩ ∧
    update { secondTerm with postMonths := 36, insuranceMonths := 36 } household =
      ⟨firstTerm.first, 2, 36, 36⟩ := by decide

def demoOutput : IO Unit :=
  IO.println s!"公益性岗位再安置：累计{secondTerm.placements}次，岗位/社保本期已计{secondTerm.postMonths}/{secondTerm.insuranceMonths}个月"

end CnLaw.Semantics.PublicPost
