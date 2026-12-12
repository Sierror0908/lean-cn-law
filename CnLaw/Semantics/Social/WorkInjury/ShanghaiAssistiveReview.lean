import CnLaw.Kernel.Basic

/-!
沪人社规〔2024〕23号《上海市工伤保险辅助器具配置管理实施办法》第八、九条。
https://rsj.sh.gov.cn/tshbx_17729/20241220/t0035_1429542.html
限已受理的鉴定前因伤情需要配置申请。使用同一时间轴的日序，起点偏移为零。
-/

namespace CnLaw.Semantics.ShanghaiAssistiveReview

/-- 已知事件按先后记录。作出与出具可以不同日。 -/
structure Certificate where
  accepted : Nat
  made : Nat
  issued : Nat
  ordered : accepted ≤ made ∧ made ≤ issued
  expertAssessmentCompleted : Bool

/-- 第八条第三款，组织专家确认并出具确认书。 -/
def confirmationOK (c : Certificate) : Bool :=
  c.expertAssessmentCompleted && decide (c.issued ≤ c.accepted + 60)

/-- 分别传入本人、单位的送达日。市社保经办机构的告知另记。 -/
def servedInTime (c : Certificate) (day : Nat) : Bool :=
  decide (c.issued ≤ day ∧ day ≤ c.made + 15)

def deliveryOK (c : Certificate) (worker employer : Nat) (agencyInformed : Bool) : Bool :=
  servedInTime c worker && servedInTime c employer && agencyInformed

inductive ReviewDuty where
  | originalCommitteeNewExpertReviewAndFinalOpinion
  deriving DecidableEq

/-- 第九条。仅处理工伤人员第一次就本次确认申请复核。
none 表示未证成此路径，不裁断逾期后果或其他救济。 -/
def review (c : Certificate) (receipt : Option Nat) (filed : Nat)
    (objects filedWithOriginal : Bool) : Option ReviewDuty :=
  match receipt with
  | none => none
  | some day =>
    if objects && filedWithOriginal && decide (c.issued ≤ day ∧ day ≤ filed ∧ filed ≤ day + 15)
    then some .originalCommitteeNewExpertReviewAndFinalOpinion
    else none

theorem confirmation_iff (c : Certificate) :
    confirmationOK c = true ↔
      c.expertAssessmentCompleted = true ∧ c.issued ≤ c.accepted + 60 := by
  simp [confirmationOK]

theorem confirmation_boundary (c : Certificate) (h : c.expertAssessmentCompleted = true)
    (n : Nat) (hd : c.issued = c.accepted + 60 + n) :
    confirmationOK c = true ↔ n = 0 := by
  rw [confirmation_iff]
  simp only [h, true_and]
  omega

theorem delivery_iff (c : Certificate) (w e : Nat) (a : Bool) :
    deliveryOK c w e a = true ↔
      (c.issued ≤ w ∧ w ≤ c.made + 15) ∧ (c.issued ≤ e ∧ e ≤ c.made + 15) ∧ a = true := by
  simp [deliveryOK, servedInTime, and_assoc]

theorem both_service_boundaries (c : Certificate) (h : c.issued ≤ c.made + 15) (i j : Nat) :
    deliveryOK c (c.made + 15 + i) (c.made + 15 + j) true = true ↔ i = 0 ∧ j = 0 := by
  simp only [delivery_iff, and_true]
  omega

theorem review_iff (c : Certificate) (r f : Nat) (o original : Bool) :
    review c (some r) f o original = some .originalCommitteeNewExpertReviewAndFinalOpinion ↔
      o = true ∧ original = true ∧ c.issued ≤ r ∧ r ≤ f ∧ f ≤ r + 15 := by
  simp [review, and_assoc]

theorem review_unavailable_iff (c : Certificate) (r f : Nat) (o original : Bool) :
    review c (some r) f o original = none ↔
      o = false ∨ original = false ∨ r < c.issued ∨ f < r ∨ r + 15 < f := by
  cases o <;> cases original <;> simp [review] <;> omega

theorem missing_receipt (c : Certificate) (f : Nat) (o original : Bool) :
    review c none f o original = none := rfl

theorem review_boundary (c : Certificate) (r n : Nat) (hr : c.issued ≤ r) :
    review c (some r) (r + 15 + n) true true =
      some .originalCommitteeNewExpertReviewAndFinalOpinion ↔ n = 0 := by
  simp only [review_iff, true_and]
  omega

/-- 即使本人收件已超过送达期限，其收件后第十五日仍在复核申请期内。 -/
theorem late_service_preserves_review (c : Certificate) (r : Nat)
    (hr : c.issued ≤ r) (late : c.made + 15 < r) :
    servedInTime c r = false ∧ review c (some r) (r + 15) true true =
      some .originalCommitteeNewExpertReviewAndFinalOpinion := by
  simp only [review_iff, true_and]
  simp [servedInTime, hr, late]

theorem acceptance_example :
    let c : Certificate := ⟨0, 60, 60, by decide, true⟩
    confirmationOK c = true ∧ deliveryOK c 70 70 true = true ∧
    review c (some 70) 85 true true = some .originalCommitteeNewExpertReviewAndFinalOpinion ∧
    review c (some 70) 86 true true = none := by decide

end CnLaw.Semantics.ShanghaiAssistiveReview
