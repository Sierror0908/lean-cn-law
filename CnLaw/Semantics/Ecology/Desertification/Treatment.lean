import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国防沙治沙法：按方案治理、验收与第41条责任

2001年8月31日通过，2002年1月1日起施行，采用2018年10月26日修正施行文本。
生态环境部 https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673626.shtml
依次核验第28条第1款、第29条、第41条。同一治理项目、同一治理者、同一次验收。
-/
namespace CnLaw.Semantics.Desertification
open CnLaw CnLaw.Organization

/-- 第28条第1款只约束从事营利性治沙的单位和个人。未查清履行情况时保留未定。 -/
@[legal_model] def planBreach (forProfit followedPlan : FactStatus) : FactStatus :=
  forProfit.and followedPlan.not

@[legal_source] def art28p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", ⟨28,0⟩, "1"⟩
  quotation := "从事营利性治沙活动的单位和个人，必须按照治理方案进行治理。"

@[legal_model] def planModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art28p1, methods := [.literal]
     conclusion := "营利性治沙限定义务主体，只有该主体未按方案治理才构成本款违反。"
     scopeNote := "不判断第2款对他人活动的限制。"
     externalFacts := ["活动的营利性及是否按该项目治理方案履行。"] }, planBreach⟩

theorem planBreach_iff (p f : FactStatus) :
    planBreach p f = .established ↔ p = .established ∧ f = .negated := by
  cases p <;> cases f <;> decide

/-- 未验收与验收情况不明分开。合格与不合格是同一次验收互斥的结果。 -/
@[legal_model] inductive Inspection where
  | pending | passed | failed | unknown
  deriving DecidableEq, Repr

/-- 依次为治理者申请验收、受理治理申请的部门发证、治理者继续治理的义务触发状态。 -/
@[legal_model] structure Duties where
  applyForInspection : FactStatus
  issueCertificate : FactStatus
  continueTreatment : FactStatus

/-- completed 表示完成治理任务的事实。申请指向县级以上地方政府受理治理申请的部门。
不以申请是否已提出推断验收结果，也不以任务完成推定合格。 -/
@[legal_model] def duties (completed : FactStatus) (result : Inspection) : Duties :=
  match result with
  | .pending => ⟨completed, .negated, .negated⟩
  | .passed => ⟨completed, .established, .negated⟩
  | .failed => ⟨completed, .negated, .established⟩
  | .unknown => ⟨completed, .undetermined, .undetermined⟩

@[legal_source] def art29 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", ⟨29,0⟩, "1"⟩
  quotation := "治理者完成治理任务后，应当向县级以上地方人民政府受理治理申请的行政主管部门提出验收申请。经验收合格的，受理治理申请的行政主管部门应当发给治理合格证明文件；经验收不合格的，治理者应当继续治理。"

@[legal_model] def inspectionModel : LegalModel (FactStatus → Inspection → Duties) :=
  ⟨{ source := art29, methods := [.literal]
     conclusion := "完成任务触发申请义务，合格与不合格分别触发不同主体的后续义务。"
     scopeNote := "仅判断义务是否曾触发，不判断是否已经履行或逾期。"
     assumptions := ["一次验收只记录一个结果。"]
     externalFacts := ["治理者身份、任务完成情况、受理部门及验收结果。"] }, duties⟩

theorem duties_spec (c : FactStatus) (r : Inspection) :
    (duties c r).applyForInspection = c ∧
    ((duties c r).issueCertificate = .established ↔ r = .passed) ∧
    ((duties c r).continueTreatment = .established ↔ r = .failed) ∧
    ((duties c r).continueTreatment = .undetermined ↔ r = .unknown) := by
  cases r <;> simp [duties]

/-- 第41条两条路径共用同一法律效果。continued 表示是否按要求继续治理。
第二路径直接引用第29条的治理者，不从第一路径复制营利性要件。 -/
@[legal_model] def violation (p f : FactStatus) (r : Inspection) (continued : FactStatus) :
    FactStatus :=
  (planBreach p f).or ((duties .undetermined r).continueTreatment.and continued.not)

/-- 机关资格指县级以上地方人民政府负责受理营利性治沙申请的行政主管部门。
返回该机关责令停止违法行为、限期改正的触发状态。 -/
@[legal_model] def orderToStopAndCorrect (competent breach : FactStatus) : FactStatus :=
  competent.and breach

/-- 同一机关可以并处罚款。none 表示费用未核定，some 0 保留零基数。
以分为单位，仅检验拟并处罚款的法定倍数，不把不罚编码成零元罚款。 -/
@[legal_model] def additionalFine (order : FactStatus) (cost : Option Nat) (amount : Nat) :
    FactStatus :=
  order.and (match cost with
    | none => .undetermined
    | some c => .ofBool (decide (c ≤ amount ∧ amount ≤ 3 * c)))

@[legal_source] def art41 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", ⟨41,0⟩, "1"⟩
  quotation := "违反本法第二十八条第一款规定，不按照治理方案进行治理的，或者违反本法第二十九条规定，经验收不合格又不按要求继续治理的，由县级以上地方人民政府负责受理营利性治沙申请的行政主管部门责令停止违法行为，限期改正，可以并处相当于治理费用一倍以上三倍以下的罚款。"

@[legal_model] def enforcementModel :=
  LegalModel.mk
    { source := art41, methods := [.literal, .systematic]
      supporting := [⟨art28p1, .relatedProvision, "第一路径限定于营利性治沙主体。"⟩,
                     ⟨art29, .relatedProvision, "第二路径只取不合格后的继续治理义务。"⟩]
      conclusion := "两路径择一即可，第二路径须同时具备验收不合格和未按要求继续治理。责令停止、限期改正与可选择的并罚分开，一倍和三倍均计入。"
      scopeNote := "仅检验本条要件与金额区间，不决定是否并罚、费用口径或其他规范下的处罚效力。"
      assumptions := ["治理费用及拟罚金额以非负整数分计。"]
      externalFacts := ["治理活动、验收及继续履行事实，机关资格及经核定的治理费用。"] }
    (violation, orderToStopAndCorrect, additionalFine)

theorem violation_iff (p f : FactStatus) (r : Inspection) (k : FactStatus) :
    violation p f r k = .established ↔
      (p = .established ∧ f = .negated) ∨ (r = .failed ∧ k = .negated) := by
  cases p <;> cases f <;> cases r <;> cases k <;> decide

theorem order_iff (a p f : FactStatus) (r : Inspection) (k : FactStatus) :
    orderToStopAndCorrect a (violation p f r k) = .established ↔
      a = .established ∧ ((p = .established ∧ f = .negated) ∨
        (r = .failed ∧ k = .negated)) := by
  rw [orderToStopAndCorrect, FactStatus.and_eq_established_iff, violation_iff]

theorem fine_iff (o : FactStatus) (c n : Nat) :
    additionalFine o (some c) n = .established ↔
      o = .established ∧ c ≤ n ∧ n ≤ 3 * c := by
  rw [additionalFine, FactStatus.and_eq_established_iff]
  by_cases h : c ≤ n ∧ n ≤ 3 * c <;> simp [h, FactStatus.ofBool]

theorem unverified_cost (o : FactStatus) (n : Nat) :
    additionalFine o none n = if o = .negated then .negated else .undetermined := by
  cases o <;> rfl

/-- 下界为零时没有更小的非负金额。区间退化不能推出可实际作出零元处罚。 -/
theorem fine_boundaries (c : Nat) :
    additionalFine .established (some c) c = .established ∧
    additionalFine .established (some c) (3*c) = .established ∧
    additionalFine .established (some c) (3*c+1) = .negated ∧
    (0 < c → additionalFine .established (some c) (c-1) = .negated) := by
  simp [additionalFine, FactStatus.ofBool, FactStatus.and,
    show c ≤ 3*c by omega, show ¬ 3*c+1 ≤ 3*c by omega]
  intro h
  simp [show ¬ c ≤ c-1 by omega]

theorem zero_cost (n : Nat) :
    additionalFine .established (some 0) n = .established ↔ n = 0 := by
  rw [fine_iff]
  simp

/-- 合成对照：按方案治理但验收失败，只改变继续履行情况。 -/
example :
    violation .established .established .failed .established = .negated ∧
    violation .established .established .failed .negated = .established ∧
    violation .established .established .failed .undetermined = .undetermined := by decide

example :
    violation .established .negated .unknown .undetermined = .established ∧
    violation .negated .negated .pending .negated = .negated ∧
    violation .negated .negated .unknown .negated = .undetermined := by decide

example :
    additionalFine .established (some 1) 0 = .negated ∧
    additionalFine .established (some 1) 2 = .established ∧
    additionalFine .established (some 1) 4 = .negated := by decide

end CnLaw.Semantics.Desertification
