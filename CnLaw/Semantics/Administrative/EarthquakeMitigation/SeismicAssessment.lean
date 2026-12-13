import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国防震减灾法》建设工程地震安全性评价
2008 年修订，2009-05-01 施行（第九十三条）。官方全文 https://www.fmx.gov.cn/content/2025/789409.html
依次核验第九十二条第三项、第三十五条第二款第一句、第八十七条。
工程分类用于识别义务。执法端独立接受已核定的违法事实，不反推报告存在或违法成立。
-/

namespace CnLaw.Semantics.EarthquakeMitigation
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

/-- 第九十二条第（三）项。全国快照将各项收在同一款内。 -/
@[legal_source] def art92iii : LawSource.SourceText where
  provision := ⟨.registered "cn_04_033", "2009-05-01", ⟨92, 0⟩, "1"⟩
  quotation := "重大建设工程，是指对社会有重大价值或者有重大影响的工程。"

@[legal_model] def majorProject (value impact : FactStatus) : FactStatus :=
  value.or impact

@[legal_model] def majorBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art92iii
     methods := [.literal]
     conclusion := "对社会有重大价值或有重大影响，任一成立即可。"
     scopeNote := "仅本法重大建设工程，不推定属于国家重大建设工程。"
     externalFacts := ["对社会的价值、影响是否重大，分别核定。"] }, majorProject⟩

theorem major_iff (v i : FactStatus) :
    majorProject v i = .established ↔ v = .established ∨ i = .established := by
  cases v <;> cases i <;> decide

/-- 第三十五条第二款第一句的两项义务共用适用范围。 -/
@[legal_source] def art35p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_033", "2009-05-01", ⟨35, 0⟩, "2"⟩
  quotation := "重大建设工程和可能发生严重次生灾害的建设工程，应当按照国务院有关规定进行地震安全性评价，并按照经审定的地震安全性评价报告所确定的抗震设防要求进行抗震设防。"

@[legal_model] def assessmentRequired (value impact secondary : FactStatus) : FactStatus :=
  (majorProject value impact).or secondary

@[legal_model] def assessmentBinding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art35p2
     methods := [.literal, .systematic]
     conclusion := "并列两类工程，各须依法评价并按经审定的报告所确定的要求设防。"
     scopeNote := "仅判断本句适用范围，未命中不免除其他设防义务。"
     supporting := [⟨art92iii, .relatedProvision, "同版第九十二条第三项界定第一类工程。"⟩]
     externalFacts := ["社会价值和影响是否重大，是否属于第九十二条第四项所指工程。"] },
   assessmentRequired⟩

theorem assessment_iff (v i s : FactStatus) :
    assessmentRequired v i s = .established ↔
      v = .established ∨ i = .established ∨ s = .established := by
  cases v <;> cases i <;> cases s <;> decide

theorem assessment_excluded_iff (v i s : FactStatus) :
    assessmentRequired v i s = .negated ↔
      v = .negated ∧ i = .negated ∧ s = .negated := by
  cases v <;> cases i <;> cases s <;> decide

/-! ## 第八十七条：机关范围、改正事由与逾期罚款 -/

@[legal_source] def art87 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_033", "2009-05-01", ⟨87, 0⟩, "1"⟩
  quotation := "未依法进行地震安全性评价，或者未按照地震安全性评价报告所确定的抗震设防要求进行抗震设防的，由国务院地震工作主管部门或者县级以上地方人民政府负责管理地震工作的部门或者机构责令限期改正；逾期不改正的，处三万元以上三十万元以下的罚款。"

/-- 核对一个拟执法主体。地方层级与地震管理职责须同时具备。 -/
@[legal_model] def competent (central localSeismic countyOrAbove : FactStatus) : FactStatus :=
  central.or (localSeismic.and countyOrAbove)

@[legal_model] def authorityBinding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art87
     methods := [.literal]
     conclusion := "国务院地震工作主管部门单列，县级以上含县级且仅修饰地方主体。"
     scopeNote := "仅机关类别，不判断具体地域管辖。"
     externalFacts := ["是否国务院地震工作主管部门，是否地方政府负责管理地震工作的部门或机构，所属政府是否县级以上。"] },
   competent⟩

theorem competent_iff (c l k : FactStatus) :
    competent c l k = .established ↔
      c = .established ∨ (l = .established ∧ k = .established) := by
  cases c <;> cases l <;> cases k <;> decide

/-- 两个输入分别是完整违法事实。仅未见报告不能确定任一违法事实。 -/
@[legal_model] def correctionRequired (assessmentBreach reportBreach : FactStatus) : FactStatus :=
  assessmentBreach.or reportBreach

/-- 逾期不改正针对同一违法事项的限期改正要求。 -/
@[legal_model] def fineRequired (assessmentBreach reportBreach overdue : FactStatus) : FactStatus :=
  (correctionRequired assessmentBreach reportBreach).and overdue

/-- 未定时保留未定。仅对已触发罚款的情形检查拟处罚金额。 -/
@[legal_model] def fineCheck (a r overdue : FactStatus) (fen : Nat) : Option Result :=
  match fineRequired a r overdue with
  | .undetermined => none
  | .negated => some .outside
  | .established => some (inspect (.band false 30000 300000) fen)

@[legal_model] def enforcementBinding :=
  LegalModel.mk
    { source := art87
      methods := [.literal, .systematic]
      conclusion := "任一违法即应责令限期改正。逾期不改正才触发三万元至三十万元的必处罚款，含两端。"
      scopeNote := "仅本条通常罚则，机关资格另核，不判断个案减免或数行为如何计罚。"
      supporting := [⟨art35p2, .relatedProvision, "同版第三十五条第二款提供义务依据，不限缩本条违法事由。"⟩]
      assumptions := ["按同一事项核验，金额为整数分，零表示拟不罚。"]
      externalFacts := ["两类违法是否成立，是否已经责令限期改正且逾期不改正。"] }
    (correctionRequired, fineRequired, fineCheck)

theorem correction_iff (a r : FactStatus) :
    correctionRequired a r = .established ↔ a = .established ∨ r = .established := by
  cases a <;> cases r <;> decide

theorem fine_iff (a r o : FactStatus) :
    fineRequired a r o = .established ↔
      (a = .established ∨ r = .established) ∧ o = .established := by
  rw [fineRequired, FactStatus.and_eq_established_iff, correction_iff]

theorem pending_iff (a r o : FactStatus) (n : Nat) :
    fineCheck a r o n = none ↔
      (correctionRequired a r = .undetermined ∧ o ≠ .negated) ∨
      (correctionRequired a r = .established ∧ o = .undetermined) := by
  unfold fineCheck fineRequired
  cases correctionRequired a r <;> cases o <;> simp [FactStatus.and]

theorem outside_iff (a r o : FactStatus) (n : Nat) :
    fineCheck a r o n = some .outside ↔
      (a = .negated ∧ r = .negated) ∨ o = .negated := by
  have h : inspect (.band false 30000 300000) n ≠ .outside := by
    simp [inspect] <;> (repeat' split) <;> simp
  cases a <;> cases r <;> cases o <;>
    simp [fineCheck, fineRequired, correctionRequired, FactStatus.or, FactStatus.and, h]

theorem omission_iff_required (a r o : FactStatus) (n : Nat) :
    fineCheck a r o n = some .requiredButOmitted ↔
      ((a = .established ∨ r = .established) ∧ o = .established) ∧ n = 0 := by
  rw [← fine_iff]
  unfold fineCheck
  cases fineRequired a r o <;> simp [inspect] <;> (repeat' split) <;> simp_all

theorem within_iff (a r o : FactStatus) (n : Nat) :
    fineCheck a r o n = some .within ↔
      ((a = .established ∨ r = .established) ∧ o = .established) ∧
      3000000 ≤ n ∧ n ≤ 30000000 := by
  rw [← fine_iff]
  unfold fineCheck
  cases fineRequired a r o <;> simp [inspect] <;> (repeat' split) <;> simp <;> omega

/-- 合成对照：仅次生灾害风险即可命中。改正期内不能径行适用本条罚款。 -/
theorem stage_examples :
    assessmentRequired .negated .negated .established = .established ∧
    assessmentRequired .negated .negated .undetermined = .undetermined ∧
    correctionRequired .negated .established = .established ∧
    fineCheck .negated .established .negated 3000000 = some .outside ∧
    fineCheck .negated .established .undetermined 3000000 = none ∧
    fineCheck .negated .established .established 3000000 = some .within := by decide

theorem fine_edges :
    let check := fineCheck .established .undetermined .established
    check 0 = some .requiredButOmitted ∧ check 1 = some .below ∧
    check 2999999 = some .below ∧ check 3000000 = some .within ∧
    check 3000001 = some .within ∧ check 29999999 = some .within ∧
    check 30000000 = some .within ∧ check 30000001 = some .above := by decide

end CnLaw.Semantics.EarthquakeMitigation
