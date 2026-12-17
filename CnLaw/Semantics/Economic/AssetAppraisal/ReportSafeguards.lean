import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 资产评估的承办与签章、方法例外、内部审核和档案期限
《中华人民共和国资产评估法》2016-07-02 通过，2016-12-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a57124de6414b9eb2db48bfcdaef0c3.html
-/

namespace CnLaw.Semantics.Economic.AssetAppraisal.ReportSafeguards
open CnLaw CnLaw.Organization

@[legal_source] def statutoryText : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_047", "2016-12-01", 3, "2"⟩,
        "涉及国有资产或者公共利益等事项，法律、行政法规规定需要评估的（以下称法定评估），应当依法委托评估机构评估。"⟩

@[legal_source] def personnelText : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_047", "2016-12-01", 8, "1"⟩,
        "评估专业人员包括评估师和其他具有评估专业知识及实践经验的评估从业人员。"⟩

/-- 每一栏按身份去重。指定阶段按是否为相应专业类别的评估师分组，
签名阶段另数实际承办且签名的评估师、其他评估专业人员。两阶段不推定人员相同。 -/
@[legal_model] structure Team where
  assignedSpecialists : Nat
  otherAssigned : Nat
  signingAppraisers : Nat
  otherSigningProfessionals : Nat
  stamped : FactStatus

@[legal_model] def assignment : LegalModel (Team → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 24, "1"⟩,
        "对受理的评估业务，评估机构应当指定至少两名评估专业人员承办。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨personnelText, .relatedProvision, "第8条界定可计入的评估专业人员。"⟩]
     conclusion := "对已受理的同一业务，指定承办的评估专业人员合计至少两人。"
     scopeNote := "一般人数要求。第28条另查指定人员的专业类别和资格。"
     externalFacts := ["受理、指定、人员身份、资格和类别均已核实。"] },
   fun t => 2 ≤ t.assignedSpecialists + t.otherAssigned⟩

theorem assignment_shortfall (t : Team) :
    assignment.expected t ↔ 2 - t.assignedSpecialists ≤ t.otherAssigned := by
  simp only [assignment]
  omega

theorem signatures_cannot_replace_assignment (a b : Nat) (s : FactStatus) :
    ¬ assignment.expected ⟨1, 0, a, b, s⟩ := by simp [assignment]

@[legal_model] def signedReport : LegalModel (Team → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 27, "1"⟩,
        "评估报告应当由至少两名承办该项业务的评估专业人员签名并加盖评估机构印章。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨personnelText, .relatedProvision, "计入第8条所称承办本项业务的评估专业人员。"⟩]
     conclusion := "至少两名实际承办的评估专业人员签名，还须本机构盖章。"
     scopeNote := "仅第一款一般签章要求，不判断报告效力或责任。"
     externalFacts := ["同一报告、签名真实性、实际承办和人员身份已核，印章有无可待定。"] },
   fun t => if 2 ≤ t.signingAppraisers + t.otherSigningProfessionals then t.stamped else .negated⟩

theorem report_iff (t : Team) :
    signedReport.expected t = .established ↔
      2 ≤ t.signingAppraisers + t.otherSigningProfessionals ∧ t.stamped = .established := by
  simp only [signedReport]
  split
  · rename_i h
    exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩
  · rename_i h
    exact ⟨fun e => by contradiction, fun e => (h e.1).elim⟩

theorem seal_alone_insufficient (a b : Nat) :
    signedReport.expected ⟨a, b, 1, 0, .established⟩ = .negated ∧
    signedReport.expected ⟨a, b, 1, 1, .undetermined⟩ = .undetermined := ⟨rfl, rfl⟩

@[legal_model] def teamCheck : LegalModel (FactStatus → Team → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 28, "1"⟩,
        "评估机构开展法定评估业务，应当指定至少两名相应专业类别的评估师承办，评估报告应当由至少两名承办该项业务的评估师签名并加盖评估机构印章。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨statutoryText, .relatedProvision, "依第3条第2款核定是否属于法定评估。"⟩,
       ⟨assignment.reading.source, .relatedProvision, "所有受理业务的指定人数底线。"⟩,
       ⟨signedReport.reading.source, .relatedProvision, "一般签章要求继续适用。"⟩]
     conclusion := "法定评估叠加两个门槛。指定看相应专业类别的评估师，签名看实际承办该项业务的评估师。"
     scopeNote := "只核第24、27条首款与第28条。签名句未重复专业类别，不据此判断其他执业限制。"
     assumptions := ["两组人数分别按指定、实际承办并签名核实，未承办者的签名不计入。"]
     externalFacts := ["法定评估属性、人员和签章事实。"] },
   fun statutory t =>
     if 2 ≤ t.assignedSpecialists ∧ 2 ≤ t.signingAppraisers then t.stamped
     else if 2 ≤ t.assignedSpecialists + t.otherAssigned then
       statutory.not.and (signedReport.expected t)
     else .negated⟩

theorem statutory_team_iff (t : Team) :
    teamCheck.expected .established t = .established ↔
      2 ≤ t.assignedSpecialists ∧ 2 ≤ t.signingAppraisers ∧ t.stamped = .established := by
  simp only [teamCheck]
  split
  · rename_i h
    exact ⟨fun e => ⟨h.1, h.2, e⟩, fun e => e.2.2⟩
  · rename_i h
    split <;> exact ⟨fun e => by contradiction, fun e => (h ⟨e.1, e.2.1⟩).elim⟩

theorem ordinary_team_iff (t : Team) :
    teamCheck.expected .negated t = .established ↔
      assignment.expected t ∧ signedReport.expected t = .established := by
  simp only [teamCheck, assignment]
  split
  · rw [report_iff]
    exact ⟨fun h => ⟨by omega, by omega, h⟩, fun h => h.2.2⟩
  · split
    · rename_i h
      have idAnd (x : FactStatus) : FactStatus.established.and x = x := by cases x <;> rfl
      change FactStatus.established.and (signedReport.expected t) = .established ↔ _
      rw [idAnd]
      exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩
    · rename_i h
      exact ⟨fun e => by contradiction, fun e => (h e.1).elim⟩

theorem statutory_implies_ordinary (t : Team)
    (h : teamCheck.expected .established t = .established) :
    teamCheck.expected .negated t = .established := by
  rw [statutory_team_iff] at h
  rw [ordinary_team_iff, report_iff]
  simp only [assignment]
  exact ⟨by omega, by omega, h.2.2⟩

theorem one_specialist (s : FactStatus) :
    teamCheck.expected s ⟨1, 1, 2, 0, .established⟩ = s.not := by cases s <;> rfl

theorem one_appraiser_signature (s : FactStatus) :
    teamCheck.expected s ⟨2, 1, 1, 1, .established⟩ = s.not := by cases s <;> rfl

@[legal_model] def methodCheck : LegalModel (FactStatus → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 26, "1"⟩,
        "评估专业人员应当恰当选择评估方法，除依据评估执业准则只能选择一种评估方法的外，应当选择两种以上评估方法，经综合分析，形成评估结论，编制评估报告。"⟩
     methods := [.literal]
     conclusion := "一般至少两种。执业准则限定只能选择一种时，数量与该限制相容须恰为一种。"
     scopeNote := "核对数量与准则限制的相容性，单凭数量不认定选择恰当或分析充分。"
     externalFacts := ["适用准则是否只容许一种方法、确实选择的不同方法数。"] },
   fun sole n => if n = 0 then .negated else if n = 1 then sole else sole.not⟩

theorem methods_iff (s : FactStatus) (n : Nat) :
    methodCheck.expected s n = .established ↔
      (n = 1 ∧ s = .established) ∨ (2 ≤ n ∧ s = .negated) := by
  cases s <;> simp only [methodCheck] <;> split <;> try split
  all_goals simp [FactStatus.not] <;> omega

theorem sole_is_not_waiver :
    methodCheck.expected .established 0 = .negated ∧
    methodCheck.expected .established 1 = .established ∧
    methodCheck.expected .established 2 = .negated := by decide

@[legal_model] def reviewCheck :
    LegalModel (FactStatus → Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 26, "2"⟩,
        "评估机构应当对评估报告进行内部审核。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨methodCheck.reading.source, .relatedProvision, "只允许一种方法的例外位于第一款。"⟩]
     conclusion := "机构内部审核是独立要求，方法数量例外不免除审核。"
     scopeNote := "针对已经编制的报告，只合查方法数量与是否内部审核。"
     externalFacts := ["准则限制、方法数及机构内部审核事实。"] },
   fun sole n reviewed => reviewed.and (methodCheck.expected sole n)⟩

theorem no_review (s : FactStatus) (n : Nat) :
    reviewCheck.expected s n .negated = .negated := rfl

theorem sole_and_review (s r : FactStatus) :
    reviewCheck.expected s 1 r = .established ↔ r = .established ∧ s = .established := by
  cases s <;> cases r <;> decide

@[legal_model] def archive : LegalModel (FactStatus → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 29, "1"⟩,
        "评估档案的保存期限不少于十五年，属于法定评估业务的，保存期限不少于三十年。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨statutoryText, .relatedProvision, "法定评估适用加长的保存期。"⟩]
     conclusion := "一般至少十五年，法定评估至少三十年。十五至未满三十年之间，业务属性影响结论。"
     scopeNote := "核对拟定保存期限下限，不推算起算日、销毁日或更长的其他保存要求。"
     externalFacts := ["法定评估属性及保存安排覆盖的完整周年数。"] },
   fun statutory years =>
     if 30 ≤ years then .established else if 15 ≤ years then statutory.not else .negated⟩

theorem archive_iff (s : FactStatus) (y : Nat) :
    archive.expected s y = .established ↔ 30 ≤ y ∨ (15 ≤ y ∧ s = .negated) := by
  simp only [archive]
  split <;> simp_all
  split <;> cases s <;> simp_all [FactStatus.not]

theorem archive_uncertain_iff (y : Nat) :
    archive.expected .undetermined y = .undetermined ↔ 15 ≤ y ∧ y < 30 := by
  simp only [archive]
  split <;> try split
  all_goals simp [FactStatus.not] <;> omega

theorem archive_endpoints :
    archive.expected .negated 14 = .negated ∧ archive.expected .negated 15 = .established ∧
    archive.expected .established 29 = .negated ∧ archive.expected .established 30 = .established := by
  decide

end CnLaw.Semantics.Economic.AssetAppraisal.ReportSafeguards
