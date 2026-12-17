import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国学位法》第37、39至41条 学位决定程序与两类复核
2024-04-26 通过，2025-01-01 施行，2026-12-16 核对。
https://szeb.sz.gov.cn/home/jyfw/fwxx/fwgx/content/post_11573738.html
-/

namespace CnLaw.Semantics.Administrative.Degree.ReviewRoutes
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的通用展开"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 针对同一学位，三项事由均限于攻读该学位过程中发生的情形。 -/
@[legal_model] structure Grounds where
  academicMisconduct : FactStatus
  unlawfulAcquisition : FactStatus
  otherSeriousViolation : FactStatus
  committeeResolution : FactStatus

/-- 评定委员会须就该案作出相应决议。本条只核对实体事由与决议，事前程序另查。 -/
@[legal_model] def adverseBasis : LegalModel (Grounds → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 37, "1"⟩,
        "学位申请人、学位获得者在攻读该学位过程中有下列情形之一的，经学位评定委员会决议，学位授予单位不授予学位或者撤销学位："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_079", "2025-01-01", 37, "1.1"⟩,
        "（一）学位论文或者实践成果被认定为存在代写、剽窃、伪造等学术不端行为；"⟩, .relatedProvision, "须有认定。"⟩,
       ⟨⟨⟨.registered "cn_04_079", "2025-01-01", 37, "1.2"⟩,
        "（二）盗用、冒用他人身份，顶替他人取得的入学资格，或者以其他非法手段取得入学资格、毕业证书；"⟩, .relatedProvision, "入学资格或毕业证书的非法取得。"⟩,
       ⟨⟨⟨.registered "cn_04_079", "2025-01-01", 37, "1.3"⟩,
        "（三）攻读期间存在依法不应当授予学位的其他严重违法行为。"⟩, .relatedProvision, "严重违法仍须达到依法不应授予的程度。"⟩]
     conclusion := "任一项事由和相应决议共同支持单位对申请人不授予、对已获学位者撤销。"
     scopeNote := "仅查第37条依据。不能从缺少这一依据推得应当授予，也不推导证书无效。"
     externalFacts := ["主体及攻读期间、三项事由的完整认定、学位评定委员会决议。"] },
   fun g => g.committeeResolution.and
     (g.academicMisconduct.or (g.unlawfulAcquisition.or g.otherSeriousViolation))⟩

theorem basis_iff (g : Grounds) :
    adverseBasis.expected g = .established ↔
      g.committeeResolution = .established ∧
        (g.academicMisconduct = .established ∨ g.unlawfulAcquisition = .established ∨
          g.otherSeriousViolation = .established) := by
  simp only [adverseBasis, FactStatus.and_eq_established_iff, either]

theorem missing_resolution (g : Grounds) :
    adverseBasis.expected {g with committeeResolution := .negated} = .negated := rfl

theorem alternative_ground (m : FactStatus) :
    adverseBasis.expected ⟨m, .established, .negated, .established⟩ = .established ∧
    adverseBasis.expected ⟨m, .negated, .established, .undetermined⟩ = .undetermined := by
  cases m <;> decide

/-- 拟作决定时对本人履行的告知与听取义务。分别记录通知的四项内容。 -/
@[legal_model] structure Safeguards where
  content : FactStatus
  facts : FactStatus
  reasons : FactStatus
  basis : FactStatus
  heardStatement : FactStatus
  heardDefence : FactStatus

@[legal_model] def priorProcess : LegalModel (Safeguards → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 39, "1"⟩,
        "学位授予单位拟作出不授予学位或者撤销学位决定的，应当告知学位申请人或者学位获得者拟作出决定的内容及事实、理由、依据，听取其陈述和申辩。"⟩
     methods := [.literal]
     conclusion := "拟不授予或拟撤销时须完整告知，并听取陈述和申辩。"
     scopeNote := "限定于上述两类拟决定。不因事后可以复核而免除事前程序。"
     externalFacts := ["在作出决定之前向相应主体告知的内容、事实、理由、依据及两项听取情况。"] },
   fun s => s.content.and (s.facts.and (s.reasons.and (s.basis.and
     (s.heardStatement.and s.heardDefence))))⟩

theorem process_iff (s : Safeguards) :
    priorProcess.expected s = .established ↔
      s.content = .established ∧ s.facts = .established ∧ s.reasons = .established ∧
      s.basis = .established ∧ s.heardStatement = .established ∧
      s.heardDefence = .established := by
  simp only [priorProcess, FactStatus.and_eq_established_iff]

theorem resolution_cannot_replace_hearing :
    adverseBasis.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    priorProcess.expected ⟨.established, .established, .established,
      .established, .established, .negated⟩ = .negated := by decide

theorem incomplete_basis_notice (b : FactStatus) :
    priorProcess.expected ⟨.established, .established, .established,
      b, .established, .established⟩ = b := by
  cases b <;> rfl

/-- 校内两种申请资格与可依法请求有关机关处理的依据。后两项共享第41条第一款。 -/
@[legal_model] structure Options where
  academic : FactStatus
  actReview : FactStatus
  authorityRequest : FactStatus

@[legal_source] def academicText : LawSource.SourceText := ⟨⟨.registered "cn_04_079", "2025-01-01", 40, "1"⟩,
        "学位申请人对专家评阅、答辩、成果认定等过程中相关学术组织或者人员作出的学术评价结论有异议的，可以向学位授予单位申请学术复核。学位授予单位应当自受理学术复核申请之日起三十日内重新组织专家进行复核并作出复核决定，复核决定为最终决定。学术复核的办法由学位授予单位制定。"⟩

/-- 异议指向的对象分别取证，允许同一申请人同时提出不同异议。 -/
@[legal_model] def routes :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Options) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 41, "1"⟩,
        "学位申请人或者学位获得者对不受理其学位申请、不授予其学位或者撤销其学位等行为不服的，可以向学位授予单位申请复核，或者请求有关机关依照法律规定处理。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨academicText, .relatedProvision, "区分学术评价结论与单位行为。"⟩]
     conclusion := "申请人对学术评价结论有异议可申请学术复核。申请人或获得者不服相关行为可申请复核或依法请求有关机关处理。"
     scopeNote := "核对可申请或请求的依据，不要求已选择途径，不判定受理或外部机关职权。"
     externalFacts := ["是否申请人、是否获得者、是否对第40条学术评价结论有异议及是否不服第41条规定的行为。"] },
   fun applicant holder evaluation act =>
     let challenge := (applicant.or holder).and act
     ⟨applicant.and evaluation, challenge, challenge⟩⟩

theorem academic_route_iff (a h e b : FactStatus) :
    (routes.expected a h e b).academic = .established ↔
      a = .established ∧ e = .established := by
  simp only [routes, FactStatus.and_eq_established_iff]

theorem act_routes_iff (a h e b : FactStatus) :
    ((routes.expected a h e b).actReview = .established ∧
      (routes.expected a h e b).authorityRequest = .established) ↔
      (a = .established ∨ h = .established) ∧ b = .established := by
  simp [routes, FactStatus.and_eq_established_iff, either]

theorem holder_alone (e : FactStatus) :
    (routes.expected .negated .established e .established).academic = .negated ∧
    (routes.expected .negated .established e .established).actReview = .established ∧
    (routes.expected .negated .established e .established).authorityRequest = .established :=
  ⟨rfl, rfl, rfl⟩

theorem distinct_objections (h e b : FactStatus) :
    (routes.expected .established h e b).academic = e ∧
    (routes.expected .established h e b).actReview = b := by
  cases e <;> cases b <;> exact ⟨rfl, rfl⟩

/-- 已受理并已作出决定的案件。三个日序依次对应受理、完成复核、作出决定。
受理日记为基点，使用已依法处理起算、顺延等因素的计入日序，同日先后另核。 -/
@[legal_model] def actWindow : LegalModel (Nat → Nat → Nat → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2025-01-01", 41, "2"⟩,
        "学位申请人或者学位获得者申请复核的，学位授予单位应当自受理复核申请之日起三十日内进行复核并作出复核决定。"⟩
     methods := [.literal]
     conclusion := "单位自受理复核申请之日起三十日内进行复核并作出决定。"
     scopeNote := "只查已完成的单位复核，既不从提交日起算，也不向有关机关的处理套用该期限。"
     assumptions := ["三个日序共用同一计日口径。倒序表示记录不通过。"]
     externalFacts := ["核定的受理、完成复核及作出决定的日序。"] },
   fun accepted reviewed decided =>
     decide (accepted ≤ reviewed ∧ reviewed ≤ decided ∧ decided ≤ accepted + 30)⟩

theorem act_window_iff (a r d : Nat) :
    actWindow.expected a r d = true ↔ a ≤ r ∧ r ≤ d ∧ d ≤ a + 30 := by
  simp [actWindow]

/-- 学术复核还核对是否重新组织专家进行该次复核。 -/
@[legal_model] def academicCheck : LegalModel (Nat → Nat → Nat → FactStatus → FactStatus) :=
  ⟨{ source := academicText
     methods := [.literal]
     conclusion := "学术复核须按本条重新组织专家，在受理后三十日内复核并作出决定。"
     scopeNote := "仅复用相同的日序比较。最终决定限于第40条文义，不推断其他救济是否排除。"
     assumptions := ["已受理并已作出决定，核定计入日序的口径同本模块行为复核。"]
     externalFacts := ["三项日序、是否重新组织专家进行该次复核。"] },
   fun a r d experts => if actWindow.expected a r d then experts else .negated⟩

theorem academic_check_iff (a r d : Nat) (e : FactStatus) :
    academicCheck.expected a r d e = .established ↔
      a ≤ r ∧ r ≤ d ∧ d ≤ a + 30 ∧ e = .established := by
  by_cases h : actWindow.expected a r d = true
  · rw [show academicCheck.expected a r d e = e by simp [academicCheck, h]]
    obtain ⟨h₁, h₂, h₃⟩ := (act_window_iff a r d).mp h
    simp [h₁, h₂, h₃]
  · rw [show academicCheck.expected a r d e = .negated by simp [academicCheck, h]]
    rw [act_window_iff] at h
    simp only [reduceCtorEq, false_iff]
    intro ⟨p,q,r,_⟩
    exact h ⟨p,q,r⟩

theorem experts_independent (a r d : Nat) (e : FactStatus)
    (h : actWindow.expected a r d = true) :
    academicCheck.expected a r d e = e := by simp [academicCheck, h]

theorem thirtieth_day (a r : Nat) (ha : a ≤ r) (hr : r ≤ a + 30) (e : FactStatus) :
    actWindow.expected a r (a + 30) = true ∧
    academicCheck.expected a r (a + 30) e = e := by
  have h := (act_window_iff a r (a + 30)).mpr ⟨ha, hr, Nat.le_refl _⟩
  exact ⟨h, experts_independent _ _ _ _ h⟩

theorem late_decision (a r d : Nat) (e : FactStatus) (h : a + 30 < d) :
    actWindow.expected a r d = false ∧ academicCheck.expected a r d e = .negated := by
  have bad : actWindow.expected a r d = false := by simp [actWindow, Nat.not_le.mpr h]
  simp [academicCheck, bad]

theorem earlier_filing (filed accepted : Nat) (h : filed < accepted) :
    academicCheck.expected accepted accepted (accepted + 30) .established = .established ∧
    actWindow.expected filed accepted (accepted + 30) = false := by
  exact ⟨(thirtieth_day accepted accepted (Nat.le_refl _) (by omega) .established).2,
    (late_decision filed accepted (accepted + 30) .established (by omega)).1⟩

theorem reversed_records (a r d : Nat) (h : r < a ∨ d < r) :
    actWindow.expected a r d = false ∧
    academicCheck.expected a r d .established = .negated := by
  have bad : actWindow.expected a r d = false := by simp [actWindow]; omega
  simp [academicCheck, bad]

end CnLaw.Semantics.Administrative.Degree.ReviewRoutes
