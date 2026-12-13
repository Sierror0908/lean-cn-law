import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国歌法》奏唱义务与履行

2017-09-01 通过、公布，2017-10-01 施行。版别日取施行日（全国目录 cn_02_042）。
官方文本 https://www.hmo.gov.cn/2026/08/21/ARTID1HoXzfgwQOKqL1VtN7c260821.shtml

第四条判断场合与漏奏，第六条检查实际奏唱，第十条第一款检查特定场合的版本选择。
各输入均就同一场合核定。未定保留为 undetermined。违背某项要求不直接推出行政或刑事责任。
-/

namespace CnLaw.Semantics.NationalAnthem
open CnLaw CnLaw.Organization

/-! ## 第四条 -/

/-- 各项可重叠。会议类别与开闭幕阶段分开核定，第二、五项的“等”及第九项须另核依据。 -/
@[legal_model] structure Occasion where
  peopleCongressSession : FactStatus
  cppccSession : FactStatus
  opening : FactStatus
  closing : FactStatus
  partyOrGroupCongressOrEquivalent : FactStatus
  constitutionalOath : FactStatus
  flagRaisingCeremony : FactStatus
  agencyHolds : FactStatus
  agencyOrganizes : FactStatus
  majorCelebrationAwardMemorialOrEquivalent : FactStatus
  nationalMemorialCeremony : FactStatus
  majorDiplomaticEvent : FactStatus
  majorSportsEvent : FactStatus
  otherRequired : FactStatus

/-- 机关举行与组织择一即可，但该项还要核对仪式性质。 -/
@[legal_model] def required (o : Occasion) : FactStatus :=
  open FactStatus in
  let meeting := and (or o.peopleCongressSession o.cppccSession) (or o.opening o.closing)
  let ceremony := and (or o.agencyHolds o.agencyOrganizes) o.majorCelebrationAwardMemorialOrEquivalent
  or meeting (or o.partyOrGroupCongressOrEquivalent (or o.constitutionalOath
    (or o.flagRaisingCeremony (or ceremony (or o.nationalMemorialCeremony
      (or o.majorDiplomaticEvent (or o.majorSportsEvent o.otherRequired)))))))

@[legal_model] def omission (o : Occasion) (performed : FactStatus) : FactStatus :=
  (required o).and performed.not

@[legal_source] def art4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_042", "2017-10-01", ⟨4, 0⟩, "1"⟩
  quotation := "在下列场合，应当奏唱国歌：\n（一）全国人民代表大会会议和地方各级人民代表大会会议的开幕、闭幕；"

-- 沿用全国骨架 S042 的分段。政协会议仍属第一项，以下部分续至第九项。
@[legal_source] def art4Continuation : LawSource.SourceText where
  provision := ⟨.registered "cn_02_042", "2017-10-01", ⟨4, 0⟩, "2"⟩
  quotation := "中国人民政治协商会议全国委员会会议和地方各级委员会会议的开幕、闭幕；\n（二）各政党、各人民团体的各级代表大会等；\n（三）宪法宣誓仪式；\n（四）升国旗仪式；\n（五）各级机关举行或者组织的重大庆典、表彰、纪念仪式等；\n（六）国家公祭仪式；\n（七）重大外交活动；\n（八）重大体育赛事；\n（九）其他应当奏唱国歌的场合。"

@[legal_model] def occasionBinding :=
  LegalModel.mk
    { source := art4, methods := [.literal]
      supporting := [⟨art4Continuation, .relatedProvision, "第一项后段及第二至九项。"⟩]
      conclusion := "任一项成立即应奏唱。第一项两类会议均限开幕或闭幕，第五项须同时满足机关参与方式和仪式类别。应奏而未奏才构成漏奏。"
      scopeNote := "各级人大和政协会议均在第一项内。排除本条义务不推出禁止奏唱。"
      assumptions := ["逐项独立输入，未核实的兜底事由保留未定。"]
      externalFacts := ["会议主体及阶段、机关角色、活动性质与重大性、等列及其他应奏事由的依据、是否实际奏唱。"] }
    (required, omission)

private theorem or_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

private theorem not_yes (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 九项的充分必要条件。任一已证事由不受其他事由缺证影响。 -/
theorem required_iff (o : Occasion) :
    required o = .established ↔
      ((o.peopleCongressSession = .established ∨ o.cppccSession = .established) ∧
       (o.opening = .established ∨ o.closing = .established)) ∨
      o.partyOrGroupCongressOrEquivalent = .established ∨ o.constitutionalOath = .established ∨
      o.flagRaisingCeremony = .established ∨
      ((o.agencyHolds = .established ∨ o.agencyOrganizes = .established) ∧
       o.majorCelebrationAwardMemorialOrEquivalent = .established) ∨
      o.nationalMemorialCeremony = .established ∨ o.majorDiplomaticEvent = .established ∨
      o.majorSportsEvent = .established ∨ o.otherRequired = .established := by
  simp only [required, or_yes, FactStatus.and_eq_established_iff]

theorem omission_iff (o : Occasion) (p : FactStatus) :
    omission o p = .established ↔ required o = .established ∧ p = .negated := by
  simp only [omission, FactStatus.and_eq_established_iff, not_yes]

/-! ## 第六条 -/

/-- 歌词和曲谱分别与附件对照，形式损害尊严是独立禁止事由。 -/
@[legal_model] def mannerBreach (performed lyricsMatch scoreMatch damaging : FactStatus) : FactStatus :=
  performed.and ((lyricsMatch.and scoreMatch).not.or damaging)

@[legal_model] def mannerBinding :=
  LegalModel.mk
    { source := { provision := ⟨.registered "cn_02_042", "2017-10-01", ⟨6, 0⟩, "1"⟩
                  quotation := "奏唱国歌，应当按照本法附件所载国歌的歌词和曲谱，不得采取有损国歌尊严的奏唱形式。" }
      methods := [.literal]
      conclusion := "凡实际奏唱，词、谱任一不符或形式有损尊严即违反本条。"
      scopeNote := "不限第四条场合，不评价在场人员行为。"
      externalFacts := ["是否奏唱、词谱各自比对结果、形式是否有损国歌尊严。"] }
    mannerBreach

theorem mannerBreach_iff (p l s d : FactStatus) :
    mannerBreach p l s d = .established ↔
      p = .established ∧ (l = .negated ∨ s = .negated ∨ d = .established) := by
  cases p <;> cases l <;> cases s <;> cases d <;> decide

/-! ## 第十条第一款 -/

/-- 仅检查实际奏唱时的版本选择。未奏唱由 omission 单独判断。 -/
@[legal_model] def versionBreach (o : Occasion) (performed standardScore officialRecording : FactStatus) :
    FactStatus :=
  ((required o).and performed).and (standardScore.or officialRecording).not

@[legal_model] def versionBinding :=
  LegalModel.mk
    { source := { provision := ⟨.registered "cn_02_042", "2017-10-01", ⟨10, 0⟩, "1"⟩
                  quotation := "在本法第四条规定的场合奏唱国歌，应当使用国歌标准演奏曲谱或者国歌官方录音版本。" }
      methods := [.literal, .systematic]
      supporting := [⟨art4, .relatedProvision, "第四条引句及人大会议。"⟩,
                     ⟨art4Continuation, .relatedProvision, "第四条政协会议及第二至九项。"⟩]
      conclusion := "应奏场合实际奏唱时，标准演奏曲谱和官方录音任一足够。"
      scopeNote := "只判断第一款，不处理提供、审定、录制、发布职责。"
      assumptions := ["或者按至少一种处理，二者同时使用不单独构成选版违反。"]
      externalFacts := ["第四条场合事实、实际奏唱及所用曲谱、录音的身份。"] }
    versionBreach

theorem versionBreach_iff (o : Occasion) (p s r : FactStatus) :
    versionBreach o p s r = .established ↔ required o = .established ∧
      p = .established ∧ s = .negated ∧ r = .negated := by
  simp only [versionBreach, FactStatus.and_eq_established_iff, not_yes,
    FactStatus.or_eq_negated_iff, and_assoc]

theorem omission_excludes_versionBreach (o : Occasion) (p s r : FactStatus)
    (h : omission o p = .established) : versionBreach o p s r = .negated := by
  obtain ⟨ho, hp⟩ := (omission_iff o p).mp h
  simp [versionBreach, ho, hp, FactStatus.and]

/-- 应奏且已奏，一种明确未用、另一种未核定，不能断定违反或排除违反。 -/
theorem recording_unknown (o : Occasion) (h : required o = .established) :
    versionBreach o .established .negated .undetermined = .undetermined := by
  rw [versionBreach, h]
  rfl

/-! ## 合成边界回归：政协会议普通议程，其余事由均已排除。 -/
@[legal_auxiliary "仅用于合成边界测试的政协会议事实"]
private def session : Occasion :=
  ⟨.negated, .established, .negated, .negated, .negated, .negated, .negated,
   .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩

example : required session = .negated ∧
    required { session with closing := .established } = .established ∧
    required { session with otherRequired := .undetermined } = .undetermined ∧
    required { session with otherRequired := .established } = .established := by decide

example : versionBreach session .established .negated .negated = .negated ∧
    mannerBreach .established .established .negated .negated = .established ∧
    mannerBreach .established .established .established .negated = .negated := by decide

example :
    let o := { session with flagRaisingCeremony := .established }
    omission o .negated = .established ∧
    versionBreach o .established .negated .negated = .established ∧
    versionBreach o .established .established .negated = .negated ∧
    versionBreach o .established .negated .established = .negated := by decide

end CnLaw.Semantics.NationalAnthem
