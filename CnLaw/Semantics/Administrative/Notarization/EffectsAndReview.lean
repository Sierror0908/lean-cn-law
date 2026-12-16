import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 公证效力、原机构复查与民事争议分流
《中华人民共和国公证法》（2018-01-01 施行）。
https://xzfy.moj.gov.cn/c/2021-01-06/487828.shtml

第36–40条，2017年修正文本。分开审查证明效力、申请执行的实体条件、
不予执行裁定及送达、复查、实体争议直接起诉限制。另见最高法2020年修正的
涉公证民事案件规定和2018年公证债权文书执行规定。
-/

namespace CnLaw.Semantics.Notarization.EffectsAndReview
open CnLaw CnLaw.Organization

@[legal_model] def evidence : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_047", "2018-01-01", 36, "1"⟩,
        "经公证的民事法律行为、有法律意义的事实和文书，应当作为认定事实的根据，但有相反证据足以推翻该项公证的除外。"⟩
     methods := [.literal]
     conclusion := "在本条范围且经公证时，足以推翻该公证的相反证据排除法定采信要求。"
     scopeNote := "仅有反驳或质疑不代表已达到推翻程度。排除本项要求也不直接证明相反事实。"
     externalFacts := ["事项是否为民事法律行为、有法律意义的事实或文书，公证事实，反证是否足以推翻。"] },
   fun covered certified sufficient => covered.and (certified.and sufficient.not)⟩

theorem reliance_iff (c n s : FactStatus) :
    evidence.expected c n s = .established ↔
      c = .established ∧ n = .established ∧ s = .negated := by
  cases c <;> cases n <;> cases s <;> decide

theorem rebuttal_threshold :
    evidence.expected .established .established .negated = .established ∧
    evidence.expected .established .established .undetermined = .undetermined ∧
    evidence.expected .established .established .established = .negated := by decide

@[legal_source] def debtText : LawSource.SourceText :=
  ⟨⟨.registered "cn_04_047", "2018-01-01", 37, "1"⟩,
        "对经公证的以给付为内容并载明债务人愿意接受强制执行承诺的债权文书，债务人不履行或者履行不适当的，债权人可以依法向有管辖权的人民法院申请执行。"⟩

/-- 对一份债权文书核对公证、给付内容、强制执行承诺及履行情况。 -/
@[legal_model] structure DebtInstrument where
  certified : FactStatus
  performanceDue : FactStatus
  undertakingRecorded : FactStatus
  nonperformance : FactStatus
  improperPerformance : FactStatus

@[legal_model] def enforcement : LegalModel (DebtInstrument → FactStatus) :=
  ⟨{ source := debtText
     methods := [.literal]
     conclusion := "公证、以给付为内容及明载自愿接受强制执行承诺须兼具，不履行与不适当履行择一。"
     scopeNote := "仅查债权人向有管辖权法院申请执行的本款条件。未核执行证书、其他材料、受理或执行结果。"
     externalFacts := ["文书是否公证、是否以给付为内容、是否载明债务人承诺，两种履行障碍分别核定。"] },
   fun d => (d.certified.and (d.performanceDue.and d.undertakingRecorded)).and
     (d.nonperformance.or d.improperPerformance)⟩

theorem enforcement_iff (d : DebtInstrument) :
    enforcement.expected d = .established ↔
      (d.certified = .established ∧ d.performanceDue = .established ∧
        d.undertakingRecorded = .established) ∧
      (d.nonperformance = .established ∨ d.improperPerformance = .established) := by
  simp only [enforcement, FactStatus.and_eq_established_iff]
  cases d.nonperformance <;> cases d.improperPerformance <;> simp [FactStatus.or]

theorem undertaking_required (a b : FactStatus) :
    enforcement.expected ⟨.established, .established, .negated, a, b⟩ = .negated := by rfl

theorem improper_performance (a : FactStatus) :
    enforcement.expected ⟨.established, .established, .established, a, .established⟩ =
      .established := by cases a <;> rfl

@[legal_source] def refusalText : LawSource.SourceText :=
  ⟨⟨.registered "cn_04_047", "2018-01-01", 37, "2"⟩,
        "前款规定的债权文书确有错误的，人民法院裁定不予执行，并将裁定书送达双方当事人和公证机构。"⟩

/-- 在本条所指债权文书的执行审查中，确有错误是独立核定的法律事实。 -/
@[legal_model] def refusal : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := refusalText
     methods := [.literal, .systematic]
     supporting := [⟨debtText, .relatedProvision, "限定前款文书的执行审查。"⟩]
     conclusion := "法院在该范围内确认文书确有错误，应裁定不予执行。"
     scopeNote := "只输出裁定义务。程序适用与错误认定须结合执行规范，不以当事人主张代替。"
     externalFacts := ["案件是否进入前款文书的相应审查范围，法院是否确认本款所指错误。"] },
   fun inReview errorFound => inReview.and errorFound⟩

theorem independent_checks (e : FactStatus) :
    enforcement.expected ⟨.established, .established, .established, .established, .negated⟩ =
      .established ∧ refusal.expected .established e = e := by cases e <;> decide

@[legal_model] def service :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := refusalText
     methods := [.literal]
     conclusion := "核验不予执行裁定已经作出并送达债权人、债务人和公证机构，任一对象不可替代。"
     scopeNote := "所查对象为裁定书。应当裁定不表明已有裁定。"
     externalFacts := ["已有裁定，向双方及公证机构分别送达的事实。"] },
   fun ruled creditor debtor office => ruled.and (creditor.and (debtor.and office))⟩

theorem full_service (r c d o : FactStatus) :
    service.expected r c d o = .established ↔
      r = .established ∧ c = .established ∧ d = .established ∧ o = .established := by
  simp only [service, FactStatus.and_eq_established_iff]

theorem parties_only (r : FactStatus) :
    service.expected r .established .established .negated = .negated := by cases r <;> rfl

@[legal_model] def formRequirement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_047", "2018-01-01", 38, "1"⟩,
        "法律、行政法规规定未经公证的事项不具有法律效力的，依照其规定。"⟩
     methods := [.literal]
     conclusion := "须存在适用的法律或行政法规直接规定未经公证无效力，再查欠缺公证。"
     scopeNote := "输出本条转致的无效力情形。无此情形不表示事项有效。"
     externalFacts := ["适用法律和行政法规是否分别作此规定，该事项是否已经公证。"] },
   fun statute regulation certified => (statute.or regulation).and certified.not⟩

theorem no_general_invalidity (n : FactStatus) :
    formRequirement.expected .negated .negated n = .negated := by rfl

theorem regulation_suffices (s : FactStatus) :
    formRequirement.expected s .established .negated = .established ∧
    formRequirement.expected s .established .established = .negated := by cases s <;> decide

@[legal_source] def reviewText : LawSource.SourceText :=
  ⟨⟨.registered "cn_04_047", "2018-01-01", 39, "1"⟩,
        "当事人、公证事项的利害关系人认为公证书有错误的，可以向出具该公证书的公证机构提出复查。公证书的内容违法或者与事实不符的，公证机构应当撤销该公证书并予以公告，该公证书自始无效；公证书有其他错误的，公证机构应当予以更正。"⟩

/-- 当事人与公证事项利害关系人分别查明。两种身份可以兼具。 -/
@[legal_model] structure Claimant where
  party : FactStatus
  interested : FactStatus

@[legal_model] def reviewRequest : LegalModel (Claimant → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := reviewText
     methods := [.literal]
     conclusion := "两种身份具一、认为有错、指向原出证机构，具备本条申请复查的主体、事由和对象条件。"
     scopeNote := "错误无需在申请前已被证实。复查申请期限和材料另核。"
     externalFacts := ["当事人及利害关系人身份、申请人认为有错、受请求机构是否为原出证机构。"] },
   fun who alleges issuer => (who.party.or who.interested).and (alleges.and issuer)⟩

theorem review_iff (c : Claimant) (a i : FactStatus) :
    reviewRequest.expected c a i = .established ↔
      (c.party = .established ∨ c.interested = .established) ∧
      a = .established ∧ i = .established := by
  simp only [reviewRequest, FactStatus.and_eq_established_iff]
  cases c.party <;> cases c.interested <;> simp [FactStatus.or]

theorem wrong_office (c : Claimant) (a : FactStatus) :
    reviewRequest.expected c a .negated = .negated := by
  change (c.party.or c.interested).and (a.and .negated) = _
  cases c.party.or c.interested <;> cases a <;> rfl

/-- 整份证书层面的两条路径。第一项为应撤销并公告，第二项为仅更正。 -/
@[legal_model] def correction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := reviewText
     methods := [.literal, .systematic]
     conclusion := "基本内容违法或与事实不符须撤销并公告，证书自始无效。仅有其他可更正错误时应更正。"
     scopeNote := "以整份证书为单位。程序规则第63条的局部瑕疵、手续补办和严重程序违法另核。"
     externalFacts := ["基本内容违法、基本内容与事实不符、其他可更正错误，各自取证。"] },
   fun illegal inaccurate other =>
     let fatal := illegal.or inaccurate
     (fatal, fatal.not.and other)⟩

theorem separate_routes (i f o : FactStatus) :
    (correction.expected i f o).1 = .established →
      (correction.expected i f o).2 = .negated := by
  cases i <;> cases f <;> cases o <;> decide

theorem correction_only (i f o : FactStatus) :
    (correction.expected i f o).2 = .established ↔
      i = .negated ∧ f = .negated ∧ o = .established := by
  cases i <;> cases f <;> cases o <;> decide

theorem unresolved_content :
    correction.expected .negated .undetermined .established = (.undetermined, .undetermined) := by decide

/-- 限单项民事权利义务争议，筛查通常直接起诉所遇的特定限制。 -/
@[legal_model] def directSuit :
    LegalModel (Claimant → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_047", "2018-01-01", 40, "1"⟩,
        "当事人、公证事项的利害关系人对公证书的内容有争议的，可以就该争议向人民法院提起民事诉讼。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨reviewText, .relatedProvision, "就公证书本身请求纠错另循复查路径。"⟩,
       ⟨⟨⟨.pending "spc-notary-civil-2020" "最高人民法院关于审理涉及公证活动相关民事案件的若干规定",
          "2021-01-01", 3, "2"⟩,
          "当事人、公证事项的利害关系人对具有强制执行效力的公证债权文书的民事权利义务有争议直接向人民法院提起民事诉讼的，人民法院依法不予受理。但是，公证债权文书被人民法院裁定不予执行的除外。"⟩,
         .authoritativeInterpretation, "2020年修正，核对通常直接起诉限制和已裁定不予执行的例外。"⟩]
     conclusion := "就所公证权利义务的一般直接起诉，核对主体及争议，具有强制执行效力的公证债权文书另查不予执行裁定。"
     scopeNote := "限司法解释第3条的一般筛查。仅请求变更、撤销或确认公证书无效的诉请不属实体争议。执行规定第7、8、22条等专门路径另核。"
     externalFacts := ["身份、实体权利义务争议、文书强制执行效力及法院实际不予执行裁定。"] },
   fun c merits enforceable ruled =>
     (c.party.or c.interested).and (merits.and (enforceable.not.or ruled))⟩

theorem ruling_exception (r : FactStatus) :
    directSuit.expected ⟨.negated, .established⟩ .established .established r = r := by
  cases r <;> rfl

theorem document_challenge (c : Claimant) (e r : FactStatus) :
    directSuit.expected c .negated e r = .negated := by
  change (c.party.or c.interested).and (FactStatus.negated.and _) = _
  cases c.party.or c.interested <;> rfl

theorem distinct_remedies :
    let c : Claimant := ⟨.established, .negated⟩
    reviewRequest.expected c .established .established = .established ∧
      directSuit.expected c .negated .negated .negated = .negated ∧
      directSuit.expected c .established .negated .negated = .established := by decide

end CnLaw.Semantics.Notarization.EffectsAndReview
