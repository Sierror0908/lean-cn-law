import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 仲裁法第42–49条 · 组庭、书面披露与回避
2025-09-12修订，2026-03-01施行。https://legalinfo.moj.gov.cn/pub/sfbzhfx/zt/2025nzt0120/xcgvxxddzcf/202509/t20250915_525094.html
同一境内普通机构仲裁，按双方当事人、具体仲裁员和特定回避事由取证。
不含第82、93、94条情形。组庭约定和仲裁规则的程序、期限效力另核。
-/

namespace CnLaw.Semantics.Arbitration.TribunalAndRecusal
open CnLaw CnLaw.Organization

@[legal_auxiliary "只展开三值析取的真值表，无部门法含义"]
private theorem or_pos (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值否定的真值条件"]
private theorem not_pos (x : FactStatus) :
    x.not = .established ↔ x = .negated := by
  cases x <;> decide

@[legal_model] def size : LegalModel (Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 42, "1"⟩,
       "仲裁庭可以由三名仲裁员或者一名仲裁员组成。由三名仲裁员组成的，设首席仲裁员。"⟩
     methods := [.literal]
     conclusion := "独任满足人数条件，三人庭另须设置首席，其他人数不符合。"
     scopeNote := "仅人数和三人庭设首席的要求。首席人选另查第43条。"
     externalFacts := ["已核实的仲裁员人数、三人庭有无首席。"] },
   fun n chair => if n = 1 then .established else if n = 3 then chair else .negated⟩

theorem size_iff (n : Nat) (c : FactStatus) :
    size.expected n c = .established ↔ n = 1 ∨ (n = 3 ∧ c = .established) := by
  by_cases h : n = 1
  · simp [size, h]
  · by_cases t : n = 3 <;> simp [size, h, t]

theorem count_edges :
    size.expected 0 .negated = .negated ∧ size.expected 1 .undetermined = .established ∧
    size.expected 2 .established = .negated ∧ size.expected 3 .negated = .negated ∧
    size.expected 3 .undetermined = .undetermined := by decide

@[legal_source] def panel : LawSource.SourceText := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 43, "1"⟩,
       "当事人约定由三名仲裁员组成仲裁庭的，应当各自选定或者各自委托仲裁机构主任按照仲裁规则确定的程序指定一名仲裁员；第三名仲裁员由当事人共同选定，也可以由当事人共同委托仲裁机构主任按照仲裁规则确定的程序指定。当事人约定第三名仲裁员由其各自选定的仲裁员共同选定的，从其约定。第三名仲裁员是首席仲裁员。"⟩

/-- 已约定独任，或三人庭中前两名的各自选定或委托指定已经核实。
普通路径的共同委托包含主任依规则实际指定，特别路径专指双方各自选定的仲裁员共同选定。 -/
@[legal_model] structure Selection where
  partiesJointly : FactStatus
  jointlyEntrustedDirector : FactStatus
  specialAgreement : FactStatus
  selectedByPair : FactStatus
  thirdIsChair : FactStatus

/-- 第一个输出供已约定独任时使用，第二个供已约定三人庭时使用。 -/
@[legal_model] def selection : LegalModel (Selection → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 43, "2"⟩,
       "当事人约定由一名仲裁员成立仲裁庭的，仲裁员由当事人共同选定，也可以由当事人共同委托仲裁机构主任按照仲裁规则确定的程序指定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨panel, .relatedProvision, "第三名仲裁员的特别选法及首席身份。"⟩]
     conclusion := "共同选定、共同委托指定适用于独任及普通第三人选法。第三人有特别约定从其约定，并任首席。"
     scopeNote := "只核独任或第三名的约定路径。特别约定限由各自选定的两名仲裁员共同选定。第44条补位另查。"
     externalFacts := ["双方共同选定、共同委托主任按规则指定、特别约定及其履行、第三名是否首席。"] },
   fun f =>
     let usual := f.partiesJointly.or f.jointlyEntrustedDirector
     let third := match f.specialAgreement with
       | .established => f.selectedByPair
       | .negated => usual
       | .undetermined => if f.selectedByPair = usual then usual else .undetermined
     (usual, third.and f.thirdIsChair)⟩

theorem sole_iff (f : Selection) :
    (selection.expected f).1 = .established ↔
      f.partiesJointly = .established ∨ f.jointlyEntrustedDirector = .established :=
  or_pos _ _

theorem third_special_iff (f : Selection) :
    (selection.expected {f with specialAgreement := .established}).2 = .established ↔
      f.selectedByPair = .established ∧ f.thirdIsChair = .established :=
  FactStatus.and_eq_established_iff _ _

theorem third_usual_iff (f : Selection) :
    (selection.expected {f with specialAgreement := .negated}).2 = .established ↔
      (f.partiesJointly = .established ∨ f.jointlyEntrustedDirector = .established) ∧
        f.thirdIsChair = .established := by
  simp only [selection, FactStatus.and_eq_established_iff, or_pos]

theorem agreement_switch :
    (selection.expected ⟨.established, .negated, .established, .negated, .established⟩).2 =
      .negated ∧
    (selection.expected ⟨.established, .negated, .negated, .negated, .established⟩).2 =
      .established ∧
    (selection.expected ⟨.established, .negated, .undetermined, .negated, .established⟩).2 =
      .undetermined := by decide

/-- 两项判断分别针对组成方式及所需人选各自的规则期限。未到期且未完成记待定。 -/
@[legal_model] def fallback : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 44, "1"⟩,
       "当事人没有在仲裁规则规定的期限内约定仲裁庭的组成方式或者选定仲裁员的，由仲裁机构主任按照仲裁规则确定的程序确定或者指定。"⟩
     methods := [.literal]
     conclusion := "组成方式未按期约定、仲裁员未按期选定，分别触发主任按规则确定方式、指定人选。"
     scopeNote := "只判断补位事由。不得用一名仲裁员未按期选定推翻已经按期约定的组成方式。"
     externalFacts := ["组成方式是否在期限内约定、该席位是否在期限内选定。"] },
   fun agreed selected => (agreed.not, selected.not)⟩

theorem fallback_iff (a s : FactStatus) :
    ((fallback.expected a s).1 = .established ↔ a = .negated) ∧
    ((fallback.expected a s).2 = .established ↔ s = .negated) := ⟨not_pos a, not_pos s⟩

theorem vacancy_only :
    fallback.expected .established .negated = (.negated, .established) ∧
    fallback.expected .established .undetermined = (.negated, .undetermined) := by decide

@[legal_source] def notice : LawSource.SourceText := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 45, "2"⟩,
       "仲裁机构应当将仲裁员书面披露情况、仲裁庭的组成情况书面通知当事人。"⟩

/-- 核查时点的仲裁员书面披露与机构书面通知是两个方向的义务。
机构部分按实际披露情况核实，披露不完整的责任不自动归给机构。 -/
@[legal_model] def disclosure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 45, "1"⟩,
       "仲裁员存在可能导致当事人对其独立性、公正性产生合理怀疑情形的，该仲裁员应当及时向仲裁机构书面披露。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨notice, .relatedProvision, "向当事人书面通知的两类内容。"⟩]
     conclusion := "可能产生合理怀疑须及时书面披露。分别输出仲裁员披露失当、机构书面通知两项均齐备。"
     scopeNote := "已到相应核查节点。合理怀疑风险与第46条具体回避事由分别认定。"
     externalFacts := ["独立性或公正性合理怀疑风险、及时书面披露、向当事人书面通知披露情况及组庭情况。"] },
   fun doubts reported disclosedToParties compositionToParties =>
     (doubts.and reported.not, disclosedToParties.and compositionToParties)⟩

theorem disclosure_iff (d r n c : FactStatus) :
    ((disclosure.expected d r n c).1 = .established ↔ d = .established ∧ r = .negated) ∧
    ((disclosure.expected d r n c).2 = .established ↔ n = .established ∧ c = .established) := by
  simp only [disclosure, FactStatus.and_eq_established_iff, not_pos, iff_self, and_self]

theorem incomplete_forwarding :
    disclosure.expected .established .established .established .negated = (.negated, .negated) ∧
    disclosure.expected .established .undetermined .undetermined .established =
      (.undetermined, .undetermined) := by decide

@[legal_source] def identity : LawSource.SourceText := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 46, "1.1"⟩,
       "（一）是本案当事人、代理人，或者当事人、代理人的近亲属；"⟩

@[legal_source] def interest : LawSource.SourceText := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 46, "1.2"⟩,
       "（二）与本案有利害关系；"⟩

@[legal_source] def relation : LawSource.SourceText := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 46, "1.3"⟩,
       "（三）与本案当事人、代理人有其他关系，可能影响公正仲裁；"⟩

@[legal_source] def conduct : LawSource.SourceText := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 46, "1.4"⟩,
       "（四）私自会见当事人、代理人，或者接受当事人、代理人的请客送礼。"⟩

/-- 关系和接触对象均包括当事人与代理人。第三项须再查可能影响公正仲裁。 -/
@[legal_model] structure Grounds where
  partyOrAgent : FactStatus
  closeRelative : FactStatus
  interested : FactStatus
  otherRelation : FactStatus
  mayAffectFairness : FactStatus
  privateMeeting : FactStatus
  hospitalityOrGifts : FactStatus

@[legal_model] def recusal : LegalModel (Grounds → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 46, "1"⟩,
       "仲裁员有下列情形之一的，必须回避，当事人也有权提出回避申请："⟩
     methods := [.literal]
     supporting := [⟨identity, .relatedProvision, "当事人、代理人或其近亲属。"⟩,
       ⟨interest, .relatedProvision, "本案利害关系。"⟩,
       ⟨relation, .relatedProvision, "其他关系与影响可能并存。"⟩,
       ⟨conduct, .relatedProvision, "私会或接受请客送礼。"⟩]
     conclusion := "任一事由成立即须回避，当事人有权申请，不以未披露或已提出申请为必要条件。"
     scopeNote := "仅第46条事由，不判断第50条严重情节、除名或其他特别规则。"
     externalFacts := ["身份、亲属、利害关系、其他关系及其影响可能、私自会见、接受请客送礼。"] },
   fun g => (g.partyOrAgent.or g.closeRelative).or (g.interested.or
     ((g.otherRelation.and g.mayAffectFairness).or (g.privateMeeting.or g.hospitalityOrGifts)))⟩

theorem recusal_iff (g : Grounds) :
    recusal.expected g = .established ↔
      (g.partyOrAgent = .established ∨ g.closeRelative = .established) ∨
      g.interested = .established ∨
      (g.otherRelation = .established ∧ g.mayAffectFairness = .established) ∨
      g.privateMeeting = .established ∨ g.hospitalityOrGifts = .established := by
  simp only [recusal, or_pos, FactStatus.and_eq_established_iff]

theorem private_meeting_suffices (g : Grounds) :
    recusal.expected {g with privateMeeting := .established} = .established :=
  (recusal_iff _).mpr (.inr (.inr (.inr (.inl rfl))))

theorem disclosure_and_recusal :
    (disclosure.expected .established .established .established .established).1 = .negated ∧
    recusal.expected ⟨.negated, .established, .negated, .negated, .negated, .negated, .negated⟩ =
      .established ∧
    recusal.expected ⟨.negated, .negated, .negated, .established, .undetermined, .negated, .negated⟩ =
      .undetermined := by decide

/-- 已有开庭程序，理由在申请时已知。首次开庭后才知是对同一事由的独立时间判断。 -/
@[legal_model] def challenge :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 47, "1"⟩,
       "当事人提出回避申请，应当说明理由，在首次开庭前提出。回避事由在首次开庭后知道的，可以在最后一次开庭终结前提出。"⟩
     methods := [.literal]
     conclusion := "申请须说明理由。首次开庭前提出，或首次开庭后才知道事由并在末次开庭终结前提出。"
     scopeNote := "限有开庭的案件，严格区分终结前与终结时。首次开庭中才知的时间定性如未明确则保留待定。"
     externalFacts := ["已说明理由、首次开庭前提出、首次开庭后才知、最后一次开庭终结前提出，时序一致。"] },
   fun reasons early learnedLater beforeClose => reasons.and (early.or (learnedLater.and beforeClose))⟩

theorem challenge_iff (r e l c : FactStatus) :
    challenge.expected r e l c = .established ↔
      r = .established ∧ (e = .established ∨ l = .established ∧ c = .established) := by
  simp only [challenge, FactStatus.and_eq_established_iff, or_pos]

theorem later_knowledge :
    challenge.expected .established .negated .established .established = .established ∧
    challenge.expected .established .negated .negated .established = .negated ∧
    challenge.expected .established .negated .established .negated = .negated ∧
    challenge.expected .negated .established .negated .established = .negated := by decide

/-- 核对决定主体，首参指被申请回避的仲裁员本人是否为仲裁机构主任。 -/
@[legal_model] def decider : LegalModel (Bool → Bool → Bool → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 48, "1"⟩,
       "仲裁员是否回避，由仲裁机构主任决定；仲裁机构主任担任仲裁员时，其是否回避由仲裁机构的其他组成人员集体决定。"⟩
     methods := [.literal]
     conclusion := "通常由主任决定，主任本人担任仲裁员且被审查是否回避时改由其他组成人员集体决定。"
     scopeNote := "输入已确认身份、主任作决定与其他组成人员集体作决定两个事实。"
     externalFacts := ["被审查者是否为主任、实际决定主体。"] },
   fun director byDirector byOthers => if director then byOthers else byDirector⟩

theorem self_decision_excluded :
    decider.expected true true false = false ∧ decider.expected true false true = true ∧
    decider.expected false true false = true := by decide

@[legal_source] def restart : LawSource.SourceText := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 49, "2"⟩,
       "因回避而重新选定或者指定仲裁员后，当事人可以请求已进行的仲裁程序重新进行，是否准许，由仲裁庭决定；仲裁庭也可以自行决定已进行的仲裁程序是否重新进行。"⟩

/-- 重新选定或指定的义务和已进行程序的重行裁量分开计算。 -/
@[legal_model] def replacement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_004", "2026-03-01", .ordinary 49, "1"⟩,
       "仲裁员因回避或者其他原因不能履行职责的，应当依照本法规定重新选定或者指定仲裁员。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨restart, .relatedProvision, "因回避已补选或指定后，当事人可请求，仲裁庭亦可自行决定。"⟩]
     conclusion := "因回避或其他原因不能履职均触发更换。第2款重行路径限因回避且已完成更换，再查仲裁庭决定。"
     scopeNote := "第一项表示有更换事由，第二项表示依第2款已决定重行。请求本身不等于准许，未请求也可自行决定。"
     externalFacts := ["因回避不能履职、因其他原因不能履职、已重新选定或指定、仲裁庭准许或自行决定重行。"] },
   fun recused other replaced approved =>
     (recused.or other, recused.and (replaced.and approved))⟩

theorem replacement_iff (r o p a : FactStatus) :
    ((replacement.expected r o p a).1 = .established ↔ r = .established ∨ o = .established) ∧
    ((replacement.expected r o p a).2 = .established ↔
      r = .established ∧ p = .established ∧ a = .established) := by
  simp only [replacement, or_pos, FactStatus.and_eq_established_iff, iff_self, and_self]

theorem no_automatic_restart :
    replacement.expected .established .negated .established .undetermined =
      (.established, .undetermined) ∧
    replacement.expected .established .negated .established .negated = (.established, .negated) ∧
    replacement.expected .negated .established .established .undetermined =
      (.established, .negated) := by decide

end CnLaw.Semantics.Arbitration.TribunalAndRecusal
