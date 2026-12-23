import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.VotingThreshold
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国各级人民代表大会常务委员会监督法》联名提案与后续程序
2024-11-08 修正施行。第51至54条查质询，第56、57、59条查调查，第61、62条查撤职。
https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3737349.html

每次核同一案件同一程序环节。人数对依次为基数和其中符合条件的人数，按人去重。
未核实、主体不适格或资料冲突时输入 none 或未定。单项否定只表示该项标准不满足。
-/

namespace CnLaw.Semantics.StandingSupervision
open CnLaw CnLaw.Organization CnLaw.VotingThreshold
open CnLaw.Semantics.OrganizationAuthority

/-- 拒绝空基数及子集人数越界。 -/
@[legal_auxiliary "校验非空有限集合与子集的基数，传入比较函数"] def checked
    (test : Nat → Nat → Bool) : Option (Nat × Nat) → FactStatus
  | none => .undetermined
  | some (base, count) =>
    if base = 0 ∨ base < count then .undetermined else .ofBool (test count base)

@[legal_auxiliary "保留输入校验失败状态，再合取其他条件"] def combine
    (result other : FactStatus) : FactStatus :=
  match result with
  | .undetermined => .undetermined
  | r => r.and other

@[legal_auxiliary "三值合取的成立条件"] private theorem combine_iff (r o : FactStatus) :
    combine r o = .established ↔ r = .established ∧ o = .established := by
  cases r <;> cases o <;> decide

@[legal_auxiliary "有限集合计数校验的通用规格"] private theorem checked_iff (test : Nat → Nat → Bool)
    (t n : Nat) : checked test (some (t,n)) = .established ↔
      0 < t ∧ n ≤ t ∧ test n t = true := by
  rw [checked]
  split
  · simp only [reduceCtorEq, false_iff]
    omega
  · cases test n t <;> simp [FactStatus.ofBool] <;> omega

/-- 第51条按同一联名下限归组，中间一组仅含原文明列的五类地方。 -/
@[legal_model, legal_non_action] inductive Band where
  | national | listedLocal | county
  deriving DecidableEq, Repr

@[legal_model] def minima :
    LegalModel (List (Band × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 51, "1"⟩,
       "全国人民代表大会常务委员会组成人员十人以上联名，省、自治区、直辖市、自治州、设区的市人民代表大会常务委员会组成人员五人以上联名，县级人民代表大会常务委员会组成人员三人以上联名"⟩
     methods := [.literal]
     conclusion := "按联名者所属常委会分组，以上含本数。"
     scopeNote := "只列人数下限，不决定质询对象是否适格。"
     externalFacts := ["本级常委会类别及联名者资格。"] },
   [(.national, 10), (.listedLocal, 5), (.county, 3)]⟩

@[legal_model] def minimaMapping : LegalModel.EnumerationMapping minima :=
  { entries := [
      ("全国人民代表大会常务委员会组成人员十人以上联名", [(.national, 10)]),
      ("省、自治区、直辖市、自治州、设区的市人民代表大会常务委员会组成人员五人以上联名", [(.listedLocal, 5)]),
      ("县级人民代表大会常务委员会组成人员三人以上联名", [(.county, 3)])] }

@[legal_model, legal_organization_use] def nationalRef : OrganizationReferences minimaMapping :=
  ⟨fun
    | (.national, _) => some (.organization npcscIdentity.expected)
    | _ => none⟩

@[legal_model] def question :
    LegalModel (Option Band → Option (Nat × Nat) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 51, "1"⟩,
       "全国人民代表大会常务委员会组成人员十人以上联名，省、自治区、直辖市、自治州、设区的市人民代表大会常务委员会组成人员五人以上联名，县级人民代表大会常务委员会组成人员三人以上联名，可以向常务委员会书面提出对本级人民政府及其部门和监察委员会、人民法院、人民检察院的质询案。"⟩
     methods := [.literal]
     conclusion := "书面提出与本级联名人数须同时满足。"
     scopeNote := "仅核人数和形式。对象范围及第二款内容另查。"
     externalFacts := ["层级、全体和联名人数、是否书面向常委会提出。"] },
   fun band counts written =>
     match band.bind (fun b => minima.expected.lookup b) with
     | none => .undetermined
     | some k => combine (checked (fun n _ => decide (k ≤ n)) counts) written⟩

theorem question_iff (b : Band) (t n : Nat) (w : FactStatus) :
    question.expected (some b) (some (t,n)) w = .established ↔
      n ≤ t ∧ (match b with | .national => 10 | .listedLocal => 5 | .county => 3) ≤ n ∧
      w = .established := by
  cases b <;> cases w <;> simp [question, minima, List.lookup, show (Band.listedLocal == Band.national) = false by decide,
    show (Band.county == Band.national) = false by decide,
    show (Band.county == Band.listedLocal) = false by decide, combine_iff, checked_iff] <;> omega

theorem question_unknown (b : Option Band) (x : Option (Nat × Nat)) (w : FactStatus) :
    question.expected none x w = .undetermined ∧
    question.expected b none w = .undetermined := by
  cases b with
  | none => exact ⟨rfl,rfl⟩
  | some b => cases b <;> exact ⟨rfl,rfl⟩

/-- 答复形式兼记口头答复会场。 -/
@[legal_model, legal_non_action] inductive Forum where
  | standing | special | written
  deriving DecidableEq, Repr

@[legal_model] def forums :
    LegalModel (List Forum) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 52, "2"⟩,
       "委员长会议或者主任会议可以决定由受质询机关在常务委员会会议上或者有关专门委员会会议上口头答复，或者由受质询机关书面答复。"⟩
     methods := [.literal]
     conclusion := "口头答复区分两种会场，书面答复不附会场条件。"
     scopeNote := "只列可决定的答复形式。"
     externalFacts := ["由委员长会议或者主任会议决定的形式。"] },
   [.standing, .special, .written]⟩

@[legal_model] def forumsMapping : LegalModel.EnumerationMapping forums :=
  { entries := [("常务委员会会议上", [.standing]), ("有关专门委员会会议上口头答复", [.special]),
                ("书面答复", [.written])] }

@[legal_model] def participation :
    LegalModel (Option Forum → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 52, "2"⟩,
       "在专门委员会会议上答复的，提质询案的常务委员会组成人员有权列席会议，发表意见。"⟩
     methods := [.literal]
     conclusion := "在专门委员会会议上答复时，提案成员有权列席并发表意见。"
     scopeNote := "仅判断本句赋权条件，其他参会依据另查。"
     externalFacts := ["实际答复场合、是否为提案成员。"] },
   fun venue proposer => match venue with
     | none => .undetermined
     | some v => (.ofBool (forums.expected.contains v && v == .special) : FactStatus).and proposer⟩

theorem special_right (v : Option Forum) (p : FactStatus) :
    participation.expected v p = .established ↔ v = some .special ∧ p = .established := by
  cases v with
  | none => cases p <;> decide
  | some v => cases v <;> cases p <;> decide

@[legal_model] def reply :
    LegalModel (Option Forum → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 54, "1"⟩,
       "质询案以口头答复的，由受质询机关的负责人到会答复。质询案以书面答复的，由受质询机关的负责人签署。"⟩
     methods := [.literal]
     conclusion := "两个口头场合均查负责人到会答复，书面只查负责人签署。"
     scopeNote := "仅核受质询机关的负责人手续，不推断答复内容正确。"
     externalFacts := ["实际形式、负责人到会答复、负责人签署。"] },
   fun venue attended signed => match venue with
     | none => .undetermined
     | some .written => signed
     | some .standing | some .special => attended⟩

theorem reply_forms (a s : FactStatus) :
    reply.expected (some .standing) a s = a ∧ reply.expected (some .special) a s = a ∧
    reply.expected (some .written) a s = s ∧ reply.expected none a s = .undetermined ∧
    participation.expected none a = .undetermined := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- 两个输出依次为可提出要求、再答复程序条件已齐。 -/
@[legal_model] def repeatReply :
    LegalModel (Option (Nat × Nat) → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 53, "1"⟩,
       "提质询案的常务委员会组成人员的过半数对受质询机关的答复不满意的，可以提出要求，经委员长会议或者主任会议决定，由受质询机关再作答复。"⟩
     methods := [.literal]
     conclusion := "过半数严格超过提案成员的一半。还须提出要求并经会议决定才进入再答复。"
     scopeNote := "只核本条程序，决定是否作出不由票数推定。"
     externalFacts := ["提案人数及其中不满意人数、已提出要求、委员长会议或者主任会议随后决定再答复。"] },
   fun counts requested decided =>
     let majority := checked strictHalf.meets counts
     (majority, combine majority (requested.and decided))⟩

theorem repeat_iff (t n : Nat) (r d : FactStatus) :
    (repeatReply.expected (some (t,n)) r d).2 = .established ↔
      n ≤ t ∧ t < 2*n ∧ r = .established ∧ d = .established := by
  cases r <;> cases d <;> simp [repeatReply, combine_iff, checked_iff, strictHalf, RatioThreshold.meets,
    FactStatus.and_eq_established_iff] <;> omega

theorem request_only (k : Nat) (h : 0 < k) :
    repeatReply.expected (some (2*k,k)) .established .established = (.negated,.negated) ∧
    repeatReply.expected (some (2*k,k+1)) .established .negated = (.established,.negated) := by
  have a : ¬ (2*k = 0 ∨ 2*k < k) := by omega
  have b : ¬ (2*k = 0 ∨ 2*k < k+1) := by omega
  have c : 2*k < 2*(k+1) := by omega
  simp [repeatReply, checked, a, b, strictHalf, RatioThreshold.meets, c]
  <;> decide

/-! ## 调查提议、成员回避与报告 -/

@[legal_model] def inquiry :
    LegalModel (Option (Nat × Nat) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 56, "2"⟩,
       "五分之一以上常务委员会组成人员书面联名，可以向本级人民代表大会常务委员会提议组织关于特定问题的调查委员会，由委员长会议或者主任会议决定提请常务委员会审议，或者先交有关的专门委员会审议、提出报告，再决定提请常务委员会审议。"⟩
     methods := [.literal]
     conclusion := "以全体组成人员为基数，五分之一以上含等号，且须书面联名。"
     scopeNote := "只核成员提议资格，第一款会议提议另行适用。提议不等于成立调查委员会。"
     externalFacts := ["全体人数、联名人数、是否向本级常委会书面联名。"] },
   fun counts written =>
     combine (checked (RatioThreshold.meets ⟨1,5,.atLeast⟩) counts) written⟩

theorem inquiry_iff (t n : Nat) (w : FactStatus) :
    inquiry.expected (some (t,n)) w = .established ↔
      0 < t ∧ n ≤ t ∧ t ≤ 5*n ∧ w = .established := by
  simp [inquiry, combine_iff, checked_iff, RatioThreshold.meets, and_assoc]

@[legal_model] def referral :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 56, "2"⟩,
       "五分之一以上常务委员会组成人员书面联名，可以向本级人民代表大会常务委员会提议组织关于特定问题的调查委员会，由委员长会议或者主任会议决定提请常务委员会审议，或者先交有关的专门委员会审议、提出报告，再决定提请常务委员会审议。"⟩
     methods := [.literal]
     conclusion := "直接决定提请审议，或先由有关专门委员会审议并提出报告，再决定提请审议。"
     scopeNote := "核对已具备联名提议条件后的提请路径，不推定常委会必须组织调查。"
     externalFacts := ["委员长会议或主任会议直接决定提请、交专门委员会审议、其后提出报告、报告后再决定提请。"] },
   fun direct reviewed reported decided =>
     direct.or (reviewed.and (reported.and decided))⟩

theorem referral_paths (d r f a : FactStatus) :
    referral.expected d r f a = .established ↔
      d = .established ∨ (r = .established ∧ f = .established ∧ a = .established) := by
  cases d <;> cases r <;> cases f <;> cases a <;> decide

@[legal_model] def membership :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 57, "1"⟩,
       "调查委员会由主任委员、副主任委员和委员组成，由委员长会议或者主任会议在本级人民代表大会常务委员会组成人员和本级人民代表大会代表中提名，提请常务委员会审议通过。调查委员会可以聘请有关专家参加调查工作。"⟩
     methods := [.literal]
     conclusion := "提名来自本级常委会组成人员或本级人大代表，须由法定会议提名并经常委会审议通过。"
     scopeNote := "仅查拟任成员的来源与产生程序，不以聘请专家替代成员资格。"
     externalFacts := ["本级常委会成员身份、本级人大代表身份、委员长会议或主任会议提名、其后常委会审议通过。"] },
   fun member deputy nominated approved => (member.or deputy).and (nominated.and approved)⟩

@[legal_model] def admission :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 57, "2"⟩,
       "与调查的问题有利害关系的常务委员会组成人员和其他人员不得参加调查委员会。"⟩
     methods := [.literal]
     conclusion := "利害关系排除参加资格，提名和审议通过不能解除禁止。"
     scopeNote := "合并核对成员产生手续与回避，不判断专家参加调查工作的资格。"
     supporting := [⟨membership.reading.source, .relatedProvision, "第一款规定的产生程序。"⟩]
     externalFacts := ["人员来源、提名、审议通过及与所调查问题的利害关系。"] },
   fun member deputy nominated approved interest =>
     (membership.expected member deputy nominated approved).and interest.not⟩

theorem admission_iff (e d n a i : FactStatus) :
    admission.expected e d n a i = .established ↔
      (e = .established ∨ d = .established) ∧ n = .established ∧ a = .established ∧ i = .negated := by
  cases e <;> cases d <;> cases i <;>
    simp [admission, membership, FactStatus.and_eq_established_iff, FactStatus.not, FactStatus.or]

theorem interest_bars (e d n a : FactStatus) :
    admission.expected e d n a .established = .negated := by
  cases e <;> cases d <;> cases n <;> cases a <;> decide

@[legal_model] def report :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 59, "1"⟩,
       "调查委员会应当向产生它的常务委员会提出调查报告。常务委员会根据报告，可以作出相应的决议、决定。"⟩
     methods := [.literal]
     conclusion := "报告须向产生该委员会的常委会提出。另核该常委会是否随后根据报告作出相应决议或决定。"
     scopeNote := "第二项核对实际遵循该路径，不把作出决议或决定解释为义务。"
     externalFacts := ["已提出调查报告、收件者系产生机关、该机关随后据此作出决议或决定。"] },
   fun filed correct relied =>
     let delivered := filed.and correct
     (delivered, delivered.and relied)⟩

theorem report_path (f c r : FactStatus) :
    (report.expected f c r).2 = .established ↔
      f = .established ∧ c = .established ∧ r = .established := by
  simp [report, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 地方常委会的联名撤职案 -/

@[legal_model] def removal :
    LegalModel (FactStatus → Option (Nat × Nat) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 61, "3"⟩,
       "县级以上地方各级人民代表大会常务委员会五分之一以上的组成人员书面联名，可以向常务委员会提出对本法第六十条所列国家机关工作人员的撤职案，由主任会议决定是否提请常务委员会会议审议；或者由主任会议提议，经全体会议决定，组织调查委员会，由以后的常务委员会会议根据调查委员会的报告审议决定。"⟩
     methods := [.literal]
     conclusion := "县级以上地方常委会成员书面联名也用五分之一，另核第六十条对象。"
     scopeNote := "仅判断第三款提出条件。主体不符不对其他提案渠道作否定判断。"
     externalFacts := ["本级县级以上地方常委会成员资格、全体及联名人数、书面联名、对象属于第六十条。"] },
   fun localMembers counts written covered =>
     match localMembers with
     | .established => combine (checked (RatioThreshold.meets ⟨1,5,.atLeast⟩) counts)
         (written.and covered)
     | _ => .undetermined⟩

theorem removal_iff (l : FactStatus) (t n : Nat) (w c : FactStatus) :
    removal.expected l (some (t,n)) w c = .established ↔
      l = .established ∧ 0 < t ∧ n ≤ t ∧ t ≤ 5*n ∧ w = .established ∧ c = .established := by
  cases l <;> simp [removal, combine_iff, checked_iff, RatioThreshold.meets,
    FactStatus.and_eq_established_iff, and_assoc]

theorem outside_local (l : FactStatus) (h : l ≠ .established)
    (counts : Option (Nat × Nat)) (w c : FactStatus) :
    removal.expected l counts w c = .undetermined := by
  cases l <;> simp_all [removal]

/-- 以会议序号比较全体会议决定组织调查与据报告审议决定的先后。 -/
@[legal_model] def laterReview :
    LegalModel (FactStatus → FactStatus → Option (Nat × Nat) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 61, "3"⟩,
       "县级以上地方各级人民代表大会常务委员会五分之一以上的组成人员书面联名，可以向常务委员会提出对本法第六十条所列国家机关工作人员的撤职案，由主任会议决定是否提请常务委员会会议审议；或者由主任会议提议，经全体会议决定，组织调查委员会，由以后的常务委员会会议根据调查委员会的报告审议决定。"⟩
     methods := [.literal]
     conclusion := "调查路径须主任会议提议、全体会议决定组织调查，再由以后会议据报告审议决定。"
     scopeNote := "仅查已提出的联名撤职案走调查路径的手续。主任会议直接决定是否提请审议另查。"
     externalFacts := ["主任会议提议、全体会议随后决定组织调查、两次会议序号、审议决定以调查报告为据。"] },
   fun proposed ordered sessions based =>
     match sessions with
     | none => .undetermined
     | some (first,last) =>
       (FactStatus.ofBool (decide (first < last))).and (proposed.and (ordered.and based))⟩

theorem later_iff (p o b : FactStatus) (i j : Nat) :
    laterReview.expected p o (some (i,j)) b = .established ↔
      i < j ∧ p = .established ∧ o = .established ∧ b = .established := by
  by_cases h : i < j <;> simp [laterReview, h, FactStatus.ofBool, FactStatus.and_eq_established_iff]

@[legal_model] def defence :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 62, "2"⟩,
       "撤职案在提请表决前，被提出撤职的人员有权在常务委员会会议上提出申辩意见，或者书面提出申辩意见，由主任会议决定印发常务委员会会议。"⟩
     methods := [.literal]
     conclusion := "被提撤职者在提请表决前可在会上或以书面申辩，任一渠道均可。"
     scopeNote := "核所查申辩是否在本款权利范围内。书面意见印发决定另查，不要求已印发。"
     externalFacts := ["本人身份、在提请表决前、会上申辩、书面申辩。"] },
   fun subject before meeting written =>
     match subject with
     | .established => before.and (meeting.or written)
     | _ => .undetermined⟩

theorem defence_iff (s b m w : FactStatus) :
    defence.expected s b m w = .established ↔
      s = .established ∧ b = .established ∧ (m = .established ∨ w = .established) := by
  cases s <;> cases b <;> cases m <;> cases w <;> decide

@[legal_model] def ballot :
    LegalModel (Option (Nat × Nat) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_039", "2024-11-08", 62, "3"⟩,
       "撤职案的表决采用无记名投票的方式，由常务委员会全体组成人员的过半数通过。"⟩
     methods := [.literal]
     conclusion := "无记名与全体组成人员过半数同时满足才符合表决要求，平票不足。"
     scopeNote := "仅核表决两项，不据此判断撤职实体效力或推定已保障申辩。"
     externalFacts := ["全体组成人员人数、其中赞成票数、无记名投票事实。"] },
   fun counts secret => combine (checked strictHalf.meets counts) secret⟩

theorem ballot_iff (t n : Nat) (s : FactStatus) :
    ballot.expected (some (t,n)) s = .established ↔
      n ≤ t ∧ t < 2*n ∧ s = .established := by
  cases s <;> simp [ballot, combine_iff, checked_iff, strictHalf, RatioThreshold.meets] <;> omega

/-- 相同人数，提案者过半可以要求再答复，但只占全体一半时不满足撤职表决条件。 -/
theorem different_bases (k : Nat) (h : 3 ≤ k) :
    (repeatReply.expected (some (2*k-1,k)) .negated .negated).1 = .established ∧
    ballot.expected (some (2*k,k)) .established = .negated := by
  have a : ¬ (2*k-1 = 0 ∨ 2*k-1 < k) := by omega
  have b : ¬ (2*k = 0 ∨ 2*k < k) := by omega
  have c : 2*k-1 < 2*k := by omega
  simp [repeatReply, ballot, checked, a, b, c, strictHalf, RatioThreshold.meets]
  <;> decide

theorem missing_data (x y z : FactStatus) :
    inquiry.expected none x = .undetermined ∧
    removal.expected x none y z = .undetermined ∧
    repeatReply.expected none x y = (.undetermined,.undetermined) ∧
    ballot.expected none x = .undetermined ∧
    laterReview.expected x y none z = .undetermined := by
  cases x <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem inconsistent_counts (t n : Nat) (h : t = 0 ∨ t < n) (x y : FactStatus) (b : Band) :
    question.expected (some b) (some (t,n)) x = .undetermined ∧
    inquiry.expected (some (t,n)) x = .undetermined ∧
    removal.expected .established (some (t,n)) x y = .undetermined ∧
    repeatReply.expected (some (t,n)) x y = (.undetermined,.undetermined) ∧
    ballot.expected (some (t,n)) x = .undetermined := by
  cases b <;> simp [question, minima, List.lookup, inquiry, removal, repeatReply, ballot,
    checked, h, combine] <;> rfl

/-- 同样多一人，两种联名在整五倍基数处均从不足变为满足，再增一人仍满足。 -/
theorem fifth_edges (k : Nat) (h : 0 < k) :
    ∀ n ∈ [k-1, k, k+1],
      let result := FactStatus.ofBool (decide (k ≤ n))
      inquiry.expected (some (5*k,n)) .established = result ∧
      removal.expected .established (some (5*k,n)) .established .established = result := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  have valid : ¬ (5*k = 0 ∨ 5*k < n) := by omega
  have scale : (5*k ≤ 5*n) = (k ≤ n) := propext (by omega)
  simp [inquiry, removal, checked, valid, RatioThreshold.meets, scale]
  cases decide (k ≤ n) <;> decide

example : inquiry.expected (some (31,6)) .established = .negated ∧
    inquiry.expected (some (31,7)) .established = .established := by decide

example : laterReview.expected .established .established (some (4,4)) .established =
    .negated := by decide

-- 修正后条号与款次回归，避免逻辑未变而引文位置漂移。
example :
    [minima.reading.source.provision,
     question.reading.source.provision,
     forums.reading.source.provision,
     participation.reading.source.provision,
     repeatReply.reading.source.provision,
     reply.reading.source.provision,
     inquiry.reading.source.provision,
     referral.reading.source.provision,
     membership.reading.source.provision,
     admission.reading.source.provision,
     report.reading.source.provision,
     removal.reading.source.provision,
     laterReview.reading.source.provision,
     defence.reading.source.provision,
     ballot.reading.source.provision].map (fun p => (p.article, p.paragraph)) =
    [(51,"1"), (51,"1"), (52,"2"), (52,"2"), (53,"1"), (54,"1"), (56,"2"), (56,"2"),
     (57,"1"), (57,"2"), (59,"1"), (61,"3"), (61,"3"), (62,"2"), (62,"3")] := by decide

example : nationalRef.referent (.national,10) = some (.organization npcscOrgId) := by decide

/-! ## NormVerify 法条对照投影（第51、52、53、54、56、57、59、61、62条） -/

@[legal_model, legal_non_action] inductive StandingSupervisionNormClause where
  | art51p1JointInquiryProposalRight
  | art51p2InquiryContentDuty
  | art52p1ReferInquiryForReplyAuthority
  | art52p2s1DecideReplyModeAuthority
  | art52p2s2ProposerAttendSpecialCommitteeRight
  | art52p2s3DistributeReplyReportAuthority
  | art53p1MajorityRequestFurtherReplyRight
  | art54p1s1OralReplyHeadAttendanceDuty
  | art54p1s2WrittenReplyHeadSignatureDuty
  | art56p1ChairMeetingProposeInvestigationAuthority
  | art56p2OneFifthMembersProposeInvestigationRight
  | art57p1s1InvestigationCommitteeCompositionProcedure
  | art57p1s2EngageExpertsPermission
  | art57p2InterestedPersonsRecusalProhibition
  | art59p1s1SubmitInvestigationReportDuty
  | art59p1s2MakeResolutionOnReportAuthority
  | art61p1OrgansProposeRemovalAuthority
  | art61p2DirectorMeetingProposeRemovalAuthority
  | art61p3OneFifthMembersProposeRemovalAuthority
  | art62p1RemovalContentAndMaterialsDuty
  | art62p2SubjectDefenseRight
  | art62p3SecretBallotMajorityProcedure
  deriving DecidableEq

@[legal_model] def art51p1Model : LegalModel (List StandingSupervisionNormClause) :=
  question.reading.source.literalModel
    "各级常委会组成人员按法定人数联名可以书面向常委会提出对本级一府一委两院的质询案。"
    "仅核对第51条第1款。"
    [.art51p1JointInquiryProposalRight]

@[legal_model] def art51p1Mapping : LegalModel.EnumerationMapping art51p1Model :=
  art51p1Model.mapSingleExplicit "全国人民代表大会常务委员会组成人员十人以上联名，省、自治区、直辖市、自治州、设区的市人民代表大会常务委员会组成人员五人以上联名，县级人民代表大会常务委员会组成人员三人以上联名，可以向常务委员会书面提出对本级人民政府及其部门和监察委员会、人民法院、人民检察院的质询案"
  [.art51p1JointInquiryProposalRight]

@[norm_projection] def art51p1Projection : LegalModel.EnumerationProjection art51p1Model :=
  art51p1Mapping.statement .right
    "全国人民代表大会常务委员会组成人员十人以上联名，省、自治区、直辖市、自治州、设区的市人民代表大会常务委员会组成人员五人以上联名，县级人民代表大会常务委员会组成人员三人以上联名"
    (decode := art51p1Mapping.decodeExact
      "向常务委员会书面提出对本级人民政府及其部门和监察委员会、人民法院、人民检察院的质询案"
      "全国人民代表大会常务委员会组成人员十人以上联名，省、自治区、直辖市、自治州、设区的市人民代表大会常务委员会组成人员五人以上联名，县级人民代表大会常务委员会组成人员三人以上联名，可以向常务委员会书面提出对本级人民政府及其部门和监察委员会、人民法院、人民检察院的质询案")
    (quantityConstraint := some "全国十人以上；省、自治区、直辖市、自治州、设区的市五人以上；县级三人以上")

@[legal_model] def art51p2Model : LegalModel (List StandingSupervisionNormClause) :=
  (question.reading.source.atPosition 51 "2"
    "质询案应当写明质询对象、质询的问题和内容。").literalModel
    "质询案应当写明质询对象、质询的问题和内容。"
    "仅核对第51条第2款。"
    [.art51p2InquiryContentDuty]

@[legal_model] def art51p2Mapping : LegalModel.EnumerationMapping art51p2Model :=
  art51p2Model.mapSingleExplicit "质询案应当写明质询对象、质询的问题和内容" [.art51p2InquiryContentDuty]

@[norm_projection] def art51p2Projection : LegalModel.EnumerationProjection art51p2Model :=
  art51p2Mapping.statement .duty "提出质询案的人员"
    (decode := art51p2Mapping.decodeExact
      "写明质询对象、质询的问题和内容"
      "质询案应当写明质询对象、质询的问题和内容")

@[legal_model] def art52p1Model : LegalModel (List StandingSupervisionNormClause) :=
  (forums.reading.source.atPosition 52 "1"
    "质询案由委员长会议或者主任会议决定交由受质询的机关答复。").literalModel
    "质询案由委员长会议或者主任会议决定交由受质询的机关答复。"
    "仅核对第52条第1款。"
    [.art52p1ReferInquiryForReplyAuthority]

@[legal_model] def art52p1Mapping : LegalModel.EnumerationMapping art52p1Model :=
  art52p1Model.mapSingleExplicit "质询案由委员长会议或者主任会议决定交由受质询的机关答复" [.art52p1ReferInquiryForReplyAuthority]

@[norm_projection] def art52p1Projection : LegalModel.EnumerationProjection art52p1Model :=
  art52p1Mapping.statement .authority "委员长会议或者主任会议"
    (decode := art52p1Mapping.decodeExact
      "决定将质询案交由受质询的机关答复"
      "质询案由委员长会议或者主任会议决定交由受质询的机关答复")

@[legal_model] def art52p2s1Model : LegalModel (List StandingSupervisionNormClause) :=
  forums.reading.source.literalModel
    "委员长会议或者主任会议可以决定受质询机关在常委会或专门委员会口头答复或书面答复。"
    "仅核对第52条第2款第1句。"
    [.art52p2s1DecideReplyModeAuthority]

@[legal_model] def art52p2s1Mapping : LegalModel.EnumerationMapping art52p2s1Model :=
  art52p2s1Model.mapSingleExplicit "委员长会议或者主任会议可以决定由受质询机关在常务委员会会议上或者有关专门委员会会议上口头答复，或者由受质询机关书面答复"
  [.art52p2s1DecideReplyModeAuthority]

@[norm_projection] def art52p2s1Projection : LegalModel.EnumerationProjection art52p2s1Model :=
  art52p2s1Mapping.statement .authority "委员长会议或者主任会议"
    (decode := art52p2s1Mapping.decodeExact
      "决定由受质询机关在常务委员会会议上或者有关专门委员会会议上口头答复，或者由受质询机关书面答复"
      "委员长会议或者主任会议可以决定由受质询机关在常务委员会会议上或者有关专门委员会会议上口头答复，或者由受质询机关书面答复")

@[legal_model] def art52p2s2Model : LegalModel (List StandingSupervisionNormClause) :=
  participation.reading.source.literalModel
    "在专门委员会会议上答复的，提质询案的常委会组成人员有权列席会议并发表意见。"
    "仅核对第52条第2款第2句。"
    [.art52p2s2ProposerAttendSpecialCommitteeRight]

@[legal_model] def art52p2s2Mapping : LegalModel.EnumerationMapping art52p2s2Model :=
  art52p2s2Model.mapSingleExplicit "在专门委员会会议上答复的，提质询案的常务委员会组成人员有权列席会议，发表意见"
  [.art52p2s2ProposerAttendSpecialCommitteeRight]

@[norm_projection] def art52p2s2Projection : LegalModel.EnumerationProjection art52p2s2Model :=
  art52p2s2Mapping.statement .right "提质询案的常务委员会组成人员"
    (decode := art52p2s2Mapping.decodeExact
      "列席会议，发表意见"
      "在专门委员会会议上答复的，提质询案的常务委员会组成人员有权列席会议，发表意见")
    (prerequisites := ["在专门委员会会议上答复的"])

@[legal_model] def art52p2s3Model : LegalModel (List StandingSupervisionNormClause) :=
  (forums.reading.source.atPosition 52 "2"
    "委员长会议或者主任会议认为必要时，可以将答复质询案的情况报告印发常务委员会会议。").literalModel
    "委员长会议或者主任会议认为必要时可以将答复质询案情况报告印发常委会会议。"
    "仅核对第52条第2款第3句。"
    [.art52p2s3DistributeReplyReportAuthority]

@[legal_model] def art52p2s3Mapping : LegalModel.EnumerationMapping art52p2s3Model :=
  art52p2s3Model.mapSingleExplicit "委员长会议或者主任会议认为必要时，可以将答复质询案的情况报告印发常务委员会会议"
  [.art52p2s3DistributeReplyReportAuthority]

@[norm_projection] def art52p2s3Projection : LegalModel.EnumerationProjection art52p2s3Model :=
  art52p2s3Mapping.statement .authority "委员长会议或者主任会议"
    (decode := art52p2s3Mapping.decodeExact
      "将答复质询案的情况报告印发常务委员会会议"
      "委员长会议或者主任会议认为必要时，可以将答复质询案的情况报告印发常务委员会会议")
    (prerequisites := ["认为必要时"])

@[legal_model] def art53p1Model : LegalModel (List StandingSupervisionNormClause) :=
  repeatReply.reading.source.literalModel
    "提质询案的常委会组成人员过半数对答复不满意的，可以要求经会议决定由受质询机关再作答复。"
    "仅核对第53条第1款。"
    [.art53p1MajorityRequestFurtherReplyRight]

@[legal_model] def art53p1Mapping : LegalModel.EnumerationMapping art53p1Model :=
  art53p1Model.mapSingleExplicit "提质询案的常务委员会组成人员的过半数对受质询机关的答复不满意的，可以提出要求，经委员长会议或者主任会议决定，由受质询机关再作答复"
  [.art53p1MajorityRequestFurtherReplyRight]

@[norm_projection] def art53p1Projection : LegalModel.EnumerationProjection art53p1Model :=
  art53p1Mapping.statement .right "提质询案的常务委员会组成人员的过半数"
    (decode := art53p1Mapping.decodeExact
      "提出要求，经委员长会议或者主任会议决定，由受质询机关再作答复"
      "提质询案的常务委员会组成人员的过半数对受质询机关的答复不满意的，可以提出要求，经委员长会议或者主任会议决定，由受质询机关再作答复")
    (prerequisites := ["对受质询机关的答复不满意"])
    (quantityConstraint := some "过半数")

@[legal_model] def art54p1s1Model : LegalModel (List StandingSupervisionNormClause) :=
  (reply.reading.source.atPosition 54 "1"
    "质询案以口头答复的，由受质询机关的负责人到会答复。").literalModel
    "质询案以口头答复的由受质询机关负责人到会答复。"
    "仅核对第54条第1款第1句。"
    [.art54p1s1OralReplyHeadAttendanceDuty]

@[legal_model] def art54p1s1Mapping : LegalModel.EnumerationMapping art54p1s1Model :=
  art54p1s1Model.mapSingleExplicit "质询案以口头答复的，由受质询机关的负责人到会答复" [.art54p1s1OralReplyHeadAttendanceDuty]

@[norm_projection] def art54p1s1Projection : LegalModel.EnumerationProjection art54p1s1Model :=
  art54p1s1Mapping.statement .duty "受质询机关的负责人"
    (decode := art54p1s1Mapping.decodeExact
      "到会答复"
      "质询案以口头答复的，由受质询机关的负责人到会答复")
    (prerequisites := ["质询案以口头答复"])

@[legal_model] def art54p1s2Model : LegalModel (List StandingSupervisionNormClause) :=
  (reply.reading.source.atPosition 54 "1"
    "质询案以书面答复的，由受质询机关的负责人签署。").literalModel
    "质询案以书面答复的由受质询机关负责人签署。"
    "仅核对第54条第1款第2句。"
    [.art54p1s2WrittenReplyHeadSignatureDuty]

@[legal_model] def art54p1s2Mapping : LegalModel.EnumerationMapping art54p1s2Model :=
  art54p1s2Model.mapSingleExplicit "质询案以书面答复的，由受质询机关的负责人签署" [.art54p1s2WrittenReplyHeadSignatureDuty]

@[norm_projection] def art54p1s2Projection : LegalModel.EnumerationProjection art54p1s2Model :=
  art54p1s2Mapping.statement .duty "受质询机关的负责人"
    (decode := art54p1s2Mapping.decodeExact
      "签署"
      "质询案以书面答复的，由受质询机关的负责人签署")
    (prerequisites := ["质询案以书面答复"])

@[legal_model] def art56p1Model : LegalModel (List StandingSupervisionNormClause) :=
  (inquiry.reading.source.atPosition 56 "1"
    "委员长会议或者主任会议可以向本级人民代表大会常务委员会提议组织关于特定问题的调查委员会，提请常务委员会审议。").literalModel
    "委员长会议或者主任会议可以向本级常委会提议组织特定问题调查委员会并提请审议。"
    "仅核对第56条第1款。"
    [.art56p1ChairMeetingProposeInvestigationAuthority]

@[legal_model] def art56p1Mapping : LegalModel.EnumerationMapping art56p1Model :=
  art56p1Model.mapSingleExplicit "委员长会议或者主任会议可以向本级人民代表大会常务委员会提议组织关于特定问题的调查委员会，提请常务委员会审议"
  [.art56p1ChairMeetingProposeInvestigationAuthority]

@[norm_projection] def art56p1Projection : LegalModel.EnumerationProjection art56p1Model :=
  art56p1Mapping.statement .authority "委员长会议或者主任会议"
    (decode := art56p1Mapping.decodeExact
      "向本级人民代表大会常务委员会提议组织关于特定问题的调查委员会，提请常务委员会审议"
      "委员长会议或者主任会议可以向本级人民代表大会常务委员会提议组织关于特定问题的调查委员会，提请常务委员会审议")

@[legal_model] def art56p2Model : LegalModel (List StandingSupervisionNormClause) :=
  inquiry.reading.source.literalModel
    "五分之一以上常委会组成人员书面联名可以提议组织特定问题调查委员会并由法定会议决定提请审议。"
    "仅核对第56条第2款。"
    [.art56p2OneFifthMembersProposeInvestigationRight]

@[legal_model] def art56p2Mapping : LegalModel.EnumerationMapping art56p2Model :=
  art56p2Model.mapSingleExplicit "五分之一以上常务委员会组成人员书面联名，可以向本级人民代表大会常务委员会提议组织关于特定问题的调查委员会，由委员长会议或者主任会议决定提请常务委员会审议，或者先交有关的专门委员会审议、提出报告，再决定提请常务委员会审议"
  [.art56p2OneFifthMembersProposeInvestigationRight]

@[norm_projection] def art56p2Projection : LegalModel.EnumerationProjection art56p2Model :=
  art56p2Mapping.statement .right "五分之一以上常务委员会组成人员"
    (decode := art56p2Mapping.decodeExact
      "书面联名向本级人民代表大会常务委员会提议组织关于特定问题的调查委员会"
      "五分之一以上常务委员会组成人员书面联名，可以向本级人民代表大会常务委员会提议组织关于特定问题的调查委员会，由委员长会议或者主任会议决定提请常务委员会审议，或者先交有关的专门委员会审议、提出报告，再决定提请常务委员会审议")
    (quantityConstraint := some "五分之一以上")

@[legal_model] def art57p1s1Model : LegalModel (List StandingSupervisionNormClause) :=
  (membership.reading.source.atPosition 57 "1"
    "调查委员会由主任委员、副主任委员和委员组成，由委员长会议或者主任会议在本级人民代表大会常务委员会组成人员和本级人民代表大会代表中提名，提请常务委员会审议通过。").literalModel
    "调查委员会组成人员由委员长会议或主任会议在本级常委会组成人员和人大代表中提名并提请常委会通过。"
    "仅核对第57条第1款第1句。"
    [.art57p1s1InvestigationCommitteeCompositionProcedure]

@[legal_model] def art57p1s1Mapping : LegalModel.EnumerationMapping art57p1s1Model :=
  art57p1s1Model.mapSingleExplicit "调查委员会由主任委员、副主任委员和委员组成，由委员长会议或者主任会议在本级人民代表大会常务委员会组成人员和本级人民代表大会代表中提名，提请常务委员会审议通过"
  [.art57p1s1InvestigationCommitteeCompositionProcedure]

@[norm_projection] def art57p1s1Projection : LegalModel.EnumerationProjection art57p1s1Model :=
  art57p1s1Mapping.statement .procedure "委员长会议或者主任会议"
    (decode := art57p1s1Mapping.decodeExact
      "在本级人民代表大会常务委员会组成人员和本级人民代表大会代表中提名调查委员会主任委员、副主任委员和委员，提请常务委员会审议通过"
      "调查委员会由主任委员、副主任委员和委员组成，由委员长会议或者主任会议在本级人民代表大会常务委员会组成人员和本级人民代表大会代表中提名，提请常务委员会审议通过")

@[legal_model] def art57p1s2Model : LegalModel (List StandingSupervisionNormClause) :=
  (membership.reading.source.atPosition 57 "1"
    "调查委员会可以聘请有关专家参加调查工作。").literalModel
    "调查委员会可以聘请有关专家参加调查工作。"
    "仅核对第57条第1款第2句。"
    [.art57p1s2EngageExpertsPermission]

@[legal_model] def art57p1s2Mapping : LegalModel.EnumerationMapping art57p1s2Model :=
  art57p1s2Model.mapSingleExplicit "调查委员会可以聘请有关专家参加调查工作" [.art57p1s2EngageExpertsPermission]

@[norm_projection] def art57p1s2Projection : LegalModel.EnumerationProjection art57p1s2Model :=
  art57p1s2Mapping.statement .permission "调查委员会"
    (decode := art57p1s2Mapping.decodeExact
      "聘请有关专家参加调查工作"
      "调查委员会可以聘请有关专家参加调查工作")

@[legal_model] def art57p2Model : LegalModel (List StandingSupervisionNormClause) :=
  admission.reading.source.literalModel
    "与调查问题有利害关系的常委会组成人员和其他人员不得参加调查委员会。"
    "仅核对第57条第2款。"
    [.art57p2InterestedPersonsRecusalProhibition]

@[legal_model] def art57p2Mapping : LegalModel.EnumerationMapping art57p2Model :=
  art57p2Model.mapSingleExplicit "与调查的问题有利害关系的常务委员会组成人员和其他人员不得参加调查委员会" [.art57p2InterestedPersonsRecusalProhibition]

@[norm_projection] def art57p2Projection : LegalModel.EnumerationProjection art57p2Model :=
  art57p2Mapping.statement .prohibition "与调查的问题有利害关系的常务委员会组成人员和其他人员"
    (decode := art57p2Mapping.decodeExact
      "不得参加调查委员会"
      "与调查的问题有利害关系的常务委员会组成人员和其他人员不得参加调查委员会")

@[legal_model] def art59p1s1Model : LegalModel (List StandingSupervisionNormClause) :=
  (report.reading.source.atPosition 59 "1"
    "调查委员会应当向产生它的常务委员会提出调查报告。").literalModel
    "调查委员会应当向产生它的常务委员会提出调查报告。"
    "仅核对第59条第1款第1句。"
    [.art59p1s1SubmitInvestigationReportDuty]

@[legal_model] def art59p1s1Mapping : LegalModel.EnumerationMapping art59p1s1Model :=
  art59p1s1Model.mapSingleExplicit "调查委员会应当向产生它的常务委员会提出调查报告" [.art59p1s1SubmitInvestigationReportDuty]

@[norm_projection] def art59p1s1Projection : LegalModel.EnumerationProjection art59p1s1Model :=
  art59p1s1Mapping.statement .duty "调查委员会"
    (decode := art59p1s1Mapping.decodeExact
      "向产生它的常务委员会提出调查报告"
      "调查委员会应当向产生它的常务委员会提出调查报告")

@[legal_model] def art59p1s2Model : LegalModel (List StandingSupervisionNormClause) :=
  (report.reading.source.atPosition 59 "1"
    "常务委员会根据报告，可以作出相应的决议、决定。").literalModel
    "常务委员会根据调查报告可以作出相应的决议、决定。"
    "仅核对第59条第1款第2句。"
    [.art59p1s2MakeResolutionOnReportAuthority]

@[legal_model] def art59p1s2Mapping : LegalModel.EnumerationMapping art59p1s2Model :=
  art59p1s2Model.mapSingleExplicit "常务委员会根据报告，可以作出相应的决议、决定" [.art59p1s2MakeResolutionOnReportAuthority]

@[norm_projection] def art59p1s2Projection : LegalModel.EnumerationProjection art59p1s2Model :=
  art59p1s2Mapping.statement .authority "常务委员会"
    (decode := art59p1s2Mapping.decodeExact
      "作出相应的决议、决定"
      "常务委员会根据报告，可以作出相应的决议、决定")
    (prerequisites := ["根据报告"])

@[legal_model] def art61p1Model : LegalModel (List StandingSupervisionNormClause) :=
  (removal.reading.source.atPosition 61 "1"
    "县级以上地方各级人民政府、监察委员会、人民法院和人民检察院，可以向本级人民代表大会常务委员会提出对本法第六十条所列国家机关工作人员的撤职案。").literalModel
    "县级以上地方人民政府、监察委员会、人民法院和人民检察院可以向本级常委会提出撤职案。"
    "仅核对第61条第1款。"
    [.art61p1OrgansProposeRemovalAuthority]

@[legal_model] def art61p1Mapping : LegalModel.EnumerationMapping art61p1Model :=
  art61p1Model.mapSingleExplicit "县级以上地方各级人民政府、监察委员会、人民法院和人民检察院，可以向本级人民代表大会常务委员会提出对本法第六十条所列国家机关工作人员的撤职案"
  [.art61p1OrgansProposeRemovalAuthority]

@[norm_projection] def art61p1Projection : LegalModel.EnumerationProjection art61p1Model :=
  art61p1Mapping.statement .authority "县级以上地方各级人民政府、监察委员会、人民法院和人民检察院"
    (decode := art61p1Mapping.decodeExact
      "向本级人民代表大会常务委员会提出对本法第六十条所列国家机关工作人员的撤职案"
      "县级以上地方各级人民政府、监察委员会、人民法院和人民检察院，可以向本级人民代表大会常务委员会提出对本法第六十条所列国家机关工作人员的撤职案")

@[legal_model] def art61p2Model : LegalModel (List StandingSupervisionNormClause) :=
  (removal.reading.source.atPosition 61 "2"
    "县级以上地方各级人民代表大会常务委员会主任会议，可以向常务委员会提出对本法第六十条所列国家机关工作人员的撤职案。").literalModel
    "县级以上地方各级人大常委会主任会议可以向常委会提出撤职案。"
    "仅核对第61条第2款。"
    [.art61p2DirectorMeetingProposeRemovalAuthority]

@[legal_model] def art61p2Mapping : LegalModel.EnumerationMapping art61p2Model :=
  art61p2Model.mapSingleExplicit "县级以上地方各级人民代表大会常务委员会主任会议，可以向常务委员会提出对本法第六十条所列国家机关工作人员的撤职案"
  [.art61p2DirectorMeetingProposeRemovalAuthority]

@[norm_projection] def art61p2Projection : LegalModel.EnumerationProjection art61p2Model :=
  art61p2Mapping.statement .authority "县级以上地方各级人民代表大会常务委员会主任会议"
    (decode := art61p2Mapping.decodeExact
      "向常务委员会提出对本法第六十条所列国家机关工作人员的撤职案"
      "县级以上地方各级人民代表大会常务委员会主任会议，可以向常务委员会提出对本法第六十条所列国家机关工作人员的撤职案")

@[legal_model] def art61p3Model : LegalModel (List StandingSupervisionNormClause) :=
  removal.reading.source.literalModel
    "县级以上地方各级人大常委会五分之一以上组成人员书面联名可以提出撤职案并依程序审议或调查。"
    "仅核对第61条第3款。"
    [.art61p3OneFifthMembersProposeRemovalAuthority]

@[legal_model] def art61p3Mapping : LegalModel.EnumerationMapping art61p3Model :=
  art61p3Model.mapSingleExplicit "县级以上地方各级人民代表大会常务委员会五分之一以上的组成人员书面联名，可以向常务委员会提出对本法第六十条所列国家机关工作人员的撤职案，由主任会议决定是否提请常务委员会会议审议；或者由主任会议提议，经全体会议决定，组织调查委员会，由以后的常务委员会会议根据调查委员会的报告审议决定"
  [.art61p3OneFifthMembersProposeRemovalAuthority]

@[norm_projection] def art61p3Projection : LegalModel.EnumerationProjection art61p3Model :=
  art61p3Mapping.statement .authority "县级以上地方各级人民代表大会常务委员会五分之一以上的组成人员"
    (decode := art61p3Mapping.decodeExact
      "书面联名向常务委员会提出对本法第六十条所列国家机关工作人员的撤职案"
      "县级以上地方各级人民代表大会常务委员会五分之一以上的组成人员书面联名，可以向常务委员会提出对本法第六十条所列国家机关工作人员的撤职案，由主任会议决定是否提请常务委员会会议审议；或者由主任会议提议，经全体会议决定，组织调查委员会，由以后的常务委员会会议根据调查委员会的报告审议决定")
    (prerequisites := ["五分之一以上的组成人员书面联名"])
    (quantityConstraint := some "五分之一以上")

@[legal_model] def art62p1Model : LegalModel (List StandingSupervisionNormClause) :=
  (defence.reading.source.atPosition 62 "1"
    "撤职案应当写明撤职的对象和理由，并提供有关的材料。").literalModel
    "撤职案应当写明撤职的对象和理由并提供有关的材料。"
    "仅核对第62条第1款。"
    [.art62p1RemovalContentAndMaterialsDuty]

@[legal_model] def art62p1Mapping : LegalModel.EnumerationMapping art62p1Model :=
  art62p1Model.mapSingleExplicit "撤职案应当写明撤职的对象和理由，并提供有关的材料" [.art62p1RemovalContentAndMaterialsDuty]

@[norm_projection] def art62p1Projection : LegalModel.EnumerationProjection art62p1Model :=
  art62p1Mapping.statement .duty "撤职案提出人"
    (decode := art62p1Mapping.decodeExact
      "写明撤职的对象和理由，并提供有关的材料"
      "撤职案应当写明撤职的对象和理由，并提供有关的材料")

@[legal_model] def art62p2Model : LegalModel (List StandingSupervisionNormClause) :=
  defence.reading.source.literalModel
    "撤职案提请表决前被提出撤职的人员有权在会上或书面提出申辩意见。"
    "仅核对第62条第2款。"
    [.art62p2SubjectDefenseRight]

@[legal_model] def art62p2Mapping : LegalModel.EnumerationMapping art62p2Model :=
  art62p2Model.mapSingleExplicit "撤职案在提请表决前，被提出撤职的人员有权在常务委员会会议上提出申辩意见，或者书面提出申辩意见，由主任会议决定印发常务委员会会议"
  [.art62p2SubjectDefenseRight]

@[norm_projection] def art62p2Projection : LegalModel.EnumerationProjection art62p2Model :=
  art62p2Mapping.statement .right "被提出撤职的人员"
    (decode := art62p2Mapping.decodeExact
      "在常务委员会会议上提出申辩意见，或者书面提出申辩意见"
      "撤职案在提请表决前，被提出撤职的人员有权在常务委员会会议上提出申辩意见，或者书面提出申辩意见，由主任会议决定印发常务委员会会议")
    (prerequisites := ["撤职案在提请表决前"])
    (proceduralTiming := some "提请表决前")

@[legal_model] def art62p3Model : LegalModel (List StandingSupervisionNormClause) :=
  ballot.reading.source.literalModel
    "撤职案的表决采用无记名投票方式并由常委会全体组成人员过半数通过。"
    "仅核对第62条第3款。"
    [.art62p3SecretBallotMajorityProcedure]

@[legal_model] def art62p3Mapping : LegalModel.EnumerationMapping art62p3Model :=
  art62p3Model.mapSingleExplicit "撤职案的表决采用无记名投票的方式，由常务委员会全体组成人员的过半数通过" [.art62p3SecretBallotMajorityProcedure]

@[norm_projection] def art62p3Projection : LegalModel.EnumerationProjection art62p3Model :=
  art62p3Mapping.statement .procedure "常务委员会"
    (decode := art62p3Mapping.decodeExact
      "撤职案的表决采用无记名投票的方式，由常务委员会全体组成人员的过半数通过"
      "撤职案的表决采用无记名投票的方式，由常务委员会全体组成人员的过半数通过")
    (quantityConstraint := some "过半数")

end CnLaw.Semantics.StandingSupervision
