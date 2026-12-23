import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国检察官法》遴选、任职纠错与亲属回避
2019-04-23 修订，2019-10-01 施行。https://xzfy.moj.gov.cn/c/2021-01-06/487587.shtml
第14、15条核选拔，第18、21、22条区分选举与任命，第24、25条核同任与从业。
每次查同一人选或同一对关系人的同一事实。未核或不属于所查主体时不作结论。
否定仅指未满足所查条件。第24、25条各保留两种读法，项内引文省去印刷项号。
-/
namespace CnLaw.Semantics.ProcuratorOffice.SelectionAndRecusal
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的成立条件"]
private theorem orYes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "对已核实对象才返回判断值的通用三值操作"]
private def inScope (subject result : FactStatus) : FactStatus :=
  if subject = .established then result else .undetermined

@[legal_auxiliary "带适用域的三值判断成立条件"]
private theorem inScopeYes (s r : FactStatus) :
    inScope s r = .established ↔ s = .established ∧ r = .established := by
  cases s <;> simp [inScope]

/-- 初任人选的提出程序，任职条件由既有资格审查提供。 -/
@[legal_model] structure Nomination where
  firstEntry : FactStatus
  qualified : FactStatus
  exam : FactStatus
  assessment : FactStatus
  meritAndIntegrity : FactStatus
  competitiveChoice : FactStatus

@[legal_model] def nomination : LegalModel (Nomination → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 14 "1"
       "初任检察官采用考试、考核的办法，按照德才兼备的标准，从具备检察官条件的人员中择优提出人选。"
     methods := [.literal]
     conclusion := "初任须从合资格者中择优，考试、考核并查，另核德才兼备标准。"
     scopeNote := "仅核提出人选的要求，不推出任命。"
     externalFacts := ["初任身份、资格核验结果、考试考核、评价标准及择优过程。"] },
   fun f => inScope f.firstEntry (f.qualified.and (f.exam.and (f.assessment.and
     (f.meritAndIntegrity.and f.competitiveChoice))))⟩

theorem nomination_iff (f : Nomination) :
    nomination.expected f = .established ↔ f.firstEntry = .established ∧
      f.qualified = .established ∧ f.exam = .established ∧ f.assessment = .established ∧
      f.meritAndIntegrity = .established ∧ f.competitiveChoice = .established := by
  simp only [nomination, inScopeYes, FactStatus.and_eq_established_iff]

/-- 第15条第2款两条路径的年限各按该职业已核完整年数计算。 -/
@[legal_model] def fiveYears : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 15 "2"
       "除应当具备检察官任职条件外，参加公开选拔的律师应当实际执业不少于五年，执业经验丰富，从业声誉良好，参加公开选拔的法学教学、研究人员应当具有中级以上职称，从事教学、研究工作五年以上，有突出研究能力和相应研究成果。"
     methods := [.literal]
     conclusion := "不少于和以上均含五年，不能以一般法律工作年限放宽替代。"
     scopeNote := "仅查相应职业年限，不计算起止日。"
     externalFacts := ["实际执业或教学研究的完整年数，未核用 none。"] },
   fun years => match years with
     | none => .undetermined
     | some n => if 5 ≤ n then .established else .negated⟩

@[legal_model] structure Lawyer where
  participatingLawyer : FactStatus
  practiceYears : Option Nat
  richExperience : FactStatus
  goodReputation : FactStatus

@[legal_model] structure Academic where
  participatingLawTeacherOrResearcher : FactStatus
  intermediateOrAbove : FactStatus
  teachingOrResearchYears : Option Nat
  outstandingAbility : FactStatus
  correspondingResults : FactStatus

/-- 同一候选人可分路径核验，两项结果分别对应律师、法学教学研究人员。 -/
@[legal_model] def publicSelection :
    LegalModel (FactStatus → Lawyer → Academic → FactStatus × FactStatus) :=
  ⟨{ source := fiveYears.reading.source
     methods := [.literal]
     conclusion := "任职条件是共同门槛，两类人员还须分别满足本职业的全部附加条件。"
     scopeNote := "限参加公开选拔的两类人员，不推断其他职业或兼具身份者的最终录用。"
     externalFacts := ["任职资格、参选身份、实际执业和教研年数、经验、声誉、职称、能力与成果。"] },
   fun qualified l a =>
     (inScope l.participatingLawyer (qualified.and ((fiveYears.expected l.practiceYears).and
       (l.richExperience.and l.goodReputation))),
      inScope a.participatingLawTeacherOrResearcher (qualified.and (a.intermediateOrAbove.and
       ((fiveYears.expected a.teachingOrResearchYears).and
         (a.outstandingAbility.and a.correspondingResults)))))⟩

theorem years_iff (n : Nat) :
    (fiveYears.expected (some n) = .established ↔ 5 ≤ n) ∧
    (fiveYears.expected (some n) = .negated ↔ n < 5) := by
  simp [fiveYears]

theorem selection_iff (q : FactStatus) (l : Lawyer) (a : Academic) :
    ((publicSelection.expected q l a).1 = .established ↔
      l.participatingLawyer = .established ∧ q = .established ∧
      (∃ n, l.practiceYears = some n ∧ 5 ≤ n) ∧
      l.richExperience = .established ∧ l.goodReputation = .established) ∧
    ((publicSelection.expected q l a).2 = .established ↔
      a.participatingLawTeacherOrResearcher = .established ∧ q = .established ∧
      a.intermediateOrAbove = .established ∧
      (∃ n, a.teachingOrResearchYears = some n ∧ 5 ≤ n) ∧
      a.outstandingAbility = .established ∧ a.correspondingResults = .established) := by
  cases hl : l.practiceYears <;> cases ha : a.teachingOrResearchYears <;>
    simp [publicSelection, inScopeYes, FactStatus.and_eq_established_iff, hl, ha, fiveYears]

theorem missing_years (q : FactStatus) (l : Lawyer) (a : Academic) :
    (publicSelection.expected q { l with practiceYears := none } a).1 ≠ .established ∧
    (publicSelection.expected q l { a with teachingOrResearchYears := none }).2 ≠ .established := by
  simp [(selection_iff ..).1, (selection_iff ..).2]

example : [4, 5, 6].map (fun n => fiveYears.expected (some n)) =
    [.negated, .established, .established] := by decide

/-- 第18条第3款仅取地方检察长选举。 -/
@[legal_model] def localElection : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 18 "3"
       "地方各级人民检察院检察长由本级人民代表大会选举和罢免"
     methods := [.literal]
     conclusion := "选举阶段核对本级人民代表大会。"
     scopeNote := "仅核地方各级检察长的选举，不含分院、派出机构或罢免。"
     externalFacts := ["地方检察长职位和本级人大选举事实。"] },
   inScope⟩

@[legal_auxiliary "三值证据链，后项已证实而必需的前项被否认时标为未决"]
private def chain (a b c d : FactStatus) : FactStatus :=
  if (a = .negated ∧ (b = .established ∨ c = .established ∨ d = .established)) ∨
     (b = .negated ∧ (c = .established ∨ d = .established)) ∨
     (c = .negated ∧ d = .established) then .undetermined
  else a.and (b.and (c.and d))

@[legal_auxiliary "三值证据链成立须全部证实"]
private theorem chainYes (a b c d : FactStatus) :
    chain a b c d = .established ↔ a = .established ∧ b = .established ∧
      c = .established ∧ d = .established := by
  unfold chain
  split
  · constructor
    · intro h; contradiction
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      simp_all
  · simp only [FactStatus.and_eq_established_iff]

/-- 依次核实报送、上一级检察长提请、该检察长本级人大常委会批准。 -/
@[legal_model] structure Approval where
  reportedToNextChief : FactStatus
  subsequentSubmissionByNextChief : FactStatus
  subsequentApprovalAtNextLevel : FactStatus

@[legal_model] def appointment : LegalModel (FactStatus → FactStatus → Approval → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 18 "4"
       "地方各级人民检察院检察长的任免，须报上一级人民检察院检察长提请本级人民代表大会常务委员会批准。"
     methods := [.literal, .systematic]
     supporting := [⟨localElection.reading.source, .relatedProvision, "先核地方选举。"⟩]
     conclusion := "本级随提请人定位，选举后还须逐步报请批准。"
     scopeNote := "只核此任职路径的程序要件，不判断任职效力。"
     externalFacts := ["各阶段机关、时序及批准结果，后续步骤须核实与此前程序的关联。"] },
   fun localPost elected f => inScope localPost (chain
     (localElection.expected localPost elected) f.reportedToNextChief
     f.subsequentSubmissionByNextChief f.subsequentApprovalAtNextLevel)⟩

theorem approval_iff (p e : FactStatus) (f : Approval) :
    appointment.expected p e f = .established ↔ p = .established ∧ e = .established ∧
      f.reportedToNextChief = .established ∧ f.subsequentSubmissionByNextChief = .established ∧
      f.subsequentApprovalAtNextLevel = .established := by
  simp [appointment, localElection, inScopeYes, chainYes, and_assoc]

theorem election_alone (approval : FactStatus) :
    appointment.expected .established .established ⟨.established, .established, approval⟩ =
      approval := by cases approval <;> rfl

theorem disputed_approval (p e : FactStatus) :
    appointment.expected p e ⟨.negated, .undetermined, .established⟩ = .undetermined ∧
    appointment.expected p e ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    appointment.expected p .negated ⟨.established, .undetermined, .undetermined⟩ =
      .undetermined := by cases p <;> cases e <;> decide

-- 后项已核、前项被否认，不能仅报告手续欠缺。
example : appointment.expected .established .negated
    ⟨.undetermined, .established, .undetermined⟩ = .undetermined ∧
    appointment.expected .established .negated
    ⟨.undetermined, .undetermined, .established⟩ = .undetermined := by decide

/-- 第21条的权利主体是上一级检察长，提请对象为该级人大常委会。 -/
@[legal_model] def refusalMotion :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 21 "1"
       "对于不具备本法规定条件或者违反法定程序被选举为人民检察院检察长的，上一级人民检察院检察长有权提请本级人民代表大会常务委员会不批准。"
     methods := [.literal]
     conclusion := "资格欠缺或选举程序违法任一即可触发上一级检察长提请不批准的权限。"
     scopeNote := "不推出必然不批准，亦不处理任命撤销。"
     externalFacts := ["选举产生检察长、提请人与受理机关对应关系、资格和程序瑕疵。"] },
   fun electedChief correctRoute unqualified unlawful =>
     inScope (electedChief.and correctRoute) (unqualified.or unlawful)⟩

theorem motion_iff (e r q p : FactStatus) :
    refusalMotion.expected e r q p = .established ↔ e = .established ∧ r = .established ∧
      (q = .established ∨ p = .established) := by
  simp only [refusalMotion, inScopeYes, FactStatus.and_eq_established_iff, orYes, and_assoc]

/-- 两机关各自的义务。发现指已查明违反本法任职条件。 -/
@[legal_model] def correction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 22 "1"
       "发现违反本法规定的条件任命检察官的，任命机关应当撤销该项任命；上级人民检察院发现下级人民检察院检察官的任命违反本法规定的条件的，应当要求下级人民检察院依法提请任命机关撤销该项任命。"
     methods := [.literal]
     conclusion := "发现违法任命触发任命机关撤销义务，上级院发现下级院此问题另须要求下级院依法提请撤销。"
     scopeNote := "两项可并存，不赋予上级院直接撤销权。"
     externalFacts := ["检察官任命事实、是否发现违反任职条件、是否由上级院发现下级院该问题。"] },
   fun appointed discovered bySuperior =>
     if discovered = .negated ∧ bySuperior = .established then (.undetermined, .undetermined)
     else if discovered = .negated then (inScope appointed .negated, inScope appointed .negated)
     else (inScope appointed (discovered.or bySuperior), inScope appointed bySuperior)⟩

theorem correction_iff (a d s : FactStatus) :
    ((correction.expected a d s).1 = .established ↔ a = .established ∧
      (d = .established ∨ (s = .established ∧ d ≠ .negated))) ∧
    ((correction.expected a d s).2 = .established ↔ a = .established ∧
      s = .established ∧ d ≠ .negated) := by
  cases a <;> cases d <;> cases s <;> decide

theorem contradictory_discovery (a : FactStatus) :
    correction.expected a .negated .established = (.undetermined, .undetermined) ∧
    correction.expected .established .negated a =
      (if a = .established then (.undetermined, .undetermined) else (.negated, .negated)) := by
  cases a <;> decide


/- 第24条。亲属关系与职务分别查证。 -/

@[legal_model, legal_non_action] inductive Kin where
  | spouses | lineal | collateral | affinity
  deriving DecidableEq

@[legal_model] def relations : LegalModel (List Kin) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 24 "1"
       "夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系"
     methods := [.literal]
     conclusion := "任一关系即满足亲属要件。"
     scopeNote := "限第24条本处列举。" }, [.spouses, .lineal, .collateral, .affinity]⟩

@[legal_model] def relationsTerms : LegalModel.EnumerationMapping relations where
  entries := [("夫妻关系", [.spouses]),
    ("直系血亲关系", [.lineal]),
    ("三代以内旁系血亲", [.collateral]),
    ("近姻亲关系", [.affinity])]

@[legal_model] def collateral : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 24 "1" "三代以内旁系血亲"
     methods := [.literal]
     conclusion := "以内含三代。已否认旁系却给出代数或代数不可能时待核。"
     assumptions := ["共同祖先计代下旁系最少二代。"]
     scopeNote := "仅核旁系分支。"
     externalFacts := ["旁系关系及代数，未核代数用 none。"] },
   fun related degree => match degree with
     | none => if related = .negated then .negated else .undetermined
     | some n => if related ≠ .established ∨ n < 2 then .undetermined
                 else if n ≤ 3 then .established else .negated⟩

theorem generation_boundary (r : FactStatus) (n : Nat) :
    collateral.expected r (some n) =
      if r ≠ .established ∨ n ≤ 1 then .undetermined
      else if 4 ≤ n then .negated else .established := by
  cases r <;> simp [collateral]
  repeat' first | rfl | omega | split

theorem missing_generation (r : FactStatus) :
    collateral.expected r none = .negated ↔ r = .negated := by cases r <;> decide


@[legal_model, legal_non_action] inductive Post where
  | chief | deputy | member | officer
  deriving DecidableEq

@[legal_model] def committeeGroup : LegalModel (List Post) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 24 "1.1"
       "检察长、副检察长、检察委员会委员"
     methods := [.literal]
     conclusion := "同院领导和委员列入第一项。"
     scopeNote := "限第24条本处列举。" }, [.chief, .deputy, .member]⟩

@[legal_model] def committeeGroupTerms : LegalModel.EnumerationMapping committeeGroup where
  entries := [("检察长", [.chief]),
    ("副检察长", [.deputy]),
    ("检察委员会委员", [.member])]



@[legal_model] def officerGroup : LegalModel (List Post) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 24 "1.2"
       "检察长、副检察长和检察员"
     methods := [.literal]
     conclusion := "保留和字两侧的职务，配对范围另核。"
     scopeNote := "限第24条本处列举。" }, [.chief, .deputy, .officer]⟩

@[legal_model] def officerGroupTerms : LegalModel.EnumerationMapping officerGroup where
  entries := [("检察长", [.chief]),
    ("副检察长", [.deputy]),
    ("检察员", [.officer])]



@[legal_model] def departmentPosts : LegalModel (List Post) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 24 "1.3"
       "检察员"
     methods := [.literal]
     conclusion := "第三项限同一业务部门的检察员。"
     scopeNote := "限第24条本处列举。" }, [.officer]⟩

@[legal_model] def departmentPostsTerms : LegalModel.EnumerationMapping departmentPosts where
  entries := [("检察员", [.officer])]



@[legal_model] def leadership : LegalModel (List Post) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 24 "1.4"
       "检察长、副检察长"
     methods := [.literal]
     conclusion := "第四项上下两侧均限正副职。"
     scopeNote := "限第24条本处列举。" }, [.chief, .deputy]⟩

@[legal_model] def leadershipTerms : LegalModel.EnumerationMapping leadership where
  entries := [("检察长", [.chief]),
    ("副检察长", [.deputy])]

@[legal_auxiliary "对有限列表按三值逻辑求存在，不将未知当作否定"]
private def anyOf {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

/-- 一对检察官在同一时段的任职，职务逐项核实，允许一人兼具多项。
    亲属证据的 collateral 位只问是否旁系，代数另核。 -/
@[legal_model] structure Pair where
  bothProcurators : FactStatus
  concurrent : FactStatus
  kin : Kin → FactStatus
  generation : Option Nat
  left : Post → FactStatus
  right : Post → FactStatus
  sameOffice : FactStatus
  sameDepartment : FactStatus
  adjacent : FactStatus

@[legal_model] def family (f : Pair) : FactStatus :=
  anyOf relations.expected fun k =>
    if k = .collateral then collateral.expected (f.kin k) f.generation else f.kin k

theorem kin_iff (f : Pair) :
    family f = .established ↔ f.kin .spouses = .established ∨ f.kin .lineal = .established ∨
      collateral.expected (f.kin .collateral) f.generation = .established ∨
      f.kin .affinity = .established := by
  simp [family, anyOf, relations, orYes]

/-- 读法参数为真时，第2项把检察员相互同任也纳入。 -/
@[legal_model] def posts (includePeers : Bool) (f : Pair) : FactStatus :=
  let both := fun xs => (anyOf xs f.left).and (anyOf xs f.right)
  let leaders := officerGroup.expected.filter (· != .officer)
  let crossPair := ((anyOf leaders f.left).and (f.right .officer)).or
    ((anyOf leaders f.right).and (f.left .officer))
  let second := if includePeers then both officerGroup.expected else crossPair
  (f.sameOffice.and ((both committeeGroup.expected).or second)).or
    ((f.sameDepartment.and (both departmentPosts.expected)).or
      (f.adjacent.and (both leadership.expected)))

/-- 两个同时同院的检察长记录、同一岗位既正又副、相互排斥的地点或代数资料需复核。 -/
@[legal_model] def inconsistent (f : Pair) : Bool :=
  let dual := fun p : Post → FactStatus => (p .chief).and (p .deputy)
  let badDegree := match f.generation with
    | none => false
    | some n => decide (f.kin .collateral = .negated ∨ n < 2)
  badDegree || decide (dual f.left = .established ∨ dual f.right = .established ∨
    (f.concurrent = .established ∧ (f.sameOffice = .established ∨ f.sameDepartment = .established) ∧
      f.left .chief = .established ∧ f.right .chief = .established) ∨
    (f.adjacent = .established ∧ (f.sameOffice = .established ∨ f.sameDepartment = .established)) ∨
    (f.sameOffice = .negated ∧ f.sameDepartment = .established))

@[legal_model] def incompatible : LegalModel (Bool → Pair → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 24 "1"
       "检察官之间有夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系的，不得同时担任下列职务："
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_027", "2019-04-23"⟩ 24 "1.1" "同一人民检察院的检察长、副检察长、检察委员会委员；",
         .relatedProvision, "同院领导与委员。"⟩,
       ⟨.inEdition ⟨"cn_02_027", "2019-04-23"⟩ 24 "1.2" "同一人民检察院的检察长、副检察长和检察员；",
         .relatedProvision, "领导与检察员的配对。"⟩,
       ⟨.inEdition ⟨"cn_02_027", "2019-04-23"⟩ 24 "1.3" "同一业务部门的检察员；",
         .relatedProvision, "同部门检察员。"⟩,
       ⟨.inEdition ⟨"cn_02_027", "2019-04-23"⟩ 24 "1.4" "上下相邻两级人民检察院的检察长、副检察长。",
         .relatedProvision, "相邻上下级领导。"⟩]
     conclusion := "第二项按全组互禁或按领导与检察员交叉配对，后者为第三项保留独立作用。"
     scopeNote := "同院与相邻上下级互斥，同一业务部门属于同一院。两读法均待复核。"
     externalFacts := ["两人身份、同时性、亲属关系、代数、各职务、院与部门关系。"] },
   fun includePeers f =>
     if inconsistent f then .undetermined
     else inScope f.bothProcurators (f.concurrent.and ((family f).and (posts includePeers f)))⟩

/-- 同院不同业务部门的两名只任检察员的夫妻。保持全部亲属事实不变，只切换第2项的配对解释。 -/
theorem peer_difference (other : Kin → FactStatus) :
    let officerOnly := fun p : Post => if p = .officer then FactStatus.established else .negated
    let g : Pair := ⟨.established, .established,
      fun k => if k = .spouses then .established else other k, none,
      officerOnly, officerOnly, .established, .negated, .negated⟩
    incompatible.expected true g = .established ∧ incompatible.expected false g = .negated ∧
      incompatible.expected false { g with sameDepartment := .established } = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-- 上下相邻两级的领导与同院委员组合各有独立依据。 -/
theorem leadership_pairs (b : Bool) (offices : FactStatus) :
    let only := fun p q : Post => if p = q then FactStatus.established else .negated
    let g : Pair := ⟨.established, .established, (fun k => if k = .lineal then .established else .negated), none,
      only .deputy, only .chief, .negated, .negated, offices⟩
    incompatible.expected b g = offices ∧
      incompatible.expected b { g with
        right := only .member, sameOffice := .established, adjacent := .negated } = .established ∧
      incompatible.expected b { g with right := only .member } = .negated := by
  cases b <;> cases offices <;> decide

theorem inconsistent_location (b : Bool) (f : Pair) :
    incompatible.expected b { f with sameOffice := .established, adjacent := .established } =
      .undetermined := by simp [incompatible, inconsistent]

-- 亲属关系已足够也不能消除同一份记录中的矛盾。
example :
    let deputy := fun p : Post => if p = .deputy then FactStatus.established else .negated
    let chief := fun p : Post => if p = .chief then FactStatus.established else .negated
    let both := fun p : Post => (chief p).or (deputy p)
    let g : Pair := ⟨.established, .established,
      (fun k => if k = .collateral then .established else .negated), some 2,
      deputy, chief, .established, .negated, .negated⟩
    incompatible.expected false g = .established ∧
      incompatible.expected false { g with
        generation := some 1, kin := fun k => if k = .spouses ∨ k = .collateral then .established else .negated } = .undetermined ∧
      incompatible.expected false { g with left := both, right := deputy } = .undetermined ∧
      incompatible.expected false { g with right := both } = .undetermined ∧
      incompatible.expected false { g with left := chief } = .undetermined ∧
      incompatible.expected false { g with
        left := chief, sameOffice := .undetermined, sameDepartment := .established } = .undetermined ∧
      incompatible.expected false { g with
        kin := fun k => if k = .spouses then .established else .negated } = .undetermined := by
  decide

/- 第25条。对同一名亲属分别核查律所所在地和服务发生地。 -/

@[legal_model, legal_non_action] inductive Relative where
  | spouse | parent | child
  deriving DecidableEq

@[legal_model] def relatives : LegalModel (List Relative) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 25 "1"
       "配偶、父母、子女"
     methods := [.literal]
     conclusion := "仅按本条三类关系核验。"
     scopeNote := "限第25条本处列举。" }, [.spouse, .parent, .child]⟩

@[legal_model] def relativesTerms : LegalModel.EnumerationMapping relatives where
  entries := [("配偶", [.spouse]),
    ("父母", [.parent]),
    ("子女", [.child])]


@[legal_model, legal_non_action] inductive FirmRole where
  | partner | founder
  deriving DecidableEq

@[legal_model] def firmRoles : LegalModel (List FirmRole) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 25 "1.1"
       "合伙人或者设立人"
     methods := [.literal]
     conclusion := "两种身份任一即可。"
     scopeNote := "限第25条本处列举。" }, [.partner, .founder]⟩

@[legal_model] def firmRolesTerms : LegalModel.EnumerationMapping firmRoles where
  entries := [("合伙人", [.partner]),
    ("设立人", [.founder])]


@[legal_model, legal_non_action] inductive CaseRole where
  | agent | defender
  deriving DecidableEq

@[legal_model] def caseRoles : LegalModel (List CaseRole) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 25 "1.2"
       "诉讼代理人、辩护人"
     methods := [.literal]
     conclusion := "两类诉讼角色均须查律师身份。"
     scopeNote := "限第25条本处列举。" }, [.agent, .defender]⟩

@[legal_model] def caseRolesTerms : LegalModel.EnumerationMapping caseRoles where
  entries := [("诉讼代理人", [.agent]),
    ("辩护人", [.defender])]

@[legal_model] structure Practice where
  procurator : FactStatus
  relation : Relative → FactStatus
  firmInDistrict : FactStatus
  firmRole : FirmRole → FactStatus
  serviceInDistrict : FactStatus
  asLawyer : FactStatus
  caseRole : CaseRole → FactStatus
  otherServiceToLitigant : FactStatus
  paid : FactStatus

/-- true 将律师身份延伸至其他有偿服务，false 只修饰代理、辩护。 -/
@[legal_model] def recusal : LegalModel (Bool → Practice → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-04-23"⟩ 25 "1"
       "检察官的配偶、父母、子女有下列情形之一的，检察官应当实行任职回避："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_02_027", "2019-04-23"⟩ 25 "1.1" "担任该检察官所任职人民检察院辖区内律师事务所的合伙人或者设立人的；",
         .relatedProvision, "辖区内律所身份。"⟩,
       ⟨.inEdition ⟨"cn_02_027", "2019-04-23"⟩ 25 "1.2" "在该检察官所任职人民检察院辖区内以律师身份担任诉讼代理人、辩护人，或者为诉讼案件当事人提供其他有偿法律服务的。",
         .relatedProvision, "辖区内服务。"⟩]
     conclusion := "任一项触发任职回避。有偿只限定其他服务，律师身份是否跨越或者保留两读。"
     scopeNote := "两读均以辖区限定服务，限同一亲属的一组事实，不核个案诉讼回避。"
     externalFacts := ["本人身份、关系、律所及服务地域、律所角色、律师身份、服务对象、方式和有偿性。"] },
   fun extendLawyer f =>
     let firm := f.firmInDistrict.and (anyOf firmRoles.expected f.firmRole)
     let representation := f.asLawyer.and (anyOf caseRoles.expected f.caseRole)
     let other := f.otherServiceToLitigant.and f.paid
     let services := representation.or (if extendLawyer then f.asLawyer.and other else other)
     inScope f.procurator ((anyOf relatives.expected f.relation).and
       (firm.or (f.serviceInDistrict.and services)))⟩

theorem recusal_iff (b : Bool) (f : Practice) :
    recusal.expected b f = .established ↔ f.procurator = .established ∧
      (f.relation .spouse = .established ∨ f.relation .parent = .established ∨
       f.relation .child = .established) ∧
      ((f.firmInDistrict = .established ∧
        (f.firmRole .partner = .established ∨ f.firmRole .founder = .established)) ∨
       (f.serviceInDistrict = .established ∧
        ((f.asLawyer = .established ∧
          (f.caseRole .agent = .established ∨ f.caseRole .defender = .established)) ∨
         ((b = true → f.asLawyer = .established) ∧
          f.otherServiceToLitigant = .established ∧ f.paid = .established)))) := by
  cases b <;> simp [recusal, anyOf, relatives, firmRoles, caseRoles, inScopeYes,
    FactStatus.and_eq_established_iff, orYes]

theorem paid_difference (r : Relative) (roles : CaseRole → FactStatus) :
    let f : Practice := ⟨.established, fun k => if k = r then .established else .negated,
      .negated, fun _ => .undetermined, .established, .negated, roles, .established, .established⟩
    recusal.expected false f = .established ∧ recusal.expected true f = .negated ∧
      recusal.expected false { f with paid := .negated } = .negated := by
  cases r <;> exact ⟨rfl, rfl, rfl⟩

theorem outside_subject (b : Bool) (p : Pair) (f : Practice) :
    incompatible.expected b { p with bothProcurators := .negated } = .undetermined ∧
    recusal.expected b { f with procurator := .negated } = .undetermined := by
  simp [incompatible, recusal, inScope]


/-- 解释候选只保留待复核依据，不赋予有权解释效力。 -/
@[legal_model] def peerReading : LegalModel (Bool → Interpretation.Candidate Pair) :=
  ⟨incompatible.reading, fun b =>
    { id := if b then "全组互禁" else "领导与检察员配对"
      provisionId := "cn_02_027/2019-04-23/24/1.2"
      methods := if b then [.literal] else [.literal, .systematic]
      basis := { kind := .statutoryText, sourceTitle := "中华人民共和国检察官法",
                 scopeNote := "第24条第1款第2、3项的关系" }
      status := .unverified
      applies := fun f => f.bothProcurators = .established
      holds := fun f => incompatible.expected b f = .established }⟩

@[legal_model] def serviceReading : LegalModel (Bool → Interpretation.Candidate Practice) :=
  ⟨recusal.reading, fun b =>
    { id := if b then "律师身份及于其他服务" else "律师身份仅限代理辩护"
      provisionId := "cn_02_027/2019-04-23/25/1.2"
      methods := [.literal]
      basis := { kind := .statutoryText, sourceTitle := "中华人民共和国检察官法",
                 scopeNote := "第25条第1款第2项的修饰范围" }
      status := .unverified
      applies := fun f => f.procurator = .established
      holds := fun f => recusal.expected b f = .established }⟩

-- 第三项是否仍有独立作用是体系解释的理由，不调换两种方法。
example : (peerReading.expected true).methods = [.literal] ∧
    (peerReading.expected false).methods = [.literal, .systematic] := by exact ⟨rfl, rfl⟩

-- 防止引文内容正确却误挂到相邻条款。
example :
    let rs := [nomination.reading, fiveYears.reading, appointment.reading,
      refusalMotion.reading, correction.reading, relations.reading, collateral.reading,
      committeeGroup.reading, officerGroup.reading, departmentPosts.reading, leadership.reading,
      incompatible.reading, relatives.reading, firmRoles.reading, caseRoles.reading, recusal.reading]
    (rs.flatMap fun r => (r.source :: r.supporting.map (·.source)).map (·.provision)) =
      ([(14, "1"), (15, "2"), (18, "4"), (18, "3"), (21, "1"), (22, "1"),
        (24, "1"), (24, "1"), (24, "1.1"), (24, "1.2"), (24, "1.3"), (24, "1.4"),
        (24, "1"), (24, "1.1"), (24, "1.2"), (24, "1.3"), (24, "1.4"),
        (25, "1"), (25, "1.1"), (25, "1.2"), (25, "1"), (25, "1.1"), (25, "1.2")] :
        List (ArticleId × String)).map (fun p => ⟨.registered "cn_02_027", "2019-04-23", p.1, p.2⟩) := by
  rfl

/-! ## NormVerify 法条对照投影（第14、15、18、21、22、24、25条） -/

@[legal_model, legal_non_action] inductive SelectionAndRecusalNormClause where
  | art14p1InitialSelectionProcedure
  | art14p2s1ChiefProcuratorQualification
  | art14p2s2DeputyAndCommitteeSelection
  | art15p1PublicSelectionPermission
  | art15p2LeadGeneralQualificationPremise
  | art15p2s1LawyerSelectionDuty
  | art15p2s2AcademicSelectionDuty
  | art18p1AppointmentGeneralProcedure
  | art18p2s1SppChiefElection
  | art18p2s2SppMembersAppointment
  | art18p3s1LocalChiefElection
  | art18p3s2LocalMembersAppointment
  | art18p4LocalChiefApprovalProcedure
  | art18p5BranchOfficeAppointment
  | art18p6DispatchedOfficeAppointment
  | art18p7BingtuanAndSpecialOfficeAppointment
  | art21p1SuperiorChiefNonApprovalAuthority
  | art22p1s1AppointingOrganRevocationDuty
  | art22p1s2SuperiorOrganDemandRevocationDuty
  | art24p1IntroKinIncompatibility
  | art24p1Item1SameOfficeLeadersAndCommittee
  | art24p1Item2SameOfficeLeadersAndOfficers
  | art24p1Item3SameDepartmentOfficers
  | art24p1Item4AdjacentLevelLeaders
  | art25p1IntroFamilyPracticeRecusal
  | art25p1Item1JurisdictionLawFirmPartnerOrFounder
  | art25p1Item2JurisdictionPaidLegalService
  deriving DecidableEq

@[legal_model] def art14p1Model : LegalModel (List SelectionAndRecusalNormClause) :=
  nomination.reading.source.literalModel
    "初任检察官采用考试、考核办法按德才兼备标准从具备检察官条件人员中择优提出人选。"
    "仅核对第14条第1款。"
    [.art14p1InitialSelectionProcedure]

@[legal_model] def art14p1Mapping : LegalModel.EnumerationMapping art14p1Model :=
  art14p1Model.mapSingleExplicit "初任检察官采用考试、考核的办法，按照德才兼备的标准，从具备检察官条件的人员中择优提出人选" [.art14p1InitialSelectionProcedure]

@[norm_projection] def art14p1Projection : LegalModel.EnumerationProjection art14p1Model :=
  art14p1Mapping.statement .procedure "初任检察官"
    (decode := art14p1Mapping.decodeExact
      "采用考试、考核的办法，按照德才兼备的标准，从具备检察官条件的人员中择优提出人选"
      "初任检察官采用考试、考核的办法，按照德才兼备的标准，从具备检察官条件的人员中择优提出人选")

@[legal_model] def art14p2s1Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (nomination.reading.source.atPosition 14 "2"
    "人民检察院的检察长应当具有法学专业知识和法律职业经历。").literalModel
    "人民检察院的检察长应当具有法学专业知识和法律职业经历。"
    "仅核对第14条第2款第1句。"
    [.art14p2s1ChiefProcuratorQualification]

@[legal_model] def art14p2s1Mapping : LegalModel.EnumerationMapping art14p2s1Model :=
  art14p2s1Model.mapSingleExplicit "人民检察院的检察长应当具有法学专业知识和法律职业经历" [.art14p2s1ChiefProcuratorQualification]

@[norm_projection] def art14p2s1Projection : LegalModel.EnumerationProjection art14p2s1Model :=
  art14p2s1Mapping.statement .duty "人民检察院的检察长"
    (decode := art14p2s1Mapping.decodeExact
      "应当具有法学专业知识和法律职业经历"
      "人民检察院的检察长应当具有法学专业知识和法律职业经历")

@[legal_model] def art14p2s2Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (nomination.reading.source.atPosition 14 "2"
    "副检察长、检察委员会委员应当从检察官、法官或者其他具备检察官条件的人员中产生。").literalModel
    "副检察长、检察委员会委员应当从检察官、法官或者其他具备检察官条件的人员中产生。"
    "仅核对第14条第2款第2句。"
    [.art14p2s2DeputyAndCommitteeSelection]

@[legal_model] def art14p2s2Mapping : LegalModel.EnumerationMapping art14p2s2Model :=
  art14p2s2Model.mapSingleExplicit "副检察长、检察委员会委员应当从检察官、法官或者其他具备检察官条件的人员中产生" [.art14p2s2DeputyAndCommitteeSelection]

@[norm_projection] def art14p2s2Projection : LegalModel.EnumerationProjection art14p2s2Model :=
  art14p2s2Mapping.statement .procedure "副检察长、检察委员会委员"
    (decode := art14p2s2Mapping.decodeExact
      "应当从检察官、法官或者其他具备检察官条件的人员中产生"
      "副检察长、检察委员会委员应当从检察官、法官或者其他具备检察官条件的人员中产生")

@[legal_model] def art15p1Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (fiveYears.reading.source.atPosition 15 "1"
    "人民检察院可以根据检察工作需要，从律师或者法学教学、研究人员等从事法律职业的人员中公开选拔检察官。").literalModel
    "人民检察院可以根据检察工作需要从律师或法学教学、研究人员等法律职业人员中公开选拔检察官。"
    "仅核对第15条第1款。"
    [.art15p1PublicSelectionPermission]

@[legal_model] def art15p1Mapping : LegalModel.EnumerationMapping art15p1Model :=
  art15p1Model.mapSingleExplicit "人民检察院可以根据检察工作需要，从律师或者法学教学、研究人员等从事法律职业的人员中公开选拔检察官"
  [.art15p1PublicSelectionPermission]

@[norm_projection] def art15p1Projection : LegalModel.EnumerationProjection art15p1Model :=
  art15p1Mapping.statement .permission "人民检察院"
    (decode := art15p1Mapping.decodeExact
      "可以根据检察工作需要，从律师或者法学教学、研究人员等从事法律职业的人员中公开选拔检察官"
      "人民检察院可以根据检察工作需要，从律师或者法学教学、研究人员等从事法律职业的人员中公开选拔检察官")
    (prerequisites := ["根据检察工作需要"])

@[legal_model] def art15p2LeadModel : LegalModel (List SelectionAndRecusalNormClause) :=
  (fiveYears.reading.source.atPosition 15 "2"
    "除应当具备检察官任职条件外，").literalModel
    "公开选拔对象均须先具备一般检察官任职条件。"
    "覆盖第15条第2款前段前提原文。"
    [.art15p2LeadGeneralQualificationPremise]

@[legal_model] def art15p2LeadMapping : LegalModel.EnumerationMapping art15p2LeadModel :=
  art15p2LeadModel.mapSingleExplicit "除应当具备检察官任职条件外" [.art15p2LeadGeneralQualificationPremise]

@[legal_model] def art15p2s1Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (fiveYears.reading.source.atPosition 15 "2"
    "参加公开选拔的律师应当实际执业不少于五年，执业经验丰富，从业声誉良好").literalModel
    "参加公开选拔的律师应当实际执业不少于五年、执业经验丰富、从业声誉良好。"
    "仅核对第15条第2款律师分支。"
    [.art15p2s1LawyerSelectionDuty]

@[legal_model] def art15p2s1Mapping : LegalModel.EnumerationMapping art15p2s1Model :=
  art15p2s1Model.mapSingleExplicit "参加公开选拔的律师应当实际执业不少于五年，执业经验丰富，从业声誉良好" [.art15p2s1LawyerSelectionDuty]

@[norm_projection] def art15p2s1Projection : LegalModel.EnumerationProjection art15p2s1Model :=
  art15p2s1Mapping.statement .duty "参加公开选拔的律师"
    (decode := art15p2s1Mapping.decodeExact
      "应当实际执业不少于五年，执业经验丰富，从业声誉良好"
      "参加公开选拔的律师应当实际执业不少于五年，执业经验丰富，从业声誉良好")
    (prerequisites := ["参加公开选拔", "除应当具备检察官任职条件外"])
    (quantityConstraint := some "实际执业不少于五年")

@[legal_model] def art15p2s2Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (fiveYears.reading.source.atPosition 15 "2"
    "参加公开选拔的法学教学、研究人员应当具有中级以上职称，从事教学、研究工作五年以上，有突出研究能力和相应研究成果。").literalModel
    "参加公开选拔的法学教学、研究人员应当具有中级以上职称、从事教学研究五年以上并具突出研究能力和成果。"
    "仅核对第15条第2款法学教学、研究人员分支。"
    [.art15p2s2AcademicSelectionDuty]

@[legal_model] def art15p2s2Mapping : LegalModel.EnumerationMapping art15p2s2Model :=
  art15p2s2Model.mapSingleExplicit "参加公开选拔的法学教学、研究人员应当具有中级以上职称，从事教学、研究工作五年以上，有突出研究能力和相应研究成果"
  [.art15p2s2AcademicSelectionDuty]

@[norm_projection] def art15p2s2Projection : LegalModel.EnumerationProjection art15p2s2Model :=
  art15p2s2Mapping.statement .duty "参加公开选拔的法学教学、研究人员"
    (decode := art15p2s2Mapping.decodeExact
      "应当具有中级以上职称，从事教学、研究工作五年以上，有突出研究能力和相应研究成果"
      "参加公开选拔的法学教学、研究人员应当具有中级以上职称，从事教学、研究工作五年以上，有突出研究能力和相应研究成果")
    (prerequisites := ["参加公开选拔", "除应当具备检察官任职条件外"])
    (quantityConstraint := some "中级以上职称；五年以上")

@[legal_model] def art18p1Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (appointment.reading.source.atPosition 18 "1"
    "检察官的任免，依照宪法和法律规定的任免权限和程序办理。").literalModel
    "检察官的任免依照宪法和法律规定的任免权限和程序办理。"
    "仅核对第18条第1款。"
    [.art18p1AppointmentGeneralProcedure]

@[legal_model] def art18p1Mapping : LegalModel.EnumerationMapping art18p1Model :=
  art18p1Model.mapSingleExplicit "检察官的任免，依照宪法和法律规定的任免权限和程序办理" [.art18p1AppointmentGeneralProcedure]

@[norm_projection] def art18p1Projection : LegalModel.EnumerationProjection art18p1Model :=
  art18p1Mapping.statement .procedure "检察官的任免"
    (decode := art18p1Mapping.decodeExact
      "依照宪法和法律规定的任免权限和程序办理"
      "检察官的任免，依照宪法和法律规定的任免权限和程序办理")

@[legal_model] def art18p2s1Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (appointment.reading.source.atPosition 18 "2"
    "最高人民检察院检察长由全国人民代表大会选举和罢免").literalModel
    "最高人民检察院检察长由全国人民代表大会选举和罢免。"
    "仅核对第18条第2款前半段。"
    [.art18p2s1SppChiefElection]

@[legal_model] def art18p2s1Mapping : LegalModel.EnumerationMapping art18p2s1Model :=
  art18p2s1Model.mapSingleExplicit "最高人民检察院检察长由全国人民代表大会选举和罢免" [.art18p2s1SppChiefElection]

@[norm_projection] def art18p2s1Projection : LegalModel.EnumerationProjection art18p2s1Model :=
  art18p2s1Mapping.statement .procedure "最高人民检察院检察长"
    (decode := art18p2s1Mapping.decodeExact
      "由全国人民代表大会选举和罢免"
      "最高人民检察院检察长由全国人民代表大会选举和罢免")

@[legal_model] def art18p2s2Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (appointment.reading.source.atPosition 18 "2"
    "副检察长、检察委员会委员和检察员，由检察长提请全国人民代表大会常务委员会任免。").literalModel
    "最高人民检察院副检察长、检察委员会委员和检察员由检察长提请全国人大常委会任免。"
    "仅核对第18条第2款后半段。"
    [.art18p2s2SppMembersAppointment]

@[legal_model] def art18p2s2Mapping : LegalModel.EnumerationMapping art18p2s2Model :=
  art18p2s2Model.mapSingleExplicit "副检察长、检察委员会委员和检察员，由检察长提请全国人民代表大会常务委员会任免" [.art18p2s2SppMembersAppointment]

@[norm_projection] def art18p2s2Projection : LegalModel.EnumerationProjection art18p2s2Model :=
  art18p2s2Mapping.statement .procedure "最高人民检察院副检察长、检察委员会委员和检察员"
    (decode := art18p2s2Mapping.decodeExact
      "由检察长提请全国人民代表大会常务委员会任免"
      "副检察长、检察委员会委员和检察员，由检察长提请全国人民代表大会常务委员会任免")

@[legal_model] def art18p3s1Model : LegalModel (List SelectionAndRecusalNormClause) :=
  localElection.reading.source.literalModel
    "地方各级人民检察院检察长由本级人民代表大会选举和罢免。"
    "仅核对第18条第3款前半段。"
    [.art18p3s1LocalChiefElection]

@[legal_model] def art18p3s1Mapping : LegalModel.EnumerationMapping art18p3s1Model :=
  art18p3s1Model.mapSingleExplicit "地方各级人民检察院检察长由本级人民代表大会选举和罢免" [.art18p3s1LocalChiefElection]

@[norm_projection] def art18p3s1Projection : LegalModel.EnumerationProjection art18p3s1Model :=
  art18p3s1Mapping.statement .procedure "地方各级人民检察院检察长"
    (decode := art18p3s1Mapping.decodeExact
      "由本级人民代表大会选举和罢免"
      "地方各级人民检察院检察长由本级人民代表大会选举和罢免")

@[legal_model] def art18p3s2Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (appointment.reading.source.atPosition 18 "3"
    "副检察长、检察委员会委员和检察员，由检察长提请本级人民代表大会常务委员会任免。").literalModel
    "地方各级人民检察院副检察长、检察委员会委员和检察员由检察长提请本级人大常委会任免。"
    "仅核对第18条第3款后半段。"
    [.art18p3s2LocalMembersAppointment]

@[legal_model] def art18p3s2Mapping : LegalModel.EnumerationMapping art18p3s2Model :=
  art18p3s2Model.mapSingleExplicit "副检察长、检察委员会委员和检察员，由检察长提请本级人民代表大会常务委员会任免" [.art18p3s2LocalMembersAppointment]

@[norm_projection] def art18p3s2Projection : LegalModel.EnumerationProjection art18p3s2Model :=
  art18p3s2Mapping.statement .procedure "地方各级人民检察院副检察长、检察委员会委员和检察员"
    (decode := art18p3s2Mapping.decodeExact
      "由检察长提请本级人民代表大会常务委员会任免"
      "副检察长、检察委员会委员和检察员，由检察长提请本级人民代表大会常务委员会任免")

@[legal_model] def art18p4Model : LegalModel (List SelectionAndRecusalNormClause) :=
  appointment.reading.source.literalModel
    "地方各级人民检察院检察长的任免须报上一级人民检察院检察长提请本级人大常委会批准。"
    "仅核对第18条第4款。"
    [.art18p4LocalChiefApprovalProcedure]

@[legal_model] def art18p4Mapping : LegalModel.EnumerationMapping art18p4Model :=
  art18p4Model.mapSingleExplicit "地方各级人民检察院检察长的任免，须报上一级人民检察院检察长提请本级人民代表大会常务委员会批准"
  [.art18p4LocalChiefApprovalProcedure]

@[norm_projection] def art18p4Projection : LegalModel.EnumerationProjection art18p4Model :=
  art18p4Mapping.statement .procedure "地方各级人民检察院检察长的任免"
    (decode := art18p4Mapping.decodeExact
      "须报上一级人民检察院检察长提请本级人民代表大会常务委员会批准"
      "地方各级人民检察院检察长的任免，须报上一级人民检察院检察长提请本级人民代表大会常务委员会批准")

@[legal_model] def art18p5Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (appointment.reading.source.atPosition 18 "5"
    "省、自治区、直辖市人民检察院分院检察长、副检察长、检察委员会委员和检察员，由省、自治区、直辖市人民检察院检察长提请本级人民代表大会常务委员会任免。").literalModel
    "省级人民检察院分院检察官由省级检察院检察长提请本级人大常委会任免。"
    "仅核对第18条第5款。"
    [.art18p5BranchOfficeAppointment]

@[legal_model] def art18p5Mapping : LegalModel.EnumerationMapping art18p5Model :=
  art18p5Model.mapSingleExplicit "省、自治区、直辖市人民检察院分院检察长、副检察长、检察委员会委员和检察员，由省、自治区、直辖市人民检察院检察长提请本级人民代表大会常务委员会任免"
  [.art18p5BranchOfficeAppointment]

@[norm_projection] def art18p5Projection : LegalModel.EnumerationProjection art18p5Model :=
  art18p5Mapping.statement .procedure "省、自治区、直辖市人民检察院分院检察长、副检察长、检察委员会委员和检察员"
    (decode := art18p5Mapping.decodeExact
      "由省、自治区、直辖市人民检察院检察长提请本级人民代表大会常务委员会任免"
      "省、自治区、直辖市人民检察院分院检察长、副检察长、检察委员会委员和检察员，由省、自治区、直辖市人民检察院检察长提请本级人民代表大会常务委员会任免")

@[legal_model] def art18p6Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (appointment.reading.source.atPosition 18 "6"
    "省级人民检察院和设区的市级人民检察院依法设立作为派出机构的人民检察院的检察长、副检察长、检察委员会委员和检察员，由派出的人民检察院检察长提请本级人民代表大会常务委员会任免。").literalModel
    "派出人民检察院的检察官由派出人民检察院检察长提请本级人大常委会任免。"
    "仅核对第18条第6款。"
    [.art18p6DispatchedOfficeAppointment]

@[legal_model] def art18p6Mapping : LegalModel.EnumerationMapping art18p6Model :=
  art18p6Model.mapSingleExplicit "省级人民检察院和设区的市级人民检察院依法设立作为派出机构的人民检察院的检察长、副检察长、检察委员会委员和检察员，由派出的人民检察院检察长提请本级人民代表大会常务委员会任免"
  [.art18p6DispatchedOfficeAppointment]

@[norm_projection] def art18p6Projection : LegalModel.EnumerationProjection art18p6Model :=
  art18p6Mapping.statement .procedure
    "省级人民检察院和设区的市级人民检察院依法设立作为派出机构的人民检察院的检察长、副检察长、检察委员会委员和检察员"
    (decode := art18p6Mapping.decodeExact
      "由派出的人民检察院检察长提请本级人民代表大会常务委员会任免"
      "省级人民检察院和设区的市级人民检察院依法设立作为派出机构的人民检察院的检察长、副检察长、检察委员会委员和检察员，由派出的人民检察院检察长提请本级人民代表大会常务委员会任免")

@[legal_model] def art18p7Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (appointment.reading.source.atPosition 18 "7"
    "新疆生产建设兵团各级人民检察院、专门人民检察院的检察长、副检察长、检察委员会委员和检察员，依照全国人民代表大会常务委员会的有关规定任免。").literalModel
    "新疆生产建设兵团各级人民检察院及专门人民检察院检察官依照全国人大常委会有关规定任免。"
    "仅核对第18条第7款。"
    [.art18p7BingtuanAndSpecialOfficeAppointment]

@[legal_model] def art18p7Mapping : LegalModel.EnumerationMapping art18p7Model :=
  art18p7Model.mapSingleExplicit "新疆生产建设兵团各级人民检察院、专门人民检察院的检察长、副检察长、检察委员会委员和检察员，依照全国人民代表大会常务委员会的有关规定任免"
  [.art18p7BingtuanAndSpecialOfficeAppointment]

@[norm_projection] def art18p7Projection : LegalModel.EnumerationProjection art18p7Model :=
  art18p7Mapping.statement .procedure
    "新疆生产建设兵团各级人民检察院、专门人民检察院的检察长、副检察长、检察委员会委员和检察员"
    (decode := art18p7Mapping.decodeExact
      "依照全国人民代表大会常务委员会的有关规定任免"
      "新疆生产建设兵团各级人民检察院、专门人民检察院的检察长、副检察长、检察委员会委员和检察员，依照全国人民代表大会常务委员会的有关规定任免")

@[legal_model] def art21p1Model : LegalModel (List SelectionAndRecusalNormClause) :=
  refusalMotion.reading.source.literalModel
    "对不符合条件或违法程序当选的检察长，上一级检察院检察长有权提请本级人大常委会不批准。"
    "仅核对第21条第1款。"
    [.art21p1SuperiorChiefNonApprovalAuthority]

@[legal_model] def art21p1Mapping : LegalModel.EnumerationMapping art21p1Model :=
  art21p1Model.mapSingleExplicit "对于不具备本法规定条件或者违反法定程序被选举为人民检察院检察长的，上一级人民检察院检察长有权提请本级人民代表大会常务委员会不批准"
  [.art21p1SuperiorChiefNonApprovalAuthority]

@[norm_projection] def art21p1Projection : LegalModel.EnumerationProjection art21p1Model :=
  art21p1Mapping.statement .authority "上一级人民检察院检察长"
    (decode := art21p1Mapping.decodeExact
      "有权提请本级人民代表大会常务委员会不批准"
      "对于不具备本法规定条件或者违反法定程序被选举为人民检察院检察长的，上一级人民检察院检察长有权提请本级人民代表大会常务委员会不批准")
    (prerequisites := ["对于不具备本法规定条件或者违反法定程序被选举为人民检察院检察长的"])

@[legal_model] def art22p1s1Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (correction.reading.source.atPosition 22 "1"
    "发现违反本法规定的条件任命检察官的，任命机关应当撤销该项任命").literalModel
    "发现违反本法规定条件任命检察官的，任命机关应当撤销该项任命。"
    "仅核对第22条第1款前半段。"
    [.art22p1s1AppointingOrganRevocationDuty]

@[legal_model] def art22p1s1Mapping : LegalModel.EnumerationMapping art22p1s1Model :=
  art22p1s1Model.mapSingleExplicit "发现违反本法规定的条件任命检察官的，任命机关应当撤销该项任命" [.art22p1s1AppointingOrganRevocationDuty]

@[norm_projection] def art22p1s1Projection : LegalModel.EnumerationProjection art22p1s1Model :=
  art22p1s1Mapping.statement .duty "任命机关"
    (decode := art22p1s1Mapping.decodeExact
      "应当撤销该项任命"
      "发现违反本法规定的条件任命检察官的，任命机关应当撤销该项任命")
    (prerequisites := ["发现违反本法规定的条件任命检察官"])

@[legal_model] def art22p1s2Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (correction.reading.source.atPosition 22 "1"
    "上级人民检察院发现下级人民检察院检察官的任命违反本法规定的条件的，应当要求下级人民检察院依法提请任命机关撤销该项任命。").literalModel
    "上级人民检察院发现下级院违法任命的应当要求下级院依法提请任命机关撤销。"
    "仅核对第22条第1款后半段。"
    [.art22p1s2SuperiorOrganDemandRevocationDuty]

@[legal_model] def art22p1s2Mapping : LegalModel.EnumerationMapping art22p1s2Model :=
  art22p1s2Model.mapSingleExplicit "上级人民检察院发现下级人民检察院检察官的任命违反本法规定的条件的，应当要求下级人民检察院依法提请任命机关撤销该项任命"
  [.art22p1s2SuperiorOrganDemandRevocationDuty]

@[norm_projection] def art22p1s2Projection : LegalModel.EnumerationProjection art22p1s2Model :=
  art22p1s2Mapping.statement .duty "上级人民检察院"
    (decode := art22p1s2Mapping.decodeExact
      "应当要求下级人民检察院依法提请任命机关撤销该项任命"
      "上级人民检察院发现下级人民检察院检察官的任命违反本法规定的条件的，应当要求下级人民检察院依法提请任命机关撤销该项任命")
    (prerequisites := ["发现下级人民检察院检察官的任命违反本法规定的条件"])

@[legal_model] def art24p1IntroModel : LegalModel (List SelectionAndRecusalNormClause) :=
  incompatible.reading.source.literalModel
    "有法定亲属关系的检察官不得同时担任第24条第1款所列职务。"
    "仅核对第24条第1款主干句。"
    [.art24p1IntroKinIncompatibility]

@[legal_model] def art24p1IntroMapping : LegalModel.EnumerationMapping art24p1IntroModel :=
  art24p1IntroModel.mapSingleExplicit "检察官之间有夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系的，不得同时担任下列职务："
  [.art24p1IntroKinIncompatibility]

@[norm_projection] def art24p1IntroProjection : LegalModel.EnumerationProjection art24p1IntroModel :=
  art24p1IntroMapping.statement .prohibition
    "有夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系的检察官"
    (decode := art24p1IntroMapping.decodeExact
      "不得同时担任下列职务"
      "检察官之间有夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系的，不得同时担任下列职务：")
    (prerequisites := ["检察官之间有夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系"])

@[legal_model] def art24p1Item1Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (incompatible.reading.source.atPosition 24 "1.1"
    "（一）同一人民检察院的检察长、副检察长、检察委员会委员；").literalModel
    "第24条第1款第1项禁任同一人民检察院的检察长、副检察长、检察委员会委员。"
    "仅核对第24条第1款第1项。"
    [.art24p1Item1SameOfficeLeadersAndCommittee]

@[legal_model] def art24p1Item1Mapping : LegalModel.EnumerationMapping art24p1Item1Model :=
  art24p1Item1Model.mapSingleExplicit "（一）同一人民检察院的检察长、副检察长、检察委员会委员；" [.art24p1Item1SameOfficeLeadersAndCommittee]

@[norm_projection] def art24p1Item1Projection : LegalModel.EnumerationProjection art24p1Item1Model :=
  art24p1Item1Mapping.statement .prohibition
    "有夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系的检察官"
    (decode := art24p1Item1Mapping.decodeExact
      "不得同时担任同一人民检察院的检察长、副检察长、检察委员会委员"
      "（一）同一人民检察院的检察长、副检察长、检察委员会委员；")
    (prerequisites := ["检察官之间有夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系"])

@[legal_model] def art24p1Item2Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (incompatible.reading.source.atPosition 24 "1.2"
    "（二）同一人民检察院的检察长、副检察长和检察员；").literalModel
    "第24条第1款第2项禁任同一人民检察院的检察长、副检察长和检察员。"
    "仅核对第24条第1款第2项。"
    [.art24p1Item2SameOfficeLeadersAndOfficers]

@[legal_model] def art24p1Item2Mapping : LegalModel.EnumerationMapping art24p1Item2Model :=
  art24p1Item2Model.mapSingleExplicit "（二）同一人民检察院的检察长、副检察长和检察员；" [.art24p1Item2SameOfficeLeadersAndOfficers]

@[norm_projection] def art24p1Item2Projection : LegalModel.EnumerationProjection art24p1Item2Model :=
  art24p1Item2Mapping.statement .prohibition
    "有夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系的检察官"
    (decode := art24p1Item2Mapping.decodeExact
      "不得同时担任同一人民检察院的检察长、副检察长和检察员"
      "（二）同一人民检察院的检察长、副检察长和检察员；")
    (prerequisites := ["检察官之间有夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系"])

@[legal_model] def art24p1Item3Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (incompatible.reading.source.atPosition 24 "1.3"
    "（三）同一业务部门的检察员；").literalModel
    "第24条第1款第3项禁任同一业务部门的检察员。"
    "仅核对第24条第1款第3项。"
    [.art24p1Item3SameDepartmentOfficers]

@[legal_model] def art24p1Item3Mapping : LegalModel.EnumerationMapping art24p1Item3Model :=
  art24p1Item3Model.mapSingleExplicit "（三）同一业务部门的检察员；" [.art24p1Item3SameDepartmentOfficers]

@[norm_projection] def art24p1Item3Projection : LegalModel.EnumerationProjection art24p1Item3Model :=
  art24p1Item3Mapping.statement .prohibition
    "有夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系的检察官"
    (decode := art24p1Item3Mapping.decodeExact
      "不得同时担任同一业务部门的检察员"
      "（三）同一业务部门的检察员；")
    (prerequisites := ["检察官之间有夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系"])

@[legal_model] def art24p1Item4Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (incompatible.reading.source.atPosition 24 "1.4"
    "（四）上下相邻两级人民检察院的检察长、副检察长。").literalModel
    "第24条第1款第4项禁任上下相邻两级人民检察院的检察长、副检察长。"
    "仅核对第24条第1款第4项。"
    [.art24p1Item4AdjacentLevelLeaders]

@[legal_model] def art24p1Item4Mapping : LegalModel.EnumerationMapping art24p1Item4Model :=
  art24p1Item4Model.mapSingleExplicit "（四）上下相邻两级人民检察院的检察长、副检察长。" [.art24p1Item4AdjacentLevelLeaders]

@[norm_projection] def art24p1Item4Projection : LegalModel.EnumerationProjection art24p1Item4Model :=
  art24p1Item4Mapping.statement .prohibition
    "有夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系的检察官"
    (decode := art24p1Item4Mapping.decodeExact
      "不得同时担任上下相邻两级人民检察院的检察长、副检察长"
      "（四）上下相邻两级人民检察院的检察长、副检察长。")
    (prerequisites := ["检察官之间有夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系"])

@[legal_model] def art25p1IntroModel : LegalModel (List SelectionAndRecusalNormClause) :=
  recusal.reading.source.literalModel
    "检察官的配偶、父母、子女有第25条第1款所列情形之一的，检察官应当实行任职回避。"
    "仅核对第25条第1款主干句。"
    [.art25p1IntroFamilyPracticeRecusal]

@[legal_model] def art25p1IntroMapping : LegalModel.EnumerationMapping art25p1IntroModel :=
  art25p1IntroModel.mapSingleExplicit "检察官的配偶、父母、子女有下列情形之一的，检察官应当实行任职回避：" [.art25p1IntroFamilyPracticeRecusal]

@[norm_projection] def art25p1IntroProjection : LegalModel.EnumerationProjection art25p1IntroModel :=
  art25p1IntroMapping.statement .duty "检察官"
    (decode := art25p1IntroMapping.decodeExact
      "实行任职回避"
      "检察官的配偶、父母、子女有下列情形之一的，检察官应当实行任职回避：")
    (prerequisites := [
      "配偶、父母、子女担任该检察官所任职人民检察院辖区内律师事务所的合伙人或者设立人",
      "配偶、父母、子女在该检察官所任职人民检察院辖区内以律师身份担任诉讼代理人、辩护人，或者为诉讼案件当事人提供其他有偿法律服务"])

@[legal_model] def art25p1Item1Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (recusal.reading.source.atPosition 25 "1.1"
    "（一）担任该检察官所任职人民检察院辖区内律师事务所的合伙人或者设立人的；").literalModel
    "第25条第1款第1项列明担任辖区内律师事务所合伙人或者设立人的情形。"
    "逐项覆盖第25条第1款第1项原文。"
    [.art25p1Item1JurisdictionLawFirmPartnerOrFounder]

@[legal_model] def art25p1Item1Mapping : LegalModel.EnumerationMapping art25p1Item1Model :=
  art25p1Item1Model.mapSingleExplicit "（一）担任该检察官所任职人民检察院辖区内律师事务所的合伙人或者设立人的；"
  [.art25p1Item1JurisdictionLawFirmPartnerOrFounder]

@[legal_model] def art25p1Item2Model : LegalModel (List SelectionAndRecusalNormClause) :=
  (recusal.reading.source.atPosition 25 "1.2"
    "（二）在该检察官所任职人民检察院辖区内以律师身份担任诉讼代理人、辩护人，或者为诉讼案件当事人提供其他有偿法律服务的。").literalModel
    "第25条第1款第2项列明辖区内律师代理辩护及有偿法律服务的情形。"
    "逐项覆盖第25条第1款第2项原文。"
    [.art25p1Item2JurisdictionPaidLegalService]

@[legal_model] def art25p1Item2Mapping : LegalModel.EnumerationMapping art25p1Item2Model :=
  art25p1Item2Model.mapSingleExplicit "（二）在该检察官所任职人民检察院辖区内以律师身份担任诉讼代理人、辩护人，或者为诉讼案件当事人提供其他有偿法律服务的。"
  [.art25p1Item2JurisdictionPaidLegalService]

end CnLaw.Semantics.ProcuratorOffice.SelectionAndRecusal
