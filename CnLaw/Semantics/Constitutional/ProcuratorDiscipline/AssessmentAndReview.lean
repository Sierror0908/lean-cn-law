import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国检察官法》考核结果、惩戒程序与调离保障
2019-04-23 修订，2019-10-01 施行。https://xzfy.moj.gov.cn/c/2021-01-06/487587.shtml
先读第43至45、60条，再读第49至51条，最后联读第11、54条。
每次核同一检察官的同一事项。主体和材料一致性未确认时，个案判断待定。
列举表只给法定范围，否定仅表示所查条件不成立，不推断最终处理。
-/
namespace CnLaw.Semantics.ProcuratorDiscipline.AssessmentAndReview
open CnLaw CnLaw.Organization CnLaw.Semantics.Shared.ActionVocabulary

@[legal_auxiliary "仅在输入适用且一致时返回三值判断"]
private def inScope (s r : FactStatus) : FactStatus :=
  if s = .established then r else .undetermined

@[legal_auxiliary "三值适用域的成立条件"]
private theorem inScope_yes (s r : FactStatus) :
    inScope s r = .established ↔ s = .established ∧ r = .established := by
  cases s <;> simp [inScope]

@[legal_auxiliary "三值析取的成立条件"]
private theorem either_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model, legal_non_action] inductive Grade where
  | excellent | competent | basic | unfit
  deriving DecidableEq

@[legal_model] def grades : LegalModel (List Grade) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 43 "1"
       "优秀、称职、基本称职和不称职"
     methods := [.literal]
     conclusion := "年度考核分四等，基本称职与称职分列。"
     scopeNote := "仅列本处分句的范围。" },
   [.excellent, .competent, .basic, .unfit]⟩

@[legal_model] def gradesTerms : LegalModel.EnumerationMapping grades where
  entries := [("优秀", [.excellent]),
    ("称职", [.competent]),
    ("基本称职", [.basic]),
    ("不称职", [.unfit])]

@[legal_model, legal_action] inductive Use where
  | rank | pay | incentives | removal | demotion | dismissal
  deriving DecidableEq

@[legal_model] def uses : LegalModel (List Use) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 43 "2"
       "调整检察官等级、工资以及检察官奖惩、免职、降职、辞退"
     methods := [.literal]
     conclusion := "六类事项以考核结果为依据，奖惩合为一类，不推导具体处理。"
     scopeNote := "仅列本处分句的范围。" },
   [.rank, .pay, .incentives, .removal, .demotion, .dismissal]⟩

@[legal_model] def usesTerms : LegalModel.EnumerationMapping uses where
  entries := [("调整检察官等级", [.rank]),
    ("工资", [.pay]),
    ("检察官奖惩", [.incentives]),
    ("免职", [.removal]),
    ("降职", [.demotion]),
    ("辞退", [.dismissal])]

@[legal_model] def usesActions : LegalModel (Use → List Action) :=
  ⟨{ source := uses.reading.source
     methods := [.literal]
     conclusion := "按各行为的功能关联共享动作，保留本条的具体对象。"
     scopeNote := "仅供动作分类，不决定权限。" },
   fun
   | .rank => [.change]
   | .pay => [.change]
   | .incentives => [.reward, .discipline]
   | .removal => [.remove]
   | .demotion => [.change]
   | .dismissal => [.remove]⟩

@[legal_model] def stepGrades : LegalModel (List Grade) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 60 "2"
       "优秀、称职"
     methods := [.literal]
     conclusion := "只取可按规定晋档的两个年度等次。"
     scopeNote := "仅列本处分句的范围。" },
   [.excellent, .competent]⟩

@[legal_model] def stepGradesTerms : LegalModel.EnumerationMapping stepGrades where
  entries := [("优秀", [.excellent]),
    ("称职", [.competent])]

@[legal_model] def annual : LegalModel (FactStatus → Option Grade → Option (List Use) × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 60 "2"
       "经年度考核确定为优秀、称职的，可以按照规定晋升工资档次。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 43 "1"
       "年度考核结果分为优秀、称职、基本称职和不称职四个等次。", .relatedProvision, "确定等次全集。"⟩,
       ⟨.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 43 "2"
       "考核结果作为调整检察官等级、工资以及检察官奖惩、免职、降职、辞退的依据。", .relatedProvision, "区分依据和具体后果。"⟩]
     conclusion := "列出年度结果作为依据的事项，另核是否满足晋档等次。"
     scopeNote := "未核等次时两项待定，不判定实际晋档。"
     externalFacts := ["检察官身份与材料一致性、已确定的年度等次。"] },
   fun subject grade => match grade with
     | none => (none, .undetermined)
     | some g =>
       if subject = .established ∧ g ∈ grades.expected then
         (some uses.expected, .ofBool (decide (g ∈ stepGrades.expected)))
       else (none, .undetermined)⟩

theorem basis_all (g : Grade) :
    (annual.expected .established (some g)).1 =
      some [.rank, .pay, .incentives, .removal, .demotion, .dismissal] := by
  cases g <;> rfl

theorem step_iff (s : FactStatus) (g : Option Grade) :
    (annual.expected s g).2 = .established ↔
      s = .established ∧ (g = some .excellent ∨ g = some .competent) := by
  cases g with
  | none => simp [annual]
  | some g => cases s <;> cases g <;> decide

theorem missing_grade (s : FactStatus) (g : Option Grade) :
    annual.expected s g = (none, .undetermined) ↔
      s ≠ .established ∨ g = none := by
  cases g with
  | none => simp [annual]
  | some g => cases s <;> cases g <;> decide

example : annual.expected .established (some .basic) = (some uses.expected, .negated) := rfl

@[legal_model] def assessmentReview : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 44 "1"
       "考核结果以书面形式通知检察官本人。检察官对考核结果如果有异议，可以申请复核。"
     methods := [.literal]
     conclusion := "分查书面通知本人是否完成、本人能否申请复核。"
     scopeNote := "限已有考核结果，不以已收到书面通知为复核前提。"
     externalFacts := ["检察官及结果核实、书面通知本人、本人异议。"] },
   fun s notified disputed => (inScope s notified, inScope s disputed)⟩

theorem review_without_notice (s n d : FactStatus) :
    assessmentReview.expected s n d = (.negated, .established) ↔
      s = .established ∧ n = .negated ∧ d = .established := by
  cases s <;> cases n <;> cases d <;> decide

theorem assessment_notice_eq_notified (notified disputed : FactStatus) :
    (assessmentReview.expected .established notified disputed).1 = notified := by rfl

/-- 已书面通知时，若用 `notified.not.and disputed` 判断能否复核，
则有异议和异议未核都会误判为否定。 -/
theorem assessment_review_eq_disputed (notified disputed : FactStatus) :
    (assessmentReview.expected .established notified disputed).2 = disputed := by rfl

example : assessmentReview.expected .established .established .established =
    (.established, .established) := rfl

example : assessmentReview.expected .established .established .undetermined =
    (.established, .undetermined) := rfl

@[legal_model] def reward : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 45 "1"
       "检察官在检察工作中有显著成绩和贡献的，或者有其他突出事迹的，应当给予奖励。"
     methods := [.literal]
     conclusion := "检察工作中的显著成绩和贡献并查，其他突出事迹可独立触发。"
     scopeNote := "只判断本条奖励义务，不排除其他条文。"
     externalFacts := ["检察官身份及材料一致性、显著成绩、贡献和其他突出事迹。"] },
   fun s achievement contribution other => inScope s ((achievement.and contribution).or other)⟩

theorem reward_iff (s a c o : FactStatus) :
    reward.expected s a c o = .established ↔ s = .established ∧
      ((a = .established ∧ c = .established) ∨ o = .established) := by
  simp only [reward, inScope_yes, either_yes, FactStatus.and_eq_established_iff]

@[legal_model, legal_non_action] inductive Member where
  | prosecutor | professional | related
  deriving DecidableEq

@[legal_model] def members : LegalModel (List Member) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 49 "2"
       "检察官代表、其他从事法律职业的人员和有关方面代表"
     methods := [.literal]
     conclusion := "组成类别分别核实，不能以检察官代表人数替代其他类别。"
     scopeNote := "仅列本处分句的范围。" },
   [.prosecutor, .professional, .related]⟩

@[legal_model] def membersTerms : LegalModel.EnumerationMapping members where
  entries := [("检察官代表", [.prosecutor]),
    ("其他从事法律职业的人员", [.professional]),
    ("有关方面代表", [.related])]

@[legal_model] def half : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 49 "2"
       "其中检察官代表不少于半数。"
     methods := [.literal]
     conclusion := "代表人数乘二与全体委员人数比较，相等即足。"
     scopeNote := "只查比例，空名册或代表多于全体时无法核定。"
     externalFacts := ["同一惩戒委员会去重后的全体人数及检察官代表人数，缺任一数用 none。"] },
   fun counts => match counts with
     | none => .undetermined
     | some (total, reps) =>
       if total = 0 ∨ reps > total then .undetermined
       else if total ≤ 2 * reps then .established else .negated⟩

theorem ratio_unknown (x : Option (Nat × Nat)) :
    half.expected x = .undetermined ↔
      (match x with | none => True | some (t,r) => t = 0 ∨ r > t) := by
  rcases x with _ | ⟨t,r⟩
  · simp [half]
  · simp only [half] <;> split <;> simp_all <;> split <;> simp <;> omega

/-- 总人数为一的名册也可核比例，能否符合组成要求另查。 -/
theorem ratio_iff (t r : Nat) :
    half.expected (some (t,r)) = .established ↔ 0 < t ∧ r ≤ t ∧ t ≤ 2*r := by
  simp only [half]
  split <;> grind

theorem half_boundary (n : Nat) (h : 0 < n) :
    half.expected (some (2*n, n-1)) = .negated ∧
    half.expected (some (2*n, n)) = .established ∧
    half.expected (some (2*n, n+1)) = .established ∧
    half.expected (some (2*n+1, n)) = .negated ∧
    half.expected (some (2*n+1, n+1)) = .established := by
  simp only [half]
  repeat
    first | apply And.intro | split | rfl | omega

@[legal_model] def composition : LegalModel (FactStatus → (Member → Nat) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 49 "2"
       "检察官惩戒委员会由检察官代表、其他从事法律职业的人员和有关方面代表组成，其中检察官代表不少于半数。"
     methods := [.literal]
     conclusion := "按名册所列席位类别分别计人，三类均有且代表不少于半数。"
     scopeNote := "限已核实完整且分类一致的非空名册，兼具身份但席位归类未定时暂不判断。"
     externalFacts := ["惩戒委员会及名册核实状态，每人只计入其代表的席位类别。"] },
   fun s count =>
     let t := (members.expected.map count).sum
     if t = 0 then .undetermined else
       inScope s ((half.expected (some (t, count .prosecutor))).and
         (.ofBool (members.expected.all fun m => decide (0 < count m))))⟩

theorem composition_iff (s : FactStatus) (f : Member → Nat) :
    composition.expected s f = .established ↔ s = .established ∧
      f .professional + f .related ≤ f .prosecutor ∧
      0 < f .professional ∧ 0 < f .related := by
  have yes (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp [composition, members, half]
  split <;> simp [inScope_yes, FactStatus.and_eq_established_iff, yes] <;> grind

example : composition.expected .established (fun _ => 0) = .undetermined := rfl

example : composition.expected .established (fun m => if m = .prosecutor then 4 else 0)
    = .negated := rfl

@[legal_model] def decisionOrder : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 49 "1"
       "检察官惩戒委员会提出审查意见后，人民检察院依照有关规定作出是否予以惩戒的决定，并给予相应处理。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 49 "1"
       "负责从专业角度审查认定检察官是否存在本法第四十七条第四项、第五项规定的违反检察职责的行为", .relatedProvision, "限定事项，不预设违反职责已成立。"⟩]
     conclusion := "分别核专业审查、意见在先、检察院依规决定及相应处理。"
     scopeNote := "限本款专业审查事项，意见不预定是否惩戒。"
     externalFacts := ["第47条第4、5项所涉检察官审查事项及材料一致性、委员会已作专业审查、委员会意见先于决定、检察院依规决定、相应处理。"] },
   fun s reviewed prior decision handling =>
     inScope s (reviewed.and (prior.and (decision.and handling)))⟩

theorem decision_iff (s r p d h : FactStatus) :
    decisionOrder.expected s r p d h = .established ↔ s = .established ∧ r = .established ∧
      p = .established ∧ d = .established ∧ h = .established := by
  simp only [decisionOrder, inScope_yes, FactStatus.and_eq_established_iff]

example : decisionOrder.expected .established .established .negated .established .established =
    .negated := rfl

@[legal_model, legal_action] inductive Participation where
  | recusal | statement | evidence | defence
  deriving DecidableEq

@[legal_model] def rights : LegalModel (List Participation) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 50 "1"
       "有权申请有关人员回避，有权进行陈述、举证、辩解"
     methods := [.literal]
     conclusion := "申请回避和三项参与权分别保障。"
     scopeNote := "仅列本处分句的范围。" },
   [.recusal, .statement, .evidence, .defence]⟩

@[legal_model] def rightsTerms : LegalModel.EnumerationMapping rights where
  entries := [("申请有关人员回避", [.recusal]),
    ("陈述", [.statement]),
    ("举证", [.evidence]),
    ("辩解", [.defence])]

@[legal_model] def rightsActions : LegalModel (Participation → List Action) :=
  ⟨{ source := rights.reading.source
     methods := [.literal]
     conclusion := "按各行为的功能关联共享动作，保留本条的具体对象。"
     scopeNote := "仅供动作分类，不决定权限。" },
   fun
   | .recusal => [.request]
   | .statement => [.speak]
   | .evidence => [.submit]
   | .defence => [.speak]⟩

@[legal_model] def participate : LegalModel (FactStatus → FactStatus → Participation → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 50 "1"
       "检察官惩戒委员会审议惩戒事项时，当事检察官有权申请有关人员回避，有权进行陈述、举证、辩解。"
     methods := [.literal]
     conclusion := "当事身份已核时，按审议阶段和所问权利判断。"
     scopeNote := "只查本条权利，不要求已实际行使。"
     externalFacts := ["当事检察官及材料一致性、是否处于委员会审议阶段。"] },
   fun s stage r => inScope s (stage.and (.ofBool (decide (r ∈ rights.expected))))⟩

theorem hearing_iff (s stage : FactStatus) (r : Participation) :
    participate.expected s stage r = .established ↔
      s = .established ∧ stage = .established := by
  cases r <;> cases s <;> cases stage <;> decide

@[legal_model] def objection : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 51 "1"
       "检察官惩戒委员会作出的审查意见应当送达当事检察官。当事检察官对审查意见有异议的，可以向惩戒委员会提出，惩戒委员会应当对异议及其理由进行审查，作出决定。"
     methods := [.literal]
     conclusion := "分查尚待送达和可向委员会提出异议，不以送达完成限制提出。"
     scopeNote := "限已有委员会审查意见，未判断最终惩戒决定的救济。"
     externalFacts := ["当事检察官与意见已核实且材料一致、送达、对意见有异议。"] },
   fun s served disputed => (inScope s served.not, inScope s disputed)⟩

@[legal_model] def response : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := objection.reading.source
     methods := [.literal]
     conclusion := "已向委员会提出异议时，分别核查异议、理由和委员会决定。"
     scopeNote := "只核履行情况，未确认提出时不作结论。"
     externalFacts := ["当事检察官已就意见向委员会提出异议且材料一致、委员会审查异议、审查理由、作出决定。"] },
   fun filed issue reasons decided => inScope filed (issue.and (reasons.and decided))⟩

theorem outstanding_service (s delivered d : FactStatus) :
    objection.expected s delivered d = (.established, .established) ↔
      s = .established ∧ delivered = .negated ∧ d = .established := by
  cases s <;> cases delivered <;> cases d <;> decide

theorem pending_service_eq_not_served (served disputed : FactStatus) :
    (objection.expected .established served disputed).1 = served.not := by rfl

/-- 已送达时，若用 `served.not.and disputed` 判断能否提出异议，
则有异议和异议未核都会误判为否定。 -/
theorem procurator_objection_eq_disputed (served disputed : FactStatus) :
    (objection.expected .established served disputed).2 = disputed := by rfl

example : objection.expected .established .established .established =
    (.negated, .established) := rfl

example : objection.expected .established .established .undetermined =
    (.negated, .undetermined) := rfl

theorem response_iff (f i r d : FactStatus) :
    response.expected f i r d = .established ↔ f = .established ∧
      i = .established ∧ r = .established ∧ d = .established := by
  simp only [response, inScope_yes, FactStatus.and_eq_established_iff]

/-- 未确认已提出异议时，无论三项履行事实如何，均待核。
即使三项都已确认，把此分支改为否定也会违反本定理。 -/
theorem response_undetermined_of_filing_not_established (f i r d : FactStatus)
    (hf : f ≠ .established) : response.expected f i r d = .undetermined := by
  cases f <;> first | rfl | exact (hf rfl).elim

example : response.expected .undetermined .established .established .established =
    .undetermined := rfl

example : response.expected .negated .established .established .established =
    .undetermined := rfl

example : response.expected .established .established .established .established =
    .established := rfl

example : response.expected .established .established .negated .established =
    .negated := rfl

@[legal_model, legal_action] inductive Measure where
  | transfer | removal | demotion | dismissal | sanction
  deriving DecidableEq

@[legal_model] def measures : LegalModel (List Measure) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 11 "1.2"
       "调离、免职、降职、辞退或者处分"
     methods := [.literal]
     conclusion := "五种措施均受事由和程序保障。"
     scopeNote := "仅列本处分句的范围。" },
   [.transfer, .removal, .demotion, .dismissal, .sanction]⟩

@[legal_model] def measuresTerms : LegalModel.EnumerationMapping measures where
  entries := [("调离", [.transfer]),
    ("免职", [.removal]),
    ("降职", [.demotion]),
    ("辞退", [.dismissal]),
    ("处分", [.sanction])]

@[legal_model] def measuresActions : LegalModel (Measure → List Action) :=
  ⟨{ source := measures.reading.source
     methods := [.literal]
     conclusion := "按各行为的功能关联共享动作，保留本条的具体对象。"
     scopeNote := "仅供动作分类，不决定权限。" },
   fun
   | .transfer => [.change]
   | .removal => [.remove]
   | .demotion => [.change]
   | .dismissal => [.remove]
   | .sanction => [.discipline]⟩

@[legal_model] def safeguard : LegalModel (FactStatus → Measure → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 11 "1.2"
       "非因法定事由、非经法定程序，不被调离、免职、降职、辞退或者处分；"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 11 "1"
       "检察官享有下列权利：", .relatedProvision, "限定主体。"⟩]
     conclusion := "五种措施均须有法定事由且经过法定程序。"
     scopeNote := "成立仅指两项必要条件满足。"
     externalFacts := ["检察官身份及材料一致性、拟采取的措施、法定事由及程序。"] },
   fun s m ground procedure =>
     inScope s ((FactStatus.ofBool (decide (m ∈ measures.expected))).and
       (ground.and procedure))⟩

theorem safeguard_iff (s g p : FactStatus) (m : Measure) :
    safeguard.expected s m g p = .established ↔
      s = .established ∧ g = .established ∧ p = .established := by
  cases m <;> simp only [safeguard, inScope_yes, FactStatus.and_eq_established_iff]
    <;> exact and_congr_right fun _ => and_iff_right (by decide)

@[legal_model, legal_non_action] inductive ExceptionGround where
  | recusal | rotation | reorganization | misconduct | other
  deriving DecidableEq

@[legal_model] def recusalGround : LegalModel (List ExceptionGround) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 54 "1.1"
       "按规定需要任职回避的；"
     methods := [.literal]
     conclusion := "按规定须回避才适用。"
     scopeNote := "只识别本项完整情形。" },
   [.recusal]⟩

@[legal_model] def recusalGroundTerms : LegalModel.EnumerationMapping recusalGround where
  entries := [("按规定需要任职回避的", [.recusal])]

@[legal_model] def rotationGround : LegalModel (List ExceptionGround) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 54 "1.2"
       "按规定实行任职交流的；"
     methods := [.literal]
     conclusion := "按规定实行交流才适用。"
     scopeNote := "只识别本项完整情形。" },
   [.rotation]⟩

@[legal_model] def rotationGroundTerms : LegalModel.EnumerationMapping rotationGround where
  entries := [("按规定实行任职交流的", [.rotation])]

@[legal_model] def reorganizationGround : LegalModel (List ExceptionGround) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 54 "1.3"
       "因机构调整、撤销、合并或者缩减编制员额需要调整工作的；"
     methods := [.literal]
     conclusion := "组织变化须导致工作调整需要。"
     scopeNote := "只识别本项完整情形。" },
   [.reorganization]⟩

@[legal_model] def reorganizationGroundTerms : LegalModel.EnumerationMapping reorganizationGround where
  entries := [("因机构调整、撤销、合并或者缩减编制员额需要调整工作的", [.reorganization])]

@[legal_model] def misconductGround : LegalModel (List ExceptionGround) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 54 "1.4"
       "因违纪违法不适合在检察业务岗位工作的；"
     methods := [.literal]
     conclusion := "违纪违法须导致不适合本岗。"
     scopeNote := "只识别本项完整情形。" },
   [.misconduct]⟩

@[legal_model] def misconductGroundTerms : LegalModel.EnumerationMapping misconductGround where
  entries := [("因违纪违法不适合在检察业务岗位工作的", [.misconduct])]

@[legal_model] def otherGround : LegalModel (List ExceptionGround) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 54 "1.5"
       "法律规定的其他情形。"
     methods := [.literal]
     conclusion := "其他情形须由法律规定。"
     scopeNote := "只识别本项完整情形。" },
   [.other]⟩

@[legal_model] def otherGroundTerms : LegalModel.EnumerationMapping otherGround where
  entries := [("法律规定的其他情形", [.other])]

/-- 每一项按本项的完整事实核实，第三、四项均包含因果联系。 -/
@[legal_model] def exceptions : LegalModel ((ExceptionGround → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_027", "2019-10-01"⟩ 54 "1"
       "除下列情形外，不得将检察官调离检察业务岗位："
     methods := [.literal, .systematic]
     supporting := [⟨recusalGround.reading.source, .relatedProvision, "第1项例外。"⟩,
       ⟨rotationGround.reading.source, .relatedProvision, "第2项例外。"⟩,
       ⟨reorganizationGround.reading.source, .relatedProvision, "第3项例外。"⟩,
       ⟨misconductGround.reading.source, .relatedProvision, "第4项例外。"⟩,
       ⟨otherGround.reading.source, .relatedProvision, "第5项例外。"⟩]
     conclusion := "五项择一，无一成立且尚有未核项时待定。"
     scopeNote := "仅核调离检察业务岗位的事由。"
     externalFacts := ["各项完整事实的核定结果。"] },
   fun f =>
     let grounds := recusalGround.expected ++ rotationGround.expected ++
       reorganizationGround.expected ++ misconductGround.expected ++ otherGround.expected
     grounds.foldr (fun x acc => (f x).or acc) .negated⟩

@[legal_model] def transfer : LegalModel (FactStatus → (ExceptionGround → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := exceptions.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨safeguard.reading.source, .relatedProvision, "适用调离的程序保障。"⟩]
     conclusion := "先查是否命中例外，再将该结果作为调离事由，另查法定程序。"
     scopeNote := "仅查调离检察业务岗位，不推出免职或授权。"
     externalFacts := ["业务岗位检察官及材料一致性、各项完整事实、法定程序。"] },
   fun s f p => (inScope s (exceptions.expected f), safeguard.expected s .transfer (exceptions.expected f) p)⟩

theorem transfer_iff (s p : FactStatus) (f : ExceptionGround → FactStatus) :
    (transfer.expected s f p).2 = .established ↔ s = .established ∧
      (∃ x, f x = .established) ∧ p = .established := by
  simp only [transfer, safeguard_iff, exceptions, recusalGround, rotationGround, reorganizationGround,
    misconductGround, otherGround, List.cons_append, List.nil_append, List.foldr, either_yes]
  constructor
  · rintro ⟨hs, h, hp⟩
    refine ⟨hs, ?_, hp⟩
    rcases h with h | h | h | h | h | h
    · exact ⟨.recusal, h⟩
    · exact ⟨.rotation, h⟩
    · exact ⟨.reorganization, h⟩
    · exact ⟨.misconduct, h⟩
    · exact ⟨.other, h⟩
    · contradiction
  · rintro ⟨hs, ⟨x, hx⟩, hp⟩
    refine ⟨hs, ?_, hp⟩
    cases x <;> simp [hx]

theorem exception_without_procedure (f : ExceptionGround → FactStatus)
    (h : ∃ x, f x = .established) :
    transfer.expected .established f .negated = (.established, .negated) := by
  have hg := (transfer_iff .established .established f).mpr ⟨rfl, h, rfl⟩
  have g := ((safeguard_iff .established (exceptions.expected f) .established .transfer).mp hg).2.1
  simp only [transfer, g]
  rfl

theorem no_exception (p : FactStatus) :
    transfer.expected .established (fun _ => .negated) p = (.negated, .negated) := by
  cases p <;> rfl

theorem unresolved_other (p : FactStatus) :
    transfer.expected .established (fun x => if x = .other then .undetermined else .negated) p =
      (.undetermined, FactStatus.undetermined.and p) := by
  cases p <;> rfl

-- 同一版别的主引和辅引按顺序核对，防止把引句移到相邻条款。
/- 各项判断的完整返回值。适用条件未确认时，不把证据不足当作否定。 -/

theorem procurator_uses_actions_result (u : Use) :
    usesActions.expected u = match u with
      | .rank | .pay | .demotion => [.change]
      | .incentives => [.reward, .discipline]
      | .removal | .dismissal => [.remove] := by
  cases u <;> rfl

theorem procurator_annual_result (s : FactStatus) (g : Option Grade) :
    annual.expected s g =
      if s = .established then
        match g with
        | none => (none, .undetermined)
        | some grade =>
          (some [.rank, .pay, .incentives, .removal, .demotion, .dismissal],
            if grade = .excellent ∨ grade = .competent then .established else .negated)
      else (none, .undetermined) := by
  cases g with
  | none => cases s <;> rfl
  | some grade => cases s <;> cases grade <;> rfl

theorem procurator_assessment_result (s notified disputed : FactStatus) :
    assessmentReview.expected s notified disputed =
      if s = .established then (notified, disputed) else (.undetermined, .undetermined) := by
  cases s <;> rfl

theorem procurator_reward_result (s a c o : FactStatus) :
    reward.expected s a c o =
      if s = .established then (a.and c).or o else .undetermined := by
  rfl

theorem procurator_ratio_result (counts : Option (Nat × Nat)) :
    half.expected counts = match counts with
      | none => .undetermined
      | some (t, r) =>
        if 0 < t ∧ r ≤ t then
          if 2 * r < t then .negated else .established
        else .undetermined := by
  rcases counts with _ | ⟨t, r⟩
  · rfl
  · simp only [half]
    split <;> split <;> simp_all <;> grind

theorem procurator_composition_result (s : FactStatus) (f : Member → Nat) :
    composition.expected s f =
      if s = .established ∧ 0 < f .prosecutor + f .professional + f .related then
        if 0 < f .professional ∧ 0 < f .related ∧
            f .professional + f .related ≤ f .prosecutor then .established else .negated
      else .undetermined := by
  have status (b : Bool) : FactStatus.ofBool b =
      if b then .established else .negated := by cases b <;> rfl
  cases s <;> simp [composition, members, half, inScope, status]
  all_goals repeat first | rfl | omega | split

theorem procurator_decision_result (s r p d h : FactStatus) :
    decisionOrder.expected s r p d h =
      if s = .established then r.and (p.and (d.and h)) else .undetermined := by
  rfl

theorem procurator_rights_actions_result (r : Participation) :
    rightsActions.expected r = match r with
      | .recusal => [.request]
      | .statement | .defence => [.speak]
      | .evidence => [.submit] := by
  cases r <;> rfl

theorem procurator_hearing_result (s stage : FactStatus) (r : Participation) :
    participate.expected s stage r =
      if s = .established then stage else .undetermined := by
  cases r <;> cases s <;> cases stage <;> rfl

theorem procurator_objection_result (s served disputed : FactStatus) :
    objection.expected s served disputed =
      if s = .established then (served.not, disputed) else (.undetermined, .undetermined) := by
  cases s <;> rfl

theorem procurator_response_result (filed issue reasons decided : FactStatus) :
    response.expected filed issue reasons decided =
      if filed = .established then issue.and (reasons.and decided) else .undetermined := by
  rfl

theorem procurator_measures_actions_result (m : Measure) :
    measuresActions.expected m = match m with
      | .transfer | .demotion => [.change]
      | .removal | .dismissal => [.remove]
      | .sanction => [.discipline] := by
  cases m <;> rfl

theorem procurator_safeguard_result (s g p : FactStatus) (m : Measure) :
    safeguard.expected s m g p =
      if s = .established then g.and p else .undetermined := by
  have left (x : FactStatus) : FactStatus.established.and x = x := by cases x <;> rfl
  cases m <;> cases s <;> first | rfl | exact left (g.and p)

/-- 任一事由成立即成立，五项全否才否定，其余待核。 -/
theorem procurator_exceptions_result (f : ExceptionGround → FactStatus) :
    exceptions.expected f =
      (f .recusal).or ((f .rotation).or ((f .reorganization).or
        ((f .misconduct).or (f .other)))) := by
  have right (x : FactStatus) : x.or .negated = x := by cases x <;> rfl
  simp only [exceptions, recusalGround, rotationGround, reorganizationGround,
    misconductGround, otherGround, List.cons_append, List.nil_append, List.foldr, right]

/-- 程序只影响第二项。仅任职交流成立且程序成立时，若将首项改为否，
会把下例的（是，是）改成（否，是），违反此等式。 -/
theorem procurator_transfer_result (s p : FactStatus) (f : ExceptionGround → FactStatus) :
    transfer.expected s f p =
      let ground := (f .recusal).or ((f .rotation).or ((f .reorganization).or
        ((f .misconduct).or (f .other))))
      if s = .established then (ground, ground.and p) else (.undetermined, .undetermined) := by
  simp only [transfer, procurator_safeguard_result, procurator_exceptions_result]
  cases s <;> rfl

example (p : FactStatus) :
    transfer.expected .established (fun x => if x = .rotation then .established else .negated) p =
      (.established, p) := by
  cases p <;> rfl

example :
    let rs := [grades.reading, uses.reading, stepGrades.reading, annual.reading,
      assessmentReview.reading, reward.reading, members.reading, half.reading,
      composition.reading, decisionOrder.reading, rights.reading, participate.reading,
      objection.reading, measures.reading, safeguard.reading, exceptions.reading]
    (rs.flatMap fun r => (r.source :: r.supporting.map (·.source)).map (·.provision)) =
      ([(43,"1"), (43,"2"), (60,"2"), (60,"2"), (43,"1"), (43,"2"),
        (44,"1"), (45,"1"), (49,"2"), (49,"2"), (49,"2"), (49,"1"), (49,"1"),
        (50,"1"), (50,"1"), (51,"1"), (11,"1.2"), (11,"1.2"), (11,"1"),
        (54,"1"), (54,"1.1"), (54,"1.2"), (54,"1.3"), (54,"1.4"), (54,"1.5")] :
        List (ArticleId × String)).map (fun p => ⟨.registered "cn_02_027", "2019-10-01", p.1, p.2⟩) := by
  rfl

end CnLaw.Semantics.ProcuratorDiscipline.AssessmentAndReview
