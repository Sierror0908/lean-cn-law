import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》学生锻炼保障与体育纠纷救济
2022年6月24日修订，2023年1月1日起施行。
https://www.sport.gov.cn/n10503/c24405484/content.html

第26、27条分别核对课程和在校锻炼。第92、95、96条分开判断事项范围、
申请依据、内部机制和申请期间，第98条另查撤销申请与法院审查。
学校履行情况不直接决定体育仲裁管辖。每次只核同一学生的一个在校日，
或同一当事人的一个争议事项。所有期间均输入自相应收件起依法计入的日数。
-/

namespace CnLaw.Semantics.Sports.Participation
open CnLaw CnLaw.Organization

/-- 学校按国家规定开齐开足与课时被占用各自取证。 -/
@[legal_model] def classes : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 26 "1"
        "学校必须按照国家有关规定开齐开足体育课，确保体育课时不被占用。"
     methods := [.literal]
     conclusion := "须同时开齐开足、没有占课，不能以课外锻炼抵销占课。"
     scopeNote := "只查学校课程安排及占课，不设全国统一课时数。"
     externalFacts := ["按适用规定开齐开足、体育课时被占用。"] },
   fun full occupied => full.and occupied.not⟩

theorem classes_iff (full occupied : FactStatus) :
    classes.expected full occupied = .established ↔
      full = .established ∧ occupied = .negated := by
  cases full <;> cases occupied <;> decide

/-- 另列时长结果，避免计划缺失掩盖已达时长。按整秒计，未知不填零。 -/
@[legal_model] def exercise :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 27 "1"
        "学校应当将在校内开展的学生课外体育活动纳入教学计划，与体育课教学内容相衔接，保障学生在校期间每天参加不少于一小时体育锻炼。"
     methods := [.literal]
     conclusion := "不少于含一小时本数。纳入计划、内容衔接和每日保障须同时满足。"
     scopeNote := "仅核学校对学生在校期间的保障，不以周平均代替每日要求。"
     assumptions := ["一小时折合3600秒，输入可保障的锻炼时长，取完整秒。"]
     externalFacts := ["校内课外体育活动纳入计划、内容衔接、该日可保障时长。"] },
   fun planned linked seconds =>
     let enough := match seconds with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (3600 ≤ n))
     (enough, planned.and (linked.and enough))⟩

theorem exercise_iff (p l : FactStatus) (n : Nat) :
    (exercise.expected p l (some n)).2 = .established ↔
      p = .established ∧ l = .established ∧ 3600 ≤ n := by
  by_cases h : 3600 ≤ n <;>
    simp [exercise, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

theorem missing_duration (p l : FactStatus) :
    (exercise.expected p l none).1 = .undetermined ∧
    (exercise.expected p l none).2 ≠ .established := by
  cases p <;> cases l <;> decide

theorem duration_edges (p l : FactStatus) :
    (exercise.expected p l (some 3599)).1 = .negated ∧
    (exercise.expected p l (some 3600)).1 = .established ∧
    (exercise.expected p l (some 3601)).1 = .established := by
  exact ⟨rfl, rfl, rfl⟩

example : classes.expected .established .established = .negated ∧
    (exercise.expected .established .established (some 3600)).2 = .established := by decide

/-- 三个纠纷类别。第一项整体核定主体、管理依据、处理决定与不服，第三项限竞技体育。 -/
@[legal_model, legal_non_action] inductive Dispute where
  | discipline | registrationOrTransfer | otherCompetitive
  deriving DecidableEq

@[legal_model] def disputes : LegalModel (List Dispute) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 92 "1"
        "当事人可以根据仲裁协议、体育组织章程、体育赛事规则等，对下列纠纷申请体育仲裁："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 92 "1.1"
        "（一）对体育社会组织、运动员管理单位、体育赛事活动组织者按照兴奋剂管理或者其他管理规定作出的取消参赛资格、取消比赛成绩、禁赛等处理决定不服发生的纠纷；", .relatedProvision, "第1项独立列举。"⟩,
       ⟨.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 92 "1.2"
        "（二）因运动员注册、交流发生的纠纷；", .relatedProvision, "第2项独立列举。"⟩,
       ⟨.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 92 "1.3"
        "（三）在竞技体育活动中发生的其他纠纷。", .relatedProvision, "第3项独立列举。"⟩]
     conclusion := "三项择一。第一项含兴奋剂及其他管理规定，第二项注册或交流均可。"
     scopeNote := "只列纠纷类型，申请依据中的等不封闭。处理决定也不限于三例。" },
   [.discipline, .registrationOrTransfer, .otherCompetitive]⟩

@[legal_model] def disputeTerms : LegalModel.EnumerationMapping disputes where
  entries := [("对体育社会组织、运动员管理单位、体育赛事活动组织者按照兴奋剂管理或者其他管理规定作出的取消参赛资格、取消比赛成绩、禁赛等处理决定不服发生的纠纷", [.discipline]),
    ("因运动员注册、交流发生的纠纷", [.registrationOrTransfer]),
    ("在竞技体育活动中发生的其他纠纷", [.otherCompetitive])]
  termsPresent := by decide +kernel
  distinctTerms := by decide +kernel

/-- 第二款的两类排除均按转致法律独立核定。 -/
@[legal_model, legal_non_action] inductive Exclusion where
  | arbitrable | labour
  deriving DecidableEq

@[legal_model] def exclusions : LegalModel (List Exclusion) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 92 "2"
        "《中华人民共和国仲裁法》规定的可仲裁纠纷和《中华人民共和国劳动争议调解仲裁法》规定的劳动争议，不属于体育仲裁范围。"
     methods := [.literal]
     conclusion := "两类各自排除，无须同时属于两类。"
     scopeNote := "不从合同名称或运动员身份推定争议性质。" },
   [.arbitrable, .labour]⟩

@[legal_model] def exclusionTerms : LegalModel.EnumerationMapping exclusions where
  entries := [("《中华人民共和国仲裁法》规定的可仲裁纠纷", [.arbitrable]),
    ("《中华人民共和国劳动争议调解仲裁法》规定的劳动争议", [.labour])]

/-- 第一项输出为事项范围，第二项再核当事人的申请依据。 -/
@[legal_model] def screening : LegalModel
    ((Dispute → FactStatus) → (Exclusion → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := disputes.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨exclusions.reading.source, .relatedProvision, "第二款优先排除。"⟩]
     conclusion := "至少一类纠纷成立且两项排除均否定，才肯定事项范围。另核有无申请依据。"
     scopeNote := "仅核第92条，未判断是否受理。"
     externalFacts := ["各项纠纷与排除事实、仲裁协议或章程或赛事规则等有效依据。"] },
   fun d x basis =>
     let included := disputes.expected.foldr (fun k r => (d k).or r) .negated
     let excluded := exclusions.expected.foldr (fun k r => (x k).or r) .negated
     let inside := included.and excluded.not
     (inside, inside.and basis)⟩

@[legal_auxiliary "三值析取的真值表，供多项折叠证明复用"]
private theorem eitherFact (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的真值表"]
private theorem negativeFact (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

theorem screening_iff (d : Dispute → FactStatus) (x : Exclusion → FactStatus) (b : FactStatus) :
    (screening.expected d x b).2 = .established ↔
      ((d .discipline = .established ∨ d .registrationOrTransfer = .established ∨
        d .otherCompetitive = .established) ∧
        x .arbitrable = .negated ∧ x .labour = .negated) ∧ b = .established := by
  simp [screening, disputes, exclusions, FactStatus.and_eq_established_iff, eitherFact,
    negativeFact, FactStatus.or_eq_negated_iff]

theorem exclusion_controls (d : Dispute → FactStatus) (x : Exclusion → FactStatus) (b : FactStatus)
    (h : x .arbitrable = .established ∨ x .labour = .established) :
    screening.expected d x b = (.negated, .negated) := by
  have e : (x .arbitrable).or ((x .labour).or .negated) = .established :=
    (eitherFact _ _).2 (h.imp_right fun v => (eitherFact _ _).2 (.inl v))
  simp only [screening, disputes, exclusions, List.foldr, e]
  cases (d .discipline).or ((d .registrationOrTransfer).or ((d .otherCompetitive).or .negated)) <;> rfl

example : screening.expected (fun k => if k = .registrationOrTransfer then .established else .negated)
    (fun k => if k = .labour then .undetermined else .negated) .established =
      (.undetermined, .undetermined) := by decide

/-- 外层缺值表示机制有无不明，内层缺值表示已确认没有机制。
有机制时核其是否及时处理，避免同时输入“没有机制”和“已及时处理”。 -/
@[legal_model] def internalRoute :
    LegalModel (FactStatus → Option (Option FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 95 "2"
        "体育组织没有内部纠纷解决机制或者内部纠纷解决机制未及时处理纠纷的，当事人可以申请体育仲裁。"
     methods := [.systematic]
     supporting := [⟨screening.reading.source, .relatedProvision, "另查第92条两款。"⟩]
     conclusion := "第92条筛查通过且没有机制或已有机制未及时处理时，可循本款申请。"
     scopeNote := "只查本款路径，及时处理不排斥对结果不服的申请。"
     externalFacts := ["第92条筛查结果、内部机制存在及处理及时性。"] },
   fun eligible mechanism => eligible.and (match mechanism with
     | none => .undetermined
     | some none => .established
     | some (some timely) => timely.not)⟩

theorem internal_iff (e : FactStatus) (m : Option (Option FactStatus)) :
    internalRoute.expected e m = .established ↔
      e = .established ∧ (m = some none ∨ m = some (some .negated)) := by
  cases m with
  | none => cases e <;> decide
  | some t =>
    cases t with
    | none => cases e <;> decide
    | some v => cases e <;> cases v <;> decide

theorem unknown_mechanism (e : FactStatus) :
    internalRoute.expected e none = internalRoute.expected e (some (some .undetermined)) ∧
    internalRoute.expected e none ≠ .established := by
  cases e <;> decide

/-- 单次收件。只有对所列决定或内部结果不服才按此条查期限。 -/
@[legal_model] def challengeTime :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 96 "1"
        "对体育社会组织、运动员管理单位、体育赛事活动组织者的处理决定或者内部纠纷解决机制处理结果不服的，当事人自收到处理决定或者纠纷处理结果之日起二十一日内申请体育仲裁。"
     methods := [.literal]
     conclusion := "任一类不服触发期间，计入第21日仍在期内。"
     scopeNote := "无触发或收件计日未明时不判断迟延，不为单纯注册争议另造起算日。"
     externalFacts := ["不服所列三类主体的决定、不服内部结果、自收到对应文书计入的日数。"] },
   fun decision result days =>
     if decision.or result = .established then
       match days with
       | none => .undetermined
       | some n => FactStatus.ofBool (decide (n ≤ 21))
     else .undetermined⟩

theorem challenge_iff (d r : FactStatus) (n : Nat) :
    challengeTime.expected d r (some n) = .established ↔
      (d = .established ∨ r = .established) ∧ n ≤ 21 := by
  rw [← eitherFact]
  by_cases t : d.or r = .established <;> by_cases h : n ≤ 21 <;>
    simp [challengeTime, t, h, FactStatus.ofBool]

theorem challenge_unknown (d r : FactStatus) (days : Option Nat) :
    challengeTime.expected d r days = .undetermined ↔
      (d ≠ .established ∧ r ≠ .established) ∨ days = none := by
  cases days with
  | none => cases d <;> cases r <;> decide
  | some n => by_cases h : n ≤ 21 <;> simp [challengeTime, eitherFact, h, FactStatus.ofBool]

theorem challenge_edges (d r : FactStatus) (h : d.or r = .established) :
    challengeTime.expected d r (some 20) = .established ∧
    challengeTime.expected d r (some 21) = .established ∧
    challengeTime.expected d r (some 22) = .negated := by
  simp only [challengeTime, h, ite_true]
  decide

/-- 第一款六项撤销事由，第二款公共利益另行判断。 -/
@[legal_model, legal_non_action] inductive Ground where
  | lawError | outside | procedure | forgery | concealment | misconduct
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "1"
        "有下列情形之一的，当事人可以自收到仲裁裁决书之日起三十日内向体育仲裁委员会所在地的中级人民法院申请撤销裁决："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "1.1"
        "（一）适用法律、法规确有错误的；", .relatedProvision, "第1项独立列举。"⟩,
       ⟨.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "1.2"
        "（二）裁决的事项不属于体育仲裁受理范围的；", .relatedProvision, "第2项独立列举。"⟩,
       ⟨.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "1.3"
        "（三）仲裁庭的组成或者仲裁的程序违反有关规定，足以影响公正裁决的；", .relatedProvision, "第3项独立列举。"⟩,
       ⟨.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "1.4"
        "（四）裁决所根据的证据是伪造的；", .relatedProvision, "第4项独立列举。"⟩,
       ⟨.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "1.5"
        "（五）对方当事人隐瞒了足以影响公正裁决的证据的；", .relatedProvision, "第5项独立列举。"⟩,
       ⟨.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "1.6"
        "（六）仲裁员在仲裁该案时有索贿受贿、徇私舞弊、枉法裁决行为的。", .relatedProvision, "第6项独立列举。"⟩]
     conclusion := "六项中任何一项均可构成申请事由。"
     scopeNote := "仅列第一款事由，未判断法院是否核实。" },
   [.lawError, .outside, .procedure, .forgery, .concealment, .misconduct]⟩

@[legal_model] def groundTerms : LegalModel.EnumerationMapping grounds where
  entries := [("适用法律、法规确有错误的", [.lawError]),
    ("裁决的事项不属于体育仲裁受理范围的", [.outside]),
    ("仲裁庭的组成或者仲裁的程序违反有关规定，足以影响公正裁决的", [.procedure]),
    ("裁决所根据的证据是伪造的", [.forgery]),
    ("对方当事人隐瞒了足以影响公正裁决的证据的", [.concealment]),
    ("仲裁员在仲裁该案时有索贿受贿、徇私舞弊、枉法裁决行为的", [.misconduct])]
  termsPresent := by decide +kernel
  distinctTerms := by decide +kernel

/-- 每次核同一裁决。第三项的影响须可归于所查违规，第五项另核被隐瞒证据的重要性。 -/
@[legal_model] structure AwardFacts where
  wrongLaw : FactStatus       -- 适用法律或法规确有错误
  inScope : FactStatus        -- 事项在受理范围内，不能用有无协议代替
  composition : FactStatus    -- 组成违规
  process : FactStatus        -- 程序违规
  material : FactStatus       -- 上述违规足以影响公正裁决
  reliedOnForgery : FactStatus -- 裁决所依据的证据系伪造
  withheld : FactStatus       -- 对方隐瞒证据
  decisive : FactStatus       -- 该证据足以影响公正裁决
  corruption : FactStatus     -- 仲裁员在本案中有第六项所列行为之一

@[legal_model] def anyGround : LegalModel (AwardFacts → FactStatus) :=
  ⟨{ source := grounds.reading.source
     methods := [.literal]
     supporting := grounds.reading.supporting
     conclusion := "组成或程序违规均须足以影响公正，隐瞒证据也有独立的影响要求。"
     scopeNote := "逐项核定，不从规则违反推定实质影响。"
     externalFacts := ["各项基础事实及影响程度，事项范围可取第92条筛查的首个输出。"] },
   fun f =>
     let status : Ground → FactStatus
       | .lawError => f.wrongLaw
       | .outside => f.inScope.not
       | .procedure => (f.composition.or f.process).and f.material
       | .forgery => f.reliedOnForgery
       | .concealment => f.withheld.and f.decisive
       | .misconduct => f.corruption
     grounds.expected.foldr (fun g r => (status g).or r) .negated⟩

theorem ground_iff (f : AwardFacts) :
    anyGround.expected f = .established ↔
      f.wrongLaw = .established ∨ f.inScope = .negated ∨
      ((f.composition = .established ∨ f.process = .established) ∧ f.material = .established) ∨
      f.reliedOnForgery = .established ∨
      (f.withheld = .established ∧ f.decisive = .established) ∨ f.corruption = .established := by
  simp [anyGround, grounds, eitherFact, negativeFact, FactStatus.and_eq_established_iff]

/-- 对同一争议，任一法定排除足以触发越界事由，不依赖申请依据。 -/
theorem excluded_award (d : Dispute → FactStatus) (x : Exclusion → FactStatus)
    (b : FactStatus) (f : AwardFacts)
    (h : x .arbitrable = .established ∨ x .labour = .established) :
    anyGround.expected { f with inScope := (screening.expected d x b).1 } = .established := by
  apply (ground_iff _).2
  exact .inr (.inl (congrArg Prod.fst (exclusion_controls d x b h)))

/-- 第一项输出只查收件期限，第二项合查事由、期限及管辖法院。 -/
@[legal_model] def petition :
    LegalModel (AwardFacts → FactStatus → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := grounds.reading.source
     methods := [.literal]
     supporting := grounds.reading.supporting
     conclusion := "第30日仍在期内，向委员会所在地的中级人民法院申请，至少一项事由成立。"
     scopeNote := "只查当事人申请，不输出法院裁判。"
     externalFacts := ["前述事由、受申请法院是否符合地域与级别、自收到裁决书计入的日数。"] },
   fun f court days =>
     let timely := match days with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (n ≤ 30))
     (timely, timely.and (court.and (anyGround.expected f)))⟩

theorem petition_iff (f : AwardFacts) (c : FactStatus) (n : Nat) :
    (petition.expected f c (some n)).2 = .established ↔
      n ≤ 30 ∧ c = .established ∧ anyGround.expected f = .established := by
  by_cases h : n ≤ 30 <;> simp [petition, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

theorem petition_edges (f : AwardFacts) (c : FactStatus) :
    (petition.expected f c (some 29)).2 = c.and (anyGround.expected f) ∧
    (petition.expected f c (some 30)).2 = c.and (anyGround.expected f) ∧
    (petition.expected f c (some 31)).2 = .negated := by
  exact ⟨FactStatus.established_and _, FactStatus.established_and _, rfl⟩

theorem missing_award_time (f : AwardFacts) (c : FactStatus) :
    (petition.expected f c none).1 = .undetermined ∧
    (petition.expected f c none).2 ≠ .established :=
  ⟨rfl, (FactStatus.and_undetermined_not_established _).2⟩

/-- 法院进入实体审查时，输入合议庭审查核实的事实，另查法院对公共利益的认定。 -/
@[legal_model] def mustVacate : LegalModel (AwardFacts → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "2"
        "人民法院经组成合议庭审查核实裁决有前款规定情形之一的，或者认定裁决违背社会公共利益的，应当裁定撤销。"
     methods := [.literal, .systematic]
     supporting := [⟨grounds.reading.source, .relatedProvision, "前款六项经合议庭审查核实。"⟩]
     conclusion := "法院认定违背社会公共利益可独立触发撤销义务。"
     scopeNote := "仅核法院应否裁定撤销的实体标准，不判重新仲裁及中止程序。"
     externalFacts := ["合议庭审查结果、法院认定裁决违背社会公共利益。"] },
   fun verified publicHarm => (anyGround.expected verified).or publicHarm⟩

theorem public_interest (f : AwardFacts) (h : anyGround.expected f = .negated)
    (c : FactStatus) (days : Option Nat) :
    (petition.expected f c days).2 = .negated ∧
    mustVacate.expected f .established = .established := by
  simp only [petition, mustVacate, h]
  cases c <;> cases days with
  | none => decide
  | some n => by_cases t : n ≤ 30 <;> simp [t, FactStatus.ofBool] <;> decide

example :
    let f : AwardFacts := ⟨.negated, .established, .established, .negated, .negated,
      .negated, .negated, .negated, .negated⟩
    anyGround.expected f = .negated ∧
    anyGround.expected { f with material := .undetermined } = .undetermined ∧
    (petition.expected { f with material := .established } .established (some 30)).2 =
      .established := by decide

-- 单独核对定位，防止运算仍然正确却把结论移到相邻条款。
example :
    [classes.provision, exercise.provision, disputes.provision, exclusions.provision,
      internalRoute.provision, challengeTime.provision, grounds.provision, mustVacate.provision].map
      (fun p => (p.article, p.paragraph)) =
    [(26, "1"), (27, "1"), (92, "1"), (92, "2"), (95, "2"), (96, "1"),
      (98, "1"), (98, "2")] := by rfl

example :
    (disputes.supporting ++ grounds.supporting).map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(92, "1.1"), (92, "1.2"), (92, "1.3"), (98, "1.1"), (98, "1.2"), (98, "1.3"),
      (98, "1.4"), (98, "1.5"), (98, "1.6")] := by rfl


/-! ## NormVerify 逐条原文—规则对照投影（第 26、27、92、95、96、98 条） -/

/-- 第 26、27、92、95、96、98 条逐条机器核验规范项。 -/
@[legal_model, legal_non_action] inductive SportsParticipationNormClause where
  | art26p1r0
  | art26p2r0
  | art27p1r0
  | art27p2r0
  | art92p1r0
  | art92p2r0
  | art92p1i1TruncItem
  | art92p1i2TruncItem
  | art92p1i3TruncItem
  | art95p1r0
  | art95p2r0
  | art96p1r0
  | art98p1r0
  | art98p2r0
  | art98p3r0
  | art98p1i1TruncItem
  | art98p1i2TruncItem
  | art98p1i3TruncItem
  | art98p1i4TruncItem
  | art98p1i5TruncItem
  | art98p1i6TruncItem
  deriving DecidableEq

-- 第 26 条
@[legal_model] def nvart26p1r0Model : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 26 "1" "学校必须按照国家有关规定开齐开足体育课，确保体育课时不被占用。").literalModel
    "第 26 条第 1 款/项规范（记录 0）。"
    "仅核对第 26 条第 1 款/项对应规范。"
    [.art26p1r0]

@[legal_model] def nvart26p1r0Mapping : LegalModel.EnumerationMapping nvart26p1r0Model :=
  nvart26p1r0Model.mapSingleExplicit "学校必须按照国家有关规定开齐开足体育课，确保体育课时不被占用" [.art26p1r0]

@[norm_projection] def nvart26p1r0Projection : LegalModel.EnumerationProjection nvart26p1r0Model :=
  nvart26p1r0Mapping.statement .duty "学校"
    (decode := nvart26p1r0Mapping.decodeExact "按照国家有关规定开齐开足体育课，确保体育课时不被占用" "学校必须按照国家有关规定开齐开足体育课，确保体育课时不被占用")

@[legal_model] def nvart26p2r0Model : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 26 "2" "学校应当在体育课教学时，组织病残等特殊体质学生参加适合其特点的体育活动。").literalModel
    "第 26 条第 2 款/项规范（记录 0）。"
    "仅核对第 26 条第 2 款/项对应规范。"
    [.art26p2r0]

@[legal_model] def nvart26p2r0Mapping : LegalModel.EnumerationMapping nvart26p2r0Model :=
  nvart26p2r0Model.mapSingleExplicit "学校应当在体育课教学时，组织病残等特殊体质学生参加适合其特点的体育活动" [.art26p2r0]

@[norm_projection] def nvart26p2r0Projection : LegalModel.EnumerationProjection nvart26p2r0Model :=
  nvart26p2r0Mapping.statement .duty "学校"
    (decode := nvart26p2r0Mapping.decodeExact "在体育课教学时，组织病残等特殊体质学生参加适合其特点的体育活动" "学校应当在体育课教学时，组织病残等特殊体质学生参加适合其特点的体育活动")
    (proceduralTiming := some "体育课教学时")

-- 第 27 条
@[legal_model] def nvart27p1r0Model : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 27 "1" "学校应当将在校内开展的学生课外体育活动纳入教学计划，与体育课教学内容相衔接，保障学生在校期间每天参加不少于一小时体育锻炼。").literalModel
    "第 27 条第 1 款/项规范（记录 0）。"
    "仅核对第 27 条第 1 款/项对应规范。"
    [.art27p1r0]

@[legal_model] def nvart27p1r0Mapping : LegalModel.EnumerationMapping nvart27p1r0Model :=
  nvart27p1r0Model.mapSingleExplicit "学校应当将在校内开展的学生课外体育活动纳入教学计划，与体育课教学内容相衔接，保障学生在校期间每天参加不少于一小时体育锻炼" [.art27p1r0]

@[norm_projection] def nvart27p1r0Projection : LegalModel.EnumerationProjection nvart27p1r0Model :=
  nvart27p1r0Mapping.statement .duty "学校"
    (decode := nvart27p1r0Mapping.decodeExact "将在校内开展的学生课外体育活动纳入教学计划，与体育课教学内容相衔接，保障学生在校期间每天参加不少于一小时体育锻炼" "学校应当将在校内开展的学生课外体育活动纳入教学计划，与体育课教学内容相衔接，保障学生在校期间每天参加不少于一小时体育锻炼")
    (proceduralTiming := some "在校期间每天")
    (quantityConstraint := some "不少于一小时")

@[legal_model] def nvart27p2r0Model : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 27 "2" "鼓励学校组建运动队、俱乐部等体育训练组织，开展多种形式的课余体育训练，有条件的可组建高水平运动队，培养竞技体育后备人才。").literalModel
    "第 27 条第 2 款/项规范（记录 0）。"
    "仅核对第 27 条第 2 款/项对应规范。"
    [.art27p2r0]

@[legal_model] def nvart27p2r0Mapping : LegalModel.EnumerationMapping nvart27p2r0Model :=
  nvart27p2r0Model.mapSingleExplicit "鼓励学校组建运动队、俱乐部等体育训练组织，开展多种形式的课余体育训练，有条件的可组建高水平运动队，培养竞技体育后备人才" [.art27p2r0]

@[norm_projection] def nvart27p2r0Projection : LegalModel.EnumerationProjection nvart27p2r0Model :=
  nvart27p2r0Mapping.statement .permission "学校"
    (decode := nvart27p2r0Mapping.decodeExact "组建运动队、俱乐部等体育训练组织，开展多种形式的课余体育训练，有条件的可组建高水平运动队，培养竞技体育后备人才" "鼓励学校组建运动队、俱乐部等体育训练组织，开展多种形式的课余体育训练，有条件的可组建高水平运动队，培养竞技体育后备人才")
    (prerequisites := ["有条件的"])

-- 第 92 条
@[legal_model] def nvart92p1r0Model : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 92 "1" "当事人可以根据仲裁协议、体育组织章程、体育赛事规则等，对下列纠纷申请体育仲裁：").literalModel
    "第 92 条第 1 款/项规范（记录 0）。"
    "仅核对第 92 条第 1 款/项对应规范。"
    [.art92p1r0]

@[legal_model] def nvart92p1r0Mapping : LegalModel.EnumerationMapping nvart92p1r0Model :=
  nvart92p1r0Model.mapSingleExplicit "当事人可以根据仲裁协议、体育组织章程、体育赛事规则等，对下列纠纷申请体育仲裁" [.art92p1r0]

@[norm_projection] def nvart92p1r0Projection : LegalModel.EnumerationProjection nvart92p1r0Model :=
  nvart92p1r0Mapping.statement .permission "当事人"
    (decode := nvart92p1r0Mapping.decodeExact "可以根据仲裁协议、体育组织章程、体育赛事规则等，对下列纠纷申请体育仲裁" "当事人可以根据仲裁协议、体育组织章程、体育赛事规则等，对下列纠纷申请体育仲裁")
    (territorialScope := some "对体育社会组织、运动员管理单位、体育赛事活动组织者按照兴奋剂管理或者其他管理规定作出的取消参赛资格、取消比赛成绩、禁赛等处理决定不服发生的纠纷；因运动员注册、交流发生的纠纷；在竞技体育活动中发生的其他纠纷")

@[legal_model] def nvart92p2r0Model : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 92 "2" "《中华人民共和国仲裁法》规定的可仲裁纠纷和《中华人民共和国劳动争议调解仲裁法》规定的劳动争议，不属于体育仲裁范围。").literalModel
    "第 92 条第 2 款/项规范（记录 0）。"
    "仅核对第 92 条第 2 款/项对应规范。"
    [.art92p2r0]

@[legal_model] def nvart92p2r0Mapping : LegalModel.EnumerationMapping nvart92p2r0Model :=
  nvart92p2r0Model.mapSingleExplicit "《中华人民共和国仲裁法》规定的可仲裁纠纷和《中华人民共和国劳动争议调解仲裁法》规定的劳动争议，不属于体育仲裁范围" [.art92p2r0]

@[norm_projection] def nvart92p2r0Projection : LegalModel.EnumerationProjection nvart92p2r0Model :=
  nvart92p2r0Mapping.statement .exemption "体育仲裁"

@[legal_model] def nvart92p1i1TruncItemModel : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 92 "1.1" "（一）对体育社会组织、运动员管理单位、体育赛事活动组织者按照兴奋剂管理或者其他管理规定作出的取消参赛资格、取消比赛成绩、禁赛等处理决定不服发生的纠纷；").literalModel
    "第 92 条第 1.1 项上游抽取截断原文的本地完整映射。"
    "仅核对第 92 条第 1.1 项上游抽取截断正文。"
    [.art92p1i1TruncItem]

@[legal_model] def nvart92p1i1TruncItemMapping : LegalModel.EnumerationMapping nvart92p1i1TruncItemModel :=
  nvart92p1i1TruncItemModel.mapSingleExplicit "对体育社会组织、运动员管理单位、体育赛事活动组织者按照兴奋剂管理或者其他管理规定作出的取消参赛资格、取消比赛成绩、禁赛等处理决定不服发生的纠纷"
  [.art92p1i1TruncItem]

@[legal_model] def nvart92p1i2TruncItemModel : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 92 "1.2" "（二）因运动员注册、交流发生的纠纷；").literalModel
    "第 92 条第 1.2 项上游抽取截断原文的本地完整映射。"
    "仅核对第 92 条第 1.2 项上游抽取截断正文。"
    [.art92p1i2TruncItem]

@[legal_model] def nvart92p1i2TruncItemMapping : LegalModel.EnumerationMapping nvart92p1i2TruncItemModel :=
  nvart92p1i2TruncItemModel.mapSingleExplicit "因运动员注册、交流发生的纠纷" [.art92p1i2TruncItem]

@[legal_model] def nvart92p1i3TruncItemModel : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 92 "1.3" "（三）在竞技体育活动中发生的其他纠纷。").literalModel
    "第 92 条第 1.3 项上游抽取截断原文的本地完整映射。"
    "仅核对第 92 条第 1.3 项上游抽取截断正文。"
    [.art92p1i3TruncItem]

@[legal_model] def nvart92p1i3TruncItemMapping : LegalModel.EnumerationMapping nvart92p1i3TruncItemModel :=
  nvart92p1i3TruncItemModel.mapSingleExplicit "在竞技体育活动中发生的其他纠纷" [.art92p1i3TruncItem]

-- 第 95 条
@[legal_model] def nvart95p1r0Model : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 95 "1" "鼓励体育组织建立内部纠纷解决机制，公平、公正、高效地解决纠纷。").literalModel
    "第 95 条第 1 款/项规范（记录 0）。"
    "仅核对第 95 条第 1 款/项对应规范。"
    [.art95p1r0]

@[legal_model] def nvart95p1r0Mapping : LegalModel.EnumerationMapping nvart95p1r0Model :=
  nvart95p1r0Model.mapSingleExplicit "鼓励体育组织建立内部纠纷解决机制，公平、公正、高效地解决纠纷" [.art95p1r0]

@[norm_projection] def nvart95p1r0Projection : LegalModel.EnumerationProjection nvart95p1r0Model :=
  nvart95p1r0Mapping.statement .purpose "体育组织"
    (decode := nvart95p1r0Mapping.decodeExact "鼓励建立内部纠纷解决机制，公平、公正、高效地解决纠纷" "鼓励体育组织建立内部纠纷解决机制，公平、公正、高效地解决纠纷")

@[legal_model] def nvart95p2r0Model : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 95 "2" "体育组织没有内部纠纷解决机制或者内部纠纷解决机制未及时处理纠纷的，当事人可以申请体育仲裁。").literalModel
    "第 95 条第 2 款/项规范（记录 0）。"
    "仅核对第 95 条第 2 款/项对应规范。"
    [.art95p2r0]

@[legal_model] def nvart95p2r0Mapping : LegalModel.EnumerationMapping nvart95p2r0Model :=
  nvart95p2r0Model.mapSingleExplicit "体育组织没有内部纠纷解决机制或者内部纠纷解决机制未及时处理纠纷的，当事人可以申请体育仲裁" [.art95p2r0]

@[norm_projection] def nvart95p2r0Projection : LegalModel.EnumerationProjection nvart95p2r0Model :=
  nvart95p2r0Mapping.statement .permission "当事人"
    (decode := nvart95p2r0Mapping.decodeExact "可以申请体育仲裁" "体育组织没有内部纠纷解决机制或者内部纠纷解决机制未及时处理纠纷的，当事人可以申请体育仲裁")
    (prerequisites := ["体育组织没有内部纠纷解决机制或者内部纠纷解决机制未及时处理纠纷"])

-- 第 96 条
@[legal_model] def nvart96p1r0Model : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 96 "1" "对体育社会组织、运动员管理单位、体育赛事活动组织者的处理决定或者内部纠纷解决机制处理结果不服的，当事人自收到处理决定或者纠纷处理结果之日起二十一日内申请体育仲裁。").literalModel
    "第 96 条第 1 款/项规范（记录 0）。"
    "仅核对第 96 条第 1 款/项对应规范。"
    [.art96p1r0]

@[legal_model] def nvart96p1r0Mapping : LegalModel.EnumerationMapping nvart96p1r0Model :=
  nvart96p1r0Model.mapSingleExplicit "对体育社会组织、运动员管理单位、体育赛事活动组织者的处理决定或者内部纠纷解决机制处理结果不服的，当事人自收到处理决定或者纠纷处理结果之日起二十一日内申请体育仲裁"
  [.art96p1r0]

@[norm_projection] def nvart96p1r0Projection : LegalModel.EnumerationProjection nvart96p1r0Model :=
  nvart96p1r0Mapping.statement .procedure "当事人"
    (decode := nvart96p1r0Mapping.decodeExact "对处理决定或者内部纠纷解决机制处理结果不服的，自收到处理决定或者纠纷处理结果之日起二十一日内申请体育仲裁" "对体育社会组织、运动员管理单位、体育赛事活动组织者的处理决定或者内部纠纷解决机制处理结果不服的，当事人自收到处理决定或者纠纷处理结果之日起二十一日内申请体育仲裁")
    (prerequisites := ["对体育社会组织、运动员管理单位、体育赛事活动组织者的处理决定或者内部纠纷解决机制处理结果不服"])
    (proceduralTiming := some "自收到处理决定或者纠纷处理结果之日起二十一日内")
    (quantityConstraint := some "二十一日")

-- 第 98 条
@[legal_model] def nvart98p1r0Model : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "1" "有下列情形之一的，当事人可以自收到仲裁裁决书之日起三十日内向体育仲裁委员会所在地的中级人民法院申请撤销裁决:").literalModel
    "第 98 条第 1 款/项规范（记录 0）。"
    "仅核对第 98 条第 1 款/项对应规范。"
    [.art98p1r0]

@[legal_model] def nvart98p1r0Mapping : LegalModel.EnumerationMapping nvart98p1r0Model :=
  nvart98p1r0Model.mapSingleExplicit "有下列情形之一的，当事人可以自收到仲裁裁决书之日起三十日内向体育仲裁委员会所在地的中级人民法院申请撤销裁决" [.art98p1r0]

@[norm_projection] def nvart98p1r0Projection : LegalModel.EnumerationProjection nvart98p1r0Model :=
  nvart98p1r0Mapping.statement .permission "当事人"
    (decode := nvart98p1r0Mapping.decodeExact "向体育仲裁委员会所在地的中级人民法院申请撤销裁决" "有下列情形之一的，当事人可以自收到仲裁裁决书之日起三十日内向体育仲裁委员会所在地的中级人民法院申请撤销裁决")
    (prerequisites := ["有法定情形之一的"])
    (proceduralTiming := some "自收到仲裁裁决书之日起三十日内")
    (quantityConstraint := some "三十日")

@[legal_model] def nvart98p2r0Model : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "2" "人民法院经组成合议庭审查核实裁决有前款规定情形之一的，或者认定裁决违背社会公共利益的，应当裁定撤销。").literalModel
    "第 98 条第 2 款/项规范（记录 0）。"
    "仅核对第 98 条第 2 款/项对应规范。"
    [.art98p2r0]

@[legal_model] def nvart98p2r0Mapping : LegalModel.EnumerationMapping nvart98p2r0Model :=
  nvart98p2r0Model.mapSingleExplicit "人民法院经组成合议庭审查核实裁决有前款规定情形之一的，或者认定裁决违背社会公共利益的，应当裁定撤销" [.art98p2r0]

@[norm_projection] def nvart98p2r0Projection : LegalModel.EnumerationProjection nvart98p2r0Model :=
  nvart98p2r0Mapping.statement .authority "人民法院"
    (decode := nvart98p2r0Mapping.decodeExact "裁定撤销裁决" "人民法院经组成合议庭审查核实裁决有前款规定情形之一的，或者认定裁决违背社会公共利益的，应当裁定撤销")
    (prerequisites := ["经组成合议庭审查核实裁决有前款规定情形之一的", "或者认定裁决违背社会公共利益的"])

@[legal_model] def nvart98p3r0Model : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "3" "人民法院受理撤销裁决的申请后，认为可以由仲裁庭重新仲裁的，通知仲裁庭在一定期限内重新仲裁，并裁定中止撤销程序。仲裁庭拒绝重新仲裁的，人民法院应当裁定恢复撤销程序。").literalModel
    "第 98 条第 3 款/项规范（记录 0）。"
    "仅核对第 98 条第 3 款/项对应规范。"
    [.art98p3r0]

@[legal_model] def nvart98p3r0Mapping : LegalModel.EnumerationMapping nvart98p3r0Model :=
  nvart98p3r0Model.mapSingleExplicit "人民法院受理撤销裁决的申请后，认为可以由仲裁庭重新仲裁的，通知仲裁庭在一定期限内重新仲裁，并裁定中止撤销程序。仲裁庭拒绝重新仲裁的，人民法院应当裁定恢复撤销程序"
  [.art98p3r0]

@[norm_projection] def nvart98p3r0Projection : LegalModel.EnumerationProjection nvart98p3r0Model :=
  nvart98p3r0Mapping.statement .procedure "人民法院"
    (decode := nvart98p3r0Mapping.decodeExact "通知仲裁庭在一定期限内重新仲裁，并裁定中止撤销程序；仲裁庭拒绝重新仲裁的，裁定恢复撤销程序" "人民法院受理撤销裁决的申请后，认为可以由仲裁庭重新仲裁的，通知仲裁庭在一定期限内重新仲裁，并裁定中止撤销程序。仲裁庭拒绝重新仲裁的，人民法院应当裁定恢复撤销程序")
    (prerequisites := ["受理撤销裁决的申请后", "认为可以由仲裁庭重新仲裁"])

@[legal_model] def nvart98p1i1TruncItemModel : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "1.1" "（一）适用法律、法规确有错误的；").literalModel
    "第 98 条第 1.1 项上游抽取截断原文的本地完整映射。"
    "仅核对第 98 条第 1.1 项上游抽取截断正文。"
    [.art98p1i1TruncItem]

@[legal_model] def nvart98p1i1TruncItemMapping : LegalModel.EnumerationMapping nvart98p1i1TruncItemModel :=
  nvart98p1i1TruncItemModel.mapSingleExplicit "适用法律、法规确有错误的" [.art98p1i1TruncItem]

@[legal_model] def nvart98p1i2TruncItemModel : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "1.2" "（二）裁决的事项不属于体育仲裁受理范围的；").literalModel
    "第 98 条第 1.2 项上游抽取截断原文的本地完整映射。"
    "仅核对第 98 条第 1.2 项上游抽取截断正文。"
    [.art98p1i2TruncItem]

@[legal_model] def nvart98p1i2TruncItemMapping : LegalModel.EnumerationMapping nvart98p1i2TruncItemModel :=
  nvart98p1i2TruncItemModel.mapSingleExplicit "裁决的事项不属于体育仲裁受理范围的" [.art98p1i2TruncItem]

@[legal_model] def nvart98p1i3TruncItemModel : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "1.3" "（三）仲裁庭的组成或者仲裁的程序违反有关规定，足以影响公正裁决的；").literalModel
    "第 98 条第 1.3 项上游抽取截断原文的本地完整映射。"
    "仅核对第 98 条第 1.3 项上游抽取截断正文。"
    [.art98p1i3TruncItem]

@[legal_model] def nvart98p1i3TruncItemMapping : LegalModel.EnumerationMapping nvart98p1i3TruncItemModel :=
  nvart98p1i3TruncItemModel.mapSingleExplicit "仲裁庭的组成或者仲裁的程序违反有关规定，足以影响公正裁决的" [.art98p1i3TruncItem]

@[legal_model] def nvart98p1i4TruncItemModel : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "1.4" "（四）裁决所根据的证据是伪造的；").literalModel
    "第 98 条第 1.4 项上游抽取截断原文的本地完整映射。"
    "仅核对第 98 条第 1.4 项上游抽取截断正文。"
    [.art98p1i4TruncItem]

@[legal_model] def nvart98p1i4TruncItemMapping : LegalModel.EnumerationMapping nvart98p1i4TruncItemModel :=
  nvart98p1i4TruncItemModel.mapSingleExplicit "裁决所根据的证据是伪造的" [.art98p1i4TruncItem]

@[legal_model] def nvart98p1i5TruncItemModel : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "1.5" "（五）对方当事人隐瞒了足以影响公正裁决的证据的；").literalModel
    "第 98 条第 1.5 项上游抽取截断原文的本地完整映射。"
    "仅核对第 98 条第 1.5 项上游抽取截断正文。"
    [.art98p1i5TruncItem]

@[legal_model] def nvart98p1i5TruncItemMapping : LegalModel.EnumerationMapping nvart98p1i5TruncItemModel :=
  nvart98p1i5TruncItemModel.mapSingleExplicit "对方当事人隐瞒了足以影响公正裁决的证据的" [.art98p1i5TruncItem]

@[legal_model] def nvart98p1i6TruncItemModel : LegalModel (List SportsParticipationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 98 "1.6" "（六）仲裁员在仲裁该案时有索贿受贿、徇私舞弊、枉法裁决行为的。").literalModel
    "第 98 条第 1.6 项上游抽取截断原文的本地完整映射。"
    "仅核对第 98 条第 1.6 项上游抽取截断正文。"
    [.art98p1i6TruncItem]

@[legal_model] def nvart98p1i6TruncItemMapping : LegalModel.EnumerationMapping nvart98p1i6TruncItemModel :=
  nvart98p1i6TruncItemModel.mapSingleExplicit "仲裁员在仲裁该案时有索贿受贿、徇私舞弊、枉法裁决行为的" [.art98p1i6TruncItem]

end CnLaw.Semantics.Sports.Participation
