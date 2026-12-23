import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国义务教育法》学校管理、教科书与收费
2018-12-29 第二次修正并施行。全国人大常委会公报 2019 年第 1 号
https://wb.flk.npc.gov.cn/flfg/PDF/d7b6432843a84794ad1d8007f529d708.pdf

第22、53条区分行政机关分校与学校分班。第25、38、56条追踪不同主体的责任。
第39、44条分别查审定和资助。每次只核本法适用的同一事项，事实冲突归入未定。
否定只针对所问条件。主体不符或未明时不判断该主体责任。
-/

namespace CnLaw.Semantics.CompulsoryEducation.SchoolManagement
open CnLaw CnLaw.Organization

@[legal_auxiliary "展开三值析取的确证条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 仅在核实适用主体后才对该主体返回结论。 -/
@[legal_auxiliary "共用的三值运算，首项未获确证时屏蔽第二项"]
private def scopedResult (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 分别核对机关划分学校、学校分设班级。两项可由不同主体同时实施。 -/
@[legal_model] def grouping :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 22, "1"⟩,
       "县级以上人民政府及其教育行政部门应当促进学校均衡发展，缩小学校之间办学条件的差距，不得将学校分为重点学校和非重点学校。学校不得分设重点班和非重点班。"⟩
     methods := [.literal]
     conclusion := "前一禁令约束县级以上政府及其教育行政部门，后一禁令约束学校。"
     scopeNote := "只核两项禁令，不以学校间条件差距推定已划分重点。"
     externalFacts := ["机关资格、是否划分重点与非重点学校、学校资格、是否分设重点与非重点班。"] },
   fun authority ranked school tracked =>
     (scopedResult authority ranked, scopedResult school tracked)⟩

theorem classes_without_school_ranking (t : FactStatus) :
    grouping.expected .established .negated .established t = (.negated, t) ∧
    grouping.expected .established .established .established t = (.established, t) := by
  constructor <;> rfl

theorem wrong_level (a r s t : FactStatus) (h : a ≠ .established) :
    (grouping.expected a r s t).1 = .undetermined := by
  simp [grouping, scopedResult, h]

/-- 对同一机关核对学校性质改变。公办属性取行为前状态。 -/
@[legal_model] def conversion :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 22, "2"⟩,
       "县级以上人民政府及其教育行政部门不得以任何名义改变或者变相改变公办学校的性质。"⟩
     methods := [.literal]
     conclusion := "任何名义下的直接或变相改变都受约束，须涉及公办学校。"
     scopeNote := "不按名称推断是否发生性质改变。"
     externalFacts := ["机关资格、原属公办、直接改变、变相改变。"] },
   fun authority publicBefore direct disguised =>
     scopedResult authority (publicBefore.and (direct.or disguised))⟩

theorem conversion_iff (a p d v : FactStatus) :
    conversion.expected a p d v = .established ↔
      a = .established ∧ p = .established ∧ (d = .established ∨ v = .established) := by
  cases a <;> simp [conversion, scopedResult, FactStatus.and_eq_established_iff, either]

/-- 同一机关的两类行为。严重程度和所查个人的直接责任均针对本次已查行为。 -/
@[legal_model] structure Administration where
  competentLevel : FactStatus
  rankedSchools : FactStatus
  publicBefore : FactStatus
  directChange : FactStatus
  disguisedChange : FactStatus
  serious : FactStatus
  responsible : FactStatus

/-- 第一项为上级政府或其教育行政部门责令限期改正并通报批评，第二项为个人行政处分。 -/
@[legal_model] def administrativeResponse :
    LegalModel (Administration → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 53, "1"⟩,
       "县级以上人民政府或者其教育行政部门有下列情形之一的，由上级人民政府或者其教育行政部门责令限期改正、通报批评；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予行政处分："⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_008", "2018-12-29", 53, "1.1"⟩,
         "将学校分为重点学校和非重点学校的；"⟩, .relatedProvision, "划分学校。"⟩,
       ⟨⟨⟨.registered "cn_04_008", "2018-12-29", 53, "1.2"⟩,
         "改变或者变相改变公办学校性质的。"⟩, .relatedProvision, "改变性质。"⟩,
       ⟨grouping.reading.source, .relatedProvision, "仅取机关行为。"⟩,
       ⟨conversion.reading.source, .relatedProvision, "公办学校性质保护。"⟩]
     conclusion := "任一项即须限期改正并通报批评，个人行政处分另须情节严重且负直接责任。"
     scopeNote := "仅第1款。分班另查第57条，不确定具体处分种类。"
     externalFacts := ["县级以上政府或其教育行政部门资格、划分学校及改变性质事实、严重性、是否为直接负责的主管人员或其他直接责任人员。"] },
   fun f =>
     let ranked := (grouping.expected f.competentLevel f.rankedSchools
       .undetermined .undetermined).1
     let breach := ranked.or (conversion.expected f.competentLevel f.publicBefore
       f.directChange f.disguisedChange)
     (breach, scopedResult f.competentLevel ((breach.and f.serious).and f.responsible))⟩

theorem personal_discipline_iff (f : Administration) :
    (administrativeResponse.expected f).2 = .established ↔
      f.competentLevel = .established ∧
      (f.rankedSchools = .established ∨ (f.publicBefore = .established ∧
        (f.directChange = .established ∨ f.disguisedChange = .established))) ∧
      f.serious = .established ∧ f.responsible = .established := by
  cases h : f.competentLevel <;>
    simp [administrativeResponse, grouping, h, scopedResult, FactStatus.and_eq_established_iff,
      either, conversion_iff, and_assoc]

theorem ranking_alone (p d v r : FactStatus) :
    administrativeResponse.expected ⟨.established, .established, p, d, v, .negated, r⟩ =
      (.established, .negated) := rfl

theorem authority_unverified (f : Administration) (h : f.competentLevel ≠ .established) :
    administrativeResponse.expected f = (.undetermined, .undetermined) := by
  simp [administrativeResponse, grouping, conversion, scopedResult, h, FactStatus.or]

/-- 同一学校。收费与推销可并存。其他方式须独立核实属于第25条“等方式”。 -/
@[legal_model] structure SchoolConduct where
  school : FactStatus
  charged : FactStatus
  contraryToNationalRules : FactStatus
  promotionToStudents : FactStatus
  disguisedPromotionToStudents : FactStatus
  otherCoveredMeans : FactStatus
  seeksBenefitByMeans : FactStatus

/-- 分别返回违规收费和以所列或同类方式谋利。 -/
@[legal_model] def schoolBreaches : LegalModel (SchoolConduct → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 25, "1"⟩,
       "学校不得违反国家规定收取费用，不得以向学生推销或者变相推销商品、服务等方式谋取利益。"⟩
     methods := [.literal]
     conclusion := "收费须违反国家规定。向学生直接或变相推销商品、服务等方式须与谋利相联。"
     scopeNote := "不自行认定收费依据或其他方式是否同类，不要求已查明违法所得。"
     externalFacts := ["学校身份、收取事实及该收费项目与国家规定的抵触、向学生推销或变相推销商品或服务、其他涵盖方式、借此谋利。"] },
   fun f =>
     let means := (f.promotionToStudents.or f.disguisedPromotionToStudents).or f.otherCoveredMeans
     (scopedResult f.school (f.charged.and f.contraryToNationalRules),
      scopedResult f.school (means.and f.seeksBenefitByMeans))⟩

theorem promotion_iff (f : SchoolConduct) :
    (schoolBreaches.expected f).2 = .established ↔
      f.school = .established ∧
      ((f.promotionToStudents = .established ∨ f.disguisedPromotionToStudents = .established) ∨
        f.otherCoveredMeans = .established) ∧ f.seeksBenefitByMeans = .established := by
  cases h : f.school <;> simp [schoolBreaches, h, scopedResult, FactStatus.and_eq_established_iff, either]

theorem fee_rule_pending (f : SchoolConduct) (s : f.school = .established)
    (c : f.charged = .established) (u : f.contraryToNationalRules = .undetermined) :
    (schoolBreaches.expected f).1 = .undetermined := by
  simp [schoolBreaches, s, c, u, scopedResult, FactStatus.and]

/-- 同一人的两种身份及两种参与方式。第一项只判断行为，第二项核主体后的禁令违反。 -/
@[legal_model] def authorship :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 38, "2"⟩,
       "国家机关工作人员和教科书审查人员，不得参与或者变相参与教科书的编写工作。"⟩
     methods := [.literal]
     conclusion := "两类人员各自受禁，直接与变相参与任一即可。"
     scopeNote := "两类身份均未获确证时只报告参与事实，其他人员的责任待核。"
     externalFacts := ["国家机关工作人员身份、教科书审查人员身份、直接参与编写、变相参与编写。"] },
   fun official reviewer direct disguised =>
     let act := direct.or disguised
     (act, scopedResult (official.or reviewer) act)⟩

theorem authorship_iff (o r d v : FactStatus) :
    (authorship.expected o r d v).2 = .established ↔
      (o = .established ∨ r = .established) ∧ (d = .established ∨ v = .established) := by
  simp only [authorship, scopedResult]
  split <;> simp_all [either]

/-- 同一本教科书在各行为发生时分别核实审定状态，允许出版后、选用前完成审定。 -/
@[legal_model] def textbookUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 39, "2"⟩,
       "未经审定的教科书，不得出版、选用。"⟩
     methods := [.literal]
     conclusion := "出版和选用分别受禁，各以行为时是否已经审定为准。"
     scopeNote := "不要求先出版才可能违法选用，不推断审定效力的起止。"
     externalFacts := ["是否出版、出版时已审定、是否选用、选用时已审定。"] },
   fun published atPublication selected atSelection =>
     (published.and atPublication.not, selected.and atSelection.not)⟩

theorem intervening_review (s : FactStatus) :
    textbookUse.expected .established .negated s .established =
      (.established, .negated) := by cases s <;> rfl

theorem selection_independent (p a : FactStatus) :
    (textbookUse.expected p a .established .negated).2 = .established ∧
    (textbookUse.expected p a .established .undetermined).2 = .undetermined := by
  constructor <;> rfl

/-- 各级政府对同一学生的免费供书和寄宿生活费补助义务。 -/
@[legal_model] def assistance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 44, "2"⟩,
       "各级人民政府对家庭经济困难的适龄儿童、少年免费提供教科书并补助寄宿生生活费。"⟩
     methods := [.literal]
     conclusion := "本款两项保障共用适龄和家庭经济困难条件，生活费补助另查寄宿。"
     scopeNote := "只查本款明示保障，不据此排除其他政策覆盖的学生。"
     externalFacts := ["适龄、家庭经济困难、寄宿状态。"] },
   fun age hardship boarding =>
     let eligible := age.and hardship
     (eligible, eligible.and boarding)⟩

theorem living_support_iff (a h b : FactStatus) :
    (assistance.expected a h b).2 = .established ↔
      (a = .established ∧ h = .established) ∧ b = .established := by
  simp only [assistance, FactStatus.and_eq_established_iff]

theorem books_independent (b : FactStatus) :
    assistance.expected .established .established b = (.established, b) := by cases b <;> rfl

/-- 责令退费与特定人员处分。责任针对本次收费，另行核实。 -/
@[legal_model] def refund :
    LegalModel (SchoolConduct → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 56, "1"⟩,
       "学校违反国家规定收取费用的，由县级人民政府教育行政部门责令退还所收费用；对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨schoolBreaches.reading.source, .relatedProvision, "取收费禁令。"⟩]
     conclusion := "县级政府教育行政部门责令退还违规收费，处分个人另查直接责任。"
     scopeNote := "不推定退款已完成，不查其他收费救济。"
     externalFacts := ["第25条收费事实、所查人是否为本次收费直接负责的主管人员或其他直接责任人员。"] },
   fun f responsible =>
     let fee := (schoolBreaches.expected f).1
     (fee, scopedResult f.school (fee.and responsible))⟩

theorem refund_iff (f : SchoolConduct) (r : FactStatus) :
    (refund.expected f r).1 = .established ↔
      f.school = .established ∧ f.charged = .established ∧
      f.contraryToNationalRules = .established := by
  cases h : f.school <;> simp [refund, schoolBreaches, scopedResult, h, FactStatus.and_eq_established_iff]

theorem refund_without_personal_finding (f : SchoolConduct) (s : f.school = .established)
    (c : f.charged = .established) (v : f.contraryToNationalRules = .established) :
    refund.expected f .undetermined = (.established, .undetermined) := by
  simp [refund, schoolBreaches, scopedResult, s, c, v, FactStatus.and]

/-- 未证实主体或同时否定行为要件、肯定该违法行为所得时，相关处置均待核。 -/
@[legal_auxiliary "两条三值证据冲突时屏蔽派生结果，供两组输出共用"]
private def consistentResult (scope breach proceeds result : FactStatus) : FactStatus :=
  scopedResult scope (if breach = .negated ∧ proceeds = .established then .undetermined else result)

/-- 依次为通报批评、没收违法所得和对所查直接责任人员的处分。 -/
@[legal_model] def promotionResponse :
    LegalModel (SchoolConduct → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 56, "2"⟩,
       "学校以向学生推销或者变相推销商品、服务等方式谋取利益的，由县级人民政府教育行政部门给予通报批评；有违法所得的，没收违法所得；对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨schoolBreaches.reading.source, .relatedProvision, "取谋利禁令。"⟩]
     conclusion := "县级政府教育行政部门通报批评不以有违法所得为前提。没收另查所得，个人处分另查责任。"
     scopeNote := "只核同一谋利行为，不把违规收费金额当作违法所得。"
     assumptions := ["确认本次违法所得却否定对应违法行为时，处置待核。"]
     externalFacts := ["第25条推销等方式谋利事实、该行为的违法所得有无、是否为直接负责的主管人员或其他直接责任人员。"] },
   fun f proceeds responsible =>
     let breach := (schoolBreaches.expected f).2
     let check := consistentResult f.school breach proceeds
     (check breach, check (breach.and proceeds), check (breach.and responsible))⟩

theorem promotion_consequences (f : SchoolConduct) (g r : FactStatus)
    (h : (schoolBreaches.expected f).2 = .established) :
    promotionResponse.expected f g r = (.established, g, r) := by
  have s := ((promotion_iff f).mp h).1
  simp only [promotionResponse, h, s, consistentResult, scopedResult]
  cases g <;> cases r <;> rfl

theorem conflicting_proceeds (f : SchoolConduct) (r : FactStatus)
    (h : (schoolBreaches.expected f).2 = .negated) :
    promotionResponse.expected f .established r =
      (.undetermined, .undetermined, .undetermined) := by
  simp [promotionResponse, h, consistentResult, scopedResult]

theorem outside_school (f : SchoolConduct) (g r : FactStatus) (h : f.school ≠ .established) :
    refund.expected f r = (.undetermined, .undetermined) ∧
    promotionResponse.expected f g r = (.undetermined, .undetermined, .undetermined) := by
  simp [refund, promotionResponse, consistentResult, schoolBreaches, scopedResult, h]

/-- 依次为限期改正及行政处分、没收违法所得。 -/
@[legal_model] def authorResponse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 56, "3"⟩,
       "国家机关工作人员和教科书审查人员参与或者变相参与教科书编写的，由县级以上人民政府或者其教育行政部门根据职责权限责令限期改正，依法给予行政处分；有违法所得的，没收违法所得。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨authorship.reading.source, .relatedProvision, "编写主体和方式。"⟩]
     conclusion := "违规参与即触发县级以上政府或其教育行政部门依职责权限责令限期改正、依法给予行政处分。有违法所得才没收。"
     scopeNote := "只核处置条件，不指定具体有权机关或改正天数。"
     assumptions := ["确认本次违法所得却否定参与时，处置待核。"]
     externalFacts := ["第38条两类身份、两种参与事实、该行为有无违法所得。"] },
   fun o r d v proceeds =>
     let breach := (authorship.expected o r d v).2
     let check := consistentResult (o.or r) breach proceeds
     (check breach, check (breach.and proceeds))⟩

theorem reviewer_indirect (o d g : FactStatus) :
    authorResponse.expected o .established d .established g = (.established, g) := by
  cases o <;> cases d <;> cases g <;> rfl

theorem writer_outside_scope (o r d v g : FactStatus) (h : o.or r ≠ .established) :
    authorResponse.expected o r d v g = (.undetermined, .undetermined) := by
  simp [authorResponse, consistentResult, scopedResult, h]

-- 违规收费与借变相推销谋利可并存。仅后者查明无所得，前者仍须退费。
example :
    let f : SchoolConduct := ⟨.established, .established, .established, .negated,
      .established, .negated, .established⟩
    refund.expected f .negated = (.established, .negated) ∧
    promotionResponse.expected f .negated .established =
      (.established, .negated, .established) := by decide

example : authorResponse.expected .established .negated .negated .negated .established =
    (.undetermined, .undetermined) := by decide

-- 分班事实待定时不能从分校反推。学校主体不符也不能据此排除分班问题。
example : grouping.expected .established .established .negated .established =
    (.established, .undetermined) := rfl

-- 对照审查表，防止混用第53条两项与第56条三款，或把行为禁令误指向责任条款。
example :
    let sources := [grouping.reading.source, conversion.reading.source,
      schoolBreaches.reading.source, authorship.reading.source, textbookUse.reading.source,
      assistance.reading.source, administrativeResponse.reading.source,
      refund.reading.source, promotionResponse.reading.source, authorResponse.reading.source]
    let related := administrativeResponse.reading.supporting.map (·.source)
    (sources ++ related).map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(22, "1"), (22, "2"), (25, "1"), (38, "2"), (39, "2"), (44, "2"), (53, "1"),
       (56, "1"), (56, "2"), (56, "3"), (53, "1.1"), (53, "1.2"), (22, "1"), (22, "2")] := rfl

/-! ## NormVerify 逐条原文—规则机器对照投影（第22、25、38、39、44、53、56条） -/

/-- 第22条第1款第1段：促进学校均衡发展、缩小办学条件差距义务。 -/
@[legal_model, legal_non_action] inductive Art22p1Balance where
  | promoteBalancedDevelopment
  deriving DecidableEq, Repr

@[legal_model] def art22p1BalanceScope : LegalModel (List Art22p1Balance) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 22) "1"
    "县级以上人民政府及其教育行政部门应当促进学校均衡发展，缩小学校之间办学条件的差距，").literalModel
    "县级以上人民政府及其教育行政部门应当促进学校均衡发展并缩小办学条件差距。"
    "对应第22条第1款第1句前半段。"
    [.promoteBalancedDevelopment]

@[legal_model] def art22p1BalanceMapping : LegalModel.EnumerationMapping art22p1BalanceScope :=
  art22p1BalanceScope.mapSingle "县级以上人民政府及其教育行政部门应当促进学校均衡发展，缩小学校之间办学条件的差距"

@[norm_projection] def art22p1BalanceProjection : LegalModel.EnumerationProjection art22p1BalanceScope :=
  art22p1BalanceMapping.statement .duty "县级以上人民政府及其教育行政部门"
    (decode := art22p1BalanceMapping.decodeWrapped "县级以上人民政府及其教育行政部门应当")

/-- 第22条第1款第2段：不得将学校分为重点学校和非重点学校。 -/
@[legal_model, legal_non_action] inductive Art22p1NoKeySchool where
  | forbidKeySchoolClassification
  deriving DecidableEq, Repr

@[legal_model] def art22p1NoKeySchoolScope : LegalModel (List Art22p1NoKeySchool) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 22) "1"
    "不得将学校分为重点学校和非重点学校。").literalModel
    "县级以上人民政府及其教育行政部门不得将学校分为重点学校和非重点学校。"
    "对应第22条第1款第1句后半段。"
    [.forbidKeySchoolClassification]

@[legal_model] def art22p1NoKeySchoolMapping : LegalModel.EnumerationMapping art22p1NoKeySchoolScope :=
  art22p1NoKeySchoolScope.mapSingle "不得将学校分为重点学校和非重点学校"

@[norm_projection] def art22p1NoKeySchoolProjection : LegalModel.EnumerationProjection art22p1NoKeySchoolScope :=
  art22p1NoKeySchoolMapping.statement .prohibition "县级以上人民政府及其教育行政部门"
    (decode := art22p1NoKeySchoolMapping.decodeWrapped "不得")

/-- 第22条第1款第3段：学校不得分设重点班和非重点班。 -/
@[legal_model, legal_non_action] inductive Art22p1NoKeyClass where
  | forbidKeyClassTracking
  deriving DecidableEq, Repr

@[legal_model] def art22p1NoKeyClassScope : LegalModel (List Art22p1NoKeyClass) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 22) "1"
    "学校不得分设重点班和非重点班。").literalModel
    "学校不得分设重点班和非重点班。"
    "对应第22条第1款第2句。"
    [.forbidKeyClassTracking]

@[legal_model] def art22p1NoKeyClassMapping : LegalModel.EnumerationMapping art22p1NoKeyClassScope :=
  art22p1NoKeyClassScope.mapSingle "学校不得分设重点班和非重点班"

@[norm_projection] def art22p1NoKeyClassProjection : LegalModel.EnumerationProjection art22p1NoKeyClassScope :=
  art22p1NoKeyClassMapping.statement .prohibition "学校"
    (decode := art22p1NoKeyClassMapping.decodeWrapped "学校不得")

/-- 第22条第2款：不得以任何名义改变或变相改变公办学校性质。 -/
@[legal_model, legal_non_action] inductive Art22p2NoConvert where
  | forbidPublicSchoolConversion
  deriving DecidableEq, Repr

@[legal_model] def art22p2Scope : LegalModel (List Art22p2NoConvert) :=
  ⟨conversion.reading, [.forbidPublicSchoolConversion]⟩

@[legal_model] def art22p2Mapping : LegalModel.EnumerationMapping art22p2Scope :=
  art22p2Scope.mapSingle "县级以上人民政府及其教育行政部门不得以任何名义改变或者变相改变公办学校的性质"

@[norm_projection] def art22p2Projection : LegalModel.EnumerationProjection art22p2Scope :=
  art22p2Mapping.statement .prohibition "县级以上人民政府及其教育行政部门"
    (decode := art22p2Mapping.decodeWrapped "县级以上人民政府及其教育行政部门不得")

/-- 第25条前段：学校不得违反国家规定收取费用。 -/
@[legal_model, legal_non_action] inductive Art25NoFee where
  | forbidUnlawfulFees
  deriving DecidableEq, Repr

@[legal_model] def art25NoFeeScope : LegalModel (List Art25NoFee) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 25) "1"
    "学校不得违反国家规定收取费用").literalModel
    "学校不得违反国家规定收取费用。"
    "对应第25条前段。"
    [.forbidUnlawfulFees]

@[legal_model] def art25NoFeeMapping : LegalModel.EnumerationMapping art25NoFeeScope :=
  art25NoFeeScope.mapSingle "学校不得违反国家规定收取费用"

@[norm_projection] def art25NoFeeProjection : LegalModel.EnumerationProjection art25NoFeeScope :=
  art25NoFeeMapping.statement .prohibition "学校"
    (decode := art25NoFeeMapping.decodeWrapped "学校不得")

/-- 第25条后段：不得以向学生推销或变相推销商品服务等方式谋取利益。 -/
@[legal_model, legal_non_action] inductive Art25NoPromo where
  | forbidStudentPromotionForGain
  deriving DecidableEq, Repr

@[legal_model] def art25NoPromoScope : LegalModel (List Art25NoPromo) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 25) "1"
    "不得以向学生推销或者变相推销商品、服务等方式谋取利益").literalModel
    "学校不得以向学生推销或者变相推销商品服务等方式谋取利益。"
    "对应第25条后段。"
    [.forbidStudentPromotionForGain]

@[legal_model] def art25NoPromoMapping : LegalModel.EnumerationMapping art25NoPromoScope :=
  art25NoPromoScope.mapSingle "不得以向学生推销或者变相推销商品、服务等方式谋取利益"

@[norm_projection] def art25NoPromoProjection : LegalModel.EnumerationProjection art25NoPromoScope :=
  art25NoPromoMapping.statement .prohibition "学校"
    (decode := art25NoPromoMapping.decodeWrapped "不得")

/-- 第38条第1款：教科书编写标准与质量义务。 -/
@[legal_model, legal_non_action] inductive Art38p1Write where
  | writeConciseQualityTextbooks
  deriving DecidableEq, Repr

@[legal_model] def art38p1Scope : LegalModel (List Art38p1Write) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 38) "1"
    "教科书根据国家教育方针和课程标准编写，内容力求精简，精选必备的基础知识、基本技能，经济实用，保证质量。").literalModel
    "教科书应当根据国家教育方针和课程标准编写并保证质量。"
    "对应第38条第1款。"
    [.writeConciseQualityTextbooks]

@[legal_model] def art38p1Mapping : LegalModel.EnumerationMapping art38p1Scope :=
  art38p1Scope.mapSingle "教科书根据国家教育方针和课程标准编写，内容力求精简，精选必备的基础知识、基本技能，经济实用，保证质量"

@[norm_projection] def art38p1Projection : LegalModel.EnumerationProjection art38p1Scope :=
  art38p1Mapping.statement .duty "教科书编写者"
    (decode := art38p1Mapping.decodeWrapped "教科书")

/-- 第38条第2款：国家机关工作人员和教科书审查人员不得参与编写教科书。 -/
@[legal_model, legal_non_action] inductive Art38p2Ban where
  | forbidOfficialAndReviewerAuthorship
  deriving DecidableEq, Repr

@[legal_model] def art38p2Scope : LegalModel (List Art38p2Ban) :=
  ⟨authorship.reading, [.forbidOfficialAndReviewerAuthorship]⟩

@[legal_model] def art38p2Mapping : LegalModel.EnumerationMapping art38p2Scope :=
  art38p2Scope.mapSingle "国家机关工作人员和教科书审查人员，不得参与或者变相参与教科书的编写工作"

@[norm_projection] def art38p2Projection : LegalModel.EnumerationProjection art38p2Scope :=
  art38p2Mapping.statement .prohibition "国家机关工作人员和教科书审查人员"
    (decode := art38p2Mapping.decodeWrapped "国家机关工作人员和教科书审查人员，不得")

/-- 第39条第1款第1句：国家实行教科书审定制度。 -/
@[legal_model, legal_non_action] inductive Art39p1System where
  | implementTextbookApprovalSystem
  deriving DecidableEq, Repr

@[legal_model] def art39p1SystemScope : LegalModel (List Art39p1System) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 39) "1"
    "国家实行教科书审定制度。").literalModel
    "国家实行教科书审定制度。"
    "对应第39条第1款第1句。"
    [.implementTextbookApprovalSystem]

@[legal_model] def art39p1SystemMapping : LegalModel.EnumerationMapping art39p1SystemScope :=
  art39p1SystemScope.mapSingle "国家实行教科书审定制度"

@[norm_projection] def art39p1SystemProjection : LegalModel.EnumerationProjection art39p1SystemScope :=
  art39p1SystemMapping.statement .procedure "国家"
    (decode := art39p1SystemMapping.decodeWrapped "国家")

/-- 第39条第1款第2句：国务院教育行政部门规定教科书审定办法。 -/
@[legal_model, legal_non_action] inductive Art39p1Rules where
  | prescribeTextbookApprovalRules
  deriving DecidableEq, Repr

@[legal_model] def art39p1RulesScope : LegalModel (List Art39p1Rules) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 39) "1"
    "教科书的审定办法由国务院教育行政部门规定。").literalModel
    "教科书的审定办法由国务院教育行政部门规定。"
    "对应第39条第1款第2句。"
    [.prescribeTextbookApprovalRules]

@[legal_model] def art39p1RulesMapping : LegalModel.EnumerationMapping art39p1RulesScope :=
  art39p1RulesScope.mapSingle "教科书的审定办法由国务院教育行政部门规定"

@[norm_projection] def art39p1RulesProjection : LegalModel.EnumerationProjection art39p1RulesScope :=
  art39p1RulesMapping.statement .authority "国务院教育行政部门"
    (decode := art39p1RulesMapping.decodeExact
      "规定教科书的审定办法"
      "教科书的审定办法由国务院教育行政部门规定")

/-- 第39条第2款：未经审定的教科书不得出版选用。 -/
@[legal_model, legal_non_action] inductive Art39p2Ban where
  | forbidUnapprovedPublishOrSelect
  deriving DecidableEq, Repr

@[legal_model] def art39p2Scope : LegalModel (List Art39p2Ban) :=
  ⟨textbookUse.reading, [.forbidUnapprovedPublishOrSelect]⟩

@[legal_model] def art39p2Mapping : LegalModel.EnumerationMapping art39p2Scope :=
  art39p2Scope.mapSingle "未经审定的教科书，不得出版、选用"

@[norm_projection] def art39p2Projection : LegalModel.EnumerationProjection art39p2Scope :=
  art39p2Mapping.statement .prohibition "任何单位和个人"
    (decode := art39p2Mapping.decodeExact
      "出版、选用未经审定的教科书"
      "未经审定的教科书，不得出版、选用")
    (prerequisites := ["教科书未经审定"])

/-- 第44条第1款：义务教育经费投入共同负担与省级统筹体制。 -/
@[legal_model, legal_non_action] inductive Art44p1Funding where
  | shareFundingAndCoordinateProvincially
  deriving DecidableEq, Repr

@[legal_model] def art44p1Scope : LegalModel (List Art44p1Funding) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 44) "1"
    "义务教育经费投入实行国务院和地方各级人民政府根据职责共同负担，省、自治区、直辖市人民政府负责统筹落实的体制。农村义务教育所需经费，由各级人民政府根据国务院的规定分项目、按比例分担。").literalModel
    "义务教育经费实行共同负担、省级统筹及农村分项目按比例分担体制。"
    "对应第44条第1款。"
    [.shareFundingAndCoordinateProvincially]

@[legal_model] def art44p1Mapping : LegalModel.EnumerationMapping art44p1Scope :=
  art44p1Scope.mapSingle "义务教育经费投入实行国务院和地方各级人民政府根据职责共同负担，省、自治区、直辖市人民政府负责统筹落实的体制。农村义务教育所需经费，由各级人民政府根据国务院的规定分项目、按比例分担"

@[norm_projection] def art44p1Projection : LegalModel.EnumerationProjection art44p1Scope :=
  art44p1Mapping.statement .procedure "国务院和地方各级人民政府"
    (decode := art44p1Mapping.decodeExact
      "义务教育经费投入实行根据职责共同负担，省、自治区、直辖市人民政府负责统筹落实的体制；农村义务教育所需经费，由各级人民政府根据国务院的规定分项目、按比例分担"
      "义务教育经费投入实行国务院和地方各级人民政府根据职责共同负担，省、自治区、直辖市人民政府负责统筹落实的体制。农村义务教育所需经费，由各级人民政府根据国务院的规定分项目、按比例分担")

/-- 第44条第2款：各级人民政府对家庭经济困难学生免费提供教科书并补助寄宿生生活费。 -/
@[legal_model, legal_non_action] inductive Art44p2Aid where
  | provideFreeTextbooksAndBoardingSubsidy
  deriving DecidableEq, Repr

@[legal_model] def art44p2Scope : LegalModel (List Art44p2Aid) :=
  ⟨assistance.reading, [.provideFreeTextbooksAndBoardingSubsidy]⟩

@[legal_model] def art44p2Mapping : LegalModel.EnumerationMapping art44p2Scope :=
  art44p2Scope.mapSingle "各级人民政府对家庭经济困难的适龄儿童、少年免费提供教科书并补助寄宿生生活费"

@[norm_projection] def art44p2Projection : LegalModel.EnumerationProjection art44p2Scope :=
  art44p2Mapping.statement .duty "各级人民政府"
    (decode := art44p2Mapping.decodeWrapped "各级人民政府")
    (prerequisites := ["家庭经济困难"])

/-- 第44条第3款：国务院规定义务教育经费保障具体办法。 -/
@[legal_model, legal_non_action] inductive Art44p3Rules where
  | prescribeFundingGuaranteeRules
  deriving DecidableEq, Repr

@[legal_model] def art44p3Scope : LegalModel (List Art44p3Rules) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 44) "3"
    "义务教育经费保障的具体办法由国务院规定。").literalModel
    "义务教育经费保障的具体办法由国务院规定。"
    "对应第44条第3款。"
    [.prescribeFundingGuaranteeRules]

@[legal_model] def art44p3Mapping : LegalModel.EnumerationMapping art44p3Scope :=
  art44p3Scope.mapSingle "义务教育经费保障的具体办法由国务院规定"

@[norm_projection] def art44p3Projection : LegalModel.EnumerationProjection art44p3Scope :=
  art44p3Mapping.statement .authority "国务院"
    (decode := art44p3Mapping.decodeExact
      "规定义务教育经费保障的具体办法"
      "义务教育经费保障的具体办法由国务院规定")

/-- 第53条第1段：县级以上政府或其教育行政部门违法的责令改正与行政处分责任。 -/
@[legal_model, legal_non_action] inductive Art53p1Penalty where
  | correctCritiqueAndDiscipline
  deriving DecidableEq, Repr

@[legal_model] def art53p1Scope : LegalModel (List Art53p1Penalty) :=
  ⟨administrativeResponse.reading, [.correctCritiqueAndDiscipline]⟩

@[legal_model] def art53p1Mapping : LegalModel.EnumerationMapping art53p1Scope :=
  art53p1Scope.mapSingle "县级以上人民政府或者其教育行政部门有下列情形之一的，由上级人民政府或者其教育行政部门责令限期改正、通报批评；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予行政处分"

@[norm_projection] def art53p1Projection : LegalModel.EnumerationProjection art53p1Scope :=
  art53p1Mapping.statement .penalty "县级以上人民政府或者其教育行政部门"
    (decode := art53p1Mapping.decodeWrapped "县级以上人民政府或者其教育行政部门有下列情形之一的，")
    (prerequisites :=
      ["将学校分为重点学校和非重点学校的",
       "改变或者变相改变公办学校性质的"])

/-- 第53条法定款项与上游锁定镜像骨架路径、可查抽取记录对应说明：
    全国人大常委会公报（2018-12-29 修正本）第53条共两款：第1款（`1`）含两项（`1.1`“（一）…”与
    `1.2`“（二）…”），第2款（`2`）为县级教育行政部门或乡镇政府未采取措施组织入学或防止辍学的责任。
    上游锁定镜像 `lexifina/china-law@8cfb75c` 将第1款第1项印作混排括号“（一)”，致上游骨架
    `CnLawNational.S.Administrative.S008.s_53` 生成段号 `"1"`、`"2"`、`"3"` 及子路径 `[2, 2]`（即骨架子路径 `"2.2"`），
    但上游抽取快照 `CnLawNational.N.Administrative.S008` 将第一、二项合并录入父记录 `"2"`（`i_89`）中，
    并无独立可查的 `"2.2"` 抽取记录（按 `CnLawNormVerify.Comparison` 单项识别以 `"2.2"` 检索返回 `missingPosition`）；
    法定第2款则被错位编入独立抽取记录 `"3"`（`i_90`）。
    为同时保持锁定镜像字节校验一致与法定款项定位准确，此处在条文级 `"0"` 显式区分四个法定单元、
    上游骨架路径与实际可查抽取记录状态，不再对错位键 `"2"`、`"3"` 声明 `@[norm_projection]`，
    避免将错位抽取或合并引文报为法定款项独立对齐。 -/
@[legal_model, legal_non_action] inductive Art53StatutoryUnit where
  | para1Lead
  | para1Item1KeySchool
  | para1Item2PublicConversion
  | para2DropoutPrevention
  deriving DecidableEq, Repr

/-- 第53条全条法定单元模型（锚定条文级 `"0"`，保留锁定镜像字节原貌且不混淆法定第2款与抽取段 `"2"`）。 -/
@[legal_model] def art53StatutoryUnitsScope : LegalModel (List Art53StatutoryUnit) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 53) "0"
    "县级以上人民政府或者其教育行政部门有下列情形之一的，由上级人民政府或者其教育行政部门责令限期改正、通报批评；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予行政处分：\n（一)将学校分为重点学校和非重点学校的；\n（二）改变或者变相改变公办学校性质的。\n县级人民政府教育行政部门或者乡镇人民政府未采取措施组织适龄儿童、少年入学或者防止辍学的，依照前款规定追究法律责任。").literalModel
    "显式区分义务教育法第53条法定款项（1、1.1、1.2、2）、上游骨架路径（1、2、2.2、3）与实际可查抽取记录状态（1 独立、1.1/1.2 仅存合并父记录 2 而无独立单项证据、2 错位对应独立记录 3）。"
    "保留锁定镜像字节不变，在条文级保留完整原文映射并区分骨架子路径 2.2 与合并父抽取记录 2；不对错位抽取键 2、3 声明投影，诚实维持第53条部分覆盖待上游校准，既有责任计算 `administrativeResponse` 保持不变。"
    [.para1Lead, .para1Item1KeySchool, .para1Item2PublicConversion, .para2DropoutPrevention]
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 53) "1"
        "县级以上人民政府或者其教育行政部门有下列情形之一的，由上级人民政府或者其教育行政部门责令限期改正、通报批评；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予行政处分：")
        "法定第1款统领句，法定键、骨架路径与独立可查抽取记录均为 1（i_88）。",
      .related (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 53) "1.1"
        "将学校分为重点学校和非重点学校的；")
        "法定第1款第1项（公报标号“（一）”，镜像误排为“（一)”致上游抽取将其与第2项合并录入父记录 2，单项无独立抽取记录）。",
      .related (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 53) "1.2"
        "改变或者变相改变公办学校性质的。")
        "法定第1款第2项（公报标号“（二）”，上游骨架仅存子路径 2.2，抽取快照仅在父记录 2 中保留两项合并引文，按 2.2 检索返回 missingPosition，单项无独立证据）。"
    ])

@[legal_model] def art53StatutoryUnitsMapping : LegalModel.EnumerationMapping art53StatutoryUnitsScope :=
  art53StatutoryUnitsScope.mapEntries [
    ("县级以上人民政府或者其教育行政部门有下列情形之一的，由上级人民政府或者其教育行政部门责令限期改正、通报批评；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予行政处分", [.para1Lead]),
    ("（一)将学校分为重点学校和非重点学校的", [.para1Item1KeySchool]),
    ("改变或者变相改变公办学校性质的", [.para1Item2PublicConversion]),
    ("县级人民政府教育行政部门或者乡镇人民政府未采取措施组织适龄儿童、少年入学或者防止辍学的，依照前款规定追究法律责任", [.para2DropoutPrevention])
  ]

/-- 第53条各法定单元在上游锁定抽取快照 `CnLawNational.N.Administrative.S008` 中的可查记录状态，
明确区分“骨架子路径存在”与“抽取快照存在独立可查记录”。 -/
@[legal_auxiliary "仅用于区分第53条骨架地址与实际可查抽取记录状态，不新增实体法律规范"]
inductive Art53ExtractionStatus where
  /-- 存在与法定款号一致的独立可查抽取记录（如 `1` → `i_88`）。 -/
  | directRecord (recordPath : String)
  /-- 上游抽取快照将第1款两项合并录入父记录 `parentRecordPath`（`i_89`），
      单项无独立抽取记录，按骨架子路径 `2.2` 检索返回 `missingPosition`。 -/
  | mergedParentOnlyNoItemEvidence (parentRecordPath : String)
  /-- 存在独立可查抽取记录，但因首项混排“（一)”导致段号错位（如法定第2款 `2` → 抽取段 `3` / `i_90`）。 -/
  | shiftedDirectRecord (recordPath : String)
  deriving DecidableEq, Repr

/-- 第53条法定款项键、上游骨架路径与实际可查抽取记录地址及状态的显式对照记录。 -/
@[legal_auxiliary "仅用于区分第53条法定款项键、上游骨架路径与可查抽取记录地址及状态，不新增实体法律规范"]
structure Art53LocatorLink where
  statutoryKey : String
  unit : Art53StatutoryUnit
  officialGazetteText : String
  upstreamSkeletonPath : String
  extractionRecordPath : Option String
  extractionStatus : Art53ExtractionStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "第53条法定款项键（1、1.1、1.2、2）与上游骨架路径（1、2、2.2、3）及可查抽取记录状态的显式对照表"]
def art53LocatorLinks : List Art53LocatorLink :=
  [ ⟨"1", .para1Lead,
     "县级以上人民政府或者其教育行政部门有下列情形之一的，由上级人民政府或者其教育行政部门责令限期改正、通报批评；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予行政处分：",
     "1",
     some "1",
     .directRecord "1"⟩,
    ⟨"1.1", .para1Item1KeySchool,
     "（一）将学校分为重点学校和非重点学校的；",
     "2",
     none,
     .mergedParentOnlyNoItemEvidence "2"⟩,
    ⟨"1.2", .para1Item2PublicConversion,
     "（二）改变或者变相改变公办学校性质的。",
     "2.2",
     none,
     .mergedParentOnlyNoItemEvidence "2"⟩,
    ⟨"2", .para2DropoutPrevention,
     "县级人民政府教育行政部门或者乡镇人民政府未采取措施组织适龄儿童、少年入学或者防止辍学的，依照前款规定追究法律责任。",
     "3",
     some "3",
     .shiftedDirectRecord "3"⟩ ]

@[legal_auxiliary "按法定款项键唯一检索第53条对应法定单元，用于区分法定定位、骨架路径与可查抽取记录"]
def lookupArt53Statutory (key : String) : Option Art53LocatorLink :=
  match art53LocatorLinks.filter (fun row => row.statutoryKey == key) with
  | [row] => some row
  | _ => none

/-- 验证第53条法定款项键 `1`、`1.1`、`1.2`、`2` 各自唯一命中其法定单元，
    法定键 `2` 命中未组织入学/防辍学条款（不误落第1款列项），`3` 非法定款项键。 -/
theorem art53_statutory_keys_unique :
    (lookupArt53Statutory "1").map Art53LocatorLink.unit = some .para1Lead ∧
    (lookupArt53Statutory "1.1").map Art53LocatorLink.unit = some .para1Item1KeySchool ∧
    (lookupArt53Statutory "1.2").map Art53LocatorLink.unit = some .para1Item2PublicConversion ∧
    (lookupArt53Statutory "2").map Art53LocatorLink.unit = some .para2DropoutPrevention ∧
    lookupArt53Statutory "3" = none := by
  decide

/-- 独立断言第53条四个法定键各自的返回法定单元、骨架路径、独立可查抽取记录地址与状态，并拒绝非法定键 `3`：
    - `1` 命中独立抽取记录 `"1"`；
    - `1.1` 骨架路径 `"2"`，无独立单项记录（父记录 `"2"` 含合并引文）；
    - `1.2` 骨架子路径 `"2.2"`，无独立单项记录（父记录 `"2"` 含合并引文，查 `"2.2"` 得 `missingPosition`）；
    - `2` 命中防辍学条款并错位回查至独立抽取记录 `"3"`（若误改为 `"2"` 则本定理立即失败）；
    - `3` 非法定款项键，返回 `none`。 -/
theorem art53_locator_addresses_and_statuses :
    (lookupArt53Statutory "1").map
      (fun r => (r.unit, r.upstreamSkeletonPath, r.extractionRecordPath, r.extractionStatus)) =
      some (.para1Lead, "1", some "1", .directRecord "1") ∧
    (lookupArt53Statutory "1.1").map
      (fun r => (r.unit, r.upstreamSkeletonPath, r.extractionRecordPath, r.extractionStatus)) =
      some (.para1Item1KeySchool, "2", none, .mergedParentOnlyNoItemEvidence "2") ∧
    (lookupArt53Statutory "1.2").map
      (fun r => (r.unit, r.upstreamSkeletonPath, r.extractionRecordPath, r.extractionStatus)) =
      some (.para1Item2PublicConversion, "2.2", none, .mergedParentOnlyNoItemEvidence "2") ∧
    (lookupArt53Statutory "2").map
      (fun r => (r.unit, r.upstreamSkeletonPath, r.extractionRecordPath, r.extractionStatus)) =
      some (.para2DropoutPrevention, "3", some "3", .shiftedDirectRecord "3") ∧
    lookupArt53Statutory "3" = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 独立锁定第53条四个法定单元在词项映射 `art53StatutoryUnitsMapping.decode` 与按键查询 `lookupArt53Statutory`
    两端均指向各自具体构造子单元素列表且两端一致：
    - 仅对调词项映射中任两项右端构造子（如 `.para1Item2PublicConversion` 与 `.para2DropoutPrevention`），
      对应断言立即在内核被拒绝；
    - 仅调换整行顺序而不改变对应关系时，`decode` 与按键查询结果均保持不变并继续通过。 -/
theorem art53_mapping_decode_matches_statutory_lookup :
    (art53StatutoryUnitsMapping.decode
        "县级以上人民政府或者其教育行政部门有下列情形之一的，由上级人民政府或者其教育行政部门责令限期改正、通报批评；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予行政处分" =
      some [.para1Lead] ∧
      (lookupArt53Statutory "1").map (fun r => [r.unit]) = some [.para1Lead]) ∧
    (art53StatutoryUnitsMapping.decode
        "（一)将学校分为重点学校和非重点学校的" =
      some [.para1Item1KeySchool] ∧
      (lookupArt53Statutory "1.1").map (fun r => [r.unit]) = some [.para1Item1KeySchool]) ∧
    (art53StatutoryUnitsMapping.decode
        "改变或者变相改变公办学校性质的" =
      some [.para1Item2PublicConversion] ∧
      (lookupArt53Statutory "1.2").map (fun r => [r.unit]) = some [.para1Item2PublicConversion]) ∧
    (art53StatutoryUnitsMapping.decode
        "县级人民政府教育行政部门或者乡镇人民政府未采取措施组织适龄儿童、少年入学或者防止辍学的，依照前款规定追究法律责任" =
      some [.para2DropoutPrevention] ∧
      (lookupArt53Statutory "2").map (fun r => [r.unit]) = some [.para2DropoutPrevention]) := by
  simp [art53StatutoryUnitsMapping, LegalModel.mapEntries, LegalModel.EnumerationMapping.ofEntries,
    LegalModel.EnumerationMapping.decode, lookupArt53Statutory, art53LocatorLinks]

/-- 第56条第1款：学校违规收费责令退费及处分责任。 -/
@[legal_model, legal_non_action] inductive Art56p1Refund where
  | orderRefundAndSanction
  deriving DecidableEq, Repr

@[legal_model] def art56p1Scope : LegalModel (List Art56p1Refund) :=
  ⟨refund.reading, [.orderRefundAndSanction]⟩

@[legal_model] def art56p1Mapping : LegalModel.EnumerationMapping art56p1Scope :=
  art56p1Scope.mapSingle "学校违反国家规定收取费用的，由县级人民政府教育行政部门责令退还所收费用；对直接负责的主管人员和其他直接责任人员依法给予处分"

@[norm_projection] def art56p1Projection : LegalModel.EnumerationProjection art56p1Scope :=
  art56p1Mapping.statement .penalty "学校"
    (decode := art56p1Mapping.decodeWrapped "学校违反国家规定收取费用的，")
    (prerequisites := ["违反国家规定收取费用"])

/-- 第56条第2款：学校推销谋利通报批评、没收违法所得及处分责任。 -/
@[legal_model, legal_non_action] inductive Art56p2Promo where
  | critiqueConfiscateAndSanction
  deriving DecidableEq, Repr

@[legal_model] def art56p2Scope : LegalModel (List Art56p2Promo) :=
  ⟨promotionResponse.reading, [.critiqueConfiscateAndSanction]⟩

@[legal_model] def art56p2Mapping : LegalModel.EnumerationMapping art56p2Scope :=
  art56p2Scope.mapSingle "学校以向学生推销或者变相推销商品、服务等方式谋取利益的，由县级人民政府教育行政部门给予通报批评；有违法所得的，没收违法所得；对直接负责的主管人员和其他直接责任人员依法给予处分"

@[norm_projection] def art56p2Projection : LegalModel.EnumerationProjection art56p2Scope :=
  art56p2Mapping.statement .penalty "学校"
    (decode := art56p2Mapping.decodeWrapped "学校以向学生推销或者变相推销商品、服务等方式谋取利益的，")
    (prerequisites := ["以向学生推销或者变相推销商品、服务等方式谋取利益"])

/-- 第56条第3款：国家机关工作人员和教科书审查人员违规编写教科书责任。 -/
@[legal_model, legal_non_action] inductive Art56p3Author where
  | correctDisciplineAndConfiscate
  deriving DecidableEq, Repr

@[legal_model] def art56p3Scope : LegalModel (List Art56p3Author) :=
  ⟨authorResponse.reading, [.correctDisciplineAndConfiscate]⟩

@[legal_model] def art56p3Mapping : LegalModel.EnumerationMapping art56p3Scope :=
  art56p3Scope.mapSingle "国家机关工作人员和教科书审查人员参与或者变相参与教科书编写的，由县级以上人民政府或者其教育行政部门根据职责权限责令限期改正，依法给予行政处分；有违法所得的，没收违法所得"

@[norm_projection] def art56p3Projection : LegalModel.EnumerationProjection art56p3Scope :=
  art56p3Mapping.statement .penalty "国家机关工作人员和教科书审查人员"
    (decode := art56p3Mapping.decodeWrapped "国家机关工作人员和教科书审查人员参与或者变相参与教科书编写的，")
    (prerequisites := ["参与或者变相参与教科书编写"])

end CnLaw.Semantics.CompulsoryEducation.SchoolManagement
