import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》调查、抢救保护与代表性传承人
2011-02-25 通过，2011-06-01 施行。https://zwfw.mct.gov.cn/flagship/zcfg/zcfgDetail?uuid=4

第16、17、25、27、29、31条。按同一项目逐阶段核对，调查对象与传承人身份分开。
三值输入须就同一事实归并证据，证据冲突时该事实未定。未命中某一依据不推出免责。
-/
namespace CnLaw.Semantics.IntangibleHeritage.Transmission
open CnLaw CnLaw.Organization

@[legal_auxiliary "展开三值析取的确证条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "展开三值否定的确证条件"]
private theorem denied (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

/-- 对已经发生的调查，核对可确证的权益保障违反情形，独立于境外调查审批。 -/
@[legal_model] def infringement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_056", "2011-06-01", 16, "1"⟩, "进行非物质文化遗产调查，应当征得调查对象的同意，尊重其风俗习惯，不得损害其合法权益。"⟩
     methods := [.literal]
     conclusion := "未征得同意、不尊重风俗习惯、损害合法权益各自足以认定本条要求未获遵守。"
     scopeNote := "只查调查者对该调查对象的行为，不判断处罚。"
     externalFacts := ["同意、尊重风俗习惯及损害事实。"] },
   fun consent respect harm => (consent.not.or respect.not).or harm⟩

theorem violation_iff (c r h : FactStatus) :
    infringement.expected c r h = .established ↔
      (c = .negated ∨ r = .negated) ∨ h = .established := by
  simp only [infringement, either, denied]

theorem consent_pending (r h : FactStatus) :
    infringement.expected .undetermined r h = .undetermined ↔
      r ≠ .negated ∧ h ≠ .established := by cases r <;> cases h <;> decide

/-- 已经发现的项目。分别检查县级文化主管部门的抢救措施缺口及传承支持义务。 -/
@[legal_model] def rescue : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_056", "2011-06-01", 17, "1"⟩, "对通过调查或者其他途径发现的濒临消失的非物质文化遗产项目，县级人民政府文化主管部门应当立即予以记录并收集有关实物，或者采取其他抢救性保存措施；对需要传承的，应当采取有效措施支持传承。"⟩
     methods := [.literal]
     conclusion := "濒危时立即记录并收集有关实物，或采取其他抢救性保存措施。需要传承时另须有效支持。"
     scopeNote := "发现途径不限于调查。第二个结果只问是否应支持，不评价实际支持。"
     externalFacts := ["濒临消失、及时记录和收集、替代措施是否合格、传承需要。"] },
   fun risk recorded collected other need =>
     (risk.and ((recorded.and collected).or other).not, risk.and need)⟩

theorem rescue_gap (r c o n : FactStatus) :
    (rescue.expected .established r c o n).1 = .established ↔
      (r = .negated ∨ c = .negated) ∧ o = .negated := by
  cases n <;> cases r <;> cases c <;> cases o <;> decide

theorem alternative_preserves_support (r c n : FactStatus) :
    rescue.expected .established r c .established n = (.negated, n) := by
  cases r <;> cases c <;> cases n <;> rfl

/-- 同一项目可同时有国家级和本省级依据。两项分别核实，地方项目须由本级政府批准公布。 -/
@[legal_model] structure Listings where
  national : FactStatus
  localApproved : FactStatus

/-- 对国务院及所查省级文化主管部门，分别返回应组织制定规划、应重点保护。 -/
@[legal_model] def planning : LegalModel
    (Listings → FactStatus → (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := ⟨⟨.registered "cn_04_056", "2011-06-01", 25, "3"⟩, "制定非物质文化遗产代表性项目保护规划，应当对濒临消失的非物质文化遗产代表性项目予以重点保护。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_056", "2011-06-01", 25, "1"⟩, "国务院文化主管部门应当组织制定保护规划，对国家级非物质文化遗产代表性项目予以保护。"⟩, .relatedProvision, "国家级规划责任。"⟩,
       ⟨⟨⟨.registered "cn_04_056", "2011-06-01", 25, "2"⟩, "省、自治区、直辖市人民政府文化主管部门应当组织制定保护规划，对本级人民政府批准公布的地方非物质文化遗产代表性项目予以保护。"⟩, .relatedProvision, "本级批准公布的地方项目规划责任。"⟩]
     conclusion := "各自的项目范围决定规划责任，濒临消失再触发规划中的重点保护。"
     scopeNote := "仅核两款所列机关各自制定规划时的责任。"
     externalFacts := ["两个层级的项目归属及濒危状态。"] },
   fun l risk => ((l.national, l.national.and risk), (l.localApproved, l.localApproved.and risk))⟩

theorem priority_iff (l : Listings) (r : FactStatus) :
    ((planning.expected l r).1.2 = .established ↔
      l.national = .established ∧ r = .established) ∧
    ((planning.expected l r).2.2 = .established ↔
      l.localApproved = .established ∧ r = .established) := by
  simp only [planning, FactStatus.and_eq_established_iff, and_self]

theorem rescue_before_listing (n : FactStatus) :
    rescue.expected .established .established .negated .negated n = (.established, n) ∧
    planning.expected ⟨.negated, .negated⟩ .established =
      ((.negated, .negated), (.negated, .negated)) := by cases n <;> decide

/-- 对法定主管部门负责监督的规划，分别核查监督检查缺口、发现实施不力后的处置缺口。 -/
@[legal_model] def oversight : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_056", "2011-06-01", 27, "1"⟩, "国务院文化主管部门和省、自治区、直辖市人民政府文化主管部门应当对非物质文化遗产代表性项目保护规划的实施情况进行监督检查；发现保护规划未能有效实施的，应当及时纠正、处理。"⟩
     methods := [.literal]
     conclusion := "监督检查不以先发现问题为条件。发现未能有效实施后，及时纠正和处理均须落实。"
     scopeNote := "仅对国务院或省级文化主管部门所涉规划核查，不推定问题只能经检查发现。"
     externalFacts := ["监督检查、发现未有效实施、及时纠正、及时处理。"] },
   fun inspected found corrected handled =>
     (inspected.not, found.and (corrected.and handled).not)⟩

theorem response_gap (i f c h : FactStatus) :
    (oversight.expected i f c h).2 = .established ↔
      f = .established ∧ (c = .negated ∨ h = .negated) := by
  cases f <;> cases c <;> cases h <;> cases i <;> decide

theorem no_discovery (c h : FactStatus) :
    oversight.expected .negated .negated c h = (.established, .negated) := by rfl

/-- 三项资格条件的核查栏。第二项包含领域代表性与区域影响两面。 -/
@[legal_model, legal_non_action] inductive Criterion where
  | mastery | standing | active
  deriving DecidableEq

@[legal_model] def criteria : LegalModel (List Criterion) :=
  ⟨{ source := ⟨⟨.registered "cn_04_056", "2011-06-01", 29, "2"⟩, "非物质文化遗产代表性项目的代表性传承人应当符合下列条件："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_056", "2011-06-01", 29, "2.1"⟩, "（一）熟练掌握其传承的非物质文化遗产；"⟩, .relatedProvision, "掌握程度。"⟩,
       ⟨⟨⟨.registered "cn_04_056", "2011-06-01", 29, "2.2"⟩, "（二）在特定领域内具有代表性，并在一定区域内具有较大影响；"⟩, .relatedProvision, "领域与区域要求并列。"⟩,
       ⟨⟨⟨.registered "cn_04_056", "2011-06-01", 29, "2.3"⟩, "（三）积极开展传承活动。"⟩, .relatedProvision, "实际传承活动。"⟩]
     conclusion := "三个编号项均为必要条件。"
     scopeNote := "仅限本法代表性传承人认定的实体条件。" },
   [.mastery, .standing, .active]⟩

@[legal_model] def criteriaMapping : LegalModel.EnumerationMapping criteria where
  entries := [("熟练掌握其传承的非物质文化遗产", [.mastery]),
    ("在特定领域内具有代表性，并在一定区域内具有较大影响", [.standing]),
    ("积极开展传承活动", [.active])]

@[legal_model] structure Candidate where
  mastery : FactStatus
  fieldStanding : FactStatus
  regionalInfluence : FactStatus
  active : FactStatus

/-- 分别核对国务院和本省级文化主管部门认定此人的项目与个人条件。 -/
@[legal_model] def recognition : LegalModel (Listings → Candidate → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_056", "2011-06-01", 29, "1"⟩, "国务院文化主管部门和省、自治区、直辖市人民政府文化主管部门对本级人民政府批准公布的非物质文化遗产代表性项目，可以认定代表性传承人。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨criteria.reading.source, .relatedProvision, "同条第二款的三项条件。"⟩]
     conclusion := "本级政府批准公布与个人条件须同时成立，满足条件仍属可以认定。"
     scopeNote := "只问两个指定层级各自的实体基础，不确认程序完成或认定结果。"
     externalFacts := ["国家级须核国务院批准公布，省级核本级批准公布。个人能力、代表性、影响及活动另核。"] },
   fun l c =>
     let check : Criterion → FactStatus
       | .mastery => c.mastery
       | .standing => c.fieldStanding.and c.regionalInfluence
       | .active => c.active
     let qualified := FactStatus.all (criteria.expected.map check)
     (l.national.and qualified, l.localApproved.and qualified)⟩

theorem provincial_iff (l : Listings) (c : Candidate) :
    (recognition.expected l c).2 = .established ↔
      l.localApproved = .established ∧ c.mastery = .established ∧
      (c.fieldStanding = .established ∧ c.regionalInfluence = .established) ∧
      c.active = .established := by
  simp [recognition, criteria, FactStatus.all, FactStatus.and_eq_established_iff]

theorem national_only (p : FactStatus) :
    recognition.expected ⟨.established, .negated⟩ ⟨.established, .established, p, .established⟩ =
      (p, .negated) := by cases p <;> rfl

/-- 已作认定的程序核查。参照评审及认定后公布分别取证。 -/
@[legal_model] def procedure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_056", "2011-06-01", 29, "3"⟩, "认定非物质文化遗产代表性项目的代表性传承人，应当参照执行本法有关非物质文化遗产代表性项目评审的规定，并将所认定的代表性传承人名单予以公布。"⟩
     methods := [.literal]
     conclusion := "应当参照项目评审规定并公布已认定名单，推荐人选公示不能充当名单公布。"
     scopeNote := "仅查已认定情形这两项程序要求，不把项目公示期间直接移作传承人期限。"
     externalFacts := ["适用的参照评审程序是否落实、认定后名单是否公布。"] },
   fun reviewed announced => reviewed.and announced⟩

theorem eligible_without_publication (reviewed : FactStatus) (l : Listings) :
    recognition.expected l ⟨.established, .established, .established, .established⟩ =
      (l.national, l.localApproved) ∧ procedure.expected reviewed .negated = .negated := by
  simp [recognition, criteria, FactStatus.all, FactStatus.and_established]
  cases reviewed <;> rfl

/-- 四个义务项目的核查栏位。每栏核定完整项目，包括第一项的培养后继人才。 -/
@[legal_model, legal_non_action] inductive Duty where
  | succession | custody | cooperation | outreach
  deriving DecidableEq

@[legal_model] def duties : LegalModel (List Duty) :=
  ⟨{ source := ⟨⟨.registered "cn_04_056", "2011-06-01", 31, "1"⟩, "非物质文化遗产代表性项目的代表性传承人应当履行下列义务："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_056", "2011-06-01", 31, "1.1"⟩, "（一）开展传承活动，培养后继人才；"⟩, .relatedProvision, "传承及人才培养。"⟩,
       ⟨⟨⟨.registered "cn_04_056", "2011-06-01", 31, "1.2"⟩, "（二）妥善保存相关的实物、资料；"⟩, .relatedProvision, "实物资料保管。"⟩,
       ⟨⟨⟨.registered "cn_04_056", "2011-06-01", 31, "1.3"⟩, "（三）配合文化主管部门和其他有关部门进行非物质文化遗产调查；"⟩, .relatedProvision, "配合部门调查。"⟩,
       ⟨⟨⟨.registered "cn_04_056", "2011-06-01", 31, "1.4"⟩, "（四）参与非物质文化遗产公益性宣传。"⟩, .relatedProvision, "公益性宣传。"⟩]
     conclusion := "四项义务分别核查，履行其中一项不能替代另一项。"
     scopeNote := "仅限本项目的代表性传承人，配合调查与调查者的义务分开。" },
   [.succession, .custody, .cooperation, .outreach]⟩

@[legal_model] def dutiesMapping : LegalModel.EnumerationMapping duties where
  entries := [("开展传承活动，培养后继人才", [.succession]),
    ("妥善保存相关的实物、资料", [.custody]),
    ("配合文化主管部门和其他有关部门进行非物质文化遗产调查", [.cooperation]),
    ("参与非物质文化遗产公益性宣传", [.outreach])]

/-- 对同一项已经核定的不履行情形审查理由，不能挪用另一项的理由。
未到履行时点或部分履行能否定性须另核。 -/
@[legal_model] structure Record where
  failure : FactStatus
  justified : FactStatus

/-- 第一项为可取消资格并重新认定的事由，第二项为可重新认定的事由（含前者）。
不从丧失能力反推无正当理由。 -/
@[legal_model] def grounds : LegalModel
    (FactStatus → (Duty → Record) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_056", "2011-06-01", 31, "2"⟩, "非物质文化遗产代表性项目的代表性传承人无正当理由不履行前款规定义务的，文化主管部门可以取消其代表性传承人资格，重新认定该项目的代表性传承人；丧失传承能力的，文化主管部门可以重新认定该项目的代表性传承人。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨duties.reading.source, .relatedProvision, "逐项核实前款义务。"⟩]
     conclusion := "无正当理由不履行可取消并重新认定。丧失能力独立支持重新认定。"
     scopeNote := "仅核文化主管部门在本款下的事由，不推定已行使裁量或符合国家级管理程序。"
     assumptions := ["按项核查，任一项已被认定构成本款无正当理由不履行即有第一种事由。"]
     externalFacts := ["传承人身份、各项不履行的定性与相应正当理由、丧失传承能力。"] },
   fun bearer records lost =>
     let breach := duties.expected.foldr (fun d acc =>
         ((records d).failure.and (records d).justified.not).or acc) FactStatus.negated
     if bearer = .established then (breach, breach.or lost)
     else (.undetermined, .undetermined)⟩

theorem cancellation_iff (b : FactStatus) (r : Duty → Record) (lost : FactStatus) :
    (grounds.expected b r lost).1 = .established ↔
      b = .established ∧ ∃ d, (r d).failure = .established ∧ (r d).justified = .negated := by
  cases b <;> simp [grounds, duties, either, FactStatus.and_eq_established_iff, denied]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨.succession, h⟩
    · exact ⟨.custody, h⟩
    · exact ⟨.cooperation, h⟩
    · exact ⟨.outreach, h⟩
  · rintro ⟨d,h⟩
    cases d <;> simp [h]

theorem reassessment_iff (r : Duty → Record) (lost : FactStatus) :
    (grounds.expected .established r lost).2 = .established ↔
      (∃ d, (r d).failure = .established ∧ (r d).justified = .negated) ∨
      lost = .established := by
  change ((grounds.expected .established r lost).1.or lost) = .established ↔ _
  simp only [either, cancellation_iff, true_and]

theorem outside_bearer (b : FactStatus) (h : b ≠ .established) (r : Duty → Record)
    (lost : FactStatus) :
    grounds.expected b r lost = (.undetermined, .undetermined) := by simp [grounds, h]

/-- 唯一不履行项是配合调查。理由待核时，丧失能力仍可单独支持重新认定。 -/
theorem loss_with_excuse (j : FactStatus) :
    grounds.expected .established (fun d =>
      if d = .cooperation then ⟨.established, j⟩ else ⟨.negated, .negated⟩)
      .established = (j.not, .established) := by cases j <;> decide

-- 不得把已履行项缺少理由当作另一项无正当理由。
example : grounds.expected .established (fun d =>
    if d = .custody then ⟨.established, .established⟩ else ⟨.negated, .negated⟩)
    .negated = (.negated, .negated) := by decide

-- 回归核对主引与辅引的条、款、项，防止只改条号而保持判断不变。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun s =>
        (s.provision.article, s.provision.paragraph)
    [infringement.reading, rescue.reading, planning.reading, oversight.reading,
      criteria.reading, recognition.reading, procedure.reading, duties.reading,
      grounds.reading].map positions =
      [[(16,"1")], [(17,"1")], [(25,"3"), (25,"1"), (25,"2")], [(27,"1")],
       [(29,"2"), (29,"2.1"), (29,"2.2"), (29,"2.3")], [(29,"1"), (29,"2")],
       [(29,"3")], [(31,"1"), (31,"1.1"), (31,"1.2"), (31,"1.3"), (31,"1.4")],
       [(31,"2"), (31,"1")]] := by rfl

end CnLaw.Semantics.IntangibleHeritage.Transmission
