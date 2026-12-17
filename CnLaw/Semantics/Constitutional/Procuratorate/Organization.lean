import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国人民检察院组织法》从设置权限到办案责任
2018 年修订，2019-01-01 施行。第 16、21、24、25、28、29、33、34 条。
https://www.luzhounx.jcy.gov.cn/fzxc/202011/t20201115_3027390.shtml

按同一申请、监督措施、上下级决定或案件逐次核验。主体或关系不符时，
不对该主体下结论。否定仅指所查条件不满足，不推定无效、免责或应受处分。
-/

namespace CnLaw.Semantics.Procuratorate.Organization
open CnLaw CnLaw.Organization CnLaw.Semantics.Shared.ActionVocabulary

/-- 第16条允许派出检察院的两类设置主体。 -/
@[legal_model, legal_non_action] inductive Founder where
  | provincial | cityWithDistricts
  deriving DecidableEq

@[legal_model] def founders : LegalModel (List Founder) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 16 "1"
       "省级人民检察院和设区的市级人民检察院"
     methods := [.literal]
     conclusion := "两类检察院分别可以作为设置主体。"
     scopeNote := "不含第17条的检察室。" }, [.provincial, .cityWithDistricts]⟩

@[legal_model] def founderMapping : LegalModel.EnumerationMapping founders :=
  { entries := [("省级人民检察院", [.provincial]), ("设区的市级人民检察院", [.cityWithDistricts])] }

/-- 逐项核查工作需要、地域、两方同意及本级批准。 -/
@[legal_model] structure Formation where
  need : FactStatus
  specificAreaWithinJurisdiction : FactStatus
  supremeConsent : FactStatus
  provincialDepartmentsConsent : FactStatus
  submittedAndApprovedLocally : FactStatus

@[legal_model] def branch : LegalModel (Option Founder → Formation → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 16 "1"
       "省级人民检察院和设区的市级人民检察院根据检察工作需要，经最高人民检察院和省级有关部门同意，并提请本级人民代表大会常务委员会批准，可以在辖区内特定区域设立人民检察院，作为派出机构。"
     methods := [.literal]
     conclusion := "设置许可须同时满足地域、需要、双方同意及提请本级人大常委会批准的要求。"
     scopeNote := "仅提请尚未获批不能确认设置许可。主体未核或不在两类之内用 none。"
     externalFacts := ["设置院类别、辖区、需要、最高检与省级有关部门同意及本级人大常委会审批情况。"] },
   fun actor f => match actor with
     | none => .undetermined
     | some a => if a ∈ founders.expected then
         f.need.and (f.specificAreaWithinJurisdiction.and (f.supremeConsent.and
           (f.provincialDepartmentsConsent.and f.submittedAndApprovedLocally)))
       else .undetermined⟩

theorem branch_iff (a : Option Founder) (f : Formation) :
    branch.expected a f = .established ↔ a ≠ none ∧ f.need = .established ∧
      f.specificAreaWithinJurisdiction = .established ∧ f.supremeConsent = .established ∧
      f.provincialDepartmentsConsent = .established ∧ f.submittedAndApprovedLocally = .established := by
  cases a with
  | none => simp [branch]
  | some x => cases x <;> simp [branch, founders, FactStatus.and_eq_established_iff]

theorem unverified_founder (f : Formation) : branch.expected none f = .undetermined := rfl

/-- 第21条的监督文书类别。 -/
@[legal_model, legal_non_action] inductive Instrument where
  | protest | correction | recommendation
  deriving DecidableEq

@[legal_model] def instruments : LegalModel (List Instrument) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 21 "1"
       "抗诉、纠正意见、检察建议"
     methods := [.literal]
     conclusion := "三类文书均在依法提出的范围内。"
     scopeNote := "调查核实另列，非文书。" }, [.protest, .correction, .recommendation]⟩

@[legal_model] def instrumentMapping : LegalModel.EnumerationMapping instruments :=
  { entries := [("抗诉", [.protest]), ("纠正意见", [.correction]), ("检察建议", [.recommendation])] }

@[legal_model] def replyObjects : LegalModel (List Instrument) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 21 "1"
       "纠正意见、检察建议的情况"
     methods := [.literal]
     conclusion := "书面回复采纳情况的宾语仅涉及纠正意见和检察建议。"
     scopeNote := "不排除抗诉程序另有规定。" }, [.correction, .recommendation]⟩

@[legal_model] def replyMapping : LegalModel.EnumerationMapping replyObjects :=
  { entries := [("纠正意见", [.correction]), ("检察建议", [.recommendation])] }

/-- 同一次监督中，前三项分别核查调查核实、所选文书、有关单位的配合。
后两项区分收到该文书后的回复义务与及时书面回复的实际履行。 -/
@[legal_model] structure Supervision where
  investigate : FactStatus
  mayIssue : FactStatus
  mustCooperate : FactStatus
  mustReply : FactStatus
  fulfilled : FactStatus

@[legal_model] def supervision : LegalModel (FactStatus → Instrument → FactStatus →
    FactStatus → FactStatus → FactStatus → Supervision) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 21 "1"
       "人民检察院行使本法第二十条规定的法律监督职权，可以进行调查核实，并依法提出抗诉、纠正意见、检察建议。有关单位应当予以配合，并及时将采纳纠正意见、检察建议的情况书面回复人民检察院。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_02_004", "2019-01-01"⟩ 21 "2"
       "抗诉、纠正意见、检察建议的适用范围及其程序，依照法律有关规定。",
       .relatedProvision, "提出所选文书还须另核适用范围和程序。"⟩]
     conclusion := "配合适用于有关单位。查采纳情况回复时按文书区分，履行须及时且书面。"
     scopeNote := "仅查已向有关单位提出所选文书的场景。提出权限与实际提出分查，不判瑕疵文书效力。"
     externalFacts := ["第20条监督场景、文书种类、范围和程序合规、有关单位身份、书面向检察院回复采纳情况、及时性。"] },
   fun oversight doc lawful related written timely =>
     let issue := if doc ∈ instruments.expected then oversight.and lawful else .undetermined
     let cooperate := if related = .established then oversight else FactStatus.undetermined
     let duty := if related = .established ∧ issue = .established then
         FactStatus.ofBool (decide (doc ∈ replyObjects.expected)) else .undetermined
     ⟨oversight, issue, cooperate, duty, if duty = .established then written.and timely else .undetermined⟩⟩

theorem reply_iff (d : Instrument) (w t : FactStatus) :
    (supervision.expected .established d .established .established w t).fulfilled = .established ↔
      d ≠ .protest ∧ w = .established ∧ t = .established := by
  cases d <;> cases w <;> cases t <;> decide

theorem recommendation_pending (t : FactStatus) :
    let r := supervision.expected .established .recommendation .established .established .negated t
    r.mustReply = .established ∧ r.fulfilled = .negated := by cases t <;> decide

theorem protest_cooperation (w t : FactStatus) :
    let r := supervision.expected .established .protest .established .established w t
    r.mustCooperate = .established ∧ r.mustReply = .negated := by constructor <;> rfl

-- 即使监督权限确定，也不能向身份未核定的单位直接归责。
example : (supervision.expected .established .recommendation .established
    .undetermined .negated .negated).mustReply = .undetermined := by decide

example : (supervision.expected .established .correction .undetermined
    .established .established .established).mustReply = .undetermined := by decide

@[legal_model] def correction : LegalModel (List Action) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 24 "1.1"
       "（一）认为下级人民检察院的决定错误的，指令下级人民检察院纠正，或者依法撤销、变更；"
     methods := [.literal]
     conclusion := "指令纠正归入监督，依法撤销和变更分别核查。"
     scopeNote := "动作仅在本项语境下使用，权限条件另核。" }, [.supervise, .revoke, .change]⟩

@[legal_model] def correctionMapping : LegalModel.EnumerationMapping correction :=
  { entries := [("指令下级人民检察院纠正", [.supervise]), ("撤销", [.revoke]), ("变更", [.change])] }

@[legal_model] def designation : LegalModel (List Action) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 24 "1.2"
       "（二）可以对下级人民检察院管辖的案件指定管辖；"
     methods := [.literal]
     conclusion := "指定管辖指向案件管辖分配。"
     scopeNote := "动作仅在本项语境下使用，权限条件另核。" }, [.assign]⟩

@[legal_model] def designationMapping : LegalModel.EnumerationMapping designation :=
  { entries := [("指定管辖", [.assign])] }

@[legal_model] def handling : LegalModel (List Action) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 24 "1.3"
       "（三）可以办理下级人民检察院管辖的案件；"
     methods := [.literal]
     conclusion := "上级院可自行办理案件。"
     scopeNote := "动作仅在本项语境下使用，权限条件另核。" }, [.conduct]⟩

@[legal_model] def handlingMapping : LegalModel.EnumerationMapping handling :=
  { entries := [("办理下级人民检察院管辖的案件", [.conduct])] }

@[legal_model] def deployment : LegalModel (List Action) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 24 "1.4"
       "（四）可以统一调用辖区的检察人员办理案件。"
     methods := [.literal]
     conclusion := "调用限定辖区的检察人员和办案用途。"
     scopeNote := "动作仅在本项语境下使用，权限条件另核。" }, [.mobilize]⟩

@[legal_model] def deploymentMapping : LegalModel.EnumerationMapping deployment :=
  { entries := [("统一调用辖区的检察人员办理案件", [.mobilize])] }

/-- 每次询问一种具体措施，依法撤销与依法变更各按所询行为取证。 -/
@[legal_model] structure Grounds where
  hierarchy : FactStatus
  considersWrong : FactStatus
  legalBasisForRemedy : FactStatus
  lowerJurisdiction : FactStatus
  personnelInArea : FactStatus
  forCaseWork : FactStatus

@[legal_model] def power : LegalModel (Grounds → Action → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 24 "1"
       "上级人民检察院对下级人民检察院行使下列职权："
     methods := [.literal]
     supporting := [⟨correction.reading.source, .relatedProvision, "纠错分支。"⟩,
       ⟨designation.reading.source, .relatedProvision, "指定管辖。"⟩,
       ⟨handling.reading.source, .relatedProvision, "上级办理。"⟩,
       ⟨deployment.reading.source, .relatedProvision, "统一调用。"⟩]
     conclusion := "认为决定错误只约束第一项，第二、三项共用下级管辖事实，第四项另核地域和用途。"
     scopeNote := "仅在上下级关系确证时判断。未列动作不推定禁止。"
     externalFacts := ["上下级关系、上级对决定的判断、撤销或变更的法律依据、管辖、人员所属辖区及用途。"] },
   fun g a =>
     if g.hierarchy ≠ .established then .undetermined
     else if a ∈ correction.expected then
       if a = .supervise then g.considersWrong else g.considersWrong.and g.legalBasisForRemedy
     else if a ∈ designation.expected ∨ a ∈ handling.expected then g.lowerJurisdiction
     else if a ∈ deployment.expected then g.personnelInArea.and g.forCaseWork
     else .undetermined⟩

theorem correction_limits (g : Grounds) (h : g.hierarchy = .established) :
    power.expected g .supervise = g.considersWrong ∧
    (power.expected g .revoke = .established ↔
      g.considersWrong = .established ∧ g.legalBasisForRemedy = .established) ∧
    power.expected g .change = g.considersWrong.and g.legalBasisForRemedy := by
  simp [power, h, correction, FactStatus.and_eq_established_iff]

theorem independent_powers (g : Grounds) (h : g.hierarchy = .established) :
    power.expected g .assign = g.lowerJurisdiction ∧
    power.expected g .conduct = g.lowerJurisdiction ∧
    (power.expected g .mobilize = .established ↔
      g.personnelInArea = .established ∧ g.forCaseWork = .established) := by
  simp [power, h, correction, designation, handling, deployment, FactStatus.and_eq_established_iff]

theorem outside_hierarchy (g : Grounds) (a : Action) (h : g.hierarchy ≠ .established) :
    power.expected g a = .undetermined := by simp [power, h]

/-- 先核上级决定的书面形式，再独立核执行义务与同时报告的条件。 -/
@[legal_model] def form : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 24 "2"
       "上级人民检察院的决定，应当以书面形式作出。"
     methods := [.literal]
     conclusion := "确定属于上级决定才检查书面形式。"
     scopeNote := "不判断形式欠缺对决定效力的影响。" },
   fun decision written => if decision = .established then written else .undetermined⟩

@[legal_model] def execution : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
    FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 25 "1"
       "下级人民检察院应当执行上级人民检察院的决定；有不同意见的，可以在执行的同时向上级人民检察院报告。"
     methods := [.literal, .systematic]
     supporting := [⟨form.reading.source, .relatedProvision, "形式审查与可执行决定的认定分开。"⟩]
     conclusion := "依次返回书面形式符合、执行义务、此时可向上级院报告异议。异议不停止执行。"
     scopeNote := "先核是否为上级决定。对本下级院是否适用存疑时，仅就书面形式作答。"
     externalFacts := ["上下级决定关系及决定适用性、书面形式、不同意见、报告时是否正在执行。"] },
   fun decision applicable written dissent executing =>
     let duty := if decision = .established ∧ applicable = .established then
       FactStatus.established else .undetermined
     (form.expected decision written, duty,
      if duty = .established then dissent.and executing else .undetermined)⟩

theorem simultaneous_report (w d e : FactStatus) :
    let r := execution.expected .established .established w d e
    r.1 = w ∧ r.2.1 = .established ∧
      (r.2.2 = .established ↔ d = .established ∧ e = .established) := by
  simp [execution, form, FactStatus.and_eq_established_iff]

theorem disputed_application (w d e : FactStatus) :
    execution.expected .established .undetermined w d e = (w, .undetermined, .undetermined) := rfl

/-- 按拟参加办案的检察官人数，分别核对独任和办案组的人数条件。 -/
@[legal_model] def staffing : LegalModel (Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 28 "1"
       "人民检察院办理案件，根据案件情况可以由一名检察官独任办理，也可以由两名以上检察官组成办案组办理。"
     methods := [.literal]
     conclusion := "独任恰为一人，两名以上含两名。零人两者均不满足。"
     scopeNote := "不按人数自动选定办案形式，案件是否适宜另核。"
     externalFacts := ["去重后的检察官人数，不计辅助人员。"] },
   fun count => match count with
     | none => (.undetermined, .undetermined)
     | some n => (.ofBool (decide (n = 1)), .ofBool (decide (2 ≤ n)))⟩

/-- 核办案组方案。分别返回人数条件与指定人数条件；名册矛盾时保留前一项。 -/
@[legal_model] def team : LegalModel (Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 28 "2"
       "由检察官办案组办理的，检察长应当指定一名检察官担任主办检察官，组织、指挥办案组办理案件。"
     methods := [.literal, .systematic]
     supporting := [⟨staffing.reading.source, .relatedProvision, "先查组成人数。"⟩]
     conclusion := "成组须至少两人，检察长指定其中恰好一人为主办。"
     scopeNote := "人数不足或指定数超过名册时不作指定合规判断。不核实际组织、指挥行为。"
     externalFacts := ["同一组检察官人数及其中由检察长指定为主办的人数。"] },
   fun count leads =>
     let size := (staffing.expected count).2
     (size, match count, leads with
       | some n, some k => if size = .established ∧ k ≤ n then .ofBool (decide (k = 1))
                           else .undetermined
       | _, _ => .undetermined)⟩

theorem staffing_split (n : Nat) :
    (staffing.expected (some n) =
      if n = 0 then (.negated, .negated) else if n = 1 then (.established, .negated)
      else (.negated, .established)) := by
  cases n with
  | zero => decide
  | succ n => cases n <;> simp [staffing, FactStatus.ofBool]

theorem team_iff (n k : Nat) :
    (team.expected (some n) (some k)).2 = .established ↔ 1 < n ∧ k = 1 := by
  by_cases h : 2 ≤ n <;> by_cases e : k = 1 <;> by_cases l : k ≤ n <;>
    simp [team, staffing, h, l, e, FactStatus.ofBool] <;> omega

theorem missing_counts (n k : Option Nat) :
    team.expected none k = (.undetermined, .undetermined) ∧
    (team.expected n none).2 = .undetermined := by
  cases n <;> cases k <;> constructor <;> rfl

theorem inconsistent_roster (n k : Nat) (h : n < k) :
    (team.expected (some n) (some k)).2 = .undetermined := by
  simp [team, Nat.not_le.mpr h]

theorem team_boundaries (n : Nat) :
    team.expected (some 1) (some 1) = (.negated, .undetermined) ∧
    team.expected (some 2) (some 1) = (.established, .established) ∧
    team.expected (some 3) (some 1) = (.established, .established) ∧
    (team.expected (some (n+2)) (some 0)).2 = .negated ∧
    (team.expected (some (n+2)) (some 2)).2 = .negated := by
  simp [team, staffing, FactStatus.ofBool]

/-- 重大办案事项的决定要求与实际决定分别取证。 -/
@[legal_model] def chiefReview : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 29 "1"
       "检察官在检察长领导下开展工作，重大办案事项由检察长决定。"
     methods := [.literal]
     conclusion := "核查重大办案事项上检察长作出决定这一环节是否已有证据落实。"
     scopeNote := "不推断检察长须亲自办理全部案件，不以签发法律文书代替决定，也不裁判委托效力。"
     externalFacts := ["事项重大性、检察长实际就该事项作出决定。"] },
   fun major decided => major.and decided⟩

/-- 各项行为按角色独立取证，可由不同人员作出。 -/
@[legal_model] structure Participation where
  discussed : FactStatus
  reportedFacts : FactStatus
  expressedOpinion : FactStatus
  castVote : FactStatus
  committeeDecided : FactStatus

@[legal_model] structure Duties where
  facts : FactStatus
  opinion : FactStatus
  vote : FactStatus
  execute : FactStatus

@[legal_model] def deliberation : LegalModel (Participation → Duties) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 33 "2"
       "检察委员会讨论案件，检察官对其汇报的事实负责，检察委员会委员对本人发表的意见和表决负责。检察委员会的决定，检察官应当执行。"
     methods := [.literal]
     conclusion := "讨论案件时分别查汇报者的事实责任、委员本人的意见和表决责任。执行义务另以委员会决定为据。"
     scopeNote := "不从委员发言推定已表决或已经形成决定。讨论事实与决定证据不相容时执行问题待核。"
     externalFacts := ["委员会讨论案件、检察官汇报事实、委员发表意见、委员表决、委员会作出案件决定。"] },
   fun p => ⟨p.discussed.and p.reportedFacts, p.discussed.and p.expressedOpinion,
     p.discussed.and p.castVote,
     if p.discussed = .negated ∧ p.committeeDecided = .established then .undetermined
     else p.committeeDecided⟩⟩

theorem opinion_without_vote (p : Participation) (h : p.discussed = .established)
    (o : p.expressedOpinion = .established) (v : p.castVote = .negated) :
    (deliberation.expected p).opinion = .established ∧
    (deliberation.expected p).vote = .negated ∧
    (deliberation.expected p).execute = p.committeeDecided := by
  simp [deliberation, h, o, v, FactStatus.and]

/-- 同一案件可以有多个决定。逐人核对其所作决定，不预设责任互斥。 -/
@[legal_model] structure Decisions where
  majorMatter : FactStatus
  chiefDecided : FactStatus
  prosecutorDecided : FactStatus
  withinAuthority : FactStatus
  participation : Participation

@[legal_model] structure Allocation where
  majorStep : FactStatus
  prosecutor : FactStatus
  chief : FactStatus
  committee : FactStatus
  duties : Duties

@[legal_model] def responsibility : LegalModel (Decisions → Allocation) :=
  ⟨{ source := .inEdition ⟨"cn_02_004", "2019-01-01"⟩ 34 "1"
       "人民检察院实行检察官办案责任制。检察官对其职权范围内就案件作出的决定负责。检察长、检察委员会对案件作出决定的，承担相应责任。"
     methods := [.literal, .systematic]
     supporting := [⟨chiefReview.reading.source, .relatedProvision, "区分重大事项决定要求和实际决定。"⟩,
       ⟨deliberation.reading.source, .relatedProvision, "分别保留汇报、意见、表决和执行责任。"⟩]
     conclusion := "检察官的决定责任须本人决定且在职权内，检察长和委员会各看实际决定。"
     scopeNote := "仅核本条责任依据。越权后果、责任大小及追责条件另查。委员会决定与未讨论记录冲突时保留未决。"
     externalFacts := ["按法定角色核实实际决定及职权边界，不从承办、签发、汇报或投票倒推决定。"] },
   fun d =>
     let p := d.participation
     let duties := deliberation.expected p
     ⟨chiefReview.expected d.majorMatter d.chiefDecided,
      d.prosecutorDecided.and d.withinAuthority, d.chiefDecided,
      if p.discussed = .negated ∧ p.committeeDecided = .established then .undetermined
      else p.committeeDecided, duties⟩⟩

theorem chief_distinction (d : Decisions) :
    let r := responsibility.expected d
    (r.majorStep = .established ↔ d.majorMatter = .established ∧ d.chiefDecided = .established) ∧
    (d.majorMatter = .negated → r.majorStep = .negated ∧ r.chief = d.chiefDecided) := by
  simp [responsibility, chiefReview, FactStatus.and_eq_established_iff]
  intro h
  rw [h]
  rfl

theorem decision_scope (d : Decisions) :
    (responsibility.expected d).prosecutor = .established ↔
      d.prosecutorDecided = .established ∧ d.withinAuthority = .established :=
  FactStatus.and_eq_established_iff _ _

theorem report_without_deciding (d : Decisions)
    (h : d.participation.discussed = .established)
    (f : d.participation.reportedFacts = .established)
    (c : d.participation.committeeDecided = .established)
    (n : d.prosecutorDecided = .negated) :
    let r := responsibility.expected d
    r.duties.facts = .established ∧ r.duties.execute = .established ∧
    r.committee = .established ∧ r.prosecutor = .negated := by
  simp [responsibility, deliberation, h, f, c, n, FactStatus.and]

theorem conflicting_records (d : Decisions) (h : d.participation.discussed = .negated)
    (c : d.participation.committeeDecided = .established) :
    let r := responsibility.expected d
    r.committee = .undetermined ∧ r.duties.execute = .undetermined := by
  simp [responsibility, deliberation, h, c]

-- 独立核对主法源及第21条程序转引的条款项，防止改动定位却未改变计算结果。
example :
    let sources := [founders.reading.source, branch.reading.source, instruments.reading.source,
      replyObjects.reading.source, supervision.reading.source] ++
      supervision.reading.supporting.map (·.source) ++
      [power.reading.source, correction.reading.source, designation.reading.source,
       handling.reading.source, deployment.reading.source, form.reading.source,
       execution.reading.source, staffing.reading.source, team.reading.source,
       chiefReview.reading.source, deliberation.reading.source, responsibility.reading.source]
    sources.map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(16,"1"), (16,"1"), (21,"1"), (21,"1"), (21,"1"), (21,"2"),
       (24,"1"), (24,"1.1"), (24,"1.2"), (24,"1.3"), (24,"1.4"), (24,"2"),
       (25,"1"), (28,"1"), (28,"2"), (29,"1"), (33,"2"), (34,"1")] := by rfl

end CnLaw.Semantics.Procuratorate.Organization
