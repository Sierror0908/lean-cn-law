import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.Organization
import CnLaw.Semantics.Constitutional.PublicOffice.Assembly

/-!
# 中华人民共和国全国人民代表大会常务委员会议事规则
2022-06-24 第二次修正，2022-06-25 施行。
https://www.hmo.gov.cn/2026/08/21/ARTIN8oeMqeizcyhnc952f5I260821.shtml

第6、7、9条核对会期、出席和通知，第18、39条区分提案与质询，
第44、46至48条核对发言和表决程序。每项只回答指定条件，未推断决议效力。
人数均按不同的常委会组成人员计，出席门槛复用 PublicOffice.StandingVote。
-/

namespace CnLaw.Semantics.NpcscRules
open CnLaw CnLaw.Organization CnLaw.Semantics.PublicOffice

inductive RulesEdition where | amended2022 deriving DecidableEq

@[legal_auxiliary "固定镜像正文的路径、摘要与版本窗口，供版别登记使用"]
def text2022 : Edition.Version :=
  ⟨"cn_02_012", "法律/全国人民代表大会常务委员会议事规则",
   "4ad759023f0cc6d2d02b50d9f4795d53bf5ab48fb3ef91ea709638949c1104d6", 20220625, none⟩

@[legal_edition_family] def family : Edition.Family RulesEdition :=
  let ref : Edition.Reference := ⟨text2022.instrument, "2022-06-24"⟩
  ⟨text2022.instrument, [(.amended2022, ⟨ref, "中华人民共和国全国人民代表大会常务委员会议事规则"⟩)],
   by decide, by decide, by decide, by decide, [(.amended2022, ⟨ref, text2022⟩)]⟩

/-- 依次核对一般周期、加开条件、临时召集条件。 -/
@[legal_model] def schedule :
    LegalModel (Nat → FactStatus → FactStatus → Bool × FactStatus × FactStatus) :=
  ⟨{ source := family.source .amended2022 6 "1" "全国人民代表大会常务委员会会议一般每两个月举行一次，必要时可以加开会议；有特殊需要的时候，可以临时召集会议。"
     methods := [.literal]
     conclusion := "一般周期按两个月比对。必要与特殊需要分别支持加开与临时召集，二者可以并存。"
     scopeNote := "偏离一般周期本身不判违法。许可不证明实际临时召集。"
     externalFacts := ["相邻例会间隔的日历月数、加开的必要性、临时召集的特殊需要。"] },
   fun months necessary special => (months == 2, necessary, special)⟩

theorem ordinary_interval (m : Nat) (n s : FactStatus) :
    (schedule.expected m n s).1 = true ↔ 1 < m ∧ m < 3 := by
  simp [schedule]
  omega

@[legal_model] def videoPermission : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .amended2022 7 "2" "遇有特殊情况，经委员长会议决定，常务委员会组成人员可以通过网络视频方式出席会议。"
     methods := [.literal]
     conclusion := "特殊情况和委员长会议决定缺一不可。"
     scopeNote := "只核组成人员的视频出席许可，不推定实际出席。" },
   fun special decision => special.and decision⟩

/-- 现场和视频名册已去重。视频出席依据不明且可能改变人数结论时保留未决。 -/
@[legal_model] def attendance :
    LegalModel (Nat → Nat → Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .amended2022 7 "1" "常务委员会会议有常务委员会全体组成人员的过半数出席，始得举行。"
     supporting := [⟨videoPermission.reading.source, .relatedProvision, "视频出席的依据。"⟩]
     methods := [.literal, .systematic]
     conclusion := "以全体为分母。只有计入视频才过半时，须确认视频许可，否则不推断争议出席的效力。"
     scopeNote := "总数为零或名册超员返回未决。只核人数，不审查其他程序。"
     externalFacts := ["全体、现场、视频人数，特殊情况和委员长会议决定。"] },
   fun total room video special decision =>
     if total = 0 ∨ total < room + video then .undetermined
     else if StandingVote.quorate ⟨total, room, 0, 0, 0⟩ then .established
     else if !StandingVote.quorate ⟨total, room + video, 0, 0, 0⟩ then .negated
     else if videoPermission.expected special decision = .established then .established
     else .undetermined⟩

theorem attendance_invalid (t r v : Nat) (s d : FactStatus) (h : t = 0 ∨ r + v > t) :
    attendance.expected t r v s d = .undetermined := by
  simp [attendance, h]

theorem video_decisive (t r v : Nat) (s d : FactStatus)
    (valid : r + v ≤ t) (low : r ≤ t / 2) (high : t / 2 < r + v) :
    attendance.expected t r v s d =
      if s = .established ∧ d = .established then .established else .undetermined := by
  have hz : t ≠ 0 := by omega
  have hr : r ≤ t := by omega
  have hl : ¬ t < 2 * r := by omega
  have hh : t < 2 * (r + v) := by omega
  simp [attendance, hz, Nat.not_lt.mpr valid, StandingVote.quorate, StandingVote.consistent,
    hr, hl, Nat.not_le.mpr hh]
  cases s <;> cases d <;> decide

theorem attendance_insufficient (t r v : Nat) (s d : FactStatus)
    (ht : 0 < t) (low : r + v ≤ t / 2) :
    attendance.expected t r v s d = .negated := by
  simp [attendance, StandingVote.quorate, StandingVote.consistent]
  repeat first | rfl | omega | split

theorem attendance_cutoff (t : Nat) (s d : FactStatus) (ht : 0 < t) :
    attendance.expected t (t / 2) 0 s d = .negated ∧
    attendance.expected t (t / 2 + 1) 0 s d = .established := by
  simp [attendance, StandingVote.quorate, StandingVote.consistent]
  constructor <;> repeat first | rfl | omega | split

/-- 已发出通知。天数是实际提前的自然日数，临时召集是事实而非许可。 -/
@[legal_model] def notice : LegalModel (Nat → FactStatus → FactStatus) :=
  ⟨{ source := family.source .amended2022 9 "1" "常务委员会举行会议，应当在会议举行七日以前，将开会日期、建议会议讨论的主要事项，通知常务委员会组成人员和列席会议的人员；临时召集的会议，可以临时通知。"
     methods := [.literal]
     assumptions := ["七日以前按至少提前七日计，含倒数第七日。"]
     conclusion := "不足七日时，只有临时召集才允许临时通知。"
     scopeNote := "只核通知时间，不判断内容、送达对象或召集合法性。" },
   fun days temporary => if 7 ≤ days then .established else temporary⟩

theorem notice_cutoff (days : Nat) (temp : FactStatus) :
    (notice.expected days temp = .established ↔ days > 6 ∨ temp = .established) ∧
    (notice.expected days temp = .undetermined ↔ days ≤ 6 ∧ temp = .undetermined) := by
  simp only [notice]
  split <;> simp_all <;> omega

/-- 即使加开获准，也不能单凭加开事实缩短通知时间。 -/
theorem extra_short_notice (d : Nat) (hd : d < 7) (special : FactStatus) :
    (schedule.expected 1 .established special).2.1 = .established ∧
    notice.expected d .negated = .negated ∧ notice.expected d .established = .established := by
  simp [schedule, notice, Nat.not_le.mpr hd]

/-- 委员长会议自身提案的审议路径。 -/
@[legal_model] def councilMotion : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .amended2022 18 "1" "委员长会议可以向常务委员会提出属于常务委员会职权范围内的议案，由常务委员会会议审议。"
     methods := [.literal]
     conclusion := "委员长会议提案查常委会职权范围，不附组成人员联名门槛。"
     scopeNote := "未确认由委员长会议提出时，本路径不判断其他主体资格。" },
   fun byCouncil withinPower => if byCouncil = .established then withinPower else .undetermined⟩

/-- 只列第18条第2款提案主体与第39条质询对象的并集。 -/
@[legal_model, legal_non_action] inductive Body where
  | council | military | supervision | court | procuratorate | committee | department
  deriving DecidableEq

open CnLaw.Semantics.OrganizationAuthority

@[legal_model] def sponsors : LegalModel (List Body) :=
  ⟨{ source := family.source .amended2022 18 "2" "国务院，中央军事委员会，国家监察委员会，最高人民法院，最高人民检察院，全国人民代表大会各专门委员会"
     methods := [.literal]
     conclusion := "全国人大各专门委员会和五个具名机关属于本款主体。"
     scopeNote := "只列第二款，不将国务院各部门等同于国务院。" },
   [.council, .military, .supervision, .court, .procuratorate, .committee]⟩

@[legal_model] def sponsorsMapping : LegalModel.EnumerationMapping sponsors where
  entries := [("国务院", [.council]), ("中央军事委员会", [.military]), ("国家监察委员会", [.supervision]),
    ("最高人民法院", [.court]), ("最高人民检察院", [.procuratorate]), ("全国人民代表大会各专门委员会", [.committee])]

@[legal_model, legal_organization_use] def sponsorRefs : OrganizationReferences sponsorsMapping :=
  ⟨fun
    | .council => some (.organization stateCouncilIdentity.expected)
    | .military => some (.organization centralMilitaryCommissionIdentity.expected)
    | .supervision => some (.organization nationalSupervisionCommissionIdentity.expected)
    | .court => some (.organization supremeCourtIdentity.expected)
    | .procuratorate => some (.organization supremeProcuratorateIdentity.expected)
    | _ => none⟩

/-- 已确认主体时，分别查职权范围和先交专门委员会时报告是否已提出。 -/
@[legal_model] def institutionalMotion :
    LegalModel (Body → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := family.source .amended2022 18 "2" "国务院，中央军事委员会，国家监察委员会，最高人民法院，最高人民检察院，全国人民代表大会各专门委员会，可以向常务委员会提出属于常务委员会职权范围内的议案，由委员长会议决定列入常务委员会会议议程，或者先交有关的专门委员会审议、提出报告，再决定列入常务委员会会议议程。"
     methods := [.literal]
     conclusion := "先交审议时须待专门委员会审议并提出报告，直接决定路径无需先有报告。"
     scopeNote := "依次输出提案条件和进入委员长会议列入决定环节的条件，不预测决定结果。"
     externalFacts := ["主体、职权范围、是否选择先交审议、审议并提出报告是否完成。"] },
   fun body power referred reported =>
     if sponsors.expected.contains body then (power, power.and (referred.not.or reported))
     else (.undetermined, .undetermined)⟩

theorem referral_sequence (b : Body) (r f : FactStatus) :
    (institutionalMotion.expected b .established r f).2 = .established ↔
      b ≠ .department ∧ (r = .negated ∨ f = .established) := by
  cases b <;> cases r <;> cases f <;> decide

/-- 第一项为联名提出条件，第二项为本路径下不列入议程时的报告或说明义务。 -/
@[legal_model] def memberMotion :
    LegalModel (Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := family.source .amended2022 18 "3" "常务委员会组成人员十人以上联名，可以向常务委员会提出属于常务委员会职权范围内的议案，由委员长会议决定是否列入常务委员会会议议程，或者先交有关的专门委员会审议、提出是否列入会议议程的意见，再决定是否列入常务委员会会议议程；不列入常务委员会会议议程的，应当向常务委员会会议报告或者向提案人说明。"
     methods := [.literal]
     conclusion := "十人以上包含十人。符合条件不等于列入议程，决定不列入才触发报告或说明。"
     scopeNote := "不判断专门委员会先行审议或报告、说明是否已履行。"
     externalFacts := ["联名组成人员数、常委会职权范围、委员长会议是否决定不列入议程。"] },
   fun members withinPower rejected =>
     let eligible := if 10 ≤ members then withinPower else FactStatus.negated
     (eligible, eligible.and rejected)⟩

theorem proposal_routes (n : Nat) (rejected : FactStatus) :
    councilMotion.expected .established .established = .established ∧
    memberMotion.expected n .established rejected =
      if n ≤ 9 then (.negated, .negated) else (.established, rejected) := by
  by_cases h : 10 ≤ n
  · have hn : ¬ n ≤ 9 := by omega
    simp [councilMotion, memberMotion, h, hn, FactStatus.established_and]
  · have hn : n ≤ 9 := by omega
    simp [councilMotion, memberMotion, h, hn, FactStatus.and]

theorem rejection_duty (n : Nat) (p r : FactStatus) :
    (memberMotion.expected n p r).2 = .established ↔
      n > 9 ∧ p = .established ∧ r = .established := by
  by_cases h : 10 ≤ n <;> cases p <;> cases r <;> simp [memberMotion, h, FactStatus.and] <;> omega

@[legal_model] def targets : LegalModel (List Body) :=
  ⟨{ source := family.source .amended2022 39 "1" "国务院及国务院各部门和国家监察委员会、最高人民法院、最高人民检察院"
     methods := [.literal]
     conclusion := "本条质询对象包括国务院各部门，不能照搬提案主体名单。"
     scopeNote := "只核本条明列对象。" },
   [.council, .department, .supervision, .court, .procuratorate]⟩

@[legal_model] def targetsMapping : LegalModel.EnumerationMapping targets where
  entries := [("国务院", [.council]), ("国务院各部门", [.department]), ("国家监察委员会", [.supervision]),
    ("最高人民法院", [.court]), ("最高人民检察院", [.procuratorate])]

@[legal_model, legal_organization_use] def targetRefs : OrganizationReferences targetsMapping :=
  ⟨fun
    | .department => some (.organizationType CnLaw.Semantics.Constitution.StateCouncil.councilDepartmentType)
    | .military => none
    | b => sponsorRefs.referent b⟩

@[legal_model] def interpellation :
    LegalModel (Body → Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .amended2022 39 "1" "在常务委员会会议期间，常务委员会组成人员十人以上联名，可以向常务委员会书面提出对国务院及国务院各部门和国家监察委员会、最高人民法院、最高人民检察院的质询案。"
     methods := [.literal]
     conclusion := "对向常委会提出的质询案，同时核对十人以上联名、会议期间和书面形式。"
     scopeNote := "另核对象是否在明列范围内，不判断文书内容或受理结果。" },
   fun target members during written =>
     if targets.expected.contains target then
       if 10 ≤ members then during.and written else .negated
     else .undetermined⟩

theorem interpellation_conditions (n : Nat) (d w : FactStatus) :
    interpellation.expected .department n d w = .established ↔
      n > 9 ∧ d = .established ∧ w = .established := by
  by_cases h : 10 ≤ n <;> cases d <;> cases w <;> simp [interpellation, targets, h, FactStatus.and] <;> omega

theorem distinct_roles (b : Body) :
    (sponsors.expected.contains b = true ∧ targets.expected.contains b = false ↔
      b = .military ∨ b = .committee) ∧
    (targets.expected.contains b = true ∧ sponsors.expected.contains b = false ↔
      b = .department) := by
  cases b <;> decide

/-- 有明文时限的场合。其余轮次或事实不明用 none，不推定禁止发言。 -/
@[legal_model, legal_non_action] inductive Speech where
  | plenary | joint | firstGroup | secondSame
  deriving DecidableEq

@[legal_model] def limits : LegalModel (List (Speech × Nat)) :=
  ⟨{ source := family.source .amended2022 44 "1" "在全体会议和联组会议上的发言，不超过十分钟；在分组会议上，第一次发言不超过十五分钟，第二次对同一问题的发言不超过十分钟。"
     methods := [.literal]
     conclusion := "全体与联组分别适用十分钟，分组须区分首次和同一问题第二次。"
     scopeNote := "数值以分钟计，仅列普通上限。" },
   [(.plenary, 10), (.joint, 10), (.firstGroup, 15), (.secondSame, 10)]⟩

@[legal_model] def limitsMapping : LegalModel.EnumerationMapping limits where
  entries := [("全体会议", [(.plenary, 10)]), ("联组会议", [(.joint, 10)]),
    ("第一次发言不超过十五分钟", [(.firstGroup, 15)]),
    ("第二次对同一问题的发言不超过十分钟", [(.secondSame, 10)])]

/-- 先查普通时限，再单列可否延长。获准延长不说明具体超时秒数已获准。 -/
@[legal_model] def speaking :
    LegalModel (Option Speech → Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := family.source .amended2022 44 "1" "事先提出要求，经会议主持人同意的，可以延长发言时间。"
     supporting := [⟨limits.reading.source, .relatedProvision, "按发言场合查普通时限。"⟩]
     methods := [.literal, .systematic]
     conclusion := "不超过含本数。延长须事先请求且经主持人同意。"
     scopeNote := "限本章适用的发言。无可匹配场合时普通上限未决，仍可单查延长条件。"
     externalFacts := ["场合与轮次、发言秒数、事先请求、主持人同意。"] },
   fun kind seconds prior consent =>
     let cap := kind.bind fun k => limits.expected.lookup k
     (match cap with
      | some minutes => FactStatus.ofBool (decide (seconds ≤ minutes * 60))
      | none => .undetermined, prior.and consent)⟩

theorem speech_cutoffs (s : Nat) (p c : FactStatus) :
    (speaking.expected (some .plenary) s p c).1 = FactStatus.ofBool (decide (s < 601)) ∧
    (speaking.expected (some .joint) s p c).1 = FactStatus.ofBool (decide (s < 601)) ∧
    (speaking.expected (some .firstGroup) s p c).1 = FactStatus.ofBool (decide (s < 901)) ∧
    (speaking.expected (some .secondSame) s p c).1 = FactStatus.ofBool (decide (s < 601)) := by
  have h : (s ≤ 10 * 60) = (s < 601) := propext (by omega)
  have g : (s ≤ 15 * 60) = (s < 901) := propext (by omega)
  suffices ∀ m n : Nat, (s ≤ m * 60) = (s < n) →
      FactStatus.ofBool (decide (s ≤ m * 60)) = FactStatus.ofBool (decide (s < n)) from
    ⟨this 10 601 h, this 10 601 h, this 15 901 g, this 10 601 h⟩
  intro m n e
  simp [e]

theorem extension_conditions (k : Option Speech) (s : Nat) (p c : FactStatus) :
    (speaking.expected k s p c).2 = .established ↔ p = .established ∧ c = .established := by
  change p.and c = .established ↔ _
  cases p <;> cases c <;> decide

theorem unlisted_speech (s : Nat) (p c : FactStatus) :
    (speaking.expected none s p c).1 = .undetermined := by rfl

example : speaking.expected (some .secondSame) 601 .established .established =
    (.negated, .established) := by decide

/-- 已交付表决的议案。给出修正案优先义务和本案表决前该义务是否仍待履行。 -/
@[legal_model] def priority :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := family.source .amended2022 46 "1" "交付表决的议案，有修正案的，先表决修正案。"
     methods := [.literal]
     conclusion := "有修正案即须先表决，尚未先表决时本案不能径行在前。"
     scopeNote := "不规定多项修正案间顺序。无修正案却报告已表决修正案，履行状态未决。"
     externalFacts := ["是否有修正案，是否已先表决修正案。"] },
   fun has voted =>
     (has, if has = .negated ∧ voted = .established then .undetermined else has.and voted.not)⟩

theorem amendment_pending (h v : FactStatus) :
    ((priority.expected h v).2 = .established ↔ h = .established ∧ v = .negated) ∧
    (h = .established → v = .established → (priority.expected h v).2 = .negated) ∧
    (h = .negated → v = .established → (priority.expected h v).2 = .undetermined) := by
  cases h <;> cases v <;> decide

@[legal_model, legal_non_action] inductive Personnel where
  | appointmentOrRemoval | dismissal
  deriving DecidableEq

@[legal_model] def personnelCases : LegalModel (List Personnel) :=
  ⟨{ source := family.source .amended2022 47 "1" "任免案、撤职案逐人表决"
     methods := [.literal]
     conclusion := "两类案件均以逐人为常规。"
     scopeNote := "不据此分配任免或撤职职权。" }, [.appointmentOrRemoval, .dismissal]⟩

@[legal_model] def personnelMapping : LegalModel.EnumerationMapping personnelCases where
  entries := [("任免案", [.appointmentOrRemoval]), ("撤职案", [.dismissal])]

/-- 返回逐人、合并两种方式各自是否可用。 -/
@[legal_model] def ballot :
    LegalModel (Option Personnel → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := family.source .amended2022 47 "1" "任免案、撤职案逐人表决，根据情况也可以合并表决。"
     methods := [.literal]
     conclusion := "根据情况可以合并不排斥逐人。"
     scopeNote := "是否具备合并情形由外部核定，其他事项或类别未明时不作判断。" },
   fun kind circumstances =>
     if kind.any (fun k => personnelCases.expected.contains k) then (.established, circumstances)
     else (.undetermined, .undetermined)⟩

theorem ballot_options (k : Personnel) (c : FactStatus) :
    ballot.expected (some k) c = (.established, c) ∧
    ballot.expected none c = (.undetermined, .undetermined) := by
  cases k <;> exact ⟨rfl, rfl⟩

/-- 表决方式类别。“其他方式”只标示开放范围。 -/
@[legal_model, legal_non_action] inductive Method where
  | anonymousDevice | hands | other
  deriving DecidableEq

@[legal_model] def ordinaryMethods : LegalModel (List Method) :=
  ⟨{ source := family.source .amended2022 48 "1" "常务委员会表决议案，采用无记名按表决器方式。"
     methods := [.literal]
     conclusion := "通常使用无记名表决器。"
     scopeNote := "只核方式，不核个人履行按键义务。" }, [.anonymousDevice]⟩

@[legal_model] def ordinaryMapping : LegalModel.EnumerationMapping ordinaryMethods where
  entries := [("无记名按表决器方式", [.anonymousDevice])]

@[legal_model] def failureMethods : LegalModel (List Method) :=
  ⟨{ source := family.source .amended2022 48 "1" "如表决器系统在使用中发生故障，采用举手方式或者其他方式。"
     methods := [.literal]
     conclusion := "系统使用中故障时转用举手或其他方式。"
     scopeNote := "不认定某一具体其他方式适格。" }, [.hands, .other]⟩

@[legal_model] def failureMapping : LegalModel.EnumerationMapping failureMethods where
  entries := [("举手方式", [.hands]), ("其他方式", [.other])]

@[legal_model] def videoMethods : LegalModel (List Method) :=
  ⟨{ source := family.source .amended2022 48 "2" "常务委员会组成人员通过网络视频方式出席会议的，采用举手方式或者其他方式表决。"
     methods := [.literal]
     conclusion := "视频出席人员另有表决方式规定，无须故障。"
     scopeNote := "仅适用于视频出席的组成人员。" }, [.hands, .other]⟩

@[legal_model] def videoMapping : LegalModel.EnumerationMapping videoMethods where
  entries := [("举手方式", [.hands]), ("其他方式", [.other])]

@[legal_model] def votingMethods :
    LegalModel (FactStatus → FactStatus → Option (List Method)) :=
  ⟨{ source := videoMethods.reading.source
     supporting := [⟨ordinaryMethods.reading.source, .relatedProvision, "通常方式。"⟩,
       ⟨failureMethods.reading.source, .relatedProvision, "故障例外。"⟩]
     methods := [.systematic]
     conclusion := "视频与故障任一确定即可选用例外方式，两者均否定才走通常方式。"
     scopeNote := "已确认出席资格，按每一名组成人员分别判断。"
     externalFacts := ["实际是否视频出席，系统使用中是否发生故障。"] },
   fun video failure =>
     if video = .established then some videoMethods.expected
     else if failure = .established then some failureMethods.expected
     else if video = .negated ∧ failure = .negated then some ordinaryMethods.expected
     else none⟩

theorem method_routes (v f : FactStatus) :
    (votingMethods.expected v f = some [.hands, .other] ↔ v = .established ∨ f = .established) ∧
    (votingMethods.expected v f = some [.anonymousDevice] ↔ v = .negated ∧ f = .negated) ∧
    (votingMethods.expected v f = none ↔
      (v = .undetermined ∧ f ≠ .established) ∨ (f = .undetermined ∧ v ≠ .established)) := by
  cases v <;> cases f <;> decide

/-- 对照修正决定的施行日和逐款定位，防止判断相同而引错条款。 -/
example : Edition.lookup [text2022] "cn_02_012" 20220624 = .outsideRecordedPeriods ∧
    Edition.lookup [text2022] "cn_02_012" 20220625 = .unique text2022 := by decide

example :
    [schedule.reading.source, videoPermission.reading.source, attendance.reading.source,
     notice.reading.source, councilMotion.reading.source, sponsors.reading.source,
     institutionalMotion.reading.source, memberMotion.reading.source, targets.reading.source,
     interpellation.reading.source, limits.reading.source, speaking.reading.source,
     priority.reading.source, personnelCases.reading.source, ballot.reading.source,
     ordinaryMethods.reading.source, failureMethods.reading.source, videoMethods.reading.source,
     votingMethods.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(6, "1"), (7, "2"), (7, "1"), (9, "1"), (18, "1"), (18, "2"), (18, "2"), (18, "3"),
     (39, "1"), (39, "1"), (44, "1"), (44, "1"), (46, "1"), (47, "1"), (47, "1"),
     (48, "1"), (48, "1"), (48, "2"), (48, "2")] := by decide

example : institutionalMotion.expected .department .established .negated .negated =
    (.undetermined, .undetermined) ∧
    interpellation.expected .military 10 .established .established = .undetermined ∧
    councilMotion.expected .undetermined .established = .undetermined := by decide

/-- 核对两份名单的机构身份，避免有名称却失去机关引用。 -/
example :
    sponsors.expected.filterMap sponsorRefs.referent =
      [.organization stateCouncilIdentity.expected, .organization centralMilitaryCommissionIdentity.expected,
       .organization nationalSupervisionCommissionIdentity.expected, .organization supremeCourtIdentity.expected,
       .organization supremeProcuratorateIdentity.expected] ∧
    targets.expected.filterMap targetRefs.referent =
      [.organization stateCouncilIdentity.expected,
       .organizationType CnLaw.Semantics.Constitution.StateCouncil.councilDepartmentType,
       .organization nationalSupervisionCommissionIdentity.expected, .organization supremeCourtIdentity.expected,
       .organization supremeProcuratorateIdentity.expected] := by decide

/-! ## 法条原文规范抽取对照投影（第 6、7、9、18、39、44、46、47、48 条） -/

@[legal_model, legal_non_action] inductive ProceedingsNormClause where
  | art6p1Schedule | art6p2Date | art6p3Convene
  | art7p1Quorum | art7p2Video
  | art9p1Notice
  | art18p1Council | art18p2Institutions | art18p3Members
  | art39p1Interpellation
  | art44p1Limits | art44p1Extend | art44p2Record | art44p2BriefingFormat
  | art46p1AmendmentFirst
  | art47p1PersonnelBallot
  | art48p1Device | art48p1Press | art48p1Fallback | art48p2VideoVote
  deriving DecidableEq, Repr

@[legal_model] def art6p1ScheduleScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 6 "1" "全国人民代表大会常务委员会会议一般每两个月举行一次，必要时可以加开会议；有特殊需要的时候，可以临时召集会议。")
    "常委会会议一般每两个月举行一次，必要时可加开，特殊需要可临时召集。" "限第6条第1款。" [.art6p1Schedule]
@[legal_model] def art6p1ScheduleMapping :=
  art6p1ScheduleScope.mapSingleExplicit "全国人民代表大会常务委员会会议一般每两个月举行一次，必要时可以加开会议；有特殊需要的时候，可以临时召集会议。" [.art6p1Schedule]
@[norm_projection] def art6p1ScheduleProjection :=
  art6p1ScheduleMapping.statement .procedure "全国人民代表大会常务委员会"
    (decode := art6p1ScheduleMapping.decodeExact "会议一般每两个月举行一次，必要时可以加开会议；有特殊需要的时候，可以临时召集会议" "全国人民代表大会常务委员会会议一般每两个月举行一次，必要时可以加开会议；有特殊需要的时候，可以临时召集会议。") (proceduralTiming := some "一般每两个月")

@[legal_model] def art6p2DateScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 6 "2" "常务委员会会议召开的日期由委员长会议决定。")
    "常委会会议召开日期由委员长会议决定。" "限第6条第2款。" [.art6p2Date]
@[legal_model] def art6p2DateMapping :=
  art6p2DateScope.mapSingleExplicit "常务委员会会议召开的日期由委员长会议决定。" [.art6p2Date]
@[norm_projection] def art6p2DateProjection :=
  art6p2DateMapping.statement .authority "委员长会议"
    (decode := art6p2DateMapping.decodeExact "决定常务委员会会议召开的日期" "常务委员会会议召开的日期由委员长会议决定。")

@[legal_model] def art6p3ConveneScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 6 "3" "常务委员会会议由委员长召集并主持。委员长可以委托副委员长主持会议。")
    "常委会会议由委员长召集并主持，可委托副委员长主持。" "限第6条第3款。" [.art6p3Convene]
@[legal_model] def art6p3ConveneMapping :=
  art6p3ConveneScope.mapSingleExplicit "常务委员会会议由委员长召集并主持。委员长可以委托副委员长主持会议。" [.art6p3Convene]
@[norm_projection] def art6p3ConveneProjection :=
  art6p3ConveneMapping.statement .procedure "委员长"
    (decode := art6p3ConveneMapping.decodeExact "召集并主持常务委员会会议；可以委托副委员长主持会议"
      "常务委员会会议由委员长召集并主持。委员长可以委托副委员长主持会议。")

@[legal_model] def art7p1QuorumScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 7 "1" "常务委员会会议有常务委员会全体组成人员的过半数出席，始得举行。")
    "常委会会议须全体组成人员过半数出席始得举行。" "限第7条第1款。" [.art7p1Quorum]
@[legal_model] def art7p1QuorumMapping :=
  art7p1QuorumScope.mapSingleExplicit "常务委员会会议有常务委员会全体组成人员的过半数出席，始得举行。" [.art7p1Quorum]
@[norm_projection] def art7p1QuorumProjection :=
  art7p1QuorumMapping.statement .procedure "常务委员会会议"
    (decode := art7p1QuorumMapping.decodeExact "有全体组成人员过半数出席始得举行"
      "常务委员会会议有常务委员会全体组成人员的过半数出席，始得举行。")
    (prerequisites := ["全体组成人员过半数出席"]) (quantityConstraint := some "过半数")

@[legal_model] def art7p2VideoScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 7 "2" "遇有特殊情况，经委员长会议决定，常务委员会组成人员可以通过网络视频方式出席会议。")
    "特殊情况经委员长会议决定可视频出席。" "限第7条第2款。" [.art7p2Video]
@[legal_model] def art7p2VideoMapping :=
  art7p2VideoScope.mapSingleExplicit "遇有特殊情况，经委员长会议决定，常务委员会组成人员可以通过网络视频方式出席会议。" [.art7p2Video]
@[norm_projection] def art7p2VideoProjection :=
  art7p2VideoMapping.statement .permission "常务委员会组成人员"
    (decode := art7p2VideoMapping.decodeExact "可以通过网络视频方式出席会议" "遇有特殊情况，经委员长会议决定，常务委员会组成人员可以通过网络视频方式出席会议。")
    (prerequisites := ["遇有特殊情况", "经委员长会议决定"])

@[legal_model] def art9p1NoticeScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 9 "1" "常务委员会举行会议，应当在会议举行七日以前，将开会日期、建议会议讨论的主要事项，通知常务委员会组成人员和列席会议的人员；临时召集的会议，可以临时通知。")
    "举行会议应于七日以前通知，临时召集的可以临时通知。" "限第9条第1款。" [.art9p1Notice]
@[legal_model] def art9p1NoticeMapping :=
  art9p1NoticeScope.mapSingleExplicit "常务委员会举行会议，应当在会议举行七日以前，将开会日期、建议会议讨论的主要事项，通知常务委员会组成人员和列席会议的人员；临时召集的会议，可以临时通知。"
  [.art9p1Notice]
@[norm_projection] def art9p1NoticeProjection :=
  art9p1NoticeMapping.statement .procedure "常务委员会"
    (decode := art9p1NoticeMapping.decodeExact "在会议举行七日以前，将开会日期、建议会议讨论的主要事项，通知常务委员会组成人员和列席会议的人员；临时召集的会议，可以临时通知" "常务委员会举行会议，应当在会议举行七日以前，将开会日期、建议会议讨论的主要事项，通知常务委员会组成人员和列席会议的人员；临时召集的会议，可以临时通知。")
    (exceptions := ["临时召集的会议，可以临时通知"])
    (proceduralTiming := some "会议举行七日以前") (quantityConstraint := some "七日")

@[legal_model] def art18p1CouncilScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 18 "1" "委员长会议可以向常务委员会提出属于常务委员会职权范围内的议案，由常务委员会会议审议。")
    "委员长会议可向常委会提出职权范围内议案并由常委会审议。" "限第18条第1款。" [.art18p1Council]
@[legal_model] def art18p1CouncilMapping :=
  art18p1CouncilScope.mapSingleExplicit "委员长会议可以向常务委员会提出属于常务委员会职权范围内的议案，由常务委员会会议审议。" [.art18p1Council]
@[norm_projection] def art18p1CouncilProjection :=
  art18p1CouncilMapping.statement .authority "委员长会议"
    (decode := art18p1CouncilMapping.decodeExact "向常务委员会提出属于常务委员会职权范围内的议案，由常务委员会会议审议" "委员长会议可以向常务委员会提出属于常务委员会职权范围内的议案，由常务委员会会议审议。") (prerequisites := ["属于常务委员会职权范围内"])

@[legal_model] def art18p2InstitutionsScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 18 "2" "国务院，中央军事委员会，国家监察委员会，最高人民法院，最高人民检察院，全国人民代表大会各专门委员会，可以向常务委员会提出属于常务委员会职权范围内的议案，由委员长会议决定列入常务委员会会议议程，或者先交有关的专门委员会审议、提出报告，再决定列入常务委员会会议议程。")
    "法定国家机关与专门委员会可向常委会提出职权范围内议案。" "限第18条第2款。" [.art18p2Institutions]
@[legal_model] def art18p2InstitutionsMapping :=
  art18p2InstitutionsScope.mapSingleExplicit "国务院，中央军事委员会，国家监察委员会，最高人民法院，最高人民检察院，全国人民代表大会各专门委员会，可以向常务委员会提出属于常务委员会职权范围内的议案，由委员长会议决定列入常务委员会会议议程，或者先交有关的专门委员会审议、提出报告，再决定列入常务委员会会议议程。"
  [.art18p2Institutions]
@[norm_projection] def art18p2InstitutionsProjection :=
  art18p2InstitutionsMapping.statement .authority
    "国务院，中央军事委员会，国家监察委员会，最高人民法院，最高人民检察院，全国人民代表大会各专门委员会"
    (decode := art18p2InstitutionsMapping.decodeExact
      "向常务委员会提出属于常务委员会职权范围内的议案，由委员长会议决定列入议程或先交专门委员会审议"
      "国务院，中央军事委员会，国家监察委员会，最高人民法院，最高人民检察院，全国人民代表大会各专门委员会，可以向常务委员会提出属于常务委员会职权范围内的议案，由委员长会议决定列入常务委员会会议议程，或者先交有关的专门委员会审议、提出报告，再决定列入常务委员会会议议程。")
    (prerequisites := ["属于常务委员会职权范围内"])

@[legal_model] def art18p3MembersScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 18 "3" "常务委员会组成人员十人以上联名，可以向常务委员会提出属于常务委员会职权范围内的议案，由委员长会议决定是否列入常务委员会会议议程，或者先交有关的专门委员会审议、提出是否列入会议议程的意见，再决定是否列入常务委员会会议议程；不列入常务委员会会议议程的，应当向常务委员会会议报告或者向提案人说明。")
    "常委会组成人员十人以上联名可提出职权范围内议案，不列入的须报告或说明。" "限第18条第3款。" [.art18p3Members]
@[legal_model] def art18p3MembersMapping :=
  art18p3MembersScope.mapSingleExplicit "常务委员会组成人员十人以上联名，可以向常务委员会提出属于常务委员会职权范围内的议案，由委员长会议决定是否列入常务委员会会议议程，或者先交有关的专门委员会审议、提出是否列入会议议程的意见，再决定是否列入常务委员会会议议程；不列入常务委员会会议议程的，应当向常务委员会会议报告或者向提案人说明。"
  [.art18p3Members]
@[norm_projection] def art18p3MembersProjection :=
  art18p3MembersMapping.statement .authority "常务委员会组成人员十人以上联名"
    (decode := art18p3MembersMapping.decodeExact
      "向常务委员会提出属于常务委员会职权范围内的议案，由委员长会议决定是否列入议程；不列入的应当报告或说明"
      "常务委员会组成人员十人以上联名，可以向常务委员会提出属于常务委员会职权范围内的议案，由委员长会议决定是否列入常务委员会会议议程，或者先交有关的专门委员会审议、提出是否列入会议议程的意见，再决定是否列入常务委员会会议议程；不列入常务委员会会议议程的，应当向常务委员会会议报告或者向提案人说明。")
    (prerequisites := ["十人以上联名", "属于常务委员会职权范围内"])
    (quantityConstraint := some "十人以上")

@[legal_model] def art39p1InterpellationScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 39 "1" "在常务委员会会议期间，常务委员会组成人员十人以上联名，可以向常务委员会书面提出对国务院及国务院各部门和国家监察委员会、最高人民法院、最高人民检察院的质询案。")
    "会议期间常委会组成人员十人以上联名可书面提出质询案。" "限第39条第1款。" [.art39p1Interpellation]
@[legal_model] def art39p1InterpellationMapping :=
  art39p1InterpellationScope.mapSingleExplicit "在常务委员会会议期间，常务委员会组成人员十人以上联名，可以向常务委员会书面提出对国务院及国务院各部门和国家监察委员会、最高人民法院、最高人民检察院的质询案。"
  [.art39p1Interpellation]
@[norm_projection] def art39p1InterpellationProjection :=
  art39p1InterpellationMapping.statement .permission "常务委员会组成人员十人以上联名"
    (decode := art39p1InterpellationMapping.decodeExact "向常务委员会书面提出对国务院及国务院各部门和国家监察委员会、最高人民法院、最高人民检察院的质询案" "在常务委员会会议期间，常务委员会组成人员十人以上联名，可以向常务委员会书面提出对国务院及国务院各部门和国家监察委员会、最高人民法院、最高人民检察院的质询案。")
    (prerequisites := ["在常务委员会会议期间"]) (quantityConstraint := some "十人以上")

@[legal_model] def art44p1LimitsScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 44 "1" "在全体会议和联组会议上的发言，不超过十分钟；在分组会议上，第一次发言不超过十五分钟，第二次对同一问题的发言不超过十分钟。")
    "明确全体、联组及分组会议常规发言时长上限。" "限第44条第1款首句。" [.art44p1Limits]
@[legal_model] def art44p1LimitsMapping :=
  art44p1LimitsScope.mapSingleExplicit "在全体会议和联组会议上的发言，不超过十分钟；在分组会议上，第一次发言不超过十五分钟，第二次对同一问题的发言不超过十分钟。" [.art44p1Limits]
@[norm_projection] def art44p1LimitsProjection :=
  art44p1LimitsMapping.statement .procedure "常务委员会组成人员"
    (decode := art44p1LimitsMapping.decodeExact
      "在全体会议和联组会议上的发言不超过十分钟；在分组会议上，第一次发言不超过十五分钟，第二次对同一问题的发言不超过十分钟"
      "在全体会议和联组会议上的发言，不超过十分钟；在分组会议上，第一次发言不超过十五分钟，第二次对同一问题的发言不超过十分钟。")
    (quantityConstraint := some "十分钟；十五分钟；十分钟")

@[legal_model] def art44p1ExtendScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 44 "1" "事先提出要求，经会议主持人同意的，可以延长发言时间。")
    "事先请求并经会议主持人同意可延长发言时间。" "限第44条第1款末句。" [.art44p1Extend]
@[legal_model] def art44p1ExtendMapping :=
  art44p1ExtendScope.mapSingleExplicit "事先提出要求，经会议主持人同意的，可以延长发言时间。" [.art44p1Extend]
@[norm_projection] def art44p1ExtendProjection :=
  art44p1ExtendMapping.statement .permission "常务委员会组成人员"
    (decode := art44p1ExtendMapping.decodeExact "延长发言时间" "事先提出要求，经会议主持人同意的，可以延长发言时间。")
    (prerequisites := ["事先提出要求，经会议主持人同意"])

@[legal_model] def art44p2RecordScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 44 "2" "在常务委员会会议上的发言，由常务委员会办事机构工作人员记录，经发言人核对签字后，编印会议简报和存档。")
    "常委会办事机构工作人员记录发言并经核对签字后编印简报和存档。" "限第44条第2款首句。" [.art44p2Record]
@[legal_model] def art44p2RecordMapping :=
  art44p2RecordScope.mapSingleExplicit "在常务委员会会议上的发言，由常务委员会办事机构工作人员记录，经发言人核对签字后，编印会议简报和存档。" [.art44p2Record]
@[norm_projection] def art44p2RecordProjection :=
  art44p2RecordMapping.statement .procedure "常务委员会办事机构工作人员"
    (decode := art44p2RecordMapping.decodeExact "记录发言，经发言人核对签字后，编印会议简报和存档"
      "在常务委员会会议上的发言，由常务委员会办事机构工作人员记录，经发言人核对签字后，编印会议简报和存档。")
    (prerequisites := ["在常务委员会会议上的发言"])

@[legal_model] def art44p2BriefingFormatScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 44 "2" "会议简报可以为纸质版，也可以为电子版。")
    "会议简报形式可为纸质版或电子版。" "限第44条第2款末句。" [.art44p2BriefingFormat]
@[legal_model] def art44p2BriefingFormatMapping :=
  art44p2BriefingFormatScope.mapSingleExplicit "会议简报可以为纸质版，也可以为电子版。" [.art44p2BriefingFormat]
@[norm_projection] def art44p2BriefingFormatProjection :=
  art44p2BriefingFormatMapping.statement .other "会议简报"
    (decode := art44p2BriefingFormatMapping.decodeExact "可以为纸质版，也可以为电子版" "会议简报可以为纸质版，也可以为电子版。")

@[legal_model] def art46p1AmendmentFirstScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 46 "1" "交付表决的议案，有修正案的，先表决修正案。")
    "交付表决的议案有修正案时先表决修正案。" "限第46条第1款。" [.art46p1AmendmentFirst]
@[legal_model] def art46p1AmendmentFirstMapping :=
  art46p1AmendmentFirstScope.mapSingleExplicit "交付表决的议案，有修正案的，先表决修正案。" [.art46p1AmendmentFirst]
@[norm_projection] def art46p1AmendmentFirstProjection :=
  art46p1AmendmentFirstMapping.statement .procedure "常务委员会"
    (decode := art46p1AmendmentFirstMapping.decodeExact "先表决修正案" "交付表决的议案，有修正案的，先表决修正案。") (prerequisites := ["交付表决的议案有修正案"])

@[legal_model] def art47p1PersonnelBallotScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 47 "1" "任免案、撤职案逐人表决，根据情况也可以合并表决。")
    "任免案、撤职案逐人表决，根据情况也可合并表决。" "限第47条第1款。" [.art47p1PersonnelBallot]
@[legal_model] def art47p1PersonnelBallotMapping :=
  art47p1PersonnelBallotScope.mapSingleExplicit "任免案、撤职案逐人表决，根据情况也可以合并表决。" [.art47p1PersonnelBallot]
@[norm_projection] def art47p1PersonnelBallotProjection :=
  art47p1PersonnelBallotMapping.statement .procedure "常务委员会"
    (decode := art47p1PersonnelBallotMapping.decodeExact "任免案、撤职案逐人表决，根据情况也可以合并表决" "任免案、撤职案逐人表决，根据情况也可以合并表决。")

@[legal_model] def art48p1DeviceScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 48 "1" "常务委员会表决议案，采用无记名按表决器方式。")
    "常委会表决议案采用无记名按表决器方式。" "限第48条第1款首句。" [.art48p1Device]
@[legal_model] def art48p1DeviceMapping :=
  art48p1DeviceScope.mapSingleExplicit "常务委员会表决议案，采用无记名按表决器方式。" [.art48p1Device]
@[norm_projection] def art48p1DeviceProjection :=
  art48p1DeviceMapping.statement .procedure "常务委员会"
    (decode := art48p1DeviceMapping.decodeExact "采用无记名按表决器方式表决议案" "常务委员会表决议案，采用无记名按表决器方式。")

@[legal_model] def art48p1PressScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 48 "1" "常务委员会组成人员应当按表决器。")
    "常委会组成人员应当按表决器。" "限第48条第1款次句。" [.art48p1Press]
@[legal_model] def art48p1PressMapping :=
  art48p1PressScope.mapSingleExplicit "常务委员会组成人员应当按表决器。" [.art48p1Press]
@[norm_projection] def art48p1PressProjection :=
  art48p1PressMapping.statement .duty "常务委员会组成人员"
    (decode := art48p1PressMapping.decodeExact "按表决器" "常务委员会组成人员应当按表决器。")

@[legal_model] def art48p1FallbackScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 48 "1" "如表决器系统在使用中发生故障，采用举手方式或者其他方式。")
    "表决器系统故障时改用举手或其他方式表决。" "限第48条第1款末句。" [.art48p1Fallback]
@[legal_model] def art48p1FallbackMapping :=
  art48p1FallbackScope.mapSingleExplicit "如表决器系统在使用中发生故障，采用举手方式或者其他方式。" [.art48p1Fallback]
@[norm_projection] def art48p1FallbackProjection :=
  art48p1FallbackMapping.statement .procedure "常务委员会"
    (decode := art48p1FallbackMapping.decodeExact "采用举手方式或者其他方式表决" "如表决器系统在使用中发生故障，采用举手方式或者其他方式。")
    (prerequisites := ["表决器系统在使用中发生故障"])

@[legal_model] def art48p2VideoVoteScope : LegalModel (List ProceedingsNormClause) :=
  LegalModel.literal (family.source .amended2022 48 "2" "常务委员会组成人员通过网络视频方式出席会议的，采用举手方式或者其他方式表决。")
    "视频出席组成人员采用举手或其他方式表决。" "限第48条第2款。" [.art48p2VideoVote]
@[legal_model] def art48p2VideoVoteMapping :=
  art48p2VideoVoteScope.mapSingleExplicit "常务委员会组成人员通过网络视频方式出席会议的，采用举手方式或者其他方式表决。" [.art48p2VideoVote]
@[norm_projection] def art48p2VideoVoteProjection :=
  art48p2VideoVoteMapping.statement .procedure "常务委员会组成人员"
    (decode := art48p2VideoVoteMapping.decodeExact "采用举手方式或者其他方式表决" "常务委员会组成人员通过网络视频方式出席会议的，采用举手方式或者其他方式表决。")
    (prerequisites := ["通过网络视频方式出席会议"])

end CnLaw.Semantics.NpcscRules
