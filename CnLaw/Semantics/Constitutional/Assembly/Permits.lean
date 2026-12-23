import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Procedural.StatutoryPeriods.DayCount

/-!
# 《中华人民共和国集会游行示威法》申请、许可与举行限制
2009-08-27 修正施行。https://www.gjxfj.gov.cn/2009-08/27/c_139952810.htm
第7—11、13、14、23、24条。联读实施条例（2011-01-08 修订）
https://xzfg.moj.gov.cn/front/law/detail?LawID=345

逐项核对同一次程序。日序从任意共同原点计，须已核定计日单位与同日顺序。
二值读法参数只用来并列检验假说，事实缺证用三值。各项均不作综合许可判断。
-/

namespace CnLaw.Semantics.Assembly.Permits
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.StatutoryPeriods

/-! ## 申请义务与两个例外 -/

@[legal_model, legal_non_action] inductive Host where
  | organ | party | group | enterpriseOrInstitution
  deriving DecidableEq, Repr

@[legal_model] def hosts : LegalModel (List Host) :=
  ⟨{ source := .inEdition ⟨"cn_02_015", "2009-08-27"⟩ 7 "2.2" "国家机关、政党、社会团体、企业事业组织"
     methods := [.literal]
     conclusion := "第二项按举办者分类，企业事业组织合为一类。"
     scopeNote := "不由组织名称推定举办依据。" },
   [.organ, .party, .group, .enterpriseOrInstitution]⟩

@[legal_model] def hostTerms : LegalModel.EnumerationMapping hosts :=
  { entries := [("国家机关", [.organ]), ("政党", [.party]), ("社会团体", [.group]),
                ("企业事业组织", [.enterpriseOrInstitution])] }

@[legal_model, legal_organization_use] def hostRefs : OrganizationReferences hostTerms :=
  ⟨fun
    | .group => some (.organizationType Constitution.IndependentPowers.socialGroupType)
    | _ => none⟩

@[legal_model, legal_non_action] inductive Occasion where
  | celebration | commemoration | otherQualifying
  deriving DecidableEq, Repr

@[legal_model] def occasions : LegalModel (List Occasion) :=
  ⟨{ source := hosts.reading.source.atPosition 7 "2.1" "庆祝、纪念等活动"
     methods := [.literal]
     conclusion := "庆祝与纪念以外是否属于等活动，留待具体核定。"
     scopeNote := "不能从国家联系单独推出活动性质。" },
   [.celebration, .commemoration, .otherQualifying]⟩

@[legal_model] def occasionTerms : LegalModel.EnumerationMapping occasions :=
  { entries := [("庆祝", [.celebration]), ("纪念", [.commemoration]), ("等活动", [.otherQualifying])] }

/-- 分别核实两种国家联系、庆祝纪念等活动的性质、举办者归类以及集会和举办依据。
归类函数回答该举办者是否属于指定类别，未查明时不得一律填否。 -/
@[legal_model] structure Event where
  stateHeld : FactStatus
  stateDecision : FactStatus
  qualifyingOccasion : Occasion → FactStatus
  host : Host → FactStatus
  assembly : FactStatus
  lawfulBasis : FactStatus

@[legal_model] def applicationRequired : LegalModel (Event → FactStatus) :=
  ⟨{ source := hosts.reading.source.atPosition 7 "1" "举行集会、游行、示威，必须依照本法规定向主管机关提出申请并获得许可。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨hosts.reading.source.atPosition 7 "2" "下列活动不需申请", .relatedProvision, "两项共同效果。"⟩,
       ⟨hosts.reading.source.atPosition 7 "2.1" "国家举行或者根据国家决定举行的庆祝、纪念等活动；",
        .relatedProvision, "第一项含等字，活动性质另核。"⟩,
       ⟨hosts.reading.source.atPosition 7 "2.2" "国家机关、政党、社会团体、企业事业组织依照法律、组织章程举行的集会。",
        .relatedProvision, "第二项限集会。"⟩]
     conclusion := "任一免申请事由成立即排除一般申请要求。"
     scopeNote := "限已属本法范围的活动。法律、组织章程的适用和遵循整体核定。" },
   fun e =>
     let occasion := (occasions.expected.map e.qualifyingOccasion).foldr FactStatus.or .negated
     let first := (e.stateHeld.or e.stateDecision).and occasion
     let listed := (hosts.expected.map e.host).foldr FactStatus.or .negated
     (first.or (listed.and (e.assembly.and e.lawfulBasis))).not⟩

theorem state_exception (e : Event) :
    applicationRequired.expected { e with stateDecision := .established, qualifyingOccasion := fun k => .ofBool (decide (k = .commemoration)) } = .negated := by
  cases e with
  | mk h _ _ _ _ _ => cases h <;> rfl

theorem assembly_only (a : FactStatus) :
    applicationRequired.expected ⟨.negated, .negated, fun _ => .undetermined,
      fun h => .ofBool (decide (h = .group)), a, .established⟩ = a.not := by
  cases a <;> decide

/-! ## 通常程序、协商推迟与临时报告 -/

/-- 前推日是否计入。true 允许在前推的当日完成，false 要求更早。 -/
@[legal_model] def filing : LegalModel (Bool → Nat → Nat → FactStatus → FactStatus) :=
  ⟨{ source := hosts.reading.source.atPosition 8 "2"
       "依照本法规定需要申请的集会、游行、示威，其负责人必须在举行日期的五日前向主管机关递交书面申请。"
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "moj-345" "中华人民共和国集会游行示威法实施条例", "2011-01-08", 9, "1"⟩,
       "举行集会、游行、示威，必须由其负责人向本条例第七条规定的主管公安机关亲自递交书面申请；不是由负责人亲自递交书面申请的，主管公安机关不予受理。"⟩,
       .companionNorm, "本人亲递。"⟩]
     conclusion := "在需申请的通常程序中并查书面亲递和提前量。"
     scopeNote := "只核向主管机关递交的形式与时间，不判材料内容或许可。"
     externalFacts := ["举行日、递交日、是否由负责人亲自书面递交。"] },
   fun inclusive day filed personal =>
     personal.and (.ofBool (decide (filed + 5 + (if inclusive then 0 else 1) ≤ day)))⟩

@[legal_auxiliary "三值合取中布尔证据的确证条件"]
private theorem confirmed (p : FactStatus) (b : Bool) :
    p.and (.ofBool b) = .established ↔ p = .established ∧ b = true := by
  cases p <;> cases b <;> decide

theorem filing_cutoff (i : Bool) (d f : Nat) (p : FactStatus) :
    filing.expected i d f p = .established ↔
      p = .established ∧ (f + 5 < d ∨ (i = true ∧ f + 5 = d)) := by
  cases i <;> simp [filing, confirmed] <;> omega

/-- 首参为是否随推迟重算通知期。输入原日、具体问题、收件及实际行使推迟权。输出权限与所用基准日。
无权却声称依此推迟时不生成新日期。 -/
@[legal_model] def postponement :
    LegalModel (Bool → Nat → FactStatus → FactStatus → FactStatus → FactStatus × Option Nat) :=
  ⟨{ source := hosts.reading.source.atPosition 10 "1"
       "申请举行集会、游行、示威要求解决具体问题的，主管机关接到申请书后，可以通知有关机关或者单位同集会、游行、示威的负责人协商解决问题，并可以将申请举行的时间推迟五日。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨hosts.reading.source.atPosition 9 "1" "应当在申请举行日期的二日前，将许可或者不许可的决定书面通知其负责人。",
        .relatedProvision, "申请举行日期可指原日，也可能随合法推迟而变。"⟩,
       ⟨⟨⟨.pending "moj-345" "中华人民共和国集会游行示威法实施条例", "2011-01-08", 11, "1"⟩,
         "主管公安机关应当依照本条例第十条规定的程序及时作出许可或者不许可的决定。"⟩,
         .companionNorm, "协商未果或未及时协商且坚持举行时指回决定程序，未写明改期基准。"⟩]
     conclusion := "收件和具体问题共同开启协商通知、推迟权限。推迟五日后并列检验通知期随之移动或维持原基准。"
     scopeNote := "不从协商推定已经推迟。条例第11条协商程序的履行另查。" },
   fun recalculate day issue received exercised =>
     let power := issue.and received
     (power, match exercised with
       | .negated => some day
       | .established => if power = .established then
           some (if recalculate then day + 5 else day)
         else none
       | .undetermined => none)⟩

example (b : Bool) (d : Nat) :
    postponement.expected b d .established .established .negated = (.established, some d) := by rfl

theorem shift_requires_power (recalculate : Bool) (d : Nat) (a b x : FactStatus) :
    (postponement.expected recalculate d a b x).2 = none ↔
      x = .undetermined ∨ (x = .established ∧ (a ≠ .established ∨ b ≠ .established)) := by
  cases a <;> cases b <;> cases x <;> simp [postponement, FactStatus.and]

/-- 已收件、申请仍在审查且无约定送达争议。在观察日结束时检查是否已经逾期且
一直未有效通知。基准日不明则未决。与已经作出但尚未送达的内部决定区分。 -/
@[legal_model] def silence : LegalModel (Bool → Option Nat → Nat → FactStatus → FactStatus) :=
  ⟨{ source := hosts.reading.source.atPosition 9 "1"
       "主管机关接到集会、游行、示威申请书后，应当在申请举行日期的二日前，将许可或者不许可的决定书面通知其负责人。不许可的，应当说明理由。逾期不通知的，视为许可。"
     methods := [.literal, .systematic]
     supporting := [⟨postponement.reading.source, .relatedProvision, "推迟后可分别代入原日与改期日。"⟩]
     conclusion := "以末日届满仍未书面通知为触发点，计入前推日时核至该日结束，否则核至其前日结束。"
     scopeNote := "仅核持续沉默的拟制，已迟延送达后的效力、拒收留置等有效送达事实另查。" },
   fun inclusive anchor close unserved => match anchor with
     | none => .undetermined
     | some d => unserved.and (.ofBool (decide (d ≤ close + (if inclusive then 2 else 3))))⟩

theorem notice_cutoff (i : Bool) (d t : Nat) (u : FactStatus) :
    silence.expected i (some d) t u = .established ↔
      u = .established ∧ (d ≤ t + 2 ∨ (i = false ∧ d = t + 3)) := by
  cases i <;> simp [silence, confirmed] <;> omega

theorem unknown_anchor (i : Bool) (t : Nat) (u : FactStatus) :
    silence.expected i none t u = .undetermined := by rfl

/-- 同一次合法推迟，沿用原日或重算，在原举行日结束时产生不同结论。 -/
theorem shifted_notice_split (i : Bool) (d : Nat) :
    (postponement.expected true d .established .established .established).2 = some (d + 5) ∧
    silence.expected i (postponement.expected false d .established .established .established).2
      d .established = .established ∧
    silence.expected i (postponement.expected true d .established .established .established).2
      d .established = .negated := by
  cases i <;> simp [silence, postponement, FactStatus.and, FactStatus.ofBool]

/-- 同一已收件的通常申请，核对实际书面送达时间，并单独检查拒绝是否附理由。 -/
@[legal_model] def service :
    LegalModel (Bool → Nat → Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := silence.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "moj-345" "中华人民共和国集会游行示威法实施条例", "2011-01-08", 10, "2"⟩,
       "决定书应当在申请举行集会、游行、示威日的2日前送达其负责人，由负责人在送达通知书上签字。"⟩,
       .companionNorm, "决定书送达负责人。"⟩]
     conclusion := "分别检查前推二日的送达时间和不许可时的理由义务是否满足。"
     scopeNote := "送达日已核定，拒收留置等由外部查证。未附理由不直接等于未通知。" },
   fun inclusive day served refusal reason =>
     (.ofBool (decide (served + (if inclusive then 2 else 3) ≤ day)), refusal.not.or reason)⟩

theorem service_cutoff (i : Bool) (d t : Nat) (reason : FactStatus) :
    (service.expected i d t .established reason).2 = reason ∧
    ((service.expected i d t .established reason).1 = .established ↔
      t + 2 < d ∨ (i = true ∧ t + 2 = d)) := by
  have ok (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  cases i <;> cases reason <;> simp [service, FactStatus.not, FactStatus.or, ok] <;> omega

/-- 条例第10条第3款。输入分别为已满足的两组失约要件，输出依次为视为撤销、
视为许可。若两组材料相冲突，不擅定优先。 -/
@[legal_model] def appointment : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "moj-345" "中华人民共和国集会游行示威法实施条例", "2011-01-08", 10, "3"⟩,
       "事前约定送达的具体时间、地点，集会、游行、示威的负责人不在约定的时间、地点等候而无法送达的，视为自行撤销申请；主管公安机关未按约定的时间、地点送达的，视为许可。"⟩
     methods := [.systematic]
     supporting := [⟨silence.reading.source, .relatedProvision, "区分一般逾期和约定送达。"⟩]
     conclusion := "先分辨不能送达的原因，两项均获肯定时保留冲突。"
     scopeNote := "限已事先约定具体时间和地点，不将负责人缺席造成的未送达自动归责于公安机关。" },
   fun absent failed =>
     if absent = .established ∧ failed = .established then (.undetermined, .undetermined)
     else (absent.and failed.not, failed.and absent.not)⟩

example : appointment.expected .established .negated = (.established, .negated) ∧
    appointment.expected .negated .established = (.negated, .established) ∧
    appointment.expected .established .established = (.undetermined, .undetermined) := by decide

/-- 限确因突发事件临时要求举行。前两项输出分别是即时报告义务、即时审查决定义务
是否触发，末项只问能否因收报后未立即决定而拟制许可。 -/
@[legal_model] def urgent :
    LegalModel (Bool → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := hosts.reading.source.atPosition 9 "2"
       "确因突然发生的事件临时要求举行集会、游行、示威的，必须立即报告主管机关；主管机关接到报告后，应当立即审查决定许可或者不许可。"
     methods := [.literal, .systematic]
     supporting := [⟨silence.reading.source, .relatedProvision, "仅第一款明写逾期效果。"⟩]
     conclusion := "按款分读时后果未决。假设将第一款效果延伸至收报后持续沉默，则另算。"
     scopeNote := "延伸仅为检验假说，不设分钟阈值。"
     externalFacts := ["突发事件与临时要求的因果条件、收报、已过即时决定时点且仍无决定通知。"] },
   fun extend emergency received missed =>
     let duty := emergency.and received
     if received = .negated ∧ missed = .established then
       (emergency, .undetermined, .undetermined)
     else (emergency, duty, if extend then duty.and missed else .undetermined)⟩

theorem urgent_split (m : FactStatus) :
    urgent.expected false .established .established m = (.established, .established, .undetermined) ∧
    urgent.expected true .established .established m = (.established, .established, m) := by
  cases m <;> decide

example : urgent.expected true .established .negated .established =
    (.established, .undetermined, .undetermined) ∧
    urgent.expected true .established .negated .negated =
      (.established, .negated, .negated) := by decide

/-! ## 变更权限和通知 -/

@[legal_model, legal_non_action] inductive Detail where
  | time | place | route
  deriving DecidableEq, Repr

@[legal_model] def details : LegalModel (List Detail) :=
  ⟨{ source := hosts.reading.source.atPosition 11 "1" "时间、地点、路线"
     methods := [.literal]
     conclusion := "按每一可变更事项核查。"
     scopeNote := "申请与变更对象同列，不推及其他内容。" }, [.time, .place, .route]⟩

@[legal_model] def detailTerms : LegalModel.EnumerationMapping details :=
  { entries := [("时间", [.time]), ("地点", [.place]), ("路线", [.route])] }

/-- 仅查第11条。严重影响取主管机关的判断，阶段指决定许可时或之后。
输出变更权和已作变更所需及时通知是否欠缺。 -/
@[legal_model] def variation :
    LegalModel (FactStatus → FactStatus → FactStatus → (Detail → FactStatus) →
      FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := hosts.reading.source.atPosition 11 "1"
       "主管机关认为按照申请的时间、地点、路线举行集会、游行、示威，将对交通秩序和社会秩序造成严重影响的，在决定许可时或者决定许可后，可以变更举行集会、游行、示威的时间、地点、路线，并及时通知其负责人。"
     methods := [.literal]
     conclusion := "按和字合取两种秩序影响，区分有权变更、实际变更和及时通知负责人。"
     scopeNote := "只核本条授权及该授权下的通知。条例第13条具体情形与文书手续另查。" },
   fun traffic social stage changed notified =>
     let power := (traffic.and social).and stage
     let actual := (details.expected.map changed).foldr FactStatus.or .negated
     (power, power.and (actual.and notified.not))⟩

example : variation.expected .established .established .established (fun _ => .negated) .negated =
    (.established, .negated) := by decide

theorem route_notice (t s phase n : FactStatus) :
    (variation.expected t s phase (fun k => .ofBool (decide (k = .route))) n).2 = .established ↔
      t = .established ∧ s = .established ∧ phase = .established ∧ n = .negated := by
  cases t <;> cases s <;> cases phase <;> cases n <;> decide

/-! ## 不许可后的复议 -/

/-- 对不许可不服的负责人向同级政府申请。申、收、决分别计日。
比较读法限知道或应知与收到通知同日。逆序资料不能产生时限结论。 -/
@[legal_model] def review :
    LegalModel (Bool → Nat → Nat → Nat → Nat → FactStatus × FactStatus) :=
  ⟨{ source := hosts.reading.source.atPosition 13 "1"
       "集会、游行、示威的负责人对主管机关不许可的决定不服的，可以自接到决定通知之日起三日内，向同级人民政府申请复议，人民政府应当自接到申请复议书之日起三日内作出决定。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_036", "2024-01-01"⟩ 20 "1"
          "公民、法人或者其他组织认为行政行为侵犯其合法权益的，可以自知道或者应当知道该行政行为之日起六十日内提出行政复议申请；但是法律规定的申请期限超过六十日的除外。",
        .companionNorm, "行政复议法一般申请期。"⟩,
       ⟨.inEdition ⟨"cn_04_036", "2024-01-01"⟩ 62 "1"
          "适用普通程序审理的行政复议案件，行政复议机关应当自受理申请之日起六十日内作出行政复议决定；但是法律规定的行政复议期限少于六十日的除外。",
        .companionNorm, "较短决定期另有保留。"⟩]
     conclusion := "对比申请期三日与一般六十日，两支均按本条自收书起查三日决定期。"
     assumptions := ["触发日为零，末日含本数，无顺延、扣除，使用统一日序。"]
     scopeNote := "未选择优先法，不推定逾期申请必然不受理或撤销原决定等于许可。" },
   fun general notice filed received decided =>
     if notice ≤ filed ∧ filed ≤ received ∧ received ≤ decided then
       (.ofBool (within (if general then 60 else 3) notice filed),
        .ofBool (within 3 received decided))
     else (.undetermined, .undetermined)⟩

theorem review_windows (g : Bool) (n f r d : Nat) :
    review.expected g n f r d = (.established, .established) ↔
      n ≤ f ∧ f ≤ n + (if g then 60 else 3) ∧ f ≤ r ∧ r ≤ d ∧ d ≤ r + 3 := by
  have ok (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp only [review]
  split <;> simp [ok] <;> omega

example (g : Bool) (n f r d : Nat) (h : f < n ∨ r < f ∨ d < r) :
    review.expected g n f r d = (.undetermined, .undetermined) := by
  simp [review, show ¬ (n ≤ f ∧ f ≤ r ∧ r ≤ d) by omega]

theorem application_split (n f : Nat) (lo : n + 3 < f) (hi : f ≤ n + 60) :
    review.expected false n f f f = (.negated, .established) ∧
    review.expected true n f f f = (.established, .established) := by
  simp [review, within, show n ≤ f by omega, hi, show ¬ f ≤ n + 3 by omega, FactStatus.ofBool]

/-- 提前二日收到不许可，当日申请并收件，第三日作决定仍晚于原定日。 -/
theorem after_event (n : Nat) :
    review.expected false n n n (n + 3) = (.established, .established) ∧
    n + 2 < n + 3 := by
  rw [review_windows]
  simp

/-- 负责人已申请。许可通知预设已收到通知；证据相反时三项均未决。
依次输出可撤回、应及时告知、应负责解散。 -/
@[legal_model] def withdrawal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := hosts.reading.source.atPosition 14 "1"
       "集会、游行、示威的负责人在提出申请后接到主管机关通知前，可以撤回申请；接到主管机关许可的通知后，决定不举行集会、游行、示威的，应当及时告知主管机关，参加人已经集合的，应当负责解散。"
     methods := [.literal]
     conclusion := "以收到通知为撤回界点，许可通知后另查放弃和集合。"
     scopeNote := "视为许可本身不充当收到通知，条例第15条手续另核。" },
   fun notice permit cancelled gathered =>
     if notice = .negated ∧ permit = .established then (.undetermined, .undetermined, .undetermined)
     else
       let inform := notice.and (permit.and cancelled)
       (notice.not, inform, inform.and gathered)⟩

theorem cancellation_steps (g : FactStatus) :
    withdrawal.expected .negated .negated .established g = (.established, .negated, .negated) ∧
    withdrawal.expected .established .established .established g = (.negated, .established, g) ∧
    withdrawal.expected .negated .established .established g =
      (.undetermined, .undetermined, .undetermined) := by
  cases g <;> decide

example : withdrawal.expected .established .established .negated .established =
    (.negated, .negated, .negated) := by decide

example : withdrawal.expected .established .negated .established .established =
    (.negated, .negated, .negated) := by decide

/-! ## 场所与时间。地点类别由外部按同一处所核定。 -/

@[legal_model, legal_non_action] inductive Site where
  | npcsc | council | cmc | court | procuratorate
  | guest | military | airport | railway | port
  deriving DecidableEq, Repr

@[legal_model] def seats : LegalModel (List Site) :=
  ⟨{ source := hosts.reading.source.atPosition 23 "1.1" "全国人民代表大会常务委员会、国务院、中央军事委员会、最高人民法院、最高人民检察院"
     methods := [.literal]
     conclusion := "本项列入五机关所在地。"
     scopeNote := "仅识别地点，不判断周边距离。" },
   [.npcsc, .council, .cmc, .court, .procuratorate]⟩

@[legal_model] def seatsTerms : LegalModel.EnumerationMapping seats :=
  { entries := [("全国人民代表大会常务委员会", [.npcsc]),
                ("国务院", [.council]),
                ("中央军事委员会", [.cmc]),
                ("最高人民法院", [.court]),
                ("最高人民检察院", [.procuratorate])] }

@[legal_model] def lodging : LegalModel (List Site) :=
  ⟨{ source := hosts.reading.source.atPosition 23 "1.2" "国宾下榻处"
     methods := [.literal]
     conclusion := "本项列入国宾下榻处。"
     scopeNote := "仅识别地点，不判断周边距离。" },
   [.guest]⟩

@[legal_model] def lodgingTerms : LegalModel.EnumerationMapping lodging :=
  { entries := [("国宾下榻处", [.guest])] }

@[legal_model] def facility : LegalModel (List Site) :=
  ⟨{ source := hosts.reading.source.atPosition 23 "1.3" "重要军事设施"
     methods := [.literal]
     conclusion := "本项限重要军事设施。"
     scopeNote := "仅识别地点，不判断周边距离。" },
   [.military]⟩

@[legal_model] def facilityTerms : LegalModel.EnumerationMapping facility :=
  { entries := [("重要军事设施", [.military])] }

@[legal_model] def transport : LegalModel (List Site) :=
  ⟨{ source := hosts.reading.source.atPosition 23 "1.4" "航空港、火车站和港口"
     methods := [.literal]
     conclusion := "本项列入三类交通场所。"
     scopeNote := "仅识别地点，不判断周边距离。" },
   [.airport, .railway, .port]⟩

@[legal_model] def transportTerms : LegalModel.EnumerationMapping transport :=
  { entries := [("航空港", [.airport]),
                ("火车站", [.railway]),
                ("港口", [.port])] }

@[legal_model, legal_organization_use] def seatRefs : OrganizationReferences seatsTerms :=
  ⟨fun
    | .npcsc => some (.organization npcscOrgId)
    | .council => some (.organization stateCouncilOrgId)
    | .cmc => some (.organization centralMilitaryCommissionOrgId)
    | .court => some (.organization supremeCourtOrgId)
    | .procuratorate => some (.organization supremeProcuratorateOrgId)
    | _ => none⟩

/-- 每次针对一个场所。输入各类归属、国务院批准、省级政府批准。 -/
@[legal_model] def restrictedSite :
    LegalModel ((Site → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := hosts.reading.source.atPosition 23 "1"
       "在下列场所周边距离十米至三百米内，不得举行集会、游行、示威，经国务院或者省、自治区、直辖市的人民政府批准的除外"
     methods := [.literal]
     supporting := [⟨hosts.reading.source.atPosition 23 "1.1"
       "全国人民代表大会常务委员会、国务院、中央军事委员会、最高人民法院、最高人民检察院的所在地；",
       .relatedProvision, "第一项指机关所在地。"⟩,
       ⟨lodging.reading.source, .relatedProvision, "第二项。"⟩,
       ⟨facility.reading.source, .relatedProvision, "第三项。"⟩,
       ⟨transport.reading.source, .relatedProvision, "第四项。"⟩]
     conclusion := "命中任一地点并且两种批准均无，才确证场所与批准要件。"
     scopeNote := "此步不含距离，未命中不能推出一般许可。" },
   fun matchesSite central provincial =>
     let places := seats.expected ++ lodging.expected ++ facility.expected ++ transport.expected
     ((places.map matchesSite).foldr FactStatus.or .negated).and (central.or provincial).not⟩

theorem approval_exception (s : Site → FactStatus) (a : FactStatus) :
    restrictedSite.expected s .established a = .negated ∧
    restrictedSite.expected s a .established = .negated := by
  have h (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  cases a <;> exact ⟨h _, h _⟩

example (k : Site) : restrictedSite.expected (fun j => .ofBool (decide (j = k)))
    .negated .negated = .established := by cases k <;> decide

/-- 在场所和批准要件满足时查距离。以毫米为单位，未查得或越界的公布值均未决。
true 按条例向外扩展，false 试算将十米当作内边界的结果。 -/
@[legal_model] def distance : LegalModel (Bool → Option Nat → Nat → FactStatus) :=
  ⟨{ source := hosts.reading.source.atPosition 23 "2"
       "前款所列场所的具体周边距离，由省、自治区、直辖市的人民政府规定。"
     methods := [.systematic, .literal]
     supporting := [⟨restrictedSite.reading.source, .relatedProvision, "法定幅度。"⟩,
       ⟨⟨⟨.pending "moj-345" "中华人民共和国集会游行示威法实施条例", "2011-01-08", 21, "1"⟩,
         "《集会游行示威法》第二十三条所列不得举行集会、游行、示威的场所的周边距离，是指自上述场所的建筑物周边向外扩展的距离；有围墙或者栅栏的，从围墙或者栅栏的周边开始计算。"⟩,
         .companionNorm, "从明确的边界向外量，支持连续范围。"⟩]
     conclusion := "十至三百米作为地方定值幅度，内含外缘。另测十米起禁读法。"
     scopeNote := "只查边界起向外的点，围墙或栅栏优先，否则从建筑物周边量。"
     externalFacts := ["省级公布值和按法定起点测得的距离，精确至毫米，不作取整。"] },
   fun continuous published offset => match published with
     | none => .undetermined
     | some r =>
       if 10000 ≤ r ∧ r ≤ 300000 then
         .ofBool (decide (offset ≤ r ∧ (continuous = true ∨ 10000 ≤ offset)))
       else .undetermined⟩

theorem radius_validity (b : Bool) (r x : Nat) :
    distance.expected b none x = .undetermined ∧
    (distance.expected b (some r) x = .undetermined ↔ r < 10000 ∨ 300000 < r) := by
  have h (v : Bool) : FactStatus.ofBool v ≠ .undetermined := by cases v <;> decide
  simp only [distance]
  split <;> simp [h] <;> omega

theorem inner_split (r x : Nat) (lo : 10000 ≤ r) (hi : r ≤ 300000) (near : x < 10000) :
    distance.expected true (some r) x = .established ∧
    distance.expected false (some r) x = .negated := by
  simp [distance, lo, hi, show x ≤ r by omega, show ¬ 10000 ≤ x by omega, FactStatus.ofBool]

theorem outer_edge (b : Bool) (r x : Nat) (lo : 10000 ≤ r) (hi : r ≤ 300000) (hx : 10000 ≤ x) :
    distance.expected b (some r) x = .established ↔ x ≤ r := by
  have h (v : Bool) : FactStatus.ofBool v = .established ↔ v = true := by cases v <;> decide
  simp [distance, lo, hi, hx, h]

/-- 检验同一日的一个时点（午夜起秒数），输出是否受本条时间限制阻却。
末点是否包含用两种读法试算。当地政府决定或批准任一成立即可例外。 -/
@[legal_model] def timeBar : LegalModel (Bool → Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := hosts.reading.source.atPosition 24 "1"
       "举行集会、游行、示威的时间限于早六时至晚十时，经当地人民政府决定或者批准的除外。"
     methods := [.literal]
     conclusion := "六时起算，分别检验包含晚十时整和到该时刻即截止的读法。"
     scopeNote := "不从时点判断持续区间。无效钟点不予判定。" },
   fun inclusive sec decision approval =>
     if sec < 86400 then
       (.ofBool (decide (sec < 21600 ∨ 79200 < sec ∨ (sec = 79200 ∧ inclusive = false))) :
         FactStatus).and (decision.or approval).not
     else .undetermined⟩

theorem time_window (b : Bool) (s : Nat) (valid : s < 86400) :
    timeBar.expected b s .negated .negated = .negated ↔
      21600 ≤ s ∧ (s < 79200 ∨ (s = 79200 ∧ b = true)) := by
  have h (v : Bool) : (FactStatus.ofBool v).and .established = .negated ↔ v = false := by
    cases v <;> decide
  cases b <;> simp [timeBar, valid, FactStatus.or, FactStatus.not, h] <;> omega

theorem time_exception (b : Bool) (s : Nat) (a : FactStatus) (valid : s < 86400) :
    timeBar.expected b s a .established = .negated ∧
    timeBar.expected b s .established a = .negated := by
  have h (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  cases a <;> simp [timeBar, valid, FactStatus.or, FactStatus.not, h]

example (i : Bool) (s : Nat) (a b : FactStatus) (h : 86400 ≤ s) :
    timeBar.expected i s a b = .undetermined := by simp [timeBar, Nat.not_lt.mpr h]

example : timeBar.expected true 79200 .negated .negated = .negated ∧
    timeBar.expected false 79200 .negated .negated = .established ∧
    timeBar.expected true 79201 .negated .undetermined = .undetermined := by decide

/-! 法源定位回归。防止同文节录换错款项，或机关复用丢失。 -/
example :
    [hosts.reading.source, occasions.reading.source, applicationRequired.reading.source,
     filing.reading.source, silence.reading.source, urgent.reading.source, postponement.reading.source,
     details.reading.source, variation.reading.source, review.reading.source, withdrawal.reading.source,
     restrictedSite.reading.source, seats.reading.source, lodging.reading.source, facility.reading.source,
     transport.reading.source, distance.reading.source, timeBar.reading.source].map
       (fun s => (s.provision.article, s.provision.paragraph)) =
    [(7,"2.2"), (7,"2.1"), (7,"1"), (8,"2"), (9,"1"), (9,"2"), (10,"1"),
     (11,"1"), (11,"1"), (13,"1"), (14,"1"), (23,"1"), (23,"1.1"), (23,"1.2"),
     (23,"1.3"), (23,"1.4"), (23,"2"), (24,"1")] := by rfl

example :
    (applicationRequired.reading.supporting ++ filing.reading.supporting ++
      postponement.reading.supporting ++ service.reading.supporting ++ appointment.reading.supporting ++ review.reading.supporting ++
      restrictedSite.reading.supporting ++ distance.reading.supporting).map
        (fun s => s.source.provision.article) =
      [7, 7, 7, 9, 9, 11, 10, 9, 20, 62, 23, 23, 23, 23, 23, 21] ∧
    appointment.reading.source.provision.article = 10 := by constructor <;> rfl

example :
    hostRefs.referent .group = some (.organizationType Constitution.IndependentPowers.socialGroupType) ∧
    seats.expected.filterMap seatRefs.referent =
      [npcscOrgId, stateCouncilOrgId, centralMilitaryCommissionOrgId, supremeCourtOrgId,
       supremeProcuratorateOrgId].map OrgRef.organization := by constructor <;> rfl


/-! ## NormVerify 逐条原文—规则对照投影（第 7、8、9、10、11、13、14、23、24 条） -/

/-- 第 7、8、9、10、11、13、14、23、24 条逐条机器核验规范项。 -/
@[legal_model, legal_non_action] inductive AssemblyPermitsNormClause where
  | art7p1r0
  | art7p2r0
  | art7p2i1TruncItem
  | art7p2i2TruncItem
  | art8p1r0
  | art8p2r0
  | art8p2TruncSeg1
  | art9p1r0
  | art9p2r0
  | art9p1TruncSeg1
  | art10p1r0
  | art11p1r0
  | art13p1r0
  | art13p1r1
  | art14p1r0
  | art14p1r1
  | art14p1r2
  | art23p1r0
  | art23p2r0
  | art23p1i1TruncItem
  | art23p1i2TruncItem
  | art23p1i3TruncItem
  | art23p1i4TruncItem
  | art24p1r0
  deriving DecidableEq

-- 第 7 条
@[legal_model] def nvart7p1r0Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 7 "1" "举行集会、游行、示威，必须依照本法规定向主管机关提出申请并获得许可。").literalModel
    "第 7 条第 1 款/项规范（记录 0）。"
    "仅核对第 7 条第 1 款/项对应规范。"
    [.art7p1r0]

@[legal_model] def nvart7p1r0Mapping : LegalModel.EnumerationMapping nvart7p1r0Model :=
  nvart7p1r0Model.mapSingleExplicit "举行集会、游行、示威，必须依照本法规定向主管机关提出申请并获得许可" [.art7p1r0]

@[norm_projection] def nvart7p1r0Projection : LegalModel.EnumerationProjection nvart7p1r0Model :=
  nvart7p1r0Mapping.statement .duty "举行集会、游行、示威的负责人"
    (decode := nvart7p1r0Mapping.decodeExact "必须依照本法规定向主管机关提出申请并获得许可" "举行集会、游行、示威，必须依照本法规定向主管机关提出申请并获得许可")
    (prerequisites := ["举行集会、游行、示威"])

@[legal_model] def nvart7p2r0Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 7 "2" "下列活动不需申请：").literalModel
    "第 7 条第 2 款/项规范（记录 0）。"
    "仅核对第 7 条第 2 款/项对应规范。"
    [.art7p2r0]

@[legal_model] def nvart7p2r0Mapping : LegalModel.EnumerationMapping nvart7p2r0Model :=
  nvart7p2r0Model.mapSingleExplicit "下列活动不需申请" [.art7p2r0]

@[norm_projection] def nvart7p2r0Projection : LegalModel.EnumerationProjection nvart7p2r0Model :=
  nvart7p2r0Mapping.statement .exemption "国家举行或者根据国家决定举行的庆祝、纪念等活动；国家机关、政党、社会团体、企业事业组织依照法律、组织章程举行的集会"
    (decode := nvart7p2r0Mapping.decodeExact "不需申请" "下列活动不需申请")

@[legal_model] def nvart7p2i1TruncItemModel : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 7 "2.1" "（一）国家举行或者根据国家决定举行的庆祝、纪念等活动；").literalModel
    "第 7 条第 2.1 项上游抽取截断原文的本地完整映射。"
    "仅核对第 7 条第 2.1 项上游抽取截断正文。"
    [.art7p2i1TruncItem]

@[legal_model] def nvart7p2i1TruncItemMapping : LegalModel.EnumerationMapping nvart7p2i1TruncItemModel :=
  nvart7p2i1TruncItemModel.mapSingleExplicit "国家举行或者根据国家决定举行的庆祝、纪念等活动" [.art7p2i1TruncItem]

@[legal_model] def nvart7p2i2TruncItemModel : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 7 "2.2" "（二）国家机关、政党、社会团体、企业事业组织依照法律、组织章程举行的集会。").literalModel
    "第 7 条第 2.2 项上游抽取截断原文的本地完整映射。"
    "仅核对第 7 条第 2.2 项上游抽取截断正文。"
    [.art7p2i2TruncItem]

@[legal_model] def nvart7p2i2TruncItemMapping : LegalModel.EnumerationMapping nvart7p2i2TruncItemModel :=
  nvart7p2i2TruncItemModel.mapSingleExplicit "国家机关、政党、社会团体、企业事业组织依照法律、组织章程举行的集会" [.art7p2i2TruncItem]

-- 第 8 条
@[legal_model] def nvart8p1r0Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 8 "1" "举行集会、游行、示威，必须有负责人。").literalModel
    "第 8 条第 1 款/项规范（记录 0）。"
    "仅核对第 8 条第 1 款/项对应规范。"
    [.art8p1r0]

@[legal_model] def nvart8p1r0Mapping : LegalModel.EnumerationMapping nvart8p1r0Model :=
  nvart8p1r0Model.mapSingleExplicit "举行集会、游行、示威，必须有负责人" [.art8p1r0]

@[norm_projection] def nvart8p1r0Projection : LegalModel.EnumerationProjection nvart8p1r0Model :=
  nvart8p1r0Mapping.statement .duty "举行集会、游行、示威的负责人"
    (prerequisites := ["举行集会、游行、示威"])

@[legal_model] def nvart8p2r0Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 8 "2" "依照本法规定需要申请的集会、游行、示威，其负责人必须在举行日期的五日前向主管机关递交书面申请。").literalModel
    "第 8 条第 2 款/项规范（记录 0）。"
    "仅核对第 8 条第 2 款/项对应规范。"
    [.art8p2r0]

@[legal_model] def nvart8p2r0Mapping : LegalModel.EnumerationMapping nvart8p2r0Model :=
  nvart8p2r0Model.mapSingleExplicit "依照本法规定需要申请的集会、游行、示威，其负责人必须在举行日期的五日前向主管机关递交书面申请" [.art8p2r0]

@[norm_projection] def nvart8p2r0Projection : LegalModel.EnumerationProjection nvart8p2r0Model :=
  nvart8p2r0Mapping.statement .duty "集会、游行、示威的负责人"
    (decode := nvart8p2r0Mapping.decodeExact "必须在举行日期的五日前向主管机关递交书面申请，申请书中应当载明法定事项" "依照本法规定需要申请的集会、游行、示威，其负责人必须在举行日期的五日前向主管机关递交书面申请")
    (prerequisites := ["依照本法规定需要申请的集会、游行、示威"])
    (proceduralTiming := some "举行日期的五日前")

@[legal_model] def nvart8p2TruncSeg1Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 8 "2" "申请书中应当载明集会、游行、示威的目的、方式、标语、口号、人数、车辆数、使用音响设备的种类与数量、起止时间、地点（包括集合地和解散地）、路线和负责人的姓名、职业、住址。").literalModel
    "第 8 条第 2 款上游抽取截断片段的本地完整映射。"
    "仅核对第 8 条第 2 款上游抽取截断正文。"
    [.art8p2TruncSeg1]

@[legal_model] def nvart8p2TruncSeg1Mapping : LegalModel.EnumerationMapping nvart8p2TruncSeg1Model :=
  nvart8p2TruncSeg1Model.mapSingleExplicit "申请书中应当载明集会、游行、示威的目的、方式、标语、口号、人数、车辆数、使用音响设备的种类与数量、起止时间、地点（包括集合地和解散地）、路线和负责人的姓名、职业、住址"
  [.art8p2TruncSeg1]

-- 第 9 条
@[legal_model] def nvart9p1r0Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 9 "1" "主管机关接到集会、游行、示威申请书后，应当在申请举行日期的二日前，将许可或者不许可的决定书面通知其负责人。").literalModel
    "第 9 条第 1 款/项规范（记录 0）。"
    "仅核对第 9 条第 1 款/项对应规范。"
    [.art9p1r0]

@[legal_model] def nvart9p1r0Mapping : LegalModel.EnumerationMapping nvart9p1r0Model :=
  nvart9p1r0Model.mapSingleExplicit "主管机关接到集会、游行、示威申请书后，应当在申请举行日期的二日前，将许可或者不许可的决定书面通知其负责人" [.art9p1r0]

@[norm_projection] def nvart9p1r0Projection : LegalModel.EnumerationProjection nvart9p1r0Model :=
  nvart9p1r0Mapping.statement .procedure "主管机关"
    (decode := nvart9p1r0Mapping.decodeExact "接到申请书后，应当在申请举行日期的二日前，将许可或者不许可的决定书面通知其负责人；不许可的，应当说明理由；逾期不通知的，视为许可" "主管机关接到集会、游行、示威申请书后，应当在申请举行日期的二日前，将许可或者不许可的决定书面通知其负责人")
    (prerequisites := ["接到集会、游行、示威申请书"])
    (proceduralTiming := some "申请举行日期的二日前")

@[legal_model] def nvart9p2r0Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 9 "2" "确因突然发生的事件临时要求举行集会、游行、示威的，必须立即报告主管机关；主管机关接到报告后，应当立即审查决定许可或者不许可。").literalModel
    "第 9 条第 2 款/项规范（记录 0）。"
    "仅核对第 9 条第 2 款/项对应规范。"
    [.art9p2r0]

@[legal_model] def nvart9p2r0Mapping : LegalModel.EnumerationMapping nvart9p2r0Model :=
  nvart9p2r0Model.mapSingleExplicit "确因突然发生的事件临时要求举行集会、游行、示威的，必须立即报告主管机关；主管机关接到报告后，应当立即审查决定许可或者不许可" [.art9p2r0]

@[norm_projection] def nvart9p2r0Projection : LegalModel.EnumerationProjection nvart9p2r0Model :=
  nvart9p2r0Mapping.statement .procedure "临时要求举行集会、游行、示威的负责人；主管机关"
    (prerequisites := ["确因突然发生的事件临时要求举行集会、游行、示威"])
    (proceduralTiming := some "立即")

@[legal_model] def nvart9p1TruncSeg1Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 9 "1" "不许可的，应当说明理由。逾期不通知的，视为许可。").literalModel
    "第 9 条第 1 款上游抽取截断片段的本地完整映射。"
    "仅核对第 9 条第 1 款上游抽取截断正文。"
    [.art9p1TruncSeg1]

@[legal_model] def nvart9p1TruncSeg1Mapping : LegalModel.EnumerationMapping nvart9p1TruncSeg1Model :=
  nvart9p1TruncSeg1Model.mapSingleExplicit "不许可的，应当说明理由。逾期不通知的，视为许可" [.art9p1TruncSeg1]

-- 第 10 条
@[legal_model] def nvart10p1r0Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 10 "1" "申请举行集会、游行、示威要求解决具体问题的，主管机关接到申请书后，可以通知有关机关或者单位同集会、游行、示威的负责人协商解决问题，并可以将申请举行的时间推迟五日。").literalModel
    "第 10 条第 1 款/项规范（记录 0）。"
    "仅核对第 10 条第 1 款/项对应规范。"
    [.art10p1r0]

@[legal_model] def nvart10p1r0Mapping : LegalModel.EnumerationMapping nvart10p1r0Model :=
  nvart10p1r0Model.mapSingleExplicit "申请举行集会、游行、示威要求解决具体问题的，主管机关接到申请书后，可以通知有关机关或者单位同集会、游行、示威的负责人协商解决问题，并可以将申请举行的时间推迟五日"
  [.art10p1r0]

@[norm_projection] def nvart10p1r0Projection : LegalModel.EnumerationProjection nvart10p1r0Model :=
  nvart10p1r0Mapping.statement .authority "主管机关"
    (decode := nvart10p1r0Mapping.decodeExact "可以通知有关机关或者单位同集会、游行、示威的负责人协商解决问题，并可以将申请举行的时间推迟五日" "申请举行集会、游行、示威要求解决具体问题的，主管机关接到申请书后，可以通知有关机关或者单位同集会、游行、示威的负责人协商解决问题，并可以将申请举行的时间推迟五日")
    (prerequisites := ["申请举行集会、游行、示威要求解决具体问题"])
    (quantityConstraint := some "推迟五日")

-- 第 11 条
@[legal_model] def nvart11p1r0Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 11 "1" "主管机关认为按照申请的时间、地点、路线举行集会、游行、示威，将对交通秩序和社会秩序造成严重影响的，在决定许可时或者决定许可后，可以变更举行集会、游行、示威的时间、地点、路线，并及时通知其负责人。").literalModel
    "第 11 条第 1 款/项规范（记录 0）。"
    "仅核对第 11 条第 1 款/项对应规范。"
    [.art11p1r0]

@[legal_model] def nvart11p1r0Mapping : LegalModel.EnumerationMapping nvart11p1r0Model :=
  nvart11p1r0Model.mapSingleExplicit "主管机关认为按照申请的时间、地点、路线举行集会、游行、示威，将对交通秩序和社会秩序造成严重影响的，在决定许可时或者决定许可后，可以变更举行集会、游行、示威的时间、地点、路线，并及时通知其负责人"
  [.art11p1r0]

@[norm_projection] def nvart11p1r0Projection : LegalModel.EnumerationProjection nvart11p1r0Model :=
  nvart11p1r0Mapping.statement .authority "主管机关"
    (decode := nvart11p1r0Mapping.decodeExact "在决定许可时或者决定许可后，可以变更举行集会、游行、示威的时间、地点、路线，并及时通知其负责人" "主管机关认为按照申请的时间、地点、路线举行集会、游行、示威，将对交通秩序和社会秩序造成严重影响的，在决定许可时或者决定许可后，可以变更举行集会、游行、示威的时间、地点、路线，并及时通知其负责人")
    (prerequisites := ["主管机关认为按照申请的时间、地点、路线举行集会、游行、示威，将对交通秩序和社会秩序造成严重影响"])

-- 第 13 条
@[legal_model] def nvart13p1r0Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 13 "1" "集会、游行、示威的负责人对主管机关不许可的决定不服的，可以自接到决定通知之日起三日内，向同级人民政府申请复议").literalModel
    "第 13 条第 1 款/项规范（记录 0）。"
    "仅核对第 13 条第 1 款/项对应规范。"
    [.art13p1r0]

@[legal_model] def nvart13p1r0Mapping : LegalModel.EnumerationMapping nvart13p1r0Model :=
  nvart13p1r0Model.mapSingleExplicit "集会、游行、示威的负责人对主管机关不许可的决定不服的，可以自接到决定通知之日起三日内，向同级人民政府申请复议" [.art13p1r0]

@[norm_projection] def nvart13p1r0Projection : LegalModel.EnumerationProjection nvart13p1r0Model :=
  nvart13p1r0Mapping.statement .right "集会、游行、示威的负责人"
    (decode := nvart13p1r0Mapping.decodeExact "对主管机关不许可的决定不服的，可以自接到决定通知之日起三日内，向同级人民政府申请复议" "集会、游行、示威的负责人对主管机关不许可的决定不服的，可以自接到决定通知之日起三日内，向同级人民政府申请复议")
    (prerequisites := ["对主管机关不许可的决定不服"])
    (proceduralTiming := some "自接到决定通知之日起三日内")
    (quantityConstraint := some "三日")

@[legal_model] def nvart13p1r1Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 13 "1" "人民政府应当自接到申请复议书之日起三日内作出决定。").literalModel
    "第 13 条第 1 款/项规范（记录 1）。"
    "仅核对第 13 条第 1 款/项对应规范。"
    [.art13p1r1]

@[legal_model] def nvart13p1r1Mapping : LegalModel.EnumerationMapping nvart13p1r1Model :=
  nvart13p1r1Model.mapSingleExplicit "人民政府应当自接到申请复议书之日起三日内作出决定" [.art13p1r1]

@[norm_projection] def nvart13p1r1Projection : LegalModel.EnumerationProjection nvart13p1r1Model :=
  nvart13p1r1Mapping.statement .duty "人民政府"
    (decode := nvart13p1r1Mapping.decodeExact "应当自接到申请复议书之日起三日内作出决定" "人民政府应当自接到申请复议书之日起三日内作出决定")
    (prerequisites := ["接到申请复议书"])
    (proceduralTiming := some "自接到申请复议书之日起三日内")
    (quantityConstraint := some "三日")

-- 第 14 条
@[legal_model] def nvart14p1r0Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 14 "1" "集会、游行、示威的负责人在提出申请后接到主管机关通知前，可以撤回申请").literalModel
    "第 14 条第 1 款/项规范（记录 0）。"
    "仅核对第 14 条第 1 款/项对应规范。"
    [.art14p1r0]

@[legal_model] def nvart14p1r0Mapping : LegalModel.EnumerationMapping nvart14p1r0Model :=
  nvart14p1r0Model.mapSingleExplicit "集会、游行、示威的负责人在提出申请后接到主管机关通知前，可以撤回申请" [.art14p1r0]

@[norm_projection] def nvart14p1r0Projection : LegalModel.EnumerationProjection nvart14p1r0Model :=
  nvart14p1r0Mapping.statement .permission "集会、游行、示威的负责人"
    (decode := nvart14p1r0Mapping.decodeExact "可以撤回申请" "集会、游行、示威的负责人在提出申请后接到主管机关通知前，可以撤回申请")
    (prerequisites := ["在提出申请后接到主管机关通知前"])

@[legal_model] def nvart14p1r1Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 14 "1" "接到主管机关许可的通知后，决定不举行集会、游行、示威的，应当及时告知主管机关").literalModel
    "第 14 条第 1 款/项规范（记录 1）。"
    "仅核对第 14 条第 1 款/项对应规范。"
    [.art14p1r1]

@[legal_model] def nvart14p1r1Mapping : LegalModel.EnumerationMapping nvart14p1r1Model :=
  nvart14p1r1Model.mapSingleExplicit "接到主管机关许可的通知后，决定不举行集会、游行、示威的，应当及时告知主管机关" [.art14p1r1]

@[norm_projection] def nvart14p1r1Projection : LegalModel.EnumerationProjection nvart14p1r1Model :=
  nvart14p1r1Mapping.statement .duty "集会、游行、示威的负责人"
    (decode := nvart14p1r1Mapping.decodeExact "应当及时告知主管机关" "接到主管机关许可的通知后，决定不举行集会、游行、示威的，应当及时告知主管机关")
    (prerequisites := ["接到主管机关许可的通知后，决定不举行集会、游行、示威的"])
    (proceduralTiming := some "及时")

@[legal_model] def nvart14p1r2Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 14 "1" "参加人已经集合的，应当负责解散。").literalModel
    "第 14 条第 1 款/项规范（记录 2）。"
    "仅核对第 14 条第 1 款/项对应规范。"
    [.art14p1r2]

@[legal_model] def nvart14p1r2Mapping : LegalModel.EnumerationMapping nvart14p1r2Model :=
  nvart14p1r2Model.mapSingleExplicit "参加人已经集合的，应当负责解散" [.art14p1r2]

@[norm_projection] def nvart14p1r2Projection : LegalModel.EnumerationProjection nvart14p1r2Model :=
  nvart14p1r2Mapping.statement .duty "集会、游行、示威的负责人"
    (decode := nvart14p1r2Mapping.decodeExact "应当负责解散" "参加人已经集合的，应当负责解散")
    (prerequisites := ["参加人已经集合的"])

-- 第 23 条
@[legal_model] def nvart23p1r0Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 23 "1" "在下列场所周边距离十米至三百米内，不得举行集会、游行、示威，经国务院或者省、自治区、直辖市的人民政府批准的除外").literalModel
    "第 23 条第 1 款/项规范（记录 0）。"
    "仅核对第 23 条第 1 款/项对应规范。"
    [.art23p1r0]

@[legal_model] def nvart23p1r0Mapping : LegalModel.EnumerationMapping nvart23p1r0Model :=
  nvart23p1r0Model.mapSingleExplicit "在下列场所周边距离十米至三百米内，不得举行集会、游行、示威，经国务院或者省、自治区、直辖市的人民政府批准的除外" [.art23p1r0]

@[norm_projection] def nvart23p1r0Projection : LegalModel.EnumerationProjection nvart23p1r0Model :=
  nvart23p1r0Mapping.statement .prohibition "任何人"
    (decode := nvart23p1r0Mapping.decodeExact "不得举行集会、游行、示威" "在下列场所周边距离十米至三百米内，不得举行集会、游行、示威，经国务院或者省、自治区、直辖市的人民政府批准的除外")
    (prerequisites := ["在下列场所周边距离十米至三百米内"])
    (exceptions := ["经国务院或者省、自治区、直辖市的人民政府批准的除外"])
    (territorialScope := some "全国人民代表大会常务委员会、国务院、中央军事委员会、最高人民法院、最高人民检察院的所在地；国宾下榻处；重要军事设施；航空港、火车站和港口")
    (quantityConstraint := some "十米至三百米")

@[legal_model] def nvart23p2r0Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 23 "2" "前款所列场所的具体周边距离，由省、自治区、直辖市的人民政府规定。").literalModel
    "第 23 条第 2 款/项规范（记录 0）。"
    "仅核对第 23 条第 2 款/项对应规范。"
    [.art23p2r0]

@[legal_model] def nvart23p2r0Mapping : LegalModel.EnumerationMapping nvart23p2r0Model :=
  nvart23p2r0Model.mapSingleExplicit "前款所列场所的具体周边距离，由省、自治区、直辖市的人民政府规定" [.art23p2r0]

@[norm_projection] def nvart23p2r0Projection : LegalModel.EnumerationProjection nvart23p2r0Model :=
  nvart23p2r0Mapping.statement .authority "省、自治区、直辖市的人民政府"
    (decode := nvart23p2r0Mapping.decodeExact "规定前款所列场所的具体周边距离" "前款所列场所的具体周边距离，由省、自治区、直辖市的人民政府规定")

@[legal_model] def nvart23p1i1TruncItemModel : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 23 "1.1" "（一）全国人民代表大会常务委员会、国务院、中央军事委员会、最高人民法院、最高人民检察院的所在地；").literalModel
    "第 23 条第 1.1 项上游抽取截断原文的本地完整映射。"
    "仅核对第 23 条第 1.1 项上游抽取截断正文。"
    [.art23p1i1TruncItem]

@[legal_model] def nvart23p1i1TruncItemMapping : LegalModel.EnumerationMapping nvart23p1i1TruncItemModel :=
  nvart23p1i1TruncItemModel.mapSingleExplicit "全国人民代表大会常务委员会、国务院、中央军事委员会、最高人民法院、最高人民检察院的所在地" [.art23p1i1TruncItem]

@[legal_model] def nvart23p1i2TruncItemModel : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 23 "1.2" "（二）国宾下榻处；").literalModel
    "第 23 条第 1.2 项上游抽取截断原文的本地完整映射。"
    "仅核对第 23 条第 1.2 项上游抽取截断正文。"
    [.art23p1i2TruncItem]

@[legal_model] def nvart23p1i2TruncItemMapping : LegalModel.EnumerationMapping nvart23p1i2TruncItemModel :=
  nvart23p1i2TruncItemModel.mapSingleExplicit "国宾下榻处" [.art23p1i2TruncItem]

@[legal_model] def nvart23p1i3TruncItemModel : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 23 "1.3" "（三）重要军事设施；").literalModel
    "第 23 条第 1.3 项上游抽取截断原文的本地完整映射。"
    "仅核对第 23 条第 1.3 项上游抽取截断正文。"
    [.art23p1i3TruncItem]

@[legal_model] def nvart23p1i3TruncItemMapping : LegalModel.EnumerationMapping nvart23p1i3TruncItemModel :=
  nvart23p1i3TruncItemModel.mapSingleExplicit "重要军事设施" [.art23p1i3TruncItem]

@[legal_model] def nvart23p1i4TruncItemModel : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 23 "1.4" "（四）航空港、火车站和港口。").literalModel
    "第 23 条第 1.4 项上游抽取截断原文的本地完整映射。"
    "仅核对第 23 条第 1.4 项上游抽取截断正文。"
    [.art23p1i4TruncItem]

@[legal_model] def nvart23p1i4TruncItemMapping : LegalModel.EnumerationMapping nvart23p1i4TruncItemModel :=
  nvart23p1i4TruncItemModel.mapSingleExplicit "航空港、火车站和港口" [.art23p1i4TruncItem]

-- 第 24 条
@[legal_model] def nvart24p1r0Model : LegalModel (List AssemblyPermitsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_015", "2009-08-27"⟩ 24 "1" "举行集会、游行、示威的时间限于早六时至晚十时，经当地人民政府决定或者批准的除外。").literalModel
    "第 24 条第 1 款/项规范（记录 0）。"
    "仅核对第 24 条第 1 款/项对应规范。"
    [.art24p1r0]

@[legal_model] def nvart24p1r0Mapping : LegalModel.EnumerationMapping nvart24p1r0Model :=
  nvart24p1r0Model.mapSingleExplicit "举行集会、游行、示威的时间限于早六时至晚十时，经当地人民政府决定或者批准的除外" [.art24p1r0]

@[norm_projection] def nvart24p1r0Projection : LegalModel.EnumerationProjection nvart24p1r0Model :=
  nvart24p1r0Mapping.statement .prohibition "任何人"
    (decode := nvart24p1r0Mapping.decodeExact "举行集会、游行、示威的时间限于早六时至晚十时" "举行集会、游行、示威的时间限于早六时至晚十时，经当地人民政府决定或者批准的除外")
    (exceptions := ["经当地人民政府决定或者批准的除外"])
    (proceduralTiming := some "早六时至晚十时")

end CnLaw.Semantics.Assembly.Permits
