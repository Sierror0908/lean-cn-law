import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.VotingThreshold
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国全国人民代表大会和地方各级人民代表大会代表法》
2025 年第四次修正，2025-03-12 施行。
https://www.ln.gov.cn/web/qmzx/2025qglh/hydt/2025031209012587462/index.shtml

第 15、20 条的会议程序，第 38 至 41 条的履职保障，第 13、62 条的请假和缺席。
各判断仅核所列要件。事实未核定或证据冲突用未决，身份不符不作个案裁断。
-/
namespace CnLaw.Semantics.Deputies.Duties
open CnLaw CnLaw.Organization CnLaw.Semantics.Shared.ActionVocabulary

/-- 依次核对已列入议程、尚未交付表决、原提案代表要求撤回和主席团同意。 -/
@[legal_model] def endDeliberation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 15, "3"⟩,
       "列入会议议程的议案，在交付大会表决前，提出议案的代表要求撤回的，经主席团同意，会议对该项议案的审议即行终止。"⟩
     methods := [.literal]
     conclusion := "已列入议程的议案，须在交付表决前由提案代表要求撤回并获主席团同意，才依本款即行终止审议。"
     scopeNote := "只核撤回导致的终止，不推定议案的联名人数。"
     externalFacts := ["议程状态、撤回时点、请求主体与主席团意见。"] },
   fun listed before requested consent => (listed.and before).and (requested.and consent)⟩

theorem withdrawal_iff (l b r c : FactStatus) :
    endDeliberation.expected l b r c = .established ↔
      (l = .established ∧ b = .established) ∧ (r = .established ∧ c = .established) := by
  cases l <;> cases b <;> cases r <;> cases c <;> decide

/-- 全国人大会议期间，检查书面形式和提出主体。人数指经核实联名的全国人大代表数。 -/
@[legal_model] def interpellation :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 20, "1"⟩,
       "全国人民代表大会会议期间，一个代表团或者三十名以上的代表联名，有权书面提出"⟩
     methods := [.literal]
     conclusion := "书面形式适用于两条路径。一个代表团可独立提出，代表联名三十名以上含本数。"
     scopeNote := "只核本款形式与主体门槛，质询对象、所写内容及地方程序另核。"
     externalFacts := ["书面提出、一个代表团提出、有效联名人数。"] },
   fun written delegation count =>
     written.and (delegation.or (match count with
       | none => .undetermined
       | some n => .ofBool (decide (30 ≤ n))))⟩

theorem national_routes (w d : FactStatus) (n : Nat) :
    interpellation.expected w d (some n) = .established ↔
      w = .established ∧ (d = .established ∨ 29 < n) := by
  by_cases h : 30 ≤ n <;> cases w <;> cases d <;>
    simp [interpellation, h, FactStatus.ofBool, FactStatus.or, FactStatus.and] <;> omega

theorem missing_signatures (w d : FactStatus) :
    interpellation.expected w d none =
      (if w = .negated then .negated
       else if w = .established ∧ d = .established then .established else .undetermined) := by
  cases w <;> cases d <;> decide

example : [29, 30, 31].map (fun n => interpellation.expected .established .negated (some n)) =
    [.negated, .established, .established] := by decide

/-- 已答复的质询案。人数对为提出质询案的代表总数与其中不满意者人数。 -/
@[legal_model] def renewedAnswer : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 20, "5"⟩,
       "提出质询案的代表半数以上对答复不满意的，可以要求受质询机关再作答复。"⟩
     methods := [.literal]
     conclusion := "半数以上含恰好一半，基数为提出质询案的代表数。"
     scopeNote := "只判断可要求再答复的人数条件，不以全体出席代表为分母。"
     externalFacts := ["实际提出者范围及其对答复的意见，无法核定时不给人数对。"] },
   fun counts => match counts with
     | none => .undetermined
     | some (n, k) =>
       if n = 0 ∨ k > n then .undetermined
       else .ofBool (VotingThreshold.atLeastHalf.meets k n)⟩

theorem answer_threshold (n k : Nat) :
    renewedAnswer.expected (some (n, k)) =
      if n = 0 ∨ n < k then .undetermined
      else if n ≤ k + k then .established else .negated := by
  simp [renewedAnswer, VotingThreshold.atLeastHalf, VotingThreshold.RatioThreshold.meets,
    FactStatus.ofBool]
  split <;> simp_all <;> split <;> simp_all <;> omega

theorem half_neighbors (k : Nat) (h : 0 < k) :
    renewedAnswer.expected (some (2*k, k-1)) = .negated ∧
    renewedAnswer.expected (some (2*k, k)) = .established ∧
    renewedAnswer.expected (some (2*k, k+1)) = .established ∧
    renewedAnswer.expected (some (2*k+1, k)) = .negated := by
  simp only [answer_threshold]
  repeat' first | constructor | split | rfl | omega

theorem answer_unknown (c : Option (Nat × Nat)) :
    renewedAnswer.expected c = .undetermined ↔
      (match c with | none => True | some (n,k) => n = 0 ∨ k > n) := by
  rcases c with _ | ⟨n,k⟩
  · simp [renewedAnswer]
  · rw [answer_threshold]
    dsimp
    split <;> simp_all <;> split <;> simp_all

/-- 第三十八条按行为逐一保护，无须同时发言和表决。 -/
@[legal_model] def protectedActs : LegalModel (List Action) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 38, "1"⟩,
       "发言和表决"⟩
     methods := [.literal]
     conclusion := "并列的两项分别构成保护对象。"
     scopeNote := "只列本条行为，场合与代表身份另核。" },
   [.speak, .vote]⟩

@[legal_model] def actTerms : LegalModel.EnumerationMapping protectedActs where
  entries := [("发言", [.speak]), ("表决", [.vote])]

@[legal_model] def immunity : LegalModel (FactStatus → FactStatus → Option Action → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 38, "1"⟩,
       "代表在人民代表大会各种会议上的发言和表决，不受法律追究。"⟩
     methods := [.literal]
     conclusion := "代表在人大各种会议上的发言或表决不受法律追究。"
     scopeNote := "只核本条保护，不能反推其他场合应受追究。"
     externalFacts := ["代表身份、人大会议场合及被追究的具体行为。"] },
   fun deputy meeting act =>
     match deputy, act with
     | .established, some a => meeting.and (.ofBool (protectedActs.expected.contains a))
     | _, _ => .undetermined⟩

theorem meeting_protection (m : FactStatus) :
    immunity.expected .established m (some .speak) = m ∧
    immunity.expected .established m (some .vote) = m ∧
    immunity.expected .established m none = .undetermined := by
  cases m <;> decide

/-- 第三十九条的受措施状态。其他限制专指法律规定的其他限制人身自由措施。
现行犯拘留的特别报告义务单独核验，不从拘留自行推断其他措施。 -/
@[legal_model, legal_non_action] inductive Exposure where
  | underArrest | onTrial | otherRestraint
  deriving DecidableEq

@[legal_model] def proceedings : LegalModel (List Exposure) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 39, "1"⟩,
       "逮捕或者刑事审判"⟩
     methods := [.literal]
     conclusion := "逮捕、刑事审判各自受许可限制。"
     scopeNote := "仅第一款前句的措施。" },
   [.underArrest, .onTrial]⟩

@[legal_model] def proceedingTerms : LegalModel.EnumerationMapping proceedings where
  entries := [("逮捕", [.underArrest]), ("刑事审判", [.onTrial])]

@[legal_model] def restraints : LegalModel (List Exposure) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 39, "2"⟩,
       "法律规定的其他限制人身自由的措施"⟩
     methods := [.literal]
     conclusion := "其他限制须有法律规定且限制人身自由。"
     scopeNote := "不穷举具体措施。" },
   [.otherRestraint]⟩

@[legal_model] def restraintTerms : LegalModel.EnumerationMapping restraints where
  entries := [("法律规定的其他限制人身自由的措施", [.otherRestraint])]

@[legal_model] def townshipCases : LegalModel (List Exposure) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 39, "4"⟩,
       "被逮捕、受刑事审判、或者被采取法律规定的其他限制人身自由的措施"⟩
     methods := [.literal]
     conclusion := "乡级三种状态任一触发报告。"
     scopeNote := "乡级包括乡、民族乡、镇。" },
   [.underArrest, .onTrial, .otherRestraint]⟩

@[legal_model] def townshipTerms : LegalModel.EnumerationMapping townshipCases where
  entries := [("被逮捕", [.underArrest]), ("受刑事审判", [.onTrial]),
    ("被采取法律规定的其他限制人身自由的措施", [.otherRestraint])]

/-- 同一代表同一措施。countyPlus 为否专指乡级，非代表或层级未明用未决。
两项许可均指本级机关事前许可，报告指执行机关立即向乡级人大报告。 -/
@[legal_model] structure Procedure where
  countyPlus : FactStatus
  inSession : FactStatus
  presidium : FactStatus
  standing : FactStatus
  immediate : FactStatus
  recognizedTownshipChannel : FactStatus

/-- 输出为本次所需手续是否满足。乡级另输出报告义务的触发状态。 -/
@[legal_model] def safeguards : LegalModel (Procedure → Option Exposure → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 39, "1"⟩,
       "县级以上的各级人民代表大会代表，非经本级人民代表大会主席团许可，在本级人民代表大会闭会期间，非经本级人民代表大会常务委员会许可，不受逮捕或者刑事审判。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_02_023", "2025-03-12", 39, "2"⟩,
       "对县级以上的各级人民代表大会代表，如果采取法律规定的其他限制人身自由的措施，应当经该级人民代表大会主席团或者人民代表大会常务委员会许可。"⟩, .relatedProvision, "其他限制依第二款的机关选择。"⟩,
       ⟨⟨⟨.registered "cn_02_023", "2025-03-12", 39, "4"⟩,
       "乡、民族乡、镇的人民代表大会代表，如果被逮捕、受刑事审判、或者被采取法律规定的其他限制人身自由的措施，执行机关应当立即报告乡、民族乡、镇的人民代表大会。"⟩, .relatedProvision, "乡级检查执行机关立即报告。"⟩]
     conclusion := "逮捕或刑事审判按会期选许可机关，其他限制按第二款核任一许可。乡级查立即报告及渠道效力。"
     scopeNote := "只核对应手续，不决定措施是否合法。第四款不自行指定闭会时代收人。"
     externalFacts := ["层级、会期、措施、两机关许可、报告是否立即、渠道能否代表乡级人大接收。"] },
   fun p exposure =>
     match p.countyPlus, exposure with
     | .established, some e =>
       let ok := if proceedings.expected.contains e then
                   match p.inSession with
                   | .established => p.presidium
                   | .negated => p.standing
                   | .undetermined => .undetermined
                 else if restraints.expected.contains e then p.presidium.or p.standing
                 else .undetermined
       (ok, .negated)
     | .negated, some e =>
       let due := FactStatus.ofBool (townshipCases.expected.contains e)
       ((due.and p.immediate).and p.recognizedTownshipChannel, due)
     | _, _ => (.undetermined, .undetermined)⟩

theorem permission_switch (p : Procedure) (e : Exposure) (h : e ≠ .otherRestraint) :
    (safeguards.expected {p with countyPlus := .established, inSession := .established}
      (some e)).1 = p.presidium ∧
    (safeguards.expected {p with countyPlus := .established, inSession := .negated}
      (some e)).1 = p.standing := by
  cases e <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem other_permission (p : Procedure) :
    safeguards.expected {p with countyPlus := .established} (some .otherRestraint) =
      (p.presidium.or p.standing, .negated) := by rfl

/-- 固定闭会、已立即报送。仅改变接收渠道的核定结果，义务本身始终成立。 -/
theorem recess_channel (p : Procedure) (e : Exposure) (c : FactStatus) :
    safeguards.expected {p with
      countyPlus := .negated, inSession := .negated, immediate := .established, recognizedTownshipChannel := c} (some e) =
      (c, .established) := by
  cases e <;> cases c <;> rfl

theorem incomplete_procedure (p : Procedure) (e : Option Exposure) :
    safeguards.expected p none = (.undetermined, .undetermined) ∧
    safeguards.expected {p with countyPlus := .undetermined} e =
      (.undetermined, .undetermined) := by
  cases p with
  | mk level _ _ _ _ _ => cases level <;> cases e <;> exact ⟨rfl, rfl⟩

/-- 县级以上代表。第一项为执行拘留机关的立即报告义务，第二项核对立即性和去向。 -/
@[legal_model] def caughtInAct :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 39, "1"⟩,
       "如果因为是现行犯被拘留，执行拘留的机关应当立即向该级人民代表大会主席团或者人民代表大会常务委员会报告。"⟩
     methods := [.literal]
     conclusion := "因现行犯被拘留即触发立即报告，去向为该级主席团或常委会。"
     scopeNote := "限县级以上代表。不推定已获逮捕许可，不设小时数。"
     externalFacts := ["是否因现行犯被拘留、是否立即、是否报主席团、是否报常委会。"] },
   fun detained immediate presidium standing =>
     (detained, detained.and (immediate.and (presidium.or standing)))⟩

example (p s : FactStatus) :
    caughtInAct.expected .established .negated p s = (.established, .negated) := by rfl

theorem immediate_report (d i p s : FactStatus) :
    (caughtInAct.expected d i p s).2 = .established ↔
      d = .established ∧ i = .established ∧ (p = .established ∨ s = .established) := by
  cases d <;> cases i <;> cases p <;> cases s <;> decide

/-- 代表所在单位的时间保障。第二个事实是实际参加统一组织和安排的履职活动。 -/
@[legal_model] def timeOff : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 40, "1"⟩,
       "代表在本级人民代表大会闭会期间，参加统一组织和安排的代表履职活动，代表所在单位必须给予时间保障。"⟩
     methods := [.literal]
     conclusion := "本级闭会与参加统一组织和安排的履职活动须同时成立。"
     scopeNote := "只判本条时间保障，不排除其他依据。"
     externalFacts := ["本级闭会、实际参加符合组织安排条件的活动。"] },
   fun recess participation => recess.and participation⟩

/-- 已核实有所在单位的代表。第二个事实指单位实际按正常出勤对待并保障工资和其他待遇。 -/
@[legal_model] def pay : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 41, "1"⟩,
       "代表依法执行代表职务，其所在单位按正常出勤对待，享受所在单位的工资和其他待遇。"⟩
     methods := [.literal]
     conclusion := "依法履职即有正常出勤和工资等待遇保障，另查应保障而未兑现。"
     scopeNote := "不以闭会或统一组织为附加条件。"
     externalFacts := ["依法履职、单位是否落实全部待遇。"] },
   fun lawful honored => (lawful, lawful.and honored.not)⟩

@[legal_model] def subsidy : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 41, "2"⟩,
       "无固定工资收入的代表依法执行代表职务，根据实际情况由本级财政给予适当补贴。"⟩
     methods := [.literal]
     conclusion := "依法履职且无固定工资收入时由本级财政视实际情况给予适当补贴。"
     scopeNote := "不计算金额，不以是否有单位推定工资收入。"
     externalFacts := ["依法履职、是否有固定工资收入。"] },
   fun lawful fixedWage => lawful.and fixedWage.not⟩

example (l : FactStatus) : pay.expected l .negated = (l, l) := by cases l <;> rfl

theorem recess_activity (r a : FactStatus) :
    timeOff.expected r a = .established ↔ r = .established ∧ a = .established := by
  cases r <;> cases a <;> decide

theorem pay_without_recess (a h : FactStatus) :
    timeOff.expected .negated a = .negated ∧
    pay.expected .established h = (.established, h.not) := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem subsidy_condition (l f : FactStatus) :
    subsidy.expected l f = .established ↔ l = .established ∧ f = .negated := by
  cases l <;> cases f <;> decide

/-- 因健康等特殊原因不能出席时，分别核对请假义务与是否已按规定请假。 -/
@[legal_model] def leaveRequest : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 13, "1"⟩,
       "代表因健康等特殊原因不能出席会议的，应当按照规定请假。"⟩
     methods := [.literal]
     conclusion := "特殊原因导致不能出席时须按规定请假。第二项表示有此义务而未按规定请假。"
     scopeNote := "不从申请推定批准。"
     externalFacts := ["因特殊原因不能出席、已按规定请假。"] },
   fun unable filed => (unable, unable.and filed.not)⟩

theorem leave_omission (u f : FactStatus) :
    (leaveRequest.expected u f).2 = .established ↔ u = .established ∧ f = .negated := by
  cases u <;> cases f <;> decide

/-- 同一任期内本级人大会议逐次记录。即使是否缺席尚待核实也可纳入。 -/
@[legal_model] structure Attendance where
  absent : FactStatus
  approved : FactStatus

@[legal_model] def absenceGround : LegalModel (List Attendance → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_023", "2025-03-12", 62, "1.3"⟩,
       "（三）未经批准两次不出席本级人民代表大会会议的；"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_02_023", "2025-03-12", 62, "1"⟩,
       "代表有下列情形之一的，其代表资格终止："⟩, .relatedProvision, "该项属于资格终止事由。"⟩,
       ⟨leaveRequest.reading.source, .relatedProvision, "请假与获批分开核对。"⟩]
     conclusion := "已确认两次未经批准缺席即达门槛。即使待核记录全计仍不足两次才否定该项。"
     scopeNote := "不要求连续，不判断其他终止事由、公告或暂时停止执行职务。"
     assumptions := ["以同一任期本级大会各次会议为单位，清单完整且不重复，不按会议天数计。"]
     externalFacts := ["是否缺席、是否获准；冲突的记录须按相应事实未决输入。"] },
   fun history =>
     let misses := history.map (fun a => a.absent.and a.approved.not)
     if 2 ≤ (misses.filter (· == .established)).length then .established
     else if (misses.filter (· != .negated)).length < 2 then .negated
     else .undetermined⟩

theorem second_meeting (a b : Attendance) :
    absenceGround.expected [a,b] =
      (a.absent.and a.approved.not).and (b.absent.and b.approved.not) := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨u,v⟩
  cases x <;> cases y <;> cases u <;> cases v <;> decide

theorem two_confirmed (rest : List Attendance) :
    absenceGround.expected (⟨.established,.negated⟩ :: ⟨.established,.negated⟩ :: rest) =
      .established := by
  simp [absenceGround, FactStatus.and, FactStatus.not]

/-- 首次已确认，第二次按规定请假。批准未明时既不能算足两次，也不能排除。 -/
theorem filing_is_not_approval (approval : FactStatus) :
    leaveRequest.expected .established .established = (.established, .negated) ∧
    absenceGround.expected [⟨.established,.negated⟩, ⟨.established,approval⟩] =
      approval.not := by
  cases approval <;> decide

theorem single_meeting (a : Attendance) : absenceGround.expected [a] = .negated := by
  rcases a with ⟨x,y⟩
  cases x <;> cases y <;> decide

example : absenceGround.expected [] = .negated ∧
    absenceGround.expected [⟨.established,.negated⟩, ⟨.established,.established⟩,
      ⟨.established,.negated⟩] = .established := by decide

-- 法源定位回归。改错条号不改变计算值，单靠结果测试无法检出。
example :
    [endDeliberation.reading.source,
     interpellation.reading.source,
     renewedAnswer.reading.source,
     protectedActs.reading.source,
     immunity.reading.source,
     proceedings.reading.source,
     restraints.reading.source,
     townshipCases.reading.source,
     safeguards.reading.source,
     caughtInAct.reading.source,
     timeOff.reading.source,
     pay.reading.source,
     subsidy.reading.source,
     leaveRequest.reading.source,
     absenceGround.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(15, "3"),
     (20, "1"),
     (20, "5"),
     (38, "1"),
     (38, "1"),
     (39, "1"),
     (39, "2"),
     (39, "4"),
     (39, "1"),
     (39, "1"),
     (40, "1"),
     (41, "1"),
     (41, "2"),
     (13, "1"),
     (62, "1.3")] := by decide

example : (safeguards.reading.supporting ++ absenceGround.reading.supporting).map
    (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
    [(39, "2"), (39, "4"), (62, "1"), (13, "1")] := by decide

end CnLaw.Semantics.Deputies.Duties
