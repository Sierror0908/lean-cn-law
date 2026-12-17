import CnLaw.Semantics.Constitutional.LocalOrganization.DispatchedOrgans
import CnLaw.Kernel.VotingThreshold

/-!
# 《中华人民共和国地方各级人民代表大会和地方各级人民政府组织法》会议人数与程序
2022 年 3 月 11 日第六次修正，3 月 12 日施行。全国人大常委会公报 2022 年第 2 号
https://wb.flk.npc.gov.cn/flfg/PDF/44f2b4433377411b91c4ea4e29ef34df.pdf

第14、25、51条先分开提议、出席与赞成。第22、24、26、31条核代表联名及后续步骤。
人数均指本级有资格的不同人员。缺证、身份不符或记录自相矛盾时不推断程序有效。
-/

namespace CnLaw.Semantics.LocalOrganization.SessionThresholds
open CnLaw CnLaw.Organization CnLaw.VotingThreshold

/-- 纯计数检查。分母与部分以一对提交，未核定完整记录时传 none。 -/
@[legal_auxiliary "校验部分与总体并调用内核的精确比例比较"]
def proportion (r : RatioThreshold) : Option (Nat × Nat) → FactStatus
  | none => .undetermined
  | some (n, k) =>
    if n = 0 ∨ n < k then .undetermined else if r.meets k n then .established else .negated

@[legal_model] def extraordinary : LegalModel (FactStatus → Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 14 "3"
        "县级以上的地方各级人民代表大会常务委员会或者乡、民族乡、镇的人民代表大会主席团认为必要，或者经过五分之一以上代表提议，可以临时召集本级人民代表大会会议。"
     methods := [.literal]
     conclusion := "法定机关认为必要和代表提议是独立事由。五分之一以上包含本数。"
     scopeNote := "仅核可以临时召集的事由，不判断已决定召开或出席足数。"
     externalFacts := ["县级以上本级常委会或乡级本级主席团是否认为必要。全体代表数及提议人数。"] },
   fun need counts => need.or (proportion ⟨1, 5, .atLeast⟩ counts)⟩

theorem proposal_threshold (n k : Nat) (hn : 0 < n) (hk : k ≤ n) :
    extraordinary.expected .negated (some (n,k)) = .established ↔ (n + 4) / 5 ≤ k := by
  by_cases h : n ≤ 5*k <;>
    simp [extraordinary, proportion, RatioThreshold.meets, FactStatus.or,
      Nat.ne_of_gt hn, Nat.not_lt.mpr hk, h] <;> omega

theorem necessity_suffices (c : Option (Nat × Nat)) :
    extraordinary.expected .established c = .established := by rfl

theorem independent_ground (need : FactStatus) (n k : Nat) (bad : n = 0 ∨ n < k) :
    extraordinary.expected need none = (if need = .established then .established else .undetermined) ∧
    extraordinary.expected need (some (n,k)) = extraordinary.expected need none := by
  cases need <;> simp [extraordinary, proportion, bad, FactStatus.or]

@[legal_model] def attendance : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 14 "4"
        "地方各级人民代表大会会议有三分之二以上的代表出席，始得举行。"
     methods := [.literal]
     conclusion := "三分之二以上以全体代表为基数，恰好达到即可。"
     scopeNote := "仅核本级大会举行的人数条件。" },
   proportion atLeastTwoThirds⟩

@[legal_model] def standingAttendance : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 51 "3"
        "常务委员会会议有常务委员会全体组成人员过半数出席，始得举行。"
     methods := [.literal]
     conclusion := "常委会出席人数须严格超过全体组成人员的一半。"
     scopeNote := "不计列席人员。" },
   proportion strictHalf⟩

/-- 依次核对出席与赞成。三元组为总数、出席数、赞成数。 -/
@[legal_auxiliary "将已绑定的出席检查与内核表决比例合成，拒绝赞成数超过出席数的记录"]
def tally (quorum : Option (Nat × Nat) → FactStatus) (ratio : RatioThreshold) :
    Option (Nat × Nat × Nat) → Option VoteOutcome
  | none => none
  | some (n,p,y) =>
    if p < y then none else
    match quorum (some (n,p)) with
    | .undetermined => none
    | .negated => some .quorumNotMet
    | .established => if ratio.meets y n then some .approved else some .rejected

@[legal_model] def plenary : LegalModel (Option (Nat × Nat × Nat) → Option VoteOutcome) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 25 "1"
        "地方各级人民代表大会进行选举和通过决议，以全体代表的过半数通过。"
     methods := [.literal]
     conclusion := "先核大会出席，再以全体代表为分母，赞成严格过半。"
     scopeNote := "选举只判单人票数门槛，未判当选。决议只查人数。"
     supporting := [⟨attendance.reading.source, .relatedProvision, "大会举行的出席条件。"⟩] },
   tally attendance.expected strictHalf⟩

@[legal_model] def standing : LegalModel (Option (Nat × Nat × Nat) → Option VoteOutcome) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 51 "4"
        "常务委员会的决议，由常务委员会以全体组成人员的过半数通过。"
     methods := [.literal]
     conclusion := "出席和赞成分别以全体组成人员为分母，均须严格过半。"
     scopeNote := "仅限本级常委会决议的人数条件。"
     supporting := [⟨standingAttendance.reading.source, .relatedProvision, "常委会举行的出席条件。"⟩] },
   tally standingAttendance.expected strictHalf⟩

theorem plenary_outcome (n p y : Nat) :
    plenary.expected (some (n,p,y)) =
      if n = 0 ∨ n < p ∨ p < y then none
      else if 3 * p < 2 * n then some .quorumNotMet
      else if n / 2 < y then some .approved else some .rejected := by
  by_cases bad : n = 0 ∨ n < p <;> by_cases q : 2*n ≤ 3*p <;>
    simp [plenary, attendance, tally, proportion, atLeastTwoThirds, strictHalf,
      RatioThreshold.meets, bad, q] <;>
    repeat' first | omega | rfl | split

theorem standing_outcome (n p y : Nat) :
    standing.expected (some (n,p,y)) =
      if n = 0 ∨ n < p ∨ p < y then none
      else if 2 * p ≤ n then some .quorumNotMet
      else if n / 2 < y then some .approved else some .rejected := by
  by_cases bad : n = 0 ∨ n < p <;> by_cases q : n < 2*p <;>
    simp [standing, standingAttendance, tally, proportion, strictHalf,
      RatioThreshold.meets, bad, q] <;>
    repeat' first | omega | rfl | split

theorem missing_counts (n p : Nat) (bad : n = 0 ∨ n < p) :
    attendance.expected (some (n,p)) = .undetermined ∧
    standingAttendance.expected (some (n,p)) = .undetermined ∧
    attendance.expected none = .undetermined ∧ standingAttendance.expected none = .undetermined ∧
    plenary.expected none = none ∧ standing.expected none = none := by
  simp [attendance, standingAttendance, proportion, bad, plenary, standing, tally]

/-- 恰有三分之二出席，半数全体赞成已是出席者多数，仍差一票。 -/
theorem present_majority_insufficient (k : Nat) (h : 0 < k) :
    4*k < 2*(3*k) ∧
    plenary.expected (some (6*k,4*k,3*k)) = some .rejected ∧
    plenary.expected (some (6*k,4*k,3*k+1)) = some .approved ∧
    plenary.expected (some (6*k,4*k-1,3*k)) = some .quorumNotMet := by
  simp only [plenary_outcome]
  repeat' first | omega | rfl | split | constructor

/-! ## 代表联名。仅核已确认属于本级代表的联名，不把机关提案套入人数规则。 -/

/-- 第26条第二款的四组代表，按法定层级归组，不凭地名中的“市”判断。 -/
@[legal_model, legal_non_action] inductive Tier where
  | provincial  -- 省、自治区、直辖市
  | prefectural -- 设区的市、自治州
  | county      -- 县级，包括不设区的市
  | township    -- 乡、民族乡、镇
  deriving DecidableEq

@[legal_model] def upperSignatures : LegalModel (List (Tier × Nat)) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 26 "2"
        "省、自治区、直辖市的人民代表大会代表三十人以上书面联名，设区的市和自治州的人民代表大会代表二十人以上书面联名，县级的人民代表大会代表十人以上书面联名"
     methods := [.literal]
     conclusion := "各组书面联名人数下限与代表层级逐一配对。"
     scopeNote := "只取县级以上代表联名提名的三组门槛。" },
   [(.provincial,30), (.prefectural,20), (.county,10)]⟩

@[legal_model] def upperTerms : LegalModel.EnumerationMapping upperSignatures :=
  { entries := [
      ("省、自治区、直辖市的人民代表大会代表三十人以上书面联名", [(.provincial,30)]),
      ("设区的市和自治州的人民代表大会代表二十人以上书面联名", [(.prefectural,20)]),
      ("县级的人民代表大会代表十人以上书面联名", [(.county,10)])] }

@[legal_model] def townSignatures : LegalModel (List (Tier × Nat)) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 26 "2"
        "乡、民族乡、镇的人民代表大会代表十人以上书面联名"
     methods := [.literal]
     conclusion := "乡级另列，十人含本数。"
     scopeNote := "限乡级本款所列职位。" },
   [(.township,10)]⟩

@[legal_model] def townTerms : LegalModel.EnumerationMapping townSignatures :=
  { entries := [("乡、民族乡、镇的人民代表大会代表十人以上书面联名", [(.township,10)])] }

/-- 固定人数下限，输入全体人数和其中联名人数。 -/
@[legal_auxiliary "对完整计数校验包含关系并比较给定下限"]
def minimumCount (bound : Nat) (other : FactStatus) : Option (Nat × Nat) → FactStatus
  | none => .undetermined
  | some (n,k) =>
    if n = 0 ∨ n < k then .undetermined else if bound ≤ k then other else .negated

@[legal_model] def nomination : LegalModel (Option Tier → Option (Nat × Nat) → FactStatus → FactStatus) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 26 "2"
        "省、自治区、直辖市的人民代表大会代表三十人以上书面联名，设区的市和自治州的人民代表大会代表二十人以上书面联名，县级的人民代表大会代表十人以上书面联名，可以提出本级人民代表大会常务委员会组成人员，人民政府领导人员，监察委员会主任，人民法院院长，人民检察院检察长的候选人。乡、民族乡、镇的人民代表大会代表十人以上书面联名，可以提出本级人民代表大会主席、副主席，人民政府领导人员的候选人。"
     methods := [.literal]
     conclusion := "按本级代表所属组别查联名人数下限，同时须为书面。"
     scopeNote := "仅核代表联合提名的形式与人数，不限制来自不同选区或选举单位。"
     externalFacts := ["本级及该级法定候选职位已核实，联名代表人数和书面形式分别核定。"] },
   fun tier counts written => Id.run do
     let some level := tier | return .undetermined
     let some bound := (upperSignatures.expected ++ townSignatures.expected).lookup level
       | return .undetermined
     return minimumCount bound written counts⟩

theorem nomination_threshold (l : Tier) (n k : Nat) (w : FactStatus)
    (hn : 0 < n) (hk : k ≤ n) :
    nomination.expected (some l) (some (n,k)) w = .established ↔
      (match l with
       | .provincial => 30
       | .prefectural => 20
       | .county | .township => 10) ≤ k ∧ w = .established := by
  cases l <;> dsimp [nomination, upperSignatures, townSignatures, List.lookup, Id.run,
    BEq.beq, decide, pure, Pure.pure] <;>
    simp [minimumCount, Nat.ne_of_gt hn, Nat.not_lt.mpr hk] <;>
    split <;> cases w <;> simp_all

@[legal_model] def withinSeats : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 26 "3"
        "主席团提名的候选人人数，每一代表与其他代表联合提名的候选人人数，均不得超过应选名额。"
     methods := [.literal]
     conclusion := "分别核主席团或每一代表参加联合提名的人数，不合并不同提名人的名单。"
     scopeNote := "输入应选名额及该提名人所提不同候选人数。零名额时不作选举判断。" },
   fun counts => match counts with
    | none | some (0,_) => .undetermined
    | some (s+1,c) => if c ≤ s+1 then .established else .negated⟩

example : nomination.expected (some .prefectural) (some (300,19)) .established = .negated ∧
    nomination.expected (some .prefectural) (some (300,20)) .undetermined = .undetermined ∧
    nomination.expected (some .prefectural) (some (300,21)) .established = .established := by
  decide

theorem nomination_limit (s c : Nat) :
    withinSeats.expected (some (s+1,c)) = .negated ↔ s+1 < c := by
  simp [withinSeats]

@[legal_model] def motion : LegalModel (Option Tier → Option (Nat × Nat) → FactStatus → FactStatus) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 22 "2"
        "县级以上的地方各级人民代表大会代表十人以上联名，乡、民族乡、镇的人民代表大会代表五人以上联名，可以向本级人民代表大会提出属于本级人民代表大会职权范围内的议案，由主席团决定是否列入大会议程，或者先交有关的专门委员会审议，提出是否列入大会议程的意见，再由主席团决定是否列入大会议程。"
     methods := [.literal]
     conclusion := "乡级五人，县级以上十人，均含本数，且议案须属本级职权。"
     scopeNote := "仅核代表提案。主席团决定是否列入议程，交专门委员会审议也不自动列入。" },
   fun tier counts competent => match tier with
    | none => .undetermined
    | some l => minimumCount (if l = .township then 5 else 10) competent counts⟩

@[legal_model] def withdrawal : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 22 "3"
        "列入会议议程的议案，在交付大会表决前，提案人要求撤回的，经主席团同意，会议对该项议案的审议即行终止。"
     methods := [.literal]
     conclusion := "列入议程后，提案人在交付表决前要求撤回且获主席团同意，即终止审议。"
     scopeNote := "只核这一终止事由。时间输入以撤回请求发生时为准。" },
   fun listed beforeVote request consent => ((listed.and beforeVote).and request).and consent⟩

theorem termination_iff (l b r c : FactStatus) :
    withdrawal.expected l b r c = .established ↔
      l = .established ∧ b = .established ∧ r = .established ∧ c = .established := by
  cases l <;> cases b <;> cases r <;> cases c <;> decide

@[legal_model] def interpellation : LegalModel (Option (Nat × Nat) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 24 "1"
        "地方各级人民代表大会举行会议的时候，代表十人以上联名可以书面提出对本级人民政府和它所属各工作部门以及监察委员会、人民法院、人民检察院的质询案。质询案必须写明质询对象、质询的问题和内容。"
     methods := [.literal]
     conclusion := "大会期间代表联名至少十人，并须书面写明对象、问题和内容。"
     scopeNote := "限定本级法定受质询机关，问题与内容合为一个完整性事实。答复另核。"
     externalFacts := ["会议期间及受质询机关资格已核实。书面、写明对象、写明问题和内容分别核定。"] },
   fun counts written named complete =>
     minimumCount 10 ((written.and named).and complete) counts⟩

theorem filings (l : Tier) (n k : Nat) (hn : 0 < n) (hk : k ≤ n)
    (power w target detail : FactStatus) :
    (motion.expected (some l) (some (n,k)) power = .established ↔
      (if l = .township then 5 else 10) ≤ k ∧ power = .established) ∧
    (interpellation.expected (some (n,k)) w target detail = .established ↔
      10 ≤ k ∧ w = .established ∧ target = .established ∧ detail = .established) := by
  constructor
  · cases l <;> simp [motion, minimumCount, Nat.ne_of_gt hn, Nat.not_lt.mpr hk] <;>
      split <;> cases power <;> simp_all
  · by_cases h : 10 ≤ k <;> cases w <;> cases target <;> cases detail <;>
      simp [interpellation, minimumCount, Nat.ne_of_gt hn, Nat.not_lt.mpr hk, h, FactStatus.and]

example : motion.expected (some .township) (some (60,5)) .established = .established ∧
    interpellation.expected (some (60,5)) .established .established .established = .negated := by
  decide

theorem incomplete_filings (l : Tier) (counts : Option (Nat × Nat)) (f g j : FactStatus)
    (bad : counts = none ∨ ∃ n k, counts = some (n,k) ∧ (n = 0 ∨ n < k)) :
    nomination.expected (some l) counts f = .undetermined ∧
    motion.expected (some l) counts f = .undetermined ∧
    interpellation.expected counts f g j = .undetermined := by
  rcases bad with rfl | ⟨n,k,rfl,h⟩
  · cases l <;> exact ⟨rfl,rfl,rfl⟩
  · cases l <;> dsimp [nomination, upperSignatures, townSignatures, List.lookup, Id.run,
      BEq.beq, decide, pure, Pure.pure, motion, interpellation] <;>
      simp [minimumCount, h]

theorem unresolved_inputs (c : Option (Nat × Nat)) (f : FactStatus) :
    nomination.expected none c f = .undetermined ∧ motion.expected none c f = .undetermined ∧
    withinSeats.expected none = .undetermined ∧
    (∀ k, withinSeats.expected (some (0,k)) = .undetermined) :=
  ⟨rfl,rfl,rfl,fun _ => rfl⟩

/-! ## 第31条。代表联名提出和主席团提议调查是两个不同的程序。 -/

@[legal_model] def upperRemoval : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 31 "1"
        "县级以上的地方各级人民代表大会举行会议的时候，主席团、常务委员会或者十分之一以上代表联名，可以提出对本级人民代表大会常务委员会组成人员、人民政府组成人员、监察委员会主任、人民法院院长、人民检察院检察长的罢免案，由主席团提请大会审议。"
     methods := [.literal]
     conclusion := "县级以上会议期间，代表联名达到全体代表的十分之一即满足人数要求。"
     scopeNote := "只算本款所列对象的代表联名，主席团、常委会另有提出权。" },
   proportion atLeastTenth⟩


@[legal_model] def townRemoval : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 31 "2"
        "乡、民族乡、镇的人民代表大会举行会议的时候，主席团或者五分之一以上代表联名，可以提出对人民代表大会主席、副主席，乡长、副乡长，镇长、副镇长的罢免案，由主席团提请大会审议。"
     methods := [.literal]
     conclusion := "乡级会议期间代表联名须达全体代表的五分之一，含本数。"
     scopeNote := "限本款所列乡级职务，主席团提出不走联名路径。" },
   proportion ⟨1,5,.atLeast⟩⟩


@[legal_model] def removalFiling : LegalModel (Option Tier → Option (Nat × Nat) → FactStatus → FactStatus) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 31 "3"
        "罢免案应当写明罢免理由。"
     methods := [.literal]
     conclusion := "按层级核代表联名人数，另须写明罢免理由。"
     scopeNote := "只判断这两项，未判断罢免成立或申辩程序。"
     supporting := [⟨upperRemoval.reading.source, .relatedProvision, "县级以上代表联名。"⟩,
                    ⟨townRemoval.reading.source, .relatedProvision, "乡级代表联名。"⟩]
     externalFacts := ["会议期间、本级代表身份和该层级适格罢免对象。"] },
   fun tier counts reasons => match tier with
    | none => .undetermined
    | some l =>
      let signatures := if l = .township then townRemoval.expected counts
                        else upperRemoval.expected counts
      match signatures with
      | .established => reasons
      | other => other⟩


theorem removal_threshold (l : Tier) (n k : Nat) (r : FactStatus) (hn : 0 < n) (hk : k ≤ n) :
    removalFiling.expected (some l) (some (n,k)) r = .established ↔
      (if l = .township then (n+4)/5 else (n+9)/10) ≤ k ∧ r = .established := by
  cases l <;> simp [removalFiling, upperRemoval, townRemoval, proportion, atLeastTenth,
    RatioThreshold.meets, Nat.ne_of_gt hn, Nat.not_lt.mpr hk] <;>
    split <;> simp_all <;> omega

theorem removal_unknown_level (c : Option (Nat × Nat)) (r : FactStatus) :
    removalFiling.expected none c r = .undetermined := by rfl

theorem removal_missing (l : Tier) (r : FactStatus) (n k : Nat) (bad : n = 0 ∨ n < k) :
    removalFiling.expected (some l) none r = .undetermined ∧
    removalFiling.expected (some l) (some (n,k)) r = .undetermined := by
  cases l <;> simp [removalFiling, upperRemoval, townRemoval, proportion, bad]

@[legal_model] def investigation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := localOrganizationFamily.source .amended2022 31 "5"
        "向县级以上的地方各级人民代表大会提出的罢免案，由主席团交会议审议后，提请全体会议表决；或者由主席团提议，经全体会议决定，组织调查委员会，由本级人民代表大会下次会议根据调查委员会的报告审议决定。"
     methods := [.literal]
     conclusion := "县级以上走调查路径，须主席团提议并经全体会议决定，才触发组织调查委员会及下次会议据报告审议决定的程序。"
     scopeNote := "只查转入调查的两项依据。未触发不能推定已经审议并提请全体会议表决。"
     externalFacts := ["主席团提议及全体会议就该提议作出同意决定。否认提议却确认同意该提议的记录待核。"] },
   fun proposed decided => match proposed, decided with
    | .negated, .established => .undetermined
    | p, d => p.and d⟩


theorem investigation_route (p d : FactStatus) :
    investigation.expected p d = .established ↔ p = .established ∧ d = .established := by
  cases p <;> cases d <;> decide

example : investigation.expected .negated .established = .undetermined := by decide

example : removalFiling.expected (some .county) (some (100,10)) .established = .established ∧
    removalFiling.expected (some .township) (some (100,10)) .established = .negated ∧
    investigation.expected .established .undetermined = .undetermined := by decide

-- 人数规则可能相同，仍须核对各自的条款位置，特别是大会与常委会的分母出处。
example : extraordinary.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 14 "3" := by decide
example : attendance.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 14 "4" := by decide
example : standingAttendance.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 51 "3" := by decide
example : plenary.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 25 "1" := by decide
example : standing.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 51 "4" := by decide
example : upperSignatures.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 26 "2" := by decide
example : townSignatures.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 26 "2" := by decide
example : nomination.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 26 "2" := by decide
example : withinSeats.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 26 "3" := by decide
example : motion.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 22 "2" := by decide
example : withdrawal.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 22 "3" := by decide
example : interpellation.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 24 "1" := by decide
example : upperRemoval.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 31 "1" := by decide
example : townRemoval.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 31 "2" := by decide
example : removalFiling.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 31 "3" := by decide
example : investigation.reading.source.provision =
    .fromFamily localOrganizationFamily .amended2022 31 "5" := by decide

end CnLaw.Semantics.LocalOrganization.SessionThresholds
