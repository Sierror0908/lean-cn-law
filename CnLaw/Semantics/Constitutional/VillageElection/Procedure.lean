import CnLaw.Semantics.Constitutional.GrassrootsAutonomy.Organizations
import CnLaw.Kernel.VotingThreshold

/-!
# 《中华人民共和国村民委员会组织法》2025年第二次修正，2026-01-01施行
第15–20、22、23、25、26条。先查退出、登记和期限，再查提名、投票、
职务变动和村民会议。只判明示的分项条件，不签发选举或决议效力结论。
日数为各起算点依法核定的非负间隔，人数为同次同口径统计。
https://gdkfq.ezhou.gov.cn/gk/zc/qtzdgkwj/202610/t20261013_786930.html
-/

namespace CnLaw.Semantics.VillageElection
open CnLaw CnLaw.Organization CnLaw.VotingThreshold
open CnLaw.Semantics.GrassrootsAutonomy CnLaw.Semantics.Constitution.LocalOrgans

@[legal_auxiliary "把缺失数值保留为未定，供各独立计数共用"]
def measured (test : Nat → Bool) : Option Nat → FactStatus
  | none => .undetermined
  | some n => .ofBool (test n)

@[legal_auxiliary "三值析取的成立条件，供多项证明化简"]
private theorem eitherFact (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model] def withdrawal : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := villagersFamily.source .amended2025 15 "3" "村民选举委员会成员或者其近亲属被提名为村民委员会成员候选人的，应当退出村民选举委员会。"
     methods := [.literal]
     conclusion := "本人或近亲属被提名任一即触发选举委员会成员退出义务。"
     scopeNote := "非成员不判断。无需等到当选。"
     externalFacts := ["成员身份、本人及近亲属被提名事实。"] },
   fun member self kin => if member = .established then self.or kin else .undetermined⟩

theorem withdrawal_iff (m s k : FactStatus) :
    withdrawal.expected m s k = .established ↔
      m = .established ∧ (s = .established ∨ k = .established) := by
  cases m <;> cases s <;> cases k <;> decide

/-! ## 第16条。按项登记，另核跨地参加禁令。 -/

@[legal_model, legal_non_action] inductive Group where
  | residentLocal | absentLocal | nonlocal
  deriving DecidableEq, Repr

@[legal_model] def groups : LegalModel (List Group) :=
  ⟨{ source := villagersFamily.source .amended2025 16 "2" "村民委员会选举前，应当对下列人员进行登记，列入参加选举的村民名单："
     supporting := [⟨villagersFamily.source .amended2025 16 "2.1" "（一）户籍在本村并且在本村居住的村民；", .relatedProvision, "本村户籍且居住。"⟩,
       ⟨villagersFamily.source .amended2025 16 "2.2" "（二）户籍在本村，不在本村居住，本人表示参加选举的村民；", .relatedProvision, "户籍在村、居住在外。"⟩,
       ⟨villagersFamily.source .amended2025 16 "2.3" "（三）户籍不在本村，在本村居住或者从事村务工作一年以上，本人申请参加选举，并且经村民会议或者村民代表会议同意参加选举的公民。", .relatedProvision, "非本村户籍申请。"⟩]
     methods := [.literal]
     conclusion := "依户籍与居住区分三项，各自核查附加条件。"
     scopeNote := "限选前名单。" }, [.residentLocal, .absentLocal, .nonlocal]⟩

@[legal_model] def groupMapping : LegalModel.EnumerationMapping groups :=
  { entries := [("户籍在本村并且在本村居住的村民", [.residentLocal]),
      ("户籍在本村，不在本村居住，本人表示参加选举的村民", [.absentLocal]),
      ("户籍不在本村", [.nonlocal])] }

@[legal_model] def franchise : LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := villagersFamily.source .amended2025 16 "1" "年满十八周岁的村民，不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限，都有选举权和被选举权；但是，依照法律被剥夺政治权利的人除外。"
     methods := [.literal]
     conclusion := "满十八周岁且未依法被剥夺政治权利。"
     scopeNote := "仅核对年龄和除外条件。"
     externalFacts := ["已满周岁数、依法剥夺政治权利的状态。"] },
   fun age deprived => (measured (fun n => decide (18 ≤ n)) age).and deprived.not⟩

theorem age_boundary (n : Nat) (d : FactStatus) :
    (franchise.expected (some n) d = .established ↔ n ≥ 18 ∧ d = .negated) ∧
    (franchise.expected none d = .undetermined ↔ d ≠ .established) := by
  cases d <;> by_cases h : 18 ≤ n <;> simp [franchise, measured, h, FactStatus.ofBool] <;> decide

/-- 已核定所属项。居住年数只在非本村户籍且实际居住时使用，0表示尚未满一年。
工作年数0含未从事村务。两个会议同意事实各自取证。 -/
@[legal_model] structure Entry where
  group : Option Group
  age : Option Nat
  deprived : FactStatus
  declared : FactStatus
  nonlocalResides : FactStatus
  yearsResident : Option Nat
  yearsWorking : Option Nat
  applied : FactStatus
  assembly : FactStatus
  delegates : FactStatus

@[legal_model] def listing : LegalModel (FactStatus → Entry → FactStatus) :=
  ⟨{ source := groups.reading.source
     supporting := groups.reading.supporting ++
       [⟨franchise.reading.source, .relatedProvision, "选举权的一般条件。"⟩]
     methods := [.literal, .systematic]
     conclusion := "本村在住者无须表态，外住者须表态。非本村户籍申请者须满足联系条件、申请和会议同意。"
     scopeNote := "只核入列条件。第一参数表示一年限制是否同时修饰居住，未核时仅取两读法共同结论。"
     externalFacts := ["所属项含户籍和相应身份，非本村户籍另核居住、村务工作年限及申请和同意。"] },
   fun both e =>
     let eligible := franchise.expected e.age e.deprived
     match e.group with
     | none => .undetermined
     | some .residentLocal => eligible
     | some .absentLocal => eligible.and e.declared
     | some .nonlocal =>
       let year := fun t => measured (fun n => decide (1 ≤ n)) t
       let residence := e.nonlocalResides.and (both.not.or (year e.yearsResident))
       FactStatus.all [eligible, residence.or (year e.yearsWorking), e.applied,
         e.assembly.or e.delegates]⟩

theorem local_routes (b : FactStatus) (e : Entry) :
    listing.expected b {e with group := some .residentLocal} = franchise.expected e.age e.deprived ∧
    listing.expected b {e with group := some .absentLocal} =
      (franchise.expected e.age e.deprived).and e.declared ∧
    listing.expected b {e with group := none} = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem short_residence (age : Nat) (h : 18 ≤ age) (d : FactStatus) :
    let e : Entry := ⟨some .nonlocal, some age, .negated, d, .established,
      some 0, some 0, .established, .negated, .established⟩
    listing.expected .established e = .negated ∧ listing.expected .negated e = .established ∧
    listing.expected .undetermined e = .undetermined := by
  simp [listing, franchise, measured, h] <;> decide

/-- 两个文义假设只作对照，不预设有权解释已经采纳。 -/
example : Interpretation.DisagreeOn (fun e : Entry => e.group = some .nonlocal)
    (fun e => listing.expected .established e = .established)
    (fun e => listing.expected .negated e = .established) := by
  refine ⟨⟨some .nonlocal, some 18, .negated, .negated, .established, some 0,
    some 0, .established, .negated, .established⟩, rfl, ?_⟩
  decide

theorem work_year (n : Nat) (b : FactStatus) :
    let e : Entry := ⟨some .nonlocal, some 18, .negated, .negated, .negated,
      none, some n, .established, .established, .negated⟩
    (listing.expected b e = .established ↔ 1 ≤ n) ∧
      listing.expected b {e with yearsWorking := none} = .undetermined := by
  cases b <;> by_cases h : 1 ≤ n <;> simp [listing, measured, h] <;> decide

@[legal_model] def barredElsewhere : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := villagersFamily.source .amended2025 16 "3" "已在户籍所在村或者居住村登记参加选举的村民，不得再参加其他地方村民委员会的选举。"
     methods := [.literal]
     conclusion := "已在户籍村或居住村登记即禁止再参加其他地方的选举。"
     scopeNote := "查询地点须为其他地方。不推断重复登记的处理方式。"
     externalFacts := ["两地登记情况。"] }, FactStatus.or⟩

theorem prior_registration (home living : FactStatus) :
    barredElsewhere.expected home living = .negated ↔ home = .negated ∧ living = .negated :=
  FactStatus.or_eq_negated_iff _ _

/-! ## 第17条。分别检查三个时钟，收件时间不从申诉时间推定。 -/

@[legal_model] def deadlines :
    LegalModel (Option Nat → Option Nat → Option Nat → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := villagersFamily.source .amended2025 17 "2" "对登记参加选举的村民名单有异议的，应当自名单公布之日起五日内向村民选举委员会申诉，村民选举委员会应当自收到申诉之日起三日内作出处理决定，并公布处理结果。"
     supporting := [⟨villagersFamily.source .amended2025 17 "1" "登记参加选举的村民名单应当在选举日的二十日前由村民选举委员会公布。", .relatedProvision, "名单公布的最短提前量。"⟩]
     methods := [.literal, .systematic]
     conclusion := "公布至少提前二十日，申诉自公布起至第五日，决定自收件起至第三日。"
     scopeNote := "只核三段日数，不把决定期限延伸为另一个结果公布期限。"
     externalFacts := ["按适用起算规则核定的提前、申诉及处理日数。"] },
   fun lead appeal ruling =>
     (measured (fun n => decide (20 ≤ n)) lead, measured (fun n => decide (n ≤ 5)) appeal,
       measured (fun n => decide (n ≤ 3)) ruling)⟩

theorem deadlines_iff (l a r : Nat) :
    deadlines.expected (some l) (some a) (some r) = (.established, .established, .established) ↔
      19 < l ∧ a < 6 ∧ r < 4 := by
  simp [deadlines, measured, FactStatus.ofBool]
  split <;> split <;> split <;> simp_all <;> omega

theorem unknown_days (l a r : Option Nat) :
    let t := deadlines.expected l a r
    (t.1 = .undetermined ↔ l = none) ∧ (t.2.1 = .undetermined ↔ a = none) ∧
      (t.2.2 = .undetermined ↔ r = none) := by
  have aux (f : Nat → Bool) (x : Option Nat) : measured f x = .undetermined ↔ x = none := by
    cases x with
    | none => simp [measured]
    | some n => simp only [measured]; cases f n <;> simp [FactStatus.ofBool]
  simp only [deadlines, aux, and_self]

/-- 同一日尺度下，仅三个期限均满足仍不能消去收件间隔。 -/
theorem decision_margin (l a r lag : Nat)
    (h : deadlines.expected (some l) (some a) (some r) = (.established, .established, .established)) :
    a + lag + r + 12 ≤ l + lag ∧ (lag < 12 → a + lag + r < l) := by
  rw [deadlines_iff] at h
  omega

/-! ## 第18条。推荐要求与明文禁止分开。 -/

@[legal_model, legal_non_action] inductive Bar where
  | expelled | criminalPenalty | clanOrGang | religionOrCult
  deriving Repr, DecidableEq

@[legal_model] def bars : LegalModel (List Bar) :=
  ⟨{ source := villagersFamily.source .amended2025 18 "1" "被开除中国共产党党籍，因犯罪受过刑事处罚，利用宗族或者黑恶势力从事非法活动，组织或者参加非法宗教活动或者邪教活动的，不得作为候选人。"
     methods := [.literal]
     conclusion := "四类禁止条件分别核实，任一成立即不得作为候选人。"
     scopeNote := "末两类各按原文的行为与对象组合认定。" },
   [.expelled, .criminalPenalty, .clanOrGang, .religionOrCult]⟩

@[legal_model] def barMapping : LegalModel.EnumerationMapping bars :=
  { entries := [("被开除中国共产党党籍", [.expelled]), ("因犯罪受过刑事处罚", [.criminalPenalty]),
      ("利用宗族或者黑恶势力从事非法活动", [.clanOrGang]),
      ("组织或者参加非法宗教活动或者邪教活动", [.religionOrCult])] }

/-- 第一个结果只判明文禁止，第二个核查推荐来源、正面要求与排除事由。 -/
@[legal_model] def nomination :
    LegalModel ((Bar → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := villagersFamily.source .amended2025 18 "1" "村民委员会成员候选人由村党组织或者登记参加选举的村民提名推荐。提名推荐候选人，应当从全体村民利益出发，推荐拥护中国共产党的领导、奉公守法、品行良好、公道正派、热心公益、具有一定文化水平和工作能力的村民为候选人。"
     supporting := [⟨bars.reading.source, .relatedProvision, "候选人禁入事由。"⟩]
     methods := [.literal]
     conclusion := "村党组织或登记村民提名均可。推荐要求欠缺本身不能推出明文禁止。"
     scopeNote := "限拟被推荐的村民，不判断完整被选举权或最终当选。"
     externalFacts := ["各禁止事由、两种提名来源、全体利益和全部正面推荐要求的综合核定。"] },
   fun facts party voters merits =>
     let clear := FactStatus.all (bars.expected.map fun b => (facts b).not)
     (clear.not, FactStatus.all [party.or voters, merits, clear])⟩

theorem veto (f : Bar → FactStatus) (p v m : FactStatus) (b : Bar) (h : f b = .established) :
    nomination.expected f p v m = (.established, .negated) := by
  have absorb (a : FactStatus) : a.and .negated = .negated := by cases a <;> rfl
  have zero (a : FactStatus) : FactStatus.negated.and a = .negated := by rfl
  have no : FactStatus.established.not = .negated := rfl
  cases b <;> simp [nomination, bars, FactStatus.all, h, no, absorb, zero] <;> rfl

example : nomination.expected (fun _ => .negated) .negated .established .established =
    (.negated, .established) := by decide
example : nomination.expected (fun _ => .undetermined) .established .negated .established =
    (.undetermined, .undetermined) := by decide

@[legal_auxiliary "将布尔测试的肯定结果化简为命题"]
private theorem confirmed (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-- 名额差额不取决于哪一位候选人受到禁止。 -/
@[legal_model] def excess : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := villagersFamily.source .amended2025 18 "1" "候选人的名额应当多于应选名额。"
     methods := [.literal]
     conclusion := "候选名额须严格多于应选名额。"
     scopeNote := "仅查差额，零应选名额时待核。"
     externalFacts := ["同轮应选名额与候选名额。"] },
   fun seats candidates =>
     if seats = 0 then .undetermined else .ofBool (decide (seats < candidates))⟩

example (s c : Nat) :
    (excess.expected s c = .established ↔ 0 < s ∧ s + 1 ≤ c) ∧
      excess.expected 0 c = .undetermined := by
  simp [excess]
  split <;> simp [confirmed] <;> omega

/-- 登记、实投人数、单名候选人票数或罢免赞成票。零投票不能通过第一关。 -/
@[legal_model] def majorities (registered turnout votes : Nat) : FactStatus × FactStatus :=
  if registered = 0 ∨ registered < turnout ∨ turnout < votes then (.undetermined, .undetermined)
  else
    let valid := strictHalf.meets turnout registered
    (.ofBool valid, .ofBool (valid && strictHalf.meets votes turnout))

@[legal_model] def firstBallot : LegalModel (Nat → Nat → Nat → FactStatus × FactStatus) :=
  ⟨{ source := villagersFamily.source .amended2025 18 "2" "选举村民委员会，有登记参加选举的村民过半数投票，选举有效；候选人获得参加投票的村民过半数的选票，始得当选。当选人数不足应选名额的，不足的名额另行选举。另行选举的，第一次投票未当选的人员得票多的为候选人，候选人以得票多的当选，但是所得票数不得少于已投选票总数的三分之一。"
     methods := [.literal]
     conclusion := "先以登记村民为基数查有效投票人数，再以投票村民为基数查候选人得票，两关均严格过半。"
     scopeNote := "第二项仅表示两关均通过，不分配席位。"
     externalFacts := ["登记人数、投票人数、该候选人票数。"] }, majorities⟩

theorem first_iff (n t y : Nat) :
    (firstBallot.expected n t y).2 = .established ↔
      y ≤ t ∧ t ≤ n ∧ n < 2*t ∧ t < 2*y := by
  simp [firstBallot, majorities, strictHalf, RatioThreshold.meets]
  split <;> simp [confirmed] <;> omega

theorem bad_tally (n t y : Nat) :
    firstBallot.expected n t y = (.undetermined, .undetermined) ↔
      n = 0 ∨ t > n ∨ y > t := by
  simp only [firstBallot, majorities]
  split
  · simp_all
  · cases strictHalf.meets t n <;> simp_all [FactStatus.ofBool]

theorem distinct_bases (k : Nat) (h : 0 < k) :
    firstBallot.expected (4*k) (2*k+1) (k+1) = (.established, .established) ∧
      2*(k+1) ≤ 4*k ∧ firstBallot.expected (4*k) (2*k) (2*k) = (.negated, .negated) := by
  simp [firstBallot, majorities, strictHalf, RatioThreshold.meets, show 4*k ≠ 0 by omega,
    show ¬4*k < 2*k+1 by omega, show ¬2*k+1 < k+1 by omega, show 4*k < 2*(2*k+1) by omega,
    show 2*k+1 < 2*(k+1) by omega, show ¬4*k < 2*k by omega, show ¬4*k < 2*(2*k) by omega,
    FactStatus.ofBool]
  omega

/-- 另行选举。按首次当选人数判断是否缺额，另核候选人来源、名次与选票下限。 -/
@[legal_model] def furtherBallot :
    LegalModel (Nat → Nat → FactStatus → FactStatus → Nat → Nat → FactStatus) :=
  ⟨{ source := firstBallot.reading.source
     methods := [.literal]
     conclusion := "缺额另选，从首次未当选者中按得票多确定候选人，再按得票多且不少于已投票数三分之一筛选。"
     scopeNote := "只查另选特有条件，不决定同票顺序或推定投票有效。"
     externalFacts := ["应选和已当选人数、首次落选者得票排序资格、本轮名次是否在缺额内、已投选票总数、个人票数。"] },
   fun seats filled pool ranked ballots votes =>
     if seats = 0 ∨ seats < filled ∨ ballots = 0 ∨ ballots < votes then .undetermined
     else FactStatus.all [.ofBool (decide (filled < seats)), pool, ranked,
       .ofBool (atLeastThird.meets votes ballots)]⟩

example (s b v : Nat) : furtherBallot.expected s s .established .established (b+1) v ≠
    .established := by
  simp [furtherBallot]
  split <;> simp [FactStatus.all, FactStatus.and_eq_established_iff, confirmed]

example (s f b v : Nat) (h : s = 0 ∨ s < f ∨ b = 0 ∨ b < v) (p r : FactStatus) :
    furtherBallot.expected s f p r b v = .undetermined := by simp [furtherBallot, h]

theorem further_iff (s f b v : Nat) (p r : FactStatus) :
    furtherBallot.expected s f p r b v = .established ↔
      f < s ∧ p = .established ∧ r = .established ∧ 0 < b ∧ v ≤ b ∧ b ≤ 3*v := by
  simp only [furtherBallot]
  split
  · simp; omega
  · simp [FactStatus.all, FactStatus.and_eq_established_iff, atLeastThird, RatioThreshold.meets,
      confirmed] <;> omega

/-! ## 第19条和第25条的联名、提议。两组各计，不能相加。 -/

@[legal_model] def eitherRatio (ratio : RatioThreshold) (n x reps y : Nat) : FactStatus :=
  if n < x ∨ reps < y then .undetermined
  else
    let left := if n = 0 then FactStatus.undetermined else .ofBool (ratio.meets x n)
    let right := if reps = 0 then FactStatus.undetermined else .ofBool (atLeastThird.meets y reps)
    left.or right

@[legal_model] def recallRequest : LegalModel (Nat → Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := villagersFamily.source .amended2025 19 "1" "本村五分之一以上有选举权的村民或者三分之一以上的村民代表联名，可以提出罢免村民委员会成员的要求，并说明要求罢免的理由。被提出罢免的村民委员会成员有权提出申辩意见。"
     methods := [.literal]
     conclusion := "有选举权村民中的五分之一或村民代表中的三分之一联名，均含本数。"
     scopeNote := "仅核联名比例，说明理由、成员申辩另查。"
     externalFacts := ["有选举权村民总数及联名数、村民代表总数及联名数。"] },
   eitherRatio ⟨1, 5, .atLeast⟩⟩

@[legal_model] def recallVote : LegalModel (Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := villagersFamily.source .amended2025 19 "2" "罢免村民委员会成员，须有登记参加选举的村民过半数投票，并须经投票的村民过半数通过。"
     methods := [.literal]
     conclusion := "登记村民过半投票且投票村民过半赞成。"
     scopeNote := "仅核罢免投票，不从提议人数推定通过。"
     externalFacts := ["登记人数、投票人数、赞成罢免人数。"] },
   fun n t y => (majorities n t y).2⟩

theorem recall_iff (n t y : Nat) :
    recallVote.expected n t y = .established ↔
      y ≤ t ∧ t ≤ n ∧ n < 2*t ∧ t < 2*y := first_iff n t y

/-! ## 第20、22、23条。辞职申请、自动终止与补选分开核对。 -/

@[legal_model, legal_non_action] inductive Forum where
  | assembly | delegates
  deriving DecidableEq, Repr

@[legal_model] def reviewBodies : LegalModel (List Forum) :=
  ⟨{ source := villagersFamily.source .amended2025 20 "1" "村民委员会成员可以向村民委员会提出辞职申请，其职务自村民会议或者村民代表会议审议通过之日起终止。"
     methods := [.literal]
     conclusion := "两种会议均可审议辞职。"
     scopeNote := "村民委员会是申请接收者。" }, [.assembly, .delegates]⟩

@[legal_model] def reviewMapping : LegalModel.EnumerationMapping reviewBodies :=
  { entries := [("村民会议", [.assembly]), ("村民代表会议", [.delegates])] }

@[legal_model] def resignation :
    LegalModel (FactStatus → FactStatus → (Forum → FactStatus) → FactStatus) :=
  ⟨{ source := reviewBodies.reading.source
     methods := [.literal]
     conclusion := "成员向村委会申请后，自任一法定会议审议通过之日起终止。"
     scopeNote := "以观察日为准。无申请却有通过记录时待核。"
     externalFacts := ["申请时成员身份、申请是否提出、截至观察日两会分别审议通过的事实。"] },
   fun member applied passed =>
     let approved := (passed .assembly).or (passed .delegates)
     if member ≠ .established ∨ (applied = .negated ∧ approved = .established) then .undetermined
     else applied.and approved⟩

example (m : FactStatus) : resignation.expected m .negated (fun _ => .established) =
    .undetermined := by cases m <;> decide

theorem resignation_iff (m a : FactStatus) (f : Forum → FactStatus) :
    resignation.expected m a f = .established ↔ m = .established ∧ a = .established ∧
      (f .assembly = .established ∨ f .delegates = .established) := by
  simp only [resignation, ← eitherFact]
  generalize (f .assembly).or (f .delegates) = o
  cases m <;> cases a <;> cases o <;> decide

@[legal_model] def automatic : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := villagersFamily.source .amended2025 22 "1" "村民委员会成员丧失行为能力或者被判处刑罚的，其职务自行终止。"
     methods := [.literal]
     conclusion := "成员丧失行为能力或被判处刑罚之一即自行终止。"
     scopeNote := "核对发生时的成员身份，不从曾受处罚推断任内发生。"
     externalFacts := ["成员身份及任内两项事由。"] },
   fun member lost sentenced => if member = .established then lost.or sentenced else .undetermined⟩

theorem automatic_iff (m l s : FactStatus) :
    automatic.expected m l s = .established ↔
      m = .established ∧ (l = .established ∨ s = .established) := by
  cases m <;> cases l <;> cases s <;> decide

@[legal_model] def replacementBodies : LegalModel (List Forum) :=
  ⟨{ source := villagersFamily.source .amended2025 23 "1" "村民委员会成员出缺，可以由村民会议或者村民代表会议进行补选。"
     methods := [.literal]
     conclusion := "成员出缺时，村民会议或村民代表会议均可进行补选。"
     scopeNote := "仅列补选主体。" }, [.assembly, .delegates]⟩

@[legal_model] def replacementMapping : LegalModel.EnumerationMapping replacementBodies :=
  { entries := [("村民会议", [.assembly]), ("村民代表会议", [.delegates])] }

/-- 输出补选权限条件和拟定届满点是否符合要求。以同一基准日起算的日序数表达。 -/
@[legal_model] def replacement :
    LegalModel (FactStatus → Option Forum → Nat → Nat → FactStatus × FactStatus) :=
  ⟨{ source := replacementBodies.reading.source
     supporting := [⟨villagersFamily.source .amended2025 23 "1" "补选程序参照本法第十八条的规定办理。补选的村民委员会成员的任期到本届村民委员会任期届满时止。", .relatedProvision, "补选程序的参照条款与任期终点。"⟩]
     methods := [.literal]
     conclusion := "有缺额且为两会之一才确认授权，拟定终点须与本届相同。"
     scopeNote := "主体不明或不属两会时不判断。无缺额时不评价任期。补选程序参照第十八条，不能直接套用另行选举票数。"
     externalFacts := ["成员出缺、补选主体、本届和拟定任期的终点。"] },
   fun vacancy body current proposed => match body with
   | none => (.undetermined, .undetermined)
   | some f =>
     if replacementBodies.expected.contains f then
       (vacancy, if vacancy = .established then .ofBool (current == proposed) else .undetermined)
     else (.undetermined, .undetermined)⟩

theorem replacement_iff (v : FactStatus) (f : Option Forum) (c p : Nat) :
    (replacement.expected v f c p = (.established, .established) ↔
      v = .established ∧ f ≠ none ∧ c = p) ∧
    replacement.expected v none c p = (.undetermined, .undetermined) := by
  cases f with
  | none => simp [replacement]
  | some b =>
    cases b <;> cases v <;> simp [replacement, replacementBodies, confirmed]

/-! ## 第25、26条。召集、通知和决议的普通门槛。 -/

@[legal_model] def conveners : LegalModel (List OrgType) :=
  ⟨{ source := villagersFamily.source .amended2025 25 "2" "村民会议由村民委员会召集。"
     methods := [.literal]
     conclusion := "村民委员会召集村民会议。"
     scopeNote := "引用宪法已登记的组织类别，不推断具体任职。" }, [villageCommitteeType]⟩

@[legal_model] def convenerMapping : LegalModel.EnumerationMapping conveners :=
  { entries := [("村民委员会", [villageCommitteeType])] }

@[legal_model, legal_organization_use] def convenerRefs : OrganizationReferences convenerMapping :=
  ⟨fun t => some (.organizationType t)⟩

@[legal_model] def proposal : LegalModel (Nat → Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := villagersFamily.source .amended2025 25 "2" "有十分之一以上的村民或者三分之一以上的村民代表提议，应当召集村民会议。"
     methods := [.literal]
     conclusion := "村民十分之一或代表三分之一以上提议即触发召集义务。"
     scopeNote := "仅核提议触发，不替代每年召开要求。"
     externalFacts := ["村民总数和提议数、代表总数和提议数。村民范围另核。"] },
   eitherRatio atLeastTenth⟩

example : convenerRefs.referent villageCommitteeType = some (.organizationType villageCommitteeType) := rfl

example (n x r y : Nat) (h : n < x ∨ r < y) :
    recallRequest.expected n x r y = .undetermined ∧ proposal.expected n x r y = .undetermined := by
  simp [recallRequest, proposal, eitherRatio, h]

theorem requests (n x r y : Nat) :
    (recallRequest.expected n x r y = .established ↔
      x ≤ n ∧ y ≤ r ∧ ((0 < n ∧ n ≤ 5*x) ∨ (0 < r ∧ r ≤ 3*y))) ∧
    (proposal.expected n x r y = .established ↔
      x ≤ n ∧ y ≤ r ∧ ((0 < n ∧ n ≤ 10*x) ∨ (0 < r ∧ r ≤ 3*y))) := by
  by_cases hn : n = 0 <;> by_cases hr : r = 0 <;>
    simp [recallRequest, proposal, eitherRatio, atLeastThird, atLeastTenth, RatioThreshold.meets,
      hn, hr] <;> split <;> simp [eitherFact, confirmed] <;> omega

@[legal_model] def notice : LegalModel (Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := villagersFamily.source .amended2025 25 "2" "召集村民会议，应当提前十日通知村民；遇有特殊情况的，可以临时通知村民。"
     methods := [.literal]
     conclusion := "常规提前至少十日，特殊情况可临时通知。"
     scopeNote := "核对已经采取的通知方式，不免除通知。"
     externalFacts := ["常规通知提前日数、特殊情况、实际临时通知。"] },
   fun lead special temporary =>
     (measured (fun n => decide (10 ≤ n)) lead).or (special.and temporary)⟩

example (s t : FactStatus) : notice.expected none s t ≠ .negated := by
  cases s <;> cases t <;> decide

theorem notice_iff (l : Option Nat) (s t : FactStatus) :
    notice.expected l s t = .established ↔
      (∃ n, l = some n ∧ 10 ≤ n) ∨ (s = .established ∧ t = .established) := by
  cases l <;> simp [notice, eitherFact, FactStatus.and_eq_established_iff, measured, confirmed]

/-- 成年村民与户各按自己的总数计；到会表决人数另计，不把两组相加。 -/
@[legal_model] structure Attendance where
  adults : Nat
  attendingAdults : Nat
  households : Nat
  represented : Nat
  present : Nat
  yes : Nat

@[legal_model] def resolution : LegalModel (FactStatus → Attendance → FactStatus) :=
  ⟨{ source := villagersFamily.source .amended2025 26 "1" "召开村民会议，应当有本村十八周岁以上村民的过半数，或者本村三分之二以上的户的代表参加，村民会议所作决定应当经到会人员的过半数通过。法律对召开村民会议及作出决定另有规定的，依照其规定。"
     supporting := [⟨villagersFamily.source .amended2025 25 "1" "村民会议由本村十八周岁以上的村民组成。", .relatedProvision, "成年村民的年龄界限。"⟩]
     methods := [.literal, .systematic]
     conclusion := "成年村民过半或户代表覆盖至少三分之二的户，再由到会人员过半数通过。"
     scopeNote := "首参为另有法律规定。存在或未排除特别规则时不下普通结论。"
     assumptions := ["按每个被代表户有一名独立到会代表统计，两组可以重叠。"]
     externalFacts := ["成年村民、户、到会人员及赞成数，另行规定的适用情况。"] },
   fun special a =>
     if special ≠ .negated ∨ a.adults = 0 ∨ a.households = 0 ∨
        a.adults < a.attendingAdults ∨ a.households < a.represented ∨
        a.present < a.attendingAdults ∨ a.present < a.represented ∨
        a.attendingAdults + a.represented < a.present ∨ a.present < a.yes then .undetermined
     else .ofBool ((strictHalf.meets a.attendingAdults a.adults ||
       atLeastTwoThirds.meets a.represented a.households) && strictHalf.meets a.yes a.present)⟩

theorem resolution_iff (s : FactStatus) (a : Attendance) :
    resolution.expected s a = .established ↔
      s = .negated ∧ 0 < a.adults ∧ 0 < a.households ∧ a.attendingAdults ≤ a.adults ∧
      a.represented ≤ a.households ∧ a.attendingAdults ≤ a.present ∧ a.represented ≤ a.present ∧
      a.present ≤ a.attendingAdults + a.represented ∧ a.yes ≤ a.present ∧
      (a.adults < 2*a.attendingAdults ∨ 2*a.households ≤ 3*a.represented) ∧ a.present < 2*a.yes := by
  cases s <;> simp [resolution, strictHalf, atLeastTwoThirds, RatioThreshold.meets]
  split
  · simp; omega
  · by_cases h : 2*a.households ≤ 3*a.represented <;> simp [confirmed, h] <;> omega

example (s : FactStatus) (a : Attendance) (h : s ≠ .negated ∨ a.present < a.yes) :
    resolution.expected s a = .undetermined := by
  simp only [resolution]
  split
  · rfl
  · simp_all
    omega

theorem alternative_quorums (k : Nat) (h : 0 < k) :
    resolution.expected .negated ⟨4*k, 2*k, 3*k, 2*k, 2*k, k+1⟩ = .established ∧
    resolution.expected .negated ⟨4*k, 2*k, 3*k, 2*k-1, 2*k, k+1⟩ ≠ .established ∧
    resolution.expected .negated ⟨4*k, 2*k+1, 3*k, 2*k-1, 2*k+1, k+1⟩ = .established ∧
    resolution.expected .negated ⟨4*k, 2*k, 3*k, 2*k, 2*k, k⟩ ≠ .established := by
  simp [resolution_iff]
  omega

/-! ## 条文重排回归。分别固定修正后的条号与列项位置。 -/

example :
    [withdrawal.reading.source, groups.reading.source, franchise.reading.source,
     barredElsewhere.reading.source, deadlines.reading.source, bars.reading.source,
     firstBallot.reading.source, recallRequest.reading.source, recallVote.reading.source,
     reviewBodies.reading.source, automatic.reading.source, replacementBodies.reading.source,
     conveners.reading.source, resolution.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(15,"3"), (16,"2"), (16,"1"), (16,"3"), (17,"2"), (18,"1"), (18,"2"),
     (19,"1"), (19,"2"), (20,"1"), (22,"1"), (23,"1"), (25,"2"), (26,"1")] := by decide

example :
    (groups.reading.supporting ++ deadlines.reading.supporting ++ resolution.reading.supporting).map
      (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
    [(16,"2.1"), (16,"2.2"), (16,"2.3"), (17,"1"), (25,"1")] := by decide

end CnLaw.Semantics.VillageElection
