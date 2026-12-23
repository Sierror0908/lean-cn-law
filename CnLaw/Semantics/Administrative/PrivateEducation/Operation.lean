import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.VotingThreshold

/-!
# 《中华人民共和国民办教育促进法》正式设立、决策和资产使用
2018-12-29 修正文本第17至19、21、22、36至38条节选。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620261.html
校长聘解另据实施条例第26条第2款（2021-09-01 起）。
https://app.www.gov.cn/govdata/gov/202105/14/471349/article.html

按同一申请、名册、议案或资产分别核查。事实冲突按待核输入。
以下各项只核指定要件，不作整体批准、决议效力或处罚判断。
-/

namespace CnLaw.Semantics.PrivateEducation.Operation
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.VotingThreshold

@[legal_auxiliary "三值判断的适用域守卫，仅肯定的适用事实允许输出个案结论"]
private def scopedResult (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 已受理的正式申请。分别输出书面决定是否在可用期限内、是否已送达申请人。 -/
@[legal_model] def formalDecision :
    LegalModel (Ymd → Ymd → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 17, "1"⟩,
       "申请正式设立民办学校的，审批机关应当自受理之日起三个月内以书面形式作出是否批准的决定，并送达申请人；其中申请正式设立民办高等学校的，审批机关也可以自受理之日起六个月内以书面形式作出是否批准的决定，并送达申请人。"⟩
     methods := [.literal]
     conclusion := "三个月内各类均可，高校另可在六个月内作决定。送达独立核实。"
     scopeNote := "仅核审批机关作决定的原始月限与书面形式，另查送达事实，不推算送达期限。"
     assumptions := ["按受理日加日历月，无对应日取月末，含届满日。未调整顺延或不计入期间。"]
     externalFacts := ["受理日、决定日、是否民办高校、书面形式及送达事实。"] },
   fun start decision higher written served =>
     let timing := match start.addMonthsClamped? 3, start.addMonthsClamped? 6 with
       | some d₃, some d₆ =>
         if !decision.valid || decision.toOrdinal < start.toOrdinal then .undetermined
         else if decision.toOrdinal ≤ d₃.toOrdinal then written
         else if decision.toOrdinal ≤ d₆.toOrdinal then higher.and written
         else .negated
       | _, _ => FactStatus.undetermined
     (timing, served)⟩

/-- 全部有效日期按相对日序分段，涵盖两个届满日及其前后一天。 -/
theorem decision_windows (a b x y : Ymd) (h w s : FactStatus)
    (hx : a.addMonthsClamped? 3 = some x) (hy : a.addMonthsClamped? 6 = some y)
    (v : b.valid) (ord : a.toOrdinal ≤ b.toOrdinal) :
    formalDecision.expected a b h w s =
      (if b.toOrdinal < x.toOrdinal + 1 then w
       else if b.toOrdinal < y.toOrdinal + 1 then h.and w else .negated, s) := by
  simp [formalDecision, hx, hy, v, Nat.not_lt.mpr ord, Nat.lt_succ_iff]

theorem bad_dates (a b : Ymd) (h w s : FactStatus)
    (bad : a.valid = false ∨ b.valid = false ∨ b.toOrdinal < a.toOrdinal) :
    (formalDecision.expected a b h w s).1 = .undetermined := by
  rcases bad with ha | hb | ho
  · simp [formalDecision, Ymd.addMonthsClamped?, ha]
  · simp [formalDecision, Ymd.addMonthsClamped?, hb]; split <;> rfl
  · simp [formalDecision, Ymd.addMonthsClamped?, ho]; split <;> rfl

example : formalDecision.expected ⟨2024,8,31⟩ ⟨2025,2,28⟩ .established .established .negated =
    (.established, .negated) := by decide

/-- 已作正式设立决定。第一项按决定内容核履行，第二项在发证记录冲突时暂停结论。 -/
@[legal_model] def followUp :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 18, "1"⟩,
       "审批机关对批准正式设立的民办学校发给办学许可证。"⟩
     supporting := [⟨⟨⟨.registered "cn_04_040", "2018-12-29", 18, "2"⟩,
       "审批机关对不批准正式设立的，应当说明理由。"⟩, .relatedProvision, "拒绝时的义务。"⟩]
     methods := [.literal]
     conclusion := "决定内容选择后续义务，拒绝却发证的记录须核实。"
     scopeNote := "仅查审批机关在本次决定后的履行。"
     externalFacts := ["是否批准、是否发证、是否说明理由。"] },
   fun approved issued reasons => match approved with
     | .established => (issued, issued)
     | .negated => (reasons, if issued = .established then .undetermined else reasons)
     | .undetermined => (.undetermined, .undetermined)⟩

theorem follow_up_iff (a i r : FactStatus) :
    (followUp.expected a i r).1 = .established ↔
      (a = .established ∧ i = .established) ∨
      (a = .negated ∧ r = .established) := by
  cases a <;> cases i <;> cases r <;> decide

theorem inconsistent_refusal (r : FactStatus) :
    followUp.expected .negated .established r = (r, .undetermined) := by rfl

/-- 输出第19条但书的禁止是否命中。 -/
@[legal_model] def barred : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 19, "1"⟩,
       "但是，不得设立实施义务教育的营利性民办学校。"⟩
     methods := [.literal]
     conclusion := "营利性与实施义务教育须同时成立。"
     scopeNote := "仅核举办者设立方案的这项禁止，未命中不代表准予设立。"
     externalFacts := ["是否为举办者、是否营利、是否实施义务教育。"] },
   fun sponsor profit compulsory => scopedResult sponsor (profit.and compulsory)⟩

theorem prohibition_iff (s p c : FactStatus) :
    barred.expected s p c = .established ↔
      s = .established ∧ p = .established ∧ c = .established := by
  cases s <;> cases p <;> cases c <;> decide

theorem compulsory_pending (s : FactStatus) :
    barred.expected s .established .undetermined = .undetermined := by cases s <;> rfl

/-- 全体理事或董事逐人的已核教育教学年数。缺名册或年资未核时传 none。 -/
@[legal_model] def experience : LegalModel (Option (List Nat) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 21, "1"⟩,
       "其中三分之一以上的理事或者董事应当具有五年以上教育教学经验。"⟩
     methods := [.literal]
     conclusion := "逐人满五年才计入，以全体人数为分母，等于三分之一即达标。"
     scopeNote := "限学校理事会或董事会，空表无法计算比例。"
     externalFacts := ["同一时点完整、去重名册及逐人年资。"] },
   fun roster => match roster with
     | none | some [] => .undetermined
     | some (y :: ys) => .ofBool (atLeastThird.meets
         ((y :: ys).countP fun n => decide (5 ≤ n)) (ys.length + 1))⟩

@[legal_model] def composition : LegalModel (Option (List Nat) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 21, "2"⟩,
       "学校理事会或者董事会由五人以上组成"⟩
     supporting := [⟨experience.reading.source, .relatedProvision, "同一名册核经验比例。"⟩]
     methods := [.literal, .systematic]
     conclusion := "人数至少五人，且符合经验比例。"
     scopeNote := "只核两项数值要求，不核成员身份、负责人和备案。"
     externalFacts := ["完整名册及年资。"] },
   fun roster => match roster with
     | none => .undetermined
     | some ys => if ys.length < 5 then .negated else experience.expected roster⟩

theorem composition_iff (ys : List Nat) :
    composition.expected (some ys) = .established ↔
      5 ≤ ys.length ∧ ys.length ≤ 3 * (ys.filter fun n => decide (5 ≤ n)).length := by
  cases ys with
  | nil => decide
  | cons y ys =>
    simp only [composition, experience, List.length_cons, atLeastThird, RatioThreshold.meets,
      Nat.one_mul, List.countP_eq_length_filter]
    split
    · simp; omega
    · simp [FactStatus.ofBool]; split <;> simp_all <;> omega

theorem fifth_year (y : Nat) :
    composition.expected (some [5, y, 4, 0, 0]) = .established ↔ 5 ≤ y := by
  rw [composition_iff]
  by_cases h : 5 ≤ y <;> simp [h]

theorem missing_roster (r : Option (List Nat)) :
    composition.expected r = .undetermined ↔ r = none := by
  cases r with
  | none => decide
  | some ys =>
    cases ys with
    | nil => decide
    | cons y ys =>
      simp only [composition, experience]
      split <;> simp [FactStatus.ofBool] <;> split <;> decide

example : composition.expected (some [5,5,5,5]) = .negated := by decide
example : composition.expected (some [5,5,0,0,0,0]) = .established := by decide

/-- 校长聘任或解聘议案。按全体组成人员计票，不扣除缺席者。 -/
@[legal_model] def principalVote :
    LegalModel (FactStatus → Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 22, "1.1"⟩,
       "（一）聘任和解聘校长；"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_04_040", "2018-12-29", 22, "1"⟩,
         "学校理事会或者董事会行使下列职权"⟩, .relatedProvision, "本项职权的主体。"⟩,
       ⟨⟨⟨.pending "moj-61" "中华人民共和国民办教育促进法实施条例", "2021-09-01", 26, "2"⟩,
         "讨论下列重大事项，应当经2/3以上组成人员同意方可通过："⟩, .companionNorm, "表决分母与比例。"⟩,
       ⟨⟨⟨.pending "moj-61" "中华人民共和国民办教育促进法实施条例", "2021-09-01", 26, "2.2"⟩,
         "（二）聘任、解聘校长；"⟩, .companionNorm, "校长聘解属明列重大事项。"⟩]
     methods := [.literal, .systematic]
     conclusion := "学校理事会或董事会行使校长聘解权，至少全体三分之二同意才达到票数要求。"
     scopeNote := "自条例该版本施行起，仅核这两类机构的聘解表决。其他形式决策机构另查。"
     assumptions := ["同意者均计入参会人数，每人一票。"]
     externalFacts := ["是否学校理事会或董事会、全体人数、参会人数、同意人数。"] },
   fun board total present yes =>
     if total = 0 ∨ total < present ∨ present < yes then .undetermined
     else scopedResult board (.ofBool (atLeastTwoThirds.meets yes total))⟩

theorem vote_iff (b : FactStatus) (n p y : Nat) :
    principalVote.expected b n p y = .established ↔
      b = .established ∧ 0 < n ∧ y ≤ p ∧ p ≤ n ∧ (2 * n + 2) / 3 ≤ y := by
  by_cases hy : 2*n ≤ 3*y <;> cases b <;> simp [principalVote, scopedResult, FactStatus.ofBool, atLeastTwoThirds,
    RatioThreshold.meets, hy] <;> (try split) <;> (try simp_all) <;> omega

theorem vote_pending (b : FactStatus) (n p y : Nat) :
    principalVote.expected b n p y = .undetermined ↔
      b ≠ .established ∨ n = 0 ∨ p > n ∨ y > p := by
  cases b <;> simp [principalVote, scopedResult, FactStatus.ofBool] <;>
    repeat' split <;> simp_all <;> omega

/-- 六人及以上的三倍数名册，超过出席者三分之二仍可能差一票。 -/
theorem attendance_trap (k : Nat) (hk : 2 ≤ k) :
    2 * (3*k-2) < 3 * (2*k-1) ∧
    principalVote.expected .established (3*k) (3*k-2) (2*k-1) = .negated ∧
    principalVote.expected .established (3*k) (3*k) (2*k) = .established ∧
    principalVote.expected .established (3*k) (3*k) (2*k+1) = .established := by
  simp [principalVote, scopedResult, FactStatus.ofBool, atLeastTwoThirds, RatioThreshold.meets]
  refine ⟨by omega, ?_⟩
  simp [show 3*k ≠ 0 by omega,
    show ¬ 3*k < 3*k-2 by omega, show ¬ 3*k-2 < 2*k-1 by omega,
    show ¬ 3*k < 2*k by omega, show ¬ 3*k < 2*k+1 by omega,
    show ¬ 2*(3*k) ≤ 3*(2*k-1) by omega, show 2*(3*k) ≤ 3*(2*k) by omega,
    show 2*(3*k) ≤ 3*(2*k+1) by omega]

@[legal_model, legal_non_action] inductive Asset where
  | contribution | state | gift | accumulation
  deriving DecidableEq, Repr

@[legal_model] def assets : LegalModel (List Asset) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 36, "1"⟩,
       "举办者投入民办学校的资产、国有资产、受赠的财产以及办学积累"⟩
     methods := [.literal]
     conclusion := "四类均列入学校法人财产权范围，同一财产可能具多重属性。"
     scopeNote := "仅列本条明示资产类别。" },
   [.contribution, .state, .gift, .accumulation]⟩

@[legal_model] def assetTerms : LegalModel.EnumerationMapping assets :=
  { entries := [("举办者投入民办学校的资产", [.contribution]), ("国有资产", [.state]),
      ("受赠的财产", [.gift]), ("办学积累", [.accumulation])] }

/-- 对每一类分别核实归类事实。否定仅指四类均未命中。 -/
@[legal_model] def property : LegalModel (FactStatus → (Asset → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 36, "1"⟩,
       "民办学校对举办者投入民办学校的资产、国有资产、受赠的财产以及办学积累，享有法人财产权。"⟩
     methods := [.literal]
     conclusion := "任一明列类别成立即有本条法人财产权依据。"
     scopeNote := "不判断所有权转移或具体处分权限。"
     externalFacts := ["是否民办学校、同一资产分别是否属于四类。"] },
   fun school facts => scopedResult school ((assets.expected.map facts).foldr FactStatus.or .negated)⟩

theorem property_iff (s : FactStatus) (f : Asset → FactStatus) :
    property.expected s f = .established ↔
      s = .established ∧ ∃ a, f a = .established := by
  have hor (a b : FactStatus) : a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  cases s <;> simp [property, scopedResult, assets, hor]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨.contribution, h⟩
    · exact ⟨.state, h⟩
    · exact ⟨.gift, h⟩
    · exact ⟨.accumulation, h⟩
  · rintro ⟨a,h⟩
    cases a <;> simp [h]

/-- 第37条独立核查所有学校资产，不能用第36条分类不明排除保护。 -/
@[legal_model] def management : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 37, "1"⟩,
       "民办学校存续期间，所有资产由民办学校依法管理和使用，任何组织和个人不得侵占。"⟩
     methods := [.literal]
     conclusion := "存续中属于该校的资产由学校依法管理使用，受侵占禁止保护。"
     scopeNote := "只核本款适用条件，不认定侵占或终止后的财产归属。"
     externalFacts := ["是否民办学校、是否存续、是否该校资产。"] },
   fun school active own => scopedResult school (active.and own)⟩

theorem all_assets (s a o : FactStatus) :
    management.expected s a o = .established ↔
      s = .established ∧ a = .established ∧ o = .established := by
  cases s <;> cases a <;> cases o <;> decide

example : property.expected .established (fun _ => .undetermined) = .undetermined ∧
    management.expected .established .established .established = .established := by decide

@[legal_model, legal_non_action] inductive Factor where
  | cost | demand
  deriving DecidableEq, Repr

@[legal_model] def factors : LegalModel (List Factor) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 38, "1"⟩,
       "办学成本、市场需求"⟩
     methods := [.literal]
     conclusion := "提取等字前明示的两项，其他因素不在本表中。"
     scopeNote := "对收费项目和标准的共同考量，不封闭因素范围。" },
   [.cost, .demand]⟩

@[legal_model] def factorTerms : LegalModel.EnumerationMapping factors :=
  { entries := [("办学成本", [.cost]), ("市场需求", [.demand])] }

/-- 分别输出营利性学校的标准自主决定依据和第1款所核共同要求的履行情况。 -/
@[legal_model] def fees :
    LegalModel (FactStatus → FactStatus → (Factor → FactStatus) → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 38, "1"⟩,
       "民办学校收取费用的项目和标准根据办学成本、市场需求等因素确定，向社会公示，并接受有关主管部门的监督。"⟩
     supporting := [⟨⟨⟨.registered "cn_04_040", "2018-12-29", 38, "2"⟩,
       "营利性民办学校的收费标准，实行市场调节，由学校自主决定。"⟩,
       .relatedProvision, "仅营利性学校收费标准的自主决定依据。"⟩]
     methods := [.literal, .systematic]
     conclusion := "市场调节下自主定标准仍须遵守第一款。项目和标准均应公示。"
     scopeNote := "仅核明示因素与公示、接受监督，不穷尽其他因素或地方收费规则。"
     externalFacts := ["是否民办学校、是否营利、是否考虑成本及需求、项目和标准是否均公示、是否接受监督。"] },
   fun school profit considered published supervised =>
     (scopedResult school profit, scopedResult school
       (((FactStatus.all (factors.expected.map considered)).and published).and supervised))⟩

theorem fee_duties (s p : FactStatus) (f : Factor → FactStatus) (u v : FactStatus) :
    (fees.expected s p f u v).2 = .established ↔
      s = .established ∧ f .cost = .established ∧ f .demand = .established ∧
      u = .established ∧ v = .established := by
  cases s <;> simp [fees, factors, FactStatus.all, scopedResult, FactStatus.and_eq_established_iff, and_assoc]

theorem discretion_without_publication (f : Factor → FactStatus) (v : FactStatus) :
    fees.expected .established .established f .negated v = (.established, .negated) := by
  simp [fees, factors, scopedResult, FactStatus.all]
  cases f .cost <;> cases f .demand <;> cases v <;> rfl

/-- 核对各主引及配套依据的条款位置，防止条号错移而计算照常通过。 -/
example :
    ([formalDecision.reading.source, followUp.reading.source, barred.reading.source,
      experience.reading.source, composition.reading.source, principalVote.reading.source,
      assets.reading.source, property.reading.source, management.reading.source,
      factors.reading.source, fees.reading.source] ++
      (followUp.reading.supporting ++ principalVote.reading.supporting ++
       fees.reading.supporting).map (·.source)).map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(17,"1"), (18,"1"), (19,"1"), (21,"1"), (21,"2"), (22,"1.1"),
     (36,"1"), (36,"1"), (37,"1"), (38,"1"), (38,"1"), (18,"2"), (22,"1"),
     (26,"2"), (26,"2.2"), (38,"2")] := by decide

/-! ## NormVerify 逐条原文—规则机器对照投影（第17、18、19、21、22、36、37、38条） -/

/-- 第17条正式设立民办学校审批期限与书面送达程序。 -/
@[legal_model, legal_non_action] inductive Art17DecisionProc where
  | writtenDecisionAndService
  deriving DecidableEq, Repr

@[legal_model] def art17Scope : LegalModel (List Art17DecisionProc) :=
  ⟨formalDecision.reading, [.writtenDecisionAndService]⟩

@[legal_model] def art17Mapping : LegalModel.EnumerationMapping art17Scope :=
  art17Scope.mapSingle
    "申请正式设立民办学校的，审批机关应当自受理之日起三个月内以书面形式作出是否批准的决定，并送达申请人；其中申请正式设立民办高等学校的，审批机关也可以自受理之日起六个月内以书面形式作出是否批准的决定，并送达申请人"

@[norm_projection] def art17Projection : LegalModel.EnumerationProjection art17Scope :=
  art17Mapping.statement .procedure "审批机关"
    (decode := art17Mapping.decodeExact
      "自受理之日起三个月内以书面形式作出是否批准的决定并送达申请人；正式设立民办高等学校的，可以自受理之日起六个月内作出决定并送达"
      "申请正式设立民办学校的，审批机关应当自受理之日起三个月内以书面形式作出是否批准的决定，并送达申请人；其中申请正式设立民办高等学校的，审批机关也可以自受理之日起六个月内以书面形式作出是否批准的决定，并送达申请人")
    (prerequisites := ["申请正式设立民办学校"])
    (proceduralTiming := some "自受理之日起三个月内；民办高等学校六个月内")
    (quantityConstraint := some "三个月；六个月")

/-- 第18条第1款发给办学许可证程序。 -/
@[legal_model, legal_non_action] inductive Art18p1PermitProc where
  | issueSchoolPermit
  deriving DecidableEq, Repr

@[legal_model] def art18p1Scope : LegalModel (List Art18p1PermitProc) :=
  ⟨followUp.reading, [.issueSchoolPermit]⟩

@[legal_model] def art18p1Mapping : LegalModel.EnumerationMapping art18p1Scope :=
  art18p1Scope.mapSingle "审批机关对批准正式设立的民办学校发给办学许可证"

@[norm_projection] def art18p1Projection : LegalModel.EnumerationProjection art18p1Scope :=
  art18p1Mapping.statement .procedure "审批机关"
    (decode := art18p1Mapping.decodeWrapped "审批机关")
    (prerequisites := ["批准正式设立民办学校"])

/-- 第18条第2款不批准正式设立说明理由程序。 -/
@[legal_model, legal_non_action] inductive Art18p2ReasonProc where
  | explainDisapprovalReasons
  deriving DecidableEq, Repr

@[legal_model] def art18p2Scope : LegalModel (List Art18p2ReasonProc) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 18) "2"
    "审批机关对不批准正式设立的，应当说明理由。").literalModel
    "审批机关对不批准正式设立的，应当说明理由。"
    "对应第18条第2款。"
    [.explainDisapprovalReasons]

@[legal_model] def art18p2Mapping : LegalModel.EnumerationMapping art18p2Scope :=
  art18p2Scope.mapSingle "审批机关对不批准正式设立的，应当说明理由"

@[norm_projection] def art18p2Projection : LegalModel.EnumerationProjection art18p2Scope :=
  art18p2Mapping.statement .procedure "审批机关"
    (decode := art18p2Mapping.decodeWrapped "审批机关")
    (prerequisites := ["不批准正式设立民办学校"])

/-- 第19条第1款自主选择设立非营利性或营利性民办学校及义务教育营利禁令。 -/
@[legal_model, legal_non_action] inductive Art19p1ChoicePerm where
  | chooseNonProfitOrForProfitSchool
  deriving DecidableEq, Repr

@[legal_model] def art19p1Scope : LegalModel (List Art19p1ChoicePerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 19) "1"
    "民办学校的举办者可以自主选择设立非营利性或者营利性民办学校。但是，不得设立实施义务教育的营利性民办学校。").literalModel
    "举办者可自主选择设立非营利性或营利性民办学校，但不得设立实施义务教育的营利性民办学校。"
    "对应第19条第1款。"
    [.chooseNonProfitOrForProfitSchool]

@[legal_model] def art19p1Mapping : LegalModel.EnumerationMapping art19p1Scope :=
  art19p1Scope.mapSingle
    "民办学校的举办者可以自主选择设立非营利性或者营利性民办学校。但是，不得设立实施义务教育的营利性民办学校"

@[norm_projection] def art19p1Projection : LegalModel.EnumerationProjection art19p1Scope :=
  art19p1Mapping.statement .permission "民办学校的举办者"
    (decode := art19p1Mapping.decodeWrapped
      "民办学校的举办者可以" "。但是，不得设立实施义务教育的营利性民办学校")
    (exceptions := ["不得设立实施义务教育的营利性民办学校"])

/-- 第19条第2款非营利性民办学校收益禁止与结余用途。 -/
@[legal_model, legal_non_action] inductive Art19p2NoProfitRule where
  | noProceedsAndSurplusReinvested
  deriving DecidableEq, Repr

@[legal_model] def art19p2Scope : LegalModel (List Art19p2NoProfitRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 19) "2"
    "非营利性民办学校的举办者不得取得办学收益，学校的办学结余全部用于办学。").literalModel
    "非营利性民办学校举办者不得取得办学收益，办学结余全部用于办学。"
    "对应第19条第2款。"
    [.noProceedsAndSurplusReinvested]

@[legal_model] def art19p2Mapping : LegalModel.EnumerationMapping art19p2Scope :=
  art19p2Scope.mapSingle "非营利性民办学校的举办者不得取得办学收益，学校的办学结余全部用于办学"

@[norm_projection] def art19p2Projection : LegalModel.EnumerationProjection art19p2Scope :=
  art19p2Mapping.statement .prohibition "非营利性民办学校的举办者"
    (decode := art19p2Mapping.decodeWrapped "非营利性民办学校的举办者")
    (prerequisites := ["非营利性民办学校"])

/-- 第19条第3款营利性民办学校收益与结余处理。 -/
@[legal_model, legal_non_action] inductive Art19p3ProfitPerm where
  | obtainProceedsAndHandleSurplus
  deriving DecidableEq, Repr

@[legal_model] def art19p3Scope : LegalModel (List Art19p3ProfitPerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 19) "3"
    "营利性民办学校的举办者可以取得办学收益，学校的办学结余依照公司法等有关法律、行政法规的规定处理。").literalModel
    "营利性民办学校举办者可取得办学收益，办学结余依照公司法等有关法律、行政法规处理。"
    "对应第19条第3款。"
    [.obtainProceedsAndHandleSurplus]

@[legal_model] def art19p3Mapping : LegalModel.EnumerationMapping art19p3Scope :=
  art19p3Scope.mapSingle
    "营利性民办学校的举办者可以取得办学收益，学校的办学结余依照公司法等有关法律、行政法规的规定处理"

@[norm_projection] def art19p3Projection : LegalModel.EnumerationProjection art19p3Scope :=
  art19p3Mapping.statement .permission "营利性民办学校的举办者"
    (decode := art19p3Mapping.decodeWrapped "营利性民办学校的举办者")
    (prerequisites := ["营利性民办学校"])

/-- 第19条第4款法人登记办理义务。 -/
@[legal_model, legal_non_action] inductive Art19p4RegistrationDuty where
  | handleLegalPersonRegistration
  deriving DecidableEq, Repr

@[legal_model] def art19p4Scope : LegalModel (List Art19p4RegistrationDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 19) "4"
    "民办学校取得办学许可证后，进行法人登记，登记机关应当依法予以办理。").literalModel
    "民办学校取得办学许可证后进行法人登记，登记机关应当依法予以办理。"
    "对应第19条第4款。"
    [.handleLegalPersonRegistration]

@[legal_model] def art19p4Mapping : LegalModel.EnumerationMapping art19p4Scope :=
  art19p4Scope.mapSingle "民办学校取得办学许可证后，进行法人登记，登记机关应当依法予以办理"

@[norm_projection] def art19p4Projection : LegalModel.EnumerationProjection art19p4Scope :=
  art19p4Mapping.statement .duty "登记机关"
    (decode := art19p4Mapping.decodeExact
      "依法予以办理法人登记"
      "民办学校取得办学许可证后，进行法人登记，登记机关应当依法予以办理")
    (prerequisites := ["民办学校取得办学许可证后，进行法人登记"])

/-- 第21条第1款理事会/董事会组成人员与五年以上教育教学经验比例要求。 -/
@[legal_model, legal_non_action] inductive Art21p1BoardDuty where
  | boardCompositionAndExperienceRatio
  deriving DecidableEq, Repr

@[legal_model] def art21p1Scope : LegalModel (List Art21p1BoardDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 21) "1"
    "学校理事会或者董事会由举办者或者其代表、校长、教职工代表等人员组成。其中三分之一以上的理事或者董事应当具有五年以上教育教学经验。").literalModel
    "学校理事会或董事会由法定人员组成，其中三分之一以上成员须具五年以上教育教学经验。"
    "对应第21条第1款。"
    [.boardCompositionAndExperienceRatio]

@[legal_model] def art21p1Mapping : LegalModel.EnumerationMapping art21p1Scope :=
  art21p1Scope.mapSingle
    "学校理事会或者董事会由举办者或者其代表、校长、教职工代表等人员组成。其中三分之一以上的理事或者董事应当具有五年以上教育教学经验"

@[norm_projection] def art21p1Projection : LegalModel.EnumerationProjection art21p1Scope :=
  art21p1Mapping.statement .duty "学校理事会或者董事会"
    (decode := art21p1Mapping.decodeExact
      "由举办者或者其代表、校长、教职工代表等人员组成，其中三分之一以上的理事或者董事应当具有五年以上教育教学经验"
      "学校理事会或者董事会由举办者或者其代表、校长、教职工代表等人员组成。其中三分之一以上的理事或者董事应当具有五年以上教育教学经验")
    (quantityConstraint := some "三分之一以上；五年以上")

/-- 第21条第2款五人以上组成、设理事长/董事长及报审批机关备案义务。 -/
@[legal_model, legal_non_action] inductive Art21p2SizeDuty where
  | boardMinSizeChairAndFiling
  deriving DecidableEq, Repr

@[legal_model] def art21p2Scope : LegalModel (List Art21p2SizeDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 21) "2"
    "学校理事会或者董事会由五人以上组成，设理事长或者董事长一人。理事长、理事或者董事长、董事名单报审批机关备案。").literalModel
    "学校理事会或董事会由五人以上组成，设理事长或董事长一人，名单报审批机关备案。"
    "对应第21条第2款。"
    [.boardMinSizeChairAndFiling]

@[legal_model] def art21p2Mapping : LegalModel.EnumerationMapping art21p2Scope :=
  art21p2Scope.mapSingle
    "学校理事会或者董事会由五人以上组成，设理事长或者董事长一人。理事长、理事或者董事长、董事名单报审批机关备案"

@[norm_projection] def art21p2Projection : LegalModel.EnumerationProjection art21p2Scope :=
  art21p2Mapping.statement .duty "学校理事会或者董事会"
    (decode := art21p2Mapping.decodeExact
      "由五人以上组成，设理事长或者董事长一人；理事长、理事或者董事长、董事名单报审批机关备案"
      "学校理事会或者董事会由五人以上组成，设理事长或者董事长一人。理事长、理事或者董事长、董事名单报审批机关备案")
    (quantityConstraint := some "五人以上")

/-- 第22条第1款学校理事会或董事会行使法定七项职权（含上游抽取省略七项子目原文之边界）。 -/
@[legal_model, legal_non_action] inductive Art22p1BoardPower where
  | exerciseStatutoryBoardPowers
  deriving DecidableEq, Repr

@[legal_model] def art22p1Scope : LegalModel (List Art22p1BoardPower) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 22) "1"
    "学校理事会或者董事会行使下列职权：").literalModel
    "学校理事会或者董事会行使第22条第1款列举的七项法定职权。"
    "对应第22条第1款统领句抽取记录；七项具体子目因上游抽取省略引文保留部分覆盖边界。"
    [.exerciseStatutoryBoardPowers]

@[legal_model] def art22p1Mapping : LegalModel.EnumerationMapping art22p1Scope :=
  art22p1Scope.mapSingle "学校理事会或者董事会行使下列职权"

@[norm_projection] def art22p1Projection : LegalModel.EnumerationProjection art22p1Scope :=
  art22p1Mapping.statement .authority "学校理事会或者董事会"
    (decode := art22p1Mapping.decodeExact
      "行使聘任和解聘校长、修改章程、制定规章制度、制定发展规划、筹集办学经费、决定教职工编制定额和工资标准、决定学校分立合并终止等职权"
      "学校理事会或者董事会行使下列职权")

/-- 第22条第1款七项明列职权词项映射（补全上游抽取省略子项原文之完整映射）。 -/
@[legal_model, legal_non_action] inductive Art22p1PowerItem where
  | appointDismissPrincipal
  | amendCharterAndRules
  | planAndAnnualWork
  | fundraiseAndBudget
  | staffingAndWages
  | splitMergeTerminate
  | otherMajorMatters
  deriving DecidableEq, Repr

@[legal_model] def art22p1ItemsScope : LegalModel (List Art22p1PowerItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 22) "1"
    "学校理事会或者董事会行使下列职权：\n（一）聘任和解聘校长；\n（二）修改学校章程和制定学校的规章制度；\n（三）制定发展规划，批准年度工作计划；\n（四）筹集办学经费，审核预算、决算；\n（五）决定教职工的编制定额和工资标准；\n（六）决定学校的分立、合并、终止；\n（七）决定其他重大事项。").literalModel
    "明列第22条第1款全部七项学校理事会或董事会法定职权。"
    "与统领句投影共同覆盖第22条第1款全部实质原文；受上游抽取省略子项限制保留部分覆盖边界。"
    [.appointDismissPrincipal, .amendCharterAndRules, .planAndAnnualWork, .fundraiseAndBudget,
     .staffingAndWages, .splitMergeTerminate, .otherMajorMatters]

@[legal_model] def art22p1ItemsMapping : LegalModel.EnumerationMapping art22p1ItemsScope :=
  art22p1ItemsScope.mapAtoms
    [("聘任和解聘校长", .appointDismissPrincipal),
     ("修改学校章程和制定学校的规章制度", .amendCharterAndRules),
     ("制定发展规划，批准年度工作计划", .planAndAnnualWork),
     ("筹集办学经费，审核预算、决算", .fundraiseAndBudget),
     ("决定教职工的编制定额和工资标准", .staffingAndWages),
     ("决定学校的分立、合并、终止", .splitMergeTerminate),
     ("决定其他重大事项", .otherMajorMatters)]

/-- 第22条第2款其他形式决策机构职权参照执行。 -/
@[legal_model, legal_non_action] inductive Art22p2RefRule where
  | otherDecisionBodyReference
  deriving DecidableEq, Repr

@[legal_model] def art22p2Scope : LegalModel (List Art22p2RefRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 22) "2"
    "其他形式决策机构的职权参照本条规定执行。").literalModel
    "其他形式决策机构的职权参照第22条规定执行。"
    "对应第22条第2款。"
    [.otherDecisionBodyReference]

@[legal_model] def art22p2Mapping : LegalModel.EnumerationMapping art22p2Scope :=
  art22p2Scope.mapSingle "其他形式决策机构的职权参照本条规定执行"

@[norm_projection] def art22p2Projection : LegalModel.EnumerationProjection art22p2Scope :=
  art22p2Mapping.statement .other "其他形式决策机构"
    (decode := art22p2Mapping.decodeWrapped "其他形式决策机构的")

/-- 第36条民办学校法人财产权。 -/
@[legal_model, legal_non_action] inductive Art36PropertyRight where
  | legalPersonPropertyRight
  deriving DecidableEq, Repr

@[legal_model] def art36Scope : LegalModel (List Art36PropertyRight) :=
  ⟨property.reading, [.legalPersonPropertyRight]⟩

@[legal_model] def art36Mapping : LegalModel.EnumerationMapping art36Scope :=
  art36Scope.mapSingle "民办学校对举办者投入民办学校的资产、国有资产、受赠的财产以及办学积累，享有法人财产权"

@[norm_projection] def art36Projection : LegalModel.EnumerationProjection art36Scope :=
  art36Mapping.statement .right "民办学校"
    (decode := art36Mapping.decodeExact
      "对举办者投入民办学校的资产、国有资产、受赠的财产以及办学积累享有法人财产权"
      "民办学校对举办者投入民办学校的资产、国有资产、受赠的财产以及办学积累，享有法人财产权")

/-- 第37条第1款前段：民办学校存续期间依法管理和使用所有资产。 -/
@[legal_model, legal_non_action] inductive Art37p1ManageDuty where
  | lawfullyManageAndUseAssets
  deriving DecidableEq, Repr

@[legal_model] def art37p1ManageScope : LegalModel (List Art37p1ManageDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 37) "1"
    "民办学校存续期间，所有资产由民办学校依法管理和使用").literalModel
    "民办学校存续期间，所有资产由民办学校依法管理和使用。"
    "对应第37条第1款管理使用分句。"
    [.lawfullyManageAndUseAssets]

@[legal_model] def art37p1ManageMapping : LegalModel.EnumerationMapping art37p1ManageScope :=
  art37p1ManageScope.mapSingle "民办学校存续期间，所有资产由民办学校依法管理和使用"

@[norm_projection] def art37p1ManageProjection :
    LegalModel.EnumerationProjection art37p1ManageScope :=
  art37p1ManageMapping.statement .duty "民办学校"
    (decode := art37p1ManageMapping.decodeExact
      "依法管理和使用所有资产"
      "民办学校存续期间，所有资产由民办学校依法管理和使用")
    (prerequisites := ["民办学校存续期间"])

/-- 第37条第1款后段：任何组织和个人不得侵占民办学校资产。 -/
@[legal_model, legal_non_action] inductive Art37p1NoEmbezzle where
  | noEmbezzlementOfSchoolAssets
  deriving DecidableEq, Repr

@[legal_model] def art37p1NoEmbezzleScope : LegalModel (List Art37p1NoEmbezzle) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 37) "1"
    "任何组织和个人不得侵占。").literalModel
    "任何组织和个人不得侵占民办学校资产。"
    "对应第37条第1款禁止侵占分句。"
    [.noEmbezzlementOfSchoolAssets]

@[legal_model] def art37p1NoEmbezzleMapping : LegalModel.EnumerationMapping art37p1NoEmbezzleScope :=
  art37p1NoEmbezzleScope.mapSingle "任何组织和个人不得侵占"

@[norm_projection] def art37p1NoEmbezzleProjection :
    LegalModel.EnumerationProjection art37p1NoEmbezzleScope :=
  art37p1NoEmbezzleMapping.statement .prohibition "任何组织和个人"
    (decode := art37p1NoEmbezzleMapping.decodeExact "侵占民办学校资产" "任何组织和个人不得侵占")
    (prerequisites := ["民办学校存续期间"])

/-- 第37条第2款禁止违法向民办教育机构收费。 -/
@[legal_model, legal_non_action] inductive Art37p2NoIllegalFee where
  | noUnlawfulChargesAgainstSchools
  deriving DecidableEq, Repr

@[legal_model] def art37p2Scope : LegalModel (List Art37p2NoIllegalFee) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 37) "2"
    "任何组织和个人都不得违反法律、法规向民办教育机构收取任何费用。").literalModel
    "任何组织和个人均不得违反法律、法规向民办教育机构收取任何费用。"
    "对应第37条第2款。"
    [.noUnlawfulChargesAgainstSchools]

@[legal_model] def art37p2Mapping : LegalModel.EnumerationMapping art37p2Scope :=
  art37p2Scope.mapSingle "任何组织和个人都不得违反法律、法规向民办教育机构收取任何费用"

@[norm_projection] def art37p2Projection : LegalModel.EnumerationProjection art37p2Scope :=
  art37p2Mapping.statement .prohibition "任何组织和个人"
    (decode := art37p2Mapping.decodeExact
      "违反法律、法规向民办教育机构收取费用"
      "任何组织和个人都不得违反法律、法规向民办教育机构收取任何费用")

/-- 第38条第1款民办学校收费项目标准确定、公示与接受监督义务。 -/
@[legal_model, legal_non_action] inductive Art38p1FeeDuty where
  | determinePublicizeAndSubmitFees
  deriving DecidableEq, Repr

@[legal_model] def art38p1Scope : LegalModel (List Art38p1FeeDuty) :=
  ⟨fees.reading, [.determinePublicizeAndSubmitFees]⟩

@[legal_model] def art38p1Mapping : LegalModel.EnumerationMapping art38p1Scope :=
  art38p1Scope.mapSingle
    "民办学校收取费用的项目和标准根据办学成本、市场需求等因素确定，向社会公示，并接受有关主管部门的监督"

@[norm_projection] def art38p1Projection : LegalModel.EnumerationProjection art38p1Scope :=
  art38p1Mapping.statement .duty "民办学校"
    (decode := art38p1Mapping.decodeExact
      "确定收费项目和标准，向社会公示，并接受有关主管部门的监督"
      "民办学校收取费用的项目和标准根据办学成本、市场需求等因素确定，向社会公示，并接受有关主管部门的监督")
    (prerequisites := ["根据办学成本、市场需求等因素确定"])

/-- 第38条第2款前段：省级人民政府制定非营利性民办学校收费具体办法。 -/
@[legal_model, legal_non_action] inductive Art38p2NonProfitPower where
  | formulateNonProfitFeeMeasures
  deriving DecidableEq, Repr

@[legal_model] def art38p2NonProfitScope : LegalModel (List Art38p2NonProfitPower) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 38) "2"
    "非营利性民办学校收费的具体办法，由省、自治区、直辖市人民政府制定").literalModel
    "非营利性民办学校收费具体办法由省级人民政府制定。"
    "对应第38条第2款前段。"
    [.formulateNonProfitFeeMeasures]

@[legal_model] def art38p2NonProfitMapping : LegalModel.EnumerationMapping art38p2NonProfitScope :=
  art38p2NonProfitScope.mapSingle "非营利性民办学校收费的具体办法，由省、自治区、直辖市人民政府制定"

@[norm_projection] def art38p2NonProfitProjection :
    LegalModel.EnumerationProjection art38p2NonProfitScope :=
  art38p2NonProfitMapping.statement .authority "省、自治区、直辖市人民政府"
    (decode := art38p2NonProfitMapping.decodeExact
      "制定非营利性民办学校收费的具体办法"
      "非营利性民办学校收费的具体办法，由省、自治区、直辖市人民政府制定")
    (territorialScope := some "非营利性民办学校")

/-- 第38条第2款后段：营利性民办学校收费标准市场调节自主决定。 -/
@[legal_model, legal_non_action] inductive Art38p2ForProfitPerm where
  | autonomouslySetForProfitFees
  deriving DecidableEq, Repr

@[legal_model] def art38p2ForProfitScope : LegalModel (List Art38p2ForProfitPerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 38) "2"
    "营利性民办学校的收费标准，实行市场调节，由学校自主决定。").literalModel
    "营利性民办学校收费标准实行市场调节，由学校自主决定。"
    "对应第38条第2款后段。"
    [.autonomouslySetForProfitFees]

@[legal_model] def art38p2ForProfitMapping : LegalModel.EnumerationMapping art38p2ForProfitScope :=
  art38p2ForProfitScope.mapSingle "营利性民办学校的收费标准，实行市场调节，由学校自主决定"

@[norm_projection] def art38p2ForProfitProjection :
    LegalModel.EnumerationProjection art38p2ForProfitScope :=
  art38p2ForProfitMapping.statement .permission "营利性民办学校"
    (decode := art38p2ForProfitMapping.decodeExact
      "自主决定收费标准"
      "营利性民办学校的收费标准，实行市场调节，由学校自主决定")
    (prerequisites := ["实行市场调节"])
    (territorialScope := some "营利性民办学校")

/-- 第38条第3款民办学校收费主要用途义务。 -/
@[legal_model, legal_non_action] inductive Art38p3UseDuty where
  | applyFeesToEducationAndStaff
  deriving DecidableEq, Repr

@[legal_model] def art38p3Scope : LegalModel (List Art38p3UseDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 38) "3"
    "民办学校收取的费用应当主要用于教育教学活动、改善办学条件和保障教职工待遇。").literalModel
    "民办学校收取的费用应当主要用于教育教学活动、改善办学条件和保障教职工待遇。"
    "对应第38条第3款。"
    [.applyFeesToEducationAndStaff]

@[legal_model] def art38p3Mapping : LegalModel.EnumerationMapping art38p3Scope :=
  art38p3Scope.mapSingle "民办学校收取的费用应当主要用于教育教学活动、改善办学条件和保障教职工待遇"

@[norm_projection] def art38p3Projection : LegalModel.EnumerationProjection art38p3Scope :=
  art38p3Mapping.statement .duty "民办学校"
    (decode := art38p3Mapping.decodeExact
      "将收取的费用主要用于教育教学活动、改善办学条件和保障教职工待遇"
      "民办学校收取的费用应当主要用于教育教学活动、改善办学条件和保障教职工待遇")

end CnLaw.Semantics.PrivateEducation.Operation
