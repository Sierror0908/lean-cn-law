import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitutional.PublicOffice.Deliberation

/-!
# 中华人民共和国人民陪审员法（2018-04-27 施行）· 从组庭到评议
https://www.court.gov.cn/shenpan/xiangqing/94492.html

第14条核人数与审判长，第15、16条分别筛查一审组庭事由，第19条核抽取，
第21、23条核三人庭表决与评议分歧。各问单独输出，不据某条未触发推定可独任。
同案事实未核定用 undetermined。法释〔2019〕5号的案件及个人排除另核。
-/

namespace CnLaw.Semantics.PeopleAssessors.Panel
open CnLaw CnLaw.Organization
open CnLaw.Semantics.PublicOffice.AssessorVote

@[legal_auxiliary "三值析取的肯定条件"]
private theorem or_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 已清点的法官数、陪审员数及审判长是否由庭内法官担任。 -/
@[legal_model] def composition : LegalModel (Nat → Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_044", "2018-04-27", 14, "1"⟩,
       "人民陪审员和法官组成合议庭审判案件，由法官担任审判长，可以组成三人合议庭，也可以由法官三人与人民陪审员四人组成七人合议庭。"⟩
     methods := [.literal]
     conclusion := "两类成员都须在庭。三人庭只限定总数，七人庭分别限定人数。两者都由法官主持。"
     scopeNote := "只检查混合组庭方案，不评价纯法官庭，也不决定个案应选何种庭。"
     externalFacts := ["成员分类互斥且穷尽、各类人数及审判长身份。"] },
   fun j a chair =>
     if (0 < j ∧ 0 < a ∧ j + a = 3) ∨ (j = 3 ∧ a = 4) then chair else .negated⟩

theorem splits (j a : Nat) (c : FactStatus) :
    composition.expected j a c = .established ↔
      c = .established ∧ ((j = 1 ∧ a = 2) ∨ (j = 2 ∧ a = 1) ∨ (j = 3 ∧ a = 4)) := by
  simp only [composition]
  split <;> simp <;> grind

theorem seven_seats (j a : Nat) (c : FactStatus) (h : j + a = 7) :
    composition.expected j a c = if j = 3 then c else .negated := by
  simp [composition, h]
  split <;> split <;> grind

/-- 第15条第1款。第三项按整项核定，须保留参审必要性的判断。 -/
@[legal_model] structure OrdinaryGrounds where
  groupInterest : FactStatus
  publicInterest : FactStatus
  wideAttention : FactStatus
  otherConsiderableImpact : FactStatus
  needFromComplexityOrOther : FactStatus

@[legal_model] def ordinary : LegalModel (FactStatus → OrdinaryGrounds → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_044", "2018-04-27", 15, "1"⟩,
       "人民法院审判第一审刑事、民事、行政案件，有下列情形之一的，由人民陪审员和法官组成合议庭进行："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_02_044", "2018-04-27", 15, "1.1"⟩,
         "（一）涉及群体利益、公共利益的；"⟩, .relatedProvision, "群体或公共利益。"⟩,
       ⟨⟨⟨.registered "cn_02_044", "2018-04-27", 15, "1.2"⟩,
         "（二）人民群众广泛关注或者其他社会影响较大的；"⟩, .relatedProvision, "广泛关注或其他较大影响。"⟩,
       ⟨⟨⟨.registered "cn_02_044", "2018-04-27", 15, "1.3"⟩,
         "（三）案情复杂或者有其他情形，需要由人民陪审员参加审判的。"⟩, .relatedProvision, "第三项整项交外部核定。"⟩]
     conclusion := "三类一审案件中任一项成立即命中第一款，尚须检查第二款。"
     scopeNote := "不以关注度推断第16条的社会影响重大，不单凭复杂程度认定第三项。"
     externalFacts := ["是否属所列一审案件、利益涉及范围、关注程度、影响及第三项整体认定。"] },
   fun first g => first.and ((g.groupInterest.or g.publicInterest).or
     ((g.wideAttention.or g.otherConsiderableImpact).or g.needFromComplexityOrOther))⟩

@[legal_model] def mixed : LegalModel
    (FactStatus → OrdinaryGrounds → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_044", "2018-04-27", 15, "2"⟩,
       "人民法院审判前款规定的案件，法律规定由法官独任审理或者由法官组成合议庭审理的，从其规定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨ordinary.reading.source, .relatedProvision, "只限制前款路径。"⟩]
     conclusion := "法律另定独任或纯法官合议时，第15条不再独立要求混合组庭。"
     scopeNote := "不将法院偏好视为法律另定，不将本款自动扩至第16条。"
     externalFacts := ["分别核定独任和纯法官合议的适用规定。"] },
   fun first g sole judges => (ordinary.expected first g).and (sole.or judges).not⟩

theorem mixed_iff (f s j : FactStatus) (g : OrdinaryGrounds) :
    mixed.expected f g s j = .established ↔
      (f = .established ∧ ((g.groupInterest = .established ∨ g.publicInterest = .established) ∨
        (g.wideAttention = .established ∨ g.otherConsiderableImpact = .established) ∨
        g.needFromComplexityOrOther = .established)) ∧ s = .negated ∧ j = .negated := by
  simp only [mixed, ordinary, FactStatus.and_eq_established_iff, or_yes]
  cases s <;> cases j <;> simp [FactStatus.not, FactStatus.or]

theorem pending_override (f : FactStatus) (g : OrdinaryGrounds)
    (h : ordinary.expected f g = .established) :
    mixed.expected f g .undetermined .negated = .undetermined ∧
    mixed.expected f g .undetermined .established = .negated := by
  simp only [mixed, h]
  decide

/-- 第16条第1项。固定刑期取本案可能判处的有期徒刑上限（月），
0 表示已排除有期徒刑，缺证用 none。无期和死刑的可能性另计。 -/
@[legal_model] def seriousCrime : LegalModel
    (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_044", "2018-04-27", 16, "1.1"⟩,
       "（一）可能判处十年以上有期徒刑、无期徒刑、死刑，社会影响重大的刑事案件；"⟩
     methods := [.literal]
     conclusion := "以上含本数。三种可能刑罚择一，社会影响重大是共同条件。"
     scopeNote := "仅核刑事案件第一项，不从未达十年推断其他项不适用。"
     assumptions := ["十年折合120个月，按已核定的整月数比较。"]
     externalFacts := ["可能判处的有期徒刑月数上限、无期可能性、死刑可能性、社会影响重大。"] },
   fun months life death major =>
     let term := match months with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (120 ≤ n))
     major.and (term.or (life.or death))⟩

theorem crime_iff (n : Nat) (l d m : FactStatus) :
    seriousCrime.expected (some n) l d m = .established ↔
      m = .established ∧ (119 < n ∨ l = .established ∨ d = .established) := by
  simp only [seriousCrime, FactStatus.and_eq_established_iff, or_yes]
  by_cases h : 120 ≤ n <;> simp [h, FactStatus.ofBool] <;> grind

theorem ten_year_edge (m : FactStatus) :
    seriousCrime.expected (some 119) .negated .negated m = .negated ∧
    seriousCrime.expected (some 120) .negated .negated m = m ∧
    seriousCrime.expected (some 121) .negated .negated m = m := by
  cases m <;> decide

theorem missing_term (l d m : FactStatus) :
    seriousCrime.expected none l d m =
      if m = .negated then .negated
      else if l = .established ∨ d = .established then m else .undetermined := by
  cases l <;> cases d <;> cases m <;> decide

/-- 第16条第3项明列的事项，不代表第4项的开放范围。 -/
@[legal_model, legal_non_action] inductive Subject where
  | land -- 征地拆迁
  | ecology -- 生态环境保护
  | safety -- 食品药品安全
  deriving DecidableEq

@[legal_model] def subjects : LegalModel (List Subject) :=
  ⟨{ source := ⟨⟨.registered "cn_02_044", "2018-04-27", 16, "1.3"⟩,
       "征地拆迁、生态环境保护、食品药品安全"⟩
     methods := [.literal]
     conclusion := "三类事项任一即可满足事项条件。"
     scopeNote := "仅列事项，重大影响由组庭规则另查。" },
   [.land, .ecology, .safety]⟩

@[legal_model] def subjectTerms : LegalModel.EnumerationMapping subjects where
  entries := [("征地拆迁", [.land]), ("生态环境保护", [.ecology]), ("食品药品安全", [.safety])]

/-- 各项分别核验。是否属刑事案件与可能刑罚分开，非刑事案件不采刑罚数据。
第二项按起诉依据核定，第四项须另核属于“其他”的范围。 -/
@[legal_model] structure Grounds where
  criminal : FactStatus
  months : Option Nat
  life : FactStatus
  death : FactStatus
  civilPublicSuit : FactStatus -- 依民事诉讼法单独提起，不把刑事附带民事公益诉讼计入
  administrativePublicSuit : FactStatus
  involves : Subject → FactStatus
  otherCase : FactStatus

@[legal_model] def seven : LegalModel (FactStatus → Grounds → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_044", "2018-04-27", 16, "1"⟩,
       "人民法院审判下列第一审案件，由人民陪审员和法官组成七人合议庭进行："⟩
     methods := [.literal]
     supporting := [
       ⟨seriousCrime.reading.source, .relatedProvision, "第一项须核刑罚和重大影响。"⟩,
       ⟨⟨⟨.registered "cn_02_044", "2018-04-27", 16, "1.2"⟩,
         "（二）根据民事诉讼法、行政诉讼法提起的公益诉讼案件；"⟩, .relatedProvision, "公益诉讼独立成项。"⟩,
       ⟨⟨⟨.registered "cn_02_044", "2018-04-27", 16, "1.3"⟩,
         "（三）涉及征地拆迁、生态环境保护、食品药品安全，社会影响重大的案件；"⟩,
         .relatedProvision, "明列事项须结合重大影响。"⟩,
       ⟨⟨⟨.registered "cn_02_044", "2018-04-27", 16, "1.4"⟩,
         "（四）其他社会影响重大的案件。"⟩, .relatedProvision, "其他案件仍须重大影响。"⟩]
     conclusion := "一审中任一路径可触发。第二项未要求重大影响，其余三项共用同一重大影响判断。"
     scopeNote := "只算条文正面事由，程序标签冲突交 sevenPlan 核对。不由第一项落空推定第四项成立或落空。"
     externalFacts := ["一审、刑事属性与可能刑罚、两法公益诉讼、涉及事项、其他案件归类及社会影响重大。"] },
   fun first g major =>
     let listed := subjects.expected.foldr (fun s acc => (g.involves s).or acc) .negated
     let crime := g.criminal.and (seriousCrime.expected g.months g.life g.death major)
     first.and ((g.civilPublicSuit.or g.administrativePublicSuit).or
       (crime.or (major.and (listed.or g.otherCase))))⟩

theorem seven_iff (f m : FactStatus) (g : Grounds) :
    seven.expected f g m = .established ↔
      f = .established ∧ ((g.civilPublicSuit = .established ∨ g.administrativePublicSuit = .established) ∨
        (g.criminal = .established ∧ seriousCrime.expected g.months g.life g.death m = .established) ∨
        m = .established ∧ (
          (g.involves .land = .established ∨ g.involves .ecology = .established ∨
           g.involves .safety = .established) ∨ g.otherCase = .established)) := by
  simp [seven, subjects, FactStatus.and_eq_established_iff, or_yes]

theorem no_major_impact (g : Grounds) :
    seven.expected .established g .negated = g.civilPublicSuit.or g.administrativePublicSuit := by
  have h : seriousCrime.expected g.months g.life g.death .negated = .negated := by
    cases g.months <;> rfl
  simp only [seven, h, FactStatus.established_and]
  cases g.criminal <;> cases g.civilPublicSuit <;> cases g.administrativePublicSuit <;> rfl

/-- 同一刑事案件，其他事由未成立时，第4项尚待归类会阻止从119个月直接判否。 -/
theorem residual_open (other : FactStatus) :
    let g : Grounds := ⟨.established, some 119, .negated, .negated, .negated,
      .negated, fun _ => .negated, other⟩
    seven.expected .established g .established = other ∧
    seven.expected .established { g with months := some 120 } .established = .established := by
  cases other <;> decide

example : seven.expected .established
    ⟨.negated, none, .undetermined, .undetermined, .established, .negated,
      fun _ => .negated, .negated⟩ .negated = .established := by decide

/-- 第16条事由已成立时，复核所拟的混合庭。程序属性指同一审判程序，
刑事附带民事公益诉讼按刑事程序输入，参照法〔2025〕247号第十问。 -/
@[legal_model] def sevenPlan : LegalModel
    (FactStatus → Grounds → FactStatus → Nat → Nat → FactStatus → FactStatus) :=
  ⟨{ source := seven.reading.source
     methods := [.systematic]
     supporting := [⟨composition.reading.source, .relatedProvision, "七人庭中两类人数与法官主持要求。"⟩]
     conclusion := "已触发第16条时，单有三人庭的合法人数搭配不能满足七人庭要求。"
     scopeNote := "无触发依据、程序标签矛盾或参审适用性尚待核实的场景不据此确认方案。"
     assumptions := ["同一程序的刑事、独立民事公益诉讼和行政公益诉讼标签互斥。"]
     externalFacts := ["一审且已核可适用参审制度、四项事实、重大影响、人数及法官主持。"] },
   fun applicable g major j a chair =>
     let paths := [g.criminal, g.civilPublicSuit, g.administrativePublicSuit]
     if 1 < paths.count .established then .undetermined
     else if seven.expected applicable g major = .established then
       if j + a = 7 then composition.expected j a chair else .negated
     else .undetermined⟩

theorem plan_iff (f m c : FactStatus) (g : Grounds) (j a : Nat) :
    sevenPlan.expected f g m j a c = .established ↔
      [g.criminal, g.civilPublicSuit, g.administrativePublicSuit].count .established ≤ 1 ∧
      seven.expected f g m = .established ∧ j = 3 ∧ a = 4 ∧ c = .established := by
  simp only [sevenPlan]
  split <;> try split
  all_goals try split
  all_goals simp [splits] <;> grind

theorem no_mandate (f m c : FactStatus) (g : Grounds) (j a : Nat)
    (h : seven.expected f g m ≠ .established) :
    sevenPlan.expected f g m j a c = .undetermined := by
  simp [sevenPlan, h]

theorem incompatible_paths (f m c : FactStatus) (g : Grounds) (j a : Nat)
    (h : g.criminal = .established) (k : g.civilPublicSuit = .established) :
    sevenPlan.expected f g m j a c = .undetermined := by
  simp only [sevenPlan, h, k]
  cases g.administrativePublicSuit <;> rfl

example :
    let g : Grounds := ⟨.negated, none, .undetermined, .undetermined,
      .established, .negated, fun _ => .negated, .negated⟩
    composition.expected 1 2 .established = .established ∧
    sevenPlan.expected .established g .negated 1 2 .established = .negated ∧
    sevenPlan.expected .established g .negated 3 4 .established = .established := by decide

/-- 第19条。只核需要参审时的抽取方式与名单，非此场景无合规结论。 -/
@[legal_model] def basicDraw : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_044", "2018-04-27", 19, "1"⟩,
       "基层人民法院审判案件需要由人民陪审员参加合议庭审判的，应当在人民陪审员名单中随机抽取确定。"⟩
     methods := [.literal]
     conclusion := "基层法院须从人民陪审员名单随机抽取。"
     scopeNote := "不另加第二款的辖区条件，抽取日期、候补及专业需求另核。"
     externalFacts := ["是否属基层法院需参审场景、是否随机、是否来自人民陪审员名单。"] },
   fun applies random roster =>
     if applies = .established then random.and roster else .undetermined⟩

@[legal_model] def higherDraw : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_044", "2018-04-27", 19, "2"⟩,
       "中级人民法院、高级人民法院审判案件需要由人民陪审员参加合议庭审判的，在其辖区内的基层人民法院的人民陪审员名单中随机抽取确定。"⟩
     methods := [.literal]
     conclusion := "中级、高级法院还须确认名单出自其辖区内的基层法院。"
     scopeNote := "不推及其他法院。抽取时间等按适用规范另核。"
     externalFacts := ["是否属中级或高级法院需参审场景、是否随机、基层法院陪审员名单及该院是否在辖区内。"] },
   fun applies random basicRoster localCourt =>
     if applies = .established then random.and (basicRoster.and localCourt) else .undetermined⟩

theorem draw_scope (r b l : FactStatus) :
    basicDraw.expected .established r b = r.and b ∧
    (higherDraw.expected .established r b l = .established ↔
      r = .established ∧ b = .established ∧ l = .established) := by
  simp [basicDraw, higherDraw, FactStatus.and_eq_established_iff]

theorem draw_outside (f r b l : FactStatus) (h : f ≠ .established) :
    basicDraw.expected f r b = .undetermined ∧ higherDraw.expected f r b l = .undetermined := by
  simp [basicDraw, higherDraw, h]

example : higherDraw.expected .established .established .established .undetermined =
    .undetermined := by decide

/-- 复用既有争点类型，核对两种争点在三人庭的权限。 -/
@[legal_model] def issues : LegalModel (List Issue) :=
  ⟨{ source := ⟨⟨.registered "cn_02_044", "2018-04-27", 21, "1"⟩, "事实认定、法律适用"⟩
     methods := [.literal]
     conclusion := "两类争点均在独立发表意见和表决的范围内。"
     scopeNote := "只取三人合议庭的争点范围。" },
   [.fact, .law]⟩

@[legal_model] def issueTerms : LegalModel.EnumerationMapping issues where
  entries := [("事实认定", [.fact]), ("法律适用", [.law])]
  distinctValues := by simp
  complete := by exact List.Perm.refl _

/-- 第21条沿用已有的表决权限。只核全员二选一时同一意见是否占多数。 -/
@[legal_model] def threeVotes : LegalModel (Issue → Nat → Nat → FactStatus → Nat → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_044", "2018-04-27", 21, "1"⟩,
       "人民陪审员参加三人合议庭审判案件，对事实认定、法律适用，独立发表意见，行使表决权。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨composition.reading.source, .relatedProvision, "先核三人混合庭。"⟩,
       ⟨⟨⟨.registered "cn_02_044", "2018-04-27", 23, "1"⟩,
         "合议庭评议案件，实行少数服从多数的原则。"⟩, .relatedProvision, "按有表决权者计算多数。"⟩]
     conclusion := "事实与法律问题均计入陪审员票。人数或票数不符时不给多数结论。"
     scopeNote := "只核三人庭，不判断是否独立发言。七人庭沿用既有专题。"
     assumptions := ["全员各投一票，意见只有两种。"]
     externalFacts := ["问题种类、法官和陪审员人数、法官主持情况及两组支持人数。"] },
   fun issue j a chair x y =>
     if composition.expected j a chair = .established ∧ j + a = 3 ∧ x ≤ j ∧ y ≤ a then
       match role .three issue with
       | .opinionAndVote => FactStatus.ofBool (decide (1 < x + y))
       | .opinionOnly => .undetermined
     else .undetermined⟩

example : issues.expected.map (role .three) = [.opinionAndVote, .opinionAndVote] := by rfl

theorem vote_iff (i : Issue) (j a x y : Nat) (c : FactStatus) :
    threeVotes.expected i j a c x y = .established ↔
      c = .established ∧ j + a = 3 ∧ 0 < j ∧ 0 < a ∧ x ≤ j ∧ y ≤ a ∧ 2 ≤ x + y := by
  simp only [threeVotes, splits]
  cases i <;> simp [role, FactStatus.ofBool] <;> split <;> grind

theorem malformed_vote (i : Issue) (j a x y : Nat) (c : FactStatus) :
    threeVotes.expected i j a c x y = .undetermined ↔
      composition.expected j a c ≠ .established ∨ j + a ≠ 3 ∨ j < x ∨ a < y := by
  simp only [threeVotes]
  split
  · cases i <;> simp [role, FactStatus.ofBool] <;> grind
  · grind

example : threeVotes.expected .law 1 2 .established 0 2 = .established ∧
    threeVotes.expected .law 1 2 .established 0 1 = .negated := by decide

/-- 同一名陪审员与其他成员有分歧时，核其意见是否仍待记入笔录。 -/
@[legal_model] def recordPending : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_044", "2018-04-27", 23, "1"⟩,
       "人民陪审员同合议庭其他组成人员意见分歧的，应当将其意见写入笔录。"⟩
     methods := [.literal]
     conclusion := "只要发生该分歧即应记录，不限于少数意见或重大分歧。"
     scopeNote := "限参审陪审员，未触发本句不排除其他记录要求。"
     externalFacts := ["该陪审员与其他成员是否有分歧，其意见是否已写入笔录。"] },
   fun differs recorded => differs.and recorded.not⟩

@[legal_model, legal_non_action] inductive Member where
  | assessor -- 本庭人民陪审员
  | judge -- 本庭法官
  deriving DecidableEq

@[legal_model] def requesters : LegalModel (List Member) :=
  ⟨{ source := ⟨⟨.registered "cn_02_044", "2018-04-27", 23, "2"⟩, "人民陪审员或者法官"⟩
     methods := [.literal]
     conclusion := "两类成员各自可以要求提请。"
     scopeNote := "仅列请求人，重大分歧另核。" },
   [.assessor, .judge]⟩

@[legal_model] def requesterTerms : LegalModel.EnumerationMapping requesters where
  entries := [("人民陪审员", [.assessor]), ("法官", [.judge])]

@[legal_model] def mayRequest : LegalModel ((Member → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_044", "2018-04-27", 23, "2"⟩,
       "合议庭组成人员意见有重大分歧的，人民陪审员或者法官可以要求合议庭将案件提请院长决定是否提交审判委员会讨论决定。"⟩
     methods := [.literal]
     conclusion := "有重大分歧时，本庭陪审员或法官均可要求合议庭提请院长决定是否提交。"
     scopeNote := "不推定已经要求、院长同意或必须提交。未核实为本庭成员时不评价其权限。"
     externalFacts := ["同一请求者在本庭的两项身份分别核实，双重肯定视为矛盾。成员间是否有重大分歧。"] },
   fun member major =>
     if (requesters.expected.filter fun r => member r == .established).length = 1 then major
     else .undetermined⟩

theorem record_iff (d r : FactStatus) :
    recordPending.expected d r = .established ↔ d = .established ∧ r = .negated := by
  cases d <;> cases r <;> decide

theorem separate_steps (m : FactStatus) :
    recordPending.expected .established .negated = .established ∧
    mayRequest.expected (fun | .assessor => .established | .judge => .negated) m = m ∧
    mayRequest.expected (fun | .judge => .established | .assessor => .negated) m = m ∧
    mayRequest.expected (fun _ => .negated) m = .undetermined ∧
    mayRequest.expected (fun _ => .established) m = .undetermined ∧
    mayRequest.expected (fun _ => .undetermined) m = .undetermined := by
  cases m <;> decide

-- 逐项锁定主引与辅引位置，防止组庭、表决和记录的依据串条。
example :
    [composition.provision, ordinary.provision, mixed.provision, seriousCrime.provision,
     subjects.provision, seven.provision, basicDraw.provision, higherDraw.provision,
     issues.provision, threeVotes.provision, recordPending.provision, requesters.provision, mayRequest.provision].map
        (fun p => (p.article, p.paragraph)) =
      [(14,"1"), (15,"1"), (15,"2"), (16,"1.1"), (16,"1.3"), (16,"1"),
       (19,"1"), (19,"2"), (21,"1"), (21,"1"), (23,"1"), (23,"2"), (23,"2")] := by rfl

example : (ordinary.supporting ++ seven.supporting ++ threeVotes.supporting).map
    (fun s => (s.provision.article, s.provision.paragraph)) =
    [(15,"1.1"), (15,"1.2"), (15,"1.3"), (16,"1.1"), (16,"1.2"),
     (16,"1.3"), (16,"1.4"), (14,"1"), (23,"1")] := by rfl

end CnLaw.Semantics.PeopleAssessors.Panel
