import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Economic.MarketDuties.Transactions

/-!
# 《中华人民共和国外商投资法》准入后的处置与投资保护
2019年3月15日通过，2020年1月1日施行。
https://www.samr.gov.cn/djzcj/zcfg/fl/art/2023/art_d917c2bd3c314c919b8e0beb78f363fc.html

第4、36条沿用第28条已有的领域分类。第20、25、26条分别检查财产干预、
地方承诺和救济。第34、35条区分信息获取和安全审查，最后核第42条过渡期。
每次核同一投资和同一事项。外部事实有矛盾时该事实记为未定。
-/

namespace CnLaw.Semantics.ForeignInvestment.Regime
open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.MarketDuties.Investment

/-- 清单外准入阶段的待遇底线。比较对象和可比性均须核定。 -/
@[legal_model] def nationalTreatment : LegalModel (Option Sector → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2020-01-01"⟩ 4 "2"
        "前款所称准入前国民待遇，是指在投资准入阶段给予外国投资者及其投资不低于本国投资者及其投资的待遇；所称负面清单，是指国家规定在特定领域对外商投资实施的准入特别管理措施。国家对负面清单之外的外商投资，给予国民待遇。"
     methods := [.literal]
     conclusion := "清单外依本款核待遇是否不低于本国投资者及其投资。"
     scopeNote := "只核清单外底线，清单内不在这里评价。"
     externalFacts := ["外国投资者及其投资的领域分类和同等条件下待遇是否不低于本国一方。"] },
   fun sector noWorse => match sector with
   | some .outsideList => noWorse
   | _ => .undetermined⟩

/-- 独立核对更优惠待遇的选择依据。 -/
@[legal_model] def treatyOption : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2020-01-01"⟩ 4 "4"
        "中华人民共和国缔结或者参加的国际条约、协定对外国投资者准入待遇有更优惠规定的，可以按照相关规定执行。"
     methods := [.literal]
     conclusion := "我国缔结或参加且适用于该投资的条约或协定有更优惠准入规定时可以按其执行。"
     scopeNote := "不推定已选择适用或已准入。"
     externalFacts := ["条约或协定对本案适用的资格、更优惠规定。"] },
   FactStatus.and⟩

theorem treatment_and_choice (comparison applicable better : FactStatus) :
    nationalTreatment.expected (some .outsideList) comparison = .negated ∧
      treatyOption.expected applicable better = .established ↔
    comparison = .negated ∧ applicable = .established ∧ better = .established := by
  simp [nationalTreatment, treatyOption, FactStatus.and_eq_established_iff]

example : nationalTreatment.expected (some .outsideList) .undetermined = .undetermined ∧
    treatyOption.expected .established .undetermined = .undetermined := ⟨rfl, rfl⟩

theorem list_limits (met : Bool) (c : FactStatus) :
    nationalTreatment.expected (some (.restricted met)) c = .undetermined ∧
    nationalTreatment.expected (some .prohibited) c = .undetermined ∧
    nationalTreatment.expected none c = .undetermined := by exact ⟨rfl, rfl, rfl⟩

/-- 第36条第1款处理一旦适用，须恢复投资前状态，有违法所得另须没收。 -/
@[legal_model] def restoration : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2020-01-01"⟩ 36 "1"
        "外国投资者投资外商投资准入负面清单规定禁止投资的领域的，由有关主管部门责令停止投资活动，限期处分股份、资产或者采取其他必要措施，恢复到实施投资前的状态；有违法所得的，没收违法所得。"
     methods := [.literal]
     conclusion := "恢复原状不以有违法所得为条件，没收以有违法所得为条件。"
     scopeNote := "只核这两项后果，不选择具体处分措施。"
     externalFacts := ["第一款直接适用或由第二款转入、有无违法所得。"] },
   fun applies gain => (applies, applies.and gain)⟩

/-- 依投资发生时的分类判断限期改正义务、恢复原状和没收。
逾期事实专指该次限制性违规经责令限期改正后届期仍未改正。 -/
@[legal_model] def enforcement :
    LegalModel (FactStatus → Option Sector → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2020-01-01"⟩ 36 "2"
        "外国投资者的投资活动违反外商投资准入负面清单规定的限制性准入特别管理措施的，由有关主管部门责令限期改正，采取必要措施满足准入特别管理措施的要求；逾期不改正的，依照前款规定处理。"
     supporting := [⟨restoration.reading.source, .relatedProvision, "前款也直接适用于禁止领域。没有违法所得时不启动没收。"⟩]
     methods := [.literal, .systematic]
     conclusion := "限制性违规先责令限期改正，逾期不改正才转入第一款。禁止领域直接适用第一款。"
     scopeNote := "仅核有关主管部门对外国投资者实际投资的处理，不判断合同效力或其他责任。"
     externalFacts := ["主体与投资行为、投资当时的清单分类及条件、逾期不改正和违法所得。"] },
   fun covered sector overdue gain =>
     match covered, sector with
     | .established, some .prohibited => (.negated, restoration.expected .established gain)
     | .established, some (.restricted false) => (.established, restoration.expected overdue gain)
     | .established, some (.restricted true)
     | .established, some .outsideList => (.negated, .negated, .negated)
     | _, _ => (.undetermined, .undetermined, .undetermined)⟩

theorem escalation_iff (late gain : FactStatus) :
    (enforcement.expected .established (some (.restricted false)) late gain).2.2 = .established ↔
    late = .established ∧ gain = .established :=
  FactStatus.and_eq_established_iff _ _

theorem correction_first (gain late : FactStatus) :
    enforcement.expected .established (some (.restricted false)) .negated gain =
      (.established, .negated, .negated) ∧
    enforcement.expected .established (some .prohibited) late gain =
      (.negated, .established, gain) ∧
    enforcement.expected .established (some (.restricted false)) .established gain =
      (.established, .established, gain) := by
  cases gain <;> exact ⟨rfl, rfl, rfl⟩

theorem enforcement_evidence (actor late gain : FactStatus) (s : Option Sector)
    (h : actor ≠ .established ∨ s = none) :
    enforcement.expected actor s late gain = (.undetermined, .undetermined, .undetermined) := by
  rcases h with h | rfl
  · cases actor <;> first | contradiction | rfl
  · cases actor <;> rfl

example (late gain : FactStatus) :
    enforcement.expected .established (some .outsideList) late gain = (.negated, .negated, .negated) ∧
    enforcement.expected .established (some (.restricted true)) late gain =
      (.negated, .negated, .negated) := ⟨rfl, rfl⟩

/-- 第20条第2款。分别核例外依据与已经实施征收或征用后的程序、补偿。
即使例外依据不足，也不能据此省略第二句的核查。 -/
@[legal_model] structure Taking where
  /-- 国家对外国投资者投资实施征收或征用。 -/
  covered : FactStatus
  special : FactStatus
  publicNeed : FactStatus
  statutoryBasis : FactStatus
  procedure : FactStatus
  timely : FactStatus
  fair : FactStatus
  reasonable : FactStatus

@[legal_model] def takingCheck : LegalModel (Taking → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2020-01-01"⟩ 20 "2"
        "在特殊情况下，国家为了公共利益的需要，可以依照法律规定对外国投资者的投资实行征收或者征用。征收、征用应当依照法定程序进行，并及时给予公平、合理的补偿。"
     supporting := [⟨.inEdition ⟨"cn_05_055", "2020-01-01"⟩ 20 "1"
        "国家对外国投资者的投资不实行征收。", .relatedProvision, "第一款确立不征收原则。"⟩]
     methods := [.literal]
     conclusion := "特殊情况、公共利益需要和法律依据须并存。法定程序与及时、公平、合理的补偿均须核验。"
     scopeNote := "不定补偿数额，不把征收的市场价值标准自动用于征用。"
     externalFacts := ["行为归属、例外事由、法定依据、程序及补偿各项评价。"] },
   fun t => if t.covered = .established then
     (t.special.and (t.publicNeed.and t.statutoryBasis),
      t.procedure.and (t.timely.and (t.fair.and t.reasonable)))
   else (.undetermined, .undetermined)⟩

theorem taking_requirements (t : Taking) :
    takingCheck.expected t = (.established, .established) ↔
    t.covered = .established ∧ (t.special = .established ∧ t.publicNeed = .established ∧
      t.statutoryBasis = .established) ∧ t.procedure = .established ∧
      t.timely = .established ∧ t.fair = .established ∧ t.reasonable = .established := by
  by_cases h : t.covered = .established <;>
    simp [takingCheck, h, FactStatus.and_eq_established_iff]

theorem defective_procedure (t : Taking) (h : t.covered = .established)
    (p : t.procedure = .negated) : (takingCheck.expected t).2 = .negated := by
  simp [takingCheck, h, p, FactStatus.and]

example (t : Taking) (h : t.covered ≠ .established) :
    takingCheck.expected t = (.undetermined, .undetermined) := by simp [takingCheck, h]

/-- 第25条第1款。核地方各级人民政府及其有关部门对外国投资者或外商投资企业
作出的承诺或订立的合同。主体超出本款时不判其义务。 -/
@[legal_model] def performance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2020-01-01"⟩ 25 "1"
        "地方各级人民政府及其有关部门应当履行向外国投资者、外商投资企业依法作出的政策承诺以及依法订立的各类合同。"
     methods := [.literal]
     conclusion := "核定双方身份后，依法作出承诺或依法订立合同即有履行义务。"
     scopeNote := "一次核一项原承诺或合同，不评价其他请求权。"
     externalFacts := ["双方主体资格、该项承诺或合同的合法成立。政策承诺按实施条例第二十七条核定。"] },
   fun parties lawful => if parties = .established then lawful else .undetermined⟩

/-- 已发生改变。依次输出法定事由、权限与程序是否齐备，以及本款所列事由下的
损失补偿义务。权限或程序瑕疵不消去损失检查。 -/
@[legal_model] def change :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2020-01-01"⟩ 25 "2"
        "因国家利益、社会公共利益需要改变政策承诺、合同约定的，应当依照法定权限和程序进行，并依法对外国投资者、外商投资企业因此受到的损失予以补偿。"
     supporting := [⟨performance.reading.source, .relatedProvision, "前款确定承担履行义务的主体及原约定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "改变须有法定利益需要并依照法定权限和程序。该事由下因改变所受损失须依法补偿。"
     scopeNote := "另核违法变更的其他救济。事由不足不推出免除赔偿。"
     externalFacts := ["双方身份、原约定合法性、国家利益或社会公共利益所需的认定、权限、程序和因果损失。"] },
   fun parties lawful need authority procedure loss =>
     if performance.expected parties lawful = .established then
       (need, authority.and procedure, if need = .established then loss else .undetermined)
     else (.undetermined, .undetermined, .undetermined)⟩

theorem change_conditions (p l n a r d : FactStatus) :
    (change.expected p l n a r d).1 = .established ∧
      (change.expected p l n a r d).2.1 = .established ↔
    p = .established ∧ l = .established ∧ n = .established ∧
      a = .established ∧ r = .established := by
  by_cases hp : p = .established <;> by_cases hl : l = .established <;>
    simp [change, performance, hp, hl, FactStatus.and_eq_established_iff]

theorem loss_independent (p l n a r d : FactStatus) :
    (change.expected p l n a r d).2.2 = .established ↔
    p = .established ∧ l = .established ∧ n = .established ∧ d = .established := by
  by_cases hp : p = .established <;> by_cases hl : l = .established <;>
    simp [change, performance, hp, hl]
  split <;> simp_all

example (a r d : FactStatus) :
    change.expected .established .established .negated a r d =
      (.negated, a.and r, .undetermined) := rfl

/-- 第26条第2款。判断是否属于可申请协调的争议，不判断是否受理。 -/
@[legal_model] def coordination : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2020-01-01"⟩ 26 "2"
        "外商投资企业或者其投资者认为行政机关及其工作人员的行政行为侵犯其合法权益的，可以通过外商投资企业投诉工作机制申请协调解决。"
     methods := [.literal]
     conclusion := "以企业或其投资者认为行政行为侵犯其合法权益为条件，无须先证明实际侵权。"
     scopeNote := "不涉及一般政策建议。"
     externalFacts := ["外商投资企业或其投资者身份、是否提出本款所指侵权主张。"] },
   fun claimant alleges => if claimant = .established then alleges else .undetermined⟩

/-- 第26条第3款。第一项核申请协调后是否仍有至少一条法定救济途径，后两项分别核复议和诉讼。
两个救济输入各自包括期限、复议前置、终局性等适用条件。 -/
@[legal_model] def remedies :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2020-01-01"⟩ 26 "3"
        "外商投资企业或者其投资者认为行政机关及其工作人员的行政行为侵犯其合法权益的，除依照前款规定通过外商投资企业投诉工作机制申请协调解决外，还可以依法申请行政复议、提起行政诉讼。"
     supporting := [⟨coordination.reading.source, .relatedProvision, "前款界定申请协调的争议。"⟩]
     methods := [.literal, .systematic]
     conclusion := "申请协调不是复议、诉讼的前置或排除事由，两项救济仍各有法定条件。"
     scopeNote := "不判断投诉是否继续处理，不计算期限。"
     externalFacts := ["申请主体、侵权主张、是否已申请协调、复议和诉讼各自条件。"] },
   fun claimant alleges filed review suit =>
     if coordination.expected claimant alleges = .established then
       (filed.and (review.or suit), review, suit)
     else (.undetermined, .undetermined, .undetermined)⟩

theorem filing_neutral (c h f g r s : FactStatus) :
    (remedies.expected c h f r s).2 = (remedies.expected c h g r s).2 := by
  simp only [remedies]
  split <;> rfl

example (filed r s : FactStatus) :
    (remedies.expected .established .established filed r s).1 = .established ↔
    filed = .established ∧ (r = .established ∨ s = .established) := by
  cases filed <;> cases r <;> cases s <;> decide

theorem suit_without_review (c h f r s : FactStatus) :
    (remedies.expected c h f r s).2 = (.negated, .established) ↔
    c = .established ∧ h = .established ∧ r = .negated ∧ s = .established := by
  by_cases hc : c = .established <;> by_cases hh : h = .established <;>
    simp [remedies, coordination, hc, hh]

/-- 第34条第2款。第一项核同一信息是否违反禁止重复要求的规定，
第二项核确有必要且不能共享取得这两个条件是否同时具备。 -/
@[legal_model] def reporting :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2020-01-01"⟩ 34 "2"
        "外商投资信息报告的内容和范围按照确有必要的原则确定；通过部门信息共享能够获得的投资信息，不得再行要求报送。"
     methods := [.literal]
     conclusion := "能通过部门共享获得即禁止再要求报送，必要性不能消除此禁令。"
     scopeNote := "只核报告制度内同一信息，不直接推出报送义务或罚款。"
     externalFacts := ["确有必要、部门共享可得、实际再行要求报送。"] },
   fun necessary available requested =>
     (available.and requested, necessary.and available.not)⟩

theorem repeat_bar (necessary available requested : FactStatus) :
    (reporting.expected necessary available requested).1 = .established ↔
    available = .established ∧ requested = .established :=
  FactStatus.and_eq_established_iff _ _

theorem necessity_insufficient (request : FactStatus) :
    (reporting.expected .established .established request).2 = .negated ∧
    (reporting.expected .established .undetermined request).2 = .undetermined ∧
    (reporting.expected .established .negated request).2 = .established := by
  exact ⟨rfl, rfl, rfl⟩

example (request : FactStatus) :
    (reporting.expected .negated .negated request).2 = .negated := rfl

/-- 第35条第1款。现实影响与潜在影响分别取证。 -/
@[legal_model] def securityReview : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2020-01-01"⟩ 35 "1"
        "国家建立外商投资安全审查制度，对影响或者可能影响国家安全的外商投资进行安全审查。"
     methods := [.literal]
     conclusion := "有现实影响或有潜在影响即属于本款审查范围。"
     scopeNote := "限已核定的外商投资，不判断主动申报范围。"
     externalFacts := ["对国家安全已有影响、存在潜在影响。"] },
   FactStatus.or⟩

/-- 第35条第2款。审查范围与决定终局性分别核定。 -/
@[legal_model] def security :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2020-01-01"⟩ 35 "2"
        "依法作出的安全审查决定为最终决定。"
     supporting := [⟨securityReview.reading.source, .relatedProvision, "第一款确定审查范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "风险触发审查不等于已有最终决定。须有依法作出的安全审查决定才确认终局性。"
     scopeNote := "未确认依法作出时不反推决定必可诉。"
     externalFacts := ["现实与潜在影响、安全审查决定是否存在、该决定是否依法作出。"] },
   fun actual potential issued lawful =>
     (securityReview.expected actual potential,
      if issued = .established ∧ lawful = .established then .established else .undetermined)⟩

theorem review_and_finality (a p i l : FactStatus) :
    security.expected a p i l = (.established, .established) ↔
    (a = .established ∨ p = .established) ∧ i = .established ∧ l = .established := by
  have hor : a.or p = .established ↔ a = .established ∨ p = .established := by
    cases a <;> cases p <;> decide
  simp [security, securityReview, hor]

example (a p : FactStatus) :
    (security.expected a p .negated .established).2 = .undetermined ∧
    (security.expected a p .established .negated).2 = .undetermined := by
  simp [security]

theorem potential_alone (l : FactStatus) :
    security.expected .negated .established .undetermined l =
      (.established, .undetermined) := by simp [security, securityReview, FactStatus.or]

/-- 三部旧法分别对应合资、外资、合作企业。 -/
@[legal_model, legal_non_action] inductive FormationLaw where
  | equityJointVenture | foreignOwned | cooperativeJointVenture
  deriving DecidableEq

@[legal_model] def formerLaws : LegalModel (List FormationLaw) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2020-01-01"⟩ 42 "2"
        "本法施行前依照《中华人民共和国中外合资经营企业法》、《中华人民共和国外资企业法》、《中华人民共和国中外合作经营企业法》设立的外商投资企业"
     methods := [.literal]
     conclusion := "依其中一部法律设立即可满足设立依据要求。"
     scopeNote := "只列举设立依据，施行前设立的时间条件另核。" },
   [.equityJointVenture, .foreignOwned, .cooperativeJointVenture]⟩

@[legal_model] def formerLawTerms : LegalModel.EnumerationMapping formerLaws :=
  { entries := [("《中华人民共和国中外合资经营企业法》", [.equityJointVenture]),
                ("《中华人民共和国外资企业法》", [.foreignOwned]),
                ("《中华人民共和国中外合作经营企业法》", [.cooperativeJointVenture])] }

/-- 只有已查实属外商投资企业且依特定旧法设立才传入该法，否则传入 none。
不从登记年份推定设立依据。 -/
@[legal_model] def existingEnterprise : LegalModel (Option FormationLaw → Option Ymd → FactStatus) :=
  ⟨{ source := formerLaws.reading.source
     methods := [.literal]
     conclusion := "须依据所列旧法且设立在施行日前。施行后仍称依旧法设立，须复核资料。"
     scopeNote := "仅筛选本款过渡安排的适用主体。"
     externalFacts := ["已查实的外商投资企业设立依据及设立日。"] },
   fun law formed => match law, formed with
   | some basis, some d =>
     if basis ∈ formerLaws.expected ∧ d.valid ∧ d.year < 2020 then .established else .undetermined
   | _, _ => .undetermined⟩

theorem prior_formation (basis : FormationLaw) (d : Ymd) :
    existingEnterprise.expected (some basis) (some d) = .established ↔
    d.valid = true ∧ d.year ≤ 2019 := by
  have h : basis ∈ formerLaws.expected := by cases basis <;> decide
  simp [existingEnterprise, h, Nat.lt_succ_iff]

theorem formation_unknown (law : Option FormationLaw) (day : Option Ymd) (d : Ymd)
    (h : d.valid = false ∨ 2020 ≤ d.year) :
    existingEnterprise.expected none day = .undetermined ∧
    existingEnterprise.expected law none = .undetermined ∧
    existingEnterprise.expected law (some d) = .undetermined := by
  cases law <;> rcases h with h | h <;> simp [existingEnterprise, h] <;> omega

/-- 第42条第2款。以查询日所在公历年判断能否援引五年过渡规定。
旧法设立资格包括施行前设立及所依法律，两端恰为元旦，无须把年换算成固定天数。 -/
@[legal_model] def retention : LegalModel (FactStatus → Option Ymd → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2020-01-01"⟩ 42 "2"
        "本法施行前依照《中华人民共和国中外合资经营企业法》、《中华人民共和国外资企业法》、《中华人民共和国中外合作经营企业法》设立的外商投资企业，在本法施行后五年内可以继续保留原企业组织形式等。具体实施办法由国务院规定。"
     supporting := [⟨.inEdition ⟨"cn_05_055", "2020-01-01"⟩ 42 "1"
        "本法自2020年1月1日起施行。《中华人民共和国中外合资经营企业法》、《中华人民共和国外资企业法》、《中华人民共和国中外合作经营企业法》同时废止。", .relatedProvision, "仅取本法施行日作为过渡起点。"⟩]
     methods := [.literal, .systematic]
     conclusion := "施行当日进入过渡期，依实施条例第四十四条，2025年1月1日起已越过保留窗口。"
     scopeNote := "仅判断原企业组织形式的保留依据，不判断企业存续或登记申请结果。"
     externalFacts := ["前项核得的主体资格、查询日期。"] },
   fun eligible date => match date with
   | none => .undetermined
   | some d => if eligible = .established ∧ d.valid then
       .ofBool (decide (2020 ≤ d.year ∧ d.year < 2020 + 5))
     else .undetermined⟩

theorem retention_window (e : FactStatus) (d : Ymd) :
    retention.expected e (some d) = .established ↔
    e = .established ∧ d.valid = true ∧ 2020 ≤ d.year ∧ d.year ≤ 2024 := by
  by_cases h : e = .established ∧ d.valid = true
  · simp [retention, h.1, h.2, FactStatus.ofBool]
    split <;> simp_all <;> omega
  · simp [retention, h]
    exact fun he hd => (h ⟨he, hd⟩).elim

theorem missing_date (e : FactStatus) (d : Ymd) (bad : d.valid = false) :
    retention.expected e none = .undetermined ∧
    retention.expected e (some d) = .undetermined := by simp [retention, bad]

theorem transition_edges (law : FormationLaw) (formed : Ymd)
    (valid : formed.valid = true) (before : formed.year ≤ 2019) :
    let e := existingEnterprise.expected (some law) (some formed)
    retention.expected e (some ⟨2019,12,31⟩) = .negated ∧
    retention.expected e (some ⟨2020,1,1⟩) = .established ∧
    retention.expected e (some ⟨2020,1,2⟩) = .established ∧
    retention.expected e (some ⟨2024,12,31⟩) = .established ∧
    retention.expected e (some ⟨2025,1,1⟩) = .negated ∧
    retention.expected e (some ⟨2025,1,2⟩) = .negated := by
  dsimp only
  rw [(prior_formation law formed).mpr ⟨valid, before⟩]
  decide

example (law : FormationLaw) :
    retention.expected (existingEnterprise.expected (some law) (some ⟨2019,12,31⟩))
      (some ⟨2020,1,1⟩) = .established ∧
    retention.expected (existingEnterprise.expected (some law) (some ⟨2020,1,1⟩))
      (some ⟨2020,1,2⟩) = .undetermined := by
  cases law <;> decide

-- 条款错置不改变计算结果。单独核对各主引位置，尤其是同条不同款的分工。
example :
    [nationalTreatment.reading.source, treatyOption.reading.source,
     restoration.reading.source, enforcement.reading.source, takingCheck.reading.source,
     performance.reading.source, change.reading.source, coordination.reading.source,
     remedies.reading.source, reporting.reading.source, securityReview.reading.source,
     security.reading.source, formerLaws.reading.source, existingEnterprise.reading.source,
     retention.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(4, "2"), (4, "4"), (36, "1"), (36, "2"), (20, "2"), (25, "1"), (25, "2"),
     (26, "2"), (26, "3"), (34, "2"), (35, "1"), (35, "2"), (42, "2"), (42, "2"),
     (42, "2")] := by rfl

end CnLaw.Semantics.ForeignInvestment.Regime
