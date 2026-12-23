import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国退役军人保障法》第三章退役金的领取条件与停发起点
2020-11-11 通过，2021-01-01 施行（cn_06_026，第85条）。仅处理该版。
退役军人事务部转载中国人大网正文：
https://www.mva.gov.cn/fuwu/xxfw/qywh/202011/t20201126_43373.html

第27条另核退役军人事务部法律法规栏：
https://www.mva.gov.cn/gongkai/zfxxgkpt/fdzdgknr/fgzc/202112/t20211224_54637.html

第21、22条逐月领取 → 第22、23条一次性领取 → 第27条按两类任职事件分别核对停发。
各项均为同一人的外部事实。年限达标与安置方式分别取证，不在本法中补写具体年数。
领取条款只判断其正面条件，不代表当月实发。停发只判断该条起点是否已到，不决定恢复待遇。
-/

namespace CnLaw.Semantics.VeteransProtection
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 依第21、22条分别核定退役身份。年限按该人适用的规定判断，逐月安置须已核定。 -/
@[legal_model] structure Placement where
  officer : FactStatus
  nco : FactStatus
  serviceMet : FactStatus
  monthly : FactStatus

@[legal_source] def art21p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_026", "2020-11-11", 21, "1"⟩
  quotation := "对退役的军官，国家采取退休、转业、逐月领取退役金、复员等方式妥善安置。"

@[legal_source] def art21p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_026", "2020-11-11", 21, "4"⟩
  quotation := "服现役满规定年限，以逐月领取退役金方式安置的，按照国家有关规定逐月领取退役金。"

@[legal_source] def art22p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_026", "2020-11-11", 22, "1"⟩
  quotation := "对退役的军士，国家采取逐月领取退役金、自主就业、安排工作、退休、供养等方式妥善安置。"

@[legal_source] def art22p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_026", "2020-11-11", 22, "2"⟩
  quotation := "服现役满规定年限，以逐月领取退役金方式安置的，按照国家有关规定逐月领取退役金。"

@[legal_source] def art24p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_026", "2020-11-11", 24, "1"⟩
  quotation := "退休、转业、逐月领取退役金、复员、自主就业、安排工作、供养等安置方式的适用条件，按照相关法律法规执行。"


/-- 同一逐月规则覆盖两类退役人员，未查清一种身份不排除另一种已证实的身份。 -/
@[legal_model] def monthlyBasis : LegalModel (Placement → FactStatus) :=
  ⟨{ source := art21p4
     supporting := [⟨art21p1, .relatedProvision, "本版第21条首款限定退役军官。"⟩,
       ⟨art22p1, .relatedProvision, "本版第22条首款限定退役军士。"⟩,
       ⟨art22p2, .relatedProvision, "军士的逐月领取条件与军官并列。"⟩,
       ⟨art24p1, .relatedProvision, "安置方式的适用条件另依相关法律法规。"⟩]
     methods := [.literal, .systematic]
     conclusion := "军官、军士任一身份成立后，仍须同时满足规定年限和逐月安置。"
     scopeNote := "仅判断两款明示的领取基础，不选择安置方式或测算金额。"
     externalFacts := ["退役身份、适用年限是否已满、是否按逐月领取退役金方式安置。"] },
   fun p => ((p.officer.or p.nco).and p.serviceMet).and p.monthly⟩

/-- 任一身份足够，但达到年限不能替代逐月安置。 -/
theorem monthly_iff (p : Placement) :
    monthlyBasis.expected p = .established ↔
      (p.officer = .established ∨ p.nco = .established) ∧
      p.serviceMet = .established ∧ p.monthly = .established := by
  simp only [monthlyBasis, FactStatus.and_eq_established_iff, and_assoc]
  cases p.officer <;> cases p.nco <;> simp [FactStatus.or]

@[legal_source] def art22p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_026", "2020-11-11", 22, "3"⟩
  quotation := "服现役不满规定年限，以自主就业方式安置的，领取一次性退役金。"

@[legal_source] def art23p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_026", "2020-11-11", 23, "1"⟩
  quotation := "对退役的义务兵，国家采取自主就业、安排工作、供养等方式妥善安置。"

@[legal_source] def art23p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_026", "2020-11-11", 23, "2"⟩
  quotation := "以自主就业方式安置的，领取一次性退役金。"


/-- 对军士读取“不满规定年限”的独立认定，不把缺少达标证据当成不满。
义务兵适用第23条，不移植军士的年限条件。 -/
@[legal_model] def lumpSum : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art22p3
     supporting := [⟨art22p1, .relatedProvision, "第22条规定退役军士。"⟩,
       ⟨art23p1, .relatedProvision, "第23条规定退役义务兵。"⟩,
       ⟨art23p2, .relatedProvision, "义务兵自主就业的领取条件单列。"⟩]
     methods := [.literal, .systematic]
     conclusion := "自主就业为共同安置条件，仅军士分支另要求服现役不满规定年限。"
     scopeNote := "仅核对两款一次性退役金，不将自主就业等同于实际找到工作。"
     externalFacts := ["退役军士身份、退役义务兵身份、军士服现役不满规定年限、自主就业安置。"] },
   fun nco conscript short independent => ((nco.and short).or conscript).and independent⟩

/-- 军士分支中年限不明时，即使已经自主就业安置也不能确认领取。 -/
theorem nco_lump_sum (short independent : FactStatus) :
    lumpSum.expected .established .negated short independent = .established ↔
      short = .established ∧ independent = .established := by
  cases short <;> cases independent <;> decide

/-- 义务兵分支的三值结果只随自主就业安置事实变化。 -/
theorem conscript_lump_sum (short independent : FactStatus) :
    lumpSum.expected .negated .established short independent = independent := by
  cases short <;> cases independent <;> decide

example : lumpSum.expected .established .negated .undetermined .established = .undetermined ∧
    lumpSum.expected .negated .established .undetermined .established = .established := by decide

/-! ### 与《退役军人安置条例》第21条第1款对读
国务院、中央军事委员会令第787号，2024-07-29 公布，2024-09-01 施行。
https://www.mva.gov.cn/sy/xx/bnxx/202408/t20240802_432456.html
仅比较两版同时适用时各款的正面条件，不把一款未命中解释为禁止给付。 -/

@[legal_source] def regulation21p1 : LawSource.SourceText where
  provision := ⟨.pending "moj-1730" "退役军人安置条例", "2024-09-01", 21, "1"⟩
  quotation := "对自主就业的退役军士和义务兵，根据其服现役年限发放一次性退役金。"

@[legal_model] def regulationBasis : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := regulation21p1
     methods := [.literal]
     conclusion := "军士或义务兵已属自主就业安置时，服现役年限是计发依据，本款未另列年限上限。"
     scopeNote := "只判发放对象，不计算金额，不从当事人意愿推定安置已生效。"
     externalFacts := ["退役军士身份、退役义务兵身份、依法核定的自主就业安置。"] },
   fun nco conscript independent => (nco.or conscript).and independent⟩

/-- 复核线索：若已依法自主就业安置，退役军士在本法第22条第3款的年限事实
被否定或未定时仍进入条例对象范围。这里不证明某人已取得该安置，也不推出规范冲突。 -/
theorem nco_scope_difference (short : FactStatus) :
    regulationBasis.expected .established .negated .established = .established ∧
    lumpSum.expected .established .negated short .established = short := by
  cases short <;> decide

@[legal_source] def art27p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_026", "2020-11-11", 27, "1"⟩
  quotation := "以逐月领取退役金方式安置的退役军官和军士，被录用为公务员或者聘用为事业单位工作人员的，自被录用、聘用下月起停发退役金，其待遇按照公务员、事业单位工作人员管理相关法律法规执行。"


/-- 第27条任职后的人员类别，不表示录用、聘用行为本身。 -/
@[legal_model, legal_non_action] inductive Post where
  | civilServant  -- 公务员
  | institutionStaff  -- 事业单位工作人员
  deriving DecidableEq

@[legal_model] def posts : LegalModel (List Post) :=
  ⟨{ source := art27p1
     methods := [.literal]
     conclusion := "两类身份分别对应公务员录用和事业单位工作人员聘用。"
     scopeNote := "仅列本条触发身份，不以一般就业替代。" },
   [.civilServant, .institutionStaff]⟩

@[legal_model] def postMapping : LegalModel.EnumerationMapping posts :=
  { entries := [("公务员", [.civilServant]), ("事业单位工作人员", [.institutionStaff])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 每类事件独立记录是否发生及其日期。缺日或无效日期不代表没有发生。 -/
@[legal_model] structure Appointment where
  occurred : FactStatus
  date : Option Ymd

/-- 月序只比较公历年月。日期有效性由调用处核验。 -/
@[legal_auxiliary "把公历年月转换为连续月序，消除跨年时月份回绕"]
def monthIndex (d : Ymd) : Nat := d.year * 12 + d.month

/-- 查询日与事件日均合法才比较月份。已排除的事件即使缺日也不触发。 -/
@[legal_model] def reached (a : Appointment) (q : Ymd) : FactStatus :=
  a.occurred.and (match a.date with
    | some d => if d.valid && q.valid then FactStatus.ofBool (decide (monthIndex d < monthIndex q))
                else .undetermined
    | none => .undetermined)

@[legal_model] def stop : LegalModel (Placement → (Post → Appointment) → Ymd → FactStatus) :=
  ⟨{ source := art27p1
     methods := [.literal]
     conclusion := "逐月安置的退役军官或军士，任一路径已到录用或聘用的下一公历月即触发停发。"
     scopeNote := "不另审服役年限，不推断当月应付、其他停发事由或后续待遇。"
     assumptions := ["按公历月比较，任职当月不计入；日期缺失或无效时保留时间未定。"]
     externalFacts := ["退役身份及逐月安置、公务员录用与事业单位工作人员聘用各自的事实、日期及查询日。"] },
   fun p events q => ((p.officer.or p.nco).and p.monthly).and
     ((reached (events .civilServant) q).or (reached (events .institutionStaff) q))⟩

/-- 两类任职分别核对日期。已知任一条路径满足即可，另一条未定不阻断。 -/
theorem stop_iff (p : Placement) (e : Post → Appointment) (q : Ymd) :
    stop.expected p e q = .established ↔
      (p.officer = .established ∨ p.nco = .established) ∧ p.monthly = .established ∧
      ∃ j d, (e j).occurred = .established ∧ (e j).date = some d ∧
        d.valid = true ∧ q.valid = true ∧ monthIndex d < monthIndex q := by
  have either (x y : FactStatus) :
      x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  have dated (a : Appointment) :
      reached a q = .established ↔ ∃ d, a.occurred = .established ∧ a.date = some d ∧
        d.valid = true ∧ q.valid = true ∧ monthIndex d < monthIndex q := by
    unfold reached
    rw [FactStatus.and_eq_established_iff]
    cases h : a.date with
    | none => simp
    | some d =>
      simp only [Option.some.injEq]
      by_cases hv : d.valid = true ∧ q.valid = true
      · by_cases ht : monthIndex d < monthIndex q <;> simp [hv.1, hv.2, ht, FactStatus.ofBool]
      · simp [Bool.and_eq_true, hv]
        exact fun _ hd hq => (hv ⟨hd,hq⟩).elim
  simp only [stop, FactStatus.and_eq_established_iff, either, dated, and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro (h | h)
    · exact ⟨.civilServant, h⟩
    · exact ⟨.institutionStaff, h⟩
  · rintro ⟨j,h⟩
    cases j
    · exact .inl h
    · exact .inr h

/-- 逐月领取基础已确认、仅发生一次事业单位聘用时，同月未触发，月序加一即触发。
同月和下月的查询日期均可任取有效日，无须等到聘用日的对应日。 -/
theorem next_month (p : Placement) (hp : monthlyBasis.expected p = .established)
    (d same next : Ymd) (hd : d.valid = true) (hs : same.valid = true) (hn : next.valid = true)
    (hsame : monthIndex same = monthIndex d) (hnext : monthIndex next = monthIndex d + 1) :
    let e : Post → Appointment
      | .civilServant => ⟨.negated, none⟩
      | .institutionStaff => ⟨.established, some d⟩
    stop.expected p e same = .negated ∧ stop.expected p e next = .established := by
  simp only [monthlyBasis, FactStatus.and_eq_established_iff] at hp
  simp [stop, hp.1.1, hp.2, reached, hd, hs, hn, hsame, hnext]
  <;> decide

/-- 未按逐月方式安置时，无论任职记录如何，均不能据本条停发。 -/
theorem no_monthly_no_stop (p : Placement) (e : Post → Appointment) (q : Ymd) :
    stop.expected { p with monthly := .negated } e q = .negated := by
  simp only [stop]
  cases p.officer <;> cases p.nco <;> rfl

/-- 唯一已发生的公务员录用缺日或日期无效，或查询日无效，时间结论保持未定。 -/
theorem unresolved_date (years : FactStatus) (date : Option Ymd) (q : Ymd)
    (h : date = none ∨ (∃ d, date = some d ∧ d.valid = false) ∨ q.valid = false) :
    stop.expected ⟨.established, .negated, years, .established⟩
      (fun | .civilServant => ⟨.established, date⟩ | .institutionStaff => ⟨.negated, none⟩)
      q = .undetermined := by
  rcases h with rfl | ⟨d,rfl,hd⟩ | hq
  · rfl
  · simp [stop, reached, hd, FactStatus.or, FactStatus.and]
  · cases date <;> simp [stop, reached, hq, FactStatus.or, FactStatus.and]

/-- 事业单位聘用当月未到起点，次年一月已到。年限材料缺失不重开安置审查。 -/
example :
    let p : Placement := ⟨.negated, .established, .undetermined, .established⟩
    let e : Post → Appointment
      | .civilServant => ⟨.negated, none⟩
      | .institutionStaff => ⟨.established, some ⟨2024,12,31⟩⟩
    monthlyBasis.expected p = .undetermined ∧
    stop.expected p e ⟨2024,12,31⟩ = .negated ∧
    stop.expected p e ⟨2025,1,1⟩ = .established := by decide

/-- 闰日录用，另一条路径未查清。不得据此提前停发或推迟到三月底。 -/
example :
    let p : Placement := ⟨.established, .negated, .established, .established⟩
    let e : Post → Appointment
      | .civilServant => ⟨.established, some ⟨2024,2,29⟩⟩
      | .institutionStaff => ⟨.undetermined, none⟩
    monthlyBasis.expected p = .established ∧
    stop.expected p e ⟨2024,2,29⟩ = .undetermined ∧
    stop.expected p e ⟨2024,3,1⟩ = .established := by decide

/-! ## NormVerify 逐条原文—规则机器对照投影（第21、22、23、24、27条） -/

/-- 第21条第1款：国家对退役军官的妥善安置方式。 -/
@[legal_model, legal_non_action] inductive Art21p1Clause where
  | placeRetiredOfficers
  deriving DecidableEq, Repr

@[legal_model] def art21p1Scope : LegalModel (List Art21p1Clause) :=
  art21p1.literalModel
    "对退役的军官，国家采取退休、转业、逐月领取退役金、复员等方式妥善安置。"
    "对应第21条第1款。"
    [.placeRetiredOfficers]

@[legal_model] def art21p1Mapping : LegalModel.EnumerationMapping art21p1Scope :=
  art21p1Scope.mapSingle "对退役的军官，国家采取退休、转业、逐月领取退役金、复员等方式妥善安置。"

@[norm_projection] def art21p1Projection :
    LegalModel.EnumerationProjection art21p1Scope :=
  art21p1Mapping.statement .other "国家"
    (decode := art21p1Mapping.decodeExact
      "对退役的军官采取退休、转业、逐月领取退役金、复员等方式妥善安置"
      "对退役的军官，国家采取退休、转业、逐月领取退役金、复员等方式妥善安置。")

/-- 第21条第2款：以退休方式移交人民政府安置的服务管理与待遇保障义务。 -/
@[legal_model, legal_non_action] inductive Art21p2Clause where
  | manageRetiredOfficerBenefits
  deriving DecidableEq, Repr

@[legal_model] def art21p2Scope : LegalModel (List Art21p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 21) "2"
    "以退休方式移交人民政府安置的，由安置地人民政府按照国家保障与社会化服务相结合的方式，做好服务管理工作，保障其待遇。").literalModel
    "以退休方式移交人民政府安置的，安置地人民政府做好服务管理并保障其待遇。"
    "对应第21条第2款。"
    [.manageRetiredOfficerBenefits]

@[legal_model] def art21p2Mapping : LegalModel.EnumerationMapping art21p2Scope :=
  art21p2Scope.mapSingle
    "以退休方式移交人民政府安置的，由安置地人民政府按照国家保障与社会化服务相结合的方式，做好服务管理工作，保障其待遇。"

@[norm_projection] def art21p2Projection :
    LegalModel.EnumerationProjection art21p2Scope :=
  art21p2Mapping.statement .duty "安置地人民政府"
    (decode := art21p2Mapping.decodeExact
      "按照国家保障与社会化服务相结合的方式，做好服务管理工作，保障其待遇"
      "以退休方式移交人民政府安置的，由安置地人民政府按照国家保障与社会化服务相结合的方式，做好服务管理工作，保障其待遇。")
    (prerequisites := ["以退休方式移交人民政府安置"])

/-- 第21条第3款：以转业方式安置的岗位安排与职务职级确定。 -/
@[legal_model, legal_non_action] inductive Art21p3Clause where
  | assignTransferredOfficerPost
  deriving DecidableEq, Repr

@[legal_model] def art21p3Scope : LegalModel (List Art21p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 21) "3"
    "以转业方式安置的，由安置地人民政府根据其德才条件以及服现役期间的职务、等级、所做贡献、专长等和工作需要安排工作岗位，确定相应的职务职级。").literalModel
    "以转业方式安置的，安置地人民政府安排工作岗位并确定相应职务职级。"
    "对应第21条第3款。"
    [.assignTransferredOfficerPost]

@[legal_model] def art21p3Mapping : LegalModel.EnumerationMapping art21p3Scope :=
  art21p3Scope.mapSingle
    "以转业方式安置的，由安置地人民政府根据其德才条件以及服现役期间的职务、等级、所做贡献、专长等和工作需要安排工作岗位，确定相应的职务职级。"

@[norm_projection] def art21p3Projection :
    LegalModel.EnumerationProjection art21p3Scope :=
  art21p3Mapping.statement .duty "安置地人民政府"
    (decode := art21p3Mapping.decodeExact
      "根据其德才条件以及服现役期间的职务、等级、所做贡献、专长等和工作需要安排工作岗位，确定相应的职务职级"
      "以转业方式安置的，由安置地人民政府根据其德才条件以及服现役期间的职务、等级、所做贡献、专长等和工作需要安排工作岗位，确定相应的职务职级。")
    (prerequisites := ["以转业方式安置"])

/-- 第21条第4款：军官逐月领取退役金权利。 -/
@[legal_model, legal_non_action] inductive Art21p4Clause where
  | officerMonthlyPayRight
  deriving DecidableEq, Repr

@[legal_model] def art21p4Scope : LegalModel (List Art21p4Clause) :=
  art21p4.literalModel
    "服现役满规定年限并以逐月领取退役金方式安置的军官逐月领取退役金。"
    "对应第21条第4款。"
    [.officerMonthlyPayRight]

@[legal_model] def art21p4Mapping : LegalModel.EnumerationMapping art21p4Scope :=
  art21p4Scope.mapSingle "服现役满规定年限，以逐月领取退役金方式安置的，按照国家有关规定逐月领取退役金。"

@[norm_projection] def art21p4Projection :
    LegalModel.EnumerationProjection art21p4Scope :=
  art21p4Mapping.statement .right "服现役满规定年限的军官"
    (decode := art21p4Mapping.decodeExact
      "按照国家有关规定逐月领取退役金"
      "服现役满规定年限，以逐月领取退役金方式安置的，按照国家有关规定逐月领取退役金。")
    (prerequisites := ["服现役满规定年限", "以逐月领取退役金方式安置"])
    (proceduralTiming := some "逐月")

/-- 第21条第5款：以复员方式安置军官领取复员费权利。 -/
@[legal_model, legal_non_action] inductive Art21p5Clause where
  | officerDemobilizationPayRight
  deriving DecidableEq, Repr

@[legal_model] def art21p5Scope : LegalModel (List Art21p5Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 21) "5"
    "以复员方式安置的，按照国家有关规定领取复员费。").literalModel
    "以复员方式安置的军官按照国家有关规定领取复员费。"
    "对应第21条第5款。"
    [.officerDemobilizationPayRight]

@[legal_model] def art21p5Mapping : LegalModel.EnumerationMapping art21p5Scope :=
  art21p5Scope.mapSingle "以复员方式安置的，按照国家有关规定领取复员费。"

@[norm_projection] def art21p5Projection :
    LegalModel.EnumerationProjection art21p5Scope :=
  art21p5Mapping.statement .right "以复员方式安置的军官"
    (decode := art21p5Mapping.decodeExact
      "按照国家有关规定领取复员费"
      "以复员方式安置的，按照国家有关规定领取复员费。")
    (prerequisites := ["以复员方式安置"])

/-- 第22条第1款：国家对退役军士的妥善安置方式。 -/
@[legal_model, legal_non_action] inductive Art22p1Clause where
  | placeRetiredNcos
  deriving DecidableEq, Repr

@[legal_model] def art22p1Scope : LegalModel (List Art22p1Clause) :=
  art22p1.literalModel
    "对退役的军士，国家采取逐月领取退役金、自主就业、安排工作、退休、供养等方式妥善安置。"
    "对应第22条第1款。"
    [.placeRetiredNcos]

@[legal_model] def art22p1Mapping : LegalModel.EnumerationMapping art22p1Scope :=
  art22p1Scope.mapSingle "对退役的军士，国家采取逐月领取退役金、自主就业、安排工作、退休、供养等方式妥善安置。"

@[norm_projection] def art22p1Projection :
    LegalModel.EnumerationProjection art22p1Scope :=
  art22p1Mapping.statement .other "国家"
    (decode := art22p1Mapping.decodeExact
      "对退役的军士采取逐月领取退役金、自主就业、安排工作、退休、供养等方式妥善安置"
      "对退役的军士，国家采取逐月领取退役金、自主就业、安排工作、退休、供养等方式妥善安置。")

/-- 第22条第2款：军士逐月领取退役金权利。 -/
@[legal_model, legal_non_action] inductive Art22p2Clause where
  | ncoMonthlyPayRight
  deriving DecidableEq, Repr

@[legal_model] def art22p2Scope : LegalModel (List Art22p2Clause) :=
  art22p2.literalModel
    "服现役满规定年限并以逐月领取退役金方式安置的军士逐月领取退役金。"
    "对应第22条第2款。"
    [.ncoMonthlyPayRight]

@[legal_model] def art22p2Mapping : LegalModel.EnumerationMapping art22p2Scope :=
  art22p2Scope.mapSingle "服现役满规定年限，以逐月领取退役金方式安置的，按照国家有关规定逐月领取退役金。"

@[norm_projection] def art22p2Projection :
    LegalModel.EnumerationProjection art22p2Scope :=
  art22p2Mapping.statement .right "服现役满规定年限的军士"
    (decode := art22p2Mapping.decodeExact
      "按照国家有关规定逐月领取退役金"
      "服现役满规定年限，以逐月领取退役金方式安置的，按照国家有关规定逐月领取退役金。")
    (prerequisites := ["服现役满规定年限", "以逐月领取退役金方式安置"])
    (proceduralTiming := some "逐月")

/-- 第22条第3款：军士一次性退役金权利。 -/
@[legal_model, legal_non_action] inductive Art22p3Clause where
  | ncoLumpSumPayRight
  deriving DecidableEq, Repr

@[legal_model] def art22p3Scope : LegalModel (List Art22p3Clause) :=
  art22p3.literalModel
    "服现役不满规定年限、以自主就业方式安置的军士领取一次性退役金。"
    "对应第22条第3款。"
    [.ncoLumpSumPayRight]

@[legal_model] def art22p3Mapping : LegalModel.EnumerationMapping art22p3Scope :=
  art22p3Scope.mapSingle "服现役不满规定年限，以自主就业方式安置的，领取一次性退役金。"

@[norm_projection] def art22p3Projection :
    LegalModel.EnumerationProjection art22p3Scope :=
  art22p3Mapping.statement .right "服现役不满规定年限的军士"
    (decode := art22p3Mapping.decodeExact
      "领取一次性退役金"
      "服现役不满规定年限，以自主就业方式安置的，领取一次性退役金。")
    (prerequisites := ["服现役不满规定年限", "以自主就业方式安置"])
    (quantityConstraint := some "一次性退役金")

/-- 第22条第4款：军士安排工作安置的岗位安排义务。 -/
@[legal_model, legal_non_action] inductive Art22p4Clause where
  | assignNcoJobPost
  deriving DecidableEq, Repr

@[legal_model] def art22p4Scope : LegalModel (List Art22p4Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 22) "4"
    "以安排工作方式安置的，由安置地人民政府根据其服现役期间所做贡献、专长等安排工作岗位。").literalModel
    "以安排工作方式安置的军士由安置地人民政府安排工作岗位。"
    "对应第22条第4款。"
    [.assignNcoJobPost]

@[legal_model] def art22p4Mapping : LegalModel.EnumerationMapping art22p4Scope :=
  art22p4Scope.mapSingle "以安排工作方式安置的，由安置地人民政府根据其服现役期间所做贡献、专长等安排工作岗位。"

@[norm_projection] def art22p4Projection :
    LegalModel.EnumerationProjection art22p4Scope :=
  art22p4Mapping.statement .duty "安置地人民政府"
    (decode := art22p4Mapping.decodeExact
      "根据其服现役期间所做贡献、专长等安排工作岗位"
      "以安排工作方式安置的，由安置地人民政府根据其服现役期间所做贡献、专长等安排工作岗位。")
    (prerequisites := ["以安排工作方式安置"])

/-- 第22条第5款：军士退休安置的服务管理与待遇保障义务。 -/
@[legal_model, legal_non_action] inductive Art22p5Clause where
  | manageRetiredNcoBenefits
  deriving DecidableEq, Repr

@[legal_model] def art22p5Scope : LegalModel (List Art22p5Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 22) "5"
    "以退休方式安置的，由安置地人民政府按照国家保障与社会化服务相结合的方式，做好服务管理工作，保障其待遇。").literalModel
    "以退休方式安置的军士由安置地人民政府做好服务管理并保障其待遇。"
    "对应第22条第5款。"
    [.manageRetiredNcoBenefits]

@[legal_model] def art22p5Mapping : LegalModel.EnumerationMapping art22p5Scope :=
  art22p5Scope.mapSingle
    "以退休方式安置的，由安置地人民政府按照国家保障与社会化服务相结合的方式，做好服务管理工作，保障其待遇。"

@[norm_projection] def art22p5Projection :
    LegalModel.EnumerationProjection art22p5Scope :=
  art22p5Mapping.statement .duty "安置地人民政府"
    (decode := art22p5Mapping.decodeExact
      "按照国家保障与社会化服务相结合的方式，做好服务管理工作，保障其待遇"
      "以退休方式安置的，由安置地人民政府按照国家保障与社会化服务相结合的方式，做好服务管理工作，保障其待遇。")
    (prerequisites := ["以退休方式安置"])

/-- 第22条第6款：军士供养安置的国家终身供养。 -/
@[legal_model, legal_non_action] inductive Art22p6Clause where
  | stateLifelongCareNco
  deriving DecidableEq, Repr

@[legal_model] def art22p6Scope : LegalModel (List Art22p6Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 22) "6"
    "以供养方式安置的，由国家供养终身。").literalModel
    "以供养方式安置的军士由国家供养终身。"
    "对应第22条第6款。"
    [.stateLifelongCareNco]

@[legal_model] def art22p6Mapping : LegalModel.EnumerationMapping art22p6Scope :=
  art22p6Scope.mapSingle "以供养方式安置的，由国家供养终身。"

@[norm_projection] def art22p6Projection :
    LegalModel.EnumerationProjection art22p6Scope :=
  art22p6Mapping.statement .other "国家"
    (decode := art22p6Mapping.decodeExact
      "供养终身"
      "以供养方式安置的，由国家供养终身。")
    (prerequisites := ["以供养方式安置"])
    (proceduralTiming := some "终身")

/-- 第23条第1款：国家对退役义务兵的妥善安置方式。 -/
@[legal_model, legal_non_action] inductive Art23p1Clause where
  | placeRetiredConscripts
  deriving DecidableEq, Repr

@[legal_model] def art23p1Scope : LegalModel (List Art23p1Clause) :=
  art23p1.literalModel
    "对退役的义务兵，国家采取自主就业、安排工作、供养等方式妥善安置。"
    "对应第23条第1款。"
    [.placeRetiredConscripts]

@[legal_model] def art23p1Mapping : LegalModel.EnumerationMapping art23p1Scope :=
  art23p1Scope.mapSingle "对退役的义务兵，国家采取自主就业、安排工作、供养等方式妥善安置。"

@[norm_projection] def art23p1Projection :
    LegalModel.EnumerationProjection art23p1Scope :=
  art23p1Mapping.statement .other "国家"
    (decode := art23p1Mapping.decodeExact
      "对退役的义务兵采取自主就业、安排工作、供养等方式妥善安置"
      "对退役的义务兵，国家采取自主就业、安排工作、供养等方式妥善安置。")

/-- 第23条第2款：义务兵自主就业领取一次性退役金权利。 -/
@[legal_model, legal_non_action] inductive Art23p2Clause where
  | conscriptLumpSumPayRight
  deriving DecidableEq, Repr

@[legal_model] def art23p2Scope : LegalModel (List Art23p2Clause) :=
  art23p2.literalModel
    "以自主就业方式安置的义务兵领取一次性退役金。"
    "对应第23条第2款。"
    [.conscriptLumpSumPayRight]

@[legal_model] def art23p2Mapping : LegalModel.EnumerationMapping art23p2Scope :=
  art23p2Scope.mapSingle "以自主就业方式安置的，领取一次性退役金。"

@[norm_projection] def art23p2Projection :
    LegalModel.EnumerationProjection art23p2Scope :=
  art23p2Mapping.statement .right "以自主就业方式安置的义务兵"
    (decode := art23p2Mapping.decodeExact
      "领取一次性退役金"
      "以自主就业方式安置的，领取一次性退役金。")
    (prerequisites := ["以自主就业方式安置"])
    (quantityConstraint := some "一次性退役金")

/-- 第23条第3款：义务兵安排工作安置的岗位安排义务。 -/
@[legal_model, legal_non_action] inductive Art23p3Clause where
  | assignConscriptJobPost
  deriving DecidableEq, Repr

@[legal_model] def art23p3Scope : LegalModel (List Art23p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 23) "3"
    "以安排工作方式安置的，由安置地人民政府根据其服现役期间所做贡献、专长等安排工作岗位。").literalModel
    "以安排工作方式安置的义务兵由安置地人民政府安排工作岗位。"
    "对应第23条第3款。"
    [.assignConscriptJobPost]

@[legal_model] def art23p3Mapping : LegalModel.EnumerationMapping art23p3Scope :=
  art23p3Scope.mapSingle "以安排工作方式安置的，由安置地人民政府根据其服现役期间所做贡献、专长等安排工作岗位。"

@[norm_projection] def art23p3Projection :
    LegalModel.EnumerationProjection art23p3Scope :=
  art23p3Mapping.statement .duty "安置地人民政府"
    (decode := art23p3Mapping.decodeExact
      "根据其服现役期间所做贡献、专长等安排工作岗位"
      "以安排工作方式安置的，由安置地人民政府根据其服现役期间所做贡献、专长等安排工作岗位。")
    (prerequisites := ["以安排工作方式安置"])

/-- 第23条第4款：义务兵供养安置的国家终身供养。 -/
@[legal_model, legal_non_action] inductive Art23p4Clause where
  | stateLifelongCareConscript
  deriving DecidableEq, Repr

@[legal_model] def art23p4Scope : LegalModel (List Art23p4Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 23) "4"
    "以供养方式安置的，由国家供养终身。").literalModel
    "以供养方式安置的义务兵由国家供养终身。"
    "对应第23条第4款。"
    [.stateLifelongCareConscript]

@[legal_model] def art23p4Mapping : LegalModel.EnumerationMapping art23p4Scope :=
  art23p4Scope.mapSingle "以供养方式安置的，由国家供养终身。"

@[norm_projection] def art23p4Projection :
    LegalModel.EnumerationProjection art23p4Scope :=
  art23p4Mapping.statement .other "国家"
    (decode := art23p4Mapping.decodeExact
      "供养终身"
      "以供养方式安置的，由国家供养终身。")
    (prerequisites := ["以供养方式安置"])
    (proceduralTiming := some "终身")

/-- 第24条第1款：各类安置方式的适用条件依相关法律法规执行。 -/
@[legal_model, legal_non_action] inductive Art24p1Clause where
  | governPlacementConditions
  deriving DecidableEq, Repr

@[legal_model] def art24p1Scope : LegalModel (List Art24p1Clause) :=
  art24p1.literalModel
    "各类安置方式的适用条件按照相关法律法规执行。"
    "对应第24条第1款。"
    [.governPlacementConditions]

@[legal_model] def art24p1Mapping : LegalModel.EnumerationMapping art24p1Scope :=
  art24p1Scope.mapSingle "退休、转业、逐月领取退役金、复员、自主就业、安排工作、供养等安置方式的适用条件，按照相关法律法规执行。"

@[norm_projection] def art24p1Projection :
    LegalModel.EnumerationProjection art24p1Scope :=
  art24p1Mapping.statement .other "相关法律法规"
    (decode := art24p1Mapping.decodeExact
      "规定退休、转业、逐月领取退役金、复员、自主就业、安排工作、供养等安置方式的适用条件"
      "退休、转业、逐月领取退役金、复员、自主就业、安排工作、供养等安置方式的适用条件，按照相关法律法规执行。")

/-- 第27条第1款：录用为公务员或聘用为事业单位工作人员下月起停发退役金。 -/
@[legal_model, legal_non_action] inductive Art27p1Clause where
  | stopMonthlyPayNextMonth
  deriving DecidableEq, Repr

@[legal_model] def art27p1Scope : LegalModel (List Art27p1Clause) :=
  art27p1.literalModel
    "逐月安置的退役军官和军士录用或聘用下月起停发退役金并依相关法律法规执行待遇。"
    "对应第27条第1款。"
    [.stopMonthlyPayNextMonth]

@[legal_model] def art27p1Mapping : LegalModel.EnumerationMapping art27p1Scope :=
  art27p1Scope.mapSingle
    "以逐月领取退役金方式安置的退役军官和军士，被录用为公务员或者聘用为事业单位工作人员的，自被录用、聘用下月起停发退役金，其待遇按照公务员、事业单位工作人员管理相关法律法规执行。"

@[norm_projection] def art27p1Projection :
    LegalModel.EnumerationProjection art27p1Scope :=
  art27p1Mapping.statement .effect "以逐月领取退役金方式安置的退役军官和军士"
    (decode := art27p1Mapping.decodeExact
      "自被录用、聘用下月起停发退役金，其待遇按照公务员、事业单位工作人员管理相关法律法规执行"
      "以逐月领取退役金方式安置的退役军官和军士，被录用为公务员或者聘用为事业单位工作人员的，自被录用、聘用下月起停发退役金，其待遇按照公务员、事业单位工作人员管理相关法律法规执行。")
    (prerequisites := ["被录用为公务员或者聘用为事业单位工作人员"])
    (proceduralTiming := some "自被录用、聘用下月起")

end CnLaw.Semantics.VeteransProtection
