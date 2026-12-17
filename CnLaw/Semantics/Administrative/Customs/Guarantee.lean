import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国海关法》第六章 海关事务担保
2021-04-29 第六次修正，同日施行。财政部关税司全文
https://gss.mof.gov.cn/gszhs/falvlagui/202603/t20260313_3985268.htm

按第66条担保放行、第67条担保人、第68条担保形式、第69条履行效果组织。
各环节独立核验。形式入列不代表担保已被接受，也不能替代许可证件。
-/
namespace CnLaw.Semantics.Customs.Guarantee
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑中否定成立的等价条件，不涉及具体法律判断"]
private theorem no_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

@[legal_auxiliary "三值逻辑中析取成立的等价条件，不涉及具体法律判断"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑中合取被否定的等价条件，不涉及具体法律判断"]
private theorem failed_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-- 第三款同时适用于进出境货物和物品。不能提供与尚未提交分别认定。 -/
@[legal_model] structure Restrictions where
  restricted : FactStatus
  licenceRequired : FactStatus
  unableToProvide : FactStatus
  otherStatutoryBar : FactStatus

@[legal_model] def barred (r : Restrictions) : FactStatus :=
  (r.restricted.and (r.licenceRequired.and r.unableToProvide)).or r.otherStatutoryBar

@[legal_source] def art66p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_010", "2021-04-29", 66, "3"⟩
  quotation := "国家对进出境货物、物品有限制性规定，应当提供许可证件而不能提供的，以及法律、行政法规规定不得担保的其他情形，海关不得办理担保放行。"

@[legal_model] def barRule : LegalModel (Restrictions → FactStatus) :=
  ⟨{ source := art66p3, methods := [.literal]
     conclusion := "限制性规定、应提供许可证件和不能提供须同时具备。其他法定禁保情形独立阻断担保放行。"
     scopeNote := "仅判担保放行禁令，不禁止一切方式的放行。"
     externalFacts := ["同一进出境货物或物品所受限制、证件义务和提供能力，法律或行政法规规定的其他禁保事由。"] }, barred⟩

theorem barred_iff (r : Restrictions) :
    barred r = .established ↔
      (r.restricted = .established ∧ r.licenceRequired = .established ∧
        r.unableToProvide = .established) ∨ r.otherStatutoryBar = .established := by
  simp [barred, either_iff, FactStatus.and_eq_established_iff]

/-- 仅问能否直接依第一款一般路径推出担保后应放行。 -/
@[legal_model] structure Request where
  restrictions : Restrictions
  beforeCompletion : FactStatus
  goodsRequestedByConsignorOrConsignee : FactStatus
  adequateSecurityProvided : FactStatus
  exemptionApplies : FactStatus
  specialRuleApplies : FactStatus

@[legal_model] def ordinaryDuty (q : Request) : FactStatus :=
  (barred q.restrictions).not.and (q.beforeCompletion.and
    (q.goodsRequestedByConsignorOrConsignee.and (q.adequateSecurityProvided.and
      (q.exemptionApplies.not.and q.specialRuleApplies.not))))

@[legal_source] def art66p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_010", "2021-04-29", 66, "1"⟩
  quotation := "在确定货物的商品归类、估价和提供有效报关单证或者办结其他海关手续前，收发货人要求放行货物的，海关应当在其提供与其依法应当履行的法律义务相适应的担保后放行。法律、行政法规规定可以免除担保的除外。"
@[legal_source] def art66p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_010", "2021-04-29", 66, "2"⟩
  quotation := "法律、行政法规对履行海关义务的担保另有规定的，从其规定。"

@[legal_model] def dutyRule : LegalModel (Request → FactStatus) :=
  ⟨{ source := art66p1, methods := [.literal, .systematic]
     supporting := [⟨art66p2, .relatedProvision, "另有规定时转依该规定。"⟩,
       ⟨art66p3, .relatedProvision, "不得以已提供担保排除第三款禁令。"⟩]
     conclusion := "在法定手续完成前收发货人请求放行货物，已提供相适应担保且无免保、另规或禁保情形时，海关负一般担保放行义务。"
     scopeNote := "否定只排除本路径。免保、特别规定的具体效果须另查，不据此认定拒绝放行。"
     assumptions := ["按本次请求评价，免保指本案适用免保例外，不能仅凭可申请免保推定；adequateSecurityProvided 成立以已核实担保生效为前提，不包括仅已提交且额度足够但海关尚未决定接受的材料。"]
     externalFacts := ["法定办理阶段、主体与货物请求、已提供并经核实生效的相适应担保、免保和另规适用情况、第三款事实。"] }, ordinaryDuty⟩

theorem ordinaryDuty_iff (q : Request) :
    ordinaryDuty q = .established ↔
      (q.restrictions.restricted = .negated ∨ q.restrictions.licenceRequired = .negated ∨
        q.restrictions.unableToProvide = .negated) ∧
      q.restrictions.otherStatutoryBar = .negated ∧ q.beforeCompletion = .established ∧
      q.goodsRequestedByConsignorOrConsignee = .established ∧
      q.adequateSecurityProvided = .established ∧ q.exemptionApplies = .negated ∧
      q.specialRuleApplies = .negated := by
  simp [ordinaryDuty, barred, FactStatus.and_eq_established_iff, no_iff,
    FactStatus.or_eq_negated_iff, failed_iff, and_assoc]

theorem bar_blocks (q : Request) (h : barred q.restrictions = .established) :
    ordinaryDuty q = .negated := by rw [ordinaryDuty, h]; rfl

/- 只改变能否提供许可证件，分别得到应放行、禁止及待核。 -/
example :
    let q := fun u => Request.mk ⟨.established, .established, u, .negated⟩
      .established .established .established .negated .negated
    ordinaryDuty (q .negated) = .established ∧
    barred (q .established).restrictions = .established ∧
    ordinaryDuty (q .established) = .negated ∧
    ordinaryDuty (q .undetermined) = .undetermined := by decide

/-- 第67条只判法定资格，不判具体担保是否成立。 -/
@[legal_model, legal_non_action] inductive Applicant where
  | legalPerson | otherOrganization | citizen | outside | unknown
  deriving DecidableEq

attribute [legal_auxiliary "已核定不属于第67条三类主体的范围外标记"] Applicant.outside
attribute [legal_auxiliary "主体类别尚未核定的输入状态"] Applicant.unknown

@[legal_model] def eligible (a : Applicant) (capable prohibited : FactStatus) : FactStatus :=
  let listed : FactStatus := match a with
    | .legalPerson | .otherOrganization | .citizen => .established
    | .outside => .negated
    | .unknown => .undetermined
  listed.and (capable.and prohibited.not)

@[legal_source] def art67 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_010", "2021-04-29", 67, "1"⟩
  quotation := "具有履行海关事务担保能力的法人、其他组织或者公民，可以成为担保人。法律规定不得为担保人的除外。"

@[legal_model] def eligibilityRule : LegalModel (Applicant → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art67, methods := [.literal]
     conclusion := "三类主体均需具有海关事务担保能力，法律禁止者除外。"
     scopeNote := "仅适用于海关事务担保人，不判断其他担保的效力。"
     externalFacts := ["主体类别、履行能力、法律规定的资格禁止。"] }, eligible⟩

@[legal_model] def applicantTypes : LegalModel (List Applicant) :=
  ⟨eligibilityRule.reading, [.legalPerson, .otherOrganization, .citizen]⟩

@[legal_model] def applicantMapping : LegalModel.EnumerationMapping applicantTypes :=
  { entries := [("法人", [.legalPerson]), ("其他组织", [.otherOrganization]), ("公民", [.citizen])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

theorem eligible_iff (a : Applicant) (c p : FactStatus) :
    eligible a c p = .established ↔
      (a = .legalPerson ∨ a = .otherOrganization ∨ a = .citizen) ∧
      c = .established ∧ p = .negated := by
  cases a <;> simp [eligible, FactStatus.and_eq_established_iff, no_iff]

theorem prohibition_controls (a : Applicant) (c : FactStatus) :
    eligible a c .established = .negated := by cases a <;> cases c <;> rfl

/-- 第68条逐种判断。其他财产、权利保留海关依法认可的入口。 -/
@[legal_model, legal_non_action] inductive Security where
  | renminbi | freelyConvertibleCurrency
  | billOfExchange | promissoryNote | cheque | bond | depositCertificate
  | bankGuarantee | nonbankFinancialGuarantee
  | other (lawfullyRecognized : FactStatus)
  | unknown
  deriving DecidableEq

attribute [legal_auxiliary "财产或权利类别尚未核定的输入状态"] Security.unknown

@[legal_model] def permittedForm : Security → FactStatus
  | .other recognized => recognized
  | .unknown => .undetermined
  | .renminbi | .freelyConvertibleCurrency | .billOfExchange | .promissoryNote
  | .cheque | .bond | .depositCertificate | .bankGuarantee | .nonbankFinancialGuarantee =>
    .established

@[legal_source] def art68 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_010", "2021-04-29", 68, "1"⟩
  quotation := "担保人可以以下列财产、权利提供担保："
@[legal_source] def currency : LawSource.SourceText where
  provision := ⟨.registered "cn_04_010", "2021-04-29", 68, "1"⟩
  quotation := "（一）人民币、可自由兑换货币；"
@[legal_source] def instruments : LawSource.SourceText where
  provision := ⟨.registered "cn_04_010", "2021-04-29", 68, "1"⟩
  quotation := "（二）汇票、本票、支票、债券、存单；"
@[legal_source] def letters : LawSource.SourceText where
  provision := ⟨.registered "cn_04_010", "2021-04-29", 68, "1"⟩
  quotation := "（三）银行或者非银行金融机构的保函；"
@[legal_source] def otherProperty : LawSource.SourceText where
  provision := ⟨.registered "cn_04_010", "2021-04-29", 68, "1"⟩
  quotation := "（四）海关依法认可的其他财产、权利。"

@[legal_model] def formRule : LegalModel (Security → FactStatus) :=
  ⟨{ source := art68, methods := [.literal]
     supporting := [⟨currency, .relatedProvision, "第一项货币。"⟩,
       ⟨instruments, .relatedProvision, "第二项票据、债券及存单。"⟩,
       ⟨letters, .relatedProvision, "第三项按出函机构限定保函。"⟩,
       ⟨otherProperty, .relatedProvision, "第四项保留依法认可的开放范围。"⟩]
     conclusion := "前三项明列形式可以提供，其他财产或权利取决于海关依法认可。"
     scopeNote := "以担保人提供的单项财产或权利为对象，不判断额度、凭证效力或接受决定。"
     externalFacts := ["财产或权利类别、出函主体及海关依法认可情况。"] }, permittedForm⟩

/-- 第（三）项共用“的保函”。第（四）项仅列依法认可的情形，不推定具体财产获认可。 -/
@[legal_model] def securityForms : LegalModel (List Security) :=
  ⟨formRule.reading, [.renminbi, .freelyConvertibleCurrency, .billOfExchange, .promissoryNote,
    .cheque, .bond, .depositCertificate, .bankGuarantee, .nonbankFinancialGuarantee,
    .other .established]⟩

@[legal_model] def securityMapping : LegalModel.EnumerationMapping securityForms :=
  { entries := [("人民币", [.renminbi]), ("可自由兑换货币", [.freelyConvertibleCurrency]),
      ("汇票", [.billOfExchange]), ("本票", [.promissoryNote]), ("支票", [.cheque]),
      ("债券", [.bond]), ("存单", [.depositCertificate]),
      ("银行或者非银行金融机构的保函", [.bankGuarantee, .nonbankFinancialGuarantee]),
      ("海关依法认可的其他财产、权利", [.other .established])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

theorem form_iff (s : Security) :
    permittedForm s = .established ↔
      s = .renminbi ∨ s = .freelyConvertibleCurrency ∨ s = .billOfExchange ∨
      s = .promissoryNote ∨ s = .cheque ∨ s = .bond ∨ s = .depositCertificate ∨
      s = .bankGuarantee ∨ s = .nonbankFinancialGuarantee ∨ s = .other .established := by
  cases s <;> simp [permittedForm]

theorem form_pending_iff (s : Security) :
    permittedForm s = .undetermined ↔ s = .unknown ∨ s = .other .undetermined := by
  cases s <;> simp [permittedForm]

/-- 已成立的担保关系。第一分量判是否落入明定承担责任期间，
第二分量判履责不免除手续义务的规则是否适用。 -/
@[legal_model] def effects (withinTerm performed formalitiesOwed : FactStatus) :
    FactStatus × FactStatus :=
  (withinTerm, performed.and formalitiesOwed)

@[legal_source] def art69 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_010", "2021-04-29", 69, "1"⟩
  quotation := "担保人应当在担保期限内承担担保责任。担保人履行担保责任的，不免除被担保人应当办理有关海关手续的义务。"

@[legal_model] def effectsRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art69, methods := [.literal]
     conclusion := "担保人应在担保期内承担责任。第二句以履责为条件，未将被担保人手续义务的不免除限定在期内。"
     scopeNote := "不推断期满责任消灭、未履责即免手续或其他消灭事由。"
     externalFacts := ["担保关系成立、评价时点是否在期内、担保人履责事实、被担保人原有的有关海关手续义务。"] }, effects⟩

/-- 评价时点已在期外也不能用履责免除手续义务。 -/
theorem outsideTerm_iff (t p o : FactStatus) :
    effects t p o = (.negated, .established) ↔
      t = .negated ∧ p = .established ∧ o = .established := by
  simp [effects, FactStatus.and_eq_established_iff]

theorem performance_preserves (t : FactStatus) :
    effects t .established .established = (t, .established) ∧
    effects t .established .undetermined = (t, .undetermined) := by cases t <;> decide

end CnLaw.Semantics.Customs.Guarantee
