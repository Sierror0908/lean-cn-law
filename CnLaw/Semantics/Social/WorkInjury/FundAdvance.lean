import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Shared.LookupProvisionGenerated

/-!
# 单位未依法缴纳工伤保险费时的先行支付

《中华人民共和国社会保险法》（2018-12-29 修正版）第 41 条与《社会保险基金先行支付暂行办法》第 6–8 条。
只处理已认定工伤且尚未发生同批基金项目先行支付的评估，金额为整数分。
不判断工伤认定期限或第三人致伤，
不推导送达起算、补缴情形、跨基金结算、重复受偿退款或强制追偿措施。
-/
namespace CnLaw.Semantics.WorkInjuryFundAdvance

open CnLaw CnLaw.LawSource CnLaw.Interpretation
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

@[legal_auxiliary "书面催告发出与届满工作日数输入状态，非法条明列对象类别"]
inductive Notice where
  | notIssued
  /-- 书面催告已经有效发出。参数为依法计算、已完整届满的付款工作日数，
  不是发文以来的自然日数；缺少足以计算期限的事实时填 `none`。 -/
  | issued (completedPaymentWorkdays : Option Nat)
  deriving Repr

@[legal_model] structure FundItems where
  /-- 核定的法定基金项目总额，不含本应由单位负担的专属项目。 -/
  approvedFen : Nat
  /-- 先行支付前，单位实付中经逐项目核实可冲抵该项目待遇的金额合计。
  同批次内一项的超付不能直接抵另一项欠付。不猜测归属，不计撤回或退款。 -/
  employerPaidFen : Nat
  deriving Repr

@[legal_model] structure Claim where
  failedToContribute : Option Bool := none
  injuryRecognized : Option Bool := none
  /-- 经核实已收到符合第六条的书面申请。包括申请人、材料和四项事由之一；
  `some false` 表示已查明没有这样的申请，`none` 表示待核。 -/
  eligibleApplicationReceived : Option Bool := none
  notice : Option Notice := none
  /-- 核定项目、实付归属或单项超付如何处理未核实时为 `none`，不得默认实付为零。 -/
  fundItems : Option FundItems := none
  deriving Repr

/-- 只判断已认定工伤范围内的单位直接支付义务是否成立，不判断是否已履行。
已知不属于本模型范围，不代表单位在其他条款下没有义务。 -/
@[legal_model] def employerDuty (c : Claim) : Option Bool :=
  match c.failedToContribute, c.injuryRecognized with
  | some true, some true => some true
  | some false, _ | _, some false => some false
  | _, _ => none

@[legal_auxiliary "先行支付评估的分支判定结果类型，非法条明列对象或动作类别"]
inductive AdvanceDecision where
  | needsReview
  | outsideScope
  | noEligibleApplication
  /-- 从收到合格申请起的法定总期限，不是从本次评估起重新计算。 -/
  | issueWrittenNotice (withinWorkdays : Nat)
  | awaitPaymentDeadline
  | noUnpaidFundItems
  /-- 经办机构应先行支付的金额，不表示已经支付。 -/
  | advanceDue (fen : Nat)
  deriving DecidableEq, Repr

@[legal_auxiliary "已发出书面催告后结合基金项目欠付及 5 个工作日付款期进行分支计算的内部辅助函数"]
private def assessIssued (days : Option Nat) (items : Option FundItems) : AdvanceDecision :=
  match items with
  | none => .needsReview
  | some f =>
    if f.approvedFen < f.employerPaidFen then .needsReview
    else if f.employerPaidFen = f.approvedFen then .noUnpaidFundItems
    else
      match days with
      | none => .needsReview
      | some d =>
        if d < 5 then .awaitPaymentDeadline
        else .advanceDue (f.approvedFen - f.employerPaidFen)

/-- 初次先行支付前，检查适用范围、书面申请、催告及核定基金项目是否仍有欠付。
缺少已到判断步骤所需的事实时待核；不推断其他支付路径的结果。 -/
@[legal_model] def assess (c : Claim) : AdvanceDecision :=
  match employerDuty c with
  | none => .needsReview
  | some false => .outsideScope
  | some true =>
    match c.eligibleApplicationReceived with
    | none => .needsReview
    | some false => .noEligibleApplication
    | some true =>
      match c.notice with
      | none => .needsReview
      | some .notIssued => .issueWrittenNotice 3
      | some (.issued days) => assessIssued days c.fundItems

@[legal_auxiliary "先行支付后责令单位限期偿还评估的分支判定结果类型，非法条明列对象或动作类别"]
inductive RepaymentDecision where
  | needsReview
  | noAdvanceDisbursed
  /-- 经办机构应责令单位限期偿还初始本金。期限不是从评估起算，
  金额也不是实际追回额或当前未偿余额。 -/
  | orderEmployerRepayment (principalFen withinDays : Nat)
  deriving DecidableEq, Repr

/-- 以先行支付前的评估事实与随后实际支付的金额判断初始偿还本金。
本函数不把应先行支付的金额当成已支付；无法核对已付金额时待核。 -/
@[legal_model] def assessRepayment (c : Claim) (disbursedFen : Option Nat) : RepaymentDecision :=
  match disbursedFen with
  | none => .needsReview
  | some 0 => .noAdvanceDisbursed
  | some (n + 1) =>
    match assess c with
    | .advanceDue due =>
      if n + 1 ≤ due then .orderEmployerRepayment (n + 1) 10 else .needsReview
    | _ => .needsReview

/-! ## 法源—解释绑定与逐条 NormVerify 机器对照（《社会保险法》第 41 条） -/

/-- 第 41 条两款四项法定环节动作：单位支付工伤保险待遇、基金先行支付、单位偿还与经办机构依法追偿。 -/
@[legal_model, legal_action] inductive Art41Step where
  | employerPayWorkInjuryBenefit
  | fundAdvancePayment
  | employerRepayAdvance
  | agencyRecoverUnderArt63
  deriving DecidableEq, Repr

/-- 第 41 条第 1 款前句：未依法缴纳工伤保险费发生工伤事故，由用人单位支付工伤保险待遇。 -/
@[legal_model] def art41EmployerPayScope : LegalModel (List Art41Step) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 41) "1"
      "职工所在用人单位未依法缴纳工伤保险费，发生工伤事故的，由用人单位支付工伤保险待遇。")
    "用人单位未依法缴纳工伤保险费且发生工伤事故时，承担直接支付工伤保险待遇的法定义务。"
    "仅覆盖《社会保险法》第 41 条第 1 款第一句用人单位直接支付义务，不判断工伤认定程序或第三人侵权情形。"
    [.employerPayWorkInjuryBenefit]

@[legal_model] def art41EmployerPayMapping :
    LegalModel.EnumerationMapping art41EmployerPayScope :=
  art41EmployerPayScope.mapSingleExplicit
    "职工所在用人单位未依法缴纳工伤保险费，发生工伤事故的，由用人单位支付工伤保险待遇"
    [.employerPayWorkInjuryBenefit]

@[norm_projection] def art41EmployerPayProjection :
    LegalModel.EnumerationProjection art41EmployerPayScope :=
  art41EmployerPayMapping.statement .duty "用人单位"
    (decode := art41EmployerPayMapping.decodeWrapped
      "职工所在用人单位未依法缴纳工伤保险费，发生工伤事故的，由用人单位" "")
    (prerequisites := ["未依法缴纳工伤保险费", "发生工伤事故"])
    (variants := [(fun t => t.replace "支付工伤保险待遇" "免除工伤保险待遇", none)])
    (wrongActors := ["社会保险经办机构"])

/-- 第 41 条第 1 款后句：用人单位不支付的，从工伤保险基金中先行支付。 -/
@[legal_model] def art41FundAdvanceScope : LegalModel (List Art41Step) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 41) "1"
      "用人单位不支付的，从工伤保险基金中先行支付。")
    "用人单位拒不支付已认定工伤保险待遇时，依法启动工伤保险基金先行支付程序。"
    "仅覆盖第 41 条第 1 款第二句基金先行支付启动规则，具体申请材料及催告工作日期限结合《社会保险基金先行支付暂行办法》第 6、7 条核验。"
    [.fundAdvancePayment]

@[legal_model] def art41FundAdvanceMapping :
    LegalModel.EnumerationMapping art41FundAdvanceScope :=
  art41FundAdvanceScope.mapSingleExplicit "用人单位不支付的，从工伤保险基金中先行支付" [.fundAdvancePayment]

@[norm_projection] def art41FundAdvanceProjection :
    LegalModel.EnumerationProjection art41FundAdvanceScope :=
  art41FundAdvanceMapping.statement .procedure "工伤保险基金"
    (decode := art41FundAdvanceMapping.decodeExact
      "先行支付工伤保险待遇" "用人单位不支付的，从工伤保险基金中先行支付")
    (prerequisites := ["用人单位不支付工伤保险待遇"])
    (variants := [(fun t => t.replace "先行支付" "事后补偿", none)])
    (wrongActors := ["用人单位"])

/-- 第 41 条第 2 款前句：从工伤保险基金中先行支付的工伤保险待遇应当由用人单位偿还。 -/
@[legal_model] def art41EmployerRepayScope : LegalModel (List Art41Step) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 41) "2"
      "从工伤保险基金中先行支付的工伤保险待遇应当由用人单位偿还。")
    "工伤保险基金依法先行支付工伤保险待遇后，用人单位负有全额偿还先行支付本金的法定义务。"
    "仅覆盖第 41 条第 2 款第一句用人单位偿还义务，10 日限期偿还通知程序结合暂行办法第 8 条核验。"
    [.employerRepayAdvance]

@[legal_model] def art41EmployerRepayMapping :
    LegalModel.EnumerationMapping art41EmployerRepayScope :=
  art41EmployerRepayScope.mapSingleExplicit "从工伤保险基金中先行支付的工伤保险待遇应当由用人单位偿还" [.employerRepayAdvance]

@[norm_projection] def art41EmployerRepayProjection :
    LegalModel.EnumerationProjection art41EmployerRepayScope :=
  art41EmployerRepayMapping.statement .duty "用人单位"
    (decode := art41EmployerRepayMapping.decodeExact
      "偿还从工伤保险基金中先行支付的工伤保险待遇"
      "从工伤保险基金中先行支付的工伤保险待遇应当由用人单位偿还")
    (prerequisites := ["工伤保险基金已先行支付"])
    (variants := [(fun t => t.replace "偿还" "核销", none)])
    (wrongActors := ["工伤保险基金"])

/-- 第 41 条第 2 款后句：用人单位不偿还的，社会保险经办机构可以依照本法第六十三条的规定追偿。 -/
@[legal_model] def art41AgencyRecoverScope : LegalModel (List Art41Step) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 41) "2"
      "用人单位不偿还的，社会保险经办机构可以依照本法第六十三条的规定追偿。")
    "用人单位不偿还先行支付待遇的，社会保险经办机构有权依照《社会保险法》第 63 条启动追偿。"
    "仅覆盖第 41 条第 2 款第二句经办机构追偿权限，不展开第 63 条具体强制划拨与申请法院扣押拍卖程序。"
    [.agencyRecoverUnderArt63]

@[legal_model] def art41AgencyRecoverMapping :
    LegalModel.EnumerationMapping art41AgencyRecoverScope :=
  art41AgencyRecoverScope.mapSingleExplicit
    "用人单位不偿还的，社会保险经办机构可以依照本法第六十三条的规定追偿"
    [.agencyRecoverUnderArt63]

@[norm_projection] def art41AgencyRecoverProjection :
    LegalModel.EnumerationProjection art41AgencyRecoverScope :=
  art41AgencyRecoverMapping.statement .authority "社会保险经办机构"
    (decode := art41AgencyRecoverMapping.decodeWrapped
      "用人单位不偿还的，社会保险经办机构可以" "")
    (prerequisites := ["用人单位不偿还先行支付的工伤保险待遇"])
    (variants := [(fun t => t.replace "追偿" "免除", none)])
    (wrongActors := ["用人单位"])

/-- 第 41 条四类动作向跨专题共享抽象行为词汇的适配。 -/
@[legal_model] def art41StepToSharedActions : Art41Step → List Action
  | .employerPayWorkInjuryBenefit => [.comply, .distribute]
  | .fundAdvancePayment => [.distribute]
  | .employerRepayAdvance => [.comply]
  | .agencyRecoverUnderArt63 => [.takeMeasure, .exerciseAuthority]

@[legal_model] def art41StepActionAdapter : LegalModel (Art41Step → List Action) :=
  art41EmployerPayScope.withRelatedSources
    [(art41FundAdvanceScope.reading.source, "第 41 条第 1 款第二句基金先行支付。"),
     (art41EmployerRepayScope.reading.source, "第 41 条第 2 款第一句用人单位偿还。"),
     (art41AgencyRecoverScope.reading.source, "第 41 条第 2 款第二句经办机构依法追偿。")]
    art41StepToSharedActions
    (conclusion := "将第 41 条单位支付、基金先行支付、单位偿还及经办机构追偿四类行为映射至共享抽象行为概念。")
    (scopeNote := "仅作抽象行为成分映射，不扩大具体经办机构追偿权限或替代暂行办法程序要件。")

/-- 将 `employerDuty`、`assess`、`assessRepayment` 直接绑定至《社会保险法》第 41 条及配套暂行办法。 -/
@[legal_model] def workInjuryAdvanceRulesModel :
    LegalModel ((Claim → Option Bool) × (Claim → AdvanceDecision) ×
      (Claim → Option Nat → RepaymentDecision)) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 41) "1"
      "职工所在用人单位未依法缴纳工伤保险费，发生工伤事故的，由用人单位支付工伤保险待遇。用人单位不支付的，从工伤保险基金中先行支付。")
    "综合《社会保险法》第 41 条两款与《社会保险基金先行支付暂行办法》第 6–8 条，刻画未参保用人单位直接支付义务、3 日催告与 5 日付款期后基金先行支付欠付差额及 10 日限期偿还初始本金规则。"
    "金额统一采用整数分；缺证输入保持待核（none/needsReview），不推导工伤认定期限、第三人致伤或第 63 条强制执行。"
    (employerDuty, assess, assessRepayment)
    (methods := [.literal, .systematic])
    (supporting :=
      [art41EmployerRepayScope.asRelatedSupport "第 41 条第 2 款第一句规定先行支付待遇由用人单位偿还。",
       art41AgencyRecoverScope.asRelatedSupport "第 41 条第 2 款第二句规定不偿还时经办机构依法追偿。",
       InterpretiveSupport.companion
         ⟨⟨.registered "social_insurance_fund_advance_measures",
           "2018-12-14", .ordinary 7, "1"⟩,
          "社会保险经办机构收到职工或者其近亲属根据第六条规定提出的申请后，应当在3个工作日内向用人单位发出书面催告通知，要求其在5个工作日内予以核实并依法支付工伤保险待遇，告知其如在规定期限内不按时足额支付的，工伤保险基金在按照规定先行支付后，取得要求其偿还的权利。"⟩
         "暂行办法（2018-12-14 修订版）第 7 条细化 3 个工作日内书面催告与 5 个工作日付款期。",
       InterpretiveSupport.companion
         ⟨⟨.registered "social_insurance_fund_advance_measures",
           "2018-12-14", .ordinary 8, "1"⟩,
          "用人单位未按照第七条规定按时足额支付的，社会保险经办机构应当按照社会保险法和《工伤保险条例》的规定，先行支付工伤保险待遇项目中应当由工伤保险基金支付的项目。"⟩
         "暂行办法（2018-12-14 修订版）第 8 条规定逾期未足额支付时基金先行支付对应项目。",
       InterpretiveSupport.companion
         ⟨⟨.registered "social_insurance_fund_advance_measures",
           "2018-12-14", .ordinary 13, "1"⟩,
          "社会保险经办机构按照本办法第五条第三项、第四项和第六条、第七条、第八条的规定先行支付工伤保险待遇后，应当责令用人单位在10日内偿还。"⟩
         "暂行办法（2018-12-14 修订版）第 13 条第 1 款细化先行支付后责令用人单位 10 日内偿还。"])
    (externalFacts := ["用人单位是否未依法缴纳工伤保险费、是否已认定工伤、是否收到合格书面申请、书面催告及届满付款工作日数、核定基金项目与单位实付冲抵额、实际先行支付金额。"])

/-! ## 性质定理与边界核验 -/

theorem employer_duty_iff (c : Claim) :
    employerDuty c = some true ↔
      c.failedToContribute = some true ∧ c.injuryRecognized = some true := by
  unfold employerDuty
  split <;> simp_all

theorem scope_boundaries (c : Claim) :
    (employerDuty c = none → assess c = .needsReview) ∧
    (employerDuty c = some false → assess c = .outsideScope) := by
  constructor <;> intro h <;> simp [assess, h]

theorem application_boundaries (c : Claim) (h : employerDuty c = some true) :
    (c.eligibleApplicationReceived = none → assess c = .needsReview) ∧
    (c.eligibleApplicationReceived = some false → assess c = .noEligibleApplication) := by
  constructor <;> intro ha <;> simp [assess, h, ha]

section QualifiedApplication

variable (c : Claim) (h : employerDuty c = some true)
  (ha : c.eligibleApplicationReceived = some true)

include h ha

theorem notice_boundaries :
    (c.notice = none → assess c = .needsReview) ∧
    (c.notice = some .notIssued → assess c = .issueWrittenNotice 3) := by
  constructor <;> intro hn <;> simp [assess, h, ha, hn]

theorem missing_fund_items (days : Option Nat) (hn : c.notice = some (.issued days))
    (hf : c.fundItems = none) : assess c = .needsReview := by
  simp [assess, h, ha, hn, hf, assessIssued]

theorem overpayment_record_needs_review (days : Option Nat) (f : FundItems)
    (hn : c.notice = some (.issued days)) (hf : c.fundItems = some f)
    (hp : f.approvedFen < f.employerPaidFen) : assess c = .needsReview := by
  simp [assess, h, ha, hn, hf, assessIssued, hp]

theorem no_duplicate_or_zero_advance (days : Option Nat) (f : FundItems)
    (hn : c.notice = some (.issued days)) (hf : c.fundItems = some f)
    (hp : f.employerPaidFen = f.approvedFen) : assess c = .noUnpaidFundItems := by
  simp [assess, h, ha, hn, hf, assessIssued, hp]

theorem missing_deadline_needs_review (f : FundItems)
    (hn : c.notice = some (.issued none)) (hf : c.fundItems = some f)
    (hp : f.employerPaidFen < f.approvedFen) : assess c = .needsReview := by
  have hnlt : ¬ f.approvedFen < f.employerPaidFen := by omega
  have hne : f.employerPaidFen ≠ f.approvedFen := by omega
  simp [assess, h, ha, hn, hf, assessIssued, hnlt, hne]

theorem payment_window_boundary (d : Nat) (f : FundItems)
    (hn : c.notice = some (.issued (some d))) (hf : c.fundItems = some f)
    (hp : f.employerPaidFen < f.approvedFen) :
    (d < 5 → assess c = .awaitPaymentDeadline) ∧
    (5 ≤ d → assess c = .advanceDue (f.approvedFen - f.employerPaidFen)) := by
  have hnlt : ¬ f.approvedFen < f.employerPaidFen := by omega
  have hne : f.employerPaidFen ≠ f.approvedFen := by omega
  constructor
  · intro hd
    simp [assess, h, ha, hn, hf, assessIssued, hnlt, hne, hd]
  · intro hd
    have nd : ¬ d < 5 := by omega
    simp [assess, h, ha, hn, hf, assessIssued, hnlt, hne, nd]

end QualifiedApplication

theorem advance_due_iff (c : Claim) (fen : Nat) :
    assess c = .advanceDue fen ↔
      employerDuty c = some true ∧ c.eligibleApplicationReceived = some true ∧
      ∃ (d : Nat) (f : FundItems),
        c.notice = some (.issued (some d)) ∧ c.fundItems = some f ∧ 5 ≤ d ∧
        0 < fen ∧ f.employerPaidFen + fen = f.approvedFen := by
  constructor
  · intro h
    unfold assess at h
    (repeat' split at h) <;> simp_all
    unfold assessIssued at h
    (repeat' split at h) <;> simp_all
    subst fen
    omega
  · rintro ⟨h, ha, d, f, hn, hf, hd, hp, he⟩
    have hlt : f.employerPaidFen < f.approvedFen := by omega
    rw [(payment_window_boundary c h ha d f hn hf hlt).2 hd]
    congr 1
    omega

theorem one_fen_shortfall (c : Claim) (paid : Nat)
    (h : employerDuty c = some true) (ha : c.eligibleApplicationReceived = some true)
    (hn : c.notice = some (.issued (some 5)))
    (hf : c.fundItems = some ⟨paid + 1, paid⟩) :
    assess c = .advanceDue 1 := by
  exact (advance_due_iff c 1).2 ⟨h, ha, 5, _, hn, hf, by decide, by decide, rfl⟩

theorem disbursement_unconfirmed_or_zero (c : Claim) :
    assessRepayment c none = .needsReview ∧
    assessRepayment c (some 0) = .noAdvanceDisbursed := by
  exact ⟨rfl, rfl⟩

theorem repayment_principal_iff (c : Claim) (paid principal days : Nat) :
    assessRepayment c (some paid) = .orderEmployerRepayment principal days ↔
      0 < paid ∧ principal = paid ∧ days = 10 ∧
      ∃ due, assess c = .advanceDue due ∧ paid ≤ due := by
  cases paid with
  | zero => simp [assessRepayment]
  | succ n =>
    unfold assessRepayment
    (repeat' split) <;> simp_all [eq_comm]

theorem unverified_disbursement_needs_review (c : Claim) (paid : Nat) (hp : 0 < paid)
    (h : ∀ due, assess c = .advanceDue due → due < paid) :
    assessRepayment c (some paid) = .needsReview := by
  cases paid with
  | zero => omega
  | succ n =>
    unfold assessRepayment
    (repeat' split) <;> simp_all <;> omega

@[legal_auxiliary "核验目标条文在固定语料生成路径表中已定位，不构成额外法律判断"]
theorem target_provisions_pinned :
    (CorpusPosition.pinPath "social_insurance_law" (.ordinary 41) [1]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law" (.ordinary 41) [2]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" (.ordinary 6) [1]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" (.ordinary 6) [2, 1]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" (.ordinary 6) [2, 2]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" (.ordinary 6) [2, 3]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" (.ordinary 6) [2, 4]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" (.ordinary 7) []).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" (.ordinary 8) []).isSome := by
  decide

@[legal_auxiliary "先行支付与追偿算例测试输入构造，不构成额外法律判断"]
private def exampleClaim (days paid : Nat) : Claim :=
  ⟨some true, some true, some true, some (.issued (some days)), some ⟨600000, paid⟩⟩

theorem acceptance_examples :
    assess (exampleClaim 4 600000) = .noUnpaidFundItems ∧
    assess (exampleClaim 4 0) = .awaitPaymentDeadline ∧
    assess (exampleClaim 5 0) = .advanceDue 600000 ∧
    assessRepayment (exampleClaim 5 0) (some 0) = .noAdvanceDisbursed ∧
    assessRepayment (exampleClaim 5 0) (some 600000) = .orderEmployerRepayment 600000 10 := by
  decide

end CnLaw.Semantics.WorkInjuryFundAdvance
