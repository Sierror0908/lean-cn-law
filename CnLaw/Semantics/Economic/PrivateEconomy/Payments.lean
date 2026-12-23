import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国民营经济促进法 · 账款支付
2025-04-30 通过，依第78条自 2025-05-20 施行。国家统计局公布文本
https://www.stats.gov.cn/gk/tjfg/xgfxfg/202506/t20250609_1960123.html

第67条第1款拒付、拖延事由及强制审计结算 → 第68条第1款第三方付款条件
→ 第73条两款的账款责任。逐笔就同一付款人和收款人判断。只处理该版适用的案件，
不推定过渡适用。三值输入区分已证、否定、未定，输出否定仅排除相应路径。
-/

namespace CnLaw.Semantics.PrivateEconomy
open CnLaw CnLaw.Organization

/-- 对一组逐项核实的事实取三值析取，允许多项同时成立。 -/
@[legal_auxiliary "通用三值析取，空表无命中"] def anyFact {α : Type}
    (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_source] def art67p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_068", "2025-04-30", 67, "1"⟩
  quotation := "国家机关、事业单位、国有企业应当依法或者依合同约定及时向民营经济组织支付账款，不得以人员变更、履行内部付款流程或者在合同未作约定情况下以等待竣工验收批复、决算审计等为由，拒绝或者拖延支付民营经济组织账款；除法律、行政法规另有规定外，不得强制要求以审计结果作为结算依据。"

/-- 国家机关、事业单位、国有企业任一身份即可。 -/
@[legal_model, legal_non_action] inductive Payer where
  | organ | institution | soe
  deriving DecidableEq

@[legal_model] def payers : LegalModel (List Payer) :=
  ⟨{ source := art67p1
     methods := [.literal]
     conclusion := "国家机关、事业单位、国有企业任一身份即可。"
     scopeNote := "大型企业资格独立认定，允许与国有企业重叠。" }, [.organ, .institution, .soe]⟩

@[legal_model] def payersMapping : LegalModel.EnumerationMapping payers where
  entries := [("国家机关", [.organ]),
      ("事业单位", [.institution]),
      ("国有企业", [.soe])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 人员变更和内部付款流程不受合同未约定的限定。 -/
@[legal_model, legal_non_action] inductive Ground where
  | personnel | process
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := art67p1
     methods := [.literal]
     conclusion := "人员变更和内部付款流程不受合同未约定的限定。"
     scopeNote := "仅判断实际援引的拒付或拖延理由。" }, [.personnel, .process]⟩

@[legal_model] def groundsMapping : LegalModel.EnumerationMapping grounds where
  entries := [("人员变更", [.personnel]),
      ("履行内部付款流程", [.process])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 分别核查等待竣工验收批复、决算审计的合同依据。 -/
@[legal_model, legal_non_action] inductive Waiting where
  | approval | audit
  deriving DecidableEq

@[legal_model] def waits : LegalModel (List Waiting) :=
  ⟨{ source := art67p1
     methods := [.literal]
     conclusion := "分别核查等待竣工验收批复、决算审计的合同依据。"
     scopeNote := "仅列明示对象，等字涵盖的其他等待事项另行核定。" }, [.approval, .audit]⟩

@[legal_model] def waitsMapping : LegalModel.EnumerationMapping waits where
  entries := [("竣工验收批复", [.approval]),
      ("决算审计", [.audit])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 对每一等待事项分别判断，约定须对应同一事由。 -/
@[legal_model] def barredReason : LegalModel
    ((Ground → FactStatus) → (Waiting → FactStatus) → (Waiting → FactStatus) →
      FactStatus → FactStatus) :=
  ⟨{ source := art67p1
     methods := [.literal]
     conclusion := "合同未作约定只限定等待类事由。任一禁用理由成立即可。"
     scopeNote := "有约定只排除该项禁令的这一条件，不确认条款有效或迟付合法。"
     externalFacts := ["实际理由、相应约定及其他落入等字且无约定的等待理由。"] },
   fun cited waiting agreed other =>
     (anyFact grounds.expected cited).or
       ((anyFact waits.expected (fun w => (waiting w).and (agreed w).not)).or other)⟩

/-- 逐项核对合同。对批复的约定不能替代对决算审计的约定，反之亦然。 -/
theorem barred_reason_iff (c : Ground → FactStatus) (w a : Waiting → FactStatus)
    (o : FactStatus) :
    barredReason.expected c w a o = .established ↔
      c .personnel = .established ∨ c .process = .established ∨
      (w .approval = .established ∧ a .approval = .negated) ∨
      (w .audit = .established ∧ a .audit = .negated) ∨ o = .established := by
  have disj (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [barredReason, anyFact, grounds, waits, FactStatus.and_eq_established_iff,
    disj, neg, or_assoc]

/-- 即使每一等待事项均有约定，内部流程仍不能作为拖延理由。 -/
theorem process_always_barred (c : Ground → FactStatus) (w a : Waiting → FactStatus)
    (o : FactStatus) (h : c .process = .established) :
    barredReason.expected c w a o = .established := by
  simp only [barredReason, grounds, anyFact, List.foldr, h]
  cases c .personnel <;> rfl

/-- 单独援引等待决算审计时，合同有、无、未查明三种情况均保留。 -/
theorem audit_wait_contract (a : Waiting → FactStatus) :
    barredReason.expected (fun _ => .negated)
      (fun w => if w = .audit then .established else .negated) a .negated =
        (a .audit).not := by
  simp only [barredReason, grounds, waits, anyFact, List.foldr]
  cases a .audit <;> rfl

/-- 付款主体和民营收款人均须进入第67条范围。 -/
@[legal_model] def publicAccount : LegalModel ((Payer → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art67p1
     methods := [.literal]
     conclusion := "三类付款人向民营经济组织支付的账款不以收款人为中小规模为限。"
     scopeNote := "仅判定本款账款主体范围。"
     externalFacts := ["付款人身份及按本法第77条核定的民营经济组织资格。"] },
   fun p priv => (anyFact payers.expected p).and priv⟩

theorem public_account_iff (p : Payer → FactStatus) (v : FactStatus) :
    publicAccount.expected p v = .established ↔
      (p .organ = .established ∨ p .institution = .established ∨ p .soe = .established) ∧
      v = .established := by
  simp only [publicAccount, payers, anyFact, List.foldr, FactStatus.and_eq_established_iff]
  cases p .organ <;> cases p .institution <;> cases p .soe <;> simp [FactStatus.or]

@[legal_model] def forcedAudit : LegalModel
    ((Payer → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art67p1
     methods := [.literal]
     conclusion := "强制审计结算独立受禁，仅法律、行政法规另有规定时除外。"
     scopeNote := "不要求已经拒付或拖延，合同约定本身不构成法定例外。"
     externalFacts := ["强制要求及适用的法律或行政法规是否另有规定。"] },
   fun p priv forced exception =>
     ((publicAccount.expected p priv).and forced).and exception.not⟩

theorem forced_audit_iff (p : Payer → FactStatus) (v f e : FactStatus) :
    forcedAudit.expected p v f e = .established ↔
      (publicAccount.expected p v = .established ∧ f = .established) ∧ e = .negated := by
  simp only [forcedAudit, FactStatus.and_eq_established_iff]
  cases e <;> simp [FactStatus.not]

example :
    let test := forcedAudit.expected (fun k => if k = .soe then .established else .negated)
      .established .established
    test .negated = .established ∧ test .established = .negated ∧
      test .undetermined = .undetermined := by decide

@[legal_source] def art68p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_068", "2025-04-30", 68, "1"⟩
  quotation := "大型企业向中小民营经济组织采购货物、工程、服务等，应当合理约定付款期限并及时支付账款，不得以收到第三方付款作为向中小民营经济组织支付账款的条件。"

/-- 采购货物、工程、服务任一类均可进入本款。 -/
@[legal_model, legal_non_action] inductive ObjectKind where
  | goods | works | services
  deriving DecidableEq

@[legal_model] def objects : LegalModel (List ObjectKind) :=
  ⟨{ source := art68p1
     methods := [.literal]
     conclusion := "采购货物、工程、服务任一类均可进入本款。"
     scopeNote := "其他采购是否属于等字范围另核。" }, [.goods, .works, .services]⟩

@[legal_model] def objectsMapping : LegalModel.EnumerationMapping objects where
  entries := [("货物", [.goods]),
      ("工程", [.works]),
      ("服务", [.services])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def thirdParty : LegalModel
    (FactStatus → FactStatus → FactStatus → (ObjectKind → FactStatus) →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art68p1
     methods := [.literal]
     conclusion := "大型企业向中小民营经济组织采购时，设第三方回款条件即触及禁令。"
     scopeNote := "不要求实际拖欠，不判断合同效力或付款期限合理性。"
     externalFacts := ["双方规模、收款人民营资格、采购对象和其他涵盖采购、是否设此条件。"] },
   fun large priv sme bought other conditional =>
     ((large.and (priv.and sme)).and ((anyFact objects.expected bought).or other)).and conditional⟩

theorem third_party_iff (l v s : FactStatus) (b : ObjectKind → FactStatus) (o c : FactStatus) :
    thirdParty.expected l v s b o c = .established ↔
      ((l = .established ∧ v = .established ∧ s = .established) ∧
        (b .goods = .established ∨ b .works = .established ∨
         b .services = .established ∨ o = .established)) ∧ c = .established := by
  have disj (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  simp [thirdParty, anyFact, objects, FactStatus.and_eq_established_iff, disj, or_assoc]

example :
    let test := fun s c => thirdParty.expected .established .established s
      (fun k => if k = .works then .established else .negated) .negated c
    test .established .established = .established ∧ test .negated .established = .negated ∧
      test .established .negated = .negated ∧ test .undetermined .established = .undetermined := by decide

@[legal_source] def art73p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_068", "2025-04-30", 73, "1"⟩
  quotation := "国家机关、事业单位、国有企业违反法律、行政法规规定或者合同约定，拒绝或者拖延支付民营经济组织账款，地方各级人民政府及其有关部门不履行向民营经济组织依法作出的政策承诺、依法订立的合同的，由有权机关予以纠正，造成损失的，依法予以赔偿；造成不良后果或者影响的，对负有责任的领导人员和直接责任人员依法给予处分。"

@[legal_source] def art73p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_068", "2025-04-30", 73, "2"⟩
  quotation := "大型企业违反法律、行政法规规定或者合同约定，拒绝或者拖延支付中小民营经济组织账款的，依法承担法律责任。"

/-- 同一笔账款。otherBreach 指除第67条禁用理由外，拒付或拖延另有违反法律、
行政法规或合同的依据。损失和不良后果或影响均须与本次行为有因果关系。 -/
@[legal_model] structure Account where
  payer : Payer → FactStatus
  large : FactStatus
  privateCreditor : FactStatus
  sme : FactStatus
  refusedOrDelayed : FactStatus
  cited : Ground → FactStatus
  waiting : Waiting → FactStatus
  agreed : Waiting → FactStatus
  otherWaitWithoutAgreement : FactStatus
  otherBreach : FactStatus
  causedLoss : FactStatus
  causedAdverseEffect : FactStatus

/-- 第73条第1款前三项后果和第2款的一般责任指引分别输出。 -/
@[legal_model] structure Consequences where
  correction : FactStatus
  compensation : FactStatus
  discipline : FactStatus
  largeEnterpriseLiability : FactStatus
  deriving DecidableEq

/-- 已触及第67条拒付、拖延禁令的，违反法律这一要件即有依据。
单纯设置第三方回款条件或强制审计结算不自动证明拒付或拖延。 -/
@[legal_model] def paymentBreach : LegalModel (Account → FactStatus) :=
  ⟨{ source := art73p1
     methods := [.literal, .systematic]
     supporting := [⟨art67p1, .relatedProvision, "同版第67条禁止援引的拒付或拖延理由。"⟩,
                    ⟨art73p2, .relatedProvision, "两款共用违法或违约的拒付、拖延要件。"⟩]
     conclusion := "拒付或拖延必须违反法律、行政法规规定或者合同约定，任一依据即可。"
     scopeNote := "仅核实行为和违反依据，仍须按各款审查双方主体。"
     externalFacts := ["拒付或拖延事实、所援引理由与约定、其他违法或违约依据。"] },
   fun x => x.refusedOrDelayed.and (x.otherBreach.or
     ((publicAccount.expected x.payer x.privateCreditor).and
       (barredReason.expected x.cited x.waiting x.agreed x.otherWaitWithoutAgreement)))⟩

@[legal_model] def remedies : LegalModel (Account → Consequences) :=
  ⟨{ source := art73p1
     methods := [.literal, .systematic]
     supporting := [⟨art73p2, .relatedProvision, "大型企业对中小民营经济组织的账款责任。"⟩,
                    ⟨art67p1, .relatedProvision, "第一款同列三类付款人及其付款禁令。"⟩]
     conclusion := "有权机关纠正不以致损为条件。赔偿与对负有责任的领导人员和直接责任人员的处分分别核实。大型企业另查中小规模。"
     scopeNote := "只处理账款，不含地方政府承诺或合同不履行的独立分支。两款并列命中不推出重复赔偿。"
     externalFacts := ["主体资格、规模、行为及违反依据、所致损失、不良后果或者影响。"] },
   fun x =>
     let breach := paymentBreach.expected x
     let correct := (publicAccount.expected x.payer x.privateCreditor).and breach
     ⟨correct, correct.and x.causedLoss, correct.and x.causedAdverseEffect,
      (x.large.and (x.privateCreditor.and x.sme)).and breach⟩⟩

/-- 其他违法或违约依据独立成立时，无须另证第67条列举理由。 -/
theorem independent_breach (x : Account) (h : x.otherBreach = .established) :
    paymentBreach.expected x = x.refusedOrDelayed := by
  simp only [paymentBreach, h]
  cases x.refusedOrDelayed <;> rfl

theorem correction_iff (x : Account) :
    (remedies.expected x).correction = .established ↔
      publicAccount.expected x.payer x.privateCreditor = .established ∧
      paymentBreach.expected x = .established := by
  exact FactStatus.and_eq_established_iff _ _

theorem consequences_iff (x : Account) :
    ((remedies.expected x).compensation = .established ↔
      (remedies.expected x).correction = .established ∧ x.causedLoss = .established) ∧
    ((remedies.expected x).discipline = .established ↔
      (remedies.expected x).correction = .established ∧ x.causedAdverseEffect = .established) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _⟩

theorem large_liability_iff (x : Account) :
    (remedies.expected x).largeEnterpriseLiability = .established ↔
      (x.large = .established ∧ x.privateCreditor = .established ∧ x.sme = .established) ∧
      paymentBreach.expected x = .established := by
  simp only [remedies, FactStatus.and_eq_established_iff]

/-- 大型国企以内部流程拖延，纵无其他违反依据，也可同时进入两款。 -/
theorem soe_overlap (x : Account) (hs : x.payer .soe = .established)
    (hl : x.large = .established) (hv : x.privateCreditor = .established)
    (hm : x.sme = .established) (hd : x.refusedOrDelayed = .established)
    (hp : x.cited .process = .established) :
    (remedies.expected x).correction = .established ∧
    (remedies.expected x).largeEnterpriseLiability = .established := by
  have scope := (public_account_iff x.payer x.privateCreditor).mpr ⟨.inr (.inr hs), hv⟩
  have breach : paymentBreach.expected x = .established := by
    simp only [paymentBreach, hd, scope, process_always_barred _ _ _ _ hp]
    cases x.otherBreach <;> rfl
  exact ⟨(correction_iff x).mpr ⟨scope, breach⟩,
    (large_liability_iff x).mpr ⟨⟨hl, hv, hm⟩, breach⟩⟩

/-- 即使已设置第三方回款条件，尚无拒付或拖延时两款账款路径均不触发。 -/
theorem no_refusal_or_delay (x : Account) (h : x.refusedOrDelayed = .negated) :
    remedies.expected x = ⟨.negated, .negated, .negated, .negated⟩ := by
  simp only [remedies, paymentBreach, h]
  cases publicAccount.expected x.payer x.privateCreditor <;>
    cases x.large.and (x.privateCreditor.and x.sme) <;> rfl

-- 仅改变收款人规模、损失或拒付拖延事实，观察四项后果。
example :
    let x : Account := ⟨fun k => if k = .soe then .established else .negated,
      .established, .established, .established, .established, fun _ => .negated,
      fun w => if w = .audit then .established else .negated, fun _ => .negated,
      .negated, .negated, .negated, .established⟩
    remedies.expected x = ⟨.established, .negated, .established, .established⟩ ∧
    remedies.expected {x with sme := .negated} =
      ⟨.established, .negated, .established, .negated⟩ ∧
    remedies.expected {x with causedLoss := .established} =
      ⟨.established, .established, .established, .established⟩ ∧
    remedies.expected {x with refusedOrDelayed := .negated} =
      ⟨.negated, .negated, .negated, .negated⟩ := by decide

/-! ## NormVerify 逐条原文—规则机器对照投影（第67、68、73条） -/

/-- 第67条第1款：国家机关、事业单位、国有企业及时支付账款及禁止拖延与强制审计结算。 -/
@[legal_model, legal_non_action] inductive Art67p1Clause where
  | timelyPaymentAndNoForcedAudit
  deriving DecidableEq, Repr

@[legal_model] def art67p1Scope : LegalModel (List Art67p1Clause) :=
  art67p1.literalModel
    "国家机关、事业单位、国有企业应当及时支付账款，不得以列明事由拒付拖延或违法强制要求以审计结果结算。"
    "对应第67条第1款。"
    [.timelyPaymentAndNoForcedAudit]

@[legal_model] def art67p1Mapping : LegalModel.EnumerationMapping art67p1Scope :=
  art67p1Scope.mapSingle
    "国家机关、事业单位、国有企业应当依法或者依合同约定及时向民营经济组织支付账款，不得以人员变更、履行内部付款流程或者在合同未作约定情况下以等待竣工验收批复、决算审计等为由，拒绝或者拖延支付民营经济组织账款；除法律、行政法规另有规定外，不得强制要求以审计结果作为结算依据。"

@[norm_projection] def art67p1Projection :
    LegalModel.EnumerationProjection art67p1Scope :=
  art67p1Mapping.statement .duty "国家机关、事业单位、国有企业"
    (decode := art67p1Mapping.decodeExact
      "依法或者依合同约定及时向民营经济组织支付账款，不得以人员变更、履行内部付款流程或者在合同未作约定情况下以等待竣工验收批复、决算审计等为由，拒绝或者拖延支付民营经济组织账款；除法律、行政法规另有规定外，不得强制要求以审计结果作为结算依据"
      "国家机关、事业单位、国有企业应当依法或者依合同约定及时向民营经济组织支付账款，不得以人员变更、履行内部付款流程或者在合同未作约定情况下以等待竣工验收批复、决算审计等为由，拒绝或者拖延支付民营经济组织账款；除法律、行政法规另有规定外，不得强制要求以审计结果作为结算依据。")
    (exceptions := ["法律、行政法规另有规定"])

/-- 第67条第2款：审计机关依法对支付民营经济组织账款情况进行审计监督。 -/
@[legal_model, legal_non_action] inductive Art67p2Clause where
  | auditPaymentCompliance
  deriving DecidableEq, Repr

@[legal_model] def art67p2Scope : LegalModel (List Art67p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 67) "2"
    "审计机关依法对国家机关、事业单位和国有企业支付民营经济组织账款情况进行审计监督。").literalModel
    "审计机关依法对国家机关、事业单位和国有企业支付民营经济组织账款情况进行审计监督。"
    "对应第67条第2款。"
    [.auditPaymentCompliance]

@[legal_model] def art67p2Mapping : LegalModel.EnumerationMapping art67p2Scope :=
  art67p2Scope.mapSingle "审计机关依法对国家机关、事业单位和国有企业支付民营经济组织账款情况进行审计监督。"

@[norm_projection] def art67p2Projection :
    LegalModel.EnumerationProjection art67p2Scope :=
  art67p2Mapping.statement .authority "审计机关"
    (decode := art67p2Mapping.decodeExact
      "依法对国家机关、事业单位和国有企业支付民营经济组织账款情况进行审计监督"
      "审计机关依法对国家机关、事业单位和国有企业支付民营经济组织账款情况进行审计监督。")

/-- 第68条第1款：大型企业采购合理约定付款期限、及时支付及禁止第三方付款条件。 -/
@[legal_model, legal_non_action] inductive Art68p1Clause where
  | timelySmePaymentAndNoBackToBack
  deriving DecidableEq, Repr

@[legal_model] def art68p1Scope : LegalModel (List Art68p1Clause) :=
  art68p1.literalModel
    "大型企业向中小民营经济组织采购应当合理约定付款期限及时支付且不得以收到第三方付款为条件。"
    "对应第68条第1款。"
    [.timelySmePaymentAndNoBackToBack]

@[legal_model] def art68p1Mapping : LegalModel.EnumerationMapping art68p1Scope :=
  art68p1Scope.mapSingle
    "大型企业向中小民营经济组织采购货物、工程、服务等，应当合理约定付款期限并及时支付账款，不得以收到第三方付款作为向中小民营经济组织支付账款的条件。"

@[norm_projection] def art68p1Projection :
    LegalModel.EnumerationProjection art68p1Scope :=
  art68p1Mapping.statement .duty "大型企业"
    (decode := art68p1Mapping.decodeExact
      "合理约定付款期限并及时支付账款，不得以收到第三方付款作为向中小民营经济组织支付账款的条件"
      "大型企业向中小民营经济组织采购货物、工程、服务等，应当合理约定付款期限并及时支付账款，不得以收到第三方付款作为向中小民营经济组织支付账款的条件。")
    (prerequisites := ["向中小民营经济组织采购货物、工程、服务等"])

/-- 第68条第2款：人民法院依法及时立案审理执行拖欠中小民营经济组织账款案件与调解。 -/
@[legal_model, legal_non_action] inductive Art68p2Clause where
  | expediteSmeArrearsAdjudication
  deriving DecidableEq, Repr

@[legal_model] def art68p2Scope : LegalModel (List Art68p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 68) "2"
    "人民法院对拖欠中小民营经济组织账款案件依法及时立案、审理、执行，可以根据自愿和合法的原则进行调解，保障中小民营经济组织合法权益。").literalModel
    "人民法院对拖欠中小民营经济组织账款案件依法及时立案、审理、执行并可自愿合法调解。"
    "对应第68条第2款。"
    [.expediteSmeArrearsAdjudication]

@[legal_model] def art68p2Mapping : LegalModel.EnumerationMapping art68p2Scope :=
  art68p2Scope.mapSingle
    "人民法院对拖欠中小民营经济组织账款案件依法及时立案、审理、执行，可以根据自愿和合法的原则进行调解，保障中小民营经济组织合法权益。"

@[norm_projection] def art68p2Projection :
    LegalModel.EnumerationProjection art68p2Scope :=
  art68p2Mapping.statement .duty "人民法院"
    (decode := art68p2Mapping.decodeExact
      "对拖欠中小民营经济组织账款案件依法及时立案、审理、执行，可以根据自愿和合法的原则进行调解，保障中小民营经济组织合法权益"
      "人民法院对拖欠中小民营经济组织账款案件依法及时立案、审理、执行，可以根据自愿和合法的原则进行调解，保障中小民营经济组织合法权益。")
    (prerequisites := ["拖欠中小民营经济组织账款案件"])

/-- 第73条第1款：公主体拒付拖延账款部分的纠正、赔偿与处分（上游抽取省略地方政府不履行政策承诺与合同分支、有权机关主体以及损失/不良后果触发条件，缺失部分另作无投影字符映射，第73条诚实保留为部分覆盖）。 -/
@[legal_model, legal_non_action] inductive Art73p1Clause where
  | publicArrearsTrigger
  | rectifyArrears
  | compensateArrears
  | disciplineArrears
  deriving DecidableEq, Repr

@[legal_model] def art73p1Scope : LegalModel (List Art73p1Clause) :=
  art73p1.literalModel
    "国家机关、事业单位、国有企业违法违约拒付或拖延支付民营经济组织账款的纠正、赔偿与处分（不含上游抽取省略的地方政府承诺违约分支与分条件触发前提）。"
    "仅核对第73条第1款上游抽取已提取的账款拒付拖延与三类责任项；省略的政策承诺/合同分支、有权机关及损失/不良后果条件单独映射且不附投影。"
    [.publicArrearsTrigger, .rectifyArrears, .compensateArrears, .disciplineArrears]

@[legal_model] def art73p1Mapping : LegalModel.EnumerationMapping art73p1Scope :=
  art73p1Scope.mapAtoms
    [("国家机关、事业单位、国有企业违反法律、行政法规规定或者合同约定，拒绝或者拖延支付民营经济组织账款", .publicArrearsTrigger),
     ("予以纠正", .rectifyArrears),
     ("依法予以赔偿", .compensateArrears),
     ("依法给予处分。", .disciplineArrears)]

theorem art73p1Mapping_decode_pinned :
    art73p1Mapping.decode "国家机关、事业单位、国有企业违反法律、行政法规规定或者合同约定，拒绝或者拖延支付民营经济组织账款" = some [.publicArrearsTrigger] ∧
    art73p1Mapping.decode "予以纠正" = some [.rectifyArrears] ∧
    art73p1Mapping.decode "依法予以赔偿" = some [.compensateArrears] ∧
    art73p1Mapping.decode "依法给予处分。" = some [.disciplineArrears] := by
  simp [art73p1Mapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms,
    LegalModel.EnumerationMapping.decode]


@[norm_projection] def art73p1Projection :
    LegalModel.EnumerationProjection art73p1Scope :=
  art73p1Mapping.statement .duty "国家机关、事业单位、国有企业"
    (decode := fun text => do
      guard (text == "纠正拒绝或拖延支付民营经济组织账款的行为，赔偿损失，处分责任人员")
      let a ← art73p1Mapping.decode "国家机关、事业单位、国有企业违反法律、行政法规规定或者合同约定，拒绝或者拖延支付民营经济组织账款"
      let b ← art73p1Mapping.decode "予以纠正"
      let c ← art73p1Mapping.decode "依法予以赔偿"
      let d ← art73p1Mapping.decode "依法给予处分。"
      return a ++ b ++ c ++ d)
    (prerequisites := ["违反法律、行政法规规定或者合同约定，拒绝或者拖延支付民营经济组织账款"])

/-- 第73条第1款上游抽取省略要素字符映射（地方政府不履行政策承诺与合同分支、有权机关主体、致损条件、不良后果及处分对象，均不附投影以防止支撑整条完整结论）。 -/
@[legal_model, legal_non_action] inductive Art73p1GapClause where
  | localGovCommitmentBreach
  | competentAuthoritySubject
  | lossConditionForCompensation
  | adverseEffectAndResponsiblePersons
  deriving DecidableEq, Repr

@[legal_model] def art73p1CommitmentGapScope : LegalModel (List Art73p1GapClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 73) "1"
    "地方各级人民政府及其有关部门不履行向民营经济组织依法作出的政策承诺、依法订立的合同的").literalModel
    "地方各级人民政府及其有关部门不履行依法作出的政策承诺或依法订立的合同亦适用本款责任。"
    "仅补齐第73条第1款上游抽取省略的非付款政策承诺与合同违约分支原文字符映射，待复核且不计完整核验。"
    [.localGovCommitmentBreach]

@[legal_model] def art73p1CommitmentGapMapping :
    LegalModel.EnumerationMapping art73p1CommitmentGapScope :=
  art73p1CommitmentGapScope.mapSingleExplicit
    "地方各级人民政府及其有关部门不履行向民营经济组织依法作出的政策承诺、依法订立的合同的"
    [.localGovCommitmentBreach]

@[legal_model] def art73p1AuthorityGapScope : LegalModel (List Art73p1GapClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 73) "1"
    "由有权机关").literalModel
    "本款纠正措施由有权机关实施。"
    "仅补齐第73条第1款上游抽取省略的纠正主体原文字符映射，待复核且不计完整核验。"
    [.competentAuthoritySubject]

@[legal_model] def art73p1AuthorityGapMapping :
    LegalModel.EnumerationMapping art73p1AuthorityGapScope :=
  art73p1AuthorityGapScope.mapSingleExplicit "由有权机关" [.competentAuthoritySubject]

@[legal_model] def art73p1LossGapScope : LegalModel (List Art73p1GapClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 73) "1"
    "造成损失的").literalModel
    "依法予以赔偿以造成损失为前提。"
    "仅补齐第73条第1款上游抽取省略的赔偿触发条件原文字符映射，待复核且不计完整核验。"
    [.lossConditionForCompensation]

@[legal_model] def art73p1LossGapMapping :
    LegalModel.EnumerationMapping art73p1LossGapScope :=
  art73p1LossGapScope.mapSingleExplicit "造成损失的" [.lossConditionForCompensation]

@[legal_model] def art73p1AdverseGapScope : LegalModel (List Art73p1GapClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 73) "1"
    "造成不良后果或者影响的，对负有责任的领导人员和直接责任人员").literalModel
    "依法给予处分以造成不良后果或者影响为前提，对象为负有责任的领导人员和直接责任人员。"
    "仅补齐第73条第1款上游抽取省略的处分触发条件与精确处分对象原文字符映射，待复核且不计完整核验。"
    [.adverseEffectAndResponsiblePersons]

@[legal_model] def art73p1AdverseGapMapping :
    LegalModel.EnumerationMapping art73p1AdverseGapScope :=
  art73p1AdverseGapScope.mapSingleExplicit "造成不良后果或者影响的，对负有责任的领导人员和直接责任人员" [.adverseEffectAndResponsiblePersons]

/-- 第73条第2款：大型企业违法违约拒付或拖延支付中小民营经济组织账款的法律责任。 -/
@[legal_model, legal_non_action] inductive Art73p2Clause where
  | largeEnterpriseArrearsLiability
  deriving DecidableEq, Repr

@[legal_model] def art73p2Scope : LegalModel (List Art73p2Clause) :=
  art73p2.literalModel
    "大型企业违法违约拒绝或拖延支付中小民营经济组织账款的依法承担法律责任。"
    "对应第73条第2款。"
    [.largeEnterpriseArrearsLiability]

@[legal_model] def art73p2Mapping : LegalModel.EnumerationMapping art73p2Scope :=
  art73p2Scope.mapSingle
    "大型企业违反法律、行政法规规定或者合同约定，拒绝或者拖延支付中小民营经济组织账款的，依法承担法律责任。"

@[norm_projection] def art73p2Projection :
    LegalModel.EnumerationProjection art73p2Scope :=
  art73p2Mapping.statement .duty "大型企业"
    (decode := art73p2Mapping.decodeExact
      "依法承担法律责任"
      "大型企业违反法律、行政法规规定或者合同约定，拒绝或者拖延支付中小民营经济组织账款的，依法承担法律责任。")
    (prerequisites := ["违反法律、行政法规规定或者合同约定，拒绝或者拖延支付中小民营经济组织账款"])

end CnLaw.Semantics.PrivateEconomy
