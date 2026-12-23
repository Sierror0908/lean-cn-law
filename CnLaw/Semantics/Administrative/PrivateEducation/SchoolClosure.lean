import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民办教育促进法》终止事由、学生安置与清偿顺位
2018-12-29 施行（本次核对 2026-12-15）
https://www.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620261.html

第56条回答何时应终止，第57至60条另以实际终止为前提。
吊销许可证不直接用作审批机关依法撤销学校的证据。逐项列出清算组织者，
不擅自排定数种原因并存时的先后。金额均为经核定的非负整数分。
-/

namespace CnLaw.Semantics.PrivateEducation.SchoolClosure
open CnLaw CnLaw.Organization

/-- 后两项分别核定资不抵债以及因此无法继续办学的因果联系。 -/
@[legal_model] structure Grounds where
  charterRequest : FactStatus
  approved : FactStatus
  permitRevoked : FactStatus
  insolvent : FactStatus
  cannotContinueBecauseOfDebt : FactStatus

@[legal_model] def mustClose : LegalModel (Grounds → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 56, "1"⟩,
        "民办学校有下列情形之一的，应当终止："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_040", "2018-12-29", 56, "1.1"⟩,
        "（一）根据学校章程规定要求终止，并经审批机关批准的；"⟩, .relatedProvision, "依章程申请与批准。"⟩,
       ⟨⟨⟨.registered "cn_04_040", "2018-12-29", 56, "1.2"⟩,
        "（二）被吊销办学许可证的；"⟩, .relatedProvision, "吊销办学许可证。"⟩,
       ⟨⟨⟨.registered "cn_04_040", "2018-12-29", 56, "1.3"⟩,
        "（三）因资不抵债无法继续办学的。"⟩, .relatedProvision, "资不抵债致无法继续办学。"⟩]
     conclusion := "获批的依章程申请、吊证、资不抵债致无法继续办学任一成立即应终止。"
     scopeNote := "仅判断第56条事由。另查实际终止及其具体依据。"
     externalFacts := ["学校申请的章程依据、审批、吊证、资债状况及无法继续办学的因果关系。"] },
   fun g => ((g.charterRequest.and g.approved).or g.permitRevoked).or
     (g.insolvent.and g.cannotContinueBecauseOfDebt)⟩

@[legal_auxiliary "三值析取的真值性质，供定理展开使用"]
private theorem eitherFact (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem grounds_iff (g : Grounds) :
    mustClose.expected g = .established ↔
      (g.charterRequest = .established ∧ g.approved = .established) ∨
      g.permitRevoked = .established ∨
      (g.insolvent = .established ∧ g.cannotContinueBecauseOfDebt = .established) := by
  simp only [mustClose, eitherFact, FactStatus.and_eq_established_iff, or_assoc]

theorem pending_request (a : FactStatus) :
    mustClose.expected ⟨.established, a, .negated, .established, .negated⟩ = a := by
  cases a <;> rfl

theorem revocation_suffices (g : Grounds) :
    mustClose.expected {g with permitRevoked := .established} = .established := by
  change (((g.charterRequest.and g.approved).or .established).or
    (g.insolvent.and g.cannotContinueBecauseOfDebt)) = .established
  cases g.charterRequest.and g.approved <;> rfl

/-- 依次输出在校生妥善安置、审批机关协助继续就学的义务触发。 -/
@[legal_model] def placement : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 57, "1"⟩,
        "民办学校终止时，应当妥善安置在校学生。实施义务教育的民办学校终止时，审批机关应当协助学校安排学生继续就学。"⟩
     methods := [.literal]
     conclusion := "终止时均负安置义务，实施义务教育的另触发审批机关协助义务。"
     scopeNote := "针对有在校学生的学校。只问义务是否发生，不评价履行质量。"
     externalFacts := ["实际终止、是否实施义务教育。"] },
   fun closed compulsory => (closed, closed.and compulsory)⟩

theorem assistance_requires_placement (c e : FactStatus)
    (h : (placement.expected c e).2 = .established) :
    (placement.expected c e).1 = .established ∧ e = .established := by
  exact (FactStatus.and_eq_established_iff c e).mp h

theorem placement_without_assistance :
    placement.expected .established .negated = (.established, .negated) ∧
    placement.expected .established .undetermined = (.established, .undetermined) := by decide

/-- 依次为清算义务、学校组织、审批机关组织、人民法院组织。
后三项输入分别是本次终止所据原因，须与已查明的决定相符。 -/
@[legal_model] def liquidation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 58, "2"⟩,
        "民办学校自己要求终止的，由民办学校组织清算；被审批机关依法撤销的，由审批机关组织清算；因资不抵债无法继续办学而被终止的，由人民法院组织清算。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_040", "2018-12-29", 58, "1"⟩,
        "民办学校终止时，应当依法进行财务清算。"⟩, .relatedProvision, "终止触发财务清算。"⟩]
     conclusion := "按自行要求终止、被审批机关依法撤销、因资不抵债无法继续办学而被终止分别确定组织者。"
     scopeNote := "不把吊销许可证与撤销学校混同，未核定组织者不免除清算义务。"
     externalFacts := ["终止与否及各项终止原因，法院实际受理另核。"] },
   fun c own annulled debt => (c, c.and own, c.and annulled, c.and debt)⟩

theorem cause_controls_organizer (a b d : FactStatus) :
    liquidation.expected .established a b d = (.established, a, b, d) := by
  cases a <;> cases b <;> cases d <;> rfl

theorem unverified_annulment :
    mustClose.expected ⟨.negated, .negated, .established, .negated, .negated⟩ = .established ∧
    liquidation.expected .established .negated .undetermined .negated =
      (.established, .negated, .undetermined, .negated) := by decide

theorem debt_termination (a b : FactStatus) :
    (liquidation.expected .established a b .established).2.2.2 = .established := rfl

/-- 可供本条分配的财产、三档债务总额。工资与应缴社保合并在第二档。 -/
@[legal_model] structure Pool where
  funds : Nat
  refunds : Nat
  payrollAndSocial : Nat
  otherDebt : Nat

/-- 依次返回退费额、工资社保合计、其他偿债额、偿清后的剩余财产。 -/
@[legal_model] def distribution : LegalModel (Pool → Nat × Nat × Nat × Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 59, "1"⟩,
        "对民办学校的财产按照下列顺序清偿："⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_040", "2018-12-29", 59, "1.1"⟩,
        "（一）应退受教育者学费、杂费和其他费用；"⟩, .relatedProvision, "第一顺位。"⟩,
       ⟨⟨⟨.registered "cn_04_040", "2018-12-29", 59, "1.2"⟩,
        "（二）应发教职工的工资及应缴纳的社会保险费用；"⟩, .relatedProvision, "第二顺位。"⟩,
       ⟨⟨⟨.registered "cn_04_040", "2018-12-29", 59, "1.3"⟩,
        "（三）偿还其他债务。"⟩, .relatedProvision, "第三顺位。"⟩,
       ⟨⟨⟨.registered "cn_04_040", "2018-12-29", 59, "2"⟩,
        "非营利性民办学校清偿上述债务后的剩余财产继续用于其他非营利性学校办学；营利性民办学校清偿上述债务后的剩余财产，依照公司法的有关规定处理。"⟩, .relatedProvision, "全部清偿后才计算剩余财产。"⟩]
     conclusion := "按顺序在每一档用可用余额偿至该档债权上限。"
     scopeNote := "只算各档合计。非营利学校剩余财产继续用于其他非营利学校办学，营利学校另依公司法，本模型不计算举办者可获金额。"
     assumptions := ["限定可适用本条顺位且已确定可供分配的财产，按整数分一次用足，不处理同档内部分配。"]
     externalFacts := ["各档债务及资金完整核定。清算费用、担保物权和其他特别顺位先行另核。"] },
   fun p =>
     let second := p.funds - p.refunds
     let third := second - p.payrollAndSocial
     (min p.funds p.refunds, min second p.payrollAndSocial,
       min third p.otherDebt, third - p.otherDebt)⟩

theorem funds_conserved (p : Pool) :
    let r := distribution.expected p
    r.1 + r.2.1 + r.2.2.1 + r.2.2.2 = p.funds := by
  dsimp [distribution]
  omega

theorem refund_shortfall (p : Pool) (h : p.funds ≤ p.refunds) :
    distribution.expected p = (p.funds, 0, 0, 0) := by
  simp [distribution, Nat.sub_eq_zero_of_le h, Nat.min_eq_left h]

theorem other_debt_positive (p : Pool) :
    0 < (distribution.expected p).2.2.1 ↔
      p.refunds + p.payrollAndSocial < p.funds ∧ 0 < p.otherDebt := by
  dsimp [distribution]
  omega

theorem one_fen_for_other (r w d : Nat) :
    distribution.expected ⟨r+w+1, r, w, d+1⟩ = (r, w, 1, 0) := by
  simp only [distribution, Prod.mk.injEq]
  omega

theorem surplus_iff (p : Pool) :
    0 < (distribution.expected p).2.2.2 ↔
      p.refunds + p.payrollAndSocial + p.otherDebt < p.funds := by
  dsimp [distribution]
  omega

/-- 在已终止场景核对法定收尾事项是否齐备。 -/
@[legal_model] def finalSteps : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 60, "1"⟩,
        "终止的民办学校，由审批机关收回办学许可证和销毁印章，并注销登记。"⟩
     methods := [.literal]
     conclusion := "审批机关收回许可证、销毁印章和注销登记三项均需核实。"
     scopeNote := "只核对本条事项，不替代学校向登记机关办理注销、向社会公告等配套程序。"
     externalFacts := ["已终止学校的许可证收回、印章销毁和注销登记完成证据。"] },
   fun permit seals deregistered => (permit.and seals).and deregistered⟩

theorem cancellation_alone (a b : FactStatus) :
    finalSteps.expected a b .established = .established ↔
      a = .established ∧ b = .established := by
  simp [finalSteps, FactStatus.and_eq_established_iff]

theorem seal_evidence (s : FactStatus) :
    finalSteps.expected .established s .established = s := by
  cases s <;> rfl

/-! ## NormVerify 逐条原文—规则机器对照投影（第56、57、58、59、60条） -/

/-- 第56条民办学校法定终止义务（含上游抽取省略三项子目引文之边界）。 -/
@[legal_model, legal_non_action] inductive Art56CloseDuty where
  | terminateUponStatutoryGrounds
  deriving DecidableEq, Repr

@[legal_model] def art56Scope : LegalModel (List Art56CloseDuty) :=
  ⟨mustClose.reading, [.terminateUponStatutoryGrounds]⟩

@[legal_model] def art56Mapping : LegalModel.EnumerationMapping art56Scope :=
  art56Scope.mapSingle "民办学校有下列情形之一的，应当终止"

@[norm_projection] def art56Projection : LegalModel.EnumerationProjection art56Scope :=
  art56Mapping.statement .duty "民办学校"
    (decode := art56Mapping.decodeWrapped "民办学校有下列情形之一的，")
    (prerequisites :=
      ["根据学校章程规定要求终止，并经审批机关批准的",
       "被吊销办学许可证的",
       "因资不抵债无法继续办学的"])

/-- 第56条三项法定终止事由词项映射（补全上游抽取省略子项原文之完整映射）。 -/
@[legal_model, legal_non_action] inductive Art56GroundItem where
  | charterApprovedTermination
  | permitRevoked
  | insolventUnableToContinue
  deriving DecidableEq, Repr

@[legal_model] def art56ItemsScope : LegalModel (List Art56GroundItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 56) "1"
    "民办学校有下列情形之一的，应当终止：\n（一）根据学校章程规定要求终止，并经审批机关批准的；\n（二）被吊销办学许可证的；\n（三）因资不抵债无法继续办学的。").literalModel
    "明列第56条三项法定终止事由。"
    "与统领句投影共同覆盖第56条全部实质原文；受上游抽取省略子项限制保留部分覆盖边界。"
    [.charterApprovedTermination, .permitRevoked, .insolventUnableToContinue]

@[legal_model] def art56ItemsMapping : LegalModel.EnumerationMapping art56ItemsScope :=
  art56ItemsScope.mapAtoms
    [("根据学校章程规定要求终止，并经审批机关批准的", .charterApprovedTermination),
     ("被吊销办学许可证的", .permitRevoked),
     ("因资不抵债无法继续办学的", .insolventUnableToContinue)]

/-- 第57条前句：民办学校终止时妥善安置在校学生义务。 -/
@[legal_model, legal_non_action] inductive Art57PlaceDuty where
  | properlyPlaceStudents
  deriving DecidableEq, Repr

@[legal_model] def art57PlaceScope : LegalModel (List Art57PlaceDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 57) "1"
    "民办学校终止时，应当妥善安置在校学生。").literalModel
    "民办学校终止时应当妥善安置在校学生。"
    "对应第57条第1句。"
    [.properlyPlaceStudents]

@[legal_model] def art57PlaceMapping : LegalModel.EnumerationMapping art57PlaceScope :=
  art57PlaceScope.mapSingle "民办学校终止时，应当妥善安置在校学生"

@[norm_projection] def art57PlaceProjection : LegalModel.EnumerationProjection art57PlaceScope :=
  art57PlaceMapping.statement .duty "民办学校"
    (decode := art57PlaceMapping.decodeWrapped "民办学校终止时，应当")
    (prerequisites := ["民办学校终止时"])

/-- 第57条后句：义务教育民办学校终止时审批机关协助继续就学义务。 -/
@[legal_model, legal_non_action] inductive Art57AssistDuty where
  | assistStudentsContinueSchooling
  deriving DecidableEq, Repr

@[legal_model] def art57AssistScope : LegalModel (List Art57AssistDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 57) "1"
    "实施义务教育的民办学校终止时，审批机关应当协助学校安排学生继续就学。").literalModel
    "实施义务教育的民办学校终止时，审批机关应当协助学校安排学生继续就学。"
    "对应第57条第2句。"
    [.assistStudentsContinueSchooling]

@[legal_model] def art57AssistMapping : LegalModel.EnumerationMapping art57AssistScope :=
  art57AssistScope.mapSingle "实施义务教育的民办学校终止时，审批机关应当协助学校安排学生继续就学"

@[norm_projection] def art57AssistProjection : LegalModel.EnumerationProjection art57AssistScope :=
  art57AssistMapping.statement .duty "审批机关"
    (decode := art57AssistMapping.decodeWrapped "实施义务教育的民办学校终止时，审批机关应当")
    (prerequisites := ["实施义务教育的民办学校终止时"])

/-- 第58条第1款终止时依法财务清算义务。 -/
@[legal_model, legal_non_action] inductive Art58p1LiquidateDuty where
  | conductFinancialLiquidation
  deriving DecidableEq, Repr

@[legal_model] def art58p1Scope : LegalModel (List Art58p1LiquidateDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 58) "1"
    "民办学校终止时，应当依法进行财务清算。").literalModel
    "民办学校终止时应当依法进行财务清算。"
    "对应第58条第1款。"
    [.conductFinancialLiquidation]

@[legal_model] def art58p1Mapping : LegalModel.EnumerationMapping art58p1Scope :=
  art58p1Scope.mapSingle "民办学校终止时，应当依法进行财务清算"

@[norm_projection] def art58p1Projection : LegalModel.EnumerationProjection art58p1Scope :=
  art58p1Mapping.statement .duty "民办学校"
    (decode := art58p1Mapping.decodeWrapped "民办学校终止时，应当")
    (prerequisites := ["民办学校终止时"])

/-- 第58条第2款第1分句：民办学校自己要求终止的由民办学校组织清算。 -/
@[legal_model, legal_non_action] inductive Art58p2SchoolLiq where
  | schoolOrganizesLiquidation
  deriving DecidableEq, Repr

@[legal_model] def art58p2SchoolScope : LegalModel (List Art58p2SchoolLiq) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 58) "2"
    "民办学校自己要求终止的，由民办学校组织清算；").literalModel
    "民办学校自己要求终止的，由民办学校组织清算。"
    "对应第58条第2款第1分句。"
    [.schoolOrganizesLiquidation]

@[legal_model] def art58p2SchoolMapping : LegalModel.EnumerationMapping art58p2SchoolScope :=
  art58p2SchoolScope.mapSingle "民办学校自己要求终止的，由民办学校组织清算"

@[norm_projection] def art58p2SchoolProjection :
    LegalModel.EnumerationProjection art58p2SchoolScope :=
  art58p2SchoolMapping.statement .procedure "民办学校"
    (decode := art58p2SchoolMapping.decodeWrapped "民办学校自己要求终止的，由民办学校")
    (prerequisites := ["民办学校自己要求终止的"])

/-- 第58条第2款第2分句：被审批机关依法撤销的由审批机关组织清算。 -/
@[legal_model, legal_non_action] inductive Art58p2AuthorityLiq where
  | authorityOrganizesLiquidation
  deriving DecidableEq, Repr

@[legal_model] def art58p2AuthorityScope : LegalModel (List Art58p2AuthorityLiq) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 58) "2"
    "被审批机关依法撤销的，由审批机关组织清算；").literalModel
    "被审批机关依法撤销的，由审批机关组织清算。"
    "对应第58条第2款第2分句。"
    [.authorityOrganizesLiquidation]

@[legal_model] def art58p2AuthorityMapping : LegalModel.EnumerationMapping art58p2AuthorityScope :=
  art58p2AuthorityScope.mapSingle "被审批机关依法撤销的，由审批机关组织清算"

@[norm_projection] def art58p2AuthorityProjection :
    LegalModel.EnumerationProjection art58p2AuthorityScope :=
  art58p2AuthorityMapping.statement .procedure "审批机关"
    (decode := art58p2AuthorityMapping.decodeWrapped "被审批机关依法撤销的，由审批机关")
    (prerequisites := ["被审批机关依法撤销的"])

/-- 第58条第2款第3分句：因资不抵债无法继续办学而被终止的由人民法院组织清算。 -/
@[legal_model, legal_non_action] inductive Art58p2CourtLiq where
  | courtOrganizesLiquidation
  deriving DecidableEq, Repr

@[legal_model] def art58p2CourtScope : LegalModel (List Art58p2CourtLiq) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 58) "2"
    "因资不抵债无法继续办学而被终止的，由人民法院组织清算。").literalModel
    "因资不抵债无法继续办学而被终止的，由人民法院组织清算。"
    "对应第58条第2款第3分句。"
    [.courtOrganizesLiquidation]

@[legal_model] def art58p2CourtMapping : LegalModel.EnumerationMapping art58p2CourtScope :=
  art58p2CourtScope.mapSingle "因资不抵债无法继续办学而被终止的，由人民法院组织清算"

@[norm_projection] def art58p2CourtProjection :
    LegalModel.EnumerationProjection art58p2CourtScope :=
  art58p2CourtMapping.statement .procedure "人民法院"
    (decode := art58p2CourtMapping.decodeWrapped "因资不抵债无法继续办学而被终止的，由人民法院")
    (prerequisites := ["因资不抵债无法继续办学而被终止的"])

/-- 第59条第1款民办学校财产法定清偿顺序（含上游抽取省略三项子目引文之边界）。 -/
@[legal_model, legal_non_action] inductive Art59p1PriorityProc where
  | statutoryRepaymentOrder
  deriving DecidableEq, Repr

@[legal_model] def art59p1Scope : LegalModel (List Art59p1PriorityProc) :=
  ⟨distribution.reading, [.statutoryRepaymentOrder]⟩

@[legal_model] def art59p1Mapping : LegalModel.EnumerationMapping art59p1Scope :=
  art59p1Scope.mapSingle "对民办学校的财产按照下列顺序清偿"

@[norm_projection] def art59p1Projection : LegalModel.EnumerationProjection art59p1Scope :=
  art59p1Mapping.statement .procedure "民办学校清算组"
    (decode := art59p1Mapping.decodeExact
      "按照下列顺序清偿：应退受教育者学费、杂费和其他费用；应发教职工的工资及应缴纳的社会保险费用；偿还其他债务"
      "对民办学校的财产按照下列顺序清偿")
    (prerequisites := ["对民办学校的财产进行清偿"])

/-- 第59条第1款三项法定清偿顺位词项映射（补全上游抽取省略子项原文之完整映射）。 -/
@[legal_model, legal_non_action] inductive Art59p1OrderItem where
  | studentRefunds
  | staffWagesAndSocialInsurance
  | otherDebts
  deriving DecidableEq, Repr

@[legal_model] def art59p1ItemsScope : LegalModel (List Art59p1OrderItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 59) "1"
    "对民办学校的财产按照下列顺序清偿：\n（一）应退受教育者学费、杂费和其他费用；\n（二）应发教职工的工资及应缴纳的社会保险费用；\n（三）偿还其他债务。").literalModel
    "明列第59条第1款三档法定清偿顺位。"
    "与统领句投影共同覆盖第59条第1款全部实质原文；受上游抽取省略子项限制保留部分覆盖边界。"
    [.studentRefunds, .staffWagesAndSocialInsurance, .otherDebts]

@[legal_model] def art59p1ItemsMapping : LegalModel.EnumerationMapping art59p1ItemsScope :=
  art59p1ItemsScope.mapAtoms
    [("应退受教育者学费、杂费和其他费用", .studentRefunds),
     ("应发教职工的工资及应缴纳的社会保险费用", .staffWagesAndSocialInsurance),
     ("偿还其他债务", .otherDebts)]

/-- 第59条第2款前段：非营利性民办学校剩余财产继续用于其他非营利性学校办学。 -/
@[legal_model, legal_non_action] inductive Art59p2NonProfitSurplus where
  | continueForNonProfitEducation
  deriving DecidableEq, Repr

@[legal_model] def art59p2NonProfitScope : LegalModel (List Art59p2NonProfitSurplus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 59) "2"
    "非营利性民办学校清偿上述债务后的剩余财产继续用于其他非营利性学校办学；").literalModel
    "非营利性民办学校清偿债务后的剩余财产继续用于其他非营利性学校办学。"
    "对应第59条第2款前段。"
    [.continueForNonProfitEducation]

@[legal_model] def art59p2NonProfitMapping : LegalModel.EnumerationMapping art59p2NonProfitScope :=
  art59p2NonProfitScope.mapSingle "非营利性民办学校清偿上述债务后的剩余财产继续用于其他非营利性学校办学"

@[norm_projection] def art59p2NonProfitProjection :
    LegalModel.EnumerationProjection art59p2NonProfitScope :=
  art59p2NonProfitMapping.statement .procedure "非营利性民办学校"
    (decode := art59p2NonProfitMapping.decodeWrapped "非营利性民办学校")
    (prerequisites := ["非营利性民办学校清偿上述债务后的剩余财产"])

/-- 第59条第2款后段：营利性民办学校剩余财产依照公司法有关规定处理。 -/
@[legal_model, legal_non_action] inductive Art59p2ForProfitSurplus where
  | handlePerCompanyLaw
  deriving DecidableEq, Repr

@[legal_model] def art59p2ForProfitScope : LegalModel (List Art59p2ForProfitSurplus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 59) "2"
    "营利性民办学校清偿上述债务后的剩余财产，依照公司法的有关规定处理。").literalModel
    "营利性民办学校清偿债务后的剩余财产依照公司法有关规定处理。"
    "对应第59条第2款后段。"
    [.handlePerCompanyLaw]

@[legal_model] def art59p2ForProfitMapping : LegalModel.EnumerationMapping art59p2ForProfitScope :=
  art59p2ForProfitScope.mapSingle "营利性民办学校清偿上述债务后的剩余财产，依照公司法的有关规定处理"

@[norm_projection] def art59p2ForProfitProjection :
    LegalModel.EnumerationProjection art59p2ForProfitScope :=
  art59p2ForProfitMapping.statement .procedure "营利性民办学校"
    (decode := art59p2ForProfitMapping.decodeWrapped "营利性民办学校")
    (prerequisites := ["营利性民办学校清偿上述债务后的剩余财产"])

/-- 第60条终止民办学校收回许可证、销毁印章并注销登记义务。 -/
@[legal_model, legal_non_action] inductive Art60FinalizeDuty where
  | reclaimPermitDestroySealsAndCancel
  deriving DecidableEq, Repr

@[legal_model] def art60Scope : LegalModel (List Art60FinalizeDuty) :=
  ⟨finalSteps.reading, [.reclaimPermitDestroySealsAndCancel]⟩

@[legal_model] def art60Mapping : LegalModel.EnumerationMapping art60Scope :=
  art60Scope.mapSingle "终止的民办学校，由审批机关收回办学许可证和销毁印章，并注销登记"

@[norm_projection] def art60Projection : LegalModel.EnumerationProjection art60Scope :=
  art60Mapping.statement .duty "审批机关"
    (decode := art60Mapping.decodeWrapped "终止的民办学校，由审批机关")
    (prerequisites := ["民办学校终止"])

end CnLaw.Semantics.PrivateEducation.SchoolClosure
