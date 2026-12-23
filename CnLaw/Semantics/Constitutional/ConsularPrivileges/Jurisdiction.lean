import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国领事特权与豁免条例（1990-10-30 通过、公布并施行）
外交部 https://www.mfa.gov.cn/web/lbfw_673061/fgzl_673083/202201/t20220114_10495614.shtml

第十四条与第二十二条第一、二款合读，先查职务行为的直接依据，再查民事例外。
第十六条另查能否援用既有豁免及执行阶段的放弃。不裁定第二十六、二十七条下的个案待遇。
-/
namespace CnLaw.Semantics.ConsularPrivileges
open CnLaw CnLaw.Organization

@[legal_source] def art14p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", .ordinary 14, "1"⟩
  quotation := "领事官员和领馆行政技术人员执行职务的行为享有司法和行政管辖豁免。领事官员执行职务以外的行为的管辖豁免，按照中国与外国签订的双边条约、协定或者根据对等原则办理。"

@[legal_source] def art14p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", .ordinary 14, "2"⟩
  quotation := "领事官员和领馆行政技术人员享有的司法管辖豁免不适用于下列各项民事诉讼：\n（一）涉及未明示以派遣国代表身份所订的契约的诉讼；\n（二）涉及在中国境内的私有不动产的诉讼，但以派遣国代表身份所拥有的为领馆使用的不动产不在此限；\n（三）以私人身份进行的遗产继承的诉讼；\n（四）因车辆、船舶或者航空器在中国境内造成的事故涉及损害赔偿的诉讼。"

@[legal_source] def art22p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", .ordinary 22, "1"⟩
  quotation := "领事官员如果是中国公民或者在中国永久居留的外国人，仅就其执行职务的行为，享有本条例规定的特权与豁免。"

@[legal_source] def art22p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", .ordinary 22, "2"⟩
  quotation := "领馆行政技术人员或者领馆服务人员如果是中国公民或者在中国永久居留的外国人，除没有义务就其执行职务所涉及事项作证外，不享有本条例规定的特权与豁免。"

/-- 第十四条两类主体。身份未核定用 none。 -/
@[legal_model, legal_non_action] inductive Role where
  | officer | administrativeTechnical
  deriving DecidableEq

/-- 仅判断职务行为的直接授权。中国公民或在华永久居留的外国人受第二十二条限制。 -/
@[legal_model] def officialBasis (role : Option Role)
    (onDuty chinese permanentForeign : FactStatus) : FactStatus :=
  onDuty.and (match role with
    | some .officer => .established
    | some .administrativeTechnical => (chinese.or permanentForeign).not
    | none => .undetermined)

/-- 转致提示独立保留，即使条例自身的待遇受限也不排除另查条约。 -/
@[legal_model] def referral (role : Option Role) (onDuty : FactStatus) : FactStatus :=
  onDuty.not.and (match role with
    | some .officer => .established
    | some .administrativeTechnical => .negated
    | none => .undetermined)

@[legal_model] def basisBinding : LegalModel
    ((Option Role → FactStatus → FactStatus → FactStatus → FactStatus) ×
     (Option Role → FactStatus → FactStatus)) :=
  ⟨{ source := art14p1
     methods := [.literal, .systematic]
     supporting := [⟨art22p1, .relatedProvision, "受限领事官员仅保留职务行为待遇。"⟩,
       ⟨art22p2, .relatedProvision, "受限行政技术人员保留的作证例外不产生管辖豁免。"⟩]
     conclusion := "职务行为的司法和行政豁免受身份限制，官员非职务行为另查双边条约、协定或对等原则。"
     scopeNote := "直接依据不成立不排除其他依据。转致提示不判定待遇。"
     assumptions := ["仅在第十四条两类人员中区分身份，未查清的事实保留未定。"]
     externalFacts := ["领馆身份、职务关联、中国国籍、外国人在华永久居留资格。"] },
   (officialBasis, referral)⟩

theorem staff_basis_iff (d c p : FactStatus) :
    officialBasis (some .administrativeTechnical) d c p = .established ↔
    d = .established ∧ c = .negated ∧ p = .negated := by
  cases d <;> cases c <;> cases p <;> decide

theorem officer_basis (d c p : FactStatus) :
    officialBasis (some .officer) d c p = d ∧ referral (some .officer) d = d.not := by
  cases d <;> exact ⟨rfl, rfl⟩

theorem unknown_role (d c p : FactStatus) :
    officialBasis none d c p ≠ .established ∧ referral none d ≠ .established := by
  cases d <;> constructor <;> intro h <;> cases h

/-- 同一案件可能命中多项。最后一项指车辆、船舶或航空器在中国境内造成事故的损害赔偿诉讼。 -/
@[legal_model] structure Claims where
  contract : FactStatus
  expressRepresentation : FactStatus
  privateRealtyInChina : FactStatus
  heldAsRepresentative : FactStatus
  forConsulate : FactStatus
  privateSuccession : FactStatus
  domesticTransportAccidentDamages : FactStatus

@[legal_model] def excluded (civil : FactStatus) (x : Claims) : FactStatus :=
  civil.and ((x.contract.and x.expressRepresentation.not).or
    ((x.privateRealtyInChina.and (x.heldAsRepresentative.and x.forConsulate).not).or
    (x.privateSuccession.or x.domesticTransportAccidentDamages)))

@[legal_model] def directImmunity (role : Option Role)
    (d c p civil : FactStatus) (x : Claims) : FactStatus :=
  (officialBasis role d c p).and (excluded civil x).not

@[legal_model] def civilBinding : LegalModel
    ((FactStatus → Claims → FactStatus) ×
     (Option Role → FactStatus → FactStatus → FactStatus → FactStatus → Claims → FactStatus)) :=
  ⟨{ source := art14p2
     methods := [.literal, .systematic]
     supporting := [⟨art14p1, .relatedProvision, "先查职务行为依据。"⟩,
       ⟨art22p1, .relatedProvision, "官员职务范围。"⟩, ⟨art22p2, .relatedProvision, "行政技术人员限制。"⟩]
     conclusion := "四项任一成立即排除民事诉讼中的司法豁免。代表身份持有且供领馆使用只排除第二项。"
     scopeNote := "限条例直接给予的管辖豁免，尚未处理放弃和反诉。"
     assumptions := ["逐项核定，可同时成立。非民事程序不套用第二款。"]
     externalFacts := ["诉讼性质、订约时明示代表身份、不动产所在地及权属用途、继承身份、事故工具地点与赔偿请求。"] },
   (excluded, directImmunity)⟩

theorem noncivil_preserves_basis (r : Option Role) (d c p : FactStatus) (x : Claims) :
    directImmunity r d c p .negated x = officialBasis r d c p := by
  unfold directImmunity
  cases officialBasis r d c p <;> rfl

theorem realty_exception_iff (held used : FactStatus) :
    excluded .established ⟨.negated, .undetermined, .established, held, used, .negated, .negated⟩ =
      .negated ↔ held = .established ∧ used = .established := by
  cases held <;> cases used <;> decide

theorem civil_exception_blocks (r : Option Role) (d c p : FactStatus) (x : Claims)
    (h : excluded .established x = .established) :
    directImmunity r d c p .established x = .negated := by
  unfold directImmunity
  rw [h]
  cases officialBasis r d c p <;> rfl

@[legal_source] def art16p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", .ordinary 16, "1"⟩
  quotation := "本条例规定的有关人员所享有的管辖豁免可以由派遣国政府明确表示放弃。"

@[legal_source] def art16p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", .ordinary 16, "2"⟩
  quotation := "依照本条例规定享有管辖豁免的人员如果主动提起诉讼，对与本诉直接有关的反诉，不得援用管辖豁免。"

@[legal_source] def art16p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", .ordinary 16, "3"⟩
  quotation := "放弃民事管辖豁免或者行政管辖豁免，不包括对判决的执行也放弃豁免。放弃对判决执行的豁免须由派遣国政府另作明确表示。"

/-- 对当前请求能否援用。反诉限制和政府放弃分别作用，不把反诉视为全面放弃。 -/
@[legal_model] def invocable (immunity expressGovernmentWaiver initiated directlyRelatedCounterclaim :
    FactStatus) : FactStatus :=
  (immunity.and expressGovernmentWaiver.not).and (initiated.and directlyRelatedCounterclaim).not

/-- 民事或行政判决执行阶段仅检查另行明示要件，不判断是否原有执行豁免。 -/
@[legal_model] def executionWaiver (sendingGovernment separateExpress : FactStatus) : FactStatus :=
  sendingGovernment.and separateExpress

@[legal_model] def waiverBinding : LegalModel
    ((FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) ×
     (FactStatus → FactStatus → FactStatus)) :=
  ⟨{ source := art16p1
     methods := [.literal, .systematic]
     supporting := [⟨art16p2, .relatedProvision, "主动起诉者对直接有关的反诉不得援用。"⟩,
       ⟨art16p3, .relatedProvision, "民事或行政管辖放弃不及执行。"⟩]
     conclusion := "已享有的管辖豁免受派遣国政府明示放弃及反诉限制。执行放弃须该政府另行明示。"
     scopeNote := "仅判断本条下的援用与放弃要件，不判断执行许可。"
     assumptions := ["反诉及其直接关联合为一个事实，执行声明单独核定。"]
     externalFacts := ["既有豁免、派遣国政府对本案的明示、主动起诉、反诉关联性、执行声明主体及内容。"] },
   (invocable, executionWaiver)⟩

theorem invocable_iff (i w a b : FactStatus) :
    invocable i w a b = .established ↔ i = .established ∧ w = .negated ∧
      (a = .negated ∨ b = .negated) := by
  cases i <;> cases w <;> cases a <;> cases b <;> decide

theorem execution_separate (a b g s : FactStatus) :
    invocable .established .established a b = .negated ∧
    (executionWaiver g s = .established ↔ g = .established ∧ s = .established) := by
  constructor
  · rfl
  · exact FactStatus.and_eq_established_iff g s

/-- 合成对照：明示身份消除契约这一项，不能消除独立命中的继承或事故项。 -/
theorem contract_and_other_claims (express inheritance accident : FactStatus) :
    excluded .established
      ⟨.established, express, .negated, .undetermined, .undetermined, inheritance, accident⟩ =
      .negated ↔ express = .established ∧ inheritance = .negated ∧ accident = .negated := by
  cases express <;> cases inheritance <;> cases accident <;> decide

-- 已以代表身份持有，改变领馆用途。用途未核定时不得推定豁免或排除。
example :
    directImmunity (some .officer) .established .established .negated .established
      ⟨.negated, .negated, .established, .established, .established, .negated, .negated⟩ =
      .established ∧
    directImmunity (some .officer) .established .established .negated .established
      ⟨.negated, .negated, .established, .established, .negated, .negated, .negated⟩ =
      .negated ∧
    directImmunity (some .officer) .established .established .negated .established
      ⟨.negated, .negated, .established, .established, .undetermined, .negated, .negated⟩ =
      .undetermined := by decide

-- 同一主动起诉者，改变反诉关联。仅放弃管辖、另行放弃执行及主体不符分别检验。
example :
    invocable .established .negated .established .established = .negated ∧
    invocable .established .negated .established .negated = .established ∧
    invocable .established .established .negated .negated = .negated ∧
    executionWaiver .established .negated = .negated ∧
    executionWaiver .established .established = .established ∧
    executionWaiver .negated .established = .negated := by decide


/-! ## 补齐第22条第3款与 NormVerify 逐条明列对照（第14、16、22条） -/

/-- 第14条第1款前句：领事官员和领馆行政技术人员执行职务行为的司法和行政管辖豁免。 -/
@[legal_model] def art14p1OfficialScope : LegalModel (List Role) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_019", "1990-10-30"⟩ (.ordinary 14) "1"
    "领事官员和领馆行政技术人员执行职务的行为享有司法和行政管辖豁免。").literalModel
    "领事官员和领馆行政技术人员执行职务的行为享有司法和行政管辖豁免。"
    "对应第14条第1款第1句两类人员及其职务豁免范围。"
    [.officer, .administrativeTechnical]

@[legal_model] def art14p1OfficialMapping : LegalModel.EnumerationMapping art14p1OfficialScope :=
  art14p1OfficialScope.mapAtoms
    [("领事官员", .officer),
     ("和领馆行政技术人员执行职务的行为享有司法和行政管辖豁免", .administrativeTechnical)]

@[norm_projection] def art14p1OfficialProjection :
    LegalModel.EnumerationProjection art14p1OfficialScope :=
  art14p1OfficialMapping.statement .exemption "领事官员和领馆行政技术人员"
    (decode := fun text => do
      guard (text == "执行职务的行为享有司法和行政管辖豁免")
      let a ← art14p1OfficialMapping.decode "领事官员"
      let b ← art14p1OfficialMapping.decode ("和领馆行政技术人员" ++ text)
      return a ++ b)
    (prerequisites := ["执行职务的行为"])

/-- 第14条第1款后句：领事官员非职务行为管辖豁免的条约与对等办理程序。 -/
@[legal_model, legal_non_action] inductive Art14p1ReferralRule where
  | treatyOrReciprocityReferral
  deriving DecidableEq, Repr

@[legal_model] def art14p1ReferralScope : LegalModel (List Art14p1ReferralRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_019", "1990-10-30"⟩ (.ordinary 14) "1"
    "领事官员执行职务以外的行为的管辖豁免，按照中国与外国签订的双边条约、协定或者根据对等原则办理。").literalModel
    "领事官员执行职务以外行为的管辖豁免按双边条约、协定或对等原则办理。"
    "对应第14条第1款第2句转致办理程序。"
    [.treatyOrReciprocityReferral]

@[legal_model] def art14p1ReferralMapping : LegalModel.EnumerationMapping art14p1ReferralScope :=
  art14p1ReferralScope.mapSingle "领事官员执行职务以外的行为的管辖豁免，按照中国与外国签订的双边条约、协定或者根据对等原则办理"

@[norm_projection] def art14p1ReferralProjection :
    LegalModel.EnumerationProjection art14p1ReferralScope :=
  art14p1ReferralMapping.statement .procedure "领事官员"
    (decode := art14p1ReferralMapping.decodeExact
      "执行职务以外的行为的管辖豁免按照双边条约、协定或对等原则办理"
      "领事官员执行职务以外的行为的管辖豁免，按照中国与外国签订的双边条约、协定或者根据对等原则办理")
    (prerequisites := ["执行职务以外的行为"])

/-- 第14条第2款民事诉讼司法管辖豁免例外统领句与四项列举。 -/
@[legal_model, legal_non_action] inductive Art14p2CivilException where
  | civilExclusionLead
  | undisclosedRepresentativeContract
  | privateRealEstateInChina
  | privateSuccessionSuit
  | domesticTransportAccidentDamages
  deriving DecidableEq, Repr

@[legal_model] def art14p2LeadScope : LegalModel (List Art14p2CivilException) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_019", "1990-10-30"⟩ (.ordinary 14) "2"
    "领事官员和领馆行政技术人员享有的司法管辖豁免不适用于下列各项民事诉讼：").literalModel
    "领事官员和领馆行政技术人员享有的司法管辖豁免不适用于第14条第2款列举的四项民事诉讼。"
    "对应第14条第2款统领句。"
    [.civilExclusionLead]

@[legal_model] def art14p2LeadMapping : LegalModel.EnumerationMapping art14p2LeadScope :=
  art14p2LeadScope.mapSingle "领事官员和领馆行政技术人员享有的司法管辖豁免不适用于下列各项民事诉讼"

@[norm_projection] def art14p2LeadProjection :
    LegalModel.EnumerationProjection art14p2LeadScope :=
  art14p2LeadMapping.statement .exemption "领事官员和领馆行政技术人员"
    (decode := art14p2LeadMapping.decodeExact
      "司法管辖豁免不适用于特定民事诉讼"
      "领事官员和领馆行政技术人员享有的司法管辖豁免不适用于下列各项民事诉讼")
    (exceptions :=
      ["涉及未明示以派遣国代表身份所订的契约的诉讼",
       "涉及在中国境内的私有不动产的诉讼，但以派遣国代表身份所拥有的为领馆使用的不动产不在此限",
       "以私人身份进行的遗产继承的诉讼",
       "因车辆、船舶或者航空器在中国境内造成的事故涉及损害赔偿的诉讼"])
    (territorialScope := some "民事诉讼")

@[legal_model] def art14p2ItemsScope : LegalModel (List Art14p2CivilException) :=
  art14p2.literalModel
    "第14条第2款列举的四项不适用司法管辖豁免的民事诉讼。"
    "对应第14条第2款第1至4项。"
    [.undisclosedRepresentativeContract, .privateRealEstateInChina,
     .privateSuccessionSuit, .domesticTransportAccidentDamages]

@[legal_model] def art14p2ItemsMapping : LegalModel.EnumerationMapping art14p2ItemsScope :=
  art14p2ItemsScope.mapAtoms
    [("（一）涉及未明示以派遣国代表身份所订的契约的诉讼", .undisclosedRepresentativeContract),
     ("（二）涉及在中国境内的私有不动产的诉讼，但以派遣国代表身份所拥有的为领馆使用的不动产不在此限", .privateRealEstateInChina),
     ("（三）以私人身份进行的遗产继承的诉讼", .privateSuccessionSuit),
     ("（四）因车辆、船舶或者航空器在中国境内造成的事故涉及损害赔偿的诉讼", .domesticTransportAccidentDamages)]

/-- 第16条三款管辖豁免放弃、反诉限制与执行豁免另行放弃。 -/
@[legal_model, legal_non_action] inductive Art16WaiverRule where
  | expressJurisdictionWaiver
  | counterclaimBarOnInitiation
  | separateExecutionWaiver
  deriving DecidableEq, Repr

@[legal_model] def art16p1Scope : LegalModel (List Art16WaiverRule) :=
  ⟨waiverBinding.reading, [.expressJurisdictionWaiver]⟩
@[legal_model] def art16p1Mapping : LegalModel.EnumerationMapping art16p1Scope :=
  art16p1Scope.mapSingle "本条例规定的有关人员所享有的管辖豁免可以由派遣国政府明确表示放弃"
@[norm_projection] def art16p1Projection : LegalModel.EnumerationProjection art16p1Scope :=
  art16p1Mapping.statement .permission "派遣国政府"
    (decode := art16p1Mapping.decodeExact
      "可以明确表示放弃有关人员享有的管辖豁免"
      "本条例规定的有关人员所享有的管辖豁免可以由派遣国政府明确表示放弃")

@[legal_model] def art16p2Scope : LegalModel (List Art16WaiverRule) :=
  art16p2.literalModel "主动提起诉讼者对与本诉直接有关的反诉不得援用管辖豁免。" "对应第16条第2款。" [.counterclaimBarOnInitiation]
@[legal_model] def art16p2Mapping : LegalModel.EnumerationMapping art16p2Scope :=
  art16p2Scope.mapSingle "依照本条例规定享有管辖豁免的人员如果主动提起诉讼，对与本诉直接有关的反诉，不得援用管辖豁免"
@[norm_projection] def art16p2Projection : LegalModel.EnumerationProjection art16p2Scope :=
  art16p2Mapping.statement .prohibition "享有管辖豁免的人员"
    (decode := art16p2Mapping.decodeExact
      "不得对与本诉直接有关的反诉援用管辖豁免"
      "依照本条例规定享有管辖豁免的人员如果主动提起诉讼，对与本诉直接有关的反诉，不得援用管辖豁免")
    (prerequisites := ["主动提起诉讼"])

@[legal_model] def art16p3Scope : LegalModel (List Art16WaiverRule) :=
  art16p3.literalModel "放弃民事或行政管辖豁免不包括执行豁免，放弃执行豁免须由派遣国政府另作明确表示。" "对应第16条第3款。" [.separateExecutionWaiver]
@[legal_model] def art16p3Mapping : LegalModel.EnumerationMapping art16p3Scope :=
  art16p3Scope.mapSingle "放弃民事管辖豁免或者行政管辖豁免，不包括对判决的执行也放弃豁免。放弃对判决执行的豁免须由派遣国政府另作明确表示"
@[norm_projection] def art16p3Projection : LegalModel.EnumerationProjection art16p3Scope :=
  art16p3Mapping.statement .procedure "派遣国政府"
    (decode := art16p3Mapping.decodeExact
      "放弃对判决执行的豁免须另作明确表示"
      "放弃民事管辖豁免或者行政管辖豁免，不包括对判决的执行也放弃豁免。放弃对判决执行的豁免须由派遣国政府另作明确表示")
    (prerequisites := ["放弃民事管辖豁免或者行政管辖豁免"])

@[legal_source] def art22p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", .ordinary 22, "3"⟩
  quotation := "私人服务人员不享有本条例规定的特权与豁免。"

/-- 第22条第3款：私人服务人员不享有本条例规定的特权与豁免。 -/
@[legal_model] def privateServantPrivileges (isPrivateServant : FactStatus) : FactStatus :=
  match isPrivateServant with
  | .established => .negated
  | .negated => .undetermined
  | .undetermined => .undetermined

@[legal_model] def art22p3Binding : LegalModel (FactStatus → FactStatus) :=
  art22p3.literalModel
    "私人服务人员不享有本条例规定的特权与豁免；非私人服务人员依其他条款另行核验。"
    "对应第22条第3款。"
    privateServantPrivileges
    (externalFacts := ["是否为私人服务人员"])

theorem privateServant_no_privileges :
    privateServantPrivileges .established = .negated := rfl

/-- 第22条三款国籍/永久居留限制与私人服务人员排除条款。 -/
@[legal_model, legal_non_action] inductive Art22RestrictionRule where
  | officerLimitedToOfficialActs
  | staffExcludedExceptTestimony
  | privateServantExcluded
  deriving DecidableEq, Repr

@[legal_model] def art22p1Scope : LegalModel (List Art22RestrictionRule) :=
  art22p1.literalModel "中国公民或在华永久居留外国人的领事官员仅就执行职务行为享有本条例特权与豁免。" "对应第22条第1款。" [.officerLimitedToOfficialActs]
@[legal_model] def art22p1Mapping : LegalModel.EnumerationMapping art22p1Scope :=
  art22p1Scope.mapSingle "领事官员如果是中国公民或者在中国永久居留的外国人，仅就其执行职务的行为，享有本条例规定的特权与豁免"
@[norm_projection] def art22p1Projection : LegalModel.EnumerationProjection art22p1Scope :=
  art22p1Mapping.statement .right "身为中国公民或者在中国永久居留的外国人的领事官员"
    (decode := art22p1Mapping.decodeExact
      "仅就其执行职务的行为享有本条例规定的特权与豁免"
      "领事官员如果是中国公民或者在中国永久居留的外国人，仅就其执行职务的行为，享有本条例规定的特权与豁免")
    (prerequisites := ["领事官员是中国公民或者在中国永久居留的外国人"])

@[legal_model] def art22p2Scope : LegalModel (List Art22RestrictionRule) :=
  art22p2.literalModel "中国公民或在华永久居留外国人的领馆行政技术人员或服务人员除执行职务事项作证例外外不享有本条例特权与豁免。" "对应第22条第2款。" [.staffExcludedExceptTestimony]
@[legal_model] def art22p2Mapping : LegalModel.EnumerationMapping art22p2Scope :=
  art22p2Scope.mapSingle "领馆行政技术人员或者领馆服务人员如果是中国公民或者在中国永久居留的外国人，除没有义务就其执行职务所涉及事项作证外，不享有本条例规定的特权与豁免"
@[norm_projection] def art22p2Projection : LegalModel.EnumerationProjection art22p2Scope :=
  art22p2Mapping.statement .exemption "身为中国公民或者在中国永久居留的外国人的领馆行政技术人员或者领馆服务人员"
    (decode := art22p2Mapping.decodeExact
      "不享有本条例规定的特权与豁免，但无义务就其执行职务所涉及事项作证"
      "领馆行政技术人员或者领馆服务人员如果是中国公民或者在中国永久居留的外国人，除没有义务就其执行职务所涉及事项作证外，不享有本条例规定的特权与豁免")
    (prerequisites := ["领馆行政技术人员或者领馆服务人员是中国公民或者在中国永久居留的外国人"])

@[legal_model] def art22p3Scope : LegalModel (List Art22RestrictionRule) :=
  ⟨art22p3Binding.reading, [.privateServantExcluded]⟩
@[legal_model] def art22p3Mapping : LegalModel.EnumerationMapping art22p3Scope :=
  art22p3Scope.mapSingle "私人服务人员不享有本条例规定的特权与豁免"
@[norm_projection] def art22p3Projection : LegalModel.EnumerationProjection art22p3Scope :=
  art22p3Mapping.statement .exemption "私人服务人员"
    (decode := art22p3Mapping.decodeWrapped "私人服务人员")

end CnLaw.Semantics.ConsularPrivileges
