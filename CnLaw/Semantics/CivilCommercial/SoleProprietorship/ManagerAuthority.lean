import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 个人独资企业委托、聘用管理中的权限限制与内部责任

《中华人民共和国个人独资企业法》1999-08-30 通过、2000-01-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_519614134f3c4afa9d7cd373b5491fdb.html

第19条第2至4款、第20条第6、7项和第38条。限投资人已委托或聘用他人管理企业事务。
管理人身份及其民事行为能力另查。一次核验同一管理关系下的行为，分别输入各项证据。
-/

namespace CnLaw.Semantics.SoleProprietorship.ManagerAuthority
open CnLaw CnLaw.Organization

/-- 核对管理合同的书面形式和两项明确性，不输出合同成立或效力判断。 -/
@[legal_model] def writing (signedWritten scopeClear authorityClear : FactStatus) :=
  signedWritten.and (scopeClear.and authorityClear)

@[legal_model] def writingRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_014", "1999-08-30", 19, "2"⟩,
      "投资人委托或者聘用他人管理个人独资企业事务，应当与受托人或者被聘用的人签订书面合同，明确委托的具体内容和授予的权利范围。"⟩
    methods := [.literal]
    conclusion := "须签订书面合同，明确委托的具体内容及授予的权利范围，三者分别核验。"
    scopeNote := "不判断欠缺书面形式时合同是否成立、有效，亦不确定对第三人的效力。"
    externalFacts := ["双方签订书面合同、具体内容明确、权利范围明确。"] }
  writing

theorem writing_iff (w s a : FactStatus) :
    writing w s a = .established ↔
      w = .established ∧ s = .established ∧ a = .established := by
  simp [writing, FactStatus.and_eq_established_iff]

theorem authority_unverified (w s : FactStatus) :
    writing w s .undetermined =
      if w = .negated ∨ s = .negated then .negated else .undetermined := by
  cases w <;> cases s <;> decide

/-- 核对投资人不得以该职权限制对抗第三人的路径。未命中不能反推出有权对抗。 -/
@[legal_model] def shield (restricted thirdParty goodFaith : FactStatus) :=
  restricted.and (thirdParty.and goodFaith)

@[legal_model] def shieldRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_014", "1999-08-30", 19, "4"⟩,
      "投资人对受托人或者被聘用的人员职权的限制，不得对抗善意第三人。"⟩
    methods := [.literal]
    conclusion := "已核实投资人设置相关职权限制、相对人属于第三人且为善意时，该限制不得对抗该第三人。"
    scopeNote := "仅核本款不得对抗事由，不判断交易是否有效或相对人是否另受保护。"
    externalFacts := ["相关职权限制、相对人第三人身份、善意。"] }
  shield

theorem shield_iff (r t g : FactStatus) :
    shield r t g = .established ↔
      r = .established ∧ t = .established ∧ g = .established := by
  simp [shield, FactStatus.and_eq_established_iff]

theorem good_faith_pending (r t : FactStatus) :
    shield r t .undetermined = .undetermined ↔ r ≠ .negated ∧ t ≠ .negated := by
  cases r <;> cases t <;> decide

/-- 分别核对从事竞争业务、同本企业订立合同或交易。每一项均核对针对该行为的同意。 -/
@[legal_model] def conflicts (competes agreedCompetition deals agreedDeal : FactStatus) :=
  (competes.and agreedCompetition.not, deals.and agreedDeal.not)

@[legal_model] def conflictsRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_014", "1999-08-30", 20, "1.6"⟩,
      "（六）未经投资人同意，从事与本企业相竞争的业务；"⟩
    methods := [.literal, .systematic]
    supporting := [⟨⟨⟨.registered "cn_03_014", "1999-08-30", 20, "1.7"⟩,
      "（七）未经投资人同意，同本企业订立合同或者进行交易；"⟩,
      .relatedProvision, "同本企业订约或者交易须另核相应同意。"⟩]
    conclusion := "两项禁止各以实施该行为且欠缺相应同意为前提。投资人可以对两项分别作出不同决定。"
    scopeNote := "只查第六、七项，不判断特定交易效力或其他违法责任。"
    externalFacts := ["管理人从事竞争业务、与本企业订约或交易、投资人同意的具体范围。"] }
  conflicts

theorem conflict_iff (c u t v : FactStatus) :
    ((conflicts c u t v).1 = .established ↔ c = .established ∧ u = .negated) ∧
    ((conflicts c u t v).2 = .established ↔ t = .established ∧ v = .negated) := by
  have spec (x y : FactStatus) :
      x.and y.not = .established ↔ x = .established ∧ y = .negated := by
    cases x <;> cases y <;> decide
  exact ⟨spec c u, spec t v⟩

theorem permissions_independent (u v : FactStatus) :
    conflicts .established u .established v = (u.not, v.not) := by
  cases u <;> cases v <;> rfl

theorem unresolved_consent (c t : FactStatus) :
    conflicts c .undetermined t .undetermined =
      (if c = .negated then .negated else .undetermined,
       if t = .negated then .negated else .undetermined) := by
  cases c <;> cases t <;> decide

theorem opposite_outcomes :
    conflicts .established .established .established .negated = (.negated, .established) ∧
    conflicts .established .negated .established .established = (.established, .negated) := by
  decide

/-- breach 是管理时违反双方合同的认定，非书面瑕疵或违反任一禁令的同义词。
investorHarm 是投资人遭受损害，causal 核对该违约与该损害之间的因果关系。 -/
@[legal_model] def damages (breach investorHarm causal : FactStatus) :=
  breach.and (investorHarm.and causal)

@[legal_model] def damagesRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_014", "1999-08-30", 38, "1"⟩,
      "投资人委托或者聘用的人员管理个人独资企业事务时违反双方订立的合同，给投资人造成损害的，承担民事赔偿责任。"⟩
    methods := [.literal, .systematic]
    supporting := [⟨⟨⟨.registered "cn_03_014", "1999-08-30", 19, "3"⟩,
      "受托人或者被聘用的人员应当履行诚信、勤勉义务，按照与投资人签订的合同负责个人独资企业的事务管理。"⟩,
      .relatedProvision, "合同管理义务与诚信、勤勉义务并列，不将后两者自动等同于违反合同。"⟩]
    conclusion := "本条赔偿须核对管理行为违约、投资人损害及因果。对外不得对抗不免除对内责任。"
    scopeNote := "限第38条所列依据。第40条就第20条违法行为的处理另核，不推断赔偿数额或重复受偿。"
    externalFacts := ["管理时违反双方合同、投资人损害、该违约与损害间的因果关系。"] }
  damages

theorem damages_iff (b h c : FactStatus) :
    damages b h c = .established ↔
      b = .established ∧ h = .established ∧ c = .established := by
  simp [damages, FactStatus.and_eq_established_iff]

theorem causation_unresolved (b h : FactStatus) :
    damages b h .undetermined = .undetermined ↔ b ≠ .negated ∧ h ≠ .negated := by
  cases b <;> cases h <;> decide

theorem no_damage (b c : FactStatus) :
    damages b .negated c = .negated := by
  cases b <;> rfl

/-- 超越合同授权已构成违约且造成投资人损害时，善意第三人仍可受保护。 -/
theorem dual_effect (g h c : FactStatus) :
    (shield .established .established g, damages .established h c) =
      (g, h.and c) := by
  cases g <;> cases h <;> cases c <;> rfl

theorem external_and_internal :
    shield .established .established .established = .established ∧
    damages .established .established .established = .established ∧
    damages .established .established .undetermined = .undetermined ∧
    damages .established .established .negated = .negated := by decide

theorem violation_alone_insufficient (c u cause : FactStatus) :
    (conflicts c u .established .negated).2 = .established ∧
    damages .established .negated cause = .negated := by
  exact ⟨rfl, rfl⟩

/-! ## NormVerify 逐条核验投影（第 19、20、38 条） -/

/-- 第19条四款管理事务权限、书面合同、诚信勤勉义务与职权限制不得对抗善意第三人。 -/
@[legal_model, legal_non_action] inductive Art19ManagementRule where
  | selfOrDelegatedManagement
  | writtenContractDuty
  | goodFaithDiligenceDuty
  | restrictionNotAgainstGoodFaithThirdParty
  deriving DecidableEq, Repr

@[legal_model] def art19p1Scope : LegalModel (List Art19ManagementRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 19 "1"
    "个人独资企业投资人可以自行管理企业事务，也可以委托或者聘用其他具有民事行为能力的人负责企业的事务管理。").literalModel
    "投资人可自行管理或委托聘用具有民事行为能力人管理企业事务。"
    "对应第19条第1款。"
    [.selfOrDelegatedManagement]

@[legal_model] def art19p1Mapping : LegalModel.EnumerationMapping art19p1Scope :=
  art19p1Scope.mapSingleExplicit "个人独资企业投资人可以自行管理企业事务，也可以委托或者聘用其他具有民事行为能力的人负责企业的事务管理" [.selfOrDelegatedManagement]

@[norm_projection] def art19p1Projection : LegalModel.EnumerationProjection art19p1Scope :=
  art19p1Mapping.statement .permission "个人独资企业投资人"
    (decode := art19p1Mapping.decodeWrapped "个人独资企业投资人")

@[legal_model] def art19p2Scope : LegalModel (List Art19ManagementRule) :=
  writingRule.withExpected [.writtenContractDuty]

@[legal_model] def art19p2Mapping : LegalModel.EnumerationMapping art19p2Scope :=
  art19p2Scope.mapSingleExplicit "投资人委托或者聘用他人管理个人独资企业事务，应当与受托人或者被聘用的人签订书面合同，明确委托的具体内容和授予的权利范围" [.writtenContractDuty]

@[norm_projection] def art19p2Projection : LegalModel.EnumerationProjection art19p2Scope :=
  art19p2Mapping.statement .duty "投资人"
    (decode := art19p2Mapping.decodeWrapped "投资人委托或者聘用他人管理个人独资企业事务，应当")
    (prerequisites := ["委托或者聘用他人管理个人独资企业事务"])

@[legal_model] def art19p3Scope : LegalModel (List Art19ManagementRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 19 "3"
    "受托人或者被聘用的人员应当履行诚信、勤勉义务，按照与投资人签订的合同负责个人独资企业的事务管理。").literalModel
    "受托人或被聘用人员应当履行诚信、勤勉义务并按合同管理企业事务。"
    "对应第19条第3款。"
    [.goodFaithDiligenceDuty]

@[legal_model] def art19p3Mapping : LegalModel.EnumerationMapping art19p3Scope :=
  art19p3Scope.mapSingleExplicit "受托人或者被聘用的人员应当履行诚信、勤勉义务，按照与投资人签订的合同负责个人独资企业的事务管理" [.goodFaithDiligenceDuty]

@[norm_projection] def art19p3Projection : LegalModel.EnumerationProjection art19p3Scope :=
  art19p3Mapping.statement .duty "受托人或者被聘用的人员"
    (decode := art19p3Mapping.decodeWrapped "受托人或者被聘用的人员应当")

@[legal_model] def art19p4Scope : LegalModel (List Art19ManagementRule) :=
  shieldRule.withExpected [.restrictionNotAgainstGoodFaithThirdParty]

@[legal_model] def art19p4Mapping : LegalModel.EnumerationMapping art19p4Scope :=
  art19p4Scope.mapSingleExplicit "投资人对受托人或者被聘用的人员职权的限制，不得对抗善意第三人" [.restrictionNotAgainstGoodFaithThirdParty]

@[norm_projection] def art19p4Projection : LegalModel.EnumerationProjection art19p4Scope :=
  art19p4Mapping.statement .prohibition "投资人"
    (decode := art19p4Mapping.decodeExact
      "对受托人或者被聘用的人员职权的限制不得对抗善意第三人"
      "投资人对受托人或者被聘用的人员职权的限制，不得对抗善意第三人")

/-- 第20条统领句与十项受托/聘用管理人员禁止行为。 -/
@[legal_model, legal_non_action] inductive Art20ProhibitedConduct where
  | introProhibitionLead
  | bribery
  | embezzlement
  | misappropriationOfFunds
  | unauthorizedAccount
  | unauthorizedGuarantee
  | competingBusiness
  | selfDealing
  | unauthorizedIpTransfer
  | tradeSecretDisclosure
  | otherProhibitedByLaw
  deriving DecidableEq, Repr

@[legal_model] def art20IntroScope : LegalModel (List Art20ProhibitedConduct) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 20 "1" "投资人委托或者聘用的管理个人独资企业事务的人员不得有下列行为：").literalModel
    "第20条十项禁止行为的共同主体与禁止行为类别统领句。"
    "对应第20条第1款统领句。"
    [.introProhibitionLead]

@[legal_model] def art20IntroMapping : LegalModel.EnumerationMapping art20IntroScope :=
  art20IntroScope.mapSingleExplicit "投资人委托或者聘用的管理个人独资企业事务的人员不得有下列行为" [.introProhibitionLead]

@[norm_projection] def art20IntroProjection : LegalModel.EnumerationProjection art20IntroScope :=
  art20IntroMapping.intro .prohibition "投资人委托或者聘用的管理个人独资企业事务的人员" "不得有下列行为："
    (decode := art20IntroMapping.decodeStripped (dropSuf := "："))

@[legal_model] def art20Item1Scope : LegalModel (List Art20ProhibitedConduct) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 20 "1.1" "（一）利用职务上的便利，索取或者收受贿赂；").literalModel "第20条第1项禁止索贿受贿。" "对应第20条第1项。" [.bribery]
@[legal_model] def art20Item1Mapping : LegalModel.EnumerationMapping art20Item1Scope :=
  art20Item1Scope.mapSingleExplicit "利用职务上的便利，索取或者收受贿赂" [.bribery]
@[norm_projection] def art20Item1Projection : LegalModel.EnumerationProjection art20Item1Scope :=
  art20Item1Mapping.statement .prohibition "投资人委托或者聘用的管理个人独资企业事务的人员"
    (decode := art20Item1Mapping.decodeExact "不得利用职务上的便利索取或者收受贿赂" "利用职务上的便利，索取或者收受贿赂")

@[legal_model] def art20Item2Scope : LegalModel (List Art20ProhibitedConduct) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 20 "1.2" "（二）利用职务或者工作上的便利侵占企业财产；").literalModel "第20条第2项禁止侵占企业财产。" "对应第20条第2项。" [.embezzlement]
@[legal_model] def art20Item2Mapping : LegalModel.EnumerationMapping art20Item2Scope :=
  art20Item2Scope.mapSingleExplicit "利用职务或者工作上的便利侵占企业财产" [.embezzlement]
@[norm_projection] def art20Item2Projection : LegalModel.EnumerationProjection art20Item2Scope :=
  art20Item2Mapping.statement .prohibition "投资人委托或者聘用的管理个人独资企业事务的人员"
    (decode := art20Item2Mapping.decodeStripped (dropPre := "不得"))

@[legal_model] def art20Item3Scope : LegalModel (List Art20ProhibitedConduct) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 20 "1.3" "（三）挪用企业的资金归个人使用或者借贷给他人；").literalModel "第20条第3项禁止挪用企业资金。" "对应第20条第3项。" [.misappropriationOfFunds]
@[legal_model] def art20Item3Mapping : LegalModel.EnumerationMapping art20Item3Scope :=
  art20Item3Scope.mapSingleExplicit "挪用企业的资金归个人使用或者借贷给他人" [.misappropriationOfFunds]
@[norm_projection] def art20Item3Projection : LegalModel.EnumerationProjection art20Item3Scope :=
  art20Item3Mapping.statement .prohibition "投资人委托或者聘用的管理个人独资企业事务的人员"
    (decode := art20Item3Mapping.decodeStripped (dropPre := "不得"))

@[legal_model] def art20Item4Scope : LegalModel (List Art20ProhibitedConduct) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 20 "1.4" "（四）擅自将企业资金以个人名义或者以他人名义开立帐户储存；").literalModel "第20条第4项禁止擅自以个人或他人名义开户存企业资金。" "对应第20条第4项。" [.unauthorizedAccount]
@[legal_model] def art20Item4Mapping : LegalModel.EnumerationMapping art20Item4Scope :=
  art20Item4Scope.mapSingleExplicit "擅自将企业资金以个人名义或者以他人名义开立帐户储存" [.unauthorizedAccount]
@[norm_projection] def art20Item4Projection : LegalModel.EnumerationProjection art20Item4Scope :=
  art20Item4Mapping.statement .prohibition "投资人委托或者聘用的管理个人独资企业事务的人员"
    (decode := art20Item4Mapping.decodeStripped (dropPre := "不得"))

@[legal_model] def art20Item5Scope : LegalModel (List Art20ProhibitedConduct) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 20 "1.5" "（五）擅自以企业财产提供担保；").literalModel "第20条第5项禁止擅自以企业财产提供担保。" "对应第20条第5项。" [.unauthorizedGuarantee]
@[legal_model] def art20Item5Mapping : LegalModel.EnumerationMapping art20Item5Scope :=
  art20Item5Scope.mapSingleExplicit "擅自以企业财产提供担保" [.unauthorizedGuarantee]
@[norm_projection] def art20Item5Projection : LegalModel.EnumerationProjection art20Item5Scope :=
  art20Item5Mapping.statement .prohibition "投资人委托或者聘用的管理个人独资企业事务的人员"
    (decode := art20Item5Mapping.decodeStripped (dropPre := "不得"))

@[legal_model] def art20Item6Scope : LegalModel (List Art20ProhibitedConduct) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 20 "1.6" "（六）未经投资人同意，从事与本企业相竞争的业务；").literalModel "第20条第6项禁止未经投资人同意从事竞争业务。" "对应第20条第6项。" [.competingBusiness]
@[legal_model] def art20Item6Mapping : LegalModel.EnumerationMapping art20Item6Scope :=
  art20Item6Scope.mapSingleExplicit "未经投资人同意，从事与本企业相竞争的业务" [.competingBusiness]
@[norm_projection] def art20Item6Projection : LegalModel.EnumerationProjection art20Item6Scope :=
  art20Item6Mapping.statement .prohibition "投资人委托或者聘用的管理个人独资企业事务的人员"
    (decode := art20Item6Mapping.decodeStripped (dropPre := "不得") (rePre := "未经投资人同意，"))
    (prerequisites := ["未经投资人同意"])

@[legal_model] def art20Item7Scope : LegalModel (List Art20ProhibitedConduct) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 20 "1.7" "（七）未经投资人同意，同本企业订立合同或者进行交易；").literalModel "第20条第7项禁止未经投资人同意同本企业订约或交易。" "对应第20条第7项。" [.selfDealing]
@[legal_model] def art20Item7Mapping : LegalModel.EnumerationMapping art20Item7Scope :=
  art20Item7Scope.mapSingleExplicit "未经投资人同意，同本企业订立合同或者进行交易" [.selfDealing]
@[norm_projection] def art20Item7Projection : LegalModel.EnumerationProjection art20Item7Scope :=
  art20Item7Mapping.statement .prohibition "投资人委托或者聘用的管理个人独资企业事务的人员"
    (decode := art20Item7Mapping.decodeStripped (dropPre := "不得") (rePre := "未经投资人同意，"))
    (prerequisites := ["未经投资人同意"])

@[legal_model] def art20Item8Scope : LegalModel (List Art20ProhibitedConduct) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 20 "1.8" "（八）未经投资人同意，擅自将企业商标或者其他知识产权转让给他人使用；").literalModel "第20条第8项禁止未经投资人同意擅自转让商标或其他知识产权。" "对应第20条第8项。" [.unauthorizedIpTransfer]
@[legal_model] def art20Item8Mapping : LegalModel.EnumerationMapping art20Item8Scope :=
  art20Item8Scope.mapSingleExplicit "未经投资人同意，擅自将企业商标或者其他知识产权转让给他人使用" [.unauthorizedIpTransfer]
@[norm_projection] def art20Item8Projection : LegalModel.EnumerationProjection art20Item8Scope :=
  art20Item8Mapping.statement .prohibition "投资人委托或者聘用的管理个人独资企业事务的人员"
    (decode := art20Item8Mapping.decodeStripped (dropPre := "不得") (rePre := "未经投资人同意，"))
    (prerequisites := ["未经投资人同意"])

@[legal_model] def art20Item9Scope : LegalModel (List Art20ProhibitedConduct) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 20 "1.9" "（九）泄露本企业的商业秘密；").literalModel "第20条第9项禁止泄露商业秘密。" "对应第20条第9项。" [.tradeSecretDisclosure]
@[legal_model] def art20Item9Mapping : LegalModel.EnumerationMapping art20Item9Scope :=
  art20Item9Scope.mapSingleExplicit "泄露本企业的商业秘密" [.tradeSecretDisclosure]
@[norm_projection] def art20Item9Projection : LegalModel.EnumerationProjection art20Item9Scope :=
  art20Item9Mapping.statement .prohibition "投资人委托或者聘用的管理个人独资企业事务的人员"
    (decode := art20Item9Mapping.decodeStripped (dropPre := "不得"))

@[legal_model] def art20Item10Scope : LegalModel (List Art20ProhibitedConduct) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 20 "1.10" "（十）法律、行政法规禁止的其他行为。").literalModel "第20条第10项法律行政法规禁止的其他行为兜底。" "对应第20条第10项。" [.otherProhibitedByLaw]
@[legal_model] def art20Item10Mapping : LegalModel.EnumerationMapping art20Item10Scope :=
  art20Item10Scope.mapSingleExplicit "法律、行政法规禁止的其他行为" [.otherProhibitedByLaw]
@[norm_projection] def art20Item10Projection : LegalModel.EnumerationProjection art20Item10Scope :=
  art20Item10Mapping.statement .prohibition "投资人委托或者聘用的管理个人独资企业事务的人员"
    (decode := art20Item10Mapping.decodeStripped (dropPre := "不得有"))

/-- 第38条管理事务违约损害赔偿责任。 -/
@[legal_model, legal_non_action] inductive Art38DamagesLiability where
  | civilCompensationLiability
  deriving DecidableEq, Repr

@[legal_model] def art38Scope : LegalModel (List Art38DamagesLiability) :=
  damagesRule.withExpected [.civilCompensationLiability]

@[legal_model] def art38Mapping : LegalModel.EnumerationMapping art38Scope :=
  art38Scope.mapSingle "投资人委托或者聘用的人员管理个人独资企业事务时违反双方订立的合同，给投资人造成损害的，承担民事赔偿责任"

@[norm_projection] def art38Projection : LegalModel.EnumerationProjection art38Scope :=
  art38Mapping.statement .penalty "投资人委托或者聘用的人员"
    (decode := art38Mapping.decodeWrapped "投资人委托或者聘用的人员管理个人独资企业事务时违反双方订立的合同，给投资人造成损害的，")
    (prerequisites := ["管理个人独资企业事务时违反双方订立的合同", "给投资人造成损害"])

end CnLaw.Semantics.SoleProprietorship.ManagerAuthority
