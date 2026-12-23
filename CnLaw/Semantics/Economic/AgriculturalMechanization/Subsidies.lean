import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国农业机械化促进法》购机、燃油补贴与资金责任

2004-11-01 起施行，按 2018-10-26 修正并施行的文本建模。
第27条、第28条第2款分别核对资金用途和对象，第34条另查同一笔资金的违法事实。
原文见 https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_9871703936d2418bb4a931fd52d463b6.html
-/

namespace CnLaw.Semantics.Economic.AgriculturalMechanization.Subsidies
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的通用引理，不另设法律判断"]
private theorem either_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第27条：在拟议的购机项目中分别核对发放和贴息两条路径。 -/

@[legal_source] def purchaseText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_036", "2018-10-26", 27, "1"⟩
  quotation := "中央财政、省级财政应当分别安排专项资金，对农民和农业生产经营组织购买国家支持推广的先进适用的农业机械给予补贴。补贴资金的使用应当遵循公开、公正、及时、有效的原则，可以向农民和农业生产经营组织发放，也可以采用贴息方式支持金融机构向农民和农业生产经营组织购买先进适用的农业机械提供贷款。具体办法由国务院规定。"

/-- 第一项为向购买者发放，第二项为贴息支持金融机构为该购买提供贷款。 -/
@[legal_model] def purchaseRoutes (farmer organization supportedMachine institutionLoan : FactStatus) :
    FactStatus × FactStatus :=
  let scope := (farmer.or organization).and supportedMachine
  (scope, scope.and institutionLoan)

@[legal_model] def purchaseBinding := LegalModel.mk
  { source := purchaseText
    methods := [.literal, .systematic]
    conclusion := "首句界定购机补贴范围，次句的两种资金使用方式均针对该范围。仅贴息路径另查金融机构为该购买提供贷款。"
    scopeNote := "只核对对象、机具和渠道，不判定财政安排、发放程序、个案给付请求权或两种方式能否叠加。"
    assumptions := ["两项逐项检验，未核实的事实保留未定。"]
    externalFacts := ["购买者是否为农民、农业生产经营组织，所购机具是否属国家支持推广的先进适用农业机械，以及金融机构贷款用途。"] }
  purchaseRoutes

theorem purchase_routes_iff (f o m l : FactStatus) :
    ((purchaseRoutes f o m l).1 = .established ↔
      (f = .established ∨ o = .established) ∧ m = .established) ∧
    ((purchaseRoutes f o m l).2 = .established ↔
      ((f = .established ∨ o = .established) ∧ m = .established) ∧ l = .established) := by
  simp [purchaseRoutes, FactStatus.and_eq_established_iff, either_established]

theorem loan_only_affects_interest (l : FactStatus) :
    purchaseRoutes .established .negated .established l = (.established, l) := by
  cases l <;> decide

/-! ## 第28条第2款：燃油用途与直接作业身份。 -/

@[legal_source] def fuelText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_036", "2018-10-26", 28, "2"⟩
  quotation := "国家根据农业和农村经济发展的需要，对农业机械的农业生产作业用燃油安排财政补贴。燃油补贴应当向直接从事农业机械作业的农民和农业生产经营组织发放。具体办法由国务院规定。"

@[legal_model] def fuelRecipient (farmer organization directOperator productionFuel : FactStatus) :
    FactStatus :=
  ((farmer.or organization).and directOperator).and productionFuel

@[legal_model] def fuelBinding := LegalModel.mk
  { source := fuelText
    methods := [.literal]
    conclusion := "农业机械的农业生产作业用燃油补贴，向直接从事农业机械作业的农民或农业生产经营组织发放。"
    scopeNote := "限已安排的燃油补贴，不判断财政需要或第1款税收优惠。"
    externalFacts := ["申请人身份、是否直接从事农业机械作业、燃油实际用途。"] }
  fuelRecipient

theorem fuel_recipient_iff (f o d u : FactStatus) :
    fuelRecipient f o d u = .established ↔
      ((f = .established ∨ o = .established) ∧ d = .established) ∧ u = .established := by
  simp [fuelRecipient, FactStatus.and_eq_established_iff, either_established]

/-- 即使购机两条路径均符合，组织仍须单独核实直接作业事实。 -/
theorem purchase_does_not_settle_fuel (d : FactStatus) :
    purchaseRoutes .negated .established .established .established = (.established, .established) ∧
    fuelRecipient .negated .established d .established = d := by
  cases d <;> decide

/-! ## 第34条：同一笔资金既截留又挪用时只取一次核定额。 -/

@[legal_source] def liabilityText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_036", "2018-10-26", 34, "1"⟩
  quotation := "违反本法第二十七条、第二十八条规定，截留、挪用有关补贴资金的，由上级主管机关责令限期归还被截留、挪用的资金，没收非法所得，并由上级主管机关、监察机关或者所在单位对直接负责的主管人员和其他直接责任人员给予行政处分；构成犯罪的，依法追究刑事责任。"

/-- 前两项分别核实该笔购机或燃油补贴违反其对应条款，后两项均针对该笔资金。 -/
@[legal_model] def misuse (purchaseViolation fuelViolation withheld diverted : FactStatus) :
    FactStatus :=
  (purchaseViolation.or fuelViolation).and (withheld.or diverted)

/-- 限期归还本金、没收非法所得（分）。未确认触发时不输出金额，另查 misuse 区分否定和未定。 -/
@[legal_model] def recovery (trigger : FactStatus) (principal gains : Nat) : Option (Nat × Nat) :=
  if trigger = .established then some (principal, gains) else none

/-- 对具体人员的行政处分与刑事责任转致，分别判断。 -/
@[legal_model] def personal (trigger responsibleHead otherDirect crime : FactStatus) :
    FactStatus × FactStatus :=
  (trigger.and (responsibleHead.or otherDirect), trigger.and crime)

@[legal_model] def liabilityBinding := LegalModel.mk
  { source := liabilityText
    methods := [.literal, .systematic]
    supporting := [⟨purchaseText, .relatedProvision, "购机补贴资金范围。"⟩,
                   ⟨fuelText, .relatedProvision, "燃油补贴资金范围，排除单纯税收优惠。"⟩]
    conclusion := "违反相应补贴规定并有截留或挪用即触发。上级主管机关责令限期归还，非法所得另行没收。上级主管机关、监察机关或者所在单位处分两类直接责任人员，构成犯罪另依法追责。"
    scopeNote := "不从补贴条件不符推定截留、挪用，不设金额门槛、归还天数或罪名。"
    assumptions := ["按同一笔资金判断，trigger 取 misuse 结果。本金和所得分别输入已核定的非负整数分，零额保留，不把未知金额填零。"]
    externalFacts := ["相应条款违反事实、截留、挪用、去重后的涉款额、非法所得、人员直接责任及是否构成犯罪。"] }
  (misuse, recovery, personal)

theorem misuse_iff (p f w d : FactStatus) :
    misuse p f w d = .established ↔
      (p = .established ∨ f = .established) ∧ (w = .established ∨ d = .established) := by
  simp [misuse, FactStatus.and_eq_established_iff, either_established]

theorem violation_without_act (p f : FactStatus) :
    misuse p f .negated .negated = .negated := by
  cases p <;> cases f <;> decide

theorem recovery_iff (p f w d : FactStatus) (a g x y : Nat) :
    recovery (misuse p f w d) a g = some (x, y) ↔
      ((p = .established ∨ f = .established) ∧ (w = .established ∨ d = .established)) ∧
      a = x ∧ g = y := by
  simp [recovery, misuse_iff, and_assoc]

theorem zero_gains_preserves_principal (a : Nat) :
    recovery (misuse .established .negated .negated .established) a 0 = some (a, 0) := by
  rfl

theorem recovery_none_iff (t : FactStatus) (a g : Nat) :
    recovery t a g = none ↔ t = .negated ∨ t = .undetermined := by
  cases t <;> simp [recovery]

theorem personal_iff (t h r c : FactStatus) :
    ((personal t h r c).1 = .established ↔
      t = .established ∧ (h = .established ∨ r = .established)) ∧
    ((personal t h r c).2 = .established ↔ t = .established ∧ c = .established) := by
  simp [personal, FactStatus.and_eq_established_iff, either_established]

/-- 合成边界：同一分资金涉及两种行为、无所得，与未截留、挪用待查的对照。 -/
theorem one_fen_boundary :
    recovery (misuse .negated .established .established .established) 1 0 = some (1, 0) ∧
    misuse .negated .established .negated .undetermined = .undetermined ∧
    recovery (misuse .negated .established .negated .undetermined) 1 0 = none ∧
    personal .established .negated .established .undetermined = (.established, .undetermined) := by
  decide


/-! ## 补齐第28条第1款实体规则及第27、28、34条 NormVerify 逐条对照投影 -/

/-- 第28条第1款：从事农业机械生产作业服务的收入按照国家规定给予税收优惠。 -/
@[legal_model] def serviceTaxPreference : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 28 "1"
        "从事农业机械生产作业服务的收入，按照国家规定给予税收优惠。"
     methods := [.literal]
     conclusion := "属于从事农业机械生产作业服务的收入且符合国家相关税收优惠规定时享有税收优惠。"
     scopeNote := "仅核第28条第1款适用前提，具体减免税种与幅度依国家税收规定另核。"
     externalFacts := ["该笔收入是否源于农业机械生产作业服务、是否符合国家规定的税收优惠条件。"] },
   fun productionServiceIncome meetsStateTaxRules => productionServiceIncome.and meetsStateTaxRules⟩

theorem serviceTaxPreference_iff (i r : FactStatus) :
    serviceTaxPreference.expected i r = .established ↔ i = .established ∧ r = .established :=
  FactStatus.and_eq_established_iff i r

/-- 农业机械化促进法第27、28、34条逐句规范条目分类。 -/
@[legal_model, legal_non_action] inductive SubsidyNormClause where
  | art27SpecialFundDuty
  | art27SubsidyUsageProcedure
  | art27StateCouncilMeasures
  | art28TaxPreferencePurpose
  | art28FuelSubsidyPurpose
  | art28FuelDirectRecipientDuty
  | art28StateCouncilMeasures
  | art34MisusePenalty
  deriving DecidableEq, Repr

@[legal_model] def art27FundClause : LegalModel (List SubsidyNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 27 "1"
      "中央财政、省级财政应当分别安排专项资金，对农民和农业生产经营组织购买国家支持推广的先进适用的农业机械给予补贴。")
    "第27条首句：中央与省级财政分别安排专项资金给予农机购置补贴。"
    "对照第27条首句，补贴范围实体判断见 purchaseBinding。"
    [.art27SpecialFundDuty]

@[legal_model] def art27FundMapping : LegalModel.EnumerationMapping art27FundClause :=
  art27FundClause.mapSingleExplicit
    "中央财政、省级财政应当分别安排专项资金，对农民和农业生产经营组织购买国家支持推广的先进适用的农业机械给予补贴"
    [.art27SpecialFundDuty]

@[norm_projection] def art27FundProjection : LegalModel.EnumerationProjection art27FundClause :=
  art27FundMapping.statement .duty "中央财政、省级财政"
    (decode := art27FundMapping.decodeWrapped "中央财政、省级财政应当")

@[legal_model] def art27UsageClause : LegalModel (List SubsidyNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 27 "1"
      "补贴资金的使用应当遵循公开、公正、及时、有效的原则，可以向农民和农业生产经营组织发放，也可以采用贴息方式支持金融机构向农民和农业生产经营组织购买先进适用的农业机械提供贷款。")
    "第27条次句：补贴资金使用遵循四原则并可采用直接发放或贷款贴息方式。"
    "对照第27条次句，两条渠道实体判断见 purchaseBinding。"
    [.art27SubsidyUsageProcedure]

@[legal_model] def art27UsageMapping : LegalModel.EnumerationMapping art27UsageClause :=
  art27UsageClause.mapSingleExplicit
    "补贴资金的使用应当遵循公开、公正、及时、有效的原则，可以向农民和农业生产经营组织发放，也可以采用贴息方式支持金融机构向农民和农业生产经营组织购买先进适用的农业机械提供贷款"
    [.art27SubsidyUsageProcedure]

@[norm_projection] def art27UsageProjection : LegalModel.EnumerationProjection art27UsageClause :=
  art27UsageMapping.statement .procedure "补贴资金的使用"
    (decode := art27UsageMapping.decodeWrapped "补贴资金的使用应当")

@[legal_model] def art27MeasuresClause : LegalModel (List SubsidyNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 27 "1"
      "具体办法由国务院规定。")
    "第27条末句：购机补贴具体办法由国务院规定。"
    "对照第27条末句授权规定。"
    [.art27StateCouncilMeasures]

@[legal_model] def art27MeasuresMapping : LegalModel.EnumerationMapping art27MeasuresClause :=
  art27MeasuresClause.mapSingleExplicit "具体办法由国务院规定" [.art27StateCouncilMeasures]

@[norm_projection] def art27MeasuresProjection : LegalModel.EnumerationProjection art27MeasuresClause :=
  art27MeasuresMapping.statement .other "国务院"
    (decode := art27MeasuresMapping.decodeExact "规定具体办法" "具体办法由国务院规定")

@[legal_model] def art28p1Clause : LegalModel (List SubsidyNormClause) :=
  serviceTaxPreference.withExpected [.art28TaxPreferencePurpose]
    (conclusion := "第28条第1款：从事农业机械生产作业服务的收入按国家规定给予税收优惠。")
    (scopeNote := "对照第28条第1款全文，实体判断见 serviceTaxPreference。")

@[legal_model] def art28p1Mapping : LegalModel.EnumerationMapping art28p1Clause :=
  art28p1Clause.mapSingleExplicit "从事农业机械生产作业服务的收入，按照国家规定给予税收优惠" [.art28TaxPreferencePurpose]

@[norm_projection] def art28p1Projection : LegalModel.EnumerationProjection art28p1Clause :=
  art28p1Mapping.statement .purpose "国家"
    (decode := art28p1Mapping.decodeExact
      "对从事农业机械生产作业服务的收入给予税收优惠"
      "从事农业机械生产作业服务的收入，按照国家规定给予税收优惠")
    (prerequisites := ["按照国家规定"])

@[legal_model] def art28p2PurposeClause : LegalModel (List SubsidyNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 28 "2"
      "国家根据农业和农村经济发展的需要，对农业机械的农业生产作业用燃油安排财政补贴。")
    "第28条第2款首句：国家根据需要安排农业生产作业用燃油财政补贴。"
    "对照第28条第2款首句。"
    [.art28FuelSubsidyPurpose]

@[legal_model] def art28p2PurposeMapping : LegalModel.EnumerationMapping art28p2PurposeClause :=
  art28p2PurposeClause.mapSingleExplicit "国家根据农业和农村经济发展的需要，对农业机械的农业生产作业用燃油安排财政补贴" [.art28FuelSubsidyPurpose]

@[norm_projection] def art28p2PurposeProjection : LegalModel.EnumerationProjection art28p2PurposeClause :=
  art28p2PurposeMapping.statement .purpose "国家"
    (decode := art28p2PurposeMapping.decodeWrapped "国家根据农业和农村经济发展的需要，")
    (prerequisites := ["根据农业和农村经济发展的需要"])

@[legal_model] def art28p2DutyClause : LegalModel (List SubsidyNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 28 "2"
      "燃油补贴应当向直接从事农业机械作业的农民和农业生产经营组织发放。")
    "第28条第2款次句：燃油补贴向直接从事农机作业的农民和农业生产经营组织发放。"
    "对照第28条第2款次句，实体判断见 fuelBinding。"
    [.art28FuelDirectRecipientDuty]

@[legal_model] def art28p2DutyMapping : LegalModel.EnumerationMapping art28p2DutyClause :=
  art28p2DutyClause.mapSingleExplicit "燃油补贴应当向直接从事农业机械作业的农民和农业生产经营组织发放" [.art28FuelDirectRecipientDuty]

@[norm_projection] def art28p2DutyProjection : LegalModel.EnumerationProjection art28p2DutyClause :=
  art28p2DutyMapping.statement .duty "燃油补贴"
    (decode := art28p2DutyMapping.decodeWrapped "燃油补贴应当")

@[legal_model] def art28p2MeasuresClause : LegalModel (List SubsidyNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 28 "2"
      "具体办法由国务院规定。")
    "第28条第2款末句：燃油补贴具体办法由国务院规定。"
    "对照第28条第2款末句授权规定。"
    [.art28StateCouncilMeasures]

@[legal_model] def art28p2MeasuresMapping : LegalModel.EnumerationMapping art28p2MeasuresClause :=
  art28p2MeasuresClause.mapSingleExplicit "具体办法由国务院规定" [.art28StateCouncilMeasures]

@[norm_projection] def art28p2MeasuresProjection : LegalModel.EnumerationProjection art28p2MeasuresClause :=
  art28p2MeasuresMapping.statement .other "国务院"
    (decode := art28p2MeasuresMapping.decodeExact "规定具体办法" "具体办法由国务院规定")

@[legal_model] def art34Clause : LegalModel (List SubsidyNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 34 "1"
      "违反本法第二十七条、第二十八条规定，截留、挪用有关补贴资金的，由上级主管机关责令限期归还被截留、挪用的资金，没收非法所得，并由上级主管机关、监察机关或者所在单位对直接负责的主管人员和其他直接责任人员给予行政处分；构成犯罪的，依法追究刑事责任。")
    "第34条：截留、挪用补贴资金的责令归还、没收非法所得、给予行政处分及依法追究刑事责任。"
    "对照第34条全文，实体判断见 liabilityBinding。"
    [.art34MisusePenalty]

@[legal_model] def art34Mapping : LegalModel.EnumerationMapping art34Clause :=
  art34Clause.mapSingleExplicit
    "违反本法第二十七条、第二十八条规定，截留、挪用有关补贴资金的，由上级主管机关责令限期归还被截留、挪用的资金，没收非法所得，并由上级主管机关、监察机关或者所在单位对直接负责的主管人员和其他直接责任人员给予行政处分；构成犯罪的，依法追究刑事责任"
    [.art34MisusePenalty]

@[norm_projection] def art34Projection : LegalModel.EnumerationProjection art34Clause :=
  art34Mapping.statement .penalty "违反本法第二十七条、第二十八条规定，截留、挪用有关补贴资金的行为人"
    (decode := art34Mapping.decodeWrapped "违反本法第二十七条、第二十八条规定，截留、挪用有关补贴资金的，")
    (prerequisites := ["违反本法第二十七条、第二十八条规定，截留、挪用有关补贴资金"])

end CnLaw.Semantics.Economic.AgriculturalMechanization.Subsidies
