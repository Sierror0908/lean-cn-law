import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 《中华人民共和国政府采购法》（2014年8月31日修正）第三章至第四章 NormVerify 语义模型

本模块覆盖《中华人民共和国政府采购法》（`cn_05_032`，版别 `2014-08-31`）第三、四章共 16 个条文：
第 26、27、28、29、30、31、32、33、34、35、36、37、38、40、41、42 条。

所有类型均限定于政府采购法本法语境，逐款、逐项精确绑定官方成文原文与结构化规范对照投影。
-/

namespace CnLaw.Semantics.Economic.GovernmentProcurement.NormVerifyCh3To4

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-! ## 第三章 政府采购方式（第 26、27、28、29、30、31、32 条） -/

/-- 第三章政府采购方式规范条目类型（政府采购法 2014 版作用域）。 -/
@[legal_model, legal_non_action] inductive ProcurementMethodClause where
  | methodEnumIntro
  | methodOpenTender
  | methodInvitedTender
  | methodCompetitiveNegotiation
  | methodSingleSource
  | methodInquiry
  | methodOtherApproved
  | openTenderPrimaryDuty
  | openTenderThresholdLeadIn
  | openTenderCentralThresholdAuthority
  | openTenderLocalThresholdAuthority
  | nonOpenTenderApprovalProcedure
  | noSplittingAvoidanceProhibition
  | invitedTenderLeadIn
  | invitedTenderLimitedSuppliers
  | invitedTenderExcessiveCostRatio
  | negotiationLeadIn
  | negotiationNoResponsiveBid
  | negotiationComplexSpec
  | negotiationUrgentNeed
  | negotiationUnestimablePrice
  | singleSourceLeadIn
  | singleSourceSoleSupplier
  | singleSourceUnforeseenEmergency
  | singleSourceConsistencyAddon
  | inquiryMethodPerm
  deriving DecidableEq, Repr

/-! ### 第 26 条 -/

@[legal_model] def art26Para1 : LegalModel (List ProcurementMethodClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 26) "1"
    "政府采购采用以下方式：\n（一）公开招标；\n（二）邀请招标；\n（三）竞争性谈判；\n（四）单一来源采购；\n（五）询价；\n（六）国务院政府采购监督管理部门认定的其他采购方式。").literalModel
    "明列政府采购法定的六类采购方式及兜底认定主体。"
    "上游抽取快照将整款各分项拼接为单条无换行引文，本投影启用 `joinPrintedLines` 精确核对。"
    [.methodEnumIntro, .methodOpenTender, .methodInvitedTender,
     .methodCompetitiveNegotiation, .methodSingleSource, .methodInquiry, .methodOtherApproved]

@[legal_model] def art26Para1Map : EnumerationMapping art26Para1 :=
  art26Para1.mapAtoms [
    ("政府采购采用以下方式：", .methodEnumIntro),
    ("（一）公开招标；", .methodOpenTender),
    ("（二）邀请招标；", .methodInvitedTender),
    ("（三）竞争性谈判；", .methodCompetitiveNegotiation),
    ("（四）单一来源采购；", .methodSingleSource),
    ("（五）询价；", .methodInquiry),
    ("（六）国务院政府采购监督管理部门认定的其他采购方式。", .methodOtherApproved)]

theorem art26Para1Map_decode_pinned :
    art26Para1Map.decode "政府采购采用以下方式：" = some [.methodEnumIntro] ∧
    art26Para1Map.decode "（一）公开招标；" = some [.methodOpenTender] ∧
    art26Para1Map.decode "（二）邀请招标；" = some [.methodInvitedTender] ∧
    art26Para1Map.decode "（三）竞争性谈判；" = some [.methodCompetitiveNegotiation] ∧
    art26Para1Map.decode "（四）单一来源采购；" = some [.methodSingleSource] ∧
    art26Para1Map.decode "（五）询价；" = some [.methodInquiry] ∧
    art26Para1Map.decode "（六）国务院政府采购监督管理部门认定的其他采购方式。" = some [.methodOtherApproved] := by
  simp [art26Para1Map, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art26Para1Proj : EnumerationProjection art26Para1 :=
  art26Para1Map.statement .composition "政府采购"
    (decode := fun text => do
      guard (text == "采购方式包括公开招标、邀请招标、竞争性谈判、单一来源采购、询价及国务院政府采购监督管理部门认定的其他采购方式")
      let a ← art26Para1Map.decode "政府采购采用以下方式："
      let b ← art26Para1Map.decode "（一）公开招标；"
      let c ← art26Para1Map.decode "（二）邀请招标；"
      let d ← art26Para1Map.decode "（三）竞争性谈判；"
      let e ← art26Para1Map.decode "（四）单一来源采购；"
      let f ← art26Para1Map.decode "（五）询价；"
      let g ← art26Para1Map.decode "（六）国务院政府采购监督管理部门认定的其他采购方式。"
      return a ++ b ++ c ++ d ++ e ++ f ++ g)
    (joinPrintedLines := true)

@[legal_model] def art26Para2 : LegalModel (List ProcurementMethodClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 26) "2"
    "公开招标应作为政府采购的主要采购方式。").literalModel
    "确立公开招标作为政府采购主要采购方式的法定地位。"
    "具体数额标准与例外批准见第二十七条。"
    [.openTenderPrimaryDuty]

@[legal_model] def art26Para2Map : EnumerationMapping art26Para2 :=
  art26Para2.mapSingleExplicit "公开招标应作为政府采购的主要采购方式" [.openTenderPrimaryDuty]

@[norm_projection] def art26Para2Proj : EnumerationProjection art26Para2 :=
  art26Para2Map.statement .duty "政府采购当事人"
    (decode := art26Para2Map.decodeExact
      "将公开招标作为政府采购的主要采购方式"
      "公开招标应作为政府采购的主要采购方式")

/-! ### 第 27 条 -/

@[legal_model] def art27Para1LeadIn : LegalModel (List ProcurementMethodClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 27) "1"
    "采购人采购货物或者服务应当采用公开招标方式的，其具体数额标准，").literalModel
    "引出货物或者服务公开招标具体数额标准的分级制定规则。"
    "上游抽取快照将本段前导短语放入条件字段而未收入三条引句，本模型单独锚定该前导原文。"
    [.openTenderThresholdLeadIn]

@[legal_model] def art27Para1LeadInMap : EnumerationMapping art27Para1LeadIn :=
  art27Para1LeadIn.mapSingleExplicit "采购人采购货物或者服务应当采用公开招标方式的，其具体数额标准，" [.openTenderThresholdLeadIn]

@[legal_model] def art27Para1Central : LegalModel (List ProcurementMethodClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 27) "1"
    "属于中央预算的政府采购项目，由国务院规定；").literalModel
    "规定属于中央预算的货物或服务公开招标数额标准由国务院规定。"
    "仅对应第二十七条第一分句。"
    [.openTenderCentralThresholdAuthority]

@[legal_model] def art27Para1CentralMap : EnumerationMapping art27Para1Central :=
  art27Para1Central.mapSingleExplicit "属于中央预算的政府采购项目，由国务院规定" [.openTenderCentralThresholdAuthority]

@[norm_projection] def art27Para1CentralProj : EnumerationProjection art27Para1Central :=
  art27Para1CentralMap.statement .authority "国务院"
    (decode := art27Para1CentralMap.decodeExact
      "规定属于中央预算的政府采购项目采用公开招标方式的具体数额标准"
      "属于中央预算的政府采购项目，由国务院规定")
    (prerequisites := ["采购人采购货物或者服务应当采用公开招标方式", "属于中央预算的政府采购项目"])

@[legal_model] def art27Para1Local : LegalModel (List ProcurementMethodClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 27) "1"
    "属于地方预算的政府采购项目，由省、自治区、直辖市人民政府规定；").literalModel
    "规定属于地方预算的货物或服务公开招标数额标准由省、自治区、直辖市人民政府规定。"
    "仅对应第二十七条第二分句。"
    [.openTenderLocalThresholdAuthority]

@[legal_model] def art27Para1LocalMap : EnumerationMapping art27Para1Local :=
  art27Para1Local.mapSingleExplicit "属于地方预算的政府采购项目，由省、自治区、直辖市人民政府规定" [.openTenderLocalThresholdAuthority]

@[norm_projection] def art27Para1LocalProj : EnumerationProjection art27Para1Local :=
  art27Para1LocalMap.statement .authority "省、自治区、直辖市人民政府"
    (decode := art27Para1LocalMap.decodeExact
      "规定属于地方预算的政府采购项目采用公开招标方式的具体数额标准"
      "属于地方预算的政府采购项目，由省、自治区、直辖市人民政府规定")
    (prerequisites := ["采购人采购货物或者服务应当采用公开招标方式", "属于地方预算的政府采购项目"])

@[legal_model] def art27Para1Approval : LegalModel (List ProcurementMethodClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 27) "1"
    "因特殊情况需要采用公开招标以外的采购方式的，应当在采购活动开始前获得设区的市、自治州以上人民政府采购监督管理部门的批准。").literalModel
    "规定因特殊情况改采公开招标以外方式须在采购活动开始前获得设区的市、自治州以上采购监管部门批准。"
    "仅对应第二十七条第三分句，批准事实须另核。"
    [.nonOpenTenderApprovalProcedure]

@[legal_model] def art27Para1ApprovalMap : EnumerationMapping art27Para1Approval :=
  art27Para1Approval.mapSingleExplicit "因特殊情况需要采用公开招标以外的采购方式的，应当在采购活动开始前获得设区的市、自治州以上人民政府采购监督管理部门的批准"
  [.nonOpenTenderApprovalProcedure]

@[norm_projection] def art27Para1ApprovalProj : EnumerationProjection art27Para1Approval :=
  art27Para1ApprovalMap.statement .procedure "采购人"
    (prerequisites := ["因特殊情况需要采用公开招标以外的采购方式"])
    (proceduralTiming := some "采购活动开始前")

/-! ### 第 28 条 -/

@[legal_model] def art28Para1 : LegalModel (List ProcurementMethodClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 28) "1"
    "采购人不得将应当以公开招标方式采购的货物或者服务化整为零或者以其他任何方式规避公开招标采购。").literalModel
    "禁止采购人将应当公开招标的货物或服务化整为零或者以其他任何方式规避公开招标。"
    "是否构成化整为零或规避须结合具体预算与拆分事实另核。"
    [.noSplittingAvoidanceProhibition]

@[legal_model] def art28Para1Map : EnumerationMapping art28Para1 :=
  art28Para1.mapSingleExplicit "采购人不得将应当以公开招标方式采购的货物或者服务化整为零或者以其他任何方式规避公开招标采购" [.noSplittingAvoidanceProhibition]

@[norm_projection] def art28Para1Proj : EnumerationProjection art28Para1 :=
  art28Para1Map.statement .prohibition "采购人"
    (decode := art28Para1Map.decodeWrapped "采购人不得" "")

/-! ### 第 29 条 -/

@[legal_model] def art29Para1 : LegalModel (List ProcurementMethodClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 29) "1"
    "符合下列情形之一的货物或者服务，可以依照本法采用邀请招标方式采购：\n（一）具有特殊性，只能从有限范围的供应商处采购的；\n（二）采用公开招标方式的费用占政府采购项目总价值的比例过大的。").literalModel
    "列明货物或者服务可以依法采用邀请招标方式采购的两项法定情形。"
    "上游抽取快照将整款各分项拼接为单条无换行引文，本投影启用 `joinPrintedLines` 精确核对。"
    [.invitedTenderLeadIn, .invitedTenderLimitedSuppliers, .invitedTenderExcessiveCostRatio]

@[legal_model] def art29Para1Map : EnumerationMapping art29Para1 :=
  art29Para1.mapAtoms [
    ("符合下列情形之一的货物或者服务，可以依照本法采用邀请招标方式采购：", .invitedTenderLeadIn),
    ("（一）具有特殊性，只能从有限范围的供应商处采购的；", .invitedTenderLimitedSuppliers),
    ("（二）采用公开招标方式的费用占政府采购项目总价值的比例过大的。", .invitedTenderExcessiveCostRatio)]

theorem art29Para1Map_decode_pinned :
    art29Para1Map.decode "符合下列情形之一的货物或者服务，可以依照本法采用邀请招标方式采购：" = some [.invitedTenderLeadIn] ∧
    art29Para1Map.decode "（一）具有特殊性，只能从有限范围的供应商处采购的；" = some [.invitedTenderLimitedSuppliers] ∧
    art29Para1Map.decode "（二）采用公开招标方式的费用占政府采购项目总价值的比例过大的。" = some [.invitedTenderExcessiveCostRatio] := by
  simp [art29Para1Map, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art29Para1Proj : EnumerationProjection art29Para1 :=
  art29Para1Map.statement .permission "采购人"
    (decode := fun text => do
      guard (text == "采用邀请招标方式采购")
      let a ← art29Para1Map.decode "符合下列情形之一的货物或者服务，可以依照本法采用邀请招标方式采购："
      let b ← art29Para1Map.decode "（一）具有特殊性，只能从有限范围的供应商处采购的；"
      let c ← art29Para1Map.decode "（二）采用公开招标方式的费用占政府采购项目总价值的比例过大的。"
      return a ++ b ++ c)
    (prerequisites := [
      "具有特殊性，只能从有限范围的供应商处采购的",
      "采用公开招标方式的费用占政府采购项目总价值的比例过大的"])
    (joinPrintedLines := true)

/-! ### 第 30 条 -/

@[legal_model] def art30Para1 : LegalModel (List ProcurementMethodClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 30) "1"
    "符合下列情形之一的货物或者服务，可以依照本法采用竞争性谈判方式采购：\n（一）招标后没有供应商投标或者没有合格标的或者重新招标未能成立的；\n（二）技术复杂或者性质特殊，不能确定详细规格或者具体要求的；\n（三）采用招标所需时间不能满足用户紧急需要的；\n（四）不能事先计算出价格总额的。").literalModel
    "列明货物或者服务可以依法采用竞争性谈判方式采购的四项法定情形。"
    "上游抽取快照将整款各分项拼接为单条无换行引文，本投影启用 `joinPrintedLines` 精确核对。"
    [.negotiationLeadIn, .negotiationNoResponsiveBid, .negotiationComplexSpec,
     .negotiationUrgentNeed, .negotiationUnestimablePrice]

@[legal_model] def art30Para1Map : EnumerationMapping art30Para1 :=
  art30Para1.mapAtoms [
    ("符合下列情形之一的货物或者服务，可以依照本法采用竞争性谈判方式采购：", .negotiationLeadIn),
    ("（一）招标后没有供应商投标或者没有合格标的或者重新招标未能成立的；", .negotiationNoResponsiveBid),
    ("（二）技术复杂或者性质特殊，不能确定详细规格或者具体要求的；", .negotiationComplexSpec),
    ("（三）采用招标所需时间不能满足用户紧急需要的；", .negotiationUrgentNeed),
    ("（四）不能事先计算出价格总额的。", .negotiationUnestimablePrice)]

theorem art30Para1Map_decode_pinned :
    art30Para1Map.decode "符合下列情形之一的货物或者服务，可以依照本法采用竞争性谈判方式采购：" = some [.negotiationLeadIn] ∧
    art30Para1Map.decode "（一）招标后没有供应商投标或者没有合格标的或者重新招标未能成立的；" = some [.negotiationNoResponsiveBid] ∧
    art30Para1Map.decode "（二）技术复杂或者性质特殊，不能确定详细规格或者具体要求的；" = some [.negotiationComplexSpec] ∧
    art30Para1Map.decode "（三）采用招标所需时间不能满足用户紧急需要的；" = some [.negotiationUrgentNeed] ∧
    art30Para1Map.decode "（四）不能事先计算出价格总额的。" = some [.negotiationUnestimablePrice] := by
  simp [art30Para1Map, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art30Para1Proj : EnumerationProjection art30Para1 :=
  art30Para1Map.statement .permission "采购人"
    (decode := fun text => do
      guard (text == "采用竞争性谈判方式采购")
      let a ← art30Para1Map.decode "符合下列情形之一的货物或者服务，可以依照本法采用竞争性谈判方式采购："
      let b ← art30Para1Map.decode "（一）招标后没有供应商投标或者没有合格标的或者重新招标未能成立的；"
      let c ← art30Para1Map.decode "（二）技术复杂或者性质特殊，不能确定详细规格或者具体要求的；"
      let d ← art30Para1Map.decode "（三）采用招标所需时间不能满足用户紧急需要的；"
      let e ← art30Para1Map.decode "（四）不能事先计算出价格总额的。"
      return a ++ b ++ c ++ d ++ e)
    (prerequisites := [
      "招标后没有供应商投标或者没有合格标的或者重新招标未能成立的",
      "技术复杂或者性质特殊，不能确定详细规格或者具体要求的",
      "采用招标所需时间不能满足用户紧急需要的",
      "不能事先计算出价格总额的"])
    (joinPrintedLines := true)

/-! ### 第 31 条 -/

@[legal_model] def art31Para1 : LegalModel (List ProcurementMethodClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 31) "1"
    "符合下列情形之一的货物或者服务，可以依照本法采用单一来源方式采购：\n（一）只能从唯一供应商处采购的；\n（二）发生了不可预见的紧急情况不能从其他供应商处采购的；\n（三）必须保证原有采购项目一致性或者服务配套的要求，需要继续从原供应商处添购，且添购资金总额不超过原合同采购金额百分之十的。").literalModel
    "列明货物或者服务可以依法采用单一来源方式采购的三项法定情形及百分之十添购上限。"
    "上游抽取快照将整款各分项拼接为单条无换行引文，本投影启用 `joinPrintedLines` 精确核对。"
    [.singleSourceLeadIn, .singleSourceSoleSupplier,
     .singleSourceUnforeseenEmergency, .singleSourceConsistencyAddon]

@[legal_model] def art31Para1Map : EnumerationMapping art31Para1 :=
  art31Para1.mapAtoms [
    ("符合下列情形之一的货物或者服务，可以依照本法采用单一来源方式采购：", .singleSourceLeadIn),
    ("（一）只能从唯一供应商处采购的；", .singleSourceSoleSupplier),
    ("（二）发生了不可预见的紧急情况不能从其他供应商处采购的；", .singleSourceUnforeseenEmergency),
    ("（三）必须保证原有采购项目一致性或者服务配套的要求，需要继续从原供应商处添购，且添购资金总额不超过原合同采购金额百分之十的。", .singleSourceConsistencyAddon)]

theorem art31Para1Map_decode_pinned :
    art31Para1Map.decode "符合下列情形之一的货物或者服务，可以依照本法采用单一来源方式采购：" = some [.singleSourceLeadIn] ∧
    art31Para1Map.decode "（一）只能从唯一供应商处采购的；" = some [.singleSourceSoleSupplier] ∧
    art31Para1Map.decode "（二）发生了不可预见的紧急情况不能从其他供应商处采购的；" = some [.singleSourceUnforeseenEmergency] ∧
    art31Para1Map.decode "（三）必须保证原有采购项目一致性或者服务配套的要求，需要继续从原供应商处添购，且添购资金总额不超过原合同采购金额百分之十的。" = some [.singleSourceConsistencyAddon] := by
  simp [art31Para1Map, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art31Para1Proj : EnumerationProjection art31Para1 :=
  art31Para1Map.statement .permission "采购人"
    (decode := fun text => do
      guard (text == "采用单一来源方式采购")
      let a ← art31Para1Map.decode "符合下列情形之一的货物或者服务，可以依照本法采用单一来源方式采购："
      let b ← art31Para1Map.decode "（一）只能从唯一供应商处采购的；"
      let c ← art31Para1Map.decode "（二）发生了不可预见的紧急情况不能从其他供应商处采购的；"
      let d ← art31Para1Map.decode "（三）必须保证原有采购项目一致性或者服务配套的要求，需要继续从原供应商处添购，且添购资金总额不超过原合同采购金额百分之十的。"
      return a ++ b ++ c ++ d)
    (prerequisites := [
      "只能从唯一供应商处采购的",
      "发生了不可预见的紧急情况不能从其他供应商处采购的",
      "必须保证原有采购项目一致性或者服务配套的要求，需要继续从原供应商处添购，且添购资金总额不超过原合同采购金额百分之十的"])
    (quantityConstraint := some "添购资金总额不超过原合同采购金额百分之十")
    (joinPrintedLines := true)

/-! ### 第 32 条 -/

@[legal_model] def art32Para1 : LegalModel (List ProcurementMethodClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 32) "1"
    "采购的货物规格、标准统一、现货货源充足且价格变化幅度小的政府采购项目，可以依照本法采用询价方式采购。").literalModel
    "规定符合规格标准统一、现货货源充足且价格变化幅度小条件的货物采购项目可以采用询价方式。"
    "询价具体程序见本法第四十条。"
    [.inquiryMethodPerm]

@[legal_model] def art32Para1Map : EnumerationMapping art32Para1 :=
  art32Para1.mapSingleExplicit "采购的货物规格、标准统一、现货货源充足且价格变化幅度小的政府采购项目，可以依照本法采用询价方式采购" [.inquiryMethodPerm]

@[norm_projection] def art32Para1Proj : EnumerationProjection art32Para1 :=
  art32Para1Map.statement .permission "采购人"
    (decode := art32Para1Map.decodeWrapped
      "采购的货物规格、标准统一、现货货源充足且价格变化幅度小的政府采购项目，可以依照本法" "")
    (prerequisites := ["采购的货物规格、标准统一、现货货源充足且价格变化幅度小"])

/-! ## 第四章 政府采购程序（第 33、34、35、36、37、38、40、41、42 条） -/

/-- 第四章政府采购程序规范条目类型（政府采购法 2014 版作用域）。 -/
@[legal_model, legal_non_action] inductive ProcurementProcedureClause where
  | budgetListingReportDuty
  | budgetApprovalProcedure
  | invitedTenderRandomSelectionDuty
  | tenderMinimumTwentyDaysRule
  | bidAbandonLeadIn
  | bidAbandonFewSuppliers
  | bidAbandonUnlawfulConduct
  | bidAbandonOverBudget
  | bidAbandonTaskCancelled
  | bidAbandonNoticeDuty
  | postAbandonRetenderDuty
  | postAbandonOtherMethodPriorTiming
  | postAbandonOtherMethodApprovalAction
  | postAbandonApprovingAuthority
  | negProcedureIntro
  | negFormPanelDuty
  | negPanelCompositionDef
  | negPanelExpertTwoThirdsProhibition
  | negDraftDocDuty
  | negDocContentsDuty
  | negSelectSuppliersHeadingDuty
  | negSelectThreeSuppliersDuty
  | negConductNegotiationProcedure
  | negConfidentialityProhibition
  | negSubstantiveChangeNoticeDuty
  | negFinalQuoteDuty
  | negAwardAndNotifyDuty
  | inqProcedureIntro
  | inqFormPanelDuty
  | inqPanelCompositionDef
  | inqPanelExpertTwoThirdsProhibition
  | inqPanelPricingRulesDuty
  | inqSelectSuppliersHeadingDuty
  | inqSelectThreeSuppliersDuty
  | inqSingleFinalPriceProcedure
  | inqAwardAndNotifyDuty
  | acceptanceOrganizationDuty
  | acceptanceComplexQualityAgencyDuty
  | acceptanceSignAndLiabilityDuty
  | archiveSafekeepingDuty
  | archiveNoTamperProhibition
  | archiveRetentionFifteenYearsDuty
  | archiveScopeDef
  | recordContentsIntroDuty
  | recordCategoryNameDuty
  | recordBudgetPriceDuty
  | recordMethodAndReasonDuty
  | recordSupplierSelectionDuty
  | recordEvalAndAwardReasonDuty
  | recordAbandonReasonDuty
  | recordNonTenderNotesDuty
  deriving DecidableEq, Repr

/-! ### 第 33 条 -/

@[legal_model] def art33Para1Report : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 33) "1"
    "负有编制部门预算职责的部门在编制下一财政年度部门预算时，应当将该财政年度政府采购的项目及资金预算列出，报本级财政部门汇总。").literalModel
    "规定负有编制部门预算职责的部门编制下一年度预算时列出政府采购项目与资金预算并报本级财政汇总。"
    "仅对应第三十三条前句。"
    [.budgetListingReportDuty]

@[legal_model] def art33Para1ReportMap : EnumerationMapping art33Para1Report :=
  art33Para1Report.mapSingleExplicit "负有编制部门预算职责的部门在编制下一财政年度部门预算时，应当将该财政年度政府采购的项目及资金预算列出，报本级财政部门汇总"
  [.budgetListingReportDuty]

@[norm_projection] def art33Para1ReportProj : EnumerationProjection art33Para1Report :=
  art33Para1ReportMap.statement .duty "负有编制部门预算职责的部门"
    (decode := art33Para1ReportMap.decodeWrapped
      "负有编制部门预算职责的部门在编制下一财政年度部门预算时，应当" "")
    (prerequisites := ["在编制下一财政年度部门预算时"])
    (proceduralTiming := some "编制下一财政年度部门预算时")

@[legal_model] def art33Para1Approval : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 33) "1"
    "部门预算的审批，按预算管理权限和程序进行。").literalModel
    "规定部门预算的审批按照预算管理权限和程序进行。"
    "仅对应第三十三条后句。"
    [.budgetApprovalProcedure]

@[legal_model] def art33Para1ApprovalMap : EnumerationMapping art33Para1Approval :=
  art33Para1Approval.mapSingleExplicit "部门预算的审批，按预算管理权限和程序进行" [.budgetApprovalProcedure]

@[norm_projection] def art33Para1ApprovalProj : EnumerationProjection art33Para1Approval :=
  art33Para1ApprovalMap.statement .procedure "预算管理部门"
    (decode := art33Para1ApprovalMap.decodeExact
      "按预算管理权限和程序审批部门预算"
      "部门预算的审批，按预算管理权限和程序进行")

/-! ### 第 34 条 -/

@[legal_model] def art34Para1 : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 34) "1"
    "货物或者服务项目采取邀请招标方式采购的，采购人应当从符合相应资格条件的供应商中，通过随机方式选择三家以上的供应商，并向其发出投标邀请书。").literalModel
    "规定邀请招标时采购人应当从合格供应商中随机选择三家以上并发出投标邀请书。"
    "适用邀请招标的前提条件见第二十九条。"
    [.invitedTenderRandomSelectionDuty]

@[legal_model] def art34Para1Map : EnumerationMapping art34Para1 :=
  art34Para1.mapSingleExplicit "货物或者服务项目采取邀请招标方式采购的，采购人应当从符合相应资格条件的供应商中，通过随机方式选择三家以上的供应商，并向其发出投标邀请书"
  [.invitedTenderRandomSelectionDuty]

@[norm_projection] def art34Para1Proj : EnumerationProjection art34Para1 :=
  art34Para1Map.statement .duty "采购人"
    (decode := art34Para1Map.decodeWrapped
      "货物或者服务项目采取邀请招标方式采购的，采购人应当" "")
    (prerequisites := ["货物或者服务项目采取邀请招标方式采购"])
    (quantityConstraint := some "三家以上")

/-! ### 第 35 条 -/

@[legal_model] def art35Para1 : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 35) "1"
    "货物和服务项目实行招标方式采购的，自招标文件开始发出之日起至投标人提交投标文件截止之日止，不得少于二十日。").literalModel
    "规定货物和服务招标采购自发出招标文件至提交投标文件截止不少于二十日的法定期间。"
    "期限起算与届满计算须结合实际发售与截标日期另核。"
    [.tenderMinimumTwentyDaysRule]

@[legal_model] def art35Para1Map : EnumerationMapping art35Para1 :=
  art35Para1.mapSingleExplicit "货物和服务项目实行招标方式采购的，自招标文件开始发出之日起至投标人提交投标文件截止之日止，不得少于二十日" [.tenderMinimumTwentyDaysRule]

@[norm_projection] def art35Para1Proj : EnumerationProjection art35Para1 :=
  art35Para1Map.statement .procedure "采购人"
    (decode := art35Para1Map.decodeExact
      "招标文件开始发出之日起至投标人提交投标文件截止之日止不得少于二十日"
      "货物和服务项目实行招标方式采购的，自招标文件开始发出之日起至投标人提交投标文件截止之日止，不得少于二十日")
    (prerequisites := ["货物和服务项目实行招标方式采购"])
    (proceduralTiming := some "自招标文件开始发出之日起至投标人提交投标文件截止之日止")
    (quantityConstraint := some "不得少于二十日")

/-! ### 第 36 条 -/

@[legal_model] def art36Para1 : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 36) "1"
    "在招标采购中，出现下列情形之一的，应予废标：\n（一）符合专业条件的供应商或者对招标文件作实质响应的供应商不足三家的；\n（二）出现影响采购公正的违法、违规行为的；\n（三）投标人的报价均超过了采购预算，采购人不能支付的；\n（四）因重大变故，采购任务取消的。").literalModel
    "列明招标采购中应予废标的四项法定情形。"
    "上游抽取快照将整款各分项拼接为单条无换行引文，本投影启用 `joinPrintedLines` 精确核对。"
    [.bidAbandonLeadIn, .bidAbandonFewSuppliers, .bidAbandonUnlawfulConduct,
     .bidAbandonOverBudget, .bidAbandonTaskCancelled]

@[legal_model] def art36Para1Map : EnumerationMapping art36Para1 :=
  art36Para1.mapAtoms [
    ("在招标采购中，出现下列情形之一的，应予废标：", .bidAbandonLeadIn),
    ("（一）符合专业条件的供应商或者对招标文件作实质响应的供应商不足三家的；", .bidAbandonFewSuppliers),
    ("（二）出现影响采购公正的违法、违规行为的；", .bidAbandonUnlawfulConduct),
    ("（三）投标人的报价均超过了采购预算，采购人不能支付的；", .bidAbandonOverBudget),
    ("（四）因重大变故，采购任务取消的。", .bidAbandonTaskCancelled)]

theorem art36Para1Map_decode_pinned :
    art36Para1Map.decode "在招标采购中，出现下列情形之一的，应予废标：" = some [.bidAbandonLeadIn] ∧
    art36Para1Map.decode "（一）符合专业条件的供应商或者对招标文件作实质响应的供应商不足三家的；" = some [.bidAbandonFewSuppliers] ∧
    art36Para1Map.decode "（二）出现影响采购公正的违法、违规行为的；" = some [.bidAbandonUnlawfulConduct] ∧
    art36Para1Map.decode "（三）投标人的报价均超过了采购预算，采购人不能支付的；" = some [.bidAbandonOverBudget] ∧
    art36Para1Map.decode "（四）因重大变故，采购任务取消的。" = some [.bidAbandonTaskCancelled] := by
  simp [art36Para1Map, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art36Para1Proj : EnumerationProjection art36Para1 :=
  art36Para1Map.statement .procedure "采购人"
    (decode := fun text => do
      guard (text == "应予废标")
      let a ← art36Para1Map.decode "在招标采购中，出现下列情形之一的，应予废标："
      let b ← art36Para1Map.decode "（一）符合专业条件的供应商或者对招标文件作实质响应的供应商不足三家的；"
      let c ← art36Para1Map.decode "（二）出现影响采购公正的违法、违规行为的；"
      let d ← art36Para1Map.decode "（三）投标人的报价均超过了采购预算，采购人不能支付的；"
      let e ← art36Para1Map.decode "（四）因重大变故，采购任务取消的。"
      return a ++ b ++ c ++ d ++ e)
    (prerequisites := [
      "符合专业条件的供应商或者对招标文件作实质响应的供应商不足三家的",
      "出现影响采购公正的违法、违规行为的",
      "投标人的报价均超过了采购预算，采购人不能支付的",
      "因重大变故，采购任务取消的"])
    (joinPrintedLines := true)

@[legal_model] def art36Para2 : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 36) "2"
    "废标后，采购人应当将废标理由通知所有投标人。").literalModel
    "规定废标后采购人将废标理由通知所有投标人的义务。"
    "仅对应第三十六条第二款。"
    [.bidAbandonNoticeDuty]

@[legal_model] def art36Para2Map : EnumerationMapping art36Para2 :=
  art36Para2.mapSingleExplicit "废标后，采购人应当将废标理由通知所有投标人" [.bidAbandonNoticeDuty]

@[norm_projection] def art36Para2Proj : EnumerationProjection art36Para2 :=
  art36Para2Map.statement .duty "采购人"
    (decode := art36Para2Map.decodeWrapped "废标后，采购人应当" "")
    (prerequisites := ["废标后"])
    (proceduralTiming := some "废标后")

/-! ### 第 37 条 -/

@[legal_model] def art37Para1Retender : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 37) "1"
    "废标后，除采购任务取消情形外，应当重新组织招标；").literalModel
    "规定废标后除采购任务取消外应当重新组织招标的义务。"
    "仅对应第三十七条前分句。"
    [.postAbandonRetenderDuty]

@[legal_model] def art37Para1RetenderMap : EnumerationMapping art37Para1Retender :=
  art37Para1Retender.mapSingleExplicit "废标后，除采购任务取消情形外，应当重新组织招标" [.postAbandonRetenderDuty]

@[norm_projection] def art37Para1RetenderProj : EnumerationProjection art37Para1Retender :=
  art37Para1RetenderMap.statement .duty "采购人"
    (decode := art37Para1RetenderMap.decodeExact
      "废标后重新组织招标"
      "废标后，除采购任务取消情形外，应当重新组织招标")
    (prerequisites := ["废标后", "采购任务未取消"])
    (exceptions := ["采购任务取消"])

@[legal_model] def art37Para1Approval : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 37) "1"
    "需要采取其他方式采购的，应当在采购活动开始前获得设区的市、自治州以上人民政府采购监督管理部门或者政府有关部门批准。").literalModel
    "规定废标后需改采其他采购方式的须在采购活动开始前获得批准（本投影仅核对上游抽取记录已承载的事前批准时点与程序动作，不含法定批准机关权限限定）。"
    "仅对应第三十七条后分句上游抽取记录（`S032.i_56` 第二项）已覆盖的事前批准时点与采购人程序义务；法定批准机关及层级限定“设区的市、自治州以上人民政府采购监督管理部门或者政府有关部门”单列于 `art37Para1ApprovingAuthority` 待核。"
    [.postAbandonOtherMethodPriorTiming, .postAbandonOtherMethodApprovalAction]

@[legal_model] def art37Para1ApprovalMap : EnumerationMapping art37Para1Approval :=
  art37Para1Approval.mapAtoms [
    ("需要采取其他方式采购的，应当在采购活动开始前获得", .postAbandonOtherMethodPriorTiming),
    ("批准", .postAbandonOtherMethodApprovalAction)]

theorem art37Para1ApprovalMap_decode_pinned :
    art37Para1ApprovalMap.decode "需要采取其他方式采购的，应当在采购活动开始前获得" = some [.postAbandonOtherMethodPriorTiming] ∧
    art37Para1ApprovalMap.decode "批准" = some [.postAbandonOtherMethodApprovalAction] := by
  simp [art37Para1ApprovalMap, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art37Para1ApprovalProj : EnumerationProjection art37Para1Approval :=
  art37Para1ApprovalMap.statement .procedure "采购人"
    (decode := fun text => do
      guard (text == "需要采取其他方式采购的，应当在采购活动开始前获得批准")
      let a ← art37Para1ApprovalMap.decode "需要采取其他方式采购的，应当在采购活动开始前获得"
      let b ← art37Para1ApprovalMap.decode "批准"
      return a ++ b)
    (prerequisites := ["废标后", "需要采取其他方式采购"])
    (proceduralTiming := some "采购活动开始前")
    (variants := [
      (fun _ => "需要采取其他方式采购的，应当在采购活动开始后获得批准", none),
      (fun _ => "批准", none)])

/-- 第三十七条后分句法定批准机关及层级限定（设区的市、自治州以上人民政府采购监督管理部门或者政府有关部门）：
上游全国抽取记录（`S032.i_56` 第二项）事项字段止于“获得批准”，未结构化抽取法定批准机关与行政层级；
此处保留原文词项映射并单列为未投影部分，不声明 `@[norm_projection]`，使第三十七条在逐条机器核验中如实标记为部分核验与待复核缺口。 -/
@[legal_model] def art37Para1ApprovingAuthority : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 37) "1"
    "设区的市、自治州以上人民政府采购监督管理部门或者政府有关部门").literalModel
    "废标后改采其他采购方式的批准机关须为设区的市、自治州以上人民政府采购监督管理部门或者政府有关部门，而非采购人内部部门。"
    "仅保留第三十七条法定批准机关及层级限定的原文词项映射；因上游抽取记录缺少批准机关结构化字段，本项不声明对照投影，在整条核验中保留待核。"
    [.postAbandonApprovingAuthority]

@[legal_model] def art37Para1ApprovingAuthorityMap :
    EnumerationMapping art37Para1ApprovingAuthority :=
  art37Para1ApprovingAuthority.mapSingleExplicit
    "设区的市、自治州以上人民政府采购监督管理部门或者政府有关部门"
    [.postAbandonApprovingAuthority]

/-- 第三十七条权限与事前时点独立核验及任务取消例外保留对照：
区分（1）有权机关事前批准、（2）仅采购人内部负责人事前签批（时间达标不能替代权限核验）、（3）有权机关事后批准（权限具备但时点不符），
并确认前分句取消采购任务时无需重新组织招标的例外完整保留。 -/
theorem art37_timing_and_authority_distinguished :
    (art37Para1RetenderProj.prerequisites = ["废标后", "采购任务未取消"] ∧
     art37Para1RetenderProj.exceptions = ["采购任务取消"]) ∧
    (art37Para1ApprovalProj.proceduralTiming = some "采购活动开始前" ∧
     art37Para1ApprovalProj.decode "需要采取其他方式采购的，应当在采购活动开始前获得批准" =
       some [.postAbandonOtherMethodPriorTiming, .postAbandonOtherMethodApprovalAction] ∧
     art37Para1ApprovingAuthorityMap.decode
       "设区的市、自治州以上人民政府采购监督管理部门或者政府有关部门" =
       some [.postAbandonApprovingAuthority]) ∧
    (art37Para1ApprovingAuthorityMap.decode "采购人内部负责人" = none ∧
     art37Para1ApprovingAuthorityMap.decode "" = none ∧
     art37Para1ApprovingAuthorityMap.decode "需要采取其他方式采购的，应当在采购活动开始前获得批准" = none) ∧
    (art37Para1ApprovalProj.proceduralTiming ≠ some "采购活动开始后" ∧
     art37Para1ApprovalProj.decode "需要采取其他方式采购的，应当在采购活动开始后获得批准" = none) := by
  decide

/-! ### 第 38 条 -/

@[legal_model] def art38Para1Intro : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 38) "1"
    "采用竞争性谈判方式采购的，应当遵循下列程序：").literalModel
    "规定采用竞争性谈判方式采购须遵循法定五步程序。"
    "仅对应第三十八条统领句。"
    [.negProcedureIntro]

@[legal_model] def art38Para1IntroMap : EnumerationMapping art38Para1Intro :=
  art38Para1Intro.mapSingleExplicit "采用竞争性谈判方式采购的，应当遵循下列程序" [.negProcedureIntro]

@[norm_projection] def art38Para1IntroProj : EnumerationProjection art38Para1Intro :=
  art38Para1IntroMap.statement .procedure "采购人"
    (prerequisites := ["采用竞争性谈判方式采购"])

@[legal_model] def art38Item1Form : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 38) "1.1"
    "（一）成立谈判小组。").literalModel
    "竞争性谈判第一步：成立谈判小组。"
    "仅对应第三十八条第一项首句。"
    [.negFormPanelDuty]

@[legal_model] def art38Item1FormMap : EnumerationMapping art38Item1Form :=
  art38Item1Form.mapSingleExplicit "（一）成立谈判小组" [.negFormPanelDuty]

@[norm_projection] def art38Item1FormProj : EnumerationProjection art38Item1Form :=
  art38Item1FormMap.statement .duty "采购人"
    (decode := art38Item1FormMap.decodeWrapped "（一）" "")
    (prerequisites := ["采用竞争性谈判方式采购"])

@[legal_model] def art38Item1Composition : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 38) "1"
    "谈判小组由采购人的代表和有关专家共三人以上的单数组成，").literalModel
    "规定谈判小组由采购人代表和有关专家共三人以上单数组成。"
    "仅对应第三十八条第一项第二句前分句。"
    [.negPanelCompositionDef]

@[legal_model] def art38Item1CompositionMap : EnumerationMapping art38Item1Composition :=
  art38Item1Composition.mapSingleExplicit "谈判小组由采购人的代表和有关专家共三人以上的单数组成" [.negPanelCompositionDef]

@[norm_projection] def art38Item1CompositionProj : EnumerationProjection art38Item1Composition :=
  art38Item1CompositionMap.statement .composition "谈判小组"
    (decode := art38Item1CompositionMap.decodeWrapped "谈判小组" "")
    (quantityConstraint := some "三人以上单数")

@[legal_model] def art38Item1Experts : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 38) "1"
    "其中专家的人数不得少于成员总数的三分之二。").literalModel
    "规定谈判小组中专家人数不得少于成员总数的三分之二。"
    "仅对应第三十八条第一项第二句后分句。"
    [.negPanelExpertTwoThirdsProhibition]

@[legal_model] def art38Item1ExpertsMap : EnumerationMapping art38Item1Experts :=
  art38Item1Experts.mapSingleExplicit "其中专家的人数不得少于成员总数的三分之二" [.negPanelExpertTwoThirdsProhibition]

@[norm_projection] def art38Item1ExpertsProj : EnumerationProjection art38Item1Experts :=
  art38Item1ExpertsMap.statement .prohibition "谈判小组"
    (decode := art38Item1ExpertsMap.decodeExact
      "专家人数不得少于成员总数的三分之二"
      "其中专家的人数不得少于成员总数的三分之二")
    (quantityConstraint := some "三分之二")

@[legal_model] def art38Item2Draft : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 38) "1.2"
    "（二）制定谈判文件。").literalModel
    "竞争性谈判第二步：制定谈判文件。"
    "仅对应第三十八条第二项首句。"
    [.negDraftDocDuty]

@[legal_model] def art38Item2DraftMap : EnumerationMapping art38Item2Draft :=
  art38Item2Draft.mapSingleExplicit "（二）制定谈判文件" [.negDraftDocDuty]

@[norm_projection] def art38Item2DraftProj : EnumerationProjection art38Item2Draft :=
  art38Item2DraftMap.statement .duty "采购人"
    (decode := art38Item2DraftMap.decodeWrapped "（二）" "")
    (prerequisites := ["采用竞争性谈判方式采购"])

@[legal_model] def art38Item2Contents : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 38) "1"
    "谈判文件应当明确谈判程序、谈判内容、合同草案的条款以及评定成交的标准等事项。").literalModel
    "规定谈判文件应当明确谈判程序、谈判内容、合同草案条款及评定成交标准等事项。"
    "仅对应第三十八条第二项第二句。"
    [.negDocContentsDuty]

@[legal_model] def art38Item2ContentsMap : EnumerationMapping art38Item2Contents :=
  art38Item2Contents.mapSingleExplicit "谈判文件应当明确谈判程序、谈判内容、合同草案的条款以及评定成交的标准等事项" [.negDocContentsDuty]

@[norm_projection] def art38Item2ContentsProj : EnumerationProjection art38Item2Contents :=
  art38Item2ContentsMap.statement .duty "谈判文件"
    (decode := art38Item2ContentsMap.decodeWrapped "谈判文件" "")

@[legal_model] def art38Item3Heading : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 38) "1.3"
    "（三）确定邀请参加谈判的供应商名单。").literalModel
    "竞争性谈判第三步：确定邀请参加谈判的供应商名单。"
    "仅对应第三十八条第三项首句。"
    [.negSelectSuppliersHeadingDuty]

@[legal_model] def art38Item3HeadingMap : EnumerationMapping art38Item3Heading :=
  art38Item3Heading.mapSingleExplicit "（三）确定邀请参加谈判的供应商名单" [.negSelectSuppliersHeadingDuty]

@[norm_projection] def art38Item3HeadingProj : EnumerationProjection art38Item3Heading :=
  art38Item3HeadingMap.statement .duty "谈判小组"
    (decode := art38Item3HeadingMap.decodeWrapped "（三）" "")
    (prerequisites := ["采用竞争性谈判方式采购"])

@[legal_model] def art38Item3Select : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 38) "1"
    "谈判小组从符合相应资格条件的供应商名单中确定不少于三家的供应商参加谈判，并向其提供谈判文件。").literalModel
    "规定谈判小组从合格供应商名单中确定不少于三家供应商参加谈判并提供谈判文件。"
    "仅对应第三十八条第三项第二句。"
    [.negSelectThreeSuppliersDuty]

@[legal_model] def art38Item3SelectMap : EnumerationMapping art38Item3Select :=
  art38Item3Select.mapSingleExplicit "谈判小组从符合相应资格条件的供应商名单中确定不少于三家的供应商参加谈判，并向其提供谈判文件" [.negSelectThreeSuppliersDuty]

@[norm_projection] def art38Item3SelectProj : EnumerationProjection art38Item3Select :=
  art38Item3SelectMap.statement .duty "谈判小组"
    (decode := art38Item3SelectMap.decodeWrapped "谈判小组" "")
    (quantityConstraint := some "不少于三家")

@[legal_model] def art38Item4Negotiate : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 38) "1.4"
    "（四）谈判。谈判小组所有成员集中与单一供应商分别进行谈判。").literalModel
    "竞争性谈判第四步：谈判小组所有成员集中与单一供应商分别进行谈判。"
    "仅对应第三十八条第四项第一、二句。"
    [.negConductNegotiationProcedure]

@[legal_model] def art38Item4NegotiateMap : EnumerationMapping art38Item4Negotiate :=
  art38Item4Negotiate.mapSingleExplicit "（四）谈判。谈判小组所有成员集中与单一供应商分别进行谈判" [.negConductNegotiationProcedure]

@[norm_projection] def art38Item4NegotiateProj : EnumerationProjection art38Item4Negotiate :=
  art38Item4NegotiateMap.statement .procedure "谈判小组"
    (decode := art38Item4NegotiateMap.decodeWrapped "（四）谈判。" "")
    (prerequisites := ["采用竞争性谈判方式采购"])

@[legal_model] def art38Item4Confidential : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 38) "1"
    "在谈判中，谈判的任何一方不得透露与谈判有关的其他供应商的技术资料、价格和其他信息。").literalModel
    "禁止谈判任何一方透露其他供应商的技术资料、价格和其他信息。"
    "仅对应第三十八条第四项第三句。"
    [.negConfidentialityProhibition]

@[legal_model] def art38Item4ConfidentialMap : EnumerationMapping art38Item4Confidential :=
  art38Item4Confidential.mapSingleExplicit "在谈判中，谈判的任何一方不得透露与谈判有关的其他供应商的技术资料、价格和其他信息" [.negConfidentialityProhibition]

@[norm_projection] def art38Item4ConfidentialProj : EnumerationProjection art38Item4Confidential :=
  art38Item4ConfidentialMap.statement .prohibition "谈判的任何一方"
    (decode := art38Item4ConfidentialMap.decodeWrapped "在谈判中，谈判的任何一方" "")
    (prerequisites := ["在谈判中"])

@[legal_model] def art38Item4Notice : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 38) "1"
    "谈判文件有实质性变动的，谈判小组应当以书面形式通知所有参加谈判的供应商。").literalModel
    "规定谈判文件发生实质性变动时谈判小组书面通知所有参加谈判供应商的义务。"
    "仅对应第三十八条第四项第四句。"
    [.negSubstantiveChangeNoticeDuty]

@[legal_model] def art38Item4NoticeMap : EnumerationMapping art38Item4Notice :=
  art38Item4Notice.mapSingleExplicit "谈判文件有实质性变动的，谈判小组应当以书面形式通知所有参加谈判的供应商" [.negSubstantiveChangeNoticeDuty]

@[norm_projection] def art38Item4NoticeProj : EnumerationProjection art38Item4Notice :=
  art38Item4NoticeMap.statement .duty "谈判小组"
    (decode := art38Item4NoticeMap.decodeWrapped "谈判文件有实质性变动的，谈判小组应当" "")
    (prerequisites := ["谈判文件有实质性变动"])

@[legal_model] def art38Item5FinalQuote : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 38) "1.5"
    "（五）确定成交供应商。谈判结束后，谈判小组应当要求所有参加谈判的供应商在规定时间内进行最后报价，").literalModel
    "竞争性谈判第五步前段：谈判结束后谈判小组要求所有参加谈判供应商在规定时间内最后报价。"
    "仅对应第三十八条第五项前段。"
    [.negFinalQuoteDuty]

@[legal_model] def art38Item5FinalQuoteMap : EnumerationMapping art38Item5FinalQuote :=
  art38Item5FinalQuote.mapSingleExplicit "（五）确定成交供应商。谈判结束后，谈判小组应当要求所有参加谈判的供应商在规定时间内进行最后报价" [.negFinalQuoteDuty]

@[norm_projection] def art38Item5FinalQuoteProj : EnumerationProjection art38Item5FinalQuote :=
  art38Item5FinalQuoteMap.statement .duty "谈判小组"
    (decode := art38Item5FinalQuoteMap.decodeWrapped "（五）确定成交供应商。谈判结束后，谈判小组应当" "")
    (prerequisites := ["谈判结束后"])
    (proceduralTiming := some "规定时间内")

@[legal_model] def art38Item5Award : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 38) "1"
    "采购人从谈判小组提出的成交候选人中根据符合采购需求、质量和服务相等且报价最低的原则确定成交供应商，并将结果通知所有参加谈判的未成交的供应商。").literalModel
    "竞争性谈判第五步后段：采购人依最低价成交原则确定成交供应商并通知未成交供应商。"
    "仅对应第三十八条第五项后段。"
    [.negAwardAndNotifyDuty]

@[legal_model] def art38Item5AwardMap : EnumerationMapping art38Item5Award :=
  art38Item5Award.mapSingleExplicit "采购人从谈判小组提出的成交候选人中根据符合采购需求、质量和服务相等且报价最低的原则确定成交供应商，并将结果通知所有参加谈判的未成交的供应商"
  [.negAwardAndNotifyDuty]

@[norm_projection] def art38Item5AwardProj : EnumerationProjection art38Item5Award :=
  art38Item5AwardMap.statement .duty "采购人"
    (decode := art38Item5AwardMap.decodeWrapped "采购人" "")

/-! ### 第 40 条 -/

@[legal_model] def art40Para1Intro : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 40) "1"
    "采取询价方式采购的，应当遵循下列程序：").literalModel
    "规定采取询价方式采购须遵循法定四步程序。"
    "仅对应第四十条统领句。"
    [.inqProcedureIntro]

@[legal_model] def art40Para1IntroMap : EnumerationMapping art40Para1Intro :=
  art40Para1Intro.mapSingleExplicit "采取询价方式采购的，应当遵循下列程序" [.inqProcedureIntro]

@[norm_projection] def art40Para1IntroProj : EnumerationProjection art40Para1Intro :=
  art40Para1IntroMap.statement .procedure "采购人"
    (prerequisites := ["采取询价方式采购"])

@[legal_model] def art40Item1Form : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 40) "1.1"
    "（一）成立询价小组。").literalModel
    "询价采购第一步：成立询价小组。"
    "仅对应第四十条第一项首句。"
    [.inqFormPanelDuty]

@[legal_model] def art40Item1FormMap : EnumerationMapping art40Item1Form :=
  art40Item1Form.mapSingleExplicit "（一）成立询价小组" [.inqFormPanelDuty]

@[norm_projection] def art40Item1FormProj : EnumerationProjection art40Item1Form :=
  art40Item1FormMap.statement .duty "采购人"
    (decode := art40Item1FormMap.decodeWrapped "（一）" "")
    (prerequisites := ["采取询价方式采购"])

@[legal_model] def art40Item1Composition : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 40) "1"
    "询价小组由采购人的代表和有关专家共三人以上的单数组成，").literalModel
    "规定询价小组由采购人代表和有关专家共三人以上单数组成。"
    "仅对应第四十条第一项第二句前分句。"
    [.inqPanelCompositionDef]

@[legal_model] def art40Item1CompositionMap : EnumerationMapping art40Item1Composition :=
  art40Item1Composition.mapSingleExplicit "询价小组由采购人的代表和有关专家共三人以上的单数组成" [.inqPanelCompositionDef]

@[norm_projection] def art40Item1CompositionProj : EnumerationProjection art40Item1Composition :=
  art40Item1CompositionMap.statement .composition "询价小组"
    (decode := art40Item1CompositionMap.decodeWrapped "询价小组" "")
    (quantityConstraint := some "三人以上单数")

@[legal_model] def art40Item1Experts : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 40) "1"
    "其中专家的人数不得少于成员总数的三分之二。").literalModel
    "规定询价小组中专家人数不得少于成员总数的三分之二。"
    "仅对应第四十条第一项第二句后分句。"
    [.inqPanelExpertTwoThirdsProhibition]

@[legal_model] def art40Item1ExpertsMap : EnumerationMapping art40Item1Experts :=
  art40Item1Experts.mapSingleExplicit "其中专家的人数不得少于成员总数的三分之二" [.inqPanelExpertTwoThirdsProhibition]

@[norm_projection] def art40Item1ExpertsProj : EnumerationProjection art40Item1Experts :=
  art40Item1ExpertsMap.statement .prohibition "询价小组"
    (decode := art40Item1ExpertsMap.decodeWrapped "其中" "")
    (quantityConstraint := some "三分之二")

@[legal_model] def art40Item1Pricing : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 40) "1"
    "询价小组应当对采购项目的价格构成和评定成交的标准等事项作出规定。").literalModel
    "规定询价小组对采购项目价格构成和评定成交标准等事项作出规定的义务。"
    "仅对应第四十条第一项第三句。"
    [.inqPanelPricingRulesDuty]

@[legal_model] def art40Item1PricingMap : EnumerationMapping art40Item1Pricing :=
  art40Item1Pricing.mapSingleExplicit "询价小组应当对采购项目的价格构成和评定成交的标准等事项作出规定" [.inqPanelPricingRulesDuty]

@[norm_projection] def art40Item1PricingProj : EnumerationProjection art40Item1Pricing :=
  art40Item1PricingMap.statement .duty "询价小组"
    (decode := art40Item1PricingMap.decodeWrapped "询价小组应当" "")

@[legal_model] def art40Item2Heading : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 40) "1.2"
    "（二）确定被询价的供应商名单。").literalModel
    "询价采购第二步：确定被询价的供应商名单。"
    "仅对应第四十条第二项首句。"
    [.inqSelectSuppliersHeadingDuty]

@[legal_model] def art40Item2HeadingMap : EnumerationMapping art40Item2Heading :=
  art40Item2Heading.mapSingleExplicit "（二）确定被询价的供应商名单" [.inqSelectSuppliersHeadingDuty]

@[norm_projection] def art40Item2HeadingProj : EnumerationProjection art40Item2Heading :=
  art40Item2HeadingMap.statement .duty "询价小组"
    (decode := art40Item2HeadingMap.decodeWrapped "（二）" "")
    (prerequisites := ["采取询价方式采购"])

@[legal_model] def art40Item2Select : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 40) "1"
    "询价小组根据采购需求，从符合相应资格条件的供应商名单中确定不少于三家的供应商，并向其发出询价通知书让其报价。").literalModel
    "规定询价小组确定不少于三家合格供应商并发出询价通知书让其报价。"
    "仅对应第四十条第二项第二句。"
    [.inqSelectThreeSuppliersDuty]

@[legal_model] def art40Item2SelectMap : EnumerationMapping art40Item2Select :=
  art40Item2Select.mapSingleExplicit "询价小组根据采购需求，从符合相应资格条件的供应商名单中确定不少于三家的供应商，并向其发出询价通知书让其报价"
  [.inqSelectThreeSuppliersDuty]

@[norm_projection] def art40Item2SelectProj : EnumerationProjection art40Item2Select :=
  art40Item2SelectMap.statement .duty "询价小组"
    (decode := art40Item2SelectMap.decodeWrapped "询价小组" "")
    (quantityConstraint := some "不少于三家")

@[legal_model] def art40Item3Quote : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 40) "1.3"
    "（三）询价。询价小组要求被询价的供应商一次报出不得更改的价格。").literalModel
    "询价采购第三步：询价小组要求被询价供应商一次报出不得更改的价格。"
    "仅对应第四十条第三项。"
    [.inqSingleFinalPriceProcedure]

@[legal_model] def art40Item3QuoteMap : EnumerationMapping art40Item3Quote :=
  art40Item3Quote.mapSingleExplicit "（三）询价。询价小组要求被询价的供应商一次报出不得更改的价格" [.inqSingleFinalPriceProcedure]

@[norm_projection] def art40Item3QuoteProj : EnumerationProjection art40Item3Quote :=
  art40Item3QuoteMap.statement .procedure "询价小组"
    (decode := art40Item3QuoteMap.decodeWrapped "（三）询价。询价小组" "")
    (prerequisites := ["采取询价方式采购"])

@[legal_model] def art40Item4Award : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 40) "1.4"
    "（四）确定成交供应商。采购人根据符合采购需求、质量和服务相等且报价最低的原则确定成交供应商，并将结果通知所有被询价的未成交的供应商。").literalModel
    "询价采购第四步：采购人依最低价成交原则确定成交供应商并通知所有被询价的未成交供应商。"
    "仅对应第四十条第四项。"
    [.inqAwardAndNotifyDuty]

@[legal_model] def art40Item4AwardMap : EnumerationMapping art40Item4Award :=
  art40Item4Award.mapSingleExplicit "（四）确定成交供应商。采购人根据符合采购需求、质量和服务相等且报价最低的原则确定成交供应商，并将结果通知所有被询价的未成交的供应商"
  [.inqAwardAndNotifyDuty]

@[norm_projection] def art40Item4AwardProj : EnumerationProjection art40Item4Award :=
  art40Item4AwardMap.statement .duty "采购人"
    (decode := art40Item4AwardMap.decodeWrapped "（四）确定成交供应商。采购人" "")
    (prerequisites := ["采取询价方式采购"])

/-! ### 第 41 条 -/

@[legal_model] def art41Para1Organize : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 41) "1"
    "采购人或者其委托的采购代理机构应当组织对供应商履约的验收。").literalModel
    "规定采购人或者其委托的采购代理机构组织对供应商履约验收的义务。"
    "仅对应第四十一条第一句。"
    [.acceptanceOrganizationDuty]

@[legal_model] def art41Para1OrganizeMap : EnumerationMapping art41Para1Organize :=
  art41Para1Organize.mapSingleExplicit "采购人或者其委托的采购代理机构应当组织对供应商履约的验收" [.acceptanceOrganizationDuty]

@[norm_projection] def art41Para1OrganizeProj : EnumerationProjection art41Para1Organize :=
  art41Para1OrganizeMap.statement .duty "采购人或者其委托的采购代理机构"
    (decode := art41Para1OrganizeMap.decodeWrapped "采购人或者其委托的采购代理机构应当" "")

@[legal_model] def art41Para1QualityAgency : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 41) "1"
    "大型或者复杂的政府采购项目，应当邀请国家认可的质量检测机构参加验收工作。").literalModel
    "规定大型或者复杂政府采购项目应当邀请国家认可的质量检测机构参加验收工作。"
    "仅对应第四十一条第二句。"
    [.acceptanceComplexQualityAgencyDuty]

@[legal_model] def art41Para1QualityAgencyMap : EnumerationMapping art41Para1QualityAgency :=
  art41Para1QualityAgency.mapSingleExplicit "大型或者复杂的政府采购项目，应当邀请国家认可的质量检测机构参加验收工作"
  [.acceptanceComplexQualityAgencyDuty]

@[norm_projection] def art41Para1QualityAgencyProj : EnumerationProjection art41Para1QualityAgency :=
  art41Para1QualityAgencyMap.statement .duty "采购人"
    (decode := art41Para1QualityAgencyMap.decodeWrapped "大型或者复杂的政府采购项目，应当" "")
    (prerequisites := ["大型或者复杂的政府采购项目"])

@[legal_model] def art41Para1Sign : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 41) "1"
    "验收方成员应当在验收书上签字，并承担相应的法律责任。").literalModel
    "规定验收方成员在验收书上签字并承担相应法律责任的义务。"
    "仅对应第四十一条第三句。"
    [.acceptanceSignAndLiabilityDuty]

@[legal_model] def art41Para1SignMap : EnumerationMapping art41Para1Sign :=
  art41Para1Sign.mapSingleExplicit "验收方成员应当在验收书上签字，并承担相应的法律责任" [.acceptanceSignAndLiabilityDuty]

@[norm_projection] def art41Para1SignProj : EnumerationProjection art41Para1Sign :=
  art41Para1SignMap.statement .duty "验收方成员"
    (decode := art41Para1SignMap.decodeWrapped "验收方成员应当" "")

/-! ### 第 42 条 -/

@[legal_model] def art42Para1Keep : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 42) "1"
    "采购人、采购代理机构对政府采购项目每项采购活动的采购文件应当妥善保存，").literalModel
    "规定采购人、采购代理机构妥善保存每项采购活动采购文件的义务。"
    "仅对应第四十二条第一款第一句前分句。"
    [.archiveSafekeepingDuty]

@[legal_model] def art42Para1KeepMap : EnumerationMapping art42Para1Keep :=
  art42Para1Keep.mapSingleExplicit "采购人、采购代理机构对政府采购项目每项采购活动的采购文件应当妥善保存" [.archiveSafekeepingDuty]

@[norm_projection] def art42Para1KeepProj : EnumerationProjection art42Para1Keep :=
  art42Para1KeepMap.statement .duty "采购人、采购代理机构"
    (decode := art42Para1KeepMap.decodeWrapped "采购人、采购代理机构" "")

@[legal_model] def art42Para1NoTamper : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 42) "1"
    "不得伪造、变造、隐匿或者销毁。").literalModel
    "禁止对采购文件实施伪造、变造、隐匿或者销毁行为。"
    "仅对应第四十二条第一款第一句后分句。"
    [.archiveNoTamperProhibition]

@[legal_model] def art42Para1NoTamperMap : EnumerationMapping art42Para1NoTamper :=
  art42Para1NoTamper.mapSingleExplicit "不得伪造、变造、隐匿或者销毁" [.archiveNoTamperProhibition]

@[norm_projection] def art42Para1NoTamperProj : EnumerationProjection art42Para1NoTamper :=
  art42Para1NoTamperMap.statement .prohibition "采购人、采购代理机构"
    (decode := art42Para1NoTamperMap.decodeExact
      "不得伪造、变造、隐匿或者销毁采购文件"
      "不得伪造、变造、隐匿或者销毁")

@[legal_model] def art42Para1Retention : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 42) "1"
    "采购文件的保存期限为从采购结束之日起至少保存十五年。").literalModel
    "规定采购文件保存期限为从采购结束之日起至少十五年。"
    "仅对应第四十二条第一款第二句。"
    [.archiveRetentionFifteenYearsDuty]

@[legal_model] def art42Para1RetentionMap : EnumerationMapping art42Para1Retention :=
  art42Para1Retention.mapSingleExplicit "采购文件的保存期限为从采购结束之日起至少保存十五年" [.archiveRetentionFifteenYearsDuty]

@[norm_projection] def art42Para1RetentionProj : EnumerationProjection art42Para1Retention :=
  art42Para1RetentionMap.statement .duty "采购人、采购代理机构"
    (proceduralTiming := some "从采购结束之日起")
    (quantityConstraint := some "至少十五年")

@[legal_model] def art42Para2 : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 42) "2"
    "采购文件包括采购活动记录、采购预算、招标文件、投标文件、评标标准、评估报告、定标文件、合同文本、验收证明、质疑答复、投诉处理决定及其他有关文件、资料。").literalModel
    "列举采购文件的法定组成范围及兜底文件资料。"
    "仅对应第四十二条第二款。"
    [.archiveScopeDef]

@[legal_model] def art42Para2Map : EnumerationMapping art42Para2 :=
  art42Para2.mapSingleExplicit "采购文件包括采购活动记录、采购预算、招标文件、投标文件、评标标准、评估报告、定标文件、合同文本、验收证明、质疑答复、投诉处理决定及其他有关文件、资料"
  [.archiveScopeDef]

@[norm_projection] def art42Para2Proj : EnumerationProjection art42Para2 :=
  art42Para2Map.statement .composition "采购文件"
    (decode := art42Para2Map.decodeWrapped "采购文件" "")

@[legal_model] def art42Para3Intro : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 42) "3"
    "采购活动记录至少应当包括下列内容：").literalModel
    "规定采购活动记录至少应当包括七项法定内容。"
    "仅对应第四十二条第三款统领句。"
    [.recordContentsIntroDuty]

@[legal_model] def art42Para3IntroMap : EnumerationMapping art42Para3Intro :=
  art42Para3Intro.mapSingleExplicit "采购活动记录至少应当包括下列内容" [.recordContentsIntroDuty]

@[norm_projection] def art42Para3IntroProj : EnumerationProjection art42Para3Intro :=
  art42Para3IntroMap.statement .duty "采购人、采购代理机构"

@[legal_model] def art42Para3Item1 : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 42) "3.1"
    "（一）采购项目类别、名称；").literalModel
    "采购活动记录法定内容第一项：采购项目类别、名称。"
    "仅对应第四十二条第三款第一项。"
    [.recordCategoryNameDuty]

@[legal_model] def art42Para3Item1Map : EnumerationMapping art42Para3Item1 :=
  art42Para3Item1.mapSingleExplicit "（一）采购项目类别、名称" [.recordCategoryNameDuty]

@[norm_projection] def art42Para3Item1Proj : EnumerationProjection art42Para3Item1 :=
  art42Para3Item1Map.statement .duty "采购人、采购代理机构"
    (decode := art42Para3Item1Map.decodeExact
      "采购活动记录应当包括采购项目类别、名称"
      "（一）采购项目类别、名称")

@[legal_model] def art42Para3Item2 : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 42) "3.2"
    "（二）采购项目预算、资金构成和合同价格；").literalModel
    "采购活动记录法定内容第二项：采购项目预算、资金构成和合同价格。"
    "仅对应第四十二条第三款第二项。"
    [.recordBudgetPriceDuty]

@[legal_model] def art42Para3Item2Map : EnumerationMapping art42Para3Item2 :=
  art42Para3Item2.mapSingleExplicit "（二）采购项目预算、资金构成和合同价格" [.recordBudgetPriceDuty]

@[norm_projection] def art42Para3Item2Proj : EnumerationProjection art42Para3Item2 :=
  art42Para3Item2Map.statement .duty "采购人、采购代理机构"
    (decode := art42Para3Item2Map.decodeExact
      "采购活动记录应当包括采购项目预算、资金构成和合同价格"
      "（二）采购项目预算、资金构成和合同价格")

@[legal_model] def art42Para3Item3 : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 42) "3.3"
    "（三）采购方式，采用公开招标以外的采购方式的，应当载明原因；").literalModel
    "采购活动记录法定内容第三项：采购方式及非公开招标方式原因。"
    "仅对应第四十二条第三款第三项。"
    [.recordMethodAndReasonDuty]

@[legal_model] def art42Para3Item3Map : EnumerationMapping art42Para3Item3 :=
  art42Para3Item3.mapSingleExplicit "（三）采购方式，采用公开招标以外的采购方式的，应当载明原因" [.recordMethodAndReasonDuty]

@[norm_projection] def art42Para3Item3Proj : EnumerationProjection art42Para3Item3 :=
  art42Para3Item3Map.statement .duty "采购人、采购代理机构"
    (decode := art42Para3Item3Map.decodeExact
      "采购活动记录应当包括采购方式，采用公开招标以外的采购方式的，应当载明原因"
      "（三）采购方式，采用公开招标以外的采购方式的，应当载明原因")

@[legal_model] def art42Para3Item4 : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 42) "3.4"
    "（四）邀请和选择供应商的条件及原因；").literalModel
    "采购活动记录法定内容第四项：邀请和选择供应商的条件及原因。"
    "仅对应第四十二条第三款第四项。"
    [.recordSupplierSelectionDuty]

@[legal_model] def art42Para3Item4Map : EnumerationMapping art42Para3Item4 :=
  art42Para3Item4.mapSingleExplicit "（四）邀请和选择供应商的条件及原因" [.recordSupplierSelectionDuty]

@[norm_projection] def art42Para3Item4Proj : EnumerationProjection art42Para3Item4 :=
  art42Para3Item4Map.statement .duty "采购人、采购代理机构"
    (decode := art42Para3Item4Map.decodeExact
      "采购活动记录应当包括邀请和选择供应商的条件及原因"
      "（四）邀请和选择供应商的条件及原因")

@[legal_model] def art42Para3Item5 : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 42) "3.5"
    "（五）评标标准及确定中标人的原因；").literalModel
    "采购活动记录法定内容第五项：评标标准及确定中标人的原因。"
    "仅对应第四十二条第三款第五项。"
    [.recordEvalAndAwardReasonDuty]

@[legal_model] def art42Para3Item5Map : EnumerationMapping art42Para3Item5 :=
  art42Para3Item5.mapSingleExplicit "（五）评标标准及确定中标人的原因" [.recordEvalAndAwardReasonDuty]

@[norm_projection] def art42Para3Item5Proj : EnumerationProjection art42Para3Item5 :=
  art42Para3Item5Map.statement .duty "采购人、采购代理机构"
    (decode := art42Para3Item5Map.decodeExact
      "采购活动记录应当包括评标标准及确定中标人的原因"
      "（五）评标标准及确定中标人的原因")

@[legal_model] def art42Para3Item6 : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 42) "3.6"
    "（六）废标的原因；").literalModel
    "采购活动记录法定内容第六项：废标的原因。"
    "仅对应第四十二条第三款第六项。"
    [.recordAbandonReasonDuty]

@[legal_model] def art42Para3Item6Map : EnumerationMapping art42Para3Item6 :=
  art42Para3Item6.mapSingleExplicit "（六）废标的原因" [.recordAbandonReasonDuty]

@[norm_projection] def art42Para3Item6Proj : EnumerationProjection art42Para3Item6 :=
  art42Para3Item6Map.statement .duty "采购人、采购代理机构"
    (decode := art42Para3Item6Map.decodeExact
      "采购活动记录应当包括废标的原因"
      "（六）废标的原因")

@[legal_model] def art42Para3Item7 : LegalModel (List ProcurementProcedureClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 42) "3.7"
    "（七）采用招标以外采购方式的相应记载。").literalModel
    "采购活动记录法定内容第七项：采用招标以外采购方式的相应记载。"
    "仅对应第四十二条第三款第七项。"
    [.recordNonTenderNotesDuty]

@[legal_model] def art42Para3Item7Map : EnumerationMapping art42Para3Item7 :=
  art42Para3Item7.mapSingleExplicit "（七）采用招标以外采购方式的相应记载" [.recordNonTenderNotesDuty]

@[norm_projection] def art42Para3Item7Proj : EnumerationProjection art42Para3Item7 :=
  art42Para3Item7Map.statement .duty "采购人、采购代理机构"
    (decode := art42Para3Item7Map.decodeExact
      "采购活动记录应当包括采用招标以外采购方式的相应记载"
      "（七）采用招标以外采购方式的相应记载")

end CnLaw.Semantics.Economic.GovernmentProcurement.NormVerifyCh3To4
