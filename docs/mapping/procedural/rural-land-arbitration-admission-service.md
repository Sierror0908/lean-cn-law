---

## 农村土地承包经营纠纷调解仲裁法第20–24条 · 受理与通知

[法律原文](https://xxgk.qinshui.gov.cn/xzf/qszrzyj/fdzdgknr/gzdt/202312/t20231208_1900079.shtml) · `cn_09_008` · 核对日期 2026-12-16

模块 `CnLaw.Semantics.Procedural.RuralLandArbitration.AdmissionService`，命名空间 `CnLaw.Semantics.RuralLandArbitration.AdmissionService`。

2009-06-27通过，2010-01-01施行。对照同日施行的[农村土地承包经营纠纷仲裁规则](https://www.forestry.gov.cn/c/www/gkbmgz/300092.jhtml)第16、58条。限同一纠纷和同一委员会。事实未查明保留待定。第2条范围、时效、送达方式、文书齐备、实际先后及统一工作日历由外部核定，起日不计，当日起点后完成计0。受理通知书、规则、仲裁员名册均须送达，被申请人另有申请书副本。

**待复核的起算差异**　规则第16条将双方送达都系于收到申请，法第24条将被申请人送达系于受理。规则对被申请人的期限是否属于更紧的操作要求，留待法学复核。两个计算结果都不直接判定送达效力。答辩、开庭及反请求另核。

| 条文与证明 | 结论和边界 | 定理 |
| --- | --- | --- |
| [20](../../../CnLaw/Semantics/Procedural/RuralLandArbitration/AdmissionService.lean#L57) | 直接利害关系、明确被申请人、具体请求及事实理由、属于受理范围须齐备。已查缺项与未查明分开。 | `CnLaw.Semantics.RuralLandArbitration.AdmissionService.qualification_iff`、`uncertain_scope` |
| [21](../../../CnLaw/Semantics/Procedural/RuralLandArbitration/AdmissionService.lean#L85) | 第2款口头申请以书面确有困难为前提。另查笔录、核实以及核实后签名、盖章或按指印。手续欠缺不直接代替第20条判断。 | `oral_complete_iff`、`fingerprint_after_check` |
| [22](../../../CnLaw/Semantics/Procedural/RuralLandArbitration/AdmissionService.lean#L133) | 不符合条件、法院已受理、依法另由其他机构处理、已有生效处理任一成立即分流。仅起诉不能代替法院受理。 | `CnLaw.Semantics.RuralLandArbitration.AdmissionService.refusal_iff`、`CnLaw.Semantics.RuralLandArbitration.AdmissionService.acceptance_iff`、`refusal_becomes_termination`、`court_bar`、`pending_court_record` |
| [23](../../../CnLaw/Semantics/Procedural/RuralLandArbitration/AdmissionService.lean#L187) | 不予受理自收件起，终止自发现起，均须五个工作日内书面通知申请人并说明理由。反序以负值标识，所需起点待查且其他项满足则待定。 | `CnLaw.Semantics.RuralLandArbitration.AdmissionService.termination_iff`、`CnLaw.Semantics.RuralLandArbitration.AdmissionService.refusal_notice_iff`、`missing_start`、`adverse_boundaries` |
| [24](../../../CnLaw/Semantics/Procedural/RuralLandArbitration/AdmissionService.lean#L226) | 收件至受理用 L 个工作日，受理至送达用 D 个。申请人按法第23条看 L+D，被申请人依法看 D、依规则看 L+D。差异恰在 D ≤ 5 < L+D，例 L=1、D=5。分开送达分别代入。 | `CnLaw.Semantics.RuralLandArbitration.AdmissionService.divergence_iff`、`rule_implies_statute`、`aligned_on_receipt`、`respondent_endpoints` |
