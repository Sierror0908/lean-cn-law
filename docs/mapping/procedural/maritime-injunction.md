---

## 海事诉讼特别程序法第51–58、60条 · 海事强制令

[法律原文](https://www.sh.msa.gov.cn/flfg/88248.jhtml) · `cn_09_005` · 核对日期 2026-12-16

模块 `CnLaw.Semantics.Procedural.Maritime.Injunction`，命名空间 `CnLaw.Semantics.Maritime.Injunction`。

1999-12-25通过，2000-07-01施行。对照[法释〔2003〕3号](https://www.njhsfy.gov.cn/zh/culture/detail/id/330.html)第41–46条。固定同一海事请求，按程序阶段核对。仅在起诉及仲裁前讨论第52、53条，已由外国法院受理或提交仲裁的另核第41条。第61条执行后本案诉讼另论。适格主体、事实和法律评价由外部核定，证据待查保留未定。

时限输入采用已经核定事件先后、期间起算、休假日等调整的法定用时。分钟精度的上限不向下截断。另核适用解释所涉文书、执行、异议不成立时的书面通知、返还担保及索赔管辖。未涉第59条罚则。

| 条文与证明 | 结论和边界 | 定理 |
| --- | --- | --- |
| [51](../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L34) | 海事请求人为保护合法权益所求的措施可以要求被请求人作为或不作为。 | `direction_iff` |
| [52](../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L61) | 诉前须有海事纠纷发生地连接点。约定管辖不能补足。 | `CnLaw.Semantics.Maritime.Injunction.wrong_place` |
| [53](../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L57) | 改变诉讼管辖协议和仲裁协议事实不改变该项地点判断。 | `agreements_neutral` |
| [54](../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L76) | 向海事法院书面申请，载明理由并附有关证据。只核形式。 | `CnLaw.Semantics.Maritime.Injunction.application_iff` |
| [55](../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L134) | 法院可以责令担保。已责令且确定未按要求提供方触发本条驳回，仍可履行时保留未定。 | `CnLaw.Semantics.Maritime.Injunction.security_iff`、`discretionary_security` |
| [56](../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L112) | 具体海事请求、违法或违约需要纠正、紧急且延误将造成或扩大损害须同时满足。 | `conditions_iff`、`breach_and_worsening` |
| [57](../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L157) | 明确不符实体条件或已触发第55条均应驳回。反向不推定签发。接受申请后48小时即2880分钟内裁定。 | `rejection_iff`、`security_overrides`、`minute_boundary` |
| [58](../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L192) | 当事人不服，收到裁定书后五日内可申请一次，法院收到复议申请后五日内决定。分开校验，不推定受理。作出强制令应立即执行，复议不停止执行。利害关系人异议经审查成立才触发该项撤销。 | `first_only`、`CnLaw.Semantics.Maritime.Injunction.separate_clocks`、`no_stay`、`objection_not_enough` |
| [60](../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L239) | 被请求人或利害关系人因错误申请受有损失，可触发赔偿。撤销不直接证明错误及因果损失。 | `CnLaw.Semantics.Maritime.Injunction.compensation_iff`、`revocation_distinct` |
