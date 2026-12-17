# 对外转让份额，可以把两人的通知天数平均吗？

[《中华人民共和国合伙企业法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_28f19c7b1d204e69a131292d0b793078.html)（2006-08-27 修订，2007-06-01 施行）。按第60条，先查第三章专门规定。第69条的主体是有限合伙企业，第70至73条只查其中的有限合伙人。分配方案以有利润及受益人为前提，按同一合伙人名册去重。

Lean · `CnLaw.Semantics.CivilCommercial.Partnership.LimitedPartnerTerms`

| 条号与证明 | 命题 | 定理 |
|---|---|---|
| [69](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L50) | 全部利润给部分合伙人且无另约才触发本条禁止 | `profit_bar_iff` |
| [69](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L63) | 给 n+1 人中的 n 人分配，另约或只分部分利润均改变判断 | `profit_scope` |
| [69](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L69) | 受益人数为零或超总数时部分合伙人条件待核 | `malformed_profit_tally` |
| [70](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L107) | 同本企业交易无另约适用默认许可，有另约时按约核准。第71、72条共用这项判断 | `CnLaw.Semantics.CivilCommercial.Partnership.LimitedPartnerTerms.permission_iff` |
| [70](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L114) | 无法确认是否另约时保留待定 | `uncertain_clause` |
| [71](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L134) | 自营或合作经营竞争业务，按该方式的条款核验 | `competition_iff` |
| [70](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L141) | 交易条款单独变化不影响竞争和出质 | `trade_terms_independent` |
| [72](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L144) | 出质条款单独变化不影响交易和竞争 | `pledge_terms_independent` |
| [72](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L149) | 将出质另约条件满足与明确受限对照，并与第70、71条独立判断 | `mixed_terms` |
| [73](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L178) | 已通知且提前至少30日 | `CnLaw.Semantics.CivilCommercial.Partnership.LimitedPartnerTerms.timely_iff` |
| [73](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L200) | 依约、非空且完整的记录、逐人达标缺一不可 | `CnLaw.Semantics.CivilCommercial.Partnership.LimitedPartnerTerms.transfer_iff` |
| [73](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L208) | 31日与30日通过，31日与29日不通过 | `transfer_days` |
| [73](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L214) | 日数不明、明确未通知和空表区分 | `missing_vs_no_notice` |
| [73](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L219) | 名册未齐仍保留已知迟延 | `incomplete_register` |
| [73](../../../CnLaw/Semantics/CivilCommercial/Partnership/LimitedPartnerTerms.lean#L224) | 已知违反协议无法由通知补正 | `notice_cannot_cure` |

第70条限同本企业交易，第71条限竞争业务，第72条限本企业财产份额出质。没有竞争行为时第二项也不成立，不能据此推定禁止。另约是否有效及适用结果由外部认定。各项许可均不推出代表权、质权设立或合同有效。

第73条只核自愿向合伙人以外的人转让。对每位其他合伙人填一行，未通知也应列明。输入依法核定的提前日数，当日或事后通知计零。记录不全仅说明证据不足。未判断协议缺漏的补充解释、优先购买、离婚分割、强制执行和通知瑕疵的法律后果。
