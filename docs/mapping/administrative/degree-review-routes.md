---

## 学位法第37、39至41条 · 学位决定前的程序与两类复核

[法律原文](https://szeb.sz.gov.cn/home/jyfw/fwxx/fwgx/content/post_11573738.html)（cn_04_079），2024-04-26 通过，2025-01-01 施行，2026-12-16 核对。

模块与命名空间 `CnLaw.Semantics.Administrative.Degree.ReviewRoutes`。

| 条文与证明 | 前提、结论与边界 | 定理 |
| --- | --- | --- |
| [37](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L42) | 攻读该学位期间，已认定的论文或实践成果学术不端、非法取得入学资格或毕业证书、依法不应授予的其他严重违法行为，任一项加相应的学位评定委员会决议支持不授予或撤销。决议待查时，已认定一项也不能单独得出结论。 | `basis_iff`、`missing_resolution`、`alternative_ground` |
| [39](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L76) | 拟不授予或撤销时，授予单位须告知决定内容、事实、理由、依据，听取陈述和申辩。即使第37条依据齐备，未听取申辩仍缺程序要件。 | `process_iff`、`resolution_cannot_replace_hearing`、`incomplete_basis_notice` |
| [40](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L116) | 学位申请人对相关学术组织或人员作出的学术评价结论有异议，可向授予单位申请学术复核。 | `academic_route_iff` |
| [41](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L121) | 申请人或获得者不服不受理、不授予、撤销等行为，可申请单位复核或依法请求有关机关处理。单有获得者身份并不产生第40条申请人资格。对评价和行为的异议可并存。 | `act_routes_iff`、`holder_alone`、`distinct_objections` |
| [41](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L151) | 第2款核对受理、复核、决定的日序及受理起三十日上限。 | `act_window_iff` |
| [40](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L165) | 学术复核还须重新组织专家。时限满足、专家重组情况待查时，合并结果仍待定。 | `academic_check_iff`、`experts_independent` |
| [41](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L182) | 两类单位复核在受理后第30个计入日作出决定仍在期限内。仅复核及时而决定逾期，两类均不通过。 | `thirtieth_day`、`late_decision` |
| [40](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L193) | 提交早于受理时，从提交起算会错判届满日。若复核早于受理或决定早于复核，两类记录均不通过。 | `earlier_filing`、`reversed_records` |

主体、事由认定、是否提出异议和每一步程序事实分别核定，待查保留三值。第37条仅核对本条实体依据和决议，第39条另查拟决定阶段。第38条违法授予、颁证后的证书效力不在本题。

时间核验只用于授予单位已受理并作出决定的案件。日序按同一法定计时口径给出，起算、顺延、同日先后另核。第40条复核办法由单位制定，原文明确该条复核决定为最终决定。本题不将其推广到第41条，不判断其他救济是否受限，不给有关机关处理另设三十日期限。参见[教育部公开说明](https://qspfw.moe.gov.cn/html/edudoc/20240528/21774.html)。
