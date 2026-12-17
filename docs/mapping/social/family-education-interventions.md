---

## 家庭教育促进法第43、48至52条 · 学校响应、督促指导与机构责任

[法律原文](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5e7f62e58b53493da4a434e840eef947.html)（cn_06_028），2021-10-23 通过，2022-01-01 施行，2026-12-16 核对。

模块与命名空间 `CnLaw.Semantics.Social.FamilyEducation.Interventions`。

| 条文与证明 | 前提、结论与边界 | 定理 |
| --- | --- | --- |
| [43](../../../CnLaw/Semantics/Social/FamilyEducation/Interventions.lean#L33) | 中小学校发现未成年学生严重违纪，须及时制止、管教、告知父母或其他监护人并提供针对性指导。发现不良行为或严重不良行为则依有关法律处理，两类触发可并存。 | `school_duties_iff`、`school_distinctions` |
| [48](../../../CnLaw/Semantics/Social/FamilyEducation/Interventions.lean#L63) | 第1款所列单位发现父母或其他监护人拒绝、怠于履行家庭教育责任或非法阻碍其他监护人实施家庭教育，须批评教育、劝诫制止。必要时还须督促接受指导。必要性未明不影响基本义务。 | `basic_duty_iff`、`urging_iff`、`obstruction_alone` |
| [48](../../../CnLaw/Semantics/Social/FamilyEducation/Interventions.lean#L91) | 第2款要求依法委托且有关单位发现受托人不依法履行家庭教育责任。适用同样措施，不要求先证明监护人自己失职。 | `CnLaw.Semantics.Social.FamilyEducation.Interventions.entrusted_iff`、`entrusted_independent` |
| [49](../../../CnLaw/Semantics/Social/FamilyEducation/Interventions.lean#L120) | 限公安机关、检察院、法院办案中发现严重不良行为、实施犯罪行为，或父母等监护人不正确实施家庭教育侵害未成年人合法权益。单有一般不良行为不足，侵害未明时保留待定。 | `case_ground_iff`、`outside_case`、`educational_harm`、`misconduct_levels` |
| [50](../../../CnLaw/Semantics/Social/FamilyEducation/Interventions.lean#L163) | 负有职责的政府部门、机构不履职、存在列举的经费违法或其他滥权、失职、徇私舞弊，触发上级机关或主管单位责令限期改正。严重时另依法处分直接负责的主管人员和其他直接责任人员。 | `public_discipline_iff`、`funds_alone` |
| [51](../../../CnLaw/Semantics/Social/FamilyEducation/Interventions.lean#L185) | 所列指导机构、学校等违反本法，不履行或不正确履行指导服务职责，主管部门责令限期改正。情节严重性待查时，人员处分条件待定。 | `guidance_discipline_iff`、`correction_before_severity` |
| [52](../../../CnLaw/Semantics/Social/FamilyEducation/Interventions.lean#L218) | 家庭教育服务机构有任一项情形，主管部门责令限期改正。拒不改正或情节严重时，进入停业整顿、吊销营业执照或者撤销登记的处理层次。仍须具备基础事由。 | `service_correction_iff`、`CnLaw.Semantics.Social.FamilyEducation.Interventions.escalation_iff`、`service_alternatives` |

主体、单位与未成年人的联系、各自发现的事实、违法性、因果关系、必要性和严重程度均由外部核定。行为分类参照[预防未成年人犯罪法第28、38条](https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2021/art_9e4015c0908a45d1ae98d0bc6bc95899.html)。第48条的督促与第49条的责令分别处理。第49条只给出法定事实基础，训诫须根据情况，责令接受指导是权限。法院制发指导令另见[最高人民法院、全国妇联意见第4点](https://www.court.gov.cn/fabu/xiangqing/401692.html)，不将法院的条件移给公安、检察机关。

第50至52条先按各条主体身份分别核查。第52条第2项涉及超范围经营或虚假、引人误解宣传及不良后果，整体作为外部认定，不在此裁断修饰范围。未选择具体处分或行政处理措施，未推定已经作出决定。
