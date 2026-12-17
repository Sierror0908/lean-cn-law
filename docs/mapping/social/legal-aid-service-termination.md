## 法律援助期间的失职、终止事由、报告和投诉

[《中华人民共和国法律援助法》](https://www.shanghai.gov.cn/zjfcgj/20250919/55e60eb8ae9a44e9b8ed7d9f71392ce5.html)（2021-08-20 通过，2022-01-01 施行，`cn_06_027`）。模块及命名空间 `CnLaw.Semantics.Social.LegalAid.ServiceTermination`。

| 法条与证明 | 事实与结论 | 定理 |
| --- | --- | --- |
| [第46条](../../../CnLaw/Semantics/Social/LegalAid/ServiceTermination.lean#L46) | 接受指派后无正当理由拒绝、拖延或终止服务即违反第一款。停办已证实、理由未明时保留待定。 | `interruption_iff`, `reason_open` |
| [第47条](../../../CnLaw/Semantics/Social/LegalAid/ServiceTermination.lean#L67) | 相关情况须如实陈述，及时交证并协助配合。交证迟延与第48条八项事由均排除可并存。 | `CnLaw.Semantics.Social.LegalAid.ServiceTermination.cooperation_iff`, `late_materials_alone` |
| [第48条](../../../CnLaw/Semantics/Social/LegalAid/ServiceTermination.lean#L116) | 八项任一项足以触发机构作出终止决定的义务。仅兜底项未查清时仍待定。 | `CnLaw.Semantics.Social.LegalAid.ServiceTermination.decision_iff`, `residual_open` |
| [第48条](../../../CnLaw/Semantics/Social/LegalAid/ServiceTermination.lean#L126) | 经济变化致失格才满足第四项。第七项须本人有正当理由请求。其余事由均排除时，缺项决定结果。 | `lost_eligibility_suffices`, `means_change_only`, `request_only` |
| [第48条](../../../CnLaw/Semantics/Social/LegalAid/ServiceTermination.lean#L168) | 发现法定事由而未及时报告构成缺口。已自行委托代理人但承办人员尚未发现时，两项义务不同步。 | `missed_report_iff`, `undiscovered_retainer` |
| [第55条](../../../CnLaw/Semantics/Social/LegalAid/ServiceTermination.lean#L192) | 机构或人员任一方失职，受援人即有投诉与请求更换人员两项依据。人员无故拖延足以触发。 | `remedies_iff`, `delay_suffices`, `agency_alone` |
| [第56条](../../../CnLaw/Semantics/Social/LegalAid/ServiceTermination.lean#L217) | 接到投诉后，未按规定办理或未及时告知结果均构成缺口。接收待查、办理缺失时结论待定。 | `complaint_lapse_iff`, `CnLaw.Semantics.Social.LegalAid.ServiceTermination.missing_notice`, `CnLaw.Semantics.Social.LegalAid.ServiceTermination.receipt_unknown` |

一次只核同一案件。第46条第一款限已经接受指派的法律援助人员，第47条限三项义务均到履行阶段。第48条第二项整体输入，外部核定故意隐瞒相关重要事实或提供虚假证据的法律评价。第四项的失格须系经济变化所致，其他法律法规中的事由单独核实。正当理由、失职及及时性均依个案查明。未核实保留待定，报告、决定和送达的实际发生另核。

对照[《办理法律援助案件程序规定》](https://www.chinalaw.gov.cn/policyManager/attach/downloadFile?realfilename=1e45c901c80749e6a55392c4d469f5be-2023-07-30.pdf#page=12)第37–39条。请求更换不直接产生更换结果，证据、审查决定、另行指派及终止文书都在模型之外。受援人了解进度的权利不以失职为前提。[《法律援助投诉处理办法》](https://www.moj.gov.cn/pub/sfbgw/zwfw/zwfwbszn/bsznflyz/202604/t20260417_533991.html)第3条还涵盖申请人、利害关系人等对涉嫌失职的投诉。第55条结论未成立不能据以拒绝受理。第56条只核收到投诉后已到评价阶段的办理与告知，不判断管辖、受理或建制义务。示例均为合成输入，未作独立 Norm 对照。
