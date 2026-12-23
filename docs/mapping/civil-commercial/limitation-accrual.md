## 未约定履行期限、撤销合同、不当得利与无因管理的时效起算

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.LimitationAccrual`，命名空间 `CnLaw.Semantics.LimitationAccrual`。

[最高人民法院关于审理民事案件适用诉讼时效制度若干问题的规定](https://www.court.gov.cn/zixun/xiangqing/282621.html)第4至7条，2020年12月23日修正，修正文本自2021年1月1日起施行。模型定位起算事由发生日，个案适用版本另核。

| 条款 | 核验范围与边界 | 定理 |
| --- | --- | --- |
| 日期输入 | 缺失日期或无效公历日期不产生起点。 | `checked_iff`、`checked_none` |
| 4 | 未约定履行期限时，先核能否依法确定。能确定而届满日缺证时保留未定。不能确定时，首次主张即明确拒绝的取拒绝日，否则取宽限期届满日。拒绝事实不明不默认走宽限期。 | `performance_iff`、`performance_none`、`no_fallback` |
| 5(1) | 撤销权人请求撤销合同时适用除斥期间。对方未提出诉讼时效抗辩时，仍适用除斥期间。若提出该抗辩，法院不予支持。 | `avoidance_components`、`raised_defence`、`no_defence` |
| 5(2) | 合同被撤销后，返还财产与赔偿损失的请求权均取撤销日。提出撤销请求不能代替实际撤销。 | `after_avoidance_iff`、`after_avoidance_none` |
| 第6、7条认知日 | 逐项分开核实实际知悉和应知，已查明且日期有效时取较早者。不能排除更早应知日时，不采用实际知悉日。 | `first_unresolved`、`first_single`、`first_pair`、`actual_alone_insufficient` |
| 6, 7 | 返还不当得利须知悉得利事实和对方。管理人须等管理结束且知悉本人。本人因不当管理请求赔偿须知悉管理人和损害。各组取两日中较晚者，同日亦可。 | `joint_none`、`joint_exact`、`joint_later`、`joint_models` |
| 第6、7条日期对照 | 本人于2024年2月29日已知悉两项事实。管理人早已知悉本人，管理于3月1日结束。两者起点相差一日。2023年2月29日则为非法输入。 | `different_starts` |
| 法源定位 | 分别核对第5条和第7条各自两款及其他起算规则。 | `provision_locations` |

知悉日均取经认定最早知道或应当知道相应事实之日。应知对起点的影响尚不能确定时不得径填实际知悉日。管理人一侧只限必要管理费用和赔偿损失。期间首日是否计入、届满、中止和中断另核。
