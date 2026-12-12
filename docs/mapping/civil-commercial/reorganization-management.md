## 重整期间谁行使财产管理和营业经营职权？

[《中华人民共和国企业破产法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html)（2006 年 8 月 27 日通过，2007 年 6 月 1 日起施行）第 72 至 74 条对应 `corpus/enterprise_bankruptcy_law.md` 和 `CnLaw.Semantics.ReorganizationManagement`。`provisions_live` 核对四处款位。以法院裁定债务人重整之日起至重整程序终止为重整期间，期间外 `allocate` 返回 `none`（`outside_iff`）。

- 第 73 条第 1、2 款。债务人申请且法院批准自行管理的决定仍有效时，债务人在管理人监督下行使上述职权。此前已依法接管财产和营业事务的管理人应向债务人移交两者。未接管时也可自行管理，无此移交义务（`supervised_iff`、`approval_contrast`）。
- 第 74 条。未申请、待批、被拒或自行管理已终止时，按管理人负责管理的情形处理。管理人可聘任债务人的经营管理人员负责营业事务。名单可为空，任意替换名单均不改变职权、监督或移交义务（`administrator_iff`、`appointments_preserve_authority`）。

[《全国法院民商事审判工作会议纪要》第 111 点](https://www.court.gov.cn/zixun/xiangqing/199691.html)仅作实务参照，限定职权范围并区分自行管理终止与重整程序终止。期间、申请状态、接管及人员身份须外部核定。模型不预测审批，不裁断第 28 条聘用必要工作人员的许可问题，也不从第 74 条名单清空推断劳动关系终止。
