## 免费服务、读者隐私与责任分流

[《中华人民共和国公共图书馆法》](https://zwgk.mct.gov.cn/zfxxgkml/zcfg/fl/202012/t20201204_905426.html)（2018-10-26 施行，`cn_04_067`）。模块 `CnLaw.Semantics.Administrative.PublicLibrary.ReaderRights`，命名空间 `CnLaw.Semantics.PublicLibrary.ReaderRights`。

| 条款 | 事实与法律效果 | 证明 |
| --- | --- | --- |
| 33(2) | 查询借阅、公共空间、第三项活动与其他国家规定分别取证。仅剩国家依据待查时保留未定。 | `free_iff`、`other_basis` |
| 43 | 借阅信息独立受保护。未出售且其他提供行为的违法性待核，不能确认违反禁令。 | `prohibited_iff`、`loan_record` |
| 44(2) | 破坏或扰序使工作人员有权干预。图书馆停止服务还须劝阻、制止无效。 | `stop_iff`、`intervention_not_enough` |
| 50(2) | 应免费的公共空间变相收费即可触发价格主管部门处理。 | `price_iff`、`disguised_space_charge` |
| 50 | 第一款第二项出售借阅信息接入文化主管部门。第三款另查直接责任身份，不能仅凭存在违规推定。 | `direct_iff`、`sold_loan_record` |
| 53 | 损坏和超期各自须造成损害。单纯超期未还不能推出第44条的停止服务权。 | `harm_iff`、`overdue_only`、`unrelated_harm` |

以同一公共图书馆及其工作人员向公众提供服务为背景，按单个事件核验。第33条第2款第3项的活动性质由外部核定。[公共文化服务保障法](https://wglj.jiyuan.gov.cn/14204/15220/19023/19035/t992668.html)第31条的一般免费或优惠规则不能将本法明确的免费服务改成优惠收费。未命中免费项也不推定可以收费。

[个人信息保护法](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_04a0f1fb5df244e39688fd5372623a8d.html)第13、23条等适用条件另核。第50条仅跟踪第一款第二项和第二款的责令改正、没收违法所得入口及相关人员责任。未判断其他项、处罚竞合、民事抗辩或金额。
