## 普通客运中的旅客伤亡、随身物品与托运行李（`CnLaw/Semantics/CivilCommercial/Contracts/PassengerLiability.lean`）

[《中华人民共和国民法典》](https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_20cf1a2e1b854924b5caa744c8045d1f.html)（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）第 823、824 条。按第 11 条限定为无其他法律特别规定优先的普通客运。`sources_live` 核对 `corpus/civil_code_contracts.md` 所生成骨架中四款的有效状态。旅客资格、因果关系、举证结果和过错均由外部认定。

| 条款 | 判断边界 | 定理 |
|---|---|---|
| 第 823 条第 1、2 款 | 按照规定免票、持优待票、经承运人许可搭乘的无票旅客与全票旅客同受保护。运输过程中发生伤亡，除自身健康原因致害或承运人证明旅客故意、重大过失致害外，承运人应赔。一般过失或仅指称故意均不足免责。 | `same_as_full`、`personal_iff`、`exception_iff` |
| 第 824 条第 1 款 | 随身物品在运输过程中毁损、灭失，还须承运人有过错。 | `compensate_iff`、`no_award_iff` |
| 第 824 条第 2 款 | 托运行李毁损、灭失即转货运规则，责任期间和赔偿另核。 | `freight_iff` |

按规定免票的旅客途中受伤并摔坏随身电脑。无人身免责事由且承运人无过错时，承运人须赔偿伤害，电脑损失不能依第 824 条第 1 款获赔（`personal_only_iff`、`laptop_result`）。模型不判断其他请求权或赔偿金额，也不对未列身份作反面推论。
