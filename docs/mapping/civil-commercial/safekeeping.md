## 民法典保管合同（`CnLaw/Semantics/CivilCommercial/Contracts/Safekeeping.lean`）

[《中华人民共和国民法典》](https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_20cf1a2e1b854924b5caa744c8045d1f.html)（2020年5月28日通过，2021年1月1日起施行），对照 `corpus/civil_code_contracts.md`。以有效保管合同为前提，排除第893条未告知致损等独立事由。

| 条文 | 输入与结论 | 证明 |
|---|---|---|
| 第889条两款、第510条 | `feeFen` 以分计。没有约定或约定不明时，先看补充协议，不能达成再按相关条款或交易习惯确定。用零表示明确无偿，三步穷尽仍不能确定才视为无偿。未核实的资料不能当作穷尽。 | `agreed_priority`、`supplement_priority`、`terms_or_default`、`gratuitous_iff` |
| 第897条 | `liability` 限保管期内因保管不善造成毁损或灭失，缺一则不作判断。无偿且保管人对无故意、无重大过失两项均举证成功才免责。固定事故和举证结果，从法定无偿改为任意正额约定，恰在上述范围内且两项均证明时改变责任。 | `outside_iff`、`exempt_iff`、`liable_iff`、`fee_switch_iff` |
| 第898条 | 货币、有价证券或其他贵重物品应由寄存人声明，保管人验收或者封存。`assess` 仅在应赔且贵重物品未声明时标记可按一般物品赔偿，声明不改变第897条的责任判断。验收、封存履行情况与估价另行认定。 | `item_independent`、`ordinary_option_iff`、`ordinary_negligence_example` |
