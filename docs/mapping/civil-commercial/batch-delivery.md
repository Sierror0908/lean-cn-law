## 分批交付中买受人的解除范围（`CnLaw/Semantics/CivilCommercial/Contracts/BatchDelivery.lean`）

[《民法典》第 633 条第 1 至 3 款](https://www.yunfu.gov.cn/yfwgdlt/attachment/0/23/23458/1408572.pdf#page=126)（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行），语料见 `corpus/civil_code_contracts.md`。限定分批交付买卖中出卖人对指定一批不交付或交付不符合约定，按合同批序从 1 编号。少于两批、批号越界或该批交付符合约定时，本模型返回空列表（`excluded`）。

| 条款 | 买受人可解除的范围 | 证明 |
| --- | --- | --- |
| 第 1 款 | 违约致该批合同目的不能实现，可就该批解除。 | `single_iff` |
| 第 2 款 | 确有后续批次且该违约致之后各批的交付均不能实现合同目的，可及该批及之后各批。无须另证该批自身目的落空。 | `laterLost_iff`、`independent_suffix`、`last_no_suffix`、`surviving_later_blocks` |
| 第 3 款 | 买受人已就该批解除且该批与其他各批相互依存，可及已交付和未交付的全部批次。本模型中仅此路径可回溯此前批次。 | `earlier_iff`、`all_batches` |

共四批，第 2 批违约。仅该批目的落空时可解第 2 批。若第 3、4 批的交付也失去目的，可解第 2 至 4 批。仅有相互依存仍不能回溯已交付的第 1 批。已就第 2 批解除且各批相互依存时，可及第 1 至 4 批（`four_batches`）。

因果关系、目的落空、解除生效和相互依存均由外部认定。`covered` 列出各款可覆盖批次的并集（`mem_covered`），不推导任意拆分行权或自动解除。一般程序及后果见 `ContractTermination`。
