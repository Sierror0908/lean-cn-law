## 海南自由贸易港“一线放开、二线管住”：哪些货物免关税、哪些基金不可自主减免？

[模型](../../../CnLaw/Semantics/Economic/HainanFreeTradePort/TradeAndCustomsTax.lean)按全国人大常委会 2021 年 6 月 10 日通过并公布施行的[《中华人民共和国海南自由贸易港法》](http://www.npc.gov.cn/npc/c2/c30834/202106/t20210610_311889.html)（`cn_05_062`，与仓库固定镜像 `lexifina/china-law@8cfb75cf` 逐字核对一致，无异文）建模，并核对配套规范《关于海南自由贸易港货物进出“一线”、“二线”及在岛内流通税收政策的通知》（财关税〔2025〕12 号）、海关总署公告 2025 年第 158 号（加工增值免关税税收征管暂行办法）与海关总署公告 2025 年第 172 号（进口货物海关径予放行管理规定）。[登记分片](../../../data/semantic_coverage/hainan-ftp-trade-customs-tax.json)登记本法第 13、14、16、26、28、29 条（首次语义登记）。

金额以人民币整数分（`Nat`）计。料件总价或门槛分母为零时，`meetsValueAddedRatio` 返回 `none`，否则以整数交叉相乘精确判定是否达标。`secondLineGoodsTax` 先判断企业资格。非鼓励类产业企业生产的货物按进口征税，鼓励类产业企业生产的不含进口料件货物免征关税。仅鼓励类产业企业生产的含进口料件货物需计算比例，此时才可能返回 `none`。

| 条文 | 核心规范与判定边界 | Lean 证明 |
|---|---|---|
| 第 13 条第 1 款 | 境外与海南自由贸易港之间（“一线”），货物、物品原则上自由进出并接受海关依法监管；列入禁止、限制进出口货物、物品清单的除外。 | `firstLine_free_iff`、`firstLine_list_blocks_free` |
| 第 14 条第 1—2 款 | 海南自由贸易港进入内地（“二线”）按对象分化：货物原则上按进口规定办理手续、物品按规定监管、运输工具简化进口管理；内地进入自贸港的三类对象统一按国内流通规定管理。 | `secondLine_mainlandToPort_domestic`、`secondLine_portToMainland_distinct`、`secondLine_direction_asymmetry` |
| 第 16 条 | 货物进入海南自由贸易港，仅在既不需要依法检验检疫又不实行许可证件管理时适用“径予放行”；任一排除事由成立即须走常规通关。 | `directRelease_iff`、`either_exclusion_blocks_directRelease` |
| 第 26 条 | 海南自由贸易港可依发展需要自主减征、免征、缓征一般政府性基金，但**具有生态补偿性质的政府性基金**被绝对排除，不得依本条自主减免缓征。 | `ecological_fund_no_autonomous_relief`、`general_fund_all_relief_permitted` |
| 第 28 条第 1—3 款 | 全岛封关运作、简并税制后实行进口征税商品目录管理，目录外货物免征进口关税；封关前仅对部分进口商品免征进口关税、进口环节增值税和消费税；离境出口应税商品征收出口关税。 | `postClosure_outsideCatalog_exempt_iff`、`preClosure_exempt_iff`、`export_taxable_levies_tariff_iff` |
| 第 29 条第 1—3 款 | 货物由自贸港进入内地原则上按进口征税，但鼓励类产业企业生产的不含进口料件货物，或含进口料件加工增值达到规定比例的货物**免征关税**（不自动免除进口环节增值税和消费税）；内地入港退还已征增值税、消费税；离岛旅客免税物品以封关简并税制为界切换至配套管理办法。 | `nonEncouraged_never_tariffExempt`、`encouraged_noImportedMaterials_tariffExempt`、`meetsValueAddedRatio_none_iff`、`importedMaterials_zeroDenominator_none`、`importedMaterials_tariffExempt_iff`、`valueAdded_monotone_salePrice`、`exact_threshold_distinguishes_ge_from_gt`、`offshoreDutyFree_stage_and_conditions` |

**模型边界与待法学复核事项**

- **加工增值比例门槛的法源分层（第 29 条第 1 款）**：法律原文仅规定“加工增值达到一定比例”，未直接固化具体百分比；模型将其参数化为 `thresholdNum / thresholdDen`。按配套规范（财关税〔2025〕12 号、海关总署公告 2025 年第 158 号）现行 30% 门槛算例：料件总价 `10000` 分（100.00 元）时，内销价格 `13000` 分（130.00 元，恰达 30%）免征关税，内销价格 `12999` 分（129.99 元，差 1 分）按进口征税；`exact_threshold_distinguishes_ge_from_gt` 证明在恰好 30% 边界上，“达到（`≥`）”与“超过（`>`）”会直接逆转免税结论。
- **免税税种范围边界（第 29 条第 1 款）**：本款但书仅明文“免征关税”，未免除进口环节增值税和消费税（配套公告 2025 年第 158 号亦明确“免征进口关税，照章征收进口环节增值税和消费税”）。模型以 `tariffExemptOnly` 显性隔离该边界，提示实务与下游核算不得将其误读为全税种免征。
- **配套细化与外部事实**：第 16 条径予放行在海关总署公告 2025 年第 172 号中进一步限定于经对外开放口岸直接进入自贸港的保税货物与“零关税”货物，并设 14 日入账期限；第 29 条第 1 款分母中海南自产货物扣除规则、第 26 条具体基金是否具有生态补偿性质、以及全岛封关运作后的离岛免税衔接办法（第 29 条第 3 款后段），均保留为需结合配套规范与外部事实核定的接口。
