# A100000 境内税基衔接 / Domestic annual tax base

[企业所得税法第5条、21条](https://shanxi.chinatax.gov.cn/web/detail/sx-11400-545-1797242)提供税基与纳税调整的法律依据，行次以[税务总局在线 A100000 主表](https://12366.chinatax.gov.cn/bzds/056/056.html)及[国家税务总局公告2025年第1号](https://12366.chinatax.gov.cn/bzds/common/common01.html)为基准。下载处的 Word 文件及早期填报资料可能保留旧行号，不以该旧编号替代在线主表。本模型只覆盖第19行与第23行均为零、且已核定各输入的普通境内居民企业年度申报子域。两行非零均明确退回。

[总局填报说明](https://12366.chinatax.gov.cn/bzds/056/056-2-8.html)明确第28行在扣除后为负时按零填报。第24行保留符号：第18行＋第20行－第21行－第22行。第28行取第24行减第25、26、27行后差额的非负部分，留存截断前的差额用于审计。将第22和第25行作为不同阶段，不把第26行的已核亏损金额当成本次模型自动选定的结转额度。模型不判定附表资格、取整、亏损余额、抵扣额度、跨境项目或后续税额计算。
第25行须为自2024纳税年度起适用的、已核定的主表最终金额：0 ≤ 第25行 ≤ max(第24行, 0)。不要把 A107020 未封顶的附表合计直接传入。本接口只核验已核主表金额的算术，不代替附表或上限校验。

实例（元）：利润总额100,000，调增20,000，调减10,000，第22行5,000，得到第24行105,000；再扣所得减免5,000、以前年度亏损20,000、应纳税所得额抵扣10,000，得到第28行70,000。另核验负一分、零和正一分在最终税基处的边界。[Lean 模型和定理](../../../CnLaw/Semantics/Economic/Taxation/DomesticAnnualTaxBase.lean)

The source is the STA online main return A100000, as revised under Announcement No. 1 (2025). The scoped model refuses nonzero foreign income or foreign offsets on lines 19 and 23. Adjusted income and its pre-floor residual are signed integer fen; line 28 is the nonnegative part. Inputs from other schedules are externally verified amounts. The model does not authorize tax relief, loss use, investment deductions, carry-forwards, or a filing. The example computes CNY 105,000 on line 24 and CNY 70,000 on line 28.

Line 25 is the finalized main-return figure for the form applicable from tax year 2024, not the uncapped A107020 total. The caller verifies 0 ≤ line 25 ≤ max(line 24, 0).
