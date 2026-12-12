# 企业所得税 A100000 第45行 / Domestic final annual tax, line 45

据国家税务总局[主表填报说明](https://12366.chinatax.gov.cn/bzds/056/056-2-8.html)第42–45行及表内关系第8项，非跨地区经营企业第45行依次从第38行扣减第42行（民族自治地区地方分享部分减免）、第43行（稽查查补或退税）、第44行（特别纳税调整补退税）。本模块只验证这三项均已核实为零的场景，并沿用[第36–38行](domestic-annual-settlement.md)的境内及年度限制；任一调整非零即不返回结果，即使三项恰好互相抵消。上游超出适用范围时也不返回结果。不把缺报数据当作零。

该场景下，第45行等于第38行，保留补、零、退三种符号；第45行加第37行等于第33行。前序模型的7万元税基、3500元应纳金额算例串联到第45行，三种预缴额对应+500、0、−500元。口径仍为精确的1/20分，未实现申报舍入或实际退税手续。跨地区分摊与各项非零调整的金额计算不在本模块内。

For the domestic non-cross-region route, line 45 equals line 38 less lines 42, 43 and 44. This model is explicitly restricted to verified zero amounts for all three adjustments; missing amounts are not defaulted and offsetting nonzero inputs are rejected. The proof carries the signed balance through the previous worksheet and back to the modeled liability on line 33. The result is not a refund approval or a rounding rule.
