# 企业所得税 A100000 第29–33行 / Domestic annual tax rows 29–33

以[国家税务总局 A100000 主表](https://12366.chinatax.gov.cn/bzds/056/056.html)、[申报事项目录表六](https://www.chinatax.gov.cn/chinatax/c102276/c5181990/5181990/files/5b42b3f426304edaa8dd007667c7c604.pdf#page=33)和[2023年第12号公告](https://tianjin.chinatax.gov.cn/11244000000/8000/800001/80000102/p20230808170409679.shtml)为准。区别优惠适用年度与[2025年第1号公告](https://12366.chinatax.gov.cn/bzds/common/common01.html)修订的申报表版本；完整对账仅纳入2024至2027年度，不把新表行次套给2023税年度。

第29行保持25%；第30行是税基乘25%。无其他减免与抵免时，小型微利企业把按一般税率计算的税额与优惠税额之差计入第31行的对应明细项；第32行取零。第33行等于第30行扣减第31、32行。Lean 针对所有模型输入证明这与直接小微税额函数一致，使用1/20分的精确单位，不实现申报取整。此低层算术接口由调用者事先排除所得项目减半与小微税率的叠加；统一年度入口按减免类别检查，不凭第25行金额猜测是否适用。

The model is restricted to the 2024–2027 tax years under the revised form and excludes other reductions and tax credits. The statutory rate on line 29 remains 25%; eligible relief is recorded on line 31. In the composed example CNY 70,000 of taxable income produces CNY 17,500 gross, CNY 14,000 relief, zero credits and CNY 3,500 on line 33. This is an arithmetic validation, not a filing.
