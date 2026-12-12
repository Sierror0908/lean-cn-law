# A105060 广告费和业务宣传费 / Advertising carryforward

限适用一般15%扣除率、无关联方分摊的境内企业。依据[《企业所得税法实施条例》第四十四条](https://fgk.chinatax.gov.cn/zcfgk/c100010/c5194417/content.html)及[A105060 第1列填报表](https://12366.chinatax.gov.cn/bzds/060/060.html)，扣除限额按已核实的销售（营业）收入口径计算，适用的视同销售应计入。输入为入账费用、不允许扣除金额、已核实的期初可扣结转。不判断费用资格、凭证、筹建期、行业特别规则或保险手续费；不允许额大于账载额时不返回结果。第6行以1/20分精确保留上限；上限非整分且实际约束扣除时拒绝入表，不擅自舍入。上限不约束扣除时照常使用精确的实际金额。

第3行本年合规费用先占用第6行限额，第9行只在有余额时使用旧结转。这与一般公益性捐赠优先用旧额不同。第13行余额为期初额＋本年合规超限额－本年已扣旧额，不对子模块适用的广告结转加入三年失效。不允许扣除金额不进入结转。无分摊时第12行等于不允许额＋本年合规超限额－已扣旧额，并按净符号分入[A105000 第16行](https://12366.chinatax.gov.cn/bzds/053/053.html)调增或调减，和捐赠保留两列的方式区别开。其他汇总输入须排除本模块和之前已建模的项目。

跨年例：当年支出1.8万元，不允许扣0.1万元，限额1.5万元、无期初结转，调增0.3万元，只有0.2万元结转。次年限额仍为1.5万元且当年合规支出1.2万元，可使用这0.2万元，调减0.2万元，余额归零。

For verified ordinary advertising under the 15% rule, eligible current expenses use the annual cap before earlier carryforward. Closing carryforward includes only unused eligible expenses; disallowed expenditure never rolls over. The signed A105060 result is split by sign only after netting, unlike the donation schedule. The composed case computes the annual main form without prescribing filing rounding or special-industry rules.
