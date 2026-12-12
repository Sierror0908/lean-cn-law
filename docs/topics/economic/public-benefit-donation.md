# A105070 一般限额公益性捐赠的三年结转 / Public-benefit donation carryforward

依据[财税〔2018〕15号](https://jiangsu.chinatax.gov.cn/art/2018/2/11/art_23636_1916.html)和[A105070 填报说明](https://neimenggu.chinatax.gov.cn/nsfw/xzzx/bdws/bdwssbns/202411/P020241128682777686510.pdf#page=99)。仅覆盖已核实有资格的一般限额公益性捐赠，假设当年金额已全额计入当年损益。年度上限取会计利润总额的12%，利润非正数时为零；使用主表第18行，不用纳税调整后的所得。金额用分，上限非整分但所有可扣额都在限额内时，按实际整分金额扣除；只有分数上限确实约束扣除时才拒绝写入主表，不擅自舍入。

使用同一企业的连续年度台账。先用三年前、再用两年前和一年前、最后用本年；三年前的余额今年仍可用，年末未用部分失效。Lean 证明总扣除额恰为上限与可用总额两者孰小，并证明扣除、到期和结存之和不变。

按[A105000第17行说明](https://12366.chinatax.gov.cn/bzds/053/053.html)，本年未扣计入调增，以前年度本年扣除计入调减。两列可同时非零，不能先互相抵消后再填。例：主表利润10万元，旧额8000元及6000元，本年捐赠1.5万元；先用旧额1.2万元，本年调增1.5万元、调减1.2万元，串联主表第45行得应补809元。只在全额扣除及非公益捐赠等未建模行均已核实为零时替代整表合计；不核定票据、渠道资格或特殊捐赠政策。

This model allocates the 12%-of-book-profit deduction limit to the oldest verified carryforward first, then current donations. The oldest balance is usable in its third succeeding tax year but does not roll into the fourth. Carryforward consumption is reported separately from current-year nondeductible donations, so the increase and decrease columns can both be positive. The model excludes special donations and does not set a filing-rounding rule.
