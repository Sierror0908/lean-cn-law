# A105000 第15行业务招待费 / Business entertainment adjustment

适用范围：一般企业日常经营；第15行当期损益中的账载业务招待费均已核实与生产经营有关。依据[《企业所得税法实施条例》第四十三条](https://xzfg.moj.gov.cn/front/law/detail?LawID=1619)与[国家税务总局口径](https://www.chinatax.gov.cn/chinatax/n810356/n3010387/c5240872/content.html)，扣除额取支出六成与当年销售（营业）收入千分之五的较小值。后一个口径包含适用的视同销售；普通收入和视同销售须分别核实且不得重叠。不建模筹建期、凭证审查或特殊收入认定。

按[税务总局 A105000](https://12366.chinatax.gov.cn/bzds/053/053.html)第15行，账载额减去可扣额计入调增，不产生该行调减。将该项计入其他各行已核实但不含第15行的调增、调减汇总后，按[2025年第1号公告](https://12366.chinatax.gov.cn/bzds/common/common01.html)所对应的[A100000 填报说明](https://12366.chinatax.gov.cn/bzds/056/056-2-8.html)第10–11项表间关系，从附表第46行第3、4列分别接主表第20、21行。仅对这一表式模型作结论，不将行次套用到其他版本。

Lean 证明切换点为收入等于支出的120倍；扣除与调增之和复原账载额，调增不少于支出的四成。扣除及调增用1/200分精确表示，调增不是整分时不自动写入主表，本模型不设申报舍入规则。例：账载支出1万元，普通销售100万元、无视同销售，可扣5000元、调增5000元，与其他调整合计后串联到年度应补500元。

For ordinary business operations, the deduction is the smaller of 60% of booked eligible entertainment expenditure and 0.5% of the verified sales base, including qualifying deemed sales. Line 15 increases taxable income by the disallowed portion; other already-verified adjustments are aggregated without double-counting this row. The exact computation uses units of one two-hundredth of a fen and declines to populate the integer-fen main form when there is a fractional remainder. The end-to-end example is a calculation under the specified form revision, not a filing determination.
