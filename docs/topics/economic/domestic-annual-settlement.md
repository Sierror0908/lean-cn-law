# 企业所得税 A100000 第36–38行 / Domestic annual settlement rows 36–38

依据国家税务总局[主表填报说明](https://12366.chinatax.gov.cn/bzds/056/056-2-8.html)第34–38行及表内关系第6–7项。沿用[第29–33行模型](domestic-annual-tax-rows.md)的税年度与政策范围。限境内非跨地区经营企业；第34、35行均为零，第36行等于第33行，不适用分支机构比例。第37行是外部已按规定核实的累计预缴额（整数分），并非由模型核定预缴事实。第38行用有符号整数计算第36行减第37行，金额统一到精确的1/20分，不实现申报舍入。

Lean 证明余额正、零、负分别等价于预缴不足、恰好相等、预缴超过应纳；其他输入不变时，预缴增加多少，第38行就减少多少。串联算例：税基7万元时，应纳3500元；预缴3000、3500、4000元时，第38行分别为+500、0、−500元。这里的负数是第38行的退税方向，不等同于第45行或实际到账退税。本模块不处理跨地区分摊、跨境抵免、月季预缴计算、第39–45行与退税手续。

The model covers domestic enterprises without cross-region operations. With lines 34 and 35 both zero, line 36 equals line 33. Verified prepayments in fen enter line 37; line 38 retains the sign of the difference after conversion to exact twentieths of a fen. The sign and the equal-and-opposite effect of an additional prepayment are proved for every supported input. This is not a rounding rule, a final line-45 calculation, or a refund authorization.
