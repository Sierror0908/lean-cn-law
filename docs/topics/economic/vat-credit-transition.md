# 增值税一般计税：旧表期末留抵到新表期初 / VAT credit at the form transition

## 范围 / Scope

这是普通一般计税的**一般项目**列、已核定金额的复算。仅覆盖同一纳税人相邻的两个税款所属期：上一期使用一般纳税人旧表，并取更正后有效的第20栏余额；本期是首次适用正式新表的所属期。以所属期判断表式。国家税务总局公告2026年第24号自2027年1月1日起施行。对未参加试点的月报纳税人，2026年12月所属期即使在2027年2月补报仍用旧表，2027年1月所属期用正式新表。试点身份、表式、相邻性及凭证抵扣资格由调用方独立确认。已使用试行表作为上期来源，不适用此路径，不意味着余额清零。金额为非负人民币整数分，模型不做税率判定或发票舍入。旧表第15、16栏均为零；不处理出口、即征即退、简易计税、留抵退税资格或款项是否获批。对于转出后应抵扣合计小于零的情形，本模型明确不覆盖，不表示该申报必然无效。

The model recomputes the ordinary general-method column from independently verified integer-fen amounts. For the same taxpayer, it bridges the effective legacy balance for the immediately preceding tax period to the first tax period using the published new form. STA Announcement No. 24 of 2026 takes effect on 1 January 2027. For monthly filers outside the pilot, a late February 2027 filing for December 2026 still uses the legacy form. The January 2027 tax period uses the published new form. Form applicability, pilot status, adjacency, and qualification of input VAT are external facts; no repeat-call guard is implied. A pilot-form source is outside this model, and is not treated as a zero balance. All inputs are nonnegative integer fen. Legacy rows 15 and 16 are zero. Export, immediate refund, simplified taxation, refund eligibility, and cases with negative net available credits are out of scope.

## 依据与映射 / Sources and mapping

- [《中华人民共和国增值税法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html)第14、16、21、22条：一般计税的抵扣结构、进项凭证、留抵处理及不得抵扣项目。第21条的退还选择不是本模型的输出。
- [国家税务总局 12366 旧表表样](https://12366.chinatax.gov.cn/bzds/009/009.html)第11–20栏：假设15、16栏为零，计算17栏为12+13−14，18栏取11与17较小者，20栏为17−18。模型字段 `dueBeforeAdditionalCreditFen` 是11−18，不默认等于第19栏。按[旧表填写说明第三十三、三十四项](https://shanghai.chinatax.gov.cn/tax/bsfw/xzzx/bgxz/sbzsl/202502/t475112.html)，适用加计抵减且有实际抵减额时，第19栏要再减实际抵减额，但第20栏不因此变化。模型不判断抵减资格或计算实际抵减额。
- [国家税务总局公告2026年第24号](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5254020/content.html)第四、八条及[官方解读第六、七节](https://shanghai.chinatax.gov.cn/tax/zcfw/zcjd/202612/t482232.html)：新旧表选择依据与首次结转。旧表第20栏“一般项目”本月数对应新表第0B03行“一般项目本期数”。不根据办理日期或金额反推版本。

## 验收 / Acceptance

下表第19栏对照以**实际加计抵减为零**为前提。

| 旧表第11、12、13、14栏（元） | 抵减前税额（此处等于第19栏，元） | 第20栏（元） | 首次新表0B03（元） |
| --- | ---: | ---: | ---: |
| 130、65、15、5 | 55 | 0 | 0 |
| 75、65、15、5 | 0 | 0 | 0 |
| 30、65、15、5 | 0 | 45 | 45 |

`split_conserves` 证明销项与可抵扣额分别守恒；`split_branches` 刻画应纳、两项均零与留抵三种边界；`migrate_preserves_ending` 证明只把已算出的期末留抵完整带入新表。来源不是旧表或本次不是首次新表时，模型不执行迁移。另有一个合成边界：第一例的抵减前税额仍是55元；若外部已核实实际加计抵减5元，实际第19栏为50元，第20栏和迁入新表的余额仍都为零。各算例均为合成数据。

The table compares pre-credit tax with legacy row 19 only when actual additional credit is zero. In the first example, a separately verified 5-yuan additional credit would reduce row 19 from 55 to 50 yuan without changing row 20 or the new opening balance. The model does not determine the additional credit.

Run from the repository root:

```sh
lake env lean -DwarningAsError=true CnLaw/Semantics/Economic/Taxation/VatCreditTransition.lean
python scripts/verify.py
```
