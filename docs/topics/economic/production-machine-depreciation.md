# A105080 生产机器设备普通直线折旧 / Straight-line depreciation for production machinery

依法核实为普通可折旧生产机器设备且采用十年税务年限的场景。依据[《企业所得税法实施条例》第五十九、六十条](https://xzfg.moj.gov.cn/front/law/detail?LawID=1619)：直线法、投入与停止使用均从其下一月起改变计提状态、预计净残值一经确定不得变更；十年是该类资产的普通最低年限，不是唯一合法年限。用全年与有效折旧月份的交集计算，采用固定计税基础及预计净残值，账载年度折旧由外部核实。不覆盖其他年限、资产类型、加速折旧、改建、处置或者特殊优惠；年折旧不是整分时拒绝自动入表，不设舍入规则。

依据[2025年第1号公告表式](https://12366.chinatax.gov.cn/bzds/common/common01.html)及[A105000 第32行说明](https://12366.chinatax.gov.cn/bzds/053/053.html)，先汇总 A105080 第30行账载与税收折旧，再以第9列净差额方向在 A105000 第32行分列调增或调减。覆盖的资产列表必须完整；若有其他折旧或摊销项，须在判定净差额方向前计入已核实总额，不可作为独立的 A105000 调整项另行并入。算例：两台机器分别产生 +300 元、−400 元差额，汇总只报调减100元，而非分别填调增300元和调减400元。与业务招待费、亏损结转及小微优惠一起计算，第45行算例从应补500元变为应补495元。

This model covers verified ordinary production machinery on a ten-year tax schedule with a fixed residual value. The window starts the month after entry into service and ends before the month after stopping, subject to the 120-month cap. Assets are aggregated before splitting the signed book-minus-tax amount between the increase and decrease columns. The end-to-end worksheet assumes that no unmodeled depreciation or amortization is omitted and does not prescribe filing rounding.
