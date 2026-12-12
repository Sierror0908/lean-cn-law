# 分期收取股权转让款的成本回收 / Equity-transfer installments

[国家税务总局公告2017年第37号](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5194755/content.html)第三条、第七条第三款和第十七条，自2017年12月1日起施行；第十七条明确，第七条第三款亦可适用于施行前已经发生但未处理的所得。法规库现行文本标注“已修改”，2018年第31号公告调整了机构称谓。本模型限定已认定适用源泉扣缴的非居民企业直接股权转让，且纳税人已选择先回收成本；“可”不等于强制。以已核定股权计税净值及同一交易各期实收人民币金额为输入，金额精确到分。以已核定毛对价和有效收款记录为前提；交易身份、成本归属及金额准确性由外部核验。入口拒绝异号回款或未确认选择本方法的输入，但不识别同号重复记录。未实际收到的款项不等于没有扣缴义务。

SAT Announcement No. 37 of 2017, Arts. 3, 7(3) and 17, took effect on 1 December 2017; Art. 17 also permits Art. 7(3) to apply to earlier income not yet processed. The official register marks the announcement as amended; Announcement No. 31 of 2018 updates institutional terminology. The model assumes an already-qualified direct nonresident equity transfer subject to withholding and a confirmed election to recover cost first. Inputs are the validated tax basis and actual receipts for one transfer, in exact RMB fen. The caller verifies transaction identity, basis attribution, gross amounts and effective receipts. Mismatched identifiers and an unconfirmed election are rejected, but repeated receipts with the same identifier are not detected. Nonreceipt does not by itself establish that withholding is not due.

期初未回收成本为 R、本期实收为 P，本期基数为 max(P−R,0)，剩余成本为 max(R−P,0)。[`NonresidentEquityInstallments.lean`](../../../CnLaw/Semantics/Economic/Taxation/NonresidentEquityInstallments.lean) 核验累计基数、拆期不变与交易隔离；不包括汇兑、税收协定、扣缴时点争议、未实收款项、实际税率或税额。

With remaining basis R and receipt P, the current taxable gain is max(P−R,0) and remaining basis is max(R−P,0). The model verifies cumulative gain, partition invariance and transaction checks. Currency conversion, treaties, disputed withholding dates, outstanding payments, rates and tax due are outside scope.

[官方解读第七问](https://www.chinatax.gov.cn/n810341/n810760/c2878586/content.html)的算例用 500 万元成本和依次 300、400、300 万元的回款，对应各期计税所得基数 0、200、300 万元。Lean 用整数分复现。

The official explanation (question 7) illustrates RMB 5 million of basis and receipts of RMB 3, 4 and 3 million. Lean reproduces the installment gains of RMB 0, 2 and 3 million using exact fen.
