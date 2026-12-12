# What remains collectible after the principal sentence ends?

[中文](../../../topics/criminal/criminal-fine.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/Sentencing/CriminalFine.lean)

The full CNY 30,000 fine is overdue. The debtor has paid CNY 10,000 and has no effective remission. CNY 20,000 remains after compulsory collection. Once the principal sentence ends, the court discovers CNY 8,000 in net executable assets. Recovering that sum leaves **CNY 12,000** outstanding. Applying for a reduction, even with supporting evidence, does not reduce the balance.

## Sources and scope

- [PRC Criminal Law](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html), Article 53(1)–(2), checked against the [General Part](../../../../corpus/criminal_law_general.md) as amended through Amendment XII, effective 1 March 2024.
- [Supreme People's Court Interpretation on the Application of the PRC Criminal Procedure Law](https://www.court.gov.cn/zixun/xiangqing/286491.html), Fa Shi [2021] No. 1, Articles 523(1) and 524. Article 655 brought it into effect on 1 March 2021 and repealed the 2012 interpretation. The model covers unjustified nonpayment or short payment under an effective judgment. It excludes administrative fine credits for the same facts under Article 523(2), competing liabilities, enforcement objections and termination proceedings. Under Articles 526–529, inputs must already account for necessary living expenses and priority compensation. Exemption clears the balance and also requires a court ruling terminating the corresponding enforcement.

## Reading the account

Amounts use integer fen. A lump sum is a single instalment. Allocate payments (including prior enforcement proceeds) and effective remission separately to each instalment. Together they cannot exceed its amount. Arrears start only after the last permissible day. Suppose CNY 15,000 is overdue, with CNY 10,000 paid and CNY 1,000 remitted. Another CNY 15,000 falls due today. Successive discoveries of CNY 1,000 and CNY 5,000 yield only CNY 4,000 in total recovery.

Each call covers arrears at a single enforcement stage. Process a newly overdue second instalment separately from a first instalment still unpaid after compulsory collection. Do not include the second in follow-up recovery or allocate assets twice.

For positive arrears, `execute` first returns the amount subject to compulsory collection. If that leaves arrears, use the updated account for subsequent recovery. For fixed maturities and remission with no other transactions, `collect_exact` proves that recovery across any finite sequence of fresh net assets equals the lesser of their sum and opening arrears. Zero arrears or zero assets yield zero recovery. Update the account when another instalment expires or a new ruling takes effect. Never count the same property twice.

## Hardship relief

A debtor facing genuine difficulty paying because of an irresistible calamity or similar cause must submit evidence when requesting an extension, discretionary reduction or exemption. The court must rule within one month of receipt, granting qualifying applications and rejecting the rest. `review` separates outstanding evidence from the required disposition. The court assesses eligibility independently of the mere presence of documents. `timely` includes the lawful last day supplied by an external calendar without assuming a 30-day month.

Holding the account and enforcement stage fixed, `completion_and_application` proves that completion of the principal sentence and a pending request leave arrears and the calculation unchanged. An effective extension changes the deadline while preserving unpaid principal. Apply effective remission per instalment with `credit`. The model leaves justification, hardship, reduction amounts and independent stays of enforcement to external determination. It makes no finding of a legislative defect.
