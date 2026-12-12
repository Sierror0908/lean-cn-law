# Labor and public-institution disputes: additional judicial interpretations

This extension follows the Phase-1 pilot and does not change the published historical pilot totals. It adds 96 numbered articles plus one document containing two numbered sections (“一、” and “二、”), neither of which is a legal Article 0 or Article 1. That document uses a single internal `#body` node and two section locations.

## Documents and provenance

| Instrument | Version and effective date | Official source | Corpus |
|---|---|---|---|
| Labor Dispute Interpretation (I) | SPC Interpretation [2020] No. 26, effective 2021-01-01; preserves the promulgated historical wording | [SPC](https://www.court.gov.cn/zixun/xiangqing/282121.html) | [54 articles](../../corpus/labor_dispute_interp1.md) |
| Labor Dispute Interpretation (II) | SPC Interpretation [2025] No. 12, effective 2025-09-01 | [SPC](https://www.court.gov.cn/fabu/xiangqing/472691.html) | [21 articles](../../corpus/labor_dispute_interp2.md) |
| Public-Institution Full-time Study Service Period Reply | SPC Interpretation [2026] No. 14, effective 2026-07-30 | [SPC](https://www.court.gov.cn/fabu/xiangqing/507301.html) | [Unnumbered body with two sections](../../corpus/public_institution_service_reply.md) |
| Civil-Trial Trade Union Law Interpretation | SPC Interpretation [2003] No. 11, as republished under [2020] No. 17, revision effective 2021-01-01 | [SPC republication](https://www.court.gov.cn/zixun/xiangqing/282621.html) | [8 articles](../../corpus/trade_union_law_interp.md) |
| Provisions on Work Injury Insurance Administrative Cases | SPC Interpretation [2014] No. 9, effective 2014-09-01 | [SPC](https://www.court.gov.cn/fabu/xiangqing/6775.html) | [10 articles](../../corpus/work_injury_admin_interp.md) |
| Provisions on Public-Institution Personnel Disputes | SPC Interpretation [2003] No. 13, effective 2003-09-05 | [Jilin human resources department republication](https://hrss.jl.gov.cn/ldgx/tjzc/201608/t20160823_2400001.html), [official gazette scan](https://wb.flk.npc.gov.cn/sfjs/PDF/6b998f9a96c6466692ce4a76e1f7002d.pdf) | [3 articles](../../corpus/public_institution_personnel_interp.md) |

The trade-union interpretation retains its printed references. For an independent human crosswalk, the topics in old Articles 18, 42, 43 and 52 appear in Articles 19, 43, 44 and 53 of the [2021-revised Trade Union Law](https://www.sdcourt.gov.cn/jningweisfy/385991/385992/8091677/index.html). This does not resolve applicability or bind old citations to later numbers.

## What the executable rules verify

- **Version status:** Interpretation (II), Art. 21 repeals only Interpretation (I), Art. 32(1) on 2025-09-01. The original text remains locatable, and that express repeal is classified separately from references proved live in the current corpus snapshot. The second paragraph is not included in the express repeal. These dates describe the instruments, not which rule governs a particular pending case.
- **Exit checks** — When the prerequisites of [Interpretation (II), Art. 17](../../corpus/labor_dispute_interp2.md#L93-L97) hold, the [model](../../CnLaw/Semantics/Social/LaborContract/ExitHealthCheck.lean) checks both exceptions before the close of first-instance oral argument. An employer-organized check establishes no occupational disease, or the worker refuses such a check without justification.
- **Wages on continued performance:** Art. 18 tests a total in fen from normal wages independently supplied for the legally determined period. For shared fault under Art. 18(2), it routes to judicial apportionment (`apportionMutualFault`) without calculating or prorating an award, and neither decides the period nor denies all pay.
- **Social insurance:** Art. 19(1) distinguishes invalidity of a waiver from termination compensation under Art. 38(1)(3) of the *Labor Contract Law*. Under Art. 19(2) (“under the circumstances of the preceding paragraph”), return of previously paid contribution compensation requires both the Paragraph 1 prerequisites, lawful payment of arrears, and verified prior payment of such compensation; back payment does not trigger automatic recovery of arbitrary sums.
- **Limitation defense:** Art. 20 separates rejection of a late first- or second-instance defense omitted for the party's own reasons, the exception where new evidence proves expiry (supported in first/second instance regardless of prior omission reason), and the bar on an unpreserved retrial defense. The evaluator does not calculate limitation periods or weigh evidence.
- **Public-institution service period:** The 2026 reply applies only to the specified full-time academic study scenario. Comparing Article 23 of the *Regulation on Personnel Management in Public Institutions* and Articles 22, 25, and 96 of the *Labor Contract Law*, it does not allow challenges claiming invalidity solely under Articles 22 and 25 or claiming the Article 22(2) training-cost cap under either Article 23 or Article 22. Unreasonable excess terms or clearly disproportionate penalties still require case-by-case assessment, and Article 96 special-rule selection is an external premise.
- **Work injury liability and recovery:** Art. 3(1)(iv)–(v) distinguishes the transferring hiring unit and the name-lending unit. Art. 3(2) distinguishes possible recovery by the paying unit or social insurance agency. The model does not identify the final debtor or amount, infer an employment relationship, or decide whether an injury qualifies. Subcontracting and labor-dispatch employer liability under Interpretation (II), Arts. 1–2 follows its express statutory conditions and cannot be equated with a general finding of a labor relationship.

See the [Lean model](../../CnLaw/Semantics/Social/LaborDisputes/Basic.lean) and [axiom audit](../../CnLaw/AxiomAudit.lean). These narrow conditional rules make no new legislative-defect claim.

Article 8(1) examines why the department refused to accept an application or recognize an injury. An established suit against the third party or receipt of civil compensation by the employee or a close relative cannot by itself justify either refusal. An assertion disproved by evidence contradicts the record, and an unresolved assertion requires proof. Paragraph 2 concerns an injury already recognized and a benefits action brought against the agency by the employee or a close relative. If either the absence of a suit against the third party or the absence of civil compensation is established, the court supports the request. Benefit items and amounts still require assessment.

Paragraph 3 addresses a refusal based on an alleged suit against the third party. When the suit is established, the exception covers only medical costs actually paid by the third party. A disproved suit, an unverified suit and a genuinely different reason for refusal have distinct outcomes. Payment directly to a hospital by the third party or an insurer acting on its behalf can fall within the exception when matched to the relevant bill. The hospital’s receipt alone does not establish that the employee or relative received civil compensation. [Article 8](../../corpus/work_injury_admin_interp.md) · [Model](../../CnLaw/Semantics/Social/WorkInjury/ThirdPartyRecognitionAndBenefits.lean)

## What did the worker request after the contract expired?

Check statutory extensions, including those under Article 8 of Labor Dispute Interpretation II, before confirming actual expiry and continued work for the same employer. Within that setting, assess each request separately under [Interpretation II, Article 11](https://www.court.gov.cn/fabu/xiangqing/472691.html).

| Worker’s request | Condition for support under the relevant paragraph |
|---|---|
| Renewal on the original terms | The employer raised no objection for more than one month (paragraph 1) |
| An open-ended contract on the original terms | The worker qualifies for an open-ended contract (paragraph 2) |
| The employer bears the legal consequences of termination | The employer terminated the contract (paragraph 3) |

For example, with no other basis for contracting, exactly one month without objection falls short under paragraph 1. If work continues without objection beyond one month, the same renewal request should be supported. The model assesses actual requests and infers no automatic renewal. Paragraphs 2 and 3 impose no additional wait under paragraph 1. Paragraph 3 alone determines neither unlawfulness nor an amount payable.

Under Article 21, Fa Shi [2025] No. 12 took effect on 1 September 2025. [Interpretation I](https://www.court.gov.cn/zixun/xiangqing/282121.html), Article 34(1), addresses continued performance on the original terms and was not expressly repealed in full. Interpretation II prevails over inconsistent earlier judicial interpretations. Continued performance under the earlier rule cannot dispense with the threshold for renewal under Article 11(1).

## Reproducibility and cross-check

The extractor scopes the official normative wording, excluding news releases, unrelated instruments in omnibus republished texts, web footers and linked cases. It preserves non-whitespace characters and their order. Independent hashes pin the official body in the source specification and the repository file in the corpus manifest. Four available mirrors agree on normalized article wording; the work-injury mirror folds the last article into the preceding article, so the explicitly numbered SPC original controls. The original official reply ends after “二、”, before the page's related-links section.
