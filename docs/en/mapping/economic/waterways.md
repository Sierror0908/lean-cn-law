---

## Waterway Law · Project assessment, review and unlawful commencement

[PRC Waterway Law](https://jtyst.fujian.gov.cn/mzwgk/zcfg/fl/201910/t20191018_5070010.htm) (adopted 28 December 2014, amendment effective 2 July 2016, `cn_05_046`).
New module `CnLaw.Semantics.Economic.Waterways.Assessment`, theorem prefix `CnLaw.Semantics.Waterways.Assessment`. Facts may be established, negated or undetermined.

| Provision | Testable rule | Theorems |
| --- | --- | --- |
| Art. 28(1) | The developer must assess navigation impacts and submit for review at the feasibility stage. Any exception suffices. These cover small and medium river improvement works along rivers or lakes, water projects on non-navigable rivers, and qualifying works without navigation impact under item 3. Item 3 requires a finding on the whole category. Renovation alone does not qualify. | `assessmentDue_iff`, `exception_edges` |
| Art. 28(2)–(3) | The developer may supplement or amend deficient submissions and resubmit. Where assessment is required, its absence or a finding of project noncompliance bars construction. For government investment the approving authority must also withhold approval. | `mayResubmit_iff`, `bars_iff`, `exempt_unassessed` |
| Art. 29 | Approval or authorization by the State Council or its relevant departments, or a link to a waterway directly managed by its transport department, suffices for review by that transport department. Only if both are excluded does provincial allocation to a local transport authority at or above county level or a waterway agency apply. | `reviewers_iff`, `reviewer_edges` |
| Art. 39(1)–(2) | For starting without lawful submission, the competent reviewer orders a halt and filing within a time limit and imposes a fine up to CNY 30,000. Continued construction with filing still overdue triggers restoration. Starting after failure to pass review triggers both a halt and restoration. Each latter case carries CNY 200,000–500,000. | `measures_iff`, `enforcement_edges`, `fine_iff`, `fine_edges` |
| Art. 40 (backfill) | Late removal of temporary facilities and remnants affecting navigation and continued non-removal past the deadline carry disjoint positive fines, up to CNY 20,000 and CNY 30,000–200,000 respectively. | [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771), `CnLaw.Semantics.FixedFine.WaterwayWorks` — `admissible_iff`, `edges1`, `edges2`, `common_positive_iff` |

Art. 39 uses integer fen. Zero denotes omission and 1 fen is the smallest representable positive proposal. The initial band accepts 3,000,000 fen and rejects one more. The higher band includes 20,000,000 and 50,000,000 fen and rejects one fen beyond either end. Queries are per stage without aggregation. Overdue filing after work has stopped does not trigger the second limb of paragraph 1.

See Arts. 3–4 of the [Ministry of Transport review measures](https://xxgk.mot.gov.cn/gz/202112/t20211223_3632690.html) (amended 28 November 2019) for scope and jurisdiction. Local allocation, review procedure, Art. 39(3) and individual mitigation are outside the model. Pending review does not automatically count as failure. Absence of a bar does not imply permission. The downstream scope of Art. 28(1) exceptions and review status await legal review. No legislative defect is asserted.
