# When may a court omit a hearing in an administrative appeal?

[中文](../../../topics/procedural/admin-appeal-hearing.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/AdministrativeLitigation/AdminAppealHearing.lean) · [Existing norms i_142 and i_143](../../../../CnLawNational/N/Procedural/S002/Part002.lean)

## Statutory scope

The model covers lawfully accepted administrative appeals under Articles 86 and 87 of the [Administrative Litigation Law of the PRC](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_ba3b20d736d14aeeb1ace665f0f51a21.html), as amended for the second time on 27 June 2017, [effective 1 July 2017](https://www.yixing.gov.cn/doc/2017/06/28/609033.shtml). The Chinese page reproduces both provisions.

Article 86 requires a collegial panel and makes a hearing the default. The model reads the three preliminary steps cumulatively. Article 16(1) of the [Supreme People's Court opinion on streamlining administrative litigation](https://www.court.gov.cn/shenpan/xiangqing/306061.html) (Fa Fa [2021] No. 17, effective 1 June 2021) uses “or” between the steps for appeals against first-instance administrative rulings and claims that the first court misapplied laws or regulations. It still requires the absence of new facts, evidence or grounds. Paragraph 2 addresses simplified questioning and its exceptions. Check the opinion separately in these cases. The model leaves the interaction of the two texts open and makes no finding of a legislative defect.

## Checking the conditions

`Appeal` records seven facts when choosing how to proceed. The classification of new matters and the panel's assessment are external inputs. `mayOmit_iff` and `hearingRequired_iff` give necessary and sufficient conditions for permission and for a mandatory hearing respectively. Any confirmed new matter blocks omission even if other facts remain unknown (`newMatter_requires_hearing`).

Assume the court has reviewed the file, investigated and questioned the parties. The panel considers a hearing unnecessary and no new facts or evidence have been raised. `groundsOnly` covers every possible status of new grounds.

| New grounds | Available procedure |
|---|---|
| Raised | A hearing is required |
| Confirmed absent | Either mode is available |
| Unknown | A hearing is available. Permission to omit it remains unresolved |

`check` tests a known procedural record against these two articles. In either mode, failure to form a panel or to review either the original decision (judgment or ruling as applicable) or the challenged administrative act in full fails the check (`missingDuty_rejected`). With all three duties met, holding a hearing passes and omission depends on `mayOmit` (`check_iff`, `bothModes_iff`, `unresolved_iff`). Admissibility, detailed panel composition and the merits are outside scope.
