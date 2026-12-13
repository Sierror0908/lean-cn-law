## Media dissemination of forecasts and severe weather warnings

[PRC Meteorology Law](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230714_3162873.html), third amendment effective 2016-11-07 (`cn_04_037`).
Module `CnLaw.Semantics.Administrative.Meteorology.Media`, theorem namespace `CnLaw.Semantics.Meteorology.Media`.
Check the actor and conduct first. Daily scheduling, individual transmissions and sanctions are separate inquiries. Unknown facts remain unresolved.

| Provision | Test and boundary | Public theorems |
| --- | --- | --- |
| Art. 24(1) | Radio and TV stations and newspapers designated by a provincial-level government must reserve time or space and carry a public forecast or severe weather warning daily. A warning alone meets the content test. If a paper carries neither and designation is unknown, breach remains unresolved. | `dailyBreach_iff`, `silentPaper` |
| Art. 25, first sentence | For public dissemination of forecasts or severe weather warnings by media including radio, TV, newspapers and telecommunications, check supply by a station under a meteorological authority, timeliness, issue time attribution and station name. Newspaper designation is irrelevant here. | `transmissionBreach_iff` |
| Art. 38(ii) | For public forecasts or severe weather warnings, failure to use the prescribed timely information triggers a correction order and warning by the competent meteorological authority. This implies an Art. 25 breach. Omission of the issue time alone and dissemination of other forecasts alone illustrate why the converse fails. | `correctionAndWarning_iff`, `response_implies_breach`, `properSource`, `missingTimeOnly` |
| Art. 38 opening and (ii) | Once triggered, an additional fine may be omitted (0) or range from 1 to 5,000,000 fen. Both 4,999,999 and 5,000,000 pass, while 5,000,001 fails. An unresolved trigger leaves choices within the cap unresolved. | `fineChoice_iff`, `unresolvedFine` |

Backfill for unlawful issuance under Art. 38(i) from [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771)
covers `CnLaw.Semantics.FixedFine.WeatherBulletin.admissible_iff` and `edges1`. The original module is unchanged. Issuance and dissemination remain distinct.

**Review scope**　[China Meteorological Administration Order No. 26](https://www.cma.gov.cn/gzk/202005/W020220627381908754024.pdf) (effective 2015-05-01), Arts. 3, 9, 12 and 14 address dissemination, the latest local forecast and attribution failures. Review Art. 14(iii) when just one attribution is missing and how the latest local forecast relates to timeliness. The model does not extend the statutory sanction through these rules. Failure to trigger this item does not establish immunity. Art. 24(2)–(3), Art. 25 revenue allocation, discretion and case-specific jurisdiction remain outside scope. No legislative defect is asserted.
