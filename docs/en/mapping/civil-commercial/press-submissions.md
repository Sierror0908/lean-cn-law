---

## Copyright Law · Resubmission periods, press reuse, payment and editing

The [Copyright Law as amended in 2020](https://www.ncac.gov.cn/xxfb/flfg/flfg_532/202103/t20210309_50530.html) (`cn_03_004`, effective 1 June 2021) is read with Arts. 201, 203 and 204 of the [Civil Code](https://www.court.gov.cn/zixun/xiangqing/233181.html) (effective 1 January 2021). The [model and sources](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PressSubmissions.lean) use `CnLaw.Semantics.PressSubmissions`. Identify the copyright holder for resubmission and restrictions on reuse, and the author for editing consent.

| Provision | Test | Public theorems |
| --- | --- | --- |
| Art. 35(1), time | Under the general civil rules, exclude the dispatch day. Allow 15 days for a newspaper or 30 for a periodical, based on the original recipient. Roll the last day past statutory holidays. The cutoff instant is included. Missing times, invalid dates and calendar conflicts retain their reasons. | `ordinary_windows`, `last_day_clock_required` |
| Art. 35(1), resubmission | Use the period result at the time of inquiry. The default permission to submit the same work elsewhere in the press requires expiry, no notice of a decision to publish received within the period and no applicable contrary agreement. Acknowledging receipt alone does not establish acceptance. | `other_submission_iff`, `exception_blocks`, `uncertain_receipt` |
| Art. 35(2) | After publication, absent an applicable prohibition by the copyright holder, other newspapers or periodicals may reprint or publish the work as a digest or reference material. Actual use under this provision requires payment. | `reuse_and_pay_iff` |
| Art. 36 | Distinguish purely textual press edits and abridgments from changes to content. Both content changes and edits by book publishers require the author's permission. Uncertain consent leaves these cases open. | `press_edit_iff`, `book_or_content` |

In a synthetic calendar, dispatch is on 1 March, both nominal end dates are workdays and the assumed closing time is 17:00. Both windows remain open at 17:00 on 16 March. At 17:01 only the newspaper window has expired. The corresponding periodical boundary falls on 31 March. If 16 March is a statutory holiday and the 17th a workday, the newspaper deadline moves to the 17th. These fixtures make no claim about actual holidays.

Verify dispatch, receipt, agreements, the scope of any prohibition and the nature of each edit separately. The model leaves other permissions, payment amounts and liability open.
