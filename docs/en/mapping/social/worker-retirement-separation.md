---

## Retirement or withdrawal from service after total incapacity?

The [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=23) dated 2026-03-12 lists the Standing Committee resolution approving the State Council’s Interim Measures on Workers’ Retirement and Withdrawal from Service as social law No. 1. Adopted and effective on 1978-05-24, the resolution gives approval in principle. The national entry `cn_06_001` has only an unnumbered `body`, with approval in paragraph 2. All 14 proofs register against that 1 position. Article numbers below belong to the approved Measures, separately identified pending registration, with the resolution as supporting authority.

[State Council notice No. 104 of 1978](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202509/t20250929_4214107.html) bears the date 1978-06-02, used as the edition key. Beijing lists 1978-06-08 as the publication date. The notice calls for trials before wider implementation, so no uniform start date is assumed. Checked on 2026-12-16.

Module `CnLaw.Semantics.Social.WorkerRetirement.Separation`, namespace `CnLaw.Semantics.WorkerRetirement.Separation`. This historical model requires independent findings on worker coverage, completed procedures and monetary inputs. Facts can be established, negated or undetermined. Inputs use integer fen. Monthly allowance calculations retain a denominator of 5.

| Measures | What changes the result | Theorems |
| --- | --- | --- |
| Art. 1(4) and Art. 5 | Total incapacity, hospital certification and confirmation by the labour appraisal committee concern the same worker. Work-related disability then triggers retirement. Withdrawal requires exclusion of this and all other retirement grounds, including separately assessed Art. 3 cases. Failure to retire does not establish ineligibility. | `injury_iff`, `separation_iff`, `injury_excludes_separation`, `unresolved_routes` |
| Art. 5 | New withdrawal allowance equals 40% of standard wages with a 20 yuan floor. Wages of 4999, 5000 and 5001 fen yield 2000, 2000 and 10002/5 fen monthly. | `floor_iff`, `above_floor` |
| Art. 14, last sentence | Workers who already withdrew under the rules retain earlier benefits even below 20 yuan. If amounts differ and prior status is unknown, the new rate remains unconfirmed. Adjustments for prior retirees are outside scope. | `transition_cases`, `prior_below_floor` |
| Art. 6, both paragraphs | For relocation after retirement, the former unit generally pays 150 yuan once. A move from a large or medium city to the countryside substitutes 300 yuan. After withdrawal, a grant of 2 months’ standard wages is permitted. Actual payment is separate. | `retirement_routes`, `separation_move_iff` |
| Art. 11, para. 1, last sentence | Where a street or rural commune or brigade collective needs work within the worker’s capacity, pay plus retirement benefit or withdrawal allowance may equal former standard wages. Compare monthly amounts, excluding relocation grants. | `pay_iff`, `feasible_pay`, `floor_exceeds_cap`, `positive_pay_iff` |

### Question for legal review

For a new withdrawal with work conditions met, at 1999 fen the allowance alone exceeds the combined ceiling. At 2000 fen only zero pay fits. At 2001 fen a payment of 1 fen fits. Zero tests arithmetic only. Article 11 permits pay without requiring it. This counterexample provides no authority to reduce benefits. Historical wage schedules and implementing rules still need review before drawing any conclusion about a legislative defect.

### Textual variants

Both the [Guangdong](https://www.gd.gov.cn/zwgk/wjk/zcfgk/content/post_2531473.html) and [Fujian](http://www.fujian.gov.cn/zcwjk/srst/202109/t20210928_5697127.htm) provincial government webpages were opened and checked directly. The module quotes the Measures from the Guangdong version throughout, without combining versions. On 16 December 2026, a check confirmed that all eight quotations from the Measures match the Guangdong text verbatim. The Fujian variants are listed below. The approval sentence matches the Fujian version. A separate check confirmed that it also matches the repository’s fixed mirror, which contains only that sentence from the approval resolution.

- Art. 1 opens with “国家机关、人民团体” and a colon in Guangdong, “党政机关、群众团体” and a full stop in Fujian. The scopes may differ. Item 2 separates male and female ages with a list comma in Guangdong and an ordinary Chinese comma in Fujian.
- Art. 10 para. 2 reads “我国农业发展还不快” in Guangdong and “我国农业生产水平还比较低” in Fujian. In para. 3 Guangdong addresses replacement in the unit losing staff and possible transfers across units, introduces local labour department coordination with “但”, and requires suitability for production and work. Fujian omits the vacancy and transfer sentence, “但” and the suitability sentence, retaining coordination and local rulemaking. This article is outside the model.
- Fujian uses Arabic numerals or percent signs where Guangdong uses Chinese numbers for ages and service in Art. 1, service, rates and floors in Art. 2, the rate in Art. 3, the range in Art. 4 (5～15%), the rate and floor in Art. 5, amounts and months in Art. 6, and service and rate in Art. 14.
- The Beijing reproduction follows Fujian on Art. 1 subjects but gives age 40 for women in item 3 where both provinces give 45. It uses “应当退职” and “40%” in Art. 5, “一次性”, “由大中城市” and “两个月的标准工资” in Art. 6, and “一律不变” at the end of Art. 14. Retaining Guangdong as the base leaves textual priority open.

### Current law

[Item 5 of the retirement reform decision and Arts. 1–3 of its Measures](https://legalinfo.moj.gov.cn/pub/sfbzhfx/zhfxfzzx/fzzxyw/202409/t20240913_506025.html) discontinue the old retirement age provisions from 2025-01-01 and govern phased ages and flexible choices. From 2030-01-01 minimum contributions for monthly basic pensions rise from 15 to 20 years by 6 months each year. [Social Insurance Law, amended in 2018, Arts. 15–17](https://www.mct.gov.cn/preview/whhlyqyzcxxfw/zhgl/202105/t20210513_924441.html) addresses pension components, contributions and disability allowances. [Art. 14 of the disability allowance measures](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=100797) ends regional retirement and withdrawal policies for enterprise employees totally incapacitated by illness or non-work causes from 2025-01-01. Existing lawful recipients generally continue to receive benefits. This transition is separate from Art. 14 of the 1978 Measures.

Under `CnLaw.Semantics.Social.Pension`, `FlexibleRetirement` checks retirement months, `PensionFifteenYearThreshold` checks the 15-year condition and `DisabilityAllowance` selects calculation methods. This topic leaves those models intact and makes no current benefit determination.
