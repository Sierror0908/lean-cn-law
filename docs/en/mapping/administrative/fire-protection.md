---

## Fire Protection Law · Facilities, access and refusal to rectify

The [PRC Fire Protection Law](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230726_3207767.html) (`cn_04_034`) is modeled only as amended for the second time on 2021-04-29. The [amending decision](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/ggjgs/art/2023/art_655fd17913dd49aab919b09fbca2c795.html) took effect on promulgation.

The [new module](../../../../CnLaw/Semantics/Administrative/FireProtection/Obstructions.lean) uses namespace `CnLaw.Semantics.FireProtection`. Each item is tested separately for the same actor and event. Several items may apply. The caller selects the organization or individual rule after establishing capacity. Facts may be established, negated or undetermined.

| Provision | Rule and boundary | Theorems |
|---|---|---|
| Art. 28 | Prohibitions cover equipment, hydrants, fire separation distances and access routes for organizations and individuals. The window and door barrier rule concerns crowded premises. | `prohibited_iff` |
| Art. 60(1), items 3 and 5 | Item 3 includes other interference with safe evacuation. Occupying a fire lane falls under Art. 28. Item 5 also requires interference with fire engine passage. Unknown impact leaves this ground unresolved. | `passage_iff`, `lane_distinction`, `lane_edges` |
| Other items of Art. 60(1) | Item 1 covers either deficient installation or poor upkeep. Items 2 and 4 concern equipment and hydrants or separation distances respectively. Item 6 requires both premises and barrier conditions. Item 7 requires notice and failure to act promptly. | `other_items_iff` |
| Art. 60(1)–(2) | All seven items carry a rectification order and a CNY 5,000–50,000 fine for organizations. Individuals face a warning or a fine up to CNY 500 only under items 2–5. | `unit_iff`, `personal_iff`, `fine_edges` |
| Art. 60(3) | Items 3–6 require an order followed by refusal for compulsory enforcement at the offender’s expense. Comparing paragraphs 2 and 3, only the former lists item 2 and only the latter lists item 6. | `enforcement_iff`, `distinct_lists` |

Synthetic tests use fen. For organizations, 499999, 500000, 5000000 and 5000001 are below, at the minimum, at the maximum and above. For individuals, 0, 1, 50000 and 50001 mean no fine, within range, at the maximum and above. A positive amount represents a fine. One fen is a modeling boundary with no statutory minimum inferred. Warnings are separate. Discretion, aggregation, other liability and full enforcement procedure remain outside scope. Passage interference and valid orders require external findings. Different lists alone do not establish a defect.

### Previously merged evidence

- Art. 49, [PR #1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716). [`fireLaw_art46_art49_non_fire_rescue_compensation_gap`](../../../../CnLaw/Findings/NationalAudit/Administrative.lean#L848) contrasts free non-fire rescue with the literal scope of compensation for losses under this article. Art. 46 provides context only. Candidate `8c2a4f921ed1` awaits review. Other compensation grounds remain open.
- Art. 65(2), [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771). [`FireProducts.admissible_iff`](../../../../CnLaw/Semantics/Administrative/FixedFines/Administrative.lean#L270) tests separate fine bands for crowded premises and directly responsible persons after overdue rectification of the use of substandard or expressly phased-out firefighting products. Suspension in serious cases is outside that theorem.
