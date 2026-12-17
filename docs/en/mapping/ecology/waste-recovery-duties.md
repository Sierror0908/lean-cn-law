## Who receives the waste, and when may treatment to render it harmless be commissioned?

The [Circular Economy Promotion Law of the People's Republic of China](https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673624.shtml) (cn_07_015) took effect on 2009-01-01. The [amending decision](https://www.guide.gov.cn/zwgk/fdzdgknr/flfg/gjfg/content_595519) took effect upon promulgation on 2018-10-26. On 2026-12-16 we checked the [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=26) and the [Ecological and Environmental Code](https://ecro.mee.gov.cn/fgbz/fl/202604/t20260416_1148993.html). Article 1242 omits this law from its repeal list. The quoted passages match both the ministry text and the pinned repository copy.

Module and namespace `CnLaw.Semantics.Ecology.WasteRecovery.Duties`. Each assessment concerns one batch. Facts may be established, disproved or undetermined.

| Provision | Facts and result | Theorems |
| --- | --- | --- |
| 2.3–4 | Reuse includes direct product use, continued product use after processing, and use of all or part as a component of another product. A repair record alone leaves subsequent use open. Direct use as raw material or recycling qualifies as resource recovery. | `processing_requires_use`, `direct_or_whole`, `part_suffices`, `recovery_iff` |
| 4.2 | Recovery alone triggers production safety, compliance with national product quality standards and prevention of secondary pollution. During reuse, a confirmed failure of any one safeguard defeats joint compliance. | `recovery_alone`, `missing_safeguard` |
| 15.1 | Producers must take back their discarded listed products or packaging and utilize usable items. Harmless treatment depends separately on unsuitability due to lack of technical and economic conditions. | `collect_iff`, `separate_grounds` |
| 15.2 | Sellers or other organizations may be entrusted with collection. Check the waste enterprise’s status and mandate separately for utilization and disposal. Performance depends on laws, administrative regulations and contract terms. | `collection_mandate`, `seller_only`, `handler_scope` |
| 15.3 | Consumers can return items directly to the producer. For a seller or other organization, an unverified collection mandate leaves compliance unresolved. | `intermediary`, `direct_return` |
| 33 | The project owner must comprehensively utilize construction waste. If unable, it must commission a qualified operator for comprehensive utilization or harmless treatment. | `construction_switch`, `commission_iff` |
| 36.2 | An enterprise lacking capacity for comprehensive utilization of production waste must supply it to a qualified operator for that purpose. A mandate alone cannot establish delivery. | `supply_iff` |
| 33 and 36.2 | Unknown capacity remains open. Assume both scopes apply and capacity is lacking in both. Commissioning a qualified operator solely for harmless treatment satisfies only the first route, even after delivery. Commissioning and supplying a qualified operator for comprehensive utilization can satisfy both. | `capacity_unknown`, `disposal_only`, `joint_route` |

**Limits.** Verify listing, parties, technical and economic conditions, operator capacity for the specified purpose and actual delivery independently. Article 15 tests both downstream duties separately. Conflicting findings of usability and cause-specific unsuitability trigger both outputs and require factual review. Delegation gives no automatic discharge.

**Open question.** Whether the project owner also generated this batch as a production enterprise depends on the case. The comparison assumes no automatic overlap or equivalence between comprehensive utilization and either Article 2 definition. Articles 519 and 520 of the Code address project owners and contractors respectively. Check costs, contracts, filing and removal separately. The modeled requirements show no inevitable conflict.
