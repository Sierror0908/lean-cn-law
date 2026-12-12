## Termination across delivery batches (`CnLaw/Semantics/CivilCommercial/Contracts/BatchDelivery.lean`)

[Civil Code, Art. 633(1)–(3)](https://www.yunfu.gov.cn/yfwgdlt/attachment/0/23/23458/1408572.pdf#page=126), adopted 28 May 2020, effective 1 January 2021. See `corpus/civil_code_contracts.md`. This model considers one missing or nonconforming batch in a sale with delivery in batches. Batches follow contract order from 1. Fewer than two batches, an invalid index or conforming delivery yields no coverage here (`excluded`).

| Provision | Scope available to the buyer | Proof |
| --- | --- | --- |
| Para. 1 | The batch itself if the breach defeats its contractual purpose. | `single_iff` |
| Para. 2 | That batch and all later batches if at least one follows and the breach defeats the purpose of delivery of every later batch. No separate loss of purpose for the batch in breach is required. | `laterLost_iff`, `independent_suffix`, `last_no_suffix`, `surviving_later_blocks` |
| Para. 3 | All batches, delivered or outstanding, if the buyer has terminated as to that batch and it is interdependent with all the others. Only this route reaches earlier batches here. | `earlier_iff`, `all_batches` |

For four batches with a breach at batch 2, loss confined to batch 2 covers just 2. If delivery of both 3 and 4 also loses its purpose, coverage extends to 2–4. Interdependence alone cannot reach delivered batch 1. With termination as to 2 and interdependence, coverage reaches 1–4 (`four_batches`).

Causation, loss of purpose, effective termination and interdependence are external findings. `covered` lists the union of available scopes (`mem_covered`). It neither authorizes arbitrary subsets nor effects termination. See `ContractTermination` for general procedure and consequences.
