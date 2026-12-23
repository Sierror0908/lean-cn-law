<!-- Authored per AGENTS.md evidence tiers; all amounts are integer Special Drawing Rights units. -->

## Maritime liability limitation: tonnage bands, passenger cap, allocation order and set-off

The [Maritime Code of the People's Republic of China](https://www.gov.cn/yaowen/liebiao/202510/content_7046101.htm)
(`cn_03_005`) was revised by the Standing Committee of the 14th National People's Congress on 2025-10-28 and
took effect on 2026-05-01 (Presidential Order No. 58). Chapter 11 (Articles 213–224) governs limitation of
liability for maritime claims. The article texts used here come from the pinned mirror
`lexifina/china-law@8cfb75cfc5` (`法律/海商法/第NNN条.md`), and every paragraph has been
compared with the [official revised text published by the National People's Congress](http://www.npc.gov.cn/npc/c2/c30834/202510/t20251028_449061.html)
(2025-10-28); the enactment date and revising session were checked against the Presidential Order.

[Lean model](../../../CnLaw/Semantics/CivilCommercial/Maritime/Limitation.lean), module and namespace
`CnLaw.Semantics.Maritime.Limitation`. Only the computable relations listed below are
tested. Unverified external facts stay unresolved, and a negative finding covers only the route tested.

### 1. Article 219(1) and 219(2): tonnage-based ceilings

Both items set a flat ceiling for 300–500 GT and then add four bands above 500 GT. Each band includes its
bounds ("501 GT to 2000 GT"), so a band's lower bound is the previous band's upper bound and the bands
tile without gap or overlap.

| Provision | Facts that change the result | Proofs |
| --- | --- | --- |
| 219(1) | The injury ceiling has five bands: a flat 500000 units for 300–500 GT; +1000 per GT for 501–2000; +800 for 2001–30000; +600 for 30001–70000; +400 above 70000. Band-head values are 500000, 2000000, 24400000 and 48400000. For tonnage below 300 GT the model returns `none`. | `injuryCeiling_at_300`, `injuryCeiling_at_500`, `injuryCeiling_at_2000`, `injuryCeiling_at_30000`, `injuryCeiling_at_70000`, `below_300_delegated` |
| 219(1) | Monotone in tonnage: a larger ship never gets a lower ceiling. One extra GT adds at most 1000 units, the highest band rate. | `injuryCeiling_mono`, `injuryCeiling_step_le` |
| 219(1) | No gap and no overlap at band heads: 2001 is exactly 800 above 2000, 30001 exactly 600 above 30000, and 70001 exactly 400 above 70000. | `injuryCeiling_contiguous_2000`, `injuryCeiling_contiguous_30000`, `injuryCeiling_contiguous_70000` |
| 219(2) | The property ceiling keeps the same structure at half the rates; band heads are 250000, 1000000, 12200000 and 24200000. For tonnage below 300 GT the model returns `none`. | `propertyCeiling_at_300`, `propertyCeiling_at_500`, `propertyCeiling_at_2000`, `propertyCeiling_at_30000`, `propertyCeiling_at_70000`, `below_300_delegated` |
| 219(1), 219(2) | The 2 : 1 ratio holds at every tonnage: `2 × property ceiling = injury ceiling`, across all bands. | `propertyCeiling_double` |
| 219 penultimate paragraph | For ships under 300 GT and for ships engaged in coastal operations the ceiling is set by the transport authority under the State Council and takes effect after State Council approval. Both tonnage-ceiling models accept only tonnage inputs already externally verified to fall under the Article 219 general table (not coastal operations, not the special Article 220 passenger carriage or other special cases): below 300 GT they return `none` instead of extrapolating from the neighbouring band; for a coastal-operation ship of the same tonnage they output no statutory value and do not claim to reject that input. | `below_300_delegated` |
| 219(5) | A salvor not operating from a ship, or operating on the ship salved, is treated as a 1500 GT ship: 1500000 for injury and 750000 for property. | `salvor_injury`, `salvor_property` |

### 2. Article 220: passenger injury cap

| Provision | Facts that change the result | Proofs |
| --- | --- | --- |
| 220; 219 opening words | The passenger cap is 175000 units times the certified passenger capacity, giving 175000 for a capacity of one and rising with capacity. The opening words of Article 219 ("unless Article 220 otherwise provides") place passenger carriage outside the Article 219(1) tonnage table. | `passengerCeiling_mono`, `passenger_one` |

### 3. Article 219(3) and 219(4): two readings of the allocation order

Paragraph (3) places the injury shortfall **on a par** with property claims and lets it share the Article 219(2)
amount pro rata. Paragraph (4) then gives claims for damage to harbour works, basins, waterways and aids to
navigation priority over "other" property claims, prefaced by "without prejudice to paragraph (3)". The
relative order is formalized as two readings: reading A follows paragraph (4)'s protective clause, while
reading B is a reverse reading under review that may violate that protective condition.

| Provision | Facts that change the result | Proofs |
| --- | --- | --- |
| 219(3) | Pro rata sharing is integer division `pool × x / total`: a claim never receives more than the pool. How rounding remainders are allocated is outside this model. | `share_le_pool` |
| 219(3), 219(4), reading A | Taking paragraph (4)'s "without prejudice to paragraph (3)" at face value, paragraph (3)'s pro rata share comes **first**: claims are paid in full when their total does not exceed the pool; otherwise the shortfall first locks in its pro rata share against all claims, and port-works priority then applies only within the remainder. The allocation sums to the smaller of the pool and the total claims, and no claim receives more than it asked for. | `allocateInjuryFirst_sufficient`, `allocateInjuryFirst_conserved`, `allocateInjuryFirst_capped`, `allocateInjuryFirst_insufficient` |
| 219(3), 219(4), reading B | Reading "priority over other property claims" as priority over **all** paragraph (2) claims, claims are again paid in full when their total does not exceed the pool; otherwise port works take the pool first and the remainder is then shared pro rata between the shortfall and other claims. The allocation sums to the smaller of the pool and the total claims, and no claim receives more than it asked for. This reading may violate paragraph (4)'s protective condition "without prejudice to paragraph (3)" and is recorded as a reverse reading under review. | `allocatePortWorksFirst_sufficient`, `allocatePortWorksFirst_conserved`, `allocatePortWorksFirst_capped`, `allocatePortWorksFirst_insufficient` |
| Divergence | With a pool of 1000, an injury shortfall of 500, port works of 600 and nothing else, reading A gives the shortfall 454 and reading B gives 400. With a pool of 250000, a shortfall of 100000, port works of 100000 and others of 300000, reading A gives (50000, 100000, 100000) while reading B gives (37500, 100000, 112500); swapping the two outputs is rejected. With a pool of 250000, a shortfall of 250000, port works of 250000 and others of 0, reading A gives the shortfall 125000 while reading B leaves it 0. More generally, **whenever port-works claims reach the pool, reading B leaves the shortfall nothing**. The readings coincide when there are no port-works claims. | `readings_diverge`, `readings_order_witness`, `readings_protective_conflict`, `portFirst_starves_injury`, `readings_agree_without_portWorks` |

### 4. Article 224: set-off against a counterclaim

| Provision | Facts that change the result | Proofs |
| --- | --- | --- |
| 224 | After set-off the ceiling applies only to the difference: the payment never exceeds the ceiling nor the net claim, and is zero when the counterclaim is at least the claim. | `offset_le_ceiling`, `offset_le_difference`, `offset_zero_of_ge` |
| 224 | Set-off never pays less than separate settlement, so Article 224 only raises the operator's net payment. With a claim of 1000, a counterclaim of 3 and a ceiling of 100, set-off pays 100 while separate settlement pays 97. When the counterclaim is within the ceiling and the claim covers both, set-off raises the payment by exactly the counterclaim. | `offset_ge_separate`, `offset_witness`, `offset_gain` |

### Modelling limits and open items

* **Unit of account.** Under Article 306 a unit of account is an IMF Special Drawing Right, converted to RMB at
  the rate and on the date that Article 306 sets. Every value here is an integer in units of account; no
  exchange-rate conversion is modelled.
* **Under 300 GT and coastal operations.** Article 219 delegates the ceilings for both categories to the
  transport authority. Both tonnage-ceiling models accept only integer tonnage inputs and presuppose that
  general-table applicability has been externally verified (not coastal operations, not the special
  Article 220 passenger carriage or other special cases): below 300 GT they return `none` instead of
  assuming continuity with the neighbouring band. Because the functions cannot distinguish a
  coastal-operation ship from a general ship of the same tonnage (500 GT general and 500 GT coastal have
  identical inputs), the model does not claim to reject coastal-operation inputs and gives no ceiling for
  them; that category is left to external determination and is outside this model.
* **Remainders.** Paragraph (3)'s pro rata sharing uses floor division. How rounding remainders are allocated
  across several claims, including whether the pool is topped up to the ceiling, remains open.
* **External facts.** Gross tonnage, the certified passenger capacity, and the existence and amount of each
  claim are externally determined and outside this model.
* **Not covered.** Articles 213–218 (who may limit and which claims are excepted), Article 221 (aggregation of
  claims), Article 222 (limitation fund), Article 223 (release of security), and ship-source oil pollution under
  Chapter 12 from Article 225.

**For legal review.** The wording of paragraph (4)'s condition "without prejudice to paragraph (3)" supports
reading A. Reading B treats "priority over other claims in paragraph (2)" as priority over all paragraph (2)
claims; but whenever port-works claims fill the pool, `portFirst_starves_injury` proves that reading B leaves
the paragraph (3) injury shortfall nothing (for example, with a pool of 250000, a shortfall of 250000,
port works of 250000 and others of 0, reading A gives the shortfall 125000 while reading B gives 0; see
`readings_protective_conflict`). Reading B is therefore a **reverse reading under review that may violate
paragraph (4)'s protective condition**, and it cannot be asserted to have no direct conflict with Article 219.
This page only presents the mathematical divergence between the two readings; it does not decide which
reading is authoritative and asserts no legislative defect on that basis. No authoritative interpretation
confirming either reading was located.

The treatment of these paragraphs in practice remains pending legal review.
