## Passenger injury or death, carry-on items and checked baggage (`CnLaw/Semantics/CivilCommercial/Contracts/PassengerLiability.lean`)

Articles 823–824 of the [Civil Code of the People's Republic of China](https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_20cf1a2e1b854924b5caa744c8045d1f.html) (adopted 28 May 2020, effective 1 January 2021). Under Article 11, the model covers ordinary passenger carriage where no special statutory provision takes priority. `sources_live` checks the status of all four paragraphs in the skeleton generated from `corpus/civil_code_contracts.md`. Passenger status, causation, proof and fault are external findings.

| Provision | Scope | Theorems |
|---|---|---|
| Art. 823(1)–(2) | Passengers exempt from fares under applicable rules, concessionary ticket holders and ticketless passengers travelling with the carrier's permission receive the same protection as full-fare passengers. The carrier owes compensation for injury or death during carriage unless caused by the passenger's own health or proved by the carrier to result from the passenger's intent or gross negligence. Ordinary negligence or a mere allegation of intent does not suffice. | `same_as_full`, `personal_iff`, `exception_iff` |
| Art. 824(1) | Damage to or loss of a carry-on item during carriage requires carrier fault for compensation. | `compensate_iff`, `no_award_iff` |
| Art. 824(2) | Damage to or loss of checked baggage triggers referral to freight rules. The liability period and compensation require separate assessment. | `freight_iff` |

A passenger entitled to travel free is injured en route and drops and damages a laptop carried on board. With no personal injury exception and no carrier fault, the carrier owes compensation for the injury. Article 824(1) gives no recovery for the laptop (`personal_only_iff`, `laptop_result`). The model leaves other claims, amounts and unlisted passenger categories open.
