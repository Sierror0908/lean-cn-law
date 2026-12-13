## Blood Donation Law · Trading prohibitions and discretionary additional fines

[PRC Blood Donation Law](https://www.nhc.gov.cn/fzs/c100048/201808/ea9fb73f399d4cedb1b3438825646505.shtml) (adopted and promulgated 1997-12-29, effective 1998-10-01, `cn_04_032`).
The [new model](../../../../CnLaw/Semantics/Administrative/BloodDonation/Trading.lean) evaluates one actor and event. Blood provenance, transaction type, party identities and the two findings of illegality require external evidence. Payment alone does not establish a sale.

| Provision | Scope | Public theorems |
| --- | --- | --- |
| Art. 11 | The general ban covers buying or selling blood donated without remuneration. The second sentence singles out sales by blood stations or medical institutions to plasma collection stations or blood product manufacturers | `trade_iff`, `namedSale_iff` |
| Art. 18(1)–(3) | Any one ground suffices. These are illegal collection, sale of such donated blood by a blood station or medical institution, and illegally organizing others to sell blood. Item 2 places no restriction on buyer identity | `grounds_iff`, `namedSale_implies_both` |
| Art. 18 fine | 0 fen represents omission. Amounts of 1, 9,999,999 and 10,000,000 fen fall within the band. 10,000,001 exceeds it. Unresolved grounds remain unresolved | `fine_status`, `fine_edges`, `unresolved_seller` |
| Art. 20 (existing evidence) | A hygiene breach in packaging, storage or transport of blood for clinical use permits an additional fine up to 1,000,000 fen | `ClinicalBlood.admissible_iff`, `ClinicalBlood.edges1` |

Both synthetic examples exclude other grounds. Purchase alone triggers the general ban in Art. 11 without triggering Art. 18 (`purchase_only`). A medical institution selling to a buyer outside both classes still meets Art. 18 item 2 (`other_buyer`). The difference in actors and conduct awaits legal review. No defect is claimed.

Art. 20 records only the fine evidence from the [existing model](../../../../CnLaw/Semantics/Administrative/FixedFines/Administrative.lean#L217) in [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771). The clinical-use duty in Art. 11, non-fine measures, criminal liability and case-specific discretion are outside scope. Independent Norm comparison and legal review of the new model remain pending.
