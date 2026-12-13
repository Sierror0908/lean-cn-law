---

## Foreign vessels in the territorial sea and consequences of violations

[PRC Law on the Territorial Sea and the Contiguous Zone](https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019569.shtml) (`cn_02_022`, adopted and promulgated on 1992-02-25, effective that day under Article 17).
Module `CnLaw.Semantics.Constitutional.TerritorialSea.Passage`. Theorem prefix `CnLaw.Semantics.TerritorialSea.Passage`.
All facts concern the same foreign vessel and voyage. Unknown facts remain distinct from negative findings, which concern only the specified statutory ground.

| Provision | Decision and boundary | Public theorems |
| --- | --- | --- |
| Art. 6(1)–(2) | Non-military vessels hold the right of lawful innocent passage. Military vessels require Chinese government approval for entry. Both results remain open for planned entry with unknown military status. | `entry_partition` |
| Art. 8(2) | During passage, nuclear propulsion or carriage of nuclear, toxic or other dangerous substances triggers both duties. Missing either the relevant certificates or special precautions suffices for breach. | `specialDuty_iff`, `specialBreach_iff` |
| Art. 10 | A violation during passage by a military vessel or a government vessel used for non-commercial purposes empowers the competent authority to order immediate departure. An Art. 8(2) breach or another violation can supply the ground. | `mayOrderExit_iff`, `specialBreach_exit` |
| Art. 10 | International responsibility of the flag State additionally requires resulting loss or damage. No actual order is required. | `flagResponsibility_iff`, `harm_status` |

**Synthetic comparison.** A non-military foreign government vessel without nuclear propulsion carries only toxic substances during passage. It holds the certificates but takes no special precautions. Non-commercial use permits an exit order. Switching to commercial use removes this Art. 10 power while both special duties remain. In the former case, unresolved harm or causation leaves responsibility open. Confirmed absence of resulting harm defeats this ground. Taking precautions as well rules out this particular breach. Other violations still require inquiry.

**Review scope.** Certificates, special precautions, purpose and causation require external findings. Innocence of a particular passage remains open. Reporting entry or departure under [Art. 54 of the Maritime Traffic Safety Law as revised in 2021](https://www.js.msa.gov.cn/art/2021/9/9/art_842_842.html) is distinct from certification and approval. Independent Norm comparison and legal review remain pending.

**Backfill for Art. 14(2)–(3).** [National audit PR #1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) (`6a27ed37a8e2`), module and namespace `CnLaw.Findings.NationalAudit.Constitutional`.
`territorialSea_art14_boat_only_bypasses_art13_restriction` isolates a literal trigger difference when only the small boat is in the contiguous zone. It does not establish all grounds for hot pursuit.
`territorialSea_art14_patched_closes_boat_gap` proves a proposed amendment only. Whether the third paragraph extends to this case remains open for review.
