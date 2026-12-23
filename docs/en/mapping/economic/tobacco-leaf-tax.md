
## Tobacco leaf tax: taxpayer, taxable object, tax base and rate

Tobacco Leaf Tax Law of the PRC · cn_05_050 · effective 2018-07-01 · checked 2026-12-17

Module `CnLaw.Semantics.Economic.Taxation.TobaccoLeafTax` · namespace `CnLaw.Semantics.TobaccoLeafTax`

| Article | Conditions and boundaries | Proofs |
| --- | --- | --- |
| 1 | A taxpayer must satisfy all three elements: within China, acquiring tobacco leaves in accordance with the Tobacco Monopoly Law, and being a unit; any negated element defeats taxpayer status, and an undetermined element with none negated leaves the status undetermined rather than negated. | `taxpayer_iff`, `taxpayer_negated_of_any_negated`, `taxpayer_undetermined_propagates` |
| 2 | Tobacco leaves are exactly flue-cured and air/sun-cured leaves. | `leafKinds_count` |
| 3, 4, 5 | The tax base is the total price actually paid for the leaves, the rate is 20%, and tax due is the total price times the rate; prices are counted in fen and tax as an exact numerator in hundredths of a fen, with no rounding; zero price yields zero tax, tax is monotone in price and additive over split acquisitions. | `taxDue_zero`, `taxDue_twenty_percent`, `taxDue_mono`, `taxDue_additive` |
| 6, 7 | The tax authority collects and administers the tax; the taxpayer files and pays with the competent tax authority of the place of acquisition; the place-to-authority relationship is an external configured mapping: a determined place resolves to the authority configured for that place, an undetermined place or a place with no configured authority yields no competent authority, and the statute does not guarantee that different places have different authorities — several places may share one competent authority. | `competentAuthority_of_place`, `competentAuthority_empty_none`, `competentAuthority_none_iff`, `competentAuthority_same_authority_allowed` |
| 8 | The tax obligation arises on the day the leaves are acquired, neither earlier nor later. | `obligationDay_eq_acquisition` |

Quotations were checked verbatim against the repository's pinned per-article norm layer. Article 9 (monthly assessment and the 15-day filing deadline) is already registered by an existing topic and is not re-proved here; Article 10 (entry into force and repeal of the provisional regulations) serves only as version anchoring. The composition of the total price, filing rounding rules, and separate filing for cross-region acquisitions remain to be checked. Independent source comparison and legal review are pending; no legislative defect is claimed.
