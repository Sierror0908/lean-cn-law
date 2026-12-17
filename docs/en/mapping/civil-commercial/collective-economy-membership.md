# Does sharing collective income confer membership?

The [PRC Law on Rural Collective Economic Organizations](https://zcggs.moa.gov.cn/tzgg/202407/t20240702_6458184.htm) was adopted on 2024-06-28 and took effect on 2025-05-01. Articles 11 and 12 distinguish resident criteria from duties concerning new entrants. Article 15 only permits specified rights. Articles 16–18 address departure and loss.

All members with full civil capacity constitute the assembly under Article 26(1). Article 27(3) sets a general two-thirds threshold and preserves stricter rules. Count valid yes votes against the entire assembly. Check additional stricter rules separately, treating their absence as satisfaction.

Lean · `CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership`

| Article and proof | Check | Theorem |
|---|---|---|
| [11](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L47) | Present or former registration must coincide with stable ties and basic livelihood support | `resident_basis_iff` |
| [11](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L52) | Past registration suffices for the link only. Unknown support stays open | `former_registration_boundary` |
| [12](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L74) | Marriage, adoption or policy resettlement engages the general duty | `CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership.general_addition_iff` |
| [12](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L79) | Birth and marriage engage different duties | `birth_and_marriage_differ` |
| [15](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L132) | A long-serving nonmember who contributed also needs stricter rules met, item 7, 9 or 10 and three quarters of all assembly members | `CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership.extension_iff` |
| [15](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L146) | For 4k eligible members, 3k yes votes suffice, one fewer fails | `exact_three_quarters` |
| [15](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L153) | 8 of 12 fails. Unanimity cannot extend item 8 on land compensation under this clause | `two_thirds_and_unlisted_right` |
| [15](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L159) | A zero denominator or excess votes leave the tally unresolved | `defective_ballots` |
| [16](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L184) | Permission requires both a written request and consent | `CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership.permission_iff` |
| [16](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L188) | Permission alone does not trigger the consequences of actual departure | `permission_before_exit` |
| [17](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L224) | Death, loss of nationality, other membership, non-appointment-system civil service or other lawful grounds suffice | `CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership.loss_iff` |
| [17](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L232) | Contract appointment excludes only the civil-service ground. Uncertain status remains unresolved | `appointment_limits` |
| [17](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L252) | Time-limited retention requires actual loss under item 3 or 4, compliance, consultation and existing rights | `CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership.retention_iff` |
| [17](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L260) | Loss of nationality alone cannot open that route | `CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership.loss_alone_insufficient` |
| [18](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L287) | Marriage without membership elsewhere bars cancellation on that basis | `marriage_shield_iff` |
| [18](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L292) | Acquisition elsewhere under Article 17 removes the Article 18 marriage safeguard | `acquired_elsewhere` |
| [18](../../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L301) | Unknown acquisition leaves both the marriage safeguard and that loss ground open | `marriage_needs_evidence` |

Each row tests only its stated conditions. Verify local rules, legality, confirmation and registration separately under Article 12. Article 66 exempts members already confirmed in the earlier reform from reconfirmation. Article 13 item 10 requires a specific legal or charter basis. Missing tallies remain unknown. See [MemberAssembly](https://github.com/lean-cn-law/lean-cn-law/pull/2159) for procedure.

After voluntary departure Article 16 allows negotiation over appropriate compensation or temporary retention of existing property interests and bars demanding partition. Article 17(2) concerns existing relevant interests. Permission does not prove agreement. Schooling, military service, employment, business, divorce, bereavement, imprisonment and analogous protected reasons under Article 18(1) require separate identification. Never count those reasons themselves as independent grounds for loss.
