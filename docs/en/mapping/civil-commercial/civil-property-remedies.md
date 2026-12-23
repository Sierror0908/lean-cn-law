## Civil Code Articles 233–239 · Claims for protection of real rights and combined remedies

[Civil Code of the PRC](https://www.court.gov.cn/zixun/xiangqing/233181.html), adopted 28 May 2020, effective 1 January 2021 (`cn_03_001`).

Module `CnLaw.Semantics.CivilCommercial.Property.RealRightRemedies` · namespace `CnLaw.Semantics.CivilCommercial.RealRightRemedies`.

The module distinguishes dispute resolution, confirmation, recovery, prevention, restoration and damages. It tests a proposed pair of remedies only after checking each claim.

| Provision | Conditions and limits | Proofs |
| --- | --- | --- |
| Art. 233 | The holder of an infringed real right may seek dispute resolution. This rule does not establish jurisdiction or an arbitration agreement. | `art233_resolution_route_established_iff`, `art233_resolution_route_negated_iff` |
| Art. 234 | An interested party can seek confirmation when either entitlement or content is disputed. The rule does not presuppose an adjudication of title. | `art234_confirmation_established_iff`, `art234_confirmation_negated_iff` |
| Art. 235 | `holder` records only whether the claimant has a real right in the property. The preliminary check also requires actual possession by the other party and a confirmed lack of grounds effective against the claimant. Unverified grounds remain undetermined. The right to demand a particular return and the identity of the recipient require separate findings. A mortgage alone does not establish a right to personal delivery. | `art235_recovery_established_iff`, `art235_recovery_negated_iff` |
| Art. 236 | Actual or possible interference opens the route to removal or prevention. The appropriate measure depends on the facts. | `art236_interference_relief_established_iff`, `art236_interference_relief_negated_iff` |
| Art. 237 | Causally linked physical damage supports a request for repair, remaking, replacement or restoration. Feasibility is separate. | `art237_physical_restoration_established_iff`, `art237_physical_restoration_negated_iff` |
| Art. 238 | An infringement and resulting harm support the holder’s request for damages or other civil liability. Attribution and amount remain separate. | `art238_property_damages_established_iff`, `art238_property_damages_negated_iff` |
| Art. 239 | The model applies Articles 236 and 238 to the same holder and then tests whether the particular circumstances justify combining remedies. A failed combination leaves individual remedies open. | `art239_concurrent_relief_established_iff`, `art239_concurrent_relief_negated_iff` |

Each pair of theorems characterises when a result is established and when it is negated. Every remaining input yields an undetermined result. A known failure defeats a conjunction even with an unknown input. A known alternative suffices in a disjunction. Negation leaves an unknown fact unknown.

Each of the 7 typed term lists shares a citation with its decision rule. Lean checks the presence and decoding of 18 selected phrases. A list of examples does not exhaust the legal categories. For instance, `art233DisputeRouteTermsMap` decodes “和解” as `.negotiation`.

These tests concern grounds for requests. Procedural admissibility, possession without title, attribution, limitation periods and double recovery require independent findings. Article 239 leaves combinations to the circumstances.

[Source](../../../../CnLaw/Semantics/CivilCommercial/Property/RealRightRemedies.lean) · [Evidence](../../../../data/semantic_coverage/civil-property-remedies.json) · [Worked cases](../../topics/civil-commercial/civil-property-remedies.md)

Local mutation run without a sample cap produced 91 candidates, 5 invalid and 86 valid. All valid mutants were killed.

```sh
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Property/RealRightRemedies.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived
```
