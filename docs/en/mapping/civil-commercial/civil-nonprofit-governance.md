## Civil Code Articles 87–95 · Nonprofit legal status, donor remedies and residual assets

[Civil Code of the PRC](https://www.court.gov.cn/zixun/xiangqing/233181.html), adopted 28 May 2020, effective 1 January 2021 (`cn_03_001`).

Module `CnLaw.Semantics.CivilCommercial.GeneralProvisions.NonprofitLegalPersons` · namespace `CnLaw.Semantics.CivilCommercial.NonprofitLegalPersons`.

Public institutions, associations and endowed legal persons have different registration and governance tests. The module separates donor remedies, good-faith protection and disposition of public-interest assets.

| Provision | Conditions and limits | Proofs |
| --- | --- | --- |
| Art. 87 | Nonprofit purpose and no profit distribution to contributors, founders or members are required. Earning revenue differs from distributing profits. | `art87_nonprofit_status_established_iff`, `art87_nonprofit_status_negated_iff` |
| Art. 88 | A qualifying public-service institution needs establishment and registration unless registration is legally unnecessary. | `art88_public_institution_status_established_iff`, `art88_public_institution_status_negated_iff` |
| Art. 89 | An existing council is the default decision-making organ of a public institution unless law provides otherwise. | `art89_council_decision_body_established_iff`, `art89_council_decision_body_negated_iff` |
| Art. 90 | An association requires the members’ shared will and a nonprofit purpose as well as establishment and registration or exemption. | `art90_association_status_established_iff`, `art90_association_status_negated_iff` |
| Art. 91 | Check the charter, governing body and executive body together. Selection of a legal representative is separate. | `art91_association_organs_established_iff`, `art91_association_organs_negated_iff` |
| Art. 92 | A public-interest entity formed with donated property needs legal-person conditions and registration under this paragraph. The association exemption is not imported. | `art92_endowed_status_established_iff`, `art92_endowed_status_negated_iff` |
| Art. 92(2) | An eligible place of religious activity may apply under the general rule absent special provisions. The result does not confer status. | `art92_religious_venue_application_established_iff`, `art92_religious_venue_application_negated_iff` |
| Art. 93 | An endowed entity needs a charter and decision-making, executive and supervisory bodies. An executive body cannot substitute for supervision. | `art93_endowed_organs_established_iff`, `art93_endowed_organs_negated_iff` |
| Art. 94 | An inquiry by a donor about use or management of the donation triggers a prompt truthful reply. Actual performance is separate. | `art94_donor_reply_established_iff`, `art94_donor_reply_negated_iff` |
| Art. 94(2) | An interested party or competent authority can seek judicial revocation for a listed procedural defect or content contrary to the charter. Scope is limited to decisions of the specified actors of an endowed entity. | `art94_challenge_decision_established_iff`, `art94_challenge_decision_negated_iff` |
| Art. 94(2) | A relationship based on the decision with a good-faith counterparty is unaffected. Failing this test does not invalidate a contract. | `art94_good_faith_relation_established_iff`, `art94_good_faith_relation_negated_iff` |
| Art. 95 | At termination this ban targets distribution of residual assets to a contributor, founder or member of a public-interest nonprofit. | `art95_residual_ban_established_iff`, `art95_residual_ban_negated_iff` |
| Art. 95 | The authority-led transfer and public announcement route applies only if neither internal route can devote the residual assets to public purposes. Recipient eligibility and actual publication are separate. | `art95_residual_transfer_established_iff`, `art95_residual_transfer_negated_iff` |

Each pair of theorems characterises when a result is established and when it is negated. Every remaining input yields an undetermined result. A known failure defeats a conjunction even with an unknown input. A known alternative suffices in a disjunction. Negation leaves an unknown fact unknown.

Each of the 11 typed term lists shares a citation with its decision rule. Lean checks the presence and decoding of 31 selected phrases. A list of examples does not exhaust the legal categories. For instance, `art87ProfitRecipientTermsMap` decodes “出资人” as `.contributor`.

The challenge under Article 94(2) is confined to endowed legal persons. Other remedies, validity of resolutions, special legislation and registration facts require separate review.

[Source](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/NonprofitLegalPersons.lean) · [Evidence](../../../../data/semantic_coverage/civil-nonprofit-governance.json) · [Worked cases](../../topics/civil-commercial/civil-nonprofit-governance.md)

Local mutation run without a sample cap produced 186 candidates, 21 invalid and 165 valid. All valid mutants were killed.

```sh
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/NonprofitLegalPersons.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived
```
