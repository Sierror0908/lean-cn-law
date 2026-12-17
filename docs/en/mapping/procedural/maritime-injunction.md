---

## Special Maritime Procedure Law, Arts. 51–58 and 60 · Maritime injunctions

[Statutory text](https://www.sh.msa.gov.cn/flfg/88248.jhtml) · `cn_09_005` · Checked 2026-12-16

Module `CnLaw.Semantics.Procedural.Maritime.Injunction`, namespace `CnLaw.Semantics.Maritime.Injunction`.

Adopted 1999-12-25, effective 2000-07-01. Compare Arts. 41–46 of the [Supreme People’s Court interpretation](https://www.njhsfy.gov.cn/zh/culture/detail/id/330.html). Fix one maritime claim and assess each stage separately. The venue analysis precedes suit and arbitration. Check Art. 41 separately for a foreign court already seised or a dispute submitted to arbitration. Art. 61 concerns later proceedings. Verify standing, facts and legal assessments externally. Unresolved evidence stays open.

Use legally counted time after external checks of event order, commencement and holiday adjustments. Do not round a partial minute down. Check court documents, enforcement procedure, written notice on an unsuccessful objection, return of security and damages jurisdiction separately under the interpretation. Art. 59 sanctions are outside scope.

| Article and proof | Findings and limits | Theorems |
| --- | --- | --- |
| [51](../../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L34) | To protect the claimant’s lawful interests, an order may require action or restraint by the respondent. | `direction_iff` |
| [52](../../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L61) | A pre-action application requires the maritime court at the place of the dispute. A forum clause cannot cure its absence. | `CnLaw.Semantics.Maritime.Injunction.wrong_place` |
| [53](../../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L57) | Changing either the forum clause or the arbitration clause leaves this venue test unchanged. | `agreements_neutral` |
| [54](../../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L76) | Require written application to the maritime court, reasons and supporting evidence. Check form only. | `CnLaw.Semantics.Maritime.Injunction.application_iff` |
| [55](../../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L134) | The court may order security. This ground for rejection requires an order and confirmed failure to comply. Pending compliance stays open. | `CnLaw.Semantics.Maritime.Injunction.security_iff`, `discretionary_security` |
| [56](../../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L112) | Require a specific claim, a legal or contractual breach requiring correction, and urgency with harm caused or aggravated by delay. | `conditions_iff`, `breach_and_worsening` |
| [57](../../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L157) | Reject on confirmed failure of Art. 56 or the Art. 55 ground. Absence of those grounds does not compel issuance. Rule within 48 hours or 2,880 minutes of accepting the application. | `rejection_iff`, `security_overrides`, `minute_boundary` |
| [58](../../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L192) | A dissatisfied party may seek reconsideration once within five days of receiving the ruling. The court has five days from receipt of the request to decide. Test each period independently without assuming admissibility. Enforce immediately despite reconsideration. An interested person’s objection requires a favorable judicial assessment to trigger revocation on this ground. | `first_only`, `CnLaw.Semantics.Maritime.Injunction.separate_clocks`, `no_stay`, `objection_not_enough` |
| [60](../../../../CnLaw/Semantics/Procedural/Maritime/Injunction.lean#L239) | A wrongful application entails liability for resulting loss to the respondent or an interested person. Revocation alone establishes neither error nor causal loss. | `CnLaw.Semantics.Maritime.Injunction.compensation_iff`, `revocation_distinct` |
