---

## Public Officials Sanctions Law · Article 49 correction and Article 60 restoration and compensation

[PRC Law on Governmental Sanctions for Public Officials](https://flk.npc.gov.cn/) (effective 2020-07-01, current text `cn_02_046`, checked 2026-12-15).
Module `CnLaw.Semantics.Constitutional.PublicOffice.SanctionRestoration`, namespace `CnLaw.Semantics.PublicOfficeRestoration`. Tracks [legal review claim #442](https://github.com/lean-cn-law/lean-cn-law/issues/442). The existing `PublicOffice/Restrictions.lean` is untouched.

| Provision | Rule and scope of proof | Public theorems |
|---|---|---|
| Art. 49(1) | Being held criminally accountable under law triggers the duty to impose a governmental sanction. | `criminalSanction_iff` |
| Art. 49(2) | Administrative punishment, a sanction being warranted, and investigation verification are all required before a sanction basis exists. | `adminSanction_iff` |
| Art. 49(3) | After a sanction under the prior two paragraphs, a lawful change of the original effective decision that affects the sanction requires corresponding re-handling. | `correctionRedetermination_iff` |
| Art. 60(1) | A changed sanction requiring adjustment is adjusted. Revocation restores rank and remuneration, arranges a corresponding post and restores reputation. Erroneous confiscation or recovery is returned or compensated. | `generalRemedy_iff`, `restorationDuty_iff`, `propertyReturn_iff` |
| Art. 60(2) | Compensation for remuneration loss is limited to situations under Arts. 57 and 58 where the sanction is revoked or mitigated. | `remunerationCompensation_iff` |
| Arts. 49, 60 | Where an Art. 49(3) correction revokes a sanction outside Arts. 57/58, restoration duty holds while the compensation trigger fails. Candidate back-pay readings are both `unverified`. | `correction_revocation_without_57_58_compensation`, `remedy_boundaries`, `backPay_candidates_unverified_and_disagree` |

**Synthetic comparison** Where an Art. 49(3) correction revokes a sanction outside Arts. 57/58, Art. 60(1) restoration duty holds but Art. 60(2) compensation conditions fail. If the case also falls under Arts. 57/58 and the sanction is mitigated, compensation holds. Unknown facts remain undetermined. The two back-pay candidates diverge on an Art. 49(3) correction revocation.

**Pending review** The specific grounds in Arts. 57 and 58 are not set out in this topic's statutory text and are external inputs only. Whether Art. 60(1) “recovering remuneration” necessarily includes back pay for the dismissal period, relative to the Art. 60(2) limit, is recorded as two `Interpretation.Candidate` readings, both `unverified` and outside the current rule set. No characterization as legislative defect, interpretive gap or deliberate leave is asserted. Defect-prevention only; not entered as a defect; pending legal review.
