## Administrative penalties, grounds for non-imposition and decision procedures

[Administrative Penalty Law of the People's Republic of China](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html) (national identifier `cn_04_026`). The [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=11) records the 2021 revision. Revised on 2021-01-22, effective 2021-07-15 under Article 86. The relevant provisions in the fixed mirror match the text published by the Ministry of Industry and Information Technology.

### New models

Module `CnLaw.Semantics.Administrative.AdministrativePenalty.DecisionRules`. Each assessment concerns one proposal or one violation by the same party. Unverified facts remain unresolved. Failure of one ground does not establish a duty to impose a penalty.

| Provision | What changes the result | Proof |
| --- | --- | --- |
| 13 and 14, paragraph 1 | Implementing rules need a higher norm and must respect its conduct, penalty type and range. Departmental rules look to statutes and administrative regulations. Local government rules also consider local regulations. | `specification_iff` |
| 13 and 14, paragraph 2 | Independent authority concerns violations of administrative order where the relevant higher norms have yet to be enacted. With only a local regulation in place, departmental rules may still establish warnings or public criticism. Local government rules lose this route. | `regional_difference` |
| 13 and 14, paragraph 2 | Check the applicable fine cap set by the State Council or the provincial-level people's congress standing committee respectively. A positive amount at the cap qualifies. One fen above fails. Zero, missing amounts and unknown caps leave the amount test unresolved. | `fine_range`, `unresolved_fine`, `distinct_caps` |
| 32(1), items 1–5 | If a penalty is imposed, any ground requires a lighter or mitigated penalty. Cooperation must involve meritorious assistance. All five grounds must be ruled out to exclude this article. | `mitigation_absent` |
| 33(1)–(2) | A minor violation promptly corrected without harm requires non-imposition. A first violation with minor harm and prompt correction permits non-imposition. Sufficient proof by the party of absence of subjective fault requires non-imposition unless a statute or administrative regulation provides otherwise. | `grounds_differ`, `proof_required`, `first_offence` |
| 33(1)–(2) | First occurrence and minor harm alone do not suffice without prompt correction. Conflicting reports of no harm and actual minor harm leave the combined assessment unresolved. | `correction_limits`, `conflicting_reports` |
| 60 | From case filing to decision, 89 and 90 counted days qualify, 91 is late. A special statute, regulation or rule, uncertainty about its applicability or a missing count leaves timeliness unresolved. | `decision_late`, `decision_unknown` |

Article 33 treats minor harm as actual harm. The model does not extend the second sentence to no harm. First occurrence, severity, promptness and sufficiency of proof require external findings. Insufficient evidence does not prove fault. Article 32 grounds remain separate and do not override mandatory non-imposition. The educational duty in Article 33(3) is outside scope. Article 60 uses externally verified counts without applying Article 85's working-day list or deciding the validity of a late decision.

### Existing proofs registered here

| Provision and module | Boundary | Proof |
| --- | --- | --- |
| 36(1)–(2) · `Shared.StatutoryTimePeriodBridge` | Normally 2 years, extended to 5 for harm involving citizens' life and health safety or financial security. Continuous or continuing conduct shifts the start to its end. Special statutes are separate. Agreement with fixed spans of 730 or 1825 days is proved only when calendar spans match. | `admin_penalty_exact_agrees_when_span_matches` |
| 51 · `OnSiteFine` | Conclusive facts, statutory basis and no special statute. A single warning or a positive fine up to and including 200 yuan for citizens or 3000 yuan for legal persons or other organizations. Another 0.01 yuan exceeds the cap. | `fine_iff`, `warning_iff` |
| 63(1) · `Hearing` | Any proposed sanction under items 1–4, another serious penalty or another circumstance prescribed by statute, regulation or rule triggers notice of hearing rights. Large amounts are assessed externally. | `inform_iff` |
| 64(1), items 1–2 · `Hearing` | Article 85 counts working days. Requests within 5 working days after notice include day 5. Both time and place must reach the party and relevant persons at least 7 working days in advance. A late request does not imply a ban on hearings. | `organize_iff`, `notices_iff`, `two_deadlines` |

From 2023-03-11 to 2025-03-11 the leap day makes 731 days. A fixed 730-day approximation cuts the period short. Article 51 limits on-the-spot decisions and cannot supply rulemaking caps. Existing models use verified inputs. A missing notice element means confirmed omission. Article 72 surcharges retain their existing registration.
