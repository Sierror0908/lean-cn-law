## Who may implement or transfer a research result?

[PRC Law on Promoting the Transformation of Scientific and Technological Achievements](https://www.most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/201512/t20151204_122621.html), amended in 2015, effective 2015-10-01 (`cn_04_028`). The 9 excerpts match the Ministry of Science and Technology text and the pinned mirror. Module `CnLaw.Semantics.Administrative.ResearchCollaboration.ResultRights`, namespace `CnLaw.Semantics.ResearchCollaboration.ResultRights`.

| Provision | Facts and effect | Proof |
| --- | --- | --- |
| 2(1) | A practical R&D result qualifies if it arose from assigned work or relied mainly on the unit’s material and technical resources. Without an assignment, uncertain reliance leaves its status open. | `service_iff`, `unverified_resources` |
| 19(1) | For a service result acquired by a state-established research institution or university, the institution must support conversion by a creator or participant under its agreement with them, provided ownership stays unchanged. | `support_iff`, `change_blocks_support` |
| 19(2) | The ban on obstruction covers creators and project leaders. Participation alone does not establish either role. | `obstruction_iff`, `lead_without_authorship` |
| 40 | The completing unit and other collaborating units must allocate rights by contract. Terms displace the defaults on the matter covered. Silence leaves the duty intact. | `silence_does_not_waive_duty`, `contract_priority` |
| 40(1)–(2) | Absent terms, the completing unit retains rights in the original result if there is no new invention. Joint rights in a new invention do not automatically extend to the original result. | `allocation_split` |
| 40(3) | Absent terms, each party may implement a result produced in collaboration, while transfer requires all parties’ consent. Both rules can apply without a new invention. Uncertain terms do not establish silence. | `consent_missing_iff`, `implementation_without_consent`, `uncertain_contract` |
| 41 | Collaborators must agree on confidentiality. Disclosure or permission for others to use the technology is prohibited if it breaches the agreement or the right holder’s secrecy requirements. The latter still matter without an agreement. | `secrecy_agreement_pending`, `prohibition_iff`, `implementation_not_release`, `pending_holder_requirement` |
| 42(3) | Employees may neither transfer a service result without authorization nor disguise a transfer. Prior agreed conversion gives no immunity for a separate disguised transfer. | `transfer_iff`, `agreement_no_immunity` |

In Article 40 the parenthesized numbers denote items. Check one matter at a time if a contract covers only some rights. For example, if it allocates ownership but says nothing explicit about transfer, first determine whether its terms cover transfer. Keep that question open until verified. Only use the corresponding output for each matter.

Article 40 allows a party to implement a result in the stated circumstances. Article 41 can still prohibit letting another person use the technology in breach of the right holder’s requirements. These are separate acts. No statutory defect is inferred.

Identity, principal reliance on resources, the scope of an agreement, consent and disguised transfers require evidence. The model keeps unverified facts distinct from negative findings. It does not decide appropriation under Article 19(2), internal secrecy rules or post-employment restrictions under Article 42(1)–(2), patent rights, transaction validity or damages.
