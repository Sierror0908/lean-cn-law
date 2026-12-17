## Research projects, staff responsibilities, fiscal spending and instrument sharing

[Law of the People’s Republic of China on Progress of Science and Technology](https://www.most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/202201/t20220118_179043.html) · cn_04_019 · Revised 2021-12-24 · Effective 2022-01-01 · [NPC catalogue of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=11)

Module `CnLaw.Semantics.Administrative.SciTechProgress.ResearchResources` · Namespace `CnLaw.Semantics.SciTechProgress.ResearchResources`

Quoted passages agree across the ministry website and the pinned mirror. For an ineligible or unverified actor, individual permission, prohibition and relief remain undetermined. A negative finding concerns only the condition tested.

| Provision | Conditions and limits | Theorems |
| --- | --- | --- |
| 60.2 | For research institutes and higher education institutions established with fiscal funds, science and technology staff must discharge their duties, complete their regular work, avoid conflicts of interest and obtain employer consent to earn lawful part-time income. Consent cannot cure a conflict. | `part_time_iff`, `consent_insufficient` |
| 67.1 | The prohibition requires a science and technology professional, a science or technology activity and dishonest conduct in that activity. Project failure alone does not establish dishonesty. | `dishonesty_iff` |
| 68.1 | Relief concerns a professional undertaking highly exploratory, high-risk R&D who could not complete it despite due diligence. Original records or other evidence must substantiate this. With all other conditions met, unresolved evidence leaves relief open. A positive evidentiary finding conflicting with a negative finding on diligence or inability also leaves it open. | `failure_iff`, `conflicting_proof`, `separate_inquiries` |
| 86.1 | Compare national fiscal spending on science and technology with national recurrent fiscal revenue, each relative to its own positive base for comparable periods. Equal rates fail. Adding 1 fen to current spending breaks the tie in its favour. Subtracting 1 fen still fails where spending was at least 1 fen. | `incomparable_iff`, `growth_iff`, `growth_cent` |
| 94.1 | Joint review covers large scientific instruments or equipment purchased primarily with fiscal funds. Whether that source predominates requires separate verification. | `review_iff` |
| 102.2 | The manager checks statutory or administrative confidentiality requirements per matter. Ordinarily it publishes sharing rules and usage information and arranges access under the rules. Joint publication is assessed only when both items follow the ordinary route. Confidential matters follow the applicable provisions. | `sharing_paths`, `publication_iff` |
| 111.1 | Both readings require a duty holder who failed to fulfil the sharing duty after purchase in breach of the law. If the actor is outside that scope or unverified, both results remain open. Only the conditions for an order to correct are tested. | `funding_split`, `single_source_pending`, `performance_controls`, `uncertain_subject` |

Article 86 uses relative growth. When spending rises from 100 to 102 fen and recurrent revenue from 1000 to 1010 fen, spending has the smaller increase in amount but the higher rate. A zero base or unverified comparability leaves the result open. This test does not assess overall investment growth.

**Question for legal review**　Does “and” in Article 111 require both sources or list alternative sources? For an established sharing breach involving fiscal funds alone, the first reading fails and the second succeeds. Neither hypothesis has been adopted. The [State Council opinion](https://www.most.gov.cn/szyw/yw/201501/t20150126_117930.html) calls for stronger duplication checks. [Article 2 of the ministry’s evaluation rules](https://www.most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/gfxwj/gfxwj2026/202601/t20260116_195736.html) defines the scope of evaluation. These do not settle the scope of liability here. Duplication alone does not establish a violation in this model, and confidentiality does not imply a blanket exemption from sharing.

Article 60 covers part-time work only, leaving entrepreneurship while on leave outside scope. Article 68 addresses inability to complete the project only. Articles 32 and 34 remain with the existing project intellectual property module. Independent provision-by-provision comparison and legal review remain pending.
