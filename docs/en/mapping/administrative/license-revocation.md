## Licence revocation and reliance protection (`CnLaw/Semantics/Administrative/Licensing/LicenseRevocation.lean`)

Article 69 of the [Administrative Licensing Law of the PRC](https://qhca.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_954fae3da24640c396747eb94c697709.html), as amended with effect from 23 April 2019. The national library entries are `S043.s_69` and `S043` items `i_110` through `i_113`. The licence has been granted and the relevant facts established.

| Paragraph | Conditions and proofs |
|---|---|
| 1 | In statutory order, `Ground` covers abuse of power or neglect of duty by staff, excess of authority, breach of statutory procedure, an ineligible applicant or unmet statutory conditions, and other legal grounds for revocation. Under `first_iff`, at least one ground must hold and the granting agency or its superior must act on an interested party’s request or on its own initiative. |
| 2 | `obtainedBy` records deception, bribery or other improper means by which the licensee actually obtained the licence. Under `may_iff` and `must_iff`, discretion under paragraph 1 cannot excuse a concurrent duty under paragraph 2. The model does not infer jurisdiction under paragraph 2. |
| 3 | Under `public_interest_iff`, at least one route must apply and revocation must pose a risk of serious harm to the public interest. That assessment is external. Under `outside_iff`, the article gives no decision when neither route applies. |
| 4 | `compensation_iff` requires actual revocation under paragraph 1 causing damage to the licensee’s lawful rights and interests. Under `benefits_iff`, loss of protection concerns only benefits derived from the licence following actual revocation under paragraph 2. |

`Record` takes one actual basis at a time. Where grounds overlap, the model checks the reported basis and leaves remedies for joint reliance on both paragraphs open. `unsupported_iff` identifies records lacking the corresponding grounds or blocked by paragraph 3. `no_trigger_iff` covers no revocation and valid paragraph 1 revocation without the specified damage. Liability for failing to revoke, other remedies and the amount of compensation are outside scope.
