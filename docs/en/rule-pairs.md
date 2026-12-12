# Checking exceptions and conflicting consequences

Evaluate each rule’s conditions and exceptions for the same parties, time and issue. A blocked rule produces no consequence. Both rules must remain active, their consequences must be mutually exclusive, and no established priority may resolve the pair before the model reports a conflict. The theorem `conflict_iff` proves the equivalence. Choose `.neither` only after establishing that no priority applies. An uninvestigated priority requires review. The caller establishes facts, applicable editions and priority. Statutory referrals to a competent authority have their own Legislation Law model. [Pair evaluator](../../CnLaw/Kernel/RulePair.lean) · [Statutory referrals](legislation-review.md) · [中文](../rule-pairs.md)

### A fixed-term labour contract expires during pregnancy

Consider one employee and employer in 2024. The agreed term of their contract has expired and the employee is pregnant. Expiry is the only ground for ending the contract in this example. The special rules for occupational injury are outside the facts. Article 44(1) of the 2012 Labour Contract Law provides for termination on expiry. Article 45, read with Article 42(4), requires extension until the relevant circumstance ceases. On the original expiry date the contract therefore continues. The obligation to extend derives from Article 45. [Official text](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html)

| Same contract and expiry date | Consequences |
|---|---|
| Translate Articles 44 and 45 in isolation and deliberately omit their relationship in a test | Both “ends today” and “continues today” survive. Their consequences are mutually exclusive. |
| Apply Article 45 as an exception to the expiry rule | Expiry is blocked and the extension rule independently applies. |
| Apply the priority of Article 45 to the two raw rules | Only extension survives. The two encodings agree on every input in this model. |

Before the original expiry date neither rule on expiry fires. This test detects a translation that loses the relationship between the provisions. [Model and general theorems](../../CnLaw/Examples/ExceptionCases.lean)

### Replay a corrected conflict from the first report

Two distinct persons could inherit from each other, died in the same event, and their order of death is unknown. Neither has other heirs. The archived translation of Civil Code Article 1121(2) checked only the person named first. Applied to the same pair in opposite directions, it yields both “A died before B” and “B died before A”. Neither direction takes priority. The corrected model reads the two persons together and leaves the order unresolved for these facts. Lean proves for every pair that the corrected model never returns both strict orders. [Article 1121](../../corpus/civil_code_succession.md) · [Community review and correction](https://github.com/lean-cn-law/lean-cn-law/pull/25)

Follow the [developer guide](developer-guide.md) and run `python scripts/search_boundaries.py --check` to regenerate the two assignments. Run `lake build` to check the labour rules and both succession models. The search pins the corpus digests and the generated proofs contain the actual inputs. [Generated Lean theorems](../../CnLaw/Generated/BoundaryWitnesses.lean) · [Athanasy-uni’s proposal](https://github.com/lean-cn-law/lean-cn-law/issues/14#issuecomment-7601123280) · [Catala examples on exceptions and priority](https://book.catala-lang.org/en/2-2-conditionals-exceptions.html)
