## Stepparent and stepchild relations and claims for living expenses (`CnLaw/Semantics/CivilCommercial/Family/Stepfamily.lean`)

Articles 18 and 19 of the [SPC Marriage and Family Interpretation II](https://www.court.gov.cn/zixun/xiangqing/452771.html) took effect on 1 February 2025 under Article 23. `sources_exist` checks the three paragraph locations in the corpus. This model verifies the existing rules.

Under Article 18, the court starts with the duration of shared residence and considers daily care, family education, contributions to child support and other factors. Both paragraphs use the same finding `raised` about upbringing and education for the same pair. The model sets no minimum duration. Boolean inputs represent established facts.

- **Article 19(1)**　After the biological parent and stepparent divorce, a party claims that the Civil Code provisions on parent–child relations should cease to apply. If the stepparent raised and educated the stepchild and neither exception applies, the court must uphold the claim (`mustSupport_iff`). Either lawful adoption or continued shared residence of the stepparent and stepchild blocks this route (`either_exception_blocks`).
- **Article 19(2)**　The model takes termination of the relationship as an independent fact (`support_before_termination`). A stepparent lacking both capacity to work and means of subsistence seeks living expenses from an adult stepchild they raised and educated. Absent past abuse, abandonment of the stepchild or a similar exclusion, `forDiscretion` passes the circumstances of upbringing and the adult stepchild’s ability to pay unchanged to the court for consideration (`discretion_iff`, `no_discretion_iff`). `none` excludes only this route to relief.

For example, after divorce, with no adoption and no continued shared residence, a qualifying claim under paragraph 1 must succeed. After termination, the stepfather who lacks both capacity and means can obtain discretionary consideration if the remaining conditions hold. Changing only the finding of past abuse to true yields `none` (`abuse_boundary`). The model determines neither an award nor its amount.

---
