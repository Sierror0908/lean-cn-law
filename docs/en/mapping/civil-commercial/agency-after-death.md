## Civil Code agency after the principal’s death (`CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencyAfterDeath.lean`)

Source: `corpus/civil_code_general.md`, General Provisions, Chapter VII, Section 3. Facts about agency by agreement are externally established, including constructive knowledge, recognition by heirs and purpose. Event ordinals preserve order without rounding to days. The first act concerns actual performance in the same matter and excludes mere preparation. Article 174, paragraph 2 on analogous application to terminated legal persons and unincorporated organizations is outside scope.

| Provision and boundary | Executable definitions | Universal theorems |
|---|---|---|
| Article 173(4), death of the principal. Exclude non-natural principals, acts at or before death, excess of authority, other termination grounds and a first act later than the act assessed | `Facts`, `deathGround`, `inScope` | `outside_iff` |
| Article 174, paragraph 1, any ground or none | `assess`, `Result` | `effective_iff`, `no_basis_iff` |
| Actual or constructive knowledge excludes item 1. Exact conditions under which changing actual knowledge alone changes the outcome | `knows`, `shouldKnow` | `aware_iff`, `knowledge_changes_iff` |
| With actual knowledge and items 1–3 excluded, item 4 requires action strictly before death and continuation for the heirs’ benefit | `firstAct`, `death`, `forHeirsBenefit` | `continuation_iff`, `late_start` |
