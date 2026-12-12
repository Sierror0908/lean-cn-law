## Enterprise Bankruptcy Law, Arts. 100, 101 and 106 — unfiled claims

`CnLaw/Semantics/CivilCommercial/Bankruptcy/BankruptcyComposition.lean` models a single unpaid claim with proportional payment. Other payment conditions are assessed separately. This checks the rule without classifying a defect.

- Art. 100(1)–(3). `outside_iff` characterizes all exclusions, including lack of an unsecured claim at acceptance, claims already filed or exempt from filing, no court recognition, invalidation, termination and private arrangements (Arts. 103–105). Zero principal, zero denominator and rates above one are excluded. `barred_iff` identifies the bar during performance.
- Art. 101. `rights_preserved` preserves both independently established amounts in either phase. The input already accounts for defenses including Art. 24 of the SPC Civil Code Security Interpretation.
- Arts. 100(3), 102 and 106. `completed_terms`, `split_exact` and `equivalent_terms` give the split for a claim of A fen at rate n/d. The amounts A × n/d and A × (d − n)/d sum to A without rounding. The first is zero at 0% and equals A only at 100%. Equivalent rates yield equal claims.
