## Company Law Articles 222–223 and liability for pre-division debts (`CnLaw/Semantics/CivilCommercial/Company/CompanyDivision.lean`)

Article 222 requires a corresponding division of property, a balance sheet and an inventory. From the division resolution, the company has ten days to notify creditors and thirty days to announce the division in a newspaper or on the National Enterprise Credit Information Publicity System. Property division, internal debt allocation, notice, objection and announcement are separate background facts. Holding the debt, division time and agreement fixed, `background_independent` proves that varying these facts leaves the result unchanged. Procedural compliance is outside the model.

The Article 223 query covers any company on the successor roster. Event indices encode actual ordering, including within a day. Debts arising at or after division return `outside` (`outside_iff`). For earlier debts the following rules apply.

- Without agreement, any internal assignment to a single company and silence after notice preserve joint and several liability (`no_agreement`, `internal_and_silence`).
- Given an agreement, the default survives exactly when it is unwritten, concluded at or after division, concerns another creditor or debt, or leaves repayment unchanged (`joint_iff`).
- A qualifying sole obligor clause distinguishes the named company from all others (`sole_allocation`, `excluded_iff`). Other qualifying arrangements return `consultTerms` for interpretation (`other_terms`).

The roster, balance and validity of agreements require external verification. Supply one agreement made by the original company for evaluation or a confirmed absence of agreement. Uncertain evidence, conflicting agreements, other grounds of liability and internal recourse require separate assessment. No legislative defect is alleged.
