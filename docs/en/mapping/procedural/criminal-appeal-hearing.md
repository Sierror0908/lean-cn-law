## When may a criminal appellate court proceed without a hearing? (`CnLaw/Semantics/Procedural/CriminalProcedure/CriminalAppealHearing.lean`)

The [Supreme People’s Court Interpretation on the Application of the Criminal Procedure Law of the People’s Republic of China](https://www.court.gov.cn/zixun/xiangqing/286491.html) (Fa Shi [2021] No. 1) took effect on 1 March 2021. Article 655 simultaneously repealed Fa Shi [2012] No. 21. This analysis checks how three provisions of the 2021 text interact. It makes no finding of a legislative defect.

### Check the case and the grounds for remand

List each defendant once in the same case. A case with neither an appeal nor a procuratorial protest is outside scope. Supply established facts and verify the scope of the death sentence category, the validity of appeals and any other mandatory hearing grounds separately.

- Article 393(1)(1) applies to appeals. A single objection must come from a defendant, a private prosecutor or a statutory representative of either, concern first-instance findings of fact or evidence, and potentially affect conviction or sentencing. Separate objections cannot supply different elements.
- Article 393(1)(2)–(4) covers appeals in death sentence cases, procuratorial protests and other cases requiring a hearing. The proof `coDefendantAppeal` covers paragraph 2 regardless of the defendants’ positions in the list.
- Article 394 covers unclear facts and insufficient evidence in the original judgment (one composite finding) or a procedural violation under Article 238 of the Criminal Procedure Law. Both routes require a finding on review that remand is necessary. Set `needsRemand` only if remand is lawful and necessary. Check restrictions on repeated remands separately. Without a review finding the exception is inactive. If neither Article 393 nor the exception applies, these provisions leave the decision unresolved.

### Duties when proceeding without a hearing

`omissionPlan` checks a proposed omission. The remand exception leaves a hearing available. An unresolved case requires separate confirmation of lawful grounds for omission. Mandatory hearing and out-of-scope cases yield no plan.

Article 400 requires questioning the defendant, hearing the views of other parties, defenders and litigation agents, and having every panel member read the case file. Written review opinions must be submitted when necessary. The proof `allOmissions` shows that every accepted plan includes the first five duties. Necessity affects only the last duty. The list does not certify performance.
