## Third-party results in contracts for work (Civil Code Articles 772 and 773)

This model covers ordinary contracts for work governed by Articles 772(1)–(2) and 773 of the [Civil Code of the People’s Republic of China](https://ipc.court.gov.cn/zh-cn/news/view-371.html), adopted on 28 May 2020 and effective from 1 January 2021 under Article 1260.

`CnLaw.Semantics.WorkDelegation`

- Establish the classification, actual delegation and scope of effective terms first. Unknown consent cannot be treated as absent. Article 772(1) generally requires the contractor to use its own equipment, technology and labor for principal work. The model distinguishes the default (`statutory`), a variation limited to that requirement (`resourcesOnly`) and agreed authorization to delegate this item (`authorizesTransfer`).
- Consent under paragraph 2 includes contractual authorization or separate consent. If separate consent also changes the paragraph 1 requirement, reflect that effect in the terms as well. Article 773 generally permits delegation of auxiliary work. The model checks only these articles and leaves additional contractual restrictions outside its scope.
- `rescission_iff` and `no_rescission_iff` prove that a single principal item delegated without consent suffices for this ground of rescission in any list. Conversely, if every delegated principal item has consent, this ground is absent, including for an empty list.
- `responsibility_at` identifies the legal basis for responsibility at each original position. `liability_count` counts repeated entries separately. A missing third-party result for work performed personally implies no exemption from responsibility for that work.

The existence of a ground does not itself terminate the contract. Exercise of the right, damages, the separate route under Article 787 and construction subcontracting under Article 791 are outside scope. The example tests the rule’s boundaries and makes no finding of a legislative defect.
