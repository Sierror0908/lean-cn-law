---

## National Anthem Law · Required occasions, manner of performance and choice of version

[National Anthem Law of the PRC and Presidential Order No. 75](https://www.hmo.gov.cn/2026/08/21/ARTID1HoXzfgwQOKqL1VtN7c260821.shtml). The law was adopted and promulgated on 2017-09-01 and took effect on 2017-10-01. National ID `cn_02_042`. Module `CnLaw.Semantics.Constitutional.NationalAnthem.Performance`. Theorem prefix `CnLaw.Semantics.NationalAnthem`.

| Provision | Test and limits | Public theorems |
| --- | --- | --- |
| Art. 4, items 1–9 | Both people's congress and CPPCC sessions require an opening or closing under item 1. Item 5 requires a qualifying ceremony held or organized by a government organ. Grounds may overlap. Any established ground triggers the duty. Omission requires both a duty and confirmed nonperformance. | `required_iff`, `omission_iff` |
| Art. 6 | For any actual performance, a deviation from the annexed lyrics or score or a manner detrimental to the anthem's dignity suffices for breach. | `mannerBreach_iff` |
| Art. 10(1) with Art. 4 | A version breach requires an actual performance on a mandatory occasion with neither version used. Omission excludes this breach. If the standard score was absent and use of the official recording is unknown at such a performance, the result remains unresolved. | `versionBreach_iff`, `omission_excludes_versionBreach`, `recording_unknown` |

In synthetic tests, an ordinary CPPCC agenda item with all other grounds ruled out carries no Art. 4 duty. Switching to the closing triggers it. Leaving only item 9 unresolved leaves the duty unresolved. Even outside Art. 4, performing with a score inconsistent with the annex breaches Art. 6. At a flag-raising ceremony, either the standard performance score alone or the official recording alone excludes a version breach. Using neither during performance breaches Art. 10(1).

`FactStatus` distinguishes established, negated and unresolved facts. National skeleton S042 splits item 1 across two segments. CPPCC sessions remain within item 1. Reviewers should check the external basis for comparable occasions under items 2 and 5, residual grounds under item 9, significance, dignity and version identity, and the inclusive reading when both versions are used. Special diplomatic and military rules, sanctions and overall legality are outside scope. Independent legal review and Norm comparison remain pending.
