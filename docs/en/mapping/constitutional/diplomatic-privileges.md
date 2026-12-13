## Jurisdiction and enforcement for mission administrative and technical staff and their families

The [PRC Regulations on Diplomatic Privileges and Immunities](https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/200403/t20040304_9276664.shtml) were adopted, promulgated and effective on 5 September 1986. The [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Immunity.lean) covers invocation of civil or administrative immunity and immunity from execution of judgments under the first sentence of Article 20(2). Facts may be established, negated or undetermined. The theorems use the namespace `CnLaw.Semantics.DiplomaticPrivileges`.

| Provisions | Public theorems | Rule and limits |
|---|---|---|
| 20(2) | `eligible_iff` | Staff qualify, as do spouses and minor children living with them. Each claimant must be neither a Chinese citizen nor a permanent resident in China. |
| 25(3), 14(2) | `prohibited_iff`, `listed_iff` | Private-capacity succession proceedings form a separate exception. The other covers suits concerning professional or commercial activity in China for personal gain outside official duties. |
| 15(1)–(2), 20(2) | `canInvoke_iff` | Only official acts can qualify. Express waiver by the sending government or a directly related counterclaim after initiating proceedings precludes invocation. |
| 14(3), 15(3) | `executionImmune_iff`, `execution_unresolved` | In listed suits the exception requires that execution infringe neither person nor residence. Waiver of jurisdictional immunity does not waive execution immunity. For an eligible person in an unlisted suit, uncertainty about separate express waiver leaves the result open. |
| 20(2), 14, 15 | `private_unlisted_split` | For an eligible person, an unofficial act outside the listed suits precludes invocation of jurisdictional immunity while immunity from execution continues unless expressly waived separately. |

**Review question**　Change the private lease in [screening record 76ab3bf5ec4e](../../../../reports/national_300_semantic_audit/all_screened.jsonl#L220) to private-capacity succession proceedings. If execution infringes neither person nor residence, execution immunity falls away. If it infringes the residence, immunity remains. Removing the residence condition in an isolated test broke both the general proof and the example.

The screening label `constructiveLeave` awaits legal review. Review the scope of the proviso in Article 20 against Articles 31, 32 and 37 of the [Vienna Convention on Diplomatic Relations](https://www.mfa.gov.cn/web/wjb_673085/zfxxgk_674865/gknrlb/tywj/tyqk/200404/t20040408_7949263.shtml). The model leaves reciprocity, treaties, reservations and bilateral agreements under Articles 26–27 open. It does not decide other capacities, actual jurisdiction or lawfulness of execution. Independent Norm comparison is pending.
