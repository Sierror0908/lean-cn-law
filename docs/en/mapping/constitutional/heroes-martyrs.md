---

## Heroes and Martyrs Protection Law — Online infringement and public reports

[PRC Law on the Protection of Heroes and Martyrs](https://tyjr.sz.gov.cn/gkmlpt/content/3/3105/post_3105614.html), adopted on 27 April 2018 and effective on 1 May 2018 under Article 30. The edition key for `cn_02_045` is the effective date. Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.OnlineProtection`, namespace `CnLaw.Semantics.HeroesMartyrs.OnlineProtection`.

| Provision | Trigger and limits | Public theorems |
| --- | --- | --- |
| Art. 23(1) | When competent authorities including cyberspace, telecommunications and public security authorities discover either publication or transmission during lawful supervision, they must require the operator to stop transmission, take measures such as removal and take other necessary measures. Foreign origin additionally requires notification of relevant institutions to block dissemination. | `requireMeasures_iff`, `blocking_iff`, `unknownOrigin`, `transmissionOnly` |
| Art. 23(2) | An operator discovering a post by its own user must immediately stop transmission, take measures such as removal, prevent further spread, preserve records and report to the competent authorities. In this scenario the penalty cross-reference also requires a finding of failure to take disposal measures. | `operatorEffect_iff`, `referralBoundary` |
| Art. 24 | Any organization or individual may report infringement of protected rights and interests or another violation of this law to relevant departments. Receipt triggers prompt handling in accordance with law, independently of substantiation. | `mayReport_iff`, `mustHandle_iff`, `receiptBoundary`, `otherViolationOnly` |

Article 23 covers information infringing the name, likeness, reputation or honor of heroes or martyrs through insult, defamation or other means. This classification, competence, discovery, origin and measures taken require external findings. Article 24 extends beyond online conduct. Unknown facts remain unresolved. A negative result excludes only the trigger tested. No fixed duration is assigned to immediate or prompt action.

In a synthetic transmission-only case, changing domestic to foreign origin adds the blocking notice while preserving the general direction. Unknown origin leaves the notice unresolved. Operator discovery of a user post requires separate evidence. Another violation alone suffices for the right to report. Before receipt, the handling duty has yet to arise.

Articles 49, 52 and 69 of the [Cybersecurity Law as amended in 2025](https://www.cac.gov.cn/2025-12/29/c_1768735112911946.htm) separately address records, reporting and regulatory directions. Failure to take measures is an aggregate input. Partial compliance awaits legal review. The model neither excuses failure to report nor computes penalties. Independent Norm comparison is pending.
