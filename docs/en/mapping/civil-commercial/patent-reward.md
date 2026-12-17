## Default minimum rewards for service inventions

[Patent Law, Article 15(1)](https://www.cnipa.gov.cn/art/2020/11/23/art_97_155167.html) (amended in 2020, effective 1 June 2021) distinguishes a reward from reasonable remuneration for exploitation. For a confirmed inventor or designer of a service invention, the unit granted the patent owes a reward even before exploitation (`reward_without_remuneration_iff`). Once exploitation begins, both duties have arisen (`both_due_iff`). Whether either has been discharged is a separate question. The national coverage entry covers only this article.

Given a duty to reward, `CnLaw.Semantics.PatentReward` compares the same amount per patent under the first paragraph of each provision of the Implementing Regulations. The earlier text refers to the then Article 16 of the Patent Law and the later text to Article 15.

| Patent | [Article 77, effective 1 February 2010](https://www.cnipa.gov.cn/art/2015/9/2/art_98_28203.html) | [Article 93, effective 20 January 2024](https://www.cnipa.gov.cn/art/2023/12/21/art_98_189197.html) | Meets only the earlier minimum (yuan) |
| --- | ---: | ---: | --- |
| Invention | 3000 yuan | 4000 yuan | [3000, 4000) |
| Utility model or design | 1000 yuan | 1500 yuan | [1000, 1500) |

The default applies only when neither an agreement with the inventor or designer nor lawfully adopted internal rules specify the form and amount of the reward. Either arrangement yields `none` in both editions (`excluded_iff`). This leaves the reward duty intact. Validity and coverage require separate assessment.

`exits_iff` proves the exact intervals in the table. `new_implies_old` rules out the reverse change. `boundary` checks zero, one fen below each minimum and equality. The comparison leaves open the applicable edition, the three-month deadline, preferential rewards under paragraph 2, allocation among recipients and the amount of remuneration for exploitation.
