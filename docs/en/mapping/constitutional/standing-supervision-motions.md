---

## Joint motions, answers and removal votes in standing committees

[Law of the People’s Republic of China on Supervision by the Standing Committees of the People’s Congresses at All Levels](https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3737349.html) · `cn_02_039`. The [presidential order](https://www.forestry.gov.cn/c/www/szxx/594154.jhtml) made the amendment effective on 2024-11-08. The [list of laws in force as of 2026-08-28](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html) identifies this revision. The selected provisions match the repository mirror.

Module `CnLaw.Semantics.Constitutional.StandingSupervision.Motions` · Namespace `CnLaw.Semantics.StandingSupervision`

| Article | Conditions and effects | Proofs |
| --- | --- | --- |
| 51.1 | Written submission to the standing committee needs at least 10 members nationally, 5 in a province, autonomous region, municipality directly under the central government, autonomous prefecture or city divided into districts, and 3 at county level. | `question_iff`, `question_unknown` |
| 52.2 | An answer at the relevant special committee meeting gives proposing members the right to attend and speak. Other grounds for attendance are outside this test. | `special_right` |
| 53 | More than half of the proposers must be dissatisfied to request another answer. The further answer requires a request and a subsequent decision by the Council of Chairpersons or directors’ meeting. | `repeat_iff`, `request_only` |
| 54 | For an oral answer at either meeting the head of the questioned body must attend and answer. A written answer requires that person’s signature. | `reply_forms` |
| 56.2 | At least 1/5 of all members may jointly propose an inquiry in writing. The presiding body may decide on direct referral or first obtain a review and report from the relevant special committee before deciding to refer. | `inquiry_iff`, `referral_paths`, `fifth_edges` |
| 57.1–2 | Candidates must be standing committee members or deputies at the same level, nominated by the presiding body and approved by the standing committee. An interest in the matter bars membership even after approval. | `admission_iff`, `interest_bars` |
| 59 | The inquiry commission must report to the standing committee that formed it. The second result checks whether that committee then acted on the report. Such action is optional. | `report_path` |
| 61.3 | At least 1/5 of all members of a local standing committee at or above county level must join in writing, with the target covered by Article 60. The inquiry route requires a proposal by the directors’ meeting, a plenary decision to investigate and a later meeting deciding on the report. | `removal_iff`, `outside_local`, `later_iff` |
| 62.2 | Before submission to a vote, the person concerned may present a defence at the standing committee meeting or in writing. Circulation of written views is a separate question. | `defence_iff` |
| 62.3 | The vote must be secret and more than half of all members must vote in favour. Half of all members is insufficient even when the same count exceeds half of the proposers. | `ballot_iff`, `different_bases`, `missing_data`, `inconsistent_counts` |

For example, 6 out of 31 members fall short of 1/5 while 7 suffice. A decision at meeting 4 cannot itself be the later review at meeting 4. Meeting numbers express order only. Each check concerns a single case. Count distinct people. Missing counts, a zero base or a count above the base leave the count check undetermined. A wrong or unverified proposer under Article 61.3 or claimant under Article 62.2 leaves that route undetermined.

Verify membership, eligible targets, interests, actual sequence and the evidentiary basis for each decision externally. Supply unresolved or conflicting evidence as unknown. The model checks separate steps. It does not establish a right to question a particular body, verify the contents of a motion, decide whether an inquiry should be formed or determine the legal effect of removal. Articles 56.1 and 61.1–2 concern other proponents. The decision on direct referral under Article 61.3 is outside the inquiry route. No legislative defect is asserted.
