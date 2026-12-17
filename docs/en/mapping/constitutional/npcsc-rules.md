---

## Standing Committee procedures from notice to voting

An extra meeting is announced 6 days ahead. Does the shorter notice qualify? The answer depends on how the meeting was called. Necessity for an extra meeting alone cannot settle the question.

[Rules of Procedure of the Standing Committee of the National People’s Congress of the People’s Republic of China](https://www.hmo.gov.cn/2026/08/21/ARTIN8oeMqeizcyhnc952f5I260821.shtml) · cn_02_012 · amended 2022-06-24 · [amendment effective 2022-06-25](https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3516462.html) · [current legislation list](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_90e35faa8fc8479eb86162a3bcfaca14.html)

On 2026-12-17 the cited passages were checked against the official web text and the pinned mirror. No wording differences were found. The [Lean module](../../../../CnLaw/Semantics/Constitutional/NpcscRules/Proceedings.lean) uses the namespace `CnLaw.Semantics.NpcscRules`. Article and paragraph numbers appear below.

| Provision | Conditions and limits | Proofs |
| --- | --- | --- |
| 6.1 | Compare the ordinary interval with 2 calendar months. Necessity for an extra meeting and special need for a meeting called at short notice are separate facts. A different interval alone does not establish a violation. | `ordinary_interval` |
| 7.1–2 | Attendance must exceed half of all members. With exactly half in person and 1 more by video, both special circumstances and a Council of Chairpersons decision must be confirmed. Otherwise the pivotal count is unresolved. If even all video attendees cannot suffice, quorum fails. A total of 0 or excess attendance is unresolved. | `attendance_invalid`, `video_decisive`, `attendance_insufficient`, `attendance_cutoff` |
| 9 | For notice given, count at least 7 calendar days in advance, including day 7. At 6 days only an actual short-notice call qualifies for the exception. An extra meeting alone does not qualify. An unknown call type leaves this case open. | `notice_cutoff`, `extra_short_notice` |
| 18.1–3 | Motions must fall within the Standing Committee’s powers. The Council of Chairpersons can submit directly for deliberation. For paragraph 2 sponsors the Council can decide on inclusion directly or after committee review and report if referred. For members, 9 signatures fall short and 10 suffice. A decision against inclusion on this route requires a report to the meeting or an explanation to the sponsors. | `referral_sequence`, `proposal_routes`, `rejection_duty` |
| 39 | At least 10 members must submit in writing during a meeting. State Council departments are listed targets but absent from Article 18 paragraph 2. The reverse holds for the Central Military Commission and NPC special committees. Other grounds remain open outside each list. | `interpellation_conditions`, `distinct_roles` |
| 44.1 | Plenary and joint group speeches and a 2nd group speech on the same question have a 10-minute limit. The first group speech has 15 minutes. Exactly 600 or 900 seconds fits, 1 more exceeds the ordinary limit. Unmatched rounds have no determined cap here. Extension requires a prior request and consent from the presiding officer. Its length needs separate evidence. | `speech_cutoffs`, `extension_conditions`, `unlisted_speech` |
| 46 | Amendments must be voted on first. A record of a prior amendment vote despite no amendment leaves compliance unresolved. | `amendment_pending` |
| 47 | Individual voting remains available for appointments, removals and dismissals. A combined vote depends on circumstances. Uncertainty about them does not preclude individual voting. | `ballot_options` |
| 48.1–2 | The default is an anonymous electronic vote. Either a malfunction during use or video attendance by the member calls for a show of hands or another method. Both must be ruled out to select the default. Remaining cases are unresolved. | `method_routes` |

Inputs use verified month intervals, notice lead days, distinct member counts and speech durations in seconds. Unknown facts retain a separate status. The checks do not determine notice contents or recipients, the contents of an interpellation, the order among several amendments, approval of a specific alternative voting method or the validity of a resolution.

Article 7 reuses the quorum calculation in `PublicOffice.StandingVote`. Article 45 already tests passage against **all members**. That evidence remains registered separately. These proofs cover selected conditions and await legal review.
