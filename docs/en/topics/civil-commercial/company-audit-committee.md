# Audit committee membership and voting in a company limited by shares

[中文](../../../topics/civil-commercial/company-audit-committee.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Company/CompanyAuditCommittee.lean) · [Corpus](../../../../corpus/company_law.md#L673)

The model covers Article 121(1)–(5) of the [PRC Company Law](https://jiangsu.chinatax.gov.cn/art/2023/12/29/art_23636_979.html), revised on 29 December 2023 and effective from 1 July 2024 under Article 266. It assumes an ordinary unlisted company limited by shares whose articles establish an audit committee within the board to exercise the powers of the board of supervisors, with no board of supervisors or individual supervisor. It excludes limited liability companies under Article 69, other supervisory arrangements under Articles 130 and 133, listed company procedures under Article 137 and other committees under Article 121(6).

## Check the roster before counting votes

Supply the complete roster with a unique, consistent identifier for each person. The model rejects duplicate identifiers and requires at least three members, all directors. Employee representative directors may serve. For each member, establish whether they hold another post in the company or have any relationship with it that could impair independent and objective judgment. The model reads paragraph 2 as requiring the same strict majority to satisfy both restrictions. If three of four meet each test separately but only two meet both, the committee fails the check.

Each member has one state among absent, present without voting in favour, and voting in favour. Other statutory and charter procedures, including any applicable attendance requirements, are checked externally. If composition or procedure fails the check, `vote` returns `none` without deciding legal validity. Otherwise, n members require at least ⌊n/2⌋ + 1 votes in favour. With membership size and affirmative votes fixed, attendance does not change the result, though passage implies majority attendance.

Suppose three of four members meet both restrictions, three attend and all other procedures are satisfied. Two affirmative votes carry a majority of those present but reach only half of all members, yielding `some false`. If the third attendee also votes in favour, the result is `some true`. This verifies a rule and makes no finding of a legislative defect.
