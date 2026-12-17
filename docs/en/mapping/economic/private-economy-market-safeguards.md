## Equal access, enforcement and compensation for changes to commitments

[Private Economy Promotion Law of the People’s Republic of China](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202506/t20250609_1960123.html), adopted 2025-04-30, effective 2025-05-20 under Article 78. The [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=22) lists the 2025 text. The quoted passages match the repository mirror. National identifier `cn_05_068`, module `CnLaw.Semantics.Economic.PrivateEconomy.MarketSafeguards`, namespace `CnLaw.Semantics.PrivateEconomy.MarketSafeguards`.

| Provision | Question and boundary | Proofs |
| --- | --- | --- |
| 10 | An economic organization may invoke equal access for lawful entry outside the negative list. A listed field or uncertain list status leaves entry unresolved. | `entry_iff`, `listed_open` |
| 11(1) | Governments at all levels and their relevant departments must review measures affecting business operations during formulation. | `drafting_iff` |
| 14(2) | Restriction or exclusion of a private economic organization suffices in bidding, government procurement or another public resource transaction, subject to statutory exceptions. | `trade_iff` |
| 71(1.1) | An in-scope measure must have been issued without review or without passing it for this ground for correction to apply. A draft alone falls short. Conflicting reports of no review and a pass leave the result open. | `policy_iff`, `draft_only`, `inconsistent_review` |
| 71(1.2) | Even proven exclusion in government procurement leaves this ground for correction unresolved while the statutory exception is uncertain. | `exception_controls` |
| 24(2) | A financial institution’s unilateral early recall of a loan to a private economic organization also requires breach of their agreement for contractual liability on this ground. | `recall_iff` |
| 61(3) | For a unit acting against a private economic organization, check unlawful fees and fines lacking a basis in law or regulations separately. Forced contributions are independently prohibited. Unconfirmed or out-of-scope parties leave all three open. | `independent_burdens`, `outside_unit` |
| 62 | For sealing, seizure or freezing, check statutory conditions, procedure and all three property distinctions. Exceeding authority, scope, amount or duration defeats compliance. | `safeguards_iff`, `ownership_matters`, `any_excess` |
| 64(1) | Cross-regional enforcement requires authority, conditions and procedure. State organs may negotiate jurisdictional disputes. Ordinary referral to a common superior requires failed negotiations. A special statute or uncertainty over it leaves both procedural questions open. | `remote_iff`, `referral_iff`, `negotiation_stage`, `special_rule` |
| 70(1–2) | When local governments or their relevant departments change a policy commitment or contractual term for national or public interest needs, they must act within statutory powers and follow statutory procedure. Compliance leaves compensation for resulting loss intact. | `compensation_iff`, `regular_change` |

Each test concerns one event. External evidence determines party status (including Article 77), list coverage, statutory exceptions, powers, limits and causation. Facts can be established, negated or unresolved. A negative result addresses only the specified route. Article 71 tests the grounds for correction separately and does not decide discipline. Article 61 does not specify a recipient again in the fine clause. The common recipient here limits the scenarios tested.

Article 62 asks whether the authority distinguished unlawful proceeds, other case-related property and lawful assets, organizational and personal assets, and property of persons involved and outsiders. Ownership alone establishes no power to freeze. An absence of authority counts as exceeding it. Custody and specific limits are outside the calculation. Under Article 64, a denial of a dispute coupled with reported failure to negotiate an agreement leaves both steps unresolved.

Article 70 uses the parties in paragraph 1. Paragraph 2 treats the two interests as alternatives and tests loss separately from procedure. This does not resolve the validity of the change, quantify loss or extend compensation to early loan recall. The existing Payments module covers Articles 67, 68 and 73.
