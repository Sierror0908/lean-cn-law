---

## Black Soil Protection Law · Excavation and illegal trade

[PRC Black Soil Protection Law](https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019525.shtml), adopted 2022-06-24, effective 2022-08-01. Module `CnLaw.Semantics.Ecology.BlackSoil.Trade`, theorem prefix `CnLaw.Semantics.BlackSoil`.

| Provision | Rule checked | Theorems |
| --- | --- | --- |
| Art. 20, sentence 2 | Any organization or individual engaging in clandestine excavation, excessive excavation or illegal trade in black soil falls under this prohibition. | `ban_iff` |
| Art. 37 | In forest land and other listed or similar areas, apply Art. 32 by reference only if relevant laws lack a provision for the conduct. Unverified coverage remains open. | `access_iff`, `special_boundary`, `special_pending` |
| Art. 32(1) | Either form of excavation triggers heavier punishment under land administration or other applicable rules. Trade rates do not determine this penalty. | `digging_iff` |
| Art. 32(2), seller | Confiscate illegally sold soil and unlawful proceeds and impose CNY 500–5000 per cubic metre. | `seller_iff`, `volume_iff`, `volume_endpoints` |
| Art. 32(2), buyer | A knowing purchase entails confiscation of the purchased soil and a fine of 1–3 times its value. Unknown knowledge and disproved knowledge are distinct. | `buyer_iff`, `knowledge_boundary`, `value_outside_iff`, `value_endpoints` |

Volume scales proportionally as a rational with a positive denominator. For half a cubic metre, 25000 and 250000 fen are included, 24999 and 250001 excluded. For goods worth 1 fen, 3 fen is included and 4 excluded. Bases require external evidence. Zero tests arithmetic only. Rounding, allocation of enforcement powers, aggregation and general exemptions remain outside the model.

**Prior work**　[PR #1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) contributed `CnLaw.Findings.NationalAudit.Ecological.blackSoil_art21_art33_unfiled_plan_unpenalized`, registered once under Art. 33. With compliant stripping but no filing of the plan required by Art. 21, neither Art. 33 trigger fires in that model. National audit item 29 awaits review. Other liability remains open.

**Legal review requested · Art. 32(2) precision**　`subFen_no_amount` proves that for a volume strictly between zero and 1/500000 cubic metre, proportional scaling without rounding admits no whole-fen amount. For example, 1 cubic centimetre gives 0.05 to 0.5 fen. Measurement precision, rounding rules and enforcement discretion need verification. This synthetic boundary depends on modelling choices and does not establish a legislative defect.
