---

## Civil Air Defense Law · Construction duty and two administrative remedies

The [PRC Civil Air Defense Law](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193021/content.html) took effect on 1 January 1997. This model uses the 27 August 2009 revision (`cn_04_031`). The Article 49 quotation follows the full-width colon in the [SAC text](https://www.sac.gov.cn/xxgk/flfg/art/2015/art_172852ab21514759a61109665cc81ce5.html) and joins the item lines.

Module `CnLaw.Semantics.Administrative.CivilAirDefense.Liability`, theorem prefix `CnLaw.Semantics.CivilAirDefense`.

| Provision | Executable test | Public theorems |
| --- | --- | --- |
| Art. 22 | The duty requires a new civil building in an urban area and applicable national rules requiring an air defense basement for that project. | `duty_iff` |
| Art. 48 | Failure to build despite that duty triggers a warning and an order to build by a deadline. An additional fine of up to RMB 100,000 is optional. | `build_order_iff`, `build_plan_iff` |
| Art. 49(1)–(7) | Any listed violation triggers a warning and an order to correct by a deadline. Item 4 requires refusal to rebuild after demolition. Item 6 requires obstruction of installation and refusal to correct. The other five items enter as whole findings. | `correction_iff` |
| Art. 49 opening text | Additional fines are optional. The individual ceiling of RMB 5,000 and the unit range of RMB 10,000 to 50,000 do not overlap. Causing loss independently triggers compensation for a listed violation. | `fine_iff`, `disjoint_fines`, `no_fine`, `compensation_iff` |

Synthetic checks use fen. Article 48 includes 10,000,000 and excludes one fen more. Under Article 49 only individuals qualify at 500,000. Neither band permits 500,001 through 999,999. Both unit endpoints qualify and one fen beyond either fails. Where no minimum is stated, positive amounts start at one fen by convention. Zero does not encode omission of a fine. If party type is unknown, a value in one band remains unresolved.

The model covers the civil air defense authority of a government at or above county level under these provisions alone. Applicable rules, off-site approval and its effect, conduct and causation require external findings. Nonconstruction alone cannot establish Article 48 liability while the duty is unresolved. The order type applies only when triggered. Deadlines, damages, general mitigation or exemptions and concurrent violations are outside the calculation. The distinct bands and discretion are not classified as defects. Review should check project-specific rules and treatment of multiple violations.
