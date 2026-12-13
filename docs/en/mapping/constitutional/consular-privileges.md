---

## Consular privileges and immunities, Articles 14, 16 and 22 — jurisdiction and waiver of immunity from execution

[PRC Regulations on Consular Privileges and Immunities, Ministry of Foreign Affairs](https://www.mfa.gov.cn/web/lbfw_673061/fgzl_673083/202201/t20220114_10495614.shtml) (`cn_02_019`, adopted, promulgated and effective 1990-10-30). Module `CnLaw.Semantics.Constitutional.ConsularPrivileges.Jurisdiction`. Theorem prefix `CnLaw.Semantics.ConsularPrivileges`.

| Provision | Rule and limits | Public theorems |
| --- | --- | --- |
| Arts. 14(1), 22(1)–(2) | Official acts of consular officers have a direct basis for immunity. Other acts trigger a referral to bilateral treaties, agreements or reciprocity. Administrative and technical staff must act officially and be neither Chinese citizens nor foreign permanent residents in China. The testimony exception confers no jurisdictional immunity. Unresolved roles do not establish the direct basis. | `officer_basis`, `staff_basis_iff`, `unknown_role` |
| Art. 14(2)(1)–(4) | Civil exclusions cover contracts without express representative capacity, private realty in China, private succession and damages from vehicle, vessel or aircraft accidents in China. Holding property as the sending State’s representative for consular use removes only the realty ground. Other proceedings retain the original assessment. | `realty_exception_iff`, `contract_and_other_claims`, `civil_exception_blocks`, `noncivil_preserves_basis` |
| Art. 16(1)–(3) | An express waiver by the sending government or a directly related counterclaim against the person who initiated proceedings bars reliance on existing immunity. Waiver of immunity from execution of civil or administrative judgments requires a separate express declaration by that government. | `invocable_iff`, `execution_separate` |

In a synthetic civil case, a Chinese consular officer acts officially. The sole issue concerns private realty in China held as the sending State’s representative. Confirmed, disproved and unresolved consular use respectively yield established, negated and undetermined direct immunity. A separate test shows that a jurisdictional waiver alone fails the execution waiver test.

Status, official capacity, claims, declarations and relatedness require external findings. The model leaves reciprocity, treaties, reservations and bilateral arrangements under Articles 26 and 27 open. It establishes neither court jurisdiction nor permission to enforce. Review remains pending on referrals for restricted officers’ private acts and the treatment of mixed claims.
