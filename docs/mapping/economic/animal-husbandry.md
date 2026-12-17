---

## 畜牧法 · 种畜禽生产经营许可、农户豁免与违法分档罚则

[《中华人民共和国畜牧法》](http://www.npc.gov.cn/npc/c2/c30834/202210/t20221030_320096.html)（2022年10月30日修订通过，中华人民共和国主席令第一二四号公布，2023年3月1日起施行，`cn_05_037`；所引条文与仓库固定镜像 `lexifina/china-law@8cfb75cf` 逐字一致，无异文）。
新模块 `CnLaw.Semantics.Economic.AnimalHusbandry.BreedingLicense`，定理前缀 `CnLaw.Semantics.AnimalHusbandry.BreedingLicense`。各事实前提均区分成立、否定、待定三种状态。

| 条款 | 可核验的判断 | 定理 |
| --- | --- | --- |
| 第24条第1款、第28条 | 从事种畜禽或商品代仔畜、雏禽生产经营原则上应取得许可证；仅限农户用于自繁自养加少量剩余出售，或饲养种公畜互助配种时免予办证。非农户主体一律不得援引第28条豁免，农户豁免事实未核定时保持待定。 | `farmerExempt_iff`、`licenseRequired_iff`、`nonHousehold_never_exempt`、`farmer_exemption_defeats_requirement`、`unresolved_exemption_stays_undetermined` |
| 第26条第1、2款 | 生产家畜卵子、精液、胚胎等遗传材料向省级农业农村主管部门申请，受理机关自收到申请之日起 60 个工作日内（含第 60 个工作日）决定是否发证；其他种畜禽由县级以上地方农业农村主管部门审核发放，本法未单设工作日上限。 | `issuingAuthority_provincial_iff`、`decisionDeadline_geneticMaterial_iff`、`decisionDeadline_otherBreedingStock_unspecified` |
| 第27条第2款、第82条 | 无证经营受第28条农户豁免约束；收缴许可证仅适用于伪造、变造；情节严重吊销许可证仅适用于违证经营及转让、租借。罚款以违法所得 3 万元（3,000,000 分）为界分档：3 万元以上处 1–3 倍，不足 3 万元或无违法所得处 3 千至 3 万元（两端均含）。 | `art82_farmer_exempt_blocks_unlicensed`、`art82_unlicensed_fineDue_iff`、`art82_seize_iff`、`art82_revoke_iff`、`art82FineWithin_high_iff`、`art82FineWithin_low_iff`、`art82Fine_threshold_unique_overlap`、`art82Fine_threshold_jump` |
| 第31条、第85条 | 第85条仅覆盖第31条第一项至第四项（冒充品种/配套系、低代冒充高代、不合格冒充种畜禽、未经批准进口销售），排除第五项（归第88条，其中缺检疫证明的由第88条第2款转致《动物防疫法》）与第六项（归第81条）；情节严重并处吊销许可证或营业执照。罚款以违法所得 5 万元（5,000,000 分）为界分档：5 万元以上处 1–5 倍，不足 5 万元或无违法所得处 5 千至 5 万元。 | `art85_triggers_items1_to_4_iff`、`art85_excludes_items5_and_6`、`art85_revoke_iff`、`art85FineWithin_high_iff`、`art85FineWithin_low_iff`、`art85Fine_threshold_unique_overlap`、`art85Fine_threshold_jump` |
| 第91条第1款（补登记） | 畜禽屠宰企业未建立质量安全管理制度或经营者未按规定处理不合格产品，拒不改正时，单位处 5,000–50,000 元、直接负责主管人员和其他直接责任人员处 2,000–20,000 元，两档正额交集为 500,000–2,000,000 分。 | [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的 `CnLaw.Semantics.FixedFine.SlaughterQuality` 下 `admissible_iff`、`edges1`、`edges2`、`common_positive_iff` |
| 第21条、第24条、第31条第（六）项（补登记） | 全国审计 #46（经批准引进境外品种符合第24条许可条件却与第31条第（六）项未经审定鉴定禁售存在衔接空白）与 #67（经鉴定公告的新发现遗传资源依第21条可销售推广却未列于第24条第（一）项许可类别）。 | [#1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) 的 `CnLaw.Findings.NationalAudit.Economic` 下 `livestock_art24_art31_approved_import_licensed_yet_banned`、`livestock_art21_art24_new_genetic_resource_gap` |

金额按非负整数分核验。第82条在 2,999,999 分与 3,000,000 分处仅在 3,000,000 分重叠，违法所得增加 1 分导致法定下限由 300,000 分跳升至 3,000,000 分（+2,700,000 分）、上限由 3,000,000 分跳升至 9,000,000 分（+6,000,000 分）。第85条在 4,999,999 分与 5,000,000 分处仅在 5,000,000 分重叠，违法所得增加 1 分导致法定下限由 500,000 分跳升至 5,000,000 分（+4,500,000 分）、上限由 5,000,000 分跳升至 25,000,000 分（+20,000,000 分）。两处区间在临界点无缝相接，属立法分段政策性阶梯（`constructiveLeave`），不夸大为立法瑕疵。

**配套规范核查与待法学复核**　已核对[《种畜禽生产经营许可管理办法》](https://zys.moa.gov.cn/flfg/202503/t20250324_6472163.htm)（农业农村部令2025年第1号，2025年3月10日公布，2025年7月1日起施行；检索日期 2026-12-14）：该办法依第26条第3款明确省级核发遗传材料及祖代以上种畜禽许可证，县级以上地方核发父母代种畜禽和商品代仔畜、雏禽许可证（回应了第26条第1、2款未点名商品代仔畜、雏禽的发证分级问题），并沿用第28条农户两项豁免。以下事项仍待法学复核：（1）“少量剩余”“互助配种”“情节严重”的裁量界限；（2）无证经营者若同时构成伪造/变造许可证或触犯第31条时的竞合处理及农业农村与市场监管部门分工；（3）补登记的全国审计 #46、#67 在新《种畜禽生产经营许可管理办法》施行后的解释口径。
