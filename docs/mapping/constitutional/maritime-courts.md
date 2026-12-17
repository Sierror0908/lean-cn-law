## 沿海港口城市设立海事法院的组织、管辖与任免程序

[《全国人民代表大会常务委员会关于在沿海港口城市设立海事法院的决定》](https://flk.npc.gov.cn/detail2.html?MmM5MDlmZGQ2NzhiZjE3OTAxNjc4YmY1YWY0ZTAwYWY%3D)（`cn_02_010`，1984 年 11 月 14 日第六届全国人民代表大会常务委员会第八次会议通过并施行）确立了我国海事法院的设立体制、监督关系、受案范围及人事任免程序。[Organization.lean](../../../CnLaw/Semantics/Constitutional/MaritimeCourts/Organization.lean) 覆盖该决定全部四项（对应全国层 `cn_02_010#body` 第 3 至 12 款），见[条文登记](../../../data/semantic_coverage/maritime-courts.json)。

**文本核对说明**：国家法律法规数据库（`flk.npc.gov.cn`，`flk_id: 2c909fdd678bf17901678bf5af4e00af`）与仓库固定镜像 `lexifina/china-law@8cfb75cfc5` 逐字一致，Lean 引文据此录入。

| 依据（`cn_02_010#body`） | 核验内容 | 代表定理 |
|---|---|---|
| 第一项（第 3–5 款） | 设立前提须同时满足“在沿海一定的港口城市”与“根据需要”。任一前提被否定即返回 `negated`，仅在无否定且至少一项未知时返回 `undetermined`。设置、变更、撤销决定权与审判机构、办事机构设置规定权均专属最高人民法院 | `establishmentEligibility_iff`、`establishmentEligibility_non_coastal_negated`、`establishmentEligibility_negated_iff`、`establishmentEligibility_undetermined_iff`、`courtLifecycleCompetence_iff`、`internalOrganCompetence_iff` |
| 第二项（第 6–7 款） | 海事法院对所在地的市人大常委会负责，审判工作受所在地的高级人民法院监督；两项外部关系的相对方严格分离，不可互换，且均须核实“同一所在地” | `governanceAuthority_accountability_iff`、`governanceAuthority_supervision_iff`、`governanceAuthority_separation` |
| 第三项（第 8–10 款） | 海事法院管辖第一审海事案件和海商案件（须落入最高人民法院划定的管辖区域），明示不受理刑事案件和其他民事案件；各海事法院管辖区域划分专属最高人民法院；对判决和裁定的上诉案件由所在地的高级人民法院管辖。行政案件仅在 1984 年决定文本范围内返回 `undetermined` | `firstInstanceJurisdiction_granted_iff`、`firstInstanceJurisdiction_excluded_categories`、`firstInstanceJurisdiction_administrative_gap`、`territorialDivisionCompetence_iff`、`appellateJurisdiction_iff` |
| 第四项（第 11–12 款） | 六类明列职务的人事任免统一归所在地的市人大常委会，但提请主体分轨：院长由市人大常委会主任提请，副院长、庭长、副庭长、审判员和审判委员会委员由海事法院院长提请；提请主体或任免机关不匹配即返回 `negated`，仅在二者均匹配且所在地未知时返回 `undetermined` | `personnelProcedure_iff`、`president_cannot_nominate_president`、`chair_cannot_nominate_subordinate_offices`、`personnelProcedure_unknown_locality_undetermined`、`personnelProcedure_unknown_locality` |

**规范空白与配套核对（2026-12-14）**：
1. **海事行政案件管辖（`interpretiveGap` / 后法衔接）**：1984 年决定第 8 款正面仅列“第一审海事案件和海商案件”，反面仅明示排除“刑事案件和其他民事案件”，对行政案件保持沉默（`firstInstanceJurisdiction_administrative_gap`）。此后《行政诉讼法》及最高人民法院《关于海事诉讼管辖问题的规定》（[法释〔2016〕2 号第二部分](https://www.court.gov.cn/fabu/xiangqing/16683.html)）、《关于海事法院受理案件范围的规定》（法释〔2016〕4 号）已将第一审海事行政案件纳入海事法院受案范围，上诉仍由所在地高级人民法院管辖。
2. **非沿海内河港口城市设院的文义张力**：第一项第一款原文限定“在沿海一定的港口城市设立海事法院”（`establishmentEligibility_non_coastal_negated`），而实务中武汉海事法院等内河海事法院系依据最高人民法院后续批复设立；1984 年决定原文与后续实务扩张之间的规范衔接留待法学复核。
3. **模型边界**：所有外部事实输入采用三值 `FactStatus`，未知事实不折叠为否定或肯定；第四项仅覆盖明列六类职务，不推定法官助理、书记员等其他人员的任免程序，亦不代替《人民法院组织法》与《海事诉讼特别程序法》的配套规则。
