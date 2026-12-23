## 《中华人民共和国邮政法》全法实质规则与跨条文边界分析

[《中华人民共和国邮政法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a75c57f63864fc88e8ccfcca0e8c352.html)（`cn_05_006`）经全国人大常委会 2015 年 4 月 24 日第二次修正、同日施行，共九章 87 条（157 款）。此前仓库已在 `MarketDuties.Transactions`（第 19 条）、`PostalServices.Access`（第 9 条第 3 款、第 15 条第 3 款、第 51–53 条前 3 款、第 55–56 条）与 `PostalServices.LossAndInquiry`（第 45–50 条）中覆盖 14 条。本专题在不改动既有模块的前提下，补齐全部剩余 73 条及第 9 条第 1–2 款、第 15 条第 1–2/4 款、第 53 条第 4 款，实现全法 87 条完整形式化建模与跨条文逻辑边界核验。

模块根命名空间：`CnLaw.Semantics.Economic.PostalLaw`（含 `Editions`、`GeneralAndFacilities`、`UniversalServiceAndOperation`、`TransportDeliveryAndPeriods`、`ExpressAndSupervision`、`LegalLiability`、`DefinitionsAndSupplementary` 与 `CrossArticleAnalysis`）。

### 一、分章建模与核验总表

| 模块与条款范围 | 核心法定要件、精确边界与算历口径 | 代表定理 |
| --- | --- | --- |
| `GeneralAndFacilities`（第 1–8 条、第 9 条第 1–2 款、第 10–13 条） | 七项立法目的与普遍服务四要件；第 3 条通信秘密闭环例外（仅限国家安全或追查刑事犯罪、公安/国安/检察三机关、法定程序）；三级监管与五原则；信件专营与四机关安全协作；五类同步配套建设区、五类大型公共场所设点；城镇居民楼信报箱“责令限期改正 → 逾期代履行并由建设单位承担费用”两阶段规则；邮件处理场所国安/海关双重要求；征收前必须先作妥善重新设置安排之硬前置禁令。 | `correspondence_blocks_unlisted_organ`, `letterbox_substitute_requires_order_and_expiry`, `expropriation_barred_without_resettlement` |
| `UniversalServiceAndOperation`（第 14 条、第 15 条第 1–2/4 款、第 16–18 条、第 20–26 条） | 邮政企业五类经营业务；普遍服务精确克重全称双向判定（印刷品 ≤ 5000 克、包裹 ≤ 10000 克，超过即否定、未知保未定，复验 4999/9999 克正常重量及临界值；信件与邮政汇兑对任意重量输入不受两阈值限制）；五类特殊服务与三项免费寄递；财政补贴、普遍服务基金国务院批准程序与分业经营；五项营业场所公示；第 22 条格式条款援引已废止《合同法》之字面静态失效与《民法典》第 496–498 条体系替代双候选对照；信件“可要求开拆但严禁检查内容”与非信件“强制当场验视”分流及进出境违禁品海关管辖。 | `universalService_printedMatter_cliff`, `universalService_parcel_cliff`, `universalService_letter_and_remittance_weight_unrestricted`, `art22_post_2021_disagreement`, `letter_content_inspection_always_unlawful` |
| `TransportDeliveryAndPeriods`（第 27–44 条） | 普遍服务优先运输与装卸通道；邮政专用标志车船五要件通行/停放豁免与企业经营性挪用/出租禁令；海运邮件免分摊共同海损；海关监管与进出境检疫；三种投递方式；第 33 条无法退回信件**精确公历六个月**严格超出方得监督销毁（月末截断如 2024-08-31 至 2025-02-28 跨 181 日）；第 34 条汇款 60 日兑领与双路径**精确公历一年**上缴国库（闰年 366 日）；七类禁寄内容、五类妨害行为；定价目录与市场调节价互斥；六类邮资凭证、三类邮票递增审批；第 43 条禁兑现金、提前 90 日公告与**公历一年**等值换领；四类不得使用邮资凭证。 | `art33_six_month_strict_boundary_and_clamping`, `art34_leap_year_escheat_boundary`, `commemorative_stricter_than_special`, `art43_notice_90_and_exchange_one_year_edges` |
| `ExpressAndSupervision`（第 53 条第 4 款、第 54 条、第 57–66 条） | 第 53 条第 4 款凭许可办理市场主体登记及“工商行政管理部门”机构改革沿革；快递企业设分支/合并/分立备案（完整三态刻画，区分支出待核与明确否定）、国际快递报关数据、停止经营三项累计退出义务；第 59 条四类准用清单全称刻画（明确快件赔付转致第 45 条第 2 款民事法律而非第 47 条三倍限额，并将第 22 条旧法引文波及快递企业）；第 61 条六项监督措施及第 4 项负责人批准、涉嫌夹带与**严禁开拆信件**之完整三态充要边界（未定不并入否定）；第 63 条**不少于 2 名执法人员且出示证件**全称双分量门禁；第 65 条申诉触发条件（处理与不满意合取）及已申诉后 30 日内依法答复之全称三态边界（保留未申诉、未查明与缺日数输出边界）。 | `art54_filing_required_negated_iff`, `art54_filing_required_tristate_iff`, `art59_mutatis_mutandis_iff`, `art61_openInspect_tri_state_iff`, `art61_openInspect_witnesses`, `art63_inspection_procedure_iff`, `art65_appeal_available_tri_state_iff`, `art65_reply_compliant_some_days_iff` |
| `LegalLiability`（第 67–83 条） | 全章 17 条精确整数分罚款阶梯（1 万/2 万/5 万/10 万/20 万元及 5 千元从业人员档）；第 69 条企业经营性挪用最高 10 万元罚款 vs. 从业人员内部处分零行政罚款；第 72 条两机关并列执法与“工商行政管理部门”旧称；第 73 条四类违规不设吊证；第 75 条第 1 款本法内零罚款与邮政/快递主体不对称；第 78 条危害国家安全对快递企业强制吊证；第 80 条四类治安管理处罚；第 81 条吊销许可证后**精确公历三年**禁申期（跨闰年 1096 日及 2 月 29 日截断）。 | `art72_highest_fine_bounds`, `art75_zero_fine_and_subject_asymmetry`, `art78_mandatory_revocation_for_express`, `art81_three_year_leap_and_clamping_edges` |
| `DefinitionsAndSupplementary`（第 84–87 条） | 第 84 条法定“包裹”全称双向界限（独立封装名址递送、重量 ≤ 50000 克、每边 ≤ 150 厘米且长+宽+高 ≤ 300 厘米，单边与三边和严格独立并复验封装翻转及 9999 克正常包裹）；平常邮件与给据邮件四象限三态全称划分；六类邮政专用品枚举；信函明文排除书籍、报纸、期刊；第 85 条公布前国际货代与一般快递企业过渡通道及原登记机关旧称；第 86 条省级配套义务；第 87 条合编文本留存 2009-10-01 原施行日与 2015-04-24 修正施行日区分。 | `statutoryParcelCheck_iff`, `parcel_single_edge_and_sum_independent`, `art84_mail_classification_tri_state_iff`, `art85_transitional_licensing_iff`, `art87_commencement_milestones` |

### 二、跨条文结构发现与诚实分类（交由法学复核定性）

以下七项结论均由 `CrossArticleAnalysis` 在纯 Lean 4 内核中基于条文原文严格证成，按实务与法教义学边界如实区分候选性质，均保持**待人工法学复核确认**状态：

1. **第 75 条第 1 款零罚款与第 73 条罚则倒挂候选**（`art75_zero_fine_inverted_against_art73_and_art69`）：就《邮政法》文本自身而言，不建立/不执行收寄验视制度或违规收寄禁限寄物品（第 75 条第 1 款）法定罚款上限为 0 元，低于未就设立分支机构备案（第 73 条第 1 项，情节严重最高 5 万元）及挪用专车（第 69 条第 1 款，最高 10 万元）。外部配套中，2015 年《反恐怖主义法》第 85 条已就物流寄递未实行安全查验补充 10 万至 50 万元罚款，但《邮政法》本法罚则阶梯本身仍存在明显落差（待区分立法技术瑕疵与跨法衔接分工）。
2. **第 75–78 条邮政企业与快递企业牌照处罚不对称**（`postal_vs_express_revocation_asymmetry_across_art75_to_78`）：同等违法行为下，快递企业可被停业整顿乃至吊销许可证（第 78 条为强制吊销），而邮政企业仅涉责任人处分或一般法律责任、无停业或吊证罚种。鉴于邮政企业承担全国邮政普遍服务兜底义务，该不对称高度可能属于立法有意制度设计（政策性留白），需法学复核确认。
3. **第 38 条第 2 项与第 41 条第 3 款后段在第八章无专门罚则项**（`art38_item2_unmapped_in_chapter8`, `art41_imitation_outside_art80_item2_trigger`）：第 38 条第 2 项（阻碍邮政企业从业人员投递邮件）与第 41 条第 3 款后段（擅自仿印邮票和邮资图案）均系明确法定禁令，但第八章第 79、80 条未列专门对应项，实务中须仰赖一般治安管理处罚法或部门规章（如仿印邮票图案管理规范）填补（待复核是否属待补解释空白）。
4. **包裹 10 千克普遍服务断崖与 50 千克法定包裹上限分层**（`parcel_10kg_universal_vs_50kg_statutory_cliff`, `parcel_10kg_cliff_and_sub10kg_universal`）：对任意满足独立封装名址与三维尺寸条件的包裹，单件 ≤ 10000 克同时落入第 84 条法定包裹与第 15 条第 1 款普遍服务范围；单件重量介于 10001 克至 50000 克则仍属第 84 条法定“包裹”，但超出第 15 条第 1 款普遍服务范围，从而依第 45 条第 2 款脱离第五章限额赔偿而适用一般民事法律规则。
5. **平常邮件与给据邮件分类真空**（`mail_hybrid_receipt_signature_unclassified`）：第 84 条将平常邮件界定为“无收据且无签收”、给据邮件界定为“有收据且有签收”，二者对角线外的混合交付形态（例如收寄出具收据但投递不要求签收）未获条文归类，导致第 46 条与第 47 条衔接存在解释空白候选。
6. **第 22 条静态援引已废止《合同法》并经第 59 条波及快递企业**（`art22_repealed_contract_law_cascades_via_art59`）：2021-01-01《民法典》第 1260 条废止《合同法》后，第 22 条字面静态链接失效且经第 59 条同时波及全部快递企业；司法实践中虽可依《民法典》第 496–498 条及合同编通则司法解释第 10 条作体系承接（对应仓库既有实践复核记录），但成文法条文仍待修法更新。
7. **信件秘密跨条文刚性边界**（`letter_secrecy_cross_article_invariants`）：串联第 3 条第 1 款、第 25 条第 2 款与第 61 条第 4 项证明，除公安、国安、检察三类机关依法定程序为国家安全或刑事侦查需要外，邮政/快递企业验视不得检查信件内容，邮政管理部门即便获负责人批准亦严禁开拆信件。

### 三、机构称谓沿革与模型边界说明

- 条文第 53 条第 4 款、第 72 条第 1 款、第 81 条第 2 款及第 85 条沿用 2018 年机构改革前“工商行政管理部门”称谓（现由市场监督管理部门承接；第 31 条“进出境检验检疫机构”亦已并入海关总署；第 84 条“中国邮政集团公司”于 2019 年改制为中国邮政集团有限公司）。模型在法源中严格保留 2015 年修正原文，在适用边界注释中注明改革承接及第 72 条两机关并列执法下的一事不再罚核验点。
- 所有期间涉及公历月/年（第 33 条六个月、第 34 条与第 43 条一年、第 81 条三年）均调用 `CnLaw.Kernel.TimePeriod` 精确算历，未作任何固定天数近似。本专题全部六个业务模块中返回三态结果（成立 / 否定 / 待核）的规则出口，均已补齐独立推导的否定充要定理或完整三态充要定理（含第 54 条 `art54_filing_required_negated_iff`、`art54_filing_required_tristate_iff` 及各模块文末 `*_negated_iff` / `*_tristate_iff` 定理），确保待核状态不会被静默误归为明确否定。本专题尚待与独立固定全文快照开展逐条原文—规则机器核验及法学专家最终定性。
