---

## 《中华人民共和国生态环境法典》第一编总则（指定142条实质规则建模）

[《中华人民共和国生态环境法典》](http://www.npc.gov.cn/npc/c2/c30834/202604/P020260417343768024693.pdf) · `cn_07_001` · 2026年3月12日第十四届全国人民代表大会第四次会议通过（中华人民共和国主席令第七十号），自2026年8月15日起施行。仓内结构化规范层基准见 `CnLawNational/N/Ecology/S001/Part001.lean` 与 `Part002.lean`，全典固定镜像索引见 `corpus/catalog/mirror_8cfb75c.json:L3476–L3483`（`path: 法律/生态环境法典`，`articles: 1242`，`sha256: 3d835a166433024fc70056605a801aff75bf7692382392c4302975302b53e1e6`），全文尚未以 Markdown 单独收录至 `corpus/`；全部 254 处 `.inEdition` 引文的仓内分级核验与零异文对账详见文末回执表。

本专题明确建模《中华人民共和国生态环境法典》第一编总则（共147条，第二编自第148条起）中指定的142条（第1至101、103至105、108至145条），严格排除在途审校条款第102、106、107条及仓库既有第1226条，且未包含第一编第146、147条；共10个纯内核模块、180条显式公开定理（其中9个实质章节模块154条，共用辅助模块 `Common.lean` 26条）。

| 模块与命名空间 | 覆盖条款 | 核心法律规则、边界与跨条证明 | 代表定理 |
| --- | --- | --- | --- |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.GeneralAndGovernance` | 第1至23条 | 第一章基本规定与第二章第一节监督管理体制：生态环境法定外延与兜底界定（第2条）、域内与域外效果双轨适用（第3条）、六项基本原则（第6条）、安全前提下的数字与人工智能技术应用（第11条）、全国生态日每年8月15日精确公历校验（第15条）、生态环境/自然资源/行业部门与军队三轨监管体制（第17条）、四级河湖长制与林长制（第19条）、重点与非重点跨行政区域双轨协调（第21条）。 | `art2_definition_full_spec`, `art3_territorial_scope_full_spec`, `art11_scitech_ai_safety_full_spec`, `art15_national_ecology_day_full_spec`, `art17_supervision_regime_full_spec`, `art21_cross_region_full_spec` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.SupervisionSystemsA` | 第24至39条 | 第二章第二节监督管理制度（上）：经济技术政策生态考量与听取意见（第26条）、目标责任考核及结果强制公开（第27条）、中央与省级两级生态环境保护督察体制（第28条）、整改方案五项法定必备要素与追责（第29条）、县级以上政府年度报告（人大或常委会）与重大事件报告（常委会）受报机关不对称（第30条）、四机关协同（第33条）、自然资源资产离任审计（第34条）。 | `art26_policy_consideration_full_spec`, `art27_target_evaluation_full_spec`, `art28_eco_inspection_full_spec`, `art29_inspection_rectification_full_spec`, `art30_congress_reporting_full_spec`, `art33_inter_organ_coord_full_spec` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.SupervisionSystemsB` | 第40至55条 | 第二章第二节监督管理制度（下）：四水四定刚性约束（第41条）、外来物种与生物技术防范（第42条）、重点海域国务院批准确立与沿海设区的市特别管控（第45条）、第49条淘汰期限精确公历比对与“被淘汰的设备、材料、产品不得转让”起算时点双候选读法全称三态与分歧证明、现场检查与商业秘密/隐私/个人信息保密（第51条）、查封扣押法定要件（第52条）、设区的市级生态部门派出机构五项以自己名义执法权（第53条）、信用记录与信用修复四要件（第54条）、第55条与第3条第2款域外适用跨条对齐。 | `art41_water_constraint_full_spec`, `art49_phaseout_enforcement_full_spec`, `art49_transfer_ban_dual_eval_full_spec`, `art49_transfer_ban_dual_disagreement_full_spec`, `art49_transfer_ban_nontautological_witnesses`, `art51_onsite_inspection_full_spec`, `art53_dispatched_authority_full_spec`, `art3_art55_extraterritorial_alignment` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.PlanningAndZoning` | 第56至67条 | 第三章规划和生态环境分区管控：四类国家规划体系（第56条）、国土空间用途管制与规划许可双门槛（第58条）、三区三线与涉空间专项规划衔接（第59条）、生态保护红线严守不损害与省级监管评估（第60条）、未达标重点区域限期达标规划及公布（第62条）、生态环境分区管控方案报上一级备案且先备案后公布实施顺序校验（第66条）、三类管控单元与生态环境准入清单禁止（第67条）。 | `art58_spatial_use_permit_full_spec`, `art59_spatial_planning_full_spec`, `art60_ecological_redline_full_spec`, `art62_attainment_plan_full_spec`, `art66_zoning_control_plan_full_spec`, `art66_filing_before_publication_order_spec`, `art67_access_list_full_spec` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.StandardsAndMonitoring` | 第68至81条 | 第四章标准和监测：第69条省级地方生态环境质量标准制定权限（国家未规定项目可定，已规定项目须严格严于国家标准之精确数值比较及国务院生态部门备案）、标准专家论证与公开征求意见（第72条）、标准全文网站免费查阅下载（第73条）、不合格监测设备生产进口销售使用禁令（第77条）、监测数据真实准确完整三性责任（第78条）、监测机构资质与备案（第79条）、监测数据弄虚作假与干扰破坏监测设施（含指使）双重禁止（第80条）。 | `art69_local_quality_standard_full_spec`, `art69_strictness_boundary_witnesses`, `art73_standard_free_publication_full_spec`, `art77_sites_equipment_full_spec`, `art78_data_quality_full_spec`, `art80_anti_tampering_full_spec` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.ImpactAssessmentGeneralAndPlan` | 第82至94条 | 第五章第一、二节环评一般规定与规划环评：未依法环评禁止实施规划/开工建设刚性门槛（第83条）、第84条第1款个案环评客观公开公正原则与第2款国家鼓励多方参与分立判定、综合规划篇章或说明及缺件不予审批（第86条）、九类专项规划报告书与指导性规划回转第86条互斥分流（第87条）、县级规划省级规定适用边界（第88条）、专项规划公众征求意见与不予公开但书（第90条）、专家库随机抽取审查小组（第92条）、第93条第2款“作为决策重要依据”与第3款实际采纳分立及未采纳说明存档析取/合取双候选全称三态与分歧域证明、重大影响规划跟踪评价（第94条）。 | `art83_mandatory_eia_gate_full_spec`, `art84_eia_principles_full_spec`, `art84_para1_independent_of_para2`, `art86_comprehensive_plan_eia_full_spec`, `art87_guiding_plan_track_exclusivity`, `art90_public_consultation_full_spec`, `art92_review_panel_full_spec`, `art93_review_adoption_full_spec`, `art93_basis_independent_of_adoption`, `art93_non_adoption_dual_disagreement_full_spec`, `art93_non_adoption_nontautological_witnesses` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.ImpactAssessmentProjects` | 第95至101、103至105、108至110条 | 第五章第三节建设项目环评（严格排除第102、106、107条）：三级分类管理名录对应（第95条）、报告书八项法定内容（第96条）、整体建设项目规划免规划环评与已有规划环评简化衔接（第97条）、委托与自行编制技术能力门槛（第98条）、受托技术单位无利益关联等五项资质与备案（第99条）、禁止指定技术单位（第100条）、第95与第101条报告书vs报告表/登记表报批前说明情况并充分征求有关单位/专家/公众三类主体意见及附具采纳说明全流程合规不对称、收到报告书全文公开与责成补征（第103条）、国务院直审/省级分权/跨区争议共同上一级提级最终权限三轨管辖解释（第104条）、五项应当不予批准刚性情形（第105条）、建设运行落实与后评价双备案（第108至109条）、投产跟踪检查查因查责（第110条）。 | `art95_classified_eia_full_spec`, `art101_project_consultation_full_spec`, `art95_art101_consultation_tier_asymmetry`, `art97_anti_duplication_full_spec`, `art99_technical_unit_qual_full_spec`, `art104_approval_jurisdiction_full_spec`, `art105_mandatory_disapproval_full_spec`, `art109_post_evaluation_full_spec` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.CompensationAndEmergency` | 第111至126条 | 第六章生态保护补偿与第七章突发事件应对：三类补偿机制与六种方式（第111条）、财政纵向分类补偿与专款专用（第113条）、地区间横向补偿及中央省级引导支持（第114条）、市场化购买与补偿基金（第115条）、五阶段全周期应对（第117条）、四级事件分级及国务院批准标准（第118条）、生产经营者事前储备演练与事发五步即时处置（第121条）、次生生态危害防控（第122条）、三级应急预案与备案（第123条）、预警发布与部门研判建议（第124条）、相邻行政区域及时通报与联动响应（第125条）、事后立即评估与结果公布（第126条）。 | `art111_compensation_eligibility_full_spec`, `art113_vertical_compensation_full_spec`, `art114_horizontal_compensation_full_spec`, `art118_emergency_grading_full_spec`, `art121_operator_emergency_full_spec`, `art125_cross_region_notice_full_spec`, `art126_post_assessment_full_spec` |
| `CnLaw.Semantics.Ecology.EcologyCodeBook1.GuaranteesAndPublicParticipation` | 第127至145条 | 第八章保障措施与第九章信息公开与公众参与（不含第146、147条）：国家主体实际采取六类及兜底有利生态保障政策措施（第127条）、预算投入匹配（第128条）、参与与捐赠双轨税收优惠（第129条）、高耗高污差别化价格（第130条）、财政性资金公共机构绿色优先采购（第131条）、四类绿色金融产品（第132条）、为生态保护依法转产搬迁关闭之政府支持（第136条）、三级官方生态信息发布权（第138条）、信息准确一致（第139条）、企业自愿公开与重点排污许可强制四性披露双轨（第140条）、规划/标准/环评公众参与保障（第143条）、举报渠道公布及污染违法/机关不履职双轨举报权（第145条）。 | `art127_guarantee_policies_full_spec`, `art128_fiscal_budget_full_spec`, `art131_green_procurement_full_spec`, `art136_transition_support_full_spec`, `art138_official_disclosure_full_spec`, `art140_enterprise_disclosure_full_spec`, `art143_rulemaking_participation_full_spec`, `art145_reporting_rights_full_spec` |

### 解释分歧线索与模型边界

1. **采用 `FactStatus` 的外部事实输入均保持三态未决保留**：对所有采用 `FactStatus` 的待证外部事实，未查明状态统一保持未定，绝不静默折叠为否定或放行（采用已分类枚举作为输入参数的条款如第95条 `ProjectImpactDegree` 仅接收已完成影响分级分类的枚举值，不另设待分类选项）。第104条三轨互斥分流是对最终法定审批权限归属的体系解释，不能据此排除第1款项目客观上存在跨区争议事实或推断实际受委托经办机关。
2. **两项待法学复核的文本解释分歧（均以未核验候选读法并列呈现，不自动选边）**：
   - 第49条第3、4款“被淘汰的设备、材料、产品，不得转让给他人使用”：在国家公布淘汰目录至规定淘汰期限届满前的过渡期内，禁止转让系自列入目录即时生效抑或自淘汰期限届满后生效。两项候选读法已从原始事实全称刻画全部三态返回值（含非法日期仅令依赖日期的届满后读法保持未定，见 `art49_transfer_ban_dual_eval_full_spec`），在日期合法且已列入目录的有体物于届满日及之前转让情形下严格相反分歧（见 `art49_transfer_ban_dual_disagreement_full_spec`）；目录表述某日期“前”时，调用方须先确定最后允许日作为 `deadlineDate`。
   - 第93条第3款“在审批中未采纳生态环境影响报告书结论以及审查意见的，应当作出说明，并存档备查”：触发说明存档义务系报告书结论与审查意见任一未采纳即触发（析取读法）抑或二者均未采纳始触发（合取读法）。两项候选读法已从原始采纳事实全称刻画全部三态返回值，在双采纳事实均已查明的适用域内于“一采一弃”的混合采纳场景严格相反分歧，在未决域则分别保留未定（见 `art93_non_adoption_dual_disagreement_full_spec`）。
3. **本专题不替代具体分编罚则及配套行政法规/司法解释认定**：所证分歧线索均留交法学复核者结合《规划环境影响评价条例》第22条及配套产业结构调整指导目录规范最终定性。

### 全量 254 处条文引文仓内核验与分层对照表（覆盖全部 142 条）

经脚本对 `CnLaw/Semantics/Ecology/EcologyCodeBook1/` 全部 10 个 `.lean` 模块逐处解析，共检出 `.inEdition ⟨"cn_07_001", "2026-08-15"⟩` 法条引文 **254 处**（覆盖全部 142 条指定条款），相对仓内 `CnLawNational/N/Ecology/S001/Part001–002.lean` 与固定镜像索引 `corpus/catalog/mirror_8cfb75c.json:L3476–L3483`（`articles: 1242`，`sha256: 3d835a166433024fc70056605a801aff75bf7692382392c4302975302b53e1e6`）分层统计如下（**0 处措辞异文**）：
- 仓内 `S001` 单条/多款 `Norm.quote` 逐字完全一致：**225 处**（单条 206 处 + 多款拼接 19 处）；
- 仓内 `S001` 分句/句末标点规范化后逐字一致（零措辞异文）：**18 处**；
- 仓内 `S001` 骨架截断/首句或结构字段一致、全文依托固定镜像 `8cfb75cfc5` 与全国人大常委会公报特刊：**10 处**（9 处截断/首句 + 1 处第 105 条第 1 款第 4 项 `ImpactAssessmentProjects.lean:L561` 完整见于 `S001/Part002.lean:L53` 结构字段）；
- 仓内 `S001` 截断范围外、仅依托固定镜像 `8cfb75cfc5` 与官方公报：**1 处**（第 105 条第 1 款第 5 项 `ImpactAssessmentProjects.lean:L562`，因 `S001/Part002.lean:L53` 的 `Norm.quote` 截断于第 4 项末尾，第 5 项要点已载于同条 `cond` 字段，完整项文依托固定镜像与公报特刊）。

#### 分文件引文计数（合计 254 处）

| 模块文件 | 条款范围 | `.inEdition` 引文数 |
| --- | --- | --- |
| `Common.lean` | 共用辅助 | 0 |
| `GeneralAndGovernance.lean` | 第 1–23 条 | 33 |
| `SupervisionSystemsA.lean` | 第 24–39 条 | 20 |
| `SupervisionSystemsB.lean` | 第 40–55 条 | 26 |
| `PlanningAndZoning.lean` | 第 56–67 条 | 19 |
| `StandardsAndMonitoring.lean` | 第 68–81 条 | 22 |
| `ImpactAssessmentGeneralAndPlan.lean` | 第 82–94 条 | 30 |
| `ImpactAssessmentProjects.lean` | 第 95–101、103–105、108–110 条 | 51 |
| `CompensationAndEmergency.lean` | 第 111–126 条 | 28 |
| `GuaranteesAndPublicParticipation.lean` | 第 127–145 条 | 25 |
| **合计** | **142 条** | **254** |

#### 逐处引文核验回执（254 处）

| 序号 | 条款与款项 | Lean 模块与行号 | 仓内 `S001` 基准位置 | 核验层级 |
| --- | --- | --- | --- | --- |
| 1 | 第 1 条第 1 款/项 | `GeneralAndGovernance.lean:L47` | `S001/Part001.lean:L8` (`i_0`) | 仓内逐字一致 |
| 2 | 第 2 条第 1 款/项 | `GeneralAndGovernance.lean:L77` | `S001/Part001.lean:L9` (`i_1`) | 仓内逐字一致 |
| 3 | 第 3 条第 1 款/项 | `GeneralAndGovernance.lean:L154` | `S001/Part001.lean:L10` (`i_2`) | 仓内逐字一致 |
| 4 | 第 3 条第 2 款/项 | `GeneralAndGovernance.lean:L160` | `S001/Part001.lean:L11` (`i_3`) | 仓内逐字一致 |
| 5 | 第 4 条第 1 款/项 | `GeneralAndGovernance.lean:L202` | `S001/Part001.lean:L12` (`i_4`) | 仓内逐字一致 |
| 6 | 第 5 条第 1 款/项 | `GeneralAndGovernance.lean:L239` | `S001/Part001.lean:L13` (`i_5`) | 仓内逐字一致 |
| 7 | 第 5 条第 2 款/项 | `GeneralAndGovernance.lean:L244` | `S001/Part001.lean:L14` (`i_6`) | 仓内逐字一致 |
| 8 | 第 6 条第 1 款/项 | `GeneralAndGovernance.lean:L279` | `S001/Part001.lean:L15` (`i_7`) | 仓内逐字一致 |
| 9 | 第 7 条第 1 款/项 | `GeneralAndGovernance.lean:L338` | `S001/Part001.lean:L16` (`i_8`) | 仓内逐字一致 |
| 10 | 第 8 条第 1 款/项 | `GeneralAndGovernance.lean:L372` | `S001/Part001.lean:L17` (`i_9`) | 仓内逐字一致 |
| 11 | 第 8 条第 2 款/项 | `GeneralAndGovernance.lean:L378` | `S001/Part001.lean:L18` (`i_10`) | 仓内逐字一致 |
| 12 | 第 9 条第 1 款/项 | `GeneralAndGovernance.lean:L423` | `S001/Part001.lean:L19` (`i_11`) | 仓内逐字一致 |
| 13 | 第 10 条第 1 款/项 | `GeneralAndGovernance.lean:L457` | `S001/Part001.lean:L20` (`i_12`) | 仓内逐字一致 |
| 14 | 第 11 条第 1 款/项 | `GeneralAndGovernance.lean:L489` | `S001/Part001.lean:L21` (`i_13`) | 仓内逐字一致 |
| 15 | 第 12 条第 1 款/项 | `GeneralAndGovernance.lean:L528` | `S001/Part001.lean:L22` (`i_14`) | 仓内逐字一致 |
| 16 | 第 12 条第 2 款/项 | `GeneralAndGovernance.lean:L533` | `S001/Part001.lean:L23` (`i_15`) | 仓内逐字一致 |
| 17 | 第 12 条第 3 款/项 | `GeneralAndGovernance.lean:L534` | `S001/Part001.lean:L24` (`i_16`) | 仓内逐字一致 |
| 18 | 第 12 条第 4 款/项 | `GeneralAndGovernance.lean:L535` | `S001/Part001.lean:L25` (`i_17`) | 仓内逐字一致 |
| 19 | 第 13 条第 1 款/项 | `GeneralAndGovernance.lean:L572` | `S001/Part001.lean:L26` (`i_18`) | 仓内逐字一致 |
| 20 | 第 14 条第 1 款/项 | `GeneralAndGovernance.lean:L605` | `S001/Part001.lean:L27` (`i_19`) | 仓内骨架截断/首句一致 + 固定镜像 `8cfb75cfc5` |
| 21 | 第 15 条第 1 款/项 | `GeneralAndGovernance.lean:L628` | `S001/Part001.lean:L28` | 仓内多款拼接逐字一致 |
| 22 | 第 16 条第 1 款/项 | `GeneralAndGovernance.lean:L673` | `S001/Part001.lean:L29` (`i_21`) | 仓内逐字一致 |
| 23 | 第 17 条第 1 款/项 | `GeneralAndGovernance.lean:L702` | `S001/Part001.lean:L30–L32` | 仓内多款拼接逐字一致 |
| 24 | 第 17 条第 2 款/项 | `GeneralAndGovernance.lean:L736` | `S001/Part001.lean:L30–L32` | 仓内多款拼接逐字一致 |
| 25 | 第 17 条第 3 款/项 | `GeneralAndGovernance.lean:L743` | `S001/Part001.lean:L32` (`i_24`) | 仓内逐字一致 |
| 26 | 第 18 条第 1 款/项 | `GeneralAndGovernance.lean:L778` | `S001/Part001.lean:L33` (`i_25`) | 仓内逐字一致 |
| 27 | 第 19 条第 1 款/项 | `GeneralAndGovernance.lean:L803` | `S001/Part001.lean:L34` | 仓内多款拼接逐字一致 |
| 28 | 第 20 条第 1 款/项 | `GeneralAndGovernance.lean:L860` | `S001/Part001.lean:L35` (`i_27`) | 仓内逐字一致 |
| 29 | 第 21 条第 1 款/项 | `GeneralAndGovernance.lean:L888` | `S001/Part001.lean:L36` (`i_28`) | 仓内逐字一致 |
| 30 | 第 21 条第 2 款/项 | `GeneralAndGovernance.lean:L919` | `S001/Part001.lean:L37` (`i_29`) | 仓内逐字一致 |
| 31 | 第 22 条第 1 款/项 | `GeneralAndGovernance.lean:L961` | `S001/Part001.lean:L38` (`i_30`) | 仓内逐字一致 |
| 32 | 第 23 条第 2 款/项 | `GeneralAndGovernance.lean:L998` | `S001/Part001.lean:L39–L40` | 仓内多款拼接逐字一致 |
| 33 | 第 23 条第 1 款/项 | `GeneralAndGovernance.lean:L1004` | `S001/Part001.lean:L39` (`i_31`) | 仓内逐字一致 |
| 34 | 第 24 条第 1 款/项 | `SupervisionSystemsA.lean:L34` | `S001/Part001.lean:L41` (`i_33`) | 仓内逐字一致 |
| 35 | 第 25 条第 1 款/项 | `SupervisionSystemsA.lean:L62` | `S001/Part001.lean:L42` (`i_34`) | 仓内逐字一致 |
| 36 | 第 26 条第 1 款/项 | `SupervisionSystemsA.lean:L96` | `S001/Part001.lean:L43` (`i_35`) | 仓内逐字一致 |
| 37 | 第 27 条第 1 款/项 | `SupervisionSystemsA.lean:L140` | `S001/Part001.lean:L44` | 仓内多款拼接逐字一致 |
| 38 | 第 28 条第 1 款/项 | `SupervisionSystemsA.lean:L168` | `S001/Part001.lean:L45` | 仓内多款拼接逐字一致 |
| 39 | 第 29 条第 2 款/项 | `SupervisionSystemsA.lean:L213` | `S001/Part001.lean:L47` (`i_39`) | 仓内逐字一致 |
| 40 | 第 29 条第 1 款/项 | `SupervisionSystemsA.lean:L251` | `S001/Part001.lean:L46` (`i_38`) | 仓内逐字一致 |
| 41 | 第 29 条第 3 款/项 | `SupervisionSystemsA.lean:L257` | `S001/Part001.lean:L48` (`i_40`) | 仓内逐字一致 |
| 42 | 第 30 条第 1 款/项 | `SupervisionSystemsA.lean:L304` | `S001/Part001.lean:L49` (`i_41`) | 仓内分句标点规范化一致（零异文） |
| 43 | 第 31 条第 2 款/项 | `SupervisionSystemsA.lean:L349` | `S001/Part001.lean:L51` (`i_43`) | 仓内逐字一致 |
| 44 | 第 31 条第 1 款/项 | `SupervisionSystemsA.lean:L353` | `S001/Part001.lean:L50` (`i_42`) | 仓内逐字一致 |
| 45 | 第 31 条第 3 款/项 | `SupervisionSystemsA.lean:L354` | `S001/Part001.lean:L52` (`i_44`) | 仓内逐字一致 |
| 46 | 第 32 条第 1 款/项 | `SupervisionSystemsA.lean:L379` | `S001/Part001.lean:L53` (`i_45`) | 仓内逐字一致 |
| 47 | 第 33 条第 1 款/项 | `SupervisionSystemsA.lean:L406` | `S001/Part001.lean:L54` (`i_46`) | 仓内逐字一致 |
| 48 | 第 34 条第 1 款/项 | `SupervisionSystemsA.lean:L470` | `S001/Part001.lean:L55` (`i_47`) | 仓内逐字一致 |
| 49 | 第 35 条第 1 款/项 | `SupervisionSystemsA.lean:L504` | `S001/Part001.lean:L56` (`i_48`) | 仓内逐字一致 |
| 50 | 第 36 条第 1 款/项 | `SupervisionSystemsA.lean:L533` | `S001/Part001.lean:L57` (`i_49`) | 仓内逐字一致 |
| 51 | 第 37 条第 1 款/项 | `SupervisionSystemsA.lean:L577` | `S001/Part001.lean:L58` (`i_50`) | 仓内逐字一致 |
| 52 | 第 38 条第 1 款/项 | `SupervisionSystemsA.lean:L603` | `S001/Part001.lean:L59` (`i_51`) | 仓内逐字一致 |
| 53 | 第 39 条第 1 款/项 | `SupervisionSystemsA.lean:L630` | `S001/Part001.lean:L60` (`i_52`) | 仓内逐字一致 |
| 54 | 第 40 条第 1 款/项 | `SupervisionSystemsB.lean:L39` | `S001/Part001.lean:L61` (`i_53`) | 仓内逐字一致 |
| 55 | 第 41 条第 2 款/项 | `SupervisionSystemsB.lean:L72` | `S001/Part001.lean:L63` (`i_55`) | 仓内逐字一致 |
| 56 | 第 41 条第 1 款/项 | `SupervisionSystemsB.lean:L103` | `S001/Part001.lean:L62` (`i_54`) | 仓内逐字一致 |
| 57 | 第 42 条第 2 款/项 | `SupervisionSystemsB.lean:L141` | `S001/Part001.lean:L65` (`i_57`) | 仓内逐字一致 |
| 58 | 第 42 条第 1 款/项 | `SupervisionSystemsB.lean:L146` | `S001/Part001.lean:L64` (`i_56`) | 仓内逐字一致 |
| 59 | 第 43 条第 1 款/项 | `SupervisionSystemsB.lean:L177` | `S001/Part001.lean:L66` (`i_58`) | 仓内逐字一致 |
| 60 | 第 44 条第 1 款/项 | `SupervisionSystemsB.lean:L221` | `S001/Part001.lean:L67` (`i_59`) | 仓内逐字一致 |
| 61 | 第 45 条第 1 款/项 | `SupervisionSystemsB.lean:L255` | `S001/Part001.lean:L68` (`i_60`) | 仓内逐字一致 |
| 62 | 第 45 条第 2 款/项 | `SupervisionSystemsB.lean:L261` | `S001/Part001.lean:L69` (`i_61`) | 仓内逐字一致 |
| 63 | 第 46 条第 1 款/项 | `SupervisionSystemsB.lean:L305` | `S001/Part001.lean:L70` (`i_62`) | 仓内逐字一致 |
| 64 | 第 46 条第 2 款/项 | `SupervisionSystemsB.lean:L311` | `S001/Part001.lean:L71` (`i_63`) | 仓内逐字一致 |
| 65 | 第 47 条第 1 款/项 | `SupervisionSystemsB.lean:L342` | `S001/Part001.lean:L72` (`i_64`) | 仓内逐字一致 |
| 66 | 第 48 条第 1 款/项 | `SupervisionSystemsB.lean:L370` | `S001/Part001.lean:L73` (`i_65`) | 仓内逐字一致 |
| 67 | 第 49 条第 1 款/项 | `SupervisionSystemsB.lean:L402` | `S001/Part001.lean:L74` (`i_66`) | 仓内逐字一致 |
| 68 | 第 49 条第 3 款/项 | `SupervisionSystemsB.lean:L434` | `S001/Part001.lean:L74–L77` | 仓内多款拼接逐字一致 |
| 69 | 第 49 条第 2 款/项 | `SupervisionSystemsB.lean:L440` | `S001/Part001.lean:L75` (`i_67`) | 仓内逐字一致 |
| 70 | 第 49 条第 4 款/项 | `SupervisionSystemsB.lean:L443` | `S001/Part001.lean:L77` (`i_69`) | 仓内逐字一致 |
| 71 | 第 49 条第 4 款/项 | `SupervisionSystemsB.lean:L487` | `S001/Part001.lean:L77` (`i_69`) | 仓内逐字一致 |
| 72 | 第 50 条第 1 款/项 | `SupervisionSystemsB.lean:L696` | `S001/Part001.lean:L78` (`i_70`) | 仓内逐字一致 |
| 73 | 第 51 条第 1 款/项 | `SupervisionSystemsB.lean:L734` | `S001/Part001.lean:L79` | 仓内多款拼接逐字一致 |
| 74 | 第 52 条第 1 款/项 | `SupervisionSystemsB.lean:L777` | `S001/Part001.lean:L80` (`i_72`) | 仓内逐字一致 |
| 75 | 第 53 条第 1 款/项 | `SupervisionSystemsB.lean:L810` | `S001/Part001.lean:L81` (`i_73`) | 仓内逐字一致 |
| 76 | 第 54 条第 2 款/项 | `SupervisionSystemsB.lean:L863` | `S001/Part001.lean:L83` (`i_75`) | 仓内逐字一致 |
| 77 | 第 54 条第 1 款/项 | `SupervisionSystemsB.lean:L868` | `S001/Part001.lean:L82` (`i_74`) | 仓内逐字一致 |
| 78 | 第 54 条第 3 款/项 | `SupervisionSystemsB.lean:L870` | `S001/Part001.lean:L84` (`i_76`) | 仓内逐字一致 |
| 79 | 第 55 条第 1 款/项 | `SupervisionSystemsB.lean:L905` | `S001/Part001.lean:L85` (`i_77`) | 仓内逐字一致 |
| 80 | 第 56 条第 1 款/项 | `PlanningAndZoning.lean:L35` | `S001/Part001.lean:L86` (`i_78`) | 仓内逐字一致 |
| 81 | 第 57 条第 1 款/项 | `PlanningAndZoning.lean:L78` | `S001/Part001.lean:L87` (`i_79`) | 仓内逐字一致 |
| 82 | 第 58 条第 1 款/项 | `PlanningAndZoning.lean:L101` | `S001/Part001.lean:L88` (`i_80`) | 仓内逐字一致 |
| 83 | 第 59 条第 1 款/项 | `PlanningAndZoning.lean:L129` | `S001/Part001.lean:L89` (`i_81`) | 仓内逐字一致 |
| 84 | 第 59 条第 2 款/项 | `PlanningAndZoning.lean:L158` | `S001/Part001.lean:L90` (`i_82`) | 仓内逐字一致 |
| 85 | 第 60 条第 2 款/项 | `PlanningAndZoning.lean:L199` | `S001/Part001.lean:L92` (`i_84`) | 仓内逐字一致 |
| 86 | 第 60 条第 1 款/项 | `PlanningAndZoning.lean:L203` | `S001/Part001.lean:L91` (`i_83`) | 仓内逐字一致 |
| 87 | 第 60 条第 3 款/项 | `PlanningAndZoning.lean:L204` | `S001/Part001.lean:L93` (`i_85`) | 仓内逐字一致 |
| 88 | 第 61 条第 3 款/项 | `PlanningAndZoning.lean:L242` | `S001/Part001.lean:L96` (`i_88`) | 仓内逐字一致 |
| 89 | 第 61 条第 1 款/项 | `PlanningAndZoning.lean:L246` | `S001/Part001.lean:L94` (`i_86`) | 仓内逐字一致 |
| 90 | 第 61 条第 2 款/项 | `PlanningAndZoning.lean:L247` | `S001/Part001.lean:L95` (`i_87`) | 仓内逐字一致 |
| 91 | 第 62 条第 1 款/项 | `PlanningAndZoning.lean:L282` | `S001/Part001.lean:L97` | 仓内多款拼接逐字一致 |
| 92 | 第 63 条第 1 款/项 | `PlanningAndZoning.lean:L315` | `S001/Part001.lean:L98` (`i_90`) | 仓内逐字一致 |
| 93 | 第 64 条第 1 款/项 | `PlanningAndZoning.lean:L343` | `S001/Part001.lean:L99` (`i_91`) | 仓内逐字一致 |
| 94 | 第 65 条第 1 款/项 | `PlanningAndZoning.lean:L380` | `S001/Part001.lean:L100` | 仓内多款拼接逐字一致 |
| 95 | 第 66 条第 2 款/项 | `PlanningAndZoning.lean:L411` | `S001/Part001.lean:L102` (`i_94`) | 仓内逐字一致 |
| 96 | 第 66 条第 1 款/项 | `PlanningAndZoning.lean:L416` | `S001/Part001.lean:L101` (`i_93`) | 仓内逐字一致 |
| 97 | 第 66 条第 3 款/项 | `PlanningAndZoning.lean:L417` | `S001/Part001.lean:L103` (`i_95`) | 仓内逐字一致 |
| 98 | 第 67 条第 1 款/项 | `PlanningAndZoning.lean:L465` | `S001/Part001.lean:L104` | 仓内多款拼接逐字一致 |
| 99 | 第 68 条第 1 款/项 | `StandardsAndMonitoring.lean:L35` | `S001/Part001.lean:L105` (`i_97`) | 仓内逐字一致 |
| 100 | 第 69 条第 2 款/项 | `StandardsAndMonitoring.lean:L68` | `S001/Part001.lean:L106–L107` | 仓内多款拼接逐字一致 |
| 101 | 第 69 条第 1 款/项 | `StandardsAndMonitoring.lean:L73` | `S001/Part001.lean:L106` (`i_98`) | 仓内逐字一致 |
| 102 | 第 70 条第 1 款/项 | `StandardsAndMonitoring.lean:L126` | `S001/Part001.lean:L108` (`i_100`) | 仓内逐字一致 |
| 103 | 第 71 条第 1 款/项 | `StandardsAndMonitoring.lean:L154` | `S001/Part001.lean:L109` (`i_101`) | 仓内逐字一致 |
| 104 | 第 72 条第 1 款/项 | `StandardsAndMonitoring.lean:L180` | `S001/Part001.lean:L110` (`i_102`) | 仓内逐字一致 |
| 105 | 第 73 条第 1 款/项 | `StandardsAndMonitoring.lean:L212` | `S001/Part001.lean:L111` (`i_103`) | 仓内逐字一致 |
| 106 | 第 74 条第 1 款/项 | `StandardsAndMonitoring.lean:L247` | `S001/Part001.lean:L112` (`i_104`) | 仓内逐字一致 |
| 107 | 第 75 条第 2 款/项 | `StandardsAndMonitoring.lean:L275` | `S001/Part001.lean:L114` (`i_106`) | 仓内逐字一致 |
| 108 | 第 75 条第 1 款/项 | `StandardsAndMonitoring.lean:L279` | `S001/Part001.lean:L113` (`i_105`) | 仓内逐字一致 |
| 109 | 第 76 条第 2 款/项 | `StandardsAndMonitoring.lean:L310` | `S001/Part001.lean:L116` (`i_108`) | 仓内逐字一致 |
| 110 | 第 76 条第 1 款/项 | `StandardsAndMonitoring.lean:L315` | `S001/Part001.lean:L115` (`i_107`) | 仓内逐字一致 |
| 111 | 第 76 条第 3 款/项 | `StandardsAndMonitoring.lean:L316` | `S001/Part001.lean:L117` (`i_109`) | 仓内逐字一致 |
| 112 | 第 77 条第 3 款/项 | `StandardsAndMonitoring.lean:L352` | `S001/Part001.lean:L120` (`i_112`) | 仓内逐字一致 |
| 113 | 第 77 条第 1 款/项 | `StandardsAndMonitoring.lean:L356` | `S001/Part001.lean:L118` (`i_110`) | 仓内逐字一致 |
| 114 | 第 77 条第 2 款/项 | `StandardsAndMonitoring.lean:L357` | `S001/Part001.lean:L119` (`i_111`) | 仓内逐字一致 |
| 115 | 第 78 条第 2 款/项 | `StandardsAndMonitoring.lean:L400` | `S001/Part001.lean:L122` (`i_114`) | 仓内逐字一致 |
| 116 | 第 78 条第 1 款/项 | `StandardsAndMonitoring.lean:L404` | `S001/Part001.lean:L121` (`i_113`) | 仓内逐字一致 |
| 117 | 第 79 条第 1 款/项 | `StandardsAndMonitoring.lean:L438` | `S001/Part001.lean:L123` (`i_115`) | 仓内逐字一致 |
| 118 | 第 80 条第 1 款/项 | `StandardsAndMonitoring.lean:L473` | `S001/Part001.lean:L124` (`i_116`) | 仓内逐字一致 |
| 119 | 第 80 条第 2 款/项 | `StandardsAndMonitoring.lean:L507` | `S001/Part001.lean:L125` (`i_117`) | 仓内逐字一致 |
| 120 | 第 81 条第 1 款/项 | `StandardsAndMonitoring.lean:L545` | `S001/Part001.lean:L126` (`i_118`) | 仓内逐字一致 |
| 121 | 第 82 条第 1 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L44` | `S001/Part001.lean:L127` (`i_119`) | 仓内逐字一致 |
| 122 | 第 82 条第 2 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L49` | `S001/Part001.lean:L128` (`i_120`) | 仓内逐字一致 |
| 123 | 第 83 条第 2 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L88` | `S001/Part001.lean:L130` (`i_122`) | 仓内逐字一致 |
| 124 | 第 83 条第 1 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L93` | `S001/Part001.lean:L129` (`i_121`) | 仓内逐字一致 |
| 125 | 第 84 条第 1 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L127` | `S001/Part001.lean:L131` (`i_123`) | 仓内逐字一致 |
| 126 | 第 84 条第 2 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L132` | `S001/Part001.lean:L132` (`i_124`) | 仓内逐字一致 |
| 127 | 第 85 条第 2 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L168` | `S001/Part001.lean:L134` (`i_126`) | 仓内逐字一致 |
| 128 | 第 85 条第 1 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L172` | `S001/Part001.lean:L133` (`i_125`) | 仓内逐字一致 |
| 129 | 第 86 条第 1 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L205` | `S001/Part001.lean:L135` (`i_127`) | 仓内骨架截断/首句一致 + 固定镜像 `8cfb75cfc5` |
| 130 | 第 86 条第 2 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L210` | `S001/Part001.lean:L135..S001/Part002.lean:L9` | 仓内分句标点规范化一致（零异文） |
| 131 | 第 86 条第 3 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L211` | `S001/Part002.lean:L9` (`i_129`) | 仓内逐字一致 |
| 132 | 第 87 条第 1 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L250` | `S001/Part002.lean:L10` (`i_130`) | 仓内骨架截断/首句一致 + 固定镜像 `8cfb75cfc5` |
| 133 | 第 87 条第 2 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L287` | `S001/Part002.lean:L11` (`i_131`) | 仓内逐字一致 |
| 134 | 第 88 条第 2 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L332` | `S001/Part002.lean:L12–L13` | 仓内多款拼接逐字一致 |
| 135 | 第 88 条第 1 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L337` | `S001/Part002.lean:L12` (`i_132`) | 仓内逐字一致 |
| 136 | 第 89 条第 1 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L364` | `S001/Part002.lean:L14` (`i_134`) | 仓内逐字一致 |
| 137 | 第 89 条第 1.1 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L368` | `S001/Part002.lean:L14` (`i_134`) | 仓内逐字一致 |
| 138 | 第 89 条第 1.2 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L369` | `S001/Part002.lean:L14` (`i_134`) | 仓内逐字一致 |
| 139 | 第 89 条第 1.3 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L370` | `S001/Part002.lean:L14` (`i_134`) | 仓内逐字一致 |
| 140 | 第 90 条第 1 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L422` | `S001/Part002.lean:L15` (`i_135`) | 仓内骨架截断/首句一致 + 固定镜像 `8cfb75cfc5` |
| 141 | 第 90 条第 2 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L427` | `S001/Part002.lean:L16` (`i_136`) | 仓内逐字一致 |
| 142 | 第 91 条第 1 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L473` | `S001/Part002.lean:L17` (`i_137`) | 仓内骨架截断/首句一致 + 固定镜像 `8cfb75cfc5` |
| 143 | 第 92 条第 1 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L503` | `S001/Part002.lean:L18` (`i_138`) | 仓内逐字一致 |
| 144 | 第 92 条第 2 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L508` | `S001/Part002.lean:L19` (`i_139`) | 仓内逐字一致 |
| 145 | 第 92 条第 3 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L509` | `S001/Part002.lean:L20` (`i_140`) | 仓内逐字一致 |
| 146 | 第 93 条第 1 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L549` | `S001/Part002.lean:L21` (`i_141`) | 仓内逐字一致 |
| 147 | 第 93 条第 2 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L554` | `S001/Part002.lean:L22` (`i_142`) | 仓内逐字一致 |
| 148 | 第 93 条第 3 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L555` | `S001/Part002.lean:L23` (`i_143`) | 仓内逐字一致 |
| 149 | 第 93 条第 3 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L595` | `S001/Part002.lean:L23` (`i_143`) | 仓内逐字一致 |
| 150 | 第 94 条第 1 款/项 | `ImpactAssessmentGeneralAndPlan.lean:L720` | `S001/Part002.lean:L24` (`i_144`) | 仓内逐字一致 |
| 151 | 第 95 条第 2 款/项 | `ImpactAssessmentProjects.lean:L35` | `S001/Part002.lean:L26` (`i_146`) | 仓内逐字一致 |
| 152 | 第 95 条第 1 款/项 | `ImpactAssessmentProjects.lean:L39` | `S001/Part002.lean:L25` (`i_145`) | 仓内逐字一致 |
| 153 | 第 95 条第 2.1 款/项 | `ImpactAssessmentProjects.lean:L40` | `S001/Part002.lean:L26` (`i_146`) | 仓内逐字一致 |
| 154 | 第 95 条第 2.2 款/项 | `ImpactAssessmentProjects.lean:L41` | `S001/Part002.lean:L26` (`i_146`) | 仓内逐字一致 |
| 155 | 第 95 条第 2.3 款/项 | `ImpactAssessmentProjects.lean:L42` | `S001/Part002.lean:L26` (`i_146`) | 仓内逐字一致 |
| 156 | 第 95 条第 3 款/项 | `ImpactAssessmentProjects.lean:L43` | `S001/Part002.lean:L27` (`i_147`) | 仓内逐字一致 |
| 157 | 第 95 条第 2.1 款/项 | `ImpactAssessmentProjects.lean:L63` | `S001/Part002.lean:L26` (`i_146`) | 仓内逐字一致 |
| 158 | 第 95 条第 2.2 款/项 | `ImpactAssessmentProjects.lean:L67` | `S001/Part002.lean:L26` (`i_146`) | 仓内逐字一致 |
| 159 | 第 95 条第 2.3 款/项 | `ImpactAssessmentProjects.lean:L68` | `S001/Part002.lean:L26` (`i_146`) | 仓内逐字一致 |
| 160 | 第 96 条第 1 款/项 | `ImpactAssessmentProjects.lean:L110` | `S001/Part002.lean:L28` (`i_148`) | 仓内逐字一致 |
| 161 | 第 96 条第 1.1 款/项 | `ImpactAssessmentProjects.lean:L114` | `S001/Part002.lean:L28` (`i_148`) | 仓内逐字一致 |
| 162 | 第 96 条第 1.2 款/项 | `ImpactAssessmentProjects.lean:L115` | `S001/Part002.lean:L28` (`i_148`) | 仓内逐字一致 |
| 163 | 第 96 条第 1.3 款/项 | `ImpactAssessmentProjects.lean:L116` | `S001/Part002.lean:L28` (`i_148`) | 仓内逐字一致 |
| 164 | 第 96 条第 1.4 款/项 | `ImpactAssessmentProjects.lean:L117` | `S001/Part002.lean:L28` (`i_148`) | 仓内逐字一致 |
| 165 | 第 96 条第 1.5 款/项 | `ImpactAssessmentProjects.lean:L118` | `S001/Part002.lean:L28` (`i_148`) | 仓内逐字一致 |
| 166 | 第 96 条第 1.6 款/项 | `ImpactAssessmentProjects.lean:L119` | `S001/Part002.lean:L28` (`i_148`) | 仓内逐字一致 |
| 167 | 第 96 条第 1.7 款/项 | `ImpactAssessmentProjects.lean:L120` | `S001/Part002.lean:L28` (`i_148`) | 仓内逐字一致 |
| 168 | 第 96 条第 1.8 款/项 | `ImpactAssessmentProjects.lean:L121` | `S001/Part002.lean:L28` (`i_148`) | 仓内逐字一致 |
| 169 | 第 96 条第 2 款/项 | `ImpactAssessmentProjects.lean:L122` | `S001/Part002.lean:L29` (`i_149`) | 仓内逐字一致 |
| 170 | 第 97 条第 2 款/项 | `ImpactAssessmentProjects.lean:L185` | `S001/Part002.lean:L31` (`i_151`) | 仓内逐字一致 |
| 171 | 第 97 条第 1 款/项 | `ImpactAssessmentProjects.lean:L189` | `S001/Part002.lean:L30` (`i_150`) | 仓内逐字一致 |
| 172 | 第 97 条第 3 款/项 | `ImpactAssessmentProjects.lean:L190` | `S001/Part002.lean:L32` (`i_152`) | 仓内骨架截断/首句一致 + 固定镜像 `8cfb75cfc5` |
| 173 | 第 98 条第 1 款/项 | `ImpactAssessmentProjects.lean:L224` | `S001/Part002.lean:L33` (`i_153`) | 仓内逐字一致 |
| 174 | 第 98 条第 2 款/项 | `ImpactAssessmentProjects.lean:L229` | `S001/Part002.lean:L34` (`i_154`) | 仓内逐字一致 |
| 175 | 第 98 条第 3 款/项 | `ImpactAssessmentProjects.lean:L230` | `S001/Part002.lean:L35` (`i_155`) | 仓内逐字一致 |
| 176 | 第 99 条第 2 款/项 | `ImpactAssessmentProjects.lean:L266` | `S001/Part002.lean:L37` (`i_157`) | 仓内逐字一致 |
| 177 | 第 99 条第 1 款/项 | `ImpactAssessmentProjects.lean:L271` | `S001/Part002.lean:L36` (`i_156`) | 仓内逐字一致 |
| 178 | 第 99 条第 3 款/项 | `ImpactAssessmentProjects.lean:L272` | `S001/Part002.lean:L38` (`i_158`) | 仓内逐字一致 |
| 179 | 第 100 条第 1 款/项 | `ImpactAssessmentProjects.lean:L311` | `S001/Part002.lean:L39` (`i_159`) | 仓内逐字一致 |
| 180 | 第 100 条第 2 款/项 | `ImpactAssessmentProjects.lean:L316` | `S001/Part002.lean:L40` (`i_160`) | 仓内逐字一致 |
| 181 | 第 100 条第 3 款/项 | `ImpactAssessmentProjects.lean:L317` | `S001/Part002.lean:L41` (`i_161`) | 仓内逐字一致 |
| 182 | 第 100 条第 4 款/项 | `ImpactAssessmentProjects.lean:L318` | `S001/Part002.lean:L42` (`i_162`) | 仓内逐字一致 |
| 183 | 第 101 条第 1 款/项 | `ImpactAssessmentProjects.lean:L365` | `S001/Part002.lean:L43` (`i_163`) | 仓内逐字一致 |
| 184 | 第 101 条第 2 款/项 | `ImpactAssessmentProjects.lean:L370` | `S001/Part002.lean:L44` (`i_164`) | 仓内逐字一致 |
| 185 | 第 103 条第 1 款/项 | `ImpactAssessmentProjects.lean:L430` | `S001/Part002.lean:L49` (`i_169`) | 仓内逐字一致 |
| 186 | 第 104 条第 1 款/项 | `ImpactAssessmentProjects.lean:L461` | `S001/Part002.lean:L50` (`i_170`) | 仓内逐字一致 |
| 187 | 第 104 条第 1.1 款/项 | `ImpactAssessmentProjects.lean:L465` | `S001/Part002.lean:L50` (`i_170`) | 仓内逐字一致 |
| 188 | 第 104 条第 1.2 款/项 | `ImpactAssessmentProjects.lean:L466` | `S001/Part002.lean:L50` (`i_170`) | 仓内逐字一致 |
| 189 | 第 104 条第 1.3 款/项 | `ImpactAssessmentProjects.lean:L467` | `S001/Part002.lean:L50` (`i_170`) | 仓内逐字一致 |
| 190 | 第 104 条第 1.4 款/项 | `ImpactAssessmentProjects.lean:L468` | `S001/Part002.lean:L50` (`i_170`) | 仓内逐字一致 |
| 191 | 第 104 条第 3 款/项 | `ImpactAssessmentProjects.lean:L501` | `S001/Part002.lean:L52` (`i_172`) | 仓内逐字一致 |
| 192 | 第 104 条第 2 款/项 | `ImpactAssessmentProjects.lean:L507` | `S001/Part002.lean:L51` (`i_171`) | 仓内逐字一致 |
| 193 | 第 105 条第 1 款/项 | `ImpactAssessmentProjects.lean:L554` | `S001/Part002.lean:L53` (`i_173`) | 仓内逐字一致 |
| 194 | 第 105 条第 1.1 款/项 | `ImpactAssessmentProjects.lean:L558` | `S001/Part002.lean:L53` (`i_173`) | 仓内逐字一致 |
| 195 | 第 105 条第 1.2 款/项 | `ImpactAssessmentProjects.lean:L559` | `S001/Part002.lean:L53` (`i_173`) | 仓内逐字一致 |
| 196 | 第 105 条第 1.3 款/项 | `ImpactAssessmentProjects.lean:L560` | `S001/Part002.lean:L53` (`i_173`) | 仓内逐字一致 |
| 197 | 第 105 条第 1.4 款/项 | `ImpactAssessmentProjects.lean:L561` | `S001/Part002.lean:L53` | 仓内骨架引导与字段一致 + 固定镜像 `8cfb75cfc5` |
| 198 | 第 105 条第 1.5 款/项 | `ImpactAssessmentProjects.lean:L562` | `S001/Part002.lean:L53` | 仓内仅存条首引导，分项依托固定镜像 `8cfb75cfc5` |
| 199 | 第 108 条第 1 款/项 | `ImpactAssessmentProjects.lean:L628` | `S001/Part002.lean:L57` (`i_177`) | 仓内逐字一致 |
| 200 | 第 109 条第 1 款/项 | `ImpactAssessmentProjects.lean:L663` | `S001/Part002.lean:L58` (`i_178`) | 仓内骨架截断/首句一致 + 固定镜像 `8cfb75cfc5` |
| 201 | 第 110 条第 1 款/项 | `ImpactAssessmentProjects.lean:L709` | `S001/Part002.lean:L59` (`i_179`) | 仓内分句标点规范化一致（零异文） |
| 202 | 第 111 条第 1 款/项 | `CompensationAndEmergency.lean:L38` | `S001/Part002.lean:L60` (`i_180`) | 仓内骨架截断/首句一致 + 固定镜像 `8cfb75cfc5` |
| 203 | 第 111 条第 2 款/项 | `CompensationAndEmergency.lean:L63` | `S001/Part002.lean:L61` (`i_181`) | 仓内分句标点规范化一致（零异文） |
| 204 | 第 112 条第 1 款/项 | `CompensationAndEmergency.lean:L113` | `S001/Part002.lean:L62` (`i_182`) | 仓内分句标点规范化一致（零异文） |
| 205 | 第 113 条第 1 款/项 | `CompensationAndEmergency.lean:L147` | `S001/Part002.lean:L63` (`i_183`) | 仓内分句标点规范化一致（零异文） |
| 206 | 第 113 条第 2 款/项 | `CompensationAndEmergency.lean:L152` | `S001/Part002.lean:L64` (`i_184`) | 仓内分句标点规范化一致（零异文） |
| 207 | 第 113 条第 3 款/项 | `CompensationAndEmergency.lean:L153` | `S001/Part002.lean:L65` (`i_185`) | 仓内分句标点规范化一致（零异文） |
| 208 | 第 113 条第 4 款/项 | `CompensationAndEmergency.lean:L154` | `S001/Part002.lean:L66` (`i_186`) | 仓内分句标点规范化一致（零异文） |
| 209 | 第 114 条第 1 款/项 | `CompensationAndEmergency.lean:L191` | `S001/Part002.lean:L67` (`i_187`) | 仓内分句标点规范化一致（零异文） |
| 210 | 第 114 条第 2 款/项 | `CompensationAndEmergency.lean:L196` | `S001/Part002.lean:L68` (`i_188`) | 仓内分句标点规范化一致（零异文） |
| 211 | 第 115 条第 2 款/项 | `CompensationAndEmergency.lean:L238` | `S001/Part002.lean:L70` (`i_190`) | 仓内分句标点规范化一致（零异文） |
| 212 | 第 115 条第 1 款/项 | `CompensationAndEmergency.lean:L243` | `S001/Part002.lean:L69` (`i_189`) | 仓内分句标点规范化一致（零异文） |
| 213 | 第 115 条第 3 款/项 | `CompensationAndEmergency.lean:L244` | `S001/Part002.lean:L71` (`i_191`) | 仓内分句标点规范化一致（零异文） |
| 214 | 第 116 条第 1 款/项 | `CompensationAndEmergency.lean:L271` | `S001/Part002.lean:L72` (`i_192`) | 仓内分句标点规范化一致（零异文） |
| 215 | 第 117 条第 1 款/项 | `CompensationAndEmergency.lean:L302` | `S001/Part002.lean:L73` (`i_193`) | 仓内分句标点规范化一致（零异文） |
| 216 | 第 118 条第 1 款/项 | `CompensationAndEmergency.lean:L349` | `S001/Part002.lean:L74` (`i_194`) | 仓内骨架截断/首句一致 + 固定镜像 `8cfb75cfc5` |
| 217 | 第 119 条第 1 款/项 | `CompensationAndEmergency.lean:L395` | `S001/Part002.lean:L75` (`i_195`) | 仓内分句标点规范化一致（零异文） |
| 218 | 第 120 条第 1 款/项 | `CompensationAndEmergency.lean:L422` | `S001/Part002.lean:L76` (`i_196`) | 仓内分句标点规范化一致（零异文） |
| 219 | 第 121 条第 2 款/项 | `CompensationAndEmergency.lean:L456` | `S001/Part002.lean:L77–L78` | 仓内多款拼接逐字一致 |
| 220 | 第 121 条第 1 款/项 | `CompensationAndEmergency.lean:L461` | `S001/Part002.lean:L77` (`i_197`) | 仓内逐字一致 |
| 221 | 第 122 条第 1 款/项 | `CompensationAndEmergency.lean:L500` | `S001/Part002.lean:L79` (`i_199`) | 仓内逐字一致 |
| 222 | 第 123 条第 1 款/项 | `CompensationAndEmergency.lean:L553` | `S001/Part002.lean:L80–L81` | 仓内多款拼接逐字一致 |
| 223 | 第 123 条第 2 款/项 | `CompensationAndEmergency.lean:L558` | `S001/Part002.lean:L81` (`i_201`) | 仓内逐字一致 |
| 224 | 第 124 条第 1 款/项 | `CompensationAndEmergency.lean:L597` | `S001/Part002.lean:L82–L83` | 仓内多款拼接逐字一致 |
| 225 | 第 124 条第 2 款/项 | `CompensationAndEmergency.lean:L602` | `S001/Part002.lean:L82–L83` | 仓内多款拼接逐字一致 |
| 226 | 第 125 条第 1 款/项 | `CompensationAndEmergency.lean:L643` | `S001/Part002.lean:L84` (`i_204`) | 仓内逐字一致 |
| 227 | 第 125 条第 2 款/项 | `CompensationAndEmergency.lean:L648` | `S001/Part002.lean:L85` (`i_205`) | 仓内逐字一致 |
| 228 | 第 126 条第 1 款/项 | `CompensationAndEmergency.lean:L687` | `S001/Part002.lean:L86` (`i_206`) | 仓内逐字一致 |
| 229 | 第 126 条第 2 款/项 | `CompensationAndEmergency.lean:L692` | `S001/Part002.lean:L87` (`i_207`) | 仓内逐字一致 |
| 230 | 第 127 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L44` | `S001/Part002.lean:L88` (`i_208`) | 仓内逐字一致 |
| 231 | 第 128 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L106` | `S001/Part002.lean:L89` (`i_209`) | 仓内逐字一致 |
| 232 | 第 129 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L142` | `S001/Part002.lean:L90` (`i_210`) | 仓内逐字一致 |
| 233 | 第 129 条第 2 款/项 | `GuaranteesAndPublicParticipation.lean:L146` | `S001/Part002.lean:L91` (`i_211`) | 仓内逐字一致 |
| 234 | 第 130 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L172` | `S001/Part002.lean:L92` (`i_212`) | 仓内逐字一致 |
| 235 | 第 131 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L199` | `S001/Part002.lean:L93` (`i_213`) | 仓内逐字一致 |
| 236 | 第 132 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L230` | `S001/Part002.lean:L94` (`i_214`) | 仓内逐字一致 |
| 237 | 第 133 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L275` | `S001/Part002.lean:L95` (`i_215`) | 仓内逐字一致 |
| 238 | 第 134 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L301` | `S001/Part002.lean:L96` (`i_216`) | 仓内逐字一致 |
| 239 | 第 135 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L324` | `S001/Part002.lean:L97` (`i_217`) | 仓内逐字一致 |
| 240 | 第 136 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L355` | `S001/Part002.lean:L98` (`i_218`) | 仓内逐字一致 |
| 241 | 第 137 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L394` | `S001/Part002.lean:L99` (`i_219`) | 仓内逐字一致 |
| 242 | 第 137 条第 2 款/项 | `GuaranteesAndPublicParticipation.lean:L398` | `S001/Part002.lean:L100` (`i_220`) | 仓内逐字一致 |
| 243 | 第 138 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L435` | `S001/Part002.lean:L101–L102` | 仓内多款拼接逐字一致 |
| 244 | 第 138 条第 2 款/项 | `GuaranteesAndPublicParticipation.lean:L440` | `S001/Part002.lean:L102` (`i_222`) | 仓内逐字一致 |
| 245 | 第 139 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L475` | `S001/Part002.lean:L103` (`i_223`) | 仓内逐字一致 |
| 246 | 第 140 条第 2 款/项 | `GuaranteesAndPublicParticipation.lean:L510` | `S001/Part002.lean:L105` (`i_225`) | 仓内逐字一致 |
| 247 | 第 140 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L515` | `S001/Part002.lean:L104` (`i_224`) | 仓内逐字一致 |
| 248 | 第 141 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L553` | `S001/Part002.lean:L106` (`i_226`) | 仓内逐字一致 |
| 249 | 第 142 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L599` | `S001/Part002.lean:L107` (`i_227`) | 仓内逐字一致 |
| 250 | 第 143 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L633` | `S001/Part002.lean:L108` (`i_228`) | 仓内逐字一致 |
| 251 | 第 144 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L665` | `S001/Part002.lean:L109` (`i_229`) | 仓内逐字一致 |
| 252 | 第 145 条第 1 款/项 | `GuaranteesAndPublicParticipation.lean:L696` | `S001/Part002.lean:L110` (`i_230`) | 仓内逐字一致 |
| 253 | 第 145 条第 2 款/项 | `GuaranteesAndPublicParticipation.lean:L700` | `S001/Part002.lean:L111` (`i_231`) | 仓内逐字一致 |
| 254 | 第 145 条第 3 款/项 | `GuaranteesAndPublicParticipation.lean:L701` | `S001/Part002.lean:L112` (`i_232`) | 仓内逐字一致 |
