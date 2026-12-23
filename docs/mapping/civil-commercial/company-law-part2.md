## 《中华人民共和国公司法》（2023年修订）下篇全覆盖建模：第 134–266 条

本专题在不修改任何既有语义模块与覆盖分片的前提下，于公司法标准目录 `CnLaw/Semantics/CivilCommercial/Company/` 下新增七个实质规则模块（声明命名空间沿用 `CnLaw.Semantics.CivilCommercial.CompanyLawPart2.*`）及一个逐字规范对照模块 `NormVerifySupplementPart2.lean`，覆盖[《中华人民共和国公司法》](http://www.npc.gov.cn/npc/c2/c30834/202312/t20231229_433999.html)（`cn_03_007`，2023年12月29日第十四届全国人民代表大会常务委员会第七次会议第二次修订，2024年7月1日起施行，共 266 条）第五章第五节至第十五章尚未在覆盖分片登记的全部 130 条条款（第 134–145、147–161、163–223、225–266 条；第 146、162、224 条由既有模块 `ReductionRepurchase` 保持独立覆盖）。

全部 255 处法定引文均已逐条对照仓内语料 `corpus/company_law.md` 编程逐字核验（255/255 零异文，完整行号对照见文末第四节；本轮修订已同步修正第 137 条第 1 款第 1 项末尾一处半角分号笔误为全角分号），未查明事实统一保留三态未决值 `FactStatus.undetermined`；全部金额与比例均以精确整数分及整数交叉相乘表达，自然月/年法定期限（3年、1年、半年、6个月、5年、2年、3年及施行日期 `2024-07-01`）统一采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历运算。

### 一、模块结构与条款覆盖总览

| 模块（`CnLaw.Semantics.CivilCommercial.Company.*`） | 覆盖条款 | 核心建模内容 | 代表公开定理 |
| --- | --- | --- | --- |
| `ListedCompanyAndShareIssuance` | 第 134–145、147–156 条（22 条） | 上市公司界定、1年内超总资产30%重大资产买卖或担保2/3特别表决、独立董事与章程治理事项、审计委员会过半数前置审批、董事会秘书、关联董事回避与不足3人提交股东会、信息披露与禁止代持、控股子公司禁持母公司股份；面额股与无面额股（1/2计入注册资本）、类别股及其公开发行限制与监事/审计委员会选举同权、记名股票、禁止折价、纸面股票、授权资本制（3年精确公历与50%上限）、全体董事2/3发股表决与公开募股注册承销代收 | `art135_trigger_and_compliance_iff`、`art135_exact_thirty_percent_boundary`、`art139_two_unconflicted_directors_must_escalate`、`art144_class_share_iff`、`art152_authorized_capital_full_iff` |
| `ShareTransferAndStateInvested` | 第 157–161、163–177 条（20 条） | 股份自由转让、交易场所、背书过户与20日/5日股东名册冻结窗、公开发行前1年与董监高25%/离职半年限售（精确公历及周年届满日双候选分歧）、非公开发行公司异议股东回购（60日/90日/6个月）、财务资助禁止与员工持股计划/公司利益10%累计上限例外、公示催告、股东资格继承；国家出资公司特别法优先、出资人职责机构、党组织领导作用、国有独资公司章程、7项不可授权事项、外部董事过半数、经理兼任与外部兼职限制、审计委员会替代监事会及内控合规 | `art159_register_change_full_iff`、`art160_anniversary_boundary_disagree`、`art161_appraisal_full_iff`、`art163_financial_assistance_full_iff`、`art172_delegation_boundary_iff`、`art173_wholly_state_board_iff` |
| `DirectorsOfficersDuties` | 第 178–193 条（16 条） | 五项任职资格禁入（5年/2年/3年/3年精确公历及失信被执行人）、守法依章、忠实与勤勉义务（含事实董事规则）、六项禁止忠实违背行为、关联交易/商业机会/竞业禁止、一般公司董事会回避（与第139条跨条对照）、归入权、列席质询、对公司赔偿、股东代表诉讼与全资子公司双重代表诉讼（180日与1%门槛）、股东直接诉讼、职务侵权对外赔偿、影子指示连带责任、董事责任保险（与第188条主体范围不对称对照） | `art178_disqualification_full_iff`、`art180_fiduciary_duty_full_iff`、`cross_art139_vs_art185_proxy_asymmetry`、`art189_derivative_suit_full_iff`、`cross_art188_vs_art190_191_193_supervisor_asymmetry` |
| `CorporateBondsAndFinance` | 第 194–217 条（24 条） | 公司债券定义与公私募双轨、公开发行注册与募集办法、纸面债券、强制记名债券、持有人名册、登记结算制度、转让背书、股份有限公司可转债及持有人转股选择权、公开发行债券持有人会议及受托管理人；财会制度与年度审计、年会前20日置备、税后利润分配（以当年税后利润为唯一分配来源，明确未弥补亏损计量时点并显式区分“账面法定公积金余额足够”与“亏损确已实际弥补”——不将第214条公积金补亏许可改为法定必用顺序，未用当年利润全额补亏时须独立核验其他合法途径实际冲抵且缺证保持 `.undetermined`→10%法定公积金/50%封顶→在总和不超过当年税后利润余额内经股东会决议提任意公积金→差异化分配→库存股不分红）、违法分红退还赔偿、6个月精确公历分红期限、资本公积金来源、公积金补亏顺位与25%转增留存底线、会计师事务所聘用解聘与陈述权、禁止另立账簿及个人名义存公司资金 | `art202_convertible_bond_iff`、`art209_report_delivery_iff`、`art210_profit_distribution_iff`、`art210_discretionary_reserve_balance_boundaries`、`art210_actual_loss_offset_boundaries`、`art212_dividend_deadline_full_characterization`、`art214_reserve_use_iff` |
| `MergerDivisionCapitalChanges` | 第 218–223、225–228 条（10 条） | 吸收合并与新设合并、简易合并（90%母子公司与10%小额合并，含章程排除但书不对称证明）、10日通知/30日公告/30日或45日债权人请求权、债权债务概括承继、公司分立与债务连带责任、弥补亏损简易减资（豁免个别通知但须30日公告，法定+任意公积金达50%前禁分红，含与第210条第1款口径对照）、违法减资退还恢复赔偿、增资优先权（有限公司默认有 vs 股份公司默认无精确反转）与增资缴纳准用 | `art219_para1_vs_para2_charter_override_asymmetry`、`art220_merger_procedure_full_iff`、`cross_art225_vs_art210_reserve_base_distinction`、`art226_illegal_reduction_full_iff`、`art227_llc_vs_jsc_default_inversion` |
| `DissolutionLiquidationAndForeignBranches` | 第 229–249 条（21 条） | 五类法定解散事由与10日公示、第1/2项事由未分配前2/3决议存续（有限公司全体 vs 股份公司出席表决权分母）、10%司法解散僵局、董事为法定清算义务人15日组组、法院指定清算组双轨申请、清算组七项职权、10日通知/60日公告与申报期清偿禁令、四级清偿顺位、资不抵债转破产移交、清算组成员归责标准不对称（对公司怠于履职 vs 对债权人故意/重大过失）、普通注销、简易注销（20日公告/20日申请/承诺不实连带）、强制注销（满3年精确公历/60日公告/原责任不受影响）、破产转致；外国公司分支机构设立审批、境内代表与资金、名称章程、非法人地位、守法保护及撤离清偿前禁资产出境 | `art230_continuation_iff`、`art232_liquidation_obligation_full_iff`、`art235_liquidation_notice_full_iff`、`art238_ordinary_dereliction_asymmetry`、`art240_simple_deregistration_full_iff`、`art241_three_years_full_characterization`、`art249_branch_withdrawal_iff` |
| `LegalLiabilityAndSupplementary` | 第 250–266 条（17 条） | 第 250–264 条全部行政处罚/过错推定赔偿/民事赔偿优先/刑事转致（精确整数分罚款区间与多要件触发），含第252条情节严重罚则算术倒挂断崖与第256条单纯虚假记载罚基缺口定理、第260条精确公历6个月未开业停业与歇业例外；第265条四项法定定义（含第2项控股股东恰好50%边界缺口双候选 `DisagreeOn` 证明）；第266条 `2024-07-01` 精确公历施行边界与存量出资期限过渡调整 | `art252_serious_penalty_inversion_cliff`、`art256_standalone_false_record_zero_company_fine_base`、`art260_six_month_threshold_full_characterization`、`art263_civil_priority_full`、`art265_controlling_shareholder_full_and_exact_disagreement`、`art265_exact_fifty_percent_disagree`、`art266_in_force_full_characterization` |
| `NormVerifySupplementPart2` | 第 134–145、147–161、163–223、225–266 条（130 条） | 逐款绑定全部 130 条（218 款）官方语料原文至 `LegalModel.mapSingleExplicit`，补全 `cn_03_007` 本专题逐字覆盖核验 | `nvP2_first_clause_decode_sound` |

### 二、显性证出的规范边界、算术倒挂与双候选解释分歧（供法学复核）

以下七项发现均忠实依据现行官方成文法逐字建模并由纯内核证成，不预断最终法学定性（立法技术瑕疵 / 待补解释空白 / 立法有意留白），全部留交法学专家复核：

1. **第 252 条“情节严重”罚则算术倒挂断崖（`art252_serious_penalty_inversion_cliff`、`art252_inversion_concrete_witness`）**：第 252 条对虚假出资/未按期出资一般情形设“5万元以上20万元以下”罚款，而“情节严重的”改为“虚假出资或者未出资金额的5%以上15%以下”。全称证明：凡虚假或未出资金额不超过 333,333.33 元（`33,333,333` 分）时，情节严重的法定最高罚款上限严格低于一般情形的法定最低罚款下限（如未出资 20 万元时，情节严重最高仅罚 3 万元 < 一般情形最低 5 万元）。
2. **第 256 条清算单纯虚假记载公司比例罚基缺口（`art256_standalone_false_record_zero_company_fine_base`）**：第 256 条行为要件列举隐匿财产、虚假记载资产负债表或财产清单、未清偿债务前分配财产三类行为，但公司罚款计算基数仅写“隐匿财产或者未清偿债务前分配公司财产金额的5%以上10%以下”。当公司仅作虚假记载且无隐匿或提前分配金额时，任何正数公司罚款均无法落在法定比例区间内。
3. **第 265 条第 2 项“控股股东”恰好 50% 边界字面缺口（`art265_controlling_shareholder_full_and_exact_disagreement`、`art265_exact_fifty_percent_disagree`）**：2023 年修订将第 265 条第 2 项前段改为“超过百分之五十”，而后段仍保留“虽然低于百分之五十，但……已足以对股东会的决议产生重大影响”，导致恰好持股/出资 50% 且具重大影响的情形落入字面措辞真空。本专题并列登记严格字面读法与体系包含读法两个未核验（`.unverified`）`Interpretation.Candidate`，证出精确分歧域与 `DisagreeOn` 反例。
4. **第 160 条“一年内/半年内”周年届满日边界双候选分歧（`art160_calendar_lockup_full_and_disagreement`、`art160_anniversary_boundary_disagree`）**：公开发行前股份上市 1 年限售与董监高离职后半年限售，在恰好满 1 年或满 6 个月对应日当日是否仍受禁售限制存在含当日（对接《民法典》第 201–202 条）与不含当日两种口径；双候选均登记为 `.unverified` 并证出 `DisagreeOn`。
5. **第 139 条 vs 第 185 条关联董事回避跨条不对称（`cross_art139_vs_art185_proxy_asymmetry`）**：上市公司第 139 条明文禁止关联董事代理其他董事投票并规定过半数无关联董事出席，而一般公司第 185 条仅规定表决权不计入表决权总数且未明文禁止代理投票。
6. **第 188 条 vs 第 190、191、193 条监事主体覆盖不对称（`cross_art188_vs_art190_191_193_supervisor_asymmetry`）**：第 188 条对公司赔偿涵盖“董事、监事、高级管理人员”，而第 190 条股东直接诉讼、第 191 条对外职务侵权仅明列“董事、高级管理人员”，第 193 条责任保险仅明列“董事”。
7. **第 219 条章程但书、第 225 条 vs 第 210 条公积金基数及第 238 条清算组成员内外归责不对称**：分别证出第 219 条第 1 款无章程排除但书而第 2 款有（`art219_para1_vs_para2_charter_override_asymmetry`）、第 225 条第 3 款简易减资分红解锁计入“法定+任意公积金”达 50% 而第 210 条第 1 款仅计“法定公积金”（`cross_art225_vs_art210_reserve_base_distinction`）、第 238 条清算组成员对公司一般怠于履职即赔而对债权人须故意或重大过失方赔（`art238_ordinary_dereliction_asymmetry`）。

### 三、零冲突隔离与复核边界

- 本专题全部新文件统一归置于公司法标准目录 `CnLaw/Semantics/CivilCommercial/Company/` 与独立分片 `data/semantic_coverage/company-law-part2.json`，与 `CnLaw/Semantics/CivilCommercial/Company/` 下全部既有模块零命名冲突且对其零改动，不修改 `data/semantic_coverage/reduction-repurchase.json`，并与《公司法》上篇（第 1–133 条）的模块文件、覆盖分片和映射路径保持 100% 互不相交。
- 配套行政法规《国务院关于实施〈中华人民共和国公司法〉注册资本登记管理制度的规定》（2024年7月1日施行）及财政部《关于公司法、外商投资法施行后有关财务处理问题的通知》（财资〔2025〕101号）仅作背景标注，不隐性改写现行法律条文要件。

### 四、130 条仓内语料逐条对照表（`corpus/company_law.md`，可离线复算）

下表为本专题全部 130 条条款登记 `corpus/company_law.md` 精确行号、对应模块与登记公开定理声明行号及逐字校验计数（合计 `255/255` 处 `.registered "cn_03_007"` 引文与仓内语料逐字一致，零差异；另可对照仓内骨架 `CnLawNational/N/CivilCommercial/S007/`）。离线复算方式：逐条提取 `CnLaw/Semantics/CivilCommercial/Company/` 下本专题 7 个章节模块中 `.registered "cn_03_007"` 引文字串，去除空白换行后核验其为 `corpus/company_law.md` 对应条文行段的精确子串。

| 条号 | 仓内语料 `path:line` | 模块与公开定理行号 | 逐字核验 |
| --- | --- | --- | --- |
| 第 134 条 | `corpus/company_law.md:L745` | `ListedCompanyAndShareIssuance.lean:94` (`art134_listed_company_iff`) | 1/1 逐字一致 |
| 第 135 条 | `corpus/company_law.md:L747` | `ListedCompanyAndShareIssuance.lean:143` (`art135_trigger_and_compliance_iff`) | 1/1 逐字一致 |
| 第 136 条 | `corpus/company_law.md:L749-L751` | `ListedCompanyAndShareIssuance.lean:245` (`art136_governance_iff`) | 2/2 逐字一致 |
| 第 137 条 | `corpus/company_law.md:L753-L761` | `ListedCompanyAndShareIssuance.lean:335` (`art137_prior_approval_iff`) | 5/5 逐字一致 |
| 第 138 条 | `corpus/company_law.md:L763` | `ListedCompanyAndShareIssuance.lean:401` (`art138_board_secretary_iff`) | 1/1 逐字一致 |
| 第 139 条 | `corpus/company_law.md:L765` | `ListedCompanyAndShareIssuance.lean:488` (`art139_escalation_and_compliance_iff`) | 2/2 逐字一致 |
| 第 140 条 | `corpus/company_law.md:L767-L769` | `ListedCompanyAndShareIssuance.lean:604` (`art140_disclosure_and_nominee_iff`) | 2/2 逐字一致 |
| 第 141 条 | `corpus/company_law.md:L771-L773` | `ListedCompanyAndShareIssuance.lean:653` (`art141_cross_holding_iff`) | 2/2 逐字一致 |
| 第 142 条 | `corpus/company_law.md:L779-L783` | `ListedCompanyAndShareIssuance.lean:710` (`art142_share_par_regime_iff`) | 3/3 逐字一致 |
| 第 143 条 | `corpus/company_law.md:L785-L787` | `ListedCompanyAndShareIssuance.lean:765` (`art143_fair_issuance_iff`) | 2/2 逐字一致 |
| 第 144 条 | `corpus/company_law.md:L789-L801` | `ListedCompanyAndShareIssuance.lean:851` (`art144_class_share_iff`) | 5/5 逐字一致 |
| 第 145 条 | `corpus/company_law.md:L803-L813` | `ListedCompanyAndShareIssuance.lean:914` (`art145_class_share_charter_iff`) | 3/3 逐字一致 |
| 第 147 条 | `corpus/company_law.md:L819-L821` | `ListedCompanyAndShareIssuance.lean:963` (`art147_registered_stock_iff`) | 2/2 逐字一致 |
| 第 148 条 | `corpus/company_law.md:L823` | `ListedCompanyAndShareIssuance.lean:994` (`art148_par_issue_price_iff`) | 1/1 逐字一致 |
| 第 149 条 | `corpus/company_law.md:L825-L837` | `ListedCompanyAndShareIssuance.lean:1049` (`art149_certificate_form_iff`) | 4/4 逐字一致 |
| 第 150 条 | `corpus/company_law.md:L839` | `ListedCompanyAndShareIssuance.lean:1098` (`art150_stock_delivery_iff`) | 1/1 逐字一致 |
| 第 151 条 | `corpus/company_law.md:L841-L853` | `ListedCompanyAndShareIssuance.lean:1143` (`art151_new_share_resolution_iff`) | 3/3 逐字一致 |
| 第 152 条 | `corpus/company_law.md:L855-L857` | `ListedCompanyAndShareIssuance.lean:1225` (`art152_three_year_window_full_characterization`) | 2/2 逐字一致 |
| 第 153 条 | `corpus/company_law.md:L859` | `ListedCompanyAndShareIssuance.lean:1306` (`art153_board_issuance_vote_iff`) | 1/1 逐字一致 |
| 第 154 条 | `corpus/company_law.md:L861-L877` | `ListedCompanyAndShareIssuance.lean:1373` (`art154_public_offering_iff`) | 3/3 逐字一致 |
| 第 155 条 | `corpus/company_law.md:L879` | `ListedCompanyAndShareIssuance.lean:1424` (`art155_underwriting_iff`) | 1/1 逐字一致 |
| 第 156 条 | `corpus/company_law.md:L881-L885` | `ListedCompanyAndShareIssuance.lean:1476` (`art156_bank_collection_iff`) | 3/3 逐字一致 |
| 第 157 条 | `corpus/company_law.md:L889` | `ShareTransferAndStateInvested.lean:92` (`art157_share_transfer_iff`) | 1/1 逐字一致 |
| 第 158 条 | `corpus/company_law.md:L891` | `ShareTransferAndStateInvested.lean:125` (`art158_transfer_venue_iff`) | 1/1 逐字一致 |
| 第 159 条 | `corpus/company_law.md:L893-L895` | `ShareTransferAndStateInvested.lean:187` (`art159_register_change_full_iff`) | 2/2 逐字一致 |
| 第 160 条 | `corpus/company_law.md:L897-L901` | `ShareTransferAndStateInvested.lean:331` (`art160_calendar_lockup_full_and_disagreement`) | 3/3 逐字一致 |
| 第 161 条 | `corpus/company_law.md:L903-L913` | `ShareTransferAndStateInvested.lean:479` (`art161_six_month_disposal_full_characterization`) | 3/3 逐字一致 |
| 第 163 条 | `corpus/company_law.md:L937-L941` | `ShareTransferAndStateInvested.lean:600` (`art163_financial_assistance_full_iff`) | 3/3 逐字一致 |
| 第 164 条 | `corpus/company_law.md:L943` | `ShareTransferAndStateInvested.lean:664` (`art164_lost_stock_reissue_iff`) | 1/1 逐字一致 |
| 第 165 条 | `corpus/company_law.md:L945` | `ShareTransferAndStateInvested.lean:697` (`art165_listed_trading_iff`) | 1/1 逐字一致 |
| 第 166 条 | `corpus/company_law.md:L947` | `ShareTransferAndStateInvested.lean:732` (`art166_listed_disclosure_iff`) | 1/1 逐字一致 |
| 第 167 条 | `corpus/company_law.md:L949` | `ShareTransferAndStateInvested.lean:767` (`art167_shareholder_inheritance_iff`) | 1/1 逐字一致 |
| 第 168 条 | `corpus/company_law.md:L953-L955` | `ShareTransferAndStateInvested.lean:820` (`art168_state_invested_full_iff`) | 2/2 逐字一致 |
| 第 169 条 | `corpus/company_law.md:L957-L959` | `ShareTransferAndStateInvested.lean:875` (`art169_contributor_authority_iff`) | 2/2 逐字一致 |
| 第 170 条 | `corpus/company_law.md:L961` | `ShareTransferAndStateInvested.lean:916` (`art170_party_org_governance_iff`) | 1/1 逐字一致 |
| 第 171 条 | `corpus/company_law.md:L963` | `ShareTransferAndStateInvested.lean:957` (`art171_wholly_state_charter_iff`) | 1/1 逐字一致 |
| 第 172 条 | `corpus/company_law.md:L965` | `ShareTransferAndStateInvested.lean:1002` (`art172_delegation_boundary_iff`) | 1/1 逐字一致 |
| 第 173 条 | `corpus/company_law.md:L967-L973` | `ShareTransferAndStateInvested.lean:1086` (`art173_wholly_state_board_iff`) | 4/4 逐字一致 |
| 第 174 条 | `corpus/company_law.md:L975-L977` | `ShareTransferAndStateInvested.lean:1143` (`art174_manager_appointment_iff`) | 2/2 逐字一致 |
| 第 175 条 | `corpus/company_law.md:L979` | `ShareTransferAndStateInvested.lean:1182` (`art175_concurrent_office_iff`) | 1/1 逐字一致 |
| 第 176 条 | `corpus/company_law.md:L981` | `ShareTransferAndStateInvested.lean:1222` (`art176_audit_committee_replacement_iff`) | 1/1 逐字一致 |
| 第 177 条 | `corpus/company_law.md:L983` | `ShareTransferAndStateInvested.lean:1261` (`art177_internal_compliance_iff`) | 1/1 逐字一致 |
| 第 178 条 | `corpus/company_law.md:L987-L1001` | `DirectorsOfficersDuties.lean:150` (`art178_within_years_bar_full_characterization`) | 5/5 逐字一致 |
| 第 179 条 | `corpus/company_law.md:L1003` | `DirectorsOfficersDuties.lean:229` (`art179_compliance_duty_iff`) | 1/1 逐字一致 |
| 第 180 条 | `corpus/company_law.md:L1005-L1009` | `DirectorsOfficersDuties.lean:282` (`art180_fiduciary_duty_full_iff`) | 3/3 逐字一致 |
| 第 181 条 | `corpus/company_law.md:L1011-L1023` | `DirectorsOfficersDuties.lean:376` (`art181_prohibited_act_iff`) | 7/7 逐字一致 |
| 第 182 条 | `corpus/company_law.md:L1025-L1027` | `DirectorsOfficersDuties.lean:423` (`art182_self_dealing_iff`) | 2/2 逐字一致 |
| 第 183 条 | `corpus/company_law.md:L1029-L1033` | `DirectorsOfficersDuties.lean:465` (`art183_corporate_opportunity_iff`) | 3/3 逐字一致 |
| 第 184 条 | `corpus/company_law.md:L1035` | `DirectorsOfficersDuties.lean:502` (`art184_non_compete_iff`) | 1/1 逐字一致 |
| 第 185 条 | `corpus/company_law.md:L1037` | `DirectorsOfficersDuties.lean:548` (`art185_board_recusal_iff`) | 1/1 逐字一致 |
| 第 186 条 | `corpus/company_law.md:L1039` | `DirectorsOfficersDuties.lean:605` (`art186_disgorgement_iff`) | 1/1 逐字一致 |
| 第 187 条 | `corpus/company_law.md:L1041` | `DirectorsOfficersDuties.lean:644` (`art187_attendance_inquiry_iff`) | 1/1 逐字一致 |
| 第 188 条 | `corpus/company_law.md:L1043` | `DirectorsOfficersDuties.lean:698` (`art188_company_damages_iff`) | 1/1 逐字一致 |
| 第 189 条 | `corpus/company_law.md:L1045-L1051` | `DirectorsOfficersDuties.lean:773` (`art189_derivative_suit_full_iff`) | 4/4 逐字一致 |
| 第 190 条 | `corpus/company_law.md:L1053` | `DirectorsOfficersDuties.lean:847` (`art190_direct_suit_iff`) | 1/1 逐字一致 |
| 第 191 条 | `corpus/company_law.md:L1055` | `DirectorsOfficersDuties.lean:899` (`art191_external_tort_full_iff`) | 1/1 逐字一致 |
| 第 192 条 | `corpus/company_law.md:L1057` | `DirectorsOfficersDuties.lean:954` (`art192_shadow_instruction_iff`) | 1/1 逐字一致 |
| 第 193 条 | `corpus/company_law.md:L1059-L1061` | `DirectorsOfficersDuties.lean:1010` (`art193_director_insurance_full_iff`) | 2/2 逐字一致 |
| 第 194 条 | `corpus/company_law.md:L1065-L1069` | `CorporateBondsAndFinance.lean:100` (`art194_corporate_bond_iff`) | 3/3 逐字一致 |
| 第 195 条 | `corpus/company_law.md:L1071-L1093` | `CorporateBondsAndFinance.lean:150` (`art195_public_bond_iff`) | 2/2 逐字一致 |
| 第 196 条 | `corpus/company_law.md:L1095` | `CorporateBondsAndFinance.lean:201` (`art196_paper_bond_iff`) | 1/1 逐字一致 |
| 第 197 条 | `corpus/company_law.md:L1097` | `CorporateBondsAndFinance.lean:242` (`art197_registered_bond_iff`) | 1/1 逐字一致 |
| 第 198 条 | `corpus/company_law.md:L1099-L1109` | `CorporateBondsAndFinance.lean:284` (`art198_bond_register_iff`) | 2/2 逐字一致 |
| 第 199 条 | `corpus/company_law.md:L1111` | `CorporateBondsAndFinance.lean:331` (`art199_depository_system_iff`) | 1/1 逐字一致 |
| 第 200 条 | `corpus/company_law.md:L1113-L1115` | `CorporateBondsAndFinance.lean:369` (`art200_bond_transfer_iff`) | 2/2 逐字一致 |
| 第 201 条 | `corpus/company_law.md:L1117` | `CorporateBondsAndFinance.lean:400` (`art201_bond_endorsement_iff`) | 1/1 逐字一致 |
| 第 202 条 | `corpus/company_law.md:L1119-L1121` | `CorporateBondsAndFinance.lean:445` (`art202_convertible_bond_iff`) | 2/2 逐字一致 |
| 第 203 条 | `corpus/company_law.md:L1123` | `CorporateBondsAndFinance.lean:499` (`art203_conversion_option_full_iff`) | 1/1 逐字一致 |
| 第 204 条 | `corpus/company_law.md:L1125-L1127` | `CorporateBondsAndFinance.lean:561` (`art204_bondholder_meeting_full_iff`) | 2/2 逐字一致 |
| 第 205 条 | `corpus/company_law.md:L1129` | `CorporateBondsAndFinance.lean:606` (`art205_bond_trustee_iff`) | 1/1 逐字一致 |
| 第 206 条 | `corpus/company_law.md:L1131-L1135` | `CorporateBondsAndFinance.lean:658` (`art206_trustee_duty_full_iff`) | 3/3 逐字一致 |
| 第 207 条 | `corpus/company_law.md:L1139` | `CorporateBondsAndFinance.lean:691` (`art207_accounting_system_iff`) | 1/1 逐字一致 |
| 第 208 条 | `corpus/company_law.md:L1141-L1143` | `CorporateBondsAndFinance.lean:725` (`art208_annual_report_iff`) | 2/2 逐字一致 |
| 第 209 条 | `corpus/company_law.md:L1145-L1147` | `CorporateBondsAndFinance.lean:778` (`art209_report_delivery_iff`) | 2/2 逐字一致 |
| 第 210 条 | `corpus/company_law.md:L1149-L1157` | `CorporateBondsAndFinance.lean:891` (`art210_profit_distribution_iff`) | 5/5 逐字一致 |
| 第 211 条 | `corpus/company_law.md:L1159` | `CorporateBondsAndFinance.lean:1087` (`art211_illegal_dividend_full_iff`) | 1/1 逐字一致 |
| 第 212 条 | `corpus/company_law.md:L1161` | `CorporateBondsAndFinance.lean:1128` (`art212_dividend_deadline_full_characterization`) | 1/1 逐字一致 |
| 第 213 条 | `corpus/company_law.md:L1163` | `CorporateBondsAndFinance.lean:1204` (`art213_capital_reserve_iff`) | 1/1 逐字一致 |
| 第 214 条 | `corpus/company_law.md:L1165-L1169` | `CorporateBondsAndFinance.lean:1262` (`art214_reserve_use_iff`) | 3/3 逐字一致 |
| 第 215 条 | `corpus/company_law.md:L1171-L1173` | `CorporateBondsAndFinance.lean:1312` (`art215_auditor_decision_iff`) | 2/2 逐字一致 |
| 第 216 条 | `corpus/company_law.md:L1175` | `CorporateBondsAndFinance.lean:1345` (`art216_audit_materials_iff`) | 1/1 逐字一致 |
| 第 217 条 | `corpus/company_law.md:L1177-L1179` | `CorporateBondsAndFinance.lean:1381` (`art217_offbook_and_account_iff`) | 2/2 逐字一致 |
| 第 218 条 | `corpus/company_law.md:L1183-L1185` | `MergerDivisionCapitalChanges.lean:113` (`art218_merger_effect_full`) | 1/1 逐字一致 |
| 第 219 条 | `corpus/company_law.md:L1187-L1191` | `MergerDivisionCapitalChanges.lean:168` (`art219_short_form_merger_full_iff`) | 3/3 逐字一致 |
| 第 220 条 | `corpus/company_law.md:L1193` | `MergerDivisionCapitalChanges.lean:250` (`art220_merger_procedure_full_iff`) | 1/1 逐字一致 |
| 第 221 条 | `corpus/company_law.md:L1195` | `MergerDivisionCapitalChanges.lean:299` (`art221_merger_succession_iff`) | 1/1 逐字一致 |
| 第 222 条 | `corpus/company_law.md:L1197-L1199` | `MergerDivisionCapitalChanges.lean:338` (`art222_division_procedure_iff`) | 2/2 逐字一致 |
| 第 223 条 | `corpus/company_law.md:L1201` | `MergerDivisionCapitalChanges.lean:375` (`art223_division_debt_iff`) | 1/1 逐字一致 |
| 第 225 条 | `corpus/company_law.md:L1209-L1213` | `MergerDivisionCapitalChanges.lean:439` (`art225_simple_reduction_full_iff`) | 3/3 逐字一致 |
| 第 226 条 | `corpus/company_law.md:L1215` | `MergerDivisionCapitalChanges.lean:509` (`art226_illegal_reduction_full_iff`) | 1/1 逐字一致 |
| 第 227 条 | `corpus/company_law.md:L1217-L1219` | `MergerDivisionCapitalChanges.lean:558` (`art227_preemptive_increase_iff`) | 2/2 逐字一致 |
| 第 228 条 | `corpus/company_law.md:L1221-L1223` | `MergerDivisionCapitalChanges.lean:609` (`art228_capital_increase_payment_iff`) | 2/2 逐字一致 |
| 第 229 条 | `corpus/company_law.md:L1227-L1239` | `DissolutionLiquidationAndForeignBranches.lean:139` (`art229_dissolution_disclosure_iff`) | 7/7 逐字一致 |
| 第 230 条 | `corpus/company_law.md:L1241-L1243` | `DissolutionLiquidationAndForeignBranches.lean:197` (`art230_continuation_iff`) | 2/2 逐字一致 |
| 第 231 条 | `corpus/company_law.md:L1245` | `DissolutionLiquidationAndForeignBranches.lean:247` (`art231_judicial_dissolution_iff`) | 1/1 逐字一致 |
| 第 232 条 | `corpus/company_law.md:L1247-L1251` | `DissolutionLiquidationAndForeignBranches.lean:316` (`art232_liquidation_obligation_full_iff`) | 3/3 逐字一致 |
| 第 233 条 | `corpus/company_law.md:L1253-L1255` | `DissolutionLiquidationAndForeignBranches.lean:384` (`art233_court_liquidation_iff`) | 2/2 逐字一致 |
| 第 234 条 | `corpus/company_law.md:L1257-L1271` | `DissolutionLiquidationAndForeignBranches.lean:481` (`art234_liquidation_power_iff`) | 8/8 逐字一致 |
| 第 235 条 | `corpus/company_law.md:L1273-L1277` | `DissolutionLiquidationAndForeignBranches.lean:545` (`art235_liquidation_notice_full_iff`) | 3/3 逐字一致 |
| 第 236 条 | `corpus/company_law.md:L1279-L1283` | `DissolutionLiquidationAndForeignBranches.lean:605` (`art236_liquidation_waterfall_iff`) | 3/3 逐字一致 |
| 第 237 条 | `corpus/company_law.md:L1285-L1287` | `DissolutionLiquidationAndForeignBranches.lean:668` (`art237_bankruptcy_transition_full_iff`) | 2/2 逐字一致 |
| 第 238 条 | `corpus/company_law.md:L1289-L1291` | `DissolutionLiquidationAndForeignBranches.lean:720` (`art238_committee_liability_full_iff`) | 2/2 逐字一致 |
| 第 239 条 | `corpus/company_law.md:L1293` | `DissolutionLiquidationAndForeignBranches.lean:763` (`art239_deregistration_iff`) | 1/1 逐字一致 |
| 第 240 条 | `corpus/company_law.md:L1295-L1299` | `DissolutionLiquidationAndForeignBranches.lean:819` (`art240_simple_deregistration_full_iff`) | 3/3 逐字一致 |
| 第 241 条 | `corpus/company_law.md:L1301-L1303` | `DissolutionLiquidationAndForeignBranches.lean:891` (`art241_three_years_full_characterization`) | 2/2 逐字一致 |
| 第 242 条 | `corpus/company_law.md:L1305` | `DissolutionLiquidationAndForeignBranches.lean:952` (`art242_bankruptcy_referral_iff`) | 1/1 逐字一致 |
| 第 243 条 | `corpus/company_law.md:L1309` | `DissolutionLiquidationAndForeignBranches.lean:983` (`art243_foreign_company_iff`) | 1/1 逐字一致 |
| 第 244 条 | `corpus/company_law.md:L1311-L1313` | `DissolutionLiquidationAndForeignBranches.lean:1017` (`art244_branch_establishment_iff`) | 2/2 逐字一致 |
| 第 245 条 | `corpus/company_law.md:L1315-L1317` | `DissolutionLiquidationAndForeignBranches.lean:1061` (`art245_branch_rep_and_funds_iff`) | 2/2 逐字一致 |
| 第 246 条 | `corpus/company_law.md:L1319-L1321` | `DissolutionLiquidationAndForeignBranches.lean:1109` (`art246_branch_name_charter_iff`) | 2/2 逐字一致 |
| 第 247 条 | `corpus/company_law.md:L1323-L1325` | `DissolutionLiquidationAndForeignBranches.lean:1148` (`art247_branch_liability_full_iff`) | 2/2 逐字一致 |
| 第 248 条 | `corpus/company_law.md:L1327` | `DissolutionLiquidationAndForeignBranches.lean:1189` (`art248_branch_conduct_full_iff`) | 1/1 逐字一致 |
| 第 249 条 | `corpus/company_law.md:L1329` | `DissolutionLiquidationAndForeignBranches.lean:1234` (`art249_branch_withdrawal_iff`) | 1/1 逐字一致 |
| 第 250 条 | `corpus/company_law.md:L1333` | `LegalLiabilityAndSupplementary.lean:141` (`art250_registration_fraud_full_iff`) | 1/1 逐字一致 |
| 第 251 条 | `corpus/company_law.md:L1335` | `LegalLiabilityAndSupplementary.lean:226` (`art251_disclosure_penalty_full_iff`) | 1/1 逐字一致 |
| 第 252 条 | `corpus/company_law.md:L1337` | `LegalLiabilityAndSupplementary.lean:325` (`art252_contribution_default_full_iff`) | 1/1 逐字一致 |
| 第 253 条 | `corpus/company_law.md:L1339` | `LegalLiabilityAndSupplementary.lean:419` (`art253_capital_flight_full_iff`) | 1/1 逐字一致 |
| 第 254 条 | `corpus/company_law.md:L1341-L1345` | `LegalLiabilityAndSupplementary.lean:464` (`art254_accounting_offense_iff`) | 3/3 逐字一致 |
| 第 255 条 | `corpus/company_law.md:L1347` | `LegalLiabilityAndSupplementary.lean:503` (`art255_creditor_notice_offense_full_iff`) | 1/1 逐字一致 |
| 第 256 条 | `corpus/company_law.md:L1349` | `LegalLiabilityAndSupplementary.lean:568` (`art256_liquidation_offense_full_iff`) | 1/1 逐字一致 |
| 第 257 条 | `corpus/company_law.md:L1351-L1353` | `LegalLiabilityAndSupplementary.lean:662` (`art257_intermediary_liability_full_iff`) | 2/2 逐字一致 |
| 第 258 条 | `corpus/company_law.md:L1355` | `LegalLiabilityAndSupplementary.lean:701` (`art258_registry_misconduct_iff`) | 1/1 逐字一致 |
| 第 259 条 | `corpus/company_law.md:L1357` | `LegalLiabilityAndSupplementary.lean:739` (`art259_impersonation_full_iff`) | 1/1 逐字一致 |
| 第 260 条 | `corpus/company_law.md:L1359-L1361` | `LegalLiabilityAndSupplementary.lean:810` (`art260_six_month_threshold_full_characterization`) | 2/2 逐字一致 |
| 第 261 条 | `corpus/company_law.md:L1363` | `LegalLiabilityAndSupplementary.lean:891` (`art261_unauthorized_foreign_branch_full_iff`) | 1/1 逐字一致 |
| 第 262 条 | `corpus/company_law.md:L1365` | `LegalLiabilityAndSupplementary.lean:928` (`art262_national_security_revocation_iff`) | 1/1 逐字一致 |
| 第 263 条 | `corpus/company_law.md:L1367` | `LegalLiabilityAndSupplementary.lean:979` (`art263_civil_priority_full`) | 1/1 逐字一致 |
| 第 264 条 | `corpus/company_law.md:L1369` | `LegalLiabilityAndSupplementary.lean:1022` (`art264_criminal_referral_iff`) | 1/1 逐字一致 |
| 第 265 条 | `corpus/company_law.md:L1373-L1381` | `LegalLiabilityAndSupplementary.lean:1143` (`art265_controlling_shareholder_full_and_exact_disagreement`) | 5/5 逐字一致 |
| 第 266 条 | `corpus/company_law.md:L1383-L1385` | `LegalLiabilityAndSupplementary.lean:1312` (`art266_in_force_full_characterization`) | 2/2 逐字一致 |
