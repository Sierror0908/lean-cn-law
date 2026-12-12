# 法条与 Lean 4 形式化声明映射表（Legal Mapping）

本索引提供中国现行法律条文（`corpus/*.md`）与仓库内 Lean 4 模块、结构化数据、可执行函数及证明定理的双向检索，方便法学审阅者核对“哪一条法条对应哪一段代码与定理”。

---

## 一、全量骨架层（自动抽取与内核校验）

| 官方文本文件 | `lexifina/china-law` 对应路径 | Lean 4 骨架模块 | 条文数 | 款数 | 编号连续性定理 |
|---|---|---|---:|---:|---|
| [`corpus/labor_contract_law.md`](../corpus/labor_contract_law.md) | `法律/劳动合同法` | `CnLaw.Generated.LaborContractLaw` | 98 | 152 | `labor_contract_law_numbering_ok` |
| [`corpus/labor_contract_law_impl.md`](../corpus/labor_contract_law_impl.md) | `行政法规/中华人民共和国劳动合同法实施条例` | `CnLaw.Generated.LaborContractLawImpl` | 38 | 40 | `labor_contract_law_impl_numbering_ok` |
| [`corpus/income_tax_law.md`](../corpus/income_tax_law.md) | `法律/个人所得税法` | `CnLaw.Generated.IncomeTaxLaw` | 22 | 43 | `income_tax_law_numbering_ok` |
| [`corpus/income_tax_impl.md`](../corpus/income_tax_impl.md) | `行政法规/中华人民共和国个人所得税法实施条例` | `CnLaw.Generated.IncomeTaxImpl` | 36 | 52 | `income_tax_impl_numbering_ok` |
| [`corpus/civil_code_succession.md`](../corpus/civil_code_succession.md) | `法律/民法典`（第1119–1163条） | `CnLaw.Generated.CivilCodeSuccession` | 45 | 71 | `civil_code_succession_numbering_ok` |
| [`corpus/civil_code_succession_interp1.md`](../corpus/civil_code_succession_interp1.md) | `司法解释/最高人民法院关于适用《中华人民共和国民法典》继承编的解释（一）` | `CnLaw.Generated.CivilCodeSuccessionInterp1` | 45 | 52 | `civil_code_succession_interp1_numbering_ok` |

跨文本结构证明位于 [`CnLaw/Generated/SkeletonProofs.lean`](../CnLaw/Generated/SkeletonProofs.lean)：
- `all_resolved_refs_sound`（证明全部 90 处体内唯一去重交叉引用目标真实存在且现行有效）
- `labor_hierarchy_ok`、`tax_hierarchy_ok`、`succession_hierarchy_ok`（证明上下位法效力位阶一致）

---

## 二、《劳动合同法》及《实施条例》语义映射（`CnLaw/Semantics/LaborContract.lean`）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《劳动合同法》第12条、第19条第1/3款、第70条 | 合同类型与最长试用期上限（1/2/6个月、非全日制与任务型0个月） | `ContractKind`, `maxProbationMonths` | `probation_cliff_at_36_months` |
| 《劳动合同法》第20条 + 《实施条例》第15条 | 试用期工资底线（80%与当地最低工资） | `minProbationWageFen` | — |
| 《劳动合同法》第14条第2款第(三)项 + 第44条第(一)项 | 连续两次固定期限合同续订无固定期限的北京/上海口径分歧 | `Art14SecondTermInterpretation`, `mustSignOpenEnded` | `art14_interpretation_divergence` |
| 《劳动合同法》第47条第1款、第2款 | 经济补偿计算（半月折算、3倍社平与12年双封顶） | `Tenure`, `countedHalfMonths`, `severanceFen` | `severance_monotone_when_tenure_le_12y`, `severance_non_monotone_cliff`, `severance_cliff_concrete_20y` |
| 《劳动合同法》第47条第2款（修法草案补丁） | 方案 A（解除12年耦合）与方案 B（统一36倍社平总额上限） | `severancePatchedFen`, `severancePatchedTotalCapFen` | `severance_patched_monotone_wage`, `severance_patched_monotone_tenure`, `severance_total_cap_monotone_wage`, `severance_total_cap_monotone_tenure` |
| 《劳动合同法》第87条 + 《实施条例》第25条 | 违法解除/终止赔偿金（2N） | `unlawfulTerminationDamagesFen` | `unlawful_damages_eq_two_times_severance` |
| 《劳动合同法》第40条、第47条第3款 + 《实施条例》第20条 | 代通知金（上月工资）vs 经济补偿（12个月均薪）口径对比及统一补丁 | `noticePayFen`, `avg12MonthWageFen`, `noticePayPatchedFen` | `notice_pay_base_divergence`, `notice_pay_patched_eq_severance_base` |
| 《劳动合同法》第82条第1款 + 《实施条例》第6条、第7条 | 未签书面合同双倍工资差额月数上限（11个月） | `doubleWagePenaltyMonths` | `double_wage_max_11_months` |

---

## 三、《个人所得税法》及年终奖政策映射（`CnLaw/Semantics/IncomeTax.lean`）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《个人所得税法》第2条第1款第1–4项、第6条第2款 | 综合所得（工资100%、劳务80%、特许权80%、稿酬56%） | `ComprehensiveGross`, `comprehensiveIncomeAmountFen` | — |
| 《暂行办法》（国发〔2023〕13号提高标准后）第20条 | 七项专项附加扣除与房贷/房租互斥 | `SpecialAdditionalDeductions`, `specialAdditionalTotalFen` | — |
| 《个人所得税法》第3条第(一)项、第6条第1款第(一)项及税率表一 | 7级超额累进速算扣除法 vs 逐级分段累加法 | `comprehensiveTaxQuickFen`, `comprehensiveTaxBracketSumFen`, `comprehensiveNetFen` | `comprehensive_quick_eq_bracket_sum`, `comprehensive_net_monotone`, `comprehensive_net_strictly_monotone_yuan` |
| 财税〔2018〕164号 & 财政部 税务总局公告2023年第30号 | 年终奖单独计税公式与6大跳档悬崖 | `bonusSeparateTaxFen`, `bonusSeparateNetFen` | `bonus_cliff_36k` .. `bonus_cliff_960k`, `bonus_all_six_cliffs` |
| 年终奖政策衔接修法草案 | 将月速算扣除数修正为 `12 × 月速算扣除数` | `bonusPatchedTaxFen`, `bonusPatchedNetFen` | `bonus_patched_monotone`, `bonus_patched_strictly_monotone_yuan` |
| 《个人所得税法》第6条第1款第(一)项 vs 2023年第30号公告第2条 | 低薪“负税基陷阱”与自动择优 | `totalTaxSeparateFen`, `totalTaxCombinedFen`, `optimalBonusChoice` | `optimalBonusChoice_spec`, `combined_zero_when_total_le_deduction`, `separate_tax_negative_base_trap` |

---

## 四、《民法典》第六编（继承）及司法解释（一）映射（`CnLaw/Semantics/Succession.lean`）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《民法典》第1123条 | 遗赠扶养协议 > 遗嘱/遗赠 > 法定继承 | `SuccessionMode`, `resolveSuccessionMode` | `mode_priority_agreement` |
| 《民法典》第1125条第1–2款 | 继承权绝对丧失（1-2项）与宽恕恢复（3-5项） | `DisqualifyReason`, `retainsRight` | `absolute_cannot_be_forgiven`, `relative_forgiven_restores` |
| 《民法典》第1127、1128、1129、1130(1)、1155、1160条 | 法定继承均等基准全量分配（直系无限代位、旁系1代代位、丧偶儿媳/女婿、胎儿保留份、收归国有/集体；不含酌情增减分产） | `LinealDescendant`, `SiblingBranch`, `FamilyCase`, `statutoryDistribute` | `statutory_shares_conserved`, `second_order_zero_when_first_order_present`, `subrogation_branch_sum_eq_share`, `subrogation_per_stirpes_conserved` |
| 《民法典》第1121条第2款（及补丁草案） | 同一事件死亡先后推定漏洞（均无其他继承人死锁 + 非传递性） | `diesBeforeLiteral`, `mutuallyEligible`, `resolveDeathOrderPatched` | `art1121_both_no_other_heirs_contradiction`, `art1121_kinship_not_transitive`, `art1121_patched_asymmetric` |
| 《民法典》第1134–1137条、第1142条第3款（及补丁） | 遗嘱日期仅到“年、月、日”导致同日多份抵触遗嘱无唯一最大值 | `FormalWill`, `dateLater`, `resolveConflictingWillsPatched` | `art1142_same_day_wills_no_unique_latest`, `art1142_patched_strict_later_wins`, `art1142_patched_same_day_conflict_symmetric` |
| 《民法典》第1124条第1款 vs 第2款 | 沉默期限与推定相反：遗产处理前未书面放弃视为接受 vs 知悉后60日未表示视为放弃 | `silenceOutcomeAfterDeadline` | `art1124_silence_asymmetry` |
| 《民法典》第1128条第1款 vs 第2款 | 直系代位无限深度 vs 旁系代位截断于第1代 | `canSubrogateAtDepth` | `art1128_subrogation_depth_asymmetry` |

---

<!-- phase:v0.2 -->

## 五、《企业破产法》骨架与语义映射（`CnLaw/Semantics/Bankruptcy.lean`，第二阶段 v0.2 增量）

[公司资本、股份回购和破产重整六项条件](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/commercial-rules.md)

### 1. 语料骨架与交叉引用验证

| 官方文本文件 | `lexifina/china-law` 对应路径 | Lean 4 骨架模块 | 条文数 | 款数 | 编号连续性定理 |
|---|---|---|---:|---:|---|
| [`corpus/enterprise_bankruptcy_law.md`](../corpus/enterprise_bankruptcy_law.md) | `法律/企业破产法` | `CnLaw.Generated.EnterpriseBankruptcyLaw` | 136 | 231 | `enterprise_bankruptcy_law_numbering_ok` |

- `all_resolved_refs_sound`（在第一期 90 处基础上新增《企业破产法》49 处体内交叉引用，全库累计 139 处唯一去重目标经证明全部真实存在且现行有效）。

### 2. 语义建模与证明映射

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《企业破产法》第109条、第110条 | 别除权优先受偿与不足额转普通债权 | `securedRecoveryFen`, `securedDeficiencyFen`, `collateralSurplusFen` | `secured_claim_split_conserved`, `collateral_value_split_conserved` |
| 《企业破产法》第43条第1–2款、第113条第1款 | 破产费用 → 共益债务 → 职工债权 → 社保与税款 → 普通破产债权的清偿顺位 | `waterfall`, `ClaimClasses`, `Distribution`, `liquidate` | `waterfall_conserved`, `waterfall_strict_priority`, `liquidate_conserved`, `liquidate_no_overpayment`, `liquidate_ordinary_paid_implies_senior_full`, `liquidate_tax_paid_implies_employee_full`, `liquidate_monotone_assets` |
| 《企业破产法》第43条第3款、第113条第2款 | 同一顺序按比例分配（向下取整到分） | `proRataFen`, `proRataAll` | `proRata_le_claim`, `proRata_monotone_claim`, `proRata_sum_le_div`, `proRata_total_le_pool`, `div_add_div_le_add_div` |
| 《企业破产法》第41条、第42条、第43条第1款 vs 第2款（及补丁） | “随时清偿”与“先行清偿破产费用”的到期先后依赖 | `ExpenseEvent`, `payAsYouGo`, `expensesByPriority` | `art43_pay_as_you_go_path_dependence`, `art43_patched_order_independent`, `art43_patched_fees_first` |
| 《企业破产法》第59条第3款、第61条第1款、第64条第1款（及补丁） | 一般决议双重门槛与债权额分子口径分裂 | `Voter`, `Art64AmountReading`, `art64Passes`, `art64PatchedPasses` | `art64_secured_voter_amount_divergence`, `art64_unsecured_only_ratio_le_one`, `art64_patched_ratio_le_one`, `art64_patched_agrees_when_no_secured`, `amountWhere_mono`, `amountWhere_congr` |
| 《企业破产法》第84条第2款 | 重整计划草案分组表决（出席人数过半 + 该组债权总额三分之二）与隐含出席门槛 | `art84GroupPasses` | `art84_fails_when_attendance_below_two_thirds`, `art84_unanimous_attendees_still_fail` |
| 《企业破产法》第82条第1款第2、3项、第84条第2款、第87条第2款第2项 | 职工债权与税款分别表决。未通过的组逐笔核验足额现金给付 | `PlanClaimClass`、`PlanClaim`、`PlanCreditor.toVoter`、`art87EmployeeTaxCondition` | `art87_employee_tax_none_iff`、`art87_employee_tax_pass_iff`、`art87_employee_tax_fail_iff`、`art87_employee_tax_no_claims`、`art87_employee_tax_one_fen`、`art87_employee_tax_no_offset`、`art87_employee_tax_one_vote_per_creditor` |
| 《企业破产法》第87条第2款第3项 | 普通债权清偿比例的清算底线，或普通债权组已通过 | `art84GroupPasses`, `liquidate`, `art87OrdinaryCondition` | `art87_none_iff`, `art87_dissenting_group_iff`, `art87_one_fen_boundary`, `art87_zero_liquidation_floor`, `art87_assenting_group` |
| 《企业破产法》第87条第2款第（一）（五）项 | 担保组表决或就特定财产逐笔足额并符合延期与担保权条件；跨顺位清偿 | `SecuredPlanRow`, `art87SecuredCondition`, `planPriorityOk`, `art87PriorityCondition` | `art87_secured_none_iff`, `art87_secured_dissent_value`, `art87_secured_assenting_group`, `art87_secured_one_fen_boundary`, `art87_priority_rejects_unfair`, `liquidate_respects_113_priority`, `art87_priority_accepts_liquidation`, `art87_priority_one_fen_boundary` |
| 《企业破产法》第113条第3款（及补丁） | 董事、监事和高级管理人员工资“按照平均工资计算”的字面替换与封顶补丁 | `execWageLiteralFen`, `execWagePriorityFen`, `execWageOrdinaryFen` | `art113_exec_wage_literal_exceeds_actual_debt`, `art113_exec_wage_concrete_supervisor`, `exec_wage_patched_le_actual`, `exec_wage_patched_split_conserved`, `exec_wage_patched_eq_literal_when_high`, `exec_wage_patched_monotone` |
| 《企业破产法》第31条、第32条（及政策备选） | 撤销权临界期以受理日为锚 | `withinAvoidanceWindow`, `withinAvoidanceWindowPatched` | `avoidance_window_antitone_in_acceptance`, `avoidance_lost_by_acceptance_delay`, `art31_window_concrete_acceptance_delay`, `avoidance_patched_independent_of_acceptance`, `avoidance_patched_covers_review_period` |

第87条第2款第2项的输入是两组完整名册及逐笔核定的债权类别、债权额和草案现金给付额（分）。同组同一债权人只占一个人数席位，各笔债权额合并计入该人的表决权重。空名册表示已核实该类无债权。重复的组内债权人编号、无债权记录的成员、错组或零额债权返回 `none`。第83条规定的其他社会保险费用不参与表决，模型拒绝将它们计入这两组。

未建模事项：第132条历史过渡规则、第82条第2款小额债权组与阶梯/延期/非现金清偿估值、第87条第2款第4项与第6项（出资人权益调整公平性、经营方案可行性）、各项中“公平补偿”“实质性损害”“公平对待”等需个案裁量的表述、第18条待履行合同的解除期限，以及一切需要人民法院个案裁量的事项。

---

## 六、劳动与人事争议司法解释增补（`CnLaw/Semantics/LaborDispute.lean`，第二阶段 v0.2 增量）

第一期试点之后新增 6 份劳动与人事争议司法解释及批复（共 96 条编号条文 + 1 份保留原分段的无条号批复），涵盖《劳动争议司法解释（一）》第 32 条第 1 款自 2025-09-01 废止的局部时效追溯与历史引用定位，以及《劳动争议司法解释（二）》第 18–20 条、事业单位全日制学历教育服务期批复（法释〔2026〕14 号）、《工伤保险行政案件规定》第 3 条的小范围规则模型（18 条公开定理）。完整语料来源、版本边界与核心规则说明见 [劳动与人事争议：司法解释增补](labor-judicial-interpretations.md)。

---

### 解释（二）第10条与《劳动合同法》第14条第2款第（三）项

解释（二）（法释〔2025〕12号，2025年9月1日起施行）已回应“哪些情形可以认定为连续订立二次”的问题。以下四项任一项须在同一劳动关系历史中具备全部事实条件。个案时际适用、期间计算、用工管理和诚信事实均须先核实。[最高法解释第10、21条](https://www.court.gov.cn/fabu/xiangqing/472691.html) · [仓内《劳动合同法》第14、97条](../corpus/labor_contract_law.md)

| 第10条 | 次数认定所需事实 | Lean 证明 |
|---|---|---|
| 第（一）项 | 双方协商延长，全部延长期间累计已满一年，延长期届满。模型接收累计时长核定后的整月数，恰满12个月即达标，不逐段舍去零月。 | `art10_negotiated_extension_iff` |
| 第（二）项 | 双方约定合同期满后自动续延，该续延期届满。此项没有一年门槛。 | `art10_automatic_extension` |
| 第（三）项 | 单位变换订约主体，劳动者非因本人原因仍在原工作场所、原工作岗位工作，原单位继续对其劳动管理，合同期限届满。 | `art10_changed_signatory_iff` |
| 第（四）项 | 已以其他违反诚信原则的规避行为再次订立劳动合同，该合同期限届满。规避行为由裁判者认定。 | `art10_other_recontracting_iff` |

`twoFixedTermsEstablished` 接收普通路径已证成的连续订立次数，以及本案可适用第10条时的事实记录。两类输入均限于本次续订所涉的连续用工链。对本法施行前已依法订立、2008年1月1日仍存续的合同，第97条第1款规定从施行后续订固定期限合同时开始计次。每份记录的届满状态只对该记录生效。普通次数达到二次，或至少一份记录独立满足整项条件，即满足次数门槛；多条不完整记录不能拼接或累加。`art10_two_terms_iff`、`art10_two_terms_false_iff` 覆盖成立及未证成两种结果，`art10_extension_boundary_examples` 核对11个月届满与12个月未届满并存的情形。

`mustSignOpenEndedWithArt10` 将次数接入第14条，区分劳动者提出续订、同意续订、提出固定期限与未提出亦未同意四种选择，并核验第39条及第40条第一、二项排除情形。`art10_joint_renewal_iff`、`art10_fixed_term_request_excluded`、`art10_consent_readings` 和 `art10_renewal_example` 对应款首例外及句末两种历史解读。`art10_ordinary_count_compatible` 证明在原入口可表达的事实范围内结果一致。输出仅针对本项，其他订立依据须分别审查。[劳动合同模型](../CnLaw/Semantics/LaborContract.lean) · [公理审计](../CnLaw/AxiomAudit.lean)

---

## 七、民法典配套及相关司法解释增补（`CnLaw/Semantics/CivilProcedureAndCompensation.lean`，第二阶段 v0.2 增量）

在继承编既有基础上新增 26 件民法典配套及相关民事司法解释与规定（以官方正式版本及修正重刊文本固定 SHA-256，纳入 `all_resolved_refs_sound` 全库跨条文引用验证与 `CnLaw/Semantics/CivilProcedureAndCompensation.lean` 边界核验模块，含 31 条公开定理），覆盖民法典时间效力与建工/道交/人身损害过渡边界、建工价款与动产价款超级优先权登记顺位、交通事故实际受偿上限与追偿及人身损害赔偿年限边界。完整 26 件语料清单、版本边界与规则说明见 [民法典配套及相关司法解释](civil-judicial-interpretations.md)。

《担保制度解释》（法释〔2020〕28号，2021-01-01 施行）第 57 条第 1、3 款在同一动产和同一在先浮动抵押权的限定场景下有如下映射。

| 条款 | 可执行规则 | 全称证明 |
|---|---|---|
| 第 1 款第 1–3 项 | `listedPriceClaimant` 区分出卖人抵押或保留所有权、价款融资抵押和融资租赁出租人。`art57FloatingPriority` 核对交易类型、担保合同目的、动产身份、在先浮动抵押及登记期限。 | `art57_listed_forms`、`art57_floating_priority_iff`、`art57_registration_boundary` |
| 第 3 款 | `art57ClaimOrder` 对两项在上述场景中均具备优先资格的请求比较登记顺序。任一缺少资格、登记先后不明或时间相同，模型均不给出严格先后。 | `art57_qualified_key_iff`、`art57_claim_order_iff`、`art57_no_strict_order_iff` |

调用方须核实交易事实与登记记录，按适用的期间规则认定交付后登记所处的期限日及截止时点。期限日与登记先后分别输入，同一日可以分出先后。本次核验限于第 1 款主张及其与第 3 款的衔接。

---

## 八、《劳动合同法》试用期工资底线增补（`CnLaw/Semantics/LaborContract.lean`，第二阶段 v0.2 增量）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《劳动合同法》第20条 + 《实施条例》第15条 | 试用期工资底线（第20条窄域/宽域解读与《实施条例》第15条对比、“或者”就低/就高分裂、无相同岗位 `Option Nat` 退化及精确向上取整到分补丁） | `ceilEightyPercentFen`, `ProbationWageRegime`, `probationWageFloorFen`, `probationWagePatchedFen` | `probation_wage_no_same_post`, `probation_wage_legacy_agrees_when_div5`, `probation_wage_impl_le_statute`, `probation_wage_hierarchy_downgrade`, `probation_wage_hierarchy_downgrade_max`, `probation_wage_min_le_max`, `probation_wage_or_ambiguity_impl`, `probation_wage_or_ambiguity_statute`, `probation_wage_or_ambiguity_concrete`, `probation_wage_patched_exact_bounds_and_minimal`, `probation_wage_patched_monotone` |

未建模事项：集体合同工资标准、本单位岗位可比性事实认定、用人单位注册地与合同履行地最低工资选择规则（《实施条例》第14条），以及方案 A 下同岗最低档 80% 高于转正约定工资时的后续薪资协商调整。

---

## 九、《中华人民共和国公司法》（2023 修订）骨架与语义映射（`CnLaw/Semantics/CompanyLaw.lean`，第二阶段 v0.2 增量）

[公司资本、股份回购和破产重整六项条件](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/commercial-rules.md)

### 1. 语料骨架与交叉引用验证

| 官方文本文件 | `lexifina/china-law` 对应路径 | Lean 4 骨架模块 | 条文数 | 款数 | 编号连续性定理 |
|---|---|---|---:|---:|---|
| [`corpus/company_law.md`](../corpus/company_law.md) | `法律/公司法` | `CnLaw.Generated.CompanyLaw` | 266 | 490 | `company_law_numbering_ok` |

- `all_resolved_refs_sound`（在既有 274 处基础上新增《公司法》84 处法内交叉引用及《生态环境侵权司法解释》第 14 条指向《公司法》第 21 条的 1 处跨法引用，全库累计 **359 处**唯一去重目标经证明全部真实存在且现行有效，另有 1 处已废止历史引用及 329 处《民法典》跨编外部引用）。

### 2. 语义建模与证明映射（共 68 条公司法语义定理 + 12 条多解释内核定理 + 2 条骨架定理）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《公司法》第214条第3款 | 法定公积金转增注册资本 25% 留存底线与任意有限轮次抗分拆 | `reserveConversionValid`, `reserveConversionRoundsValid` | `art214_conversion_equity_conserved`, `art214_max_conversion_bound`, `art214_splitting_cannot_exceed_single_round`, `art214_arbitrary_rounds_cannot_exceed_single_round`, `art214_arbitrary_rounds_equity_conserved` |
| 《公司法》第142条第3款、第213条 | 无面额股计入注册资本二分之一底线与资本公积金守恒 | `noParSplitValid`, `noParCapitalReserve` | `art142_no_par_conserved` |
| 《公司法》第236条第2款、第237条 | 非破产清算分配顺位守恒、全额先偿与资不抵债转破产分流 | `LiquidationClaims`, `LiquidationDist`, `art237MustApplyBankruptcy`, `liquidateCompany` | `art236_liquidation_conserved`, `art236_shareholders_paid_implies_all_creditors_full`, `art236_solvent_liquidation_full_payment`, `art237_insolvent_leaves_zero_for_shareholders` |
| 《公司法》第265条第（二）项（对照 2018 年第216条及补丁） | “控股股东”严格字面模型在 50% 处的漏空与单调补丁 | `isControllingLiteral`, `isControlling2018`, `isControllingPatched` | `art265_exact_half_excluded`, `art265_non_monotone_at_half`, `art265_2018_had_no_half_gap`, `art265_patched_monotone`, `art265_patched_exact_half_semantics`, `art265_patched_agrees_away_from_half` |
| 《公司法》第252条（及政策备选补丁） | 虚假出资/未按期出资法定罚款区间潜在倒挂（精确交叉相乘与按分上下取整） | `art252OrdinaryFineValid`, `art252SeriousFineValid`, `art252SeriousMinCeilFen`, `art252SeriousMaxFloorFen`, `art252SeriousFinePatchedValid` | `art252_discrete_bounds_iff`, `art252_disjoint_penalty_inversion`, `art252_ceiling_inversion`, `art252_concrete_inversion`, `art252_patched_no_inversion`, `art252_patched_nonempty`, `art252_patched_iff_original_above_4m` |
| 《公司法》第115条第1款、第159条第2款（排期模型观察，未计入缺陷表） | 临时股东会 15 日最短通知与 20 日名册冻结期排期窗口重叠及可兼容路径 | `MeetingKind`, `minNoticeDays`, `noticeValid`, `inRegisterFreezeLiteral`, `inRegisterFreezePatched` | `art159_egm_15day_overlaps_freeze_window`, `art159_egm_20day_notice_avoids_overlap`, `art159_concrete_scheduling_contrast`, `art159_patched_no_overlap_before_notice` |
| 《公司法》第52条第2款、第58、65、66条第3款（及最大余数法补缴规则、国市监注发〔2026〕5号多解释复核） | 失权股权减资表决权条件对照、良构性守卫与有效表决权分母（区分注册资本、施行日与章程例外）、反面与临界边界、跨解释非稳健证明及按分最大余数法补缴守恒 | `llcSpecialResolutionLiteral`, `llcSpecialResolutionPatched`, `ForfeitureVoteCase`, `ForfeitureVoteCase.consistent`, `forfeitureSamr2026Basis`, `art52_66_unadjustedHolds`, `art52_66_effectiveHolds`, `art52_66_effectiveCeilForm`, `forfeitureCandidates`, `backfillExactFen` | `art52_art66_reduction_deadlock_if_unadjusted`, `art52_art66_concrete_deadlock`, `art52_art66_patched_unanimous_passes`, `art52_art66_samr2026_active_boundaries`, `art52_art66_samr2026_not_applicable_before_effective_date`, `art52_art66_effective_equiv_ceil`, `art52_art66_effective_no_false_conflict`, `art52_art66_effective_unanimous_passes`, `art52_art66_effective_zero_remaining_false`, `art52_art66_effective_exceeds_remaining_false`, `art52_art66_effective_below_two_thirds_false`, `art52_art66_effective_threshold_boundary`, `art52_art66_charter_override_controls`, `art52_art66_voting_rights_independent_of_capital`, `art52_art66_branches_disagree_above_one_third`, `art52_art66_deadlock_not_robust`, `art52_backfill_empty_others_impossible`, `art52_raw_ratio_shortfall`, `art52_renormalized_rational_conserved`, `art52_floor_sum_le_forfeited`, `art52_exact_fen_conserved`, `art52_exact_fen_pointwise_bracket`, `art52_exact_fen_zero_weight_pays_zero`, `art52_backfill_concrete` |
| 通用多解释语义内核（`CnLaw/Kernel/Interpretation.lean`） | 多解释候选、法源与生效区间、等价写法零误报冲突、按域隔离的跨解释稳健性（`RobustPropertyOn`）与状态/适用域隔离 | `Method`, `AuthorityKind`, `AuthorityBasis`, `CandidateStatus`, `Candidate`, `Candidate.appliesTo`, `EquivalentOn`, `DisagreeOn`, `RobustPropertyOn` | `not_disagree_of_equivalent`, `disagree_symmetric`, `disjoint_domains_no_disagreement`, `unverified_not_in_current`, `superseded_not_in_current`, `counterfactual_not_in_current`, `robustOn_not_vacuous_nil`, `single_branch_failure_refutes_robustOn`, `non_current_branch_isolated`, `out_of_scope_branch_isolated`, `authority_activeOn_before_start_false`, `authority_activeOn_after_end_false` |
| 《公司法》第15条第3款（联动《担保制度解释》第10条及补丁） | 特定全员回避场景（含 `.guaranteedControllerControlsAll`）内部决议空集与一人股份公司空白 | `art15GuaranteePasses`, `GuaranteeCompanyProfile`, `securityInterpArt10BarsProceduralDefense`, `art15GuaranteePatched` | `art15_empty_eligible_impossible`, `art15_security_interp_gap_for_one_person_jsc`, `art15_patched_unblocks_empty_set`, `art15_patched_agrees_when_eligible_pos` |
| 《公司法》第152条第1款 | 授权资本制“三年内 50%”普通股股本数量占比（静态累计 vs 假设动态滚雪球及全称超限拒否边界） | `authCapStaticValid`, `applyDynamicTranches` | `art152_dynamic_two_tranches_dilutes_below_half`, `art152_dynamic_tranches_some_eq`, `art152_dynamic_tranches_append`, `art152_dynamic_tranches_none_iff`, `art152_static_preserves_two_thirds_share_ratio` |
| 《公司法》第116条第2–3款、第103条、第104条 | 限定前提下股份公司股东会无最低出席门槛 vs 成立大会过半出席门槛 | `jscResolutionPasses`, `foundingMeetingPasses` | `art116_zero_quorum_single_share_passes`, `art103_founding_meeting_exceeds_quarter` |
| 《公司法》第116条第3款、第146条第1款 | 减资可能影响单一类别股权利时，两场会议分别以出席表决权计算三分之二门槛 | `MeetingVotes`, `art146CapitalReductionVote` | `art146_none_iff`, `art146_pass_iff`, `art146_fail_iff`, `art146_minimum_yes`, `art146_one_vote_boundary`, `art146_pooling_counterexample` |

第146条模型取同一议案的两份计票记录。调用者先确认恰有一个类别的权利可能受影响，并按本次议案适用的票权核定每场会议的可行使总数、出席数、赞成数。公司自持股份不计入，差异表决权按实际权数计。任一记录缺失、赞成数超过出席数或出席数超过可行使总数，返回 `none`。记录齐全且自洽时，零出席表决权或任一场不足三分之二返回 `some false`。模型仅判断这两项法定票数门槛，会议召集、通知和章程附加条件另行核实。

未建模事项：第 266 条第 2 款存量公司五年出资期限过渡安排（由国务院另行规定）、第 144–146 条类别股精细组合表决、上市证券监管细则以及一切需要公司登记机关或人民法院个案裁量的开放纹理条款（103 条）。

---

## 十、《中华人民共和国刑法》（第一编 总则）骨架与第 69 条映射（`CnLaw/Semantics/CriminalLaw.lean`，第二阶段 v0.2 增量）

### 1. 语料骨架与增设条号定位

| 官方文本文件 | `lexifina/china-law` 对应路径 | Lean 4 骨架模块 | 条号数 | 款数 | 编号连续性定理 |
|---|---|---|---:|---:|---|
| [`corpus/criminal_law_general.md`](../corpus/criminal_law_general.md)（[官方刊本](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)） | `法律/刑法` | `CnLaw.Generated.CriminalLawGeneral` | 103 | 169 | `criminal_law_general_numbering_ok` |

- 第一编（2023 年修正本）共含 103 个官方条号（第 1 至 101 条以及增设的第 17 条之一、第 37 条之一），增设条号存储于 `Sec`（`articleNo` + `articleSuffix`，节编号如 `criminal_law_general#art17_1`）并经 `Sec.articleId` 投影为内核 `ArticleId`（`base` + `suffix`）；`CnLaw.Generated.criminal_law_general_numbering_ok` 与 `criminal_law_general_increasing_ok` 核验条序，生成器另通过 `check_criminal_general_inventory` 逐项比对全部 103 个条号。
- `all_resolved_refs_sound`（在既有 359 处基础上新增《刑法》总则 16 处体内交叉引用，截至该增量累计 **375 处**唯一去重目标经证明全部真实存在且现行有效；另有 1 处历史废止定位与 330 处外部引用——其中《民法典》329 处、《刑法》第 37 条之一第 2 款指向分则第 313 条 1 处）。引用统计仅涵盖提取器识别的写法，例如第 12 条的章、节引用和第 17 条的“前三款”尚未展开。

### 2. 语义建模与证明映射（共 21 条公开语义定理 + 2 条骨架定理）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《刑法》第69条第1款（结合第45条、第99条） | 同次判决数项普通有期徒刑的执行刑期闭区间（35 年分档上限与软件实现回归反例） | `SentenceRange`, `art69CapMonths`, `art69FixedTermRange` | `art69_supported_iff`, `art69_range_spec`, `art69_range_nonempty`, `art69_range_perm`, `art69_35_year_boundary`, `art69_pairwise_cap_loses_total` |
| 《刑法》第87条、第89条 | 追诉期限按法定最高刑分档、起算点（犯罪日 / 行为终了日）与“期限以内又犯罪”的重新起算（含最高检核准外部输入与制度性阶梯） | `StatutoryMax`, `art87LimitYears`, `CalendarSpan`, `art87AllowsProsecution`, `art89StartDate`, `art89InterruptionAnchor`, `art89Deadline`, `crimeChain` | `art87_limit_none_iff`, `art87_limit_boundaries`, `art87_allows_none_iff`, `art87_within_limit_allows`, `art87_expired_fixed_term_rejected`, `art87_expired_life_death_depends_spp`, `art89_start_none_iff`, `art89_start_spec`, `art89_anchor_ge_start`, `art89_anchor_perm`, `art89_reset_at_deadline_inclusive`, `art89_no_reset_one_day_later`, `art89_anchor_chain`, `art89_deadline_chain`, `art89_deadline_unbounded` |

第 12、17、17 条之一及第 88 条的适用见 [CriminalApplicability.lean](../CnLaw/Semantics/CriminalApplicability.lean)。采用修正案（十二）后的总则文本，刑事责任年龄输入为行为时依法认定的周岁。第 17 条采用自 2021 年 3 月 1 日施行的文本。逐档证明覆盖 12、14、16、18 周岁边界，包括最低年龄档的行为、结果、情节和最高检核准四项条件，未成年人的从宽、监护人管教和依法必要时的专门矫治教育，以及第 17 条之一对已满 75 周岁故意与过失犯罪不同的从宽强度。[刑法全文](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)

`assessLimitation` 以第 89 条核定的起算日和后罪日期为输入，按控告当日与评估当日分别计算期限。第 88 条两款分别检验依法立案侦查或法院受理后经认定的逃避行为、被害人期限内控告且法定机关应立案而不立案。第 1 款机关包括国家安全机关，第 2 款列举法院、检察院、公安机关。受理的合法性、持续逃避的事实和按日历核定的期限跨度由外部确认。跨日事件按日期排序，同日才比较日内先后。第 87 条现有分档接受有期徒刑、无期徒刑或死刑的法定最高刑。

第 12 条的施行日为 1997 年 10 月 1 日。行为发生在中华人民共和国成立以后、该日以前时，`temporalRule` 核验旧法不入罪、新法出罪、追诉时效及新旧法轻重；施行前已依当时法律生效的判决继续有效。比较具体行为适用的法定刑幅度，先比最高刑，相同再比最低刑。对法释〔1997〕5 号第一条指定的过渡案件，`extraordinaryGround` 依 1979 年刑法第 77 条分别记录有权机关的强制措施和在后的逃避行为。只有措施且没有逃避的案件不触发该条。依法成立的及时控告单独就能满足现行第 88 条第 2 款的情形，在旧法下得出不同结果。[法释〔1997〕12 号](https://lawdb.cncourt.org/show.php?fid=29455) · [法释〔1997〕5 号](https://jiwei.yantai.gov.cn/art/2015/11/28/art_5737_151619.html) · [1979 年刑法第 77 条](https://www.spp.gov.cn/spp/zdgz/201507/t20150709_101031.shtml)

第 69 条的异种组合见 [CriminalPenaltyCombination.lean](../CnLaw/Semantics/CriminalPenaltyCombination.lean)。同次判决的单罪宣告刑经校验后，死刑、无期徒刑依次吸收较轻主刑；同种拘役或管制的上限为 12 或 36 个月，有期徒刑沿用 35 年分档。数罪分处有期徒刑和拘役时执行有期徒刑，两者中任一与管制并存均先执行羁束刑再执行管制。同种附加刑归组执行，异种分别执行，每项裁判保留原记录供核对。模型给出执行区间与顺序，法院选择区间内刑期，财产刑的实际金额或标的按具体裁判与执行规则确定。[刑法第 33–35、38、42、45、69 条](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) · [吸收原则的裁判实例](https://www.ccdi.gov.cn/toutiaon/201911/t20191127_96370.html)

## 民法典专题：债款催收与撤销权期限

设同一人有两项独立权利。2021 年 3 月 11 日，其已经知道一项到期债权受到损害及谁是义务人，同时也在另一笔当日订立的交易中知道受欺诈。2022 年 3 月 10 日，他就第一笔债权向债务人依法催收，另笔交易一直未向法院或仲裁机构申请撤销，也未放弃撤销权。

| 2024 年 3 月 12 日首次提出请求 | 法条及结论 |
|---|---|
| 普通债权 | 第 188、195 条。原三年期间的最后一日为 2024 年 3 月 11 日。及时催收后，自催收时重新计算，最后一日为 2025 年 3 月 10 日。 |
| 受欺诈交易的撤销请求 | 第 148、152、199 条。知道撤销事由后的一年于 2022 年 3 月 11 日届满，当天向有权机构请求仍然及时。单独催收债权不构成撤销请求。存续期间经过后撤销权消灭。 |

普通诉讼时效届满后，义务人可提出抗辩，法院不得主动适用；届满后同意履行不得再以时效届满抗辩，已自愿履行不得据此请求返还（第 192、193 条）。本例适用三年普通时效，无中止及特殊延长。模型同时检验第 152 条的九十日、胁迫终止后一年、知道事由后放弃及自行为发生起五年的上限，总则编司法解释第 35 条明确，三年普通时效可以中止、中断，二十年期间不适用中止、中断，因而即使催收有效也要核对二十年上限。公历期间按第 200–204 条核定最后一日。[2021 年 1 月 1 日施行的民法典](https://www.court.gov.cn/zixun/xiangqing/233181.html) · [总则编司法解释第 35 条，2022 年 3 月 1 日施行](../corpus/civil_code_general_interp.md) · [模型与逐日边界证明](../CnLaw/Semantics/CivilTimeLimits.lean)

## 十一、《民法典》合同编骨架与定金语义映射（第二阶段 v0.2 增量）

### 1. 语料骨架

[`corpus/civil_code_contracts.md`](../corpus/civil_code_contracts.md) 对应 `lexifina/china-law` 的 `法律/民法典` 与骨架模块 `CnLaw.Generated.CivilCodeContracts`，收录第463—988条共526条、727款、101项。条号连续性由 `civil_code_contracts_numbering_ok` 证明。跨编条号按其所属编分流。总则编入库后，指向总则的条号也可在库内逐一核验。全部 526 个条号与 727 款均进入内核骨架。

### 2. 语义与证明（`CnLaw/Semantics/ContractDeposit.lean`）

金额输入单位为分；`FifthFen` 返回值单位为五分之一分。后缀用于保留20%上限的精确值，不规定不足一分的结算方式。

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《民法典》第586条第1、2款 | 实交额与20%上限；超额部分不具定金效力 | `effectiveDepositFifthFen`, `excessFifthFen` | `deposit_split_conserved`, `effective_deposit_bounds`, `effective_deposit_below_cap`, `effective_deposit_saturated`, `effective_deposit_monotone`, `effective_deposit_zero_delivery` |
| 《民法典》第586条第2款 | 实交额高于约定、上限前后各一分及不足一分的精确边界 | `effectiveDepositFifthFen`, `excessFifthFen` | `actual_delivery_changes_agreed_amount`, `deposit_cap_one_cent_boundaries`, `deposit_fractional_cent_preserved` |
| 《民法典》第587条 | 收受方违约时有效定金的双倍返还：本金加同额罚则 | `receiverDefaultReturnFifthFen` | `receiver_return_principal_split`, `excess_not_doubled` |
| 《民法典》第588条第2款 | 定金不足以弥补损失时仅补差额；净救济不含本金 | `depositNetReliefFifthFen` | `deposit_net_relief_eq_max`, `deposit_net_relief_when_loss_covered`, `deposit_net_relief_when_loss_exceeds` |
| 《民法典》第588条第1款（违约金可支持数额依第585条外部确定） | 违约金与定金救济择一，比较时分离本金 | `RemedyChoice`, `chosenNetReliefFifthFen` | `remedy_choice_no_stacking`, `liquidated_damages_choice`, `relief_comparison_excludes_principal` |

**适用边界**：[《民法典》正式文本](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)第 588 条第 1 款的选择以双方同时约定违约金与定金、一方违约后对方作出选择为前提；第 2 款的差额赔偿须由对方请求，损失金额由外部审查确定。以上17条定理是算术与选择结构证明，前提为有效主合同、普通违约定金性质及整体适用罚则已依法确认。未建模特殊定金、一般部分履行、双方均有根本违约、不可抗力、损失认定、违约金调整及超额款的返还依据。[最高人民法院合同编通则解释第67—68条](https://www.court.gov.cn/zixun/xiangqing/419382.html)仅作为法律适用边界参照。本专题不注册新的 `SEMANTIC_FAULTS`。

## 十二、《民法典》第560—561条清偿抵充映射（第二阶段 v0.2 增量）

本专题复用 [`corpus/civil_code_contracts.md`](../corpus/civil_code_contracts.md)，不增加语料或缺陷记录。普通自愿还款的法律适用、约定与指定的效力，以及合法债务余额由外部确定。第560条的两债模型与第561条的单债模型独立，不宣称存在已经验证的全场景组合算法。

### 1. 单笔债务的费用、利息、本金（`CnLaw/Semantics/ContractPayment.lean`）

`DebtAmounts` 各字段及 `allocate`、`remaining`、`unappliedFen` 的输入输出均以整数分计。法定入口 `statutoryAllocation` 要求给付为正且不足额，且已确认普通还款、各项均为依法应付余额、当事人没有另行约定。这两个全称定理刻画接受与拒绝条件：`statutoryAllocation_iff`、`statutoryAllocation_none_iff`。未抵充付款的返还或其他用途另行判断。

| 法定条款项 | 规范主题与边界 | Lean 4 建模符号 | 证明定理 |
|---|---|---|---|
| 第561条第（一）至（三）项 | 抵充总额、各项上界及付款/债务守恒 | `DebtAmounts.totalFen`, `allocate`, `remaining`, `unappliedFen` | `allocation_total`, `allocation_bounds`, `component_conservation`, `payment_conservation`, `remaining_total` |
| 第561条第（一）至（三）项 | 前项未足额时后项不得先抵充；本金开始减少的条件 | `allocate` | `fees_before_interest_and_principal`, `interest_before_principal`, `principal_payment_iff` |
| 第561条的固定余额算术性质 | 付款增加不降低抵充额、不增加剩余债务 | `allocate`, `remaining` | `allocation_monotone`, `remaining_antitone` |
| 第561条的静态多次付款性质 | 两次之间没有新增本息、费用或余额调整时，分次和合并结果一致 | `allocate`, `remaining`, `unappliedFen` | `remaining_after_split_payment`, `allocation_after_split_payment`, `unapplied_after_split_payment` |
| 第561条的计算边界 | 零付款、全额付款、1000元还款本金减700元、各顺位前后一分及多付一分 | `allocate`, `remaining`, `unappliedFen` | `zero_payment`, `full_payment`, `payment_example`, `priority_one_cent_boundaries`, `payoff_one_cent_boundary` |


### 2. 两笔同种债务的选择与精确比例（`CnLaw/Semantics/ContractDebtAllocation.lean`）

`PriorityKey` 是已确认的相对顺位：较小的 `securityOrder` 表示更缺乏担保，较小的 `burdenOrder` 表示负担更重，较小的 `dueOrder` 表示到期更早，不能用任意编号替代同顺位。法定分支仅覆盖两债均到期；合法指定还须不超过被指定债务余额。两笔余额均须为正，任一笔余额为零则交回判断。面向正数且不足额给付的法定入口为 `allocationFor`，由 `allocationFor_supported_iff` 刻画全部接受条件；不符合前提时返回 `none`（待判断），包括指定超额时的整次请求。底层 `allocate` 只核验已经选定顺序后的算术。

金额输出为 `firstNum / denominator`、`secondNum / denominator` 分，另以 `unappliedFen` 记录底层记账运算中多于两债总额的付款。足额及超额给付不触发第560条的法定顺位。分母已证明恒正，零债务余额退化为分母1；不做浮点计算或分以下舍入。

| 法定条款项 | 规范主题与边界 | Lean 4 建模符号 | 证明定理 |
|---|---|---|---|
| 第560条第1款 | 其他约定、未确认适用事实或顺位交回判断；合法指定优先；指定超额不自动跨债 | `Instruction`, `route`, `allocationFor` | `agreement_requires_review`, `unconfirmed_case_requires_review`, `unconfirmed_statutory_order_requires_review`, `designation_overrides_statutory_order`, `designation_excess_requires_review` |
| 第560条第2款 | 已到期两债依担保、负担、到期先后比较；相等时比例分配 | `PriorityKey`, `statutoryOrder`, `route` | `less_security_first`, `heavier_burden_first`, `earlier_due_first`, `equal_priority_is_proportional`, `confirmed_statutory_route` |
| 第560条的金额性质 | 正分母、零余额、两债冲减和付款总额守恒、不超过各债余额 | `ExactAllocation`, `allocate` | `allocation_denominator_positive`, `zero_balances_leave_payment_unapplied`, `allocation_conserved`, `payment_accounted_for`, `allocation_no_overpayment` |
| 第560条第2款的固定顺位性质 | 优先债未清完后债不得获偿；增加付款不降低各笔精确冲减额 | `allocate` | `first_priority_not_bypassed`, `second_priority_not_bypassed`, `allocation_monotone_payment` |
| 第560条第2款的同顺位比例 | 保持债务比例；交换债务位置仅交换输出 | `allocate` | `proportional_swap`, `proportional_ratio` |
| 第560条的边界算例 | 6000/4000元付3000元；1分按1:2；比较层级、合法指定与待判断 | `statutoryOrder`, `allocate`, `allocationFor` | `proportional_ordinary_example`, `fractional_fen_preserved`, `priority_dimension_examples`, `designation_and_review_examples` |

以上两模块共45条新增公开定理，均登记于 `CnLaw/AxiomAudit.lean`。分次付款性质只涉及第561条的静态单债余额，未延伸为第560条在顺位变化时的结果不变性。[合同编通则解释第56条](https://www.court.gov.cn/zixun/xiangqing/419382.html)仅作适用边界来源；未自动建模抵销、未到期债务的完整排序或强制执行规则，也不新增 `SEMANTIC_FAULTS`。

## 《民法典》物权编骨架与第278条表决门槛

### 1. 语料与现行法依据

[`corpus/civil_code_property.md`](../corpus/civil_code_property.md) 通过规定的获取脚本从 LawRefBook/Laws 镜像收录，保留第205—462条正文，共258条、333款、97项。对应 `法律/民法典`、`CnLaw.Generated.CivilCodeProperty`；`civil_code_property_numbering_ok` 与 `civil_code_property_increasing_ok` 核验条号连续及严格递增。物权编81条开放纹理仅作标记。

依据[官方《民法典》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)及已收录的[建筑物区分所有权司法解释第7—9条](../corpus/condominium_ownership_interp.md)，第7条说明第278条第1款第（九）项的其他重大事项。第8、9条分别对应面积、人数输入：面积可按登记簿记载计算，未登记时暂按实测，未实测时暂按合同面积；建设单位未售或已售未交付部分、同一买受人拥有多个专有部分等依法合并计数。事项分类及这些事实由外部确认。

### 2. 数量模型与21条语义定理（`CnLaw/Semantics/OwnersVoting.lean`）

`Measure` 保存总量、有效参与量、同意量；`Ballot` 同时保存面积与人数。面积三项分别是全体、参与、同意业主的专有部分面积之和，采用同一个精确整数单位，不另加共有部分面积。两个维度的数字有效性要求总量正且同意量≤参与量≤总量；这些检查不代替外部确认两个维度来自同一群业主及其有效表决。`numericalResult` 对无效数字输入返回 `none`；`some true` / `some false` 仅表示数量门槛满足 / 不满足。参与比例用 `2 × 总量 ≤ 3 × 参与量`，普通同意用 `参与量 < 2 × 同意量`，较高同意用 `3 × 参与量 ≤ 4 × 同意量`，不以整数除法或浮点舍入改变边界。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第278条第1款第（六）至（八）项采用较高同意门槛，其余普通 | `Matter`, `Matter.consentKind` | `enhanced_matters_iff` |
| 第278条第2款两层双指标及数字输入有效性 | `numericalResult`, `MeetsThresholds` | `numerical_result_true_iff`, `numerical_result_false_iff`, `numerical_result_none_iff`, `invalid_input_returns_none`, `invalid_input_examples`, `acceptance_requires_both_quorums` |
| 总量正且参与达标时，参与分母必为正 | `Measure.Valid`, `Measure.HasQuorum` | `quorum_requires_positive_participation` |
| 第2款三分之二、四分之三含等号，过半不含等号 | `HasQuorum`, `OrdinaryConsent`, `EnhancedConsent` | `quorum_includes_two_thirds`, `ordinary_excludes_one_half`, `enhanced_includes_three_quarters`, `consent_boundary_examples`, `participation_boundary_examples` |
| 较高门槛蕴含普通门槛；固定参与者增加同意不会丧失达标 | `MeetsThresholds` | `enhanced_consent_implies_ordinary`, `enhanced_thresholds_imply_ordinary`, `approvals_monotone` |
| 第1款第（五）、（六）项：120名等面积业主、80参与、45同意时，使用与筹集资金数量结论不同 | `uniformBallot`, `numericalResult` | `use_and_raise_funds_differ` |
| 以全体替代参与者作为同意分母的实现错误 | `MeetsThresholds` | `total_denominator_rejects_eligible_votes` |
| 遗漏任一面积或人数条件的实现错误 | `numericalResult` | `owners_only_check_is_insufficient`, `area_only_check_is_insufficient` |
| 同意不变、参与者增加可能降低同意比例；属于制度效果 | `uniformBallot`, `numericalResult` | `increased_participation_can_change_result` |

**法律边界：**业主资格、去重、面积来源、表决范围、代理和票效力、有效参与（不等于通知送达）、事项分类、程序、地方规定与少数业主权利均由外部法律适用和事实认定确认。未确认时，不能调用算术模型推断决议效力。第279条有利害关系业主一致同意、第281条第2款紧急维修程序不在本模型范围内；第280条第2款撤销权仍须独立审查。[最高法2026年12月4日第二批涉物业纠纷典型案例五](https://www.court.gov.cn/zixun/xiangqing/519391.html)说明多数决定仍可能侵害少数业主权益，不是修改比例的新司法解释。本次核对未发现改变上述比例的已公布修订；未主张不存在未来修订。本专题核验现行规则实现，不新增 `SEMANTIC_FAULTS` 或修法草案，既有缺陷表保持不变。

## 专项附加扣除年度申报边界校正

| 法定条款 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| [国家税务总局公告2022年第7号](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5196775/content.html) 第三条第（一）、（七）项；[2023年第14号公告](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5213592/content.html) 第一、八条 | `ChildDeduction`, `ChildDeduction.annualFen` | `child_deduction_exact`, `child_deduction_annual_bound`, `child_deduction_partial_year_example` |
| 2023年第14号公告第二、八条 | `elderlyMonthlyCapFen`, `SpecialAdditionalDeductions.valid` | `shared_elderly_valid_cap`, `only_child_elderly_valid_fixed`, `shared_elderly_boundary_example` |

模型仅计算2023年起的个人年度申报金额，调用方仍须核定实际符合条件的月份、身份与家庭分摊（包括同一子女不重复申报、父母分配比例、共同赡养人合计额度），以及其他项目的跨年累计期限。本次修正不改变官方语料骨架，不新增立法缺陷。

---

## 《民间借贷司法解释》（2020 第二次修正）第 25–27、29 条映射（`CnLaw/Semantics/PrivateLending.lean`，第二阶段 v0.2 增量）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理（区分反空洞锚与规格刻画） |
|---|---|---|---|
| 《民间借贷司法解释》第25条第1款 | 借期内 4 倍一年期 LPR 利率保护上限（万分率 bps 精确建模） | `bpsScale`, `lprCapBps`, `art25ProtectedRateBps` | 规格刻画：`art25_protected_le_bounds`, `art25_protected_eq_agreed_iff` |
| 《民间借贷司法解释》第26条 | 预先扣除利息（“砍头息”）实付本金还原（`Option Nat` 防御边界）与卡线 4 倍 LPR 精确交叉相乘超限 | `art26ActualPrincipalFen` | **反空洞锚**：`art26_pre_deduction_exceeds_four_lpr_cap`, `art26_art29_concrete_anchor`；规格刻画：`art26_actual_principal_some_iff`, `art26_actual_principal_none_of_ge` |
| 《民间借贷司法解释》第27条第1款、第2款 | 等长周期复利滚算与最初本金全程 4 倍 LPR 单利总封顶双约束（同分母精确分子与 `periods ≥ 2` 归纳） | `compoundAmountNum`, `simpleCapAmountNum`, `art27SupportedAmountNum` | **反空洞锚**：`art27_compound_strictly_exceeds_simple_cap`, `art27_two_period_concrete_100k`；规格刻画：`art27_single_period_no_gap`, `art27_supported_le_simple_cap` |
| 《民间借贷司法解释》第29条 | 逾期利率、违约金与其他费用（`Option Nat` 可选约定项）并存的 4 倍 LPR 总封顶 | `art29ProtectedTotalBps` | **反空洞锚**：`art26_art29_concrete_anchor`；规格刻画：`art29_none_components`, `art29_total_capped_at_four_lpr`, `art29_monotone` |

显式假设与未建模事项：第 27 条模型显式假设各复利结算期长度相等且每期适用同一期利率；第 29 条假设违约金与其他费用已折算为同年度基点。未建模事项包括 2020年8月20日之后新受理、且合同成立于该日之前的一审民间借贷案件的分段计息（第31条第2款）、借期内利息未约定或约定不明（第24条）、逾期利率未约定或约定不明（第28条第2款）、第30条提前还款例外、多期部分清偿冲抵顺序，以及职业放贷人或合同效力认定等个案事实裁量。

## 专题增量：《刑法》第 70、71 条漏罪先并后减与新罪先减后并（`CnLaw/Semantics/CriminalSentenceMerge.lean`）

依据已收录的[《中华人民共和国刑法》（第一编 总则）](../corpus/criminal_law_general.md)第六十九条第一款、第七十条、第七十一条，在 `priorMonths ∈ [6, 240]`、`additionalMonths ∈ [6, 180]` 且 `served < priorMonths` 的整月范围内建立 `art70OmittedCrimeMerge` 与 `art71NewCrimeMerge`（已执行刑期参数采用 `Option Nat`，越界一律返回 `none`），共 11 条公开定理。下表均以原判既定执行刑为输入，按发现漏罪或实施新罪之时与刑期核算时相同的已服月数计算。若按原判各罪的宣告刑重新分档，还需输入这些刑期。

| 类别 / 法条依据 | 建模符号 | 证明定理 |
|---|---|---|
| **锚定理**：第 70 vs 71 条实际总服刑下限支配与严格高于条件 | `art70OmittedCrimeMerge`, `art71NewCrimeMerge` | `art71_total_lower_ge_art70` |
| **锚定理**：非 35 年跨档回落（或已服满 5 年）时总服刑上限支配 | `art70OmittedCrimeMerge`, `art71NewCrimeMerge`, `art69CapMonths` | `art71_total_upper_ge_art70_when_no_threshold_drop` |
| **锚定理**：`420 ≤ p + q`、`p - s + q < 420`、`0 < s < 60` 时本模型第 71 条总上限严格低于第 70 条 | `art70OmittedCrimeMerge`, `art71NewCrimeMerge`, `art69CapMonths` | `art71_total_upper_strictly_below_art70_inversion` |
| **锚定理（`decide` 零公理）**：15 年已服 10 年加 15 年（剩余最高 20 年、累计最高 30 年）、20 年已服 1 年加 15 年（上界倒挂 48 月）、5 年持平与 `none` 边界 | `art70OmittedCrimeMerge`, `art71NewCrimeMerge` | `art70_vs_art71_concrete_exceeds_cap`, `art70_vs_art71_concrete_35y_inversion`, `art70_vs_art71_concrete_boundary_and_none` |
| **规格刻画**：单时点输入超界 `none`、未开始执行（`servedMonths = none`）一致、区间非空与分档上限 | `art70OmittedCrimeMerge`, `art71NewCrimeMerge`, `effectiveServedMonths` | `art70_none_when_served_ge_prior`, `art71_none_when_served_ge_prior`, `art70_art71_agree_when_unserved`, `art70_outcome_well_formed`, `art71_outcome_well_formed` |

### 主法条与配套解释复核记录

本轮[逐件交叉核销清单](interpretation-crosscheck.md)覆盖 6 件劳动与人事争议文本、26 件民事解释及 22 项登记发现。下表提供其中四项通往语义模型的入口。

| 发现与主法条 | 配套解释回应了什么 | 核验进度与剩余问题 |
|---|---|---|
| `54190c21107c` 劳动合同法第14条第2款第（三）项 | [劳动争议解释（二）第10条](../corpus/labor_dispute_interp2.md)规定四种认定“连续订立二次”的情形。 | 次数条件已与续订条件联验。劳动者意愿及法定排除情形仍须分别核定。[模型与证明 #33](https://github.com/lean-cn-law/lean-cn-law/pull/33) |
| `7656e5a94321` 公司法第15条第3款 | [担保制度解释第10条](../corpus/civil_code_security_interp.md)明确一人有限责任公司为股东担保时，公司以违反决议程序为由否认担保责任的抗辩不能成立。 | [现有模型](../CnLaw/Semantics/CompanyLaw.lean)区分该对外责任规则与内部回避表决；一人股份公司的适用仍需核对。 |
| `5a5903d5a125` 企业破产法第113条第3款 | [破产法规定（二）第24条第3款](../corpus/bankruptcy_interp2.md)处理返还第1款第（二）项非正常收入形成的债权，其中高于职工平均工资的部分可作为普通破产债权清偿。 | 该情形应从“超额部分去向未规定”的表述中剔除。已入库现行解释与[未结案件过渡规定第15条](../corpus/bankruptcy_pending_cases.md)。`art24_returned_wages_iff`、`art24_other_bases` 和 `art15_scope_iff` 联核主法的平均工资基准与过渡案件范围。[复核 #27](https://github.com/lean-cn-law/lean-cn-law/issues/27) |
| `58844d14a402` 企业破产法第31、32条 | [破产法规定（二）第10条](../corpus/bankruptcy_interp2.md)对行政清理、强制清算转入破产程序另定撤销期间起算点。 | `art10_anchors` 分别核验普通申请、行政清理和强制清算的参照日；`art10_window_iff` 联核参照日前行为的回溯窗口。 |

---

## 受益所有人信息管理办法

中国人民银行、国家市场监督管理总局令〔2024〕第3号，落款2024年4月29日，自2024年11月1日起施行，层级为部门规章。[入库正文](../corpus/beneficial_ownership_measures.md)取自[国务院公报](https://www.gov.cn/gongbao/2024/issue_11386/202406/content_6955755.html)，与[司法部所载文本](https://www.moj.gov.cn/pub/sfbgw/flfggz/flfggzbmgz/202412/t20241224_511771.html)交叉核对。统一排版空白后固定正文指纹。未核实的第三方语料路径留空。

编号与顺序证明覆盖第1至17条。全库引用核验覆盖本办法的4组引用，即第6条第2款指向同条第1款、第8条第1款指向第6条、第10条指向第3条、第11条第2款指向第6条第1款。同一款内多次引用同一目标只计一次。第3条的实质要件见下节。

### 第3条 · 承诺免报

[第3条原文](../corpus/beneficial_ownership_measures.md)要求资本不超过 1,000 万元人民币（或等值外币），股东、合伙人全部为自然人，并满足两项要求：股东、合伙人以外的自然人没有实际控制或获益；也没有人通过股权、合伙权益以外的方式控制或获益。只有作出承诺且所有条件均满足，主体才能依本条免报。

[Lean 模型](../CnLaw/Semantics/BeneficialOwnership.lean)接收已核定的人民币分值及上述事实。`exemption_iff` 证明每一条件均为必要条件、合在一起构成充分条件。`capital_threshold` 和 `one_fen_boundary` 验证其他条件相同时，资本恰为 1,000 万元可免报，高出一分即不满足本条。未确认本主体适用第3条时，`exemption_none_iff` 证明结果为 `none`。第二条的主体归类、第八条的外国公司分支机构规则、第十条的变更备案期限另行判断。

## 《民法典》第414条第1款两笔抵押权清偿顺位

### 1. 适用范围与22条语义定理（`CnLaw/Semantics/MortgagePriority.lean`）

`MortgageRegistration` 区分已登记时间序号与未登记；`MortgageClaim` 保存整数分债权额及登记状态。公开入口 `distribute` 要求 `article414Applicable = true`、两笔债权均为正且登记信息能确定本条顺序。已登记时间序号必须保留实际先后；相同序号表示输入未区分先后，而非自动认定真实同刻或断定法律存在缺陷。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第414条第1款第（一）项：已登记按时间先后 | `registrationOrder` | `earlier_registration_first`, `later_registration_second` |
| 第（二）项：已登记先于未登记；第（三）项：均未登记按比例 | `registrationOrder` | `registered_before_unregistered`, `unregistered_pair_proportional` |
| 同刻不任意排序；登记组合是否可确定 | `HasDeterminateOrder`, `registrationOrder`, `distribute` | `same_registration_time_requires_review`, `registrationOrder_isSome_iff` |
| 适用前提、正债权、顺位路由与全部 `none` 分支 | `ValidClaims`, `distribute` | `distribute_eq_some_of_supported`, `distribute_none_iff` |
| 正分母、零价款、足额与超额价款、分配与总额守恒、不超额 | `ExactDistribution`, `allocate` | `allocation_denominator_positive`, `zero_proceeds_allocate`, `full_claims_when_proceeds_cover_total`, `allocation_conserved`, `proceeds_accounted_for`, `allocation_no_overpayment` |
| 固定顺位的优先性与价款单调性 | `allocate` | `first_priority_not_bypassed`, `second_priority_not_bypassed`, `allocation_monotone_proceeds` |
| 未登记比例的对称性与交叉相乘 | `allocate` | `proportional_swap`, `proportional_ratio` |
| 登记先后、未登记比例及分以下边界算例 | `distribute` | `earlier_registered_distribution_example`, `unregistered_distribution_example`, `fractional_fen_preserved` |

输出 `firstNum / denominator`、`secondNum / denominator` 以分计，共同分母恒正；`surplusFen` 记录超过两债总额的价款，不计入两债受偿。底层算术允许零债权防御性输入，但公开法条入口拒绝零债权。22条公开定理均登记于 `CnLaw/AxiomAudit.lean`。

**法律边界：**模型仅覆盖第414条第1款的两笔抵押权，外部须确认权利与债权效力、同一财产、拍卖或变卖价款、登记状态及实际时间先后。第414条第2款参照适用、任意数量担保权利、第415—416条、留置权、建设工程价款优先权、最高额抵押、债权转让、执行分配及超额价款后续归属均不自动纳入。本专题不新增 `SEMANTIC_FAULTS` 或修法草案。

---

## 《民法典》担保物权跨类竞合与超级优先权顺位（`CnLaw/Semantics/SecurityPriority.lean`）

本节比较同一动产上已核定有效的担保物权；留置权须在先前抵押或质押之后成立。第 57 条第 1 款的事实核验入口 `compareWithPriorFloatingMortgage` 复用 `art57FloatingPriority`，核对权利人身份、交易、担保债权、标的物及经核定的交付后法定期间。下列第 10/11 日例假定届满日已核定且无需顺延。交付前登记或同日先后不明，以及两项质权之间的顺位，均返回待核定。


语料依据：`corpus/civil_code_property.md`（第 414、415、416、456 条）与 `corpus/civil_code_security_interp.md`（第 57 条）。本专题为现行规则正面实现核验（15 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 416 条但书、第 456 条：留置权绝对优先于包括 10 日价款超级优先权在内的所有非留置担保物权 | `SecurityRight.lien`, `pairwisePriority` | `lien_beats_all_non_lien_including_pmsi` |
| 第 416 条、《担保制度解释》第 57 条第 1、2 款：交付后 10 日内登记反转在先浮动抵押权与质权 | `isQualifyingPmsi`, `effectiveNonSuperRight`, `pairwisePriority` | `pmsi_within_10_days_reverses_prior_floating_mortgage`, `pmsi_within_10_days_beats_pledge` |
| 顺位判定全称反对称性（交换左右参数严格镜像翻转） | `pairwisePriority`, `flipOutcome` | `pairwise_priority_antisymmetric` |
| 严格顺位变价款分配守恒、不超额与先顺位足额优先 | `distributeStrictPriority` | `distribute_conserved_and_senior_first` |
| 第 10 日 vs 第 11 日 40 万元断崖算例与第 415/456/57 条全矩阵具体核验（具体数字 `rfl`） | `pairwisePriority`, `distributeStrictPriority` | `pmsi_day10_vs_day11_cliff_concrete`, `cross_type_priority_matrix_concrete` |
| `Option.none` 未登记分支、超 10 日退化分支与多个价款优先权按登记先后排序（解释第 57 条第 3 款） | `isQualifyingPmsi`, `pairwisePriority` | `pmsi_unregistered_loses_super_priority`, `unregistered_mortgages_pro_rata`, `pmsi_after_10_days_loses_to_prior_mortgage`, `multiple_pmsi_ordered_by_registration` |
| 后设留置权及两笔抵押的三方顺位，第十日与第十一日两种结果，交付当日登记先后待核 | `pairwisePriority` | `lien_price_floating_three_claims` |

**建模边界：**未建模多个留置权竞合、同日登记与交付的微观时分秒先后（返回 `undetermined`）、交付前预先登记、善意取得与担保合同效力审查。

---

## 《民法典》第1121条第2款 v0.2 精校映射（`CnLaw/Semantics/Succession.lean`，第二阶段 v0.2 增量）

> 本节仅补充 v0.2 精校内容；上方第一期中关于第 1121 条的映射与“死锁”表述作为归档保持不变。

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《民法典》第1121条第2款（v0.2 勘误） | 忠实枚举两句适用条件；“均无其他继承人”定位为文本枚举不完备而非互推死锁 | `resolveDeathOrderLiteral`, `resolveDeathOrderPatched` | `diesBeforeLiteral_ignores_counterparty`, `art1121_literal_none_iff`, `art1121_literal_covered_is_some`, `art1121_literal_never_mutual_predecease`, `art1121_literal_eq_patched_when_text_covers` |
| 《民法典》第1121条第2款（三人事故） | 两种“其他继承人”范围下的夫妻成对推定 | `OtherHeirScope`, `art1121SpousesExample` | `art1121_three_person_heir_scope_divergence` |

未建模事项：事故死亡时间的证据认定、继承关系的事实认定、债权人/受遗赠人利益与无人继承遗产归属的具体清算，以及法院对“其他继承人”范围的个案裁量。

---

## 《刑法》减刑与假释最低实际执行刑期及禁止假释边界（`CnLaw/Semantics/CriminalCommutationParole.lean`）

第 79 条是办理程序背景。本模块在第 81 条下只判断已经核实且仍在执行的有期或无期徒刑的时间与禁止条件。有期徒刑的 6 至 300 月涵盖普通及数罪并罚刑期的外部界限，具体判决、刑期折抵及正在执行的状态由调用方核定；已服月数达到或超过原判值返回未适用。两项限制减刑死缓转换情形只核验第 78 条执行底线；假释入口与禁止条件查询对这两类输入均返回未适用。


语料依据：`corpus/criminal_law_general.md`（第 78、79、81 条）。本专题为现行规则正面实现核验（12 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 78 条第 2 款第（一）项：二分之一底线整月向上取整精确等价 `2 * actual ≥ orig` | `ceilHalfMonths` | `ceilHalfMonths_exact_iff` |
| 第 78 条第 2 款：任意多轮连续减刑不击穿二分之一底线（列表归纳） | `applyOneCommutation`, `applyCommutationRounds` | `multi_round_commutation_never_breaches_half_floor` |
| 第 78 条第 2 款第（二）（三）项：无期 13 年（156 月）< 限制减刑死缓减为 25 年有期（240 月）< 减为无期（300 月） | `commutationFloorMonths` | `art78_heavy_sentence_floor_ladder` |
| 第 81 条第 1、2 款：累犯与 10 年以上暴力重罪绝对禁止假释凌驾于最高法特殊核准之上 | `isParoleAbsolutelyBarred`, `paroleStatutoryEligible` | `art81_hard_bar_overrides_spc_approval`, `art81_recidivist_always_barred`, `art81_spc_waives_time_when_not_barred` |
| 奇数月减刑（15→8 月）与暴力重罪 119 月 vs 120 月假释红线具体算例（`decide`） | `applyCommutationRounds`, `paroleStatutoryEligible` | `art78_odd_month_and_multi_round_concrete`, `art81_violent_10y_cliff_concrete` |
| `Option.none` 缺失已服刑期分支及管制/拘役非适用刑种返回 `none` | `paroleStatutoryEligible` | `parole_none_when_served_missing`, `parole_none_for_surveillance_and_detention` |

**建模边界：**悔改表现、立功/重大立功、再犯罪危险、社区影响等实质裁量要件由外部司法认定；未建模非限制减刑普通死缓衔接及假释考验期/撤销规则（第 83–86 条）。

---

## 违约金调整与定金救济（民法典第585–588条）

| 条文 | 前提与核验结果 | Lean 定理 |
|---|---|---|
| 第585条第2款、合同编通则解释第64条第3款 | 减额或增额须有请求，裁决金额由外部给出，并核对调整方向。单凭禁止调整的约定不能阻却调整。 | `art585_decrease_award_iff`、`art585_increase_award_iff`、`art585_no_request_preserves_agreed`、`art64_exclusion_alone_does_not_change_award` |
| 解释第65条 | 用整数交叉乘法精确检验约定额是否严格超过损失的130%。法院结合个案情形裁量，恶意违约请求减少的一般不予支持。裁决金额另行输入。 | `art65_high_reference_iff`、`art65_reference_floor`、`art588_art65_optimal_remedy_flip_concrete` |
| 第586–588条 | 定金有效、实交且罚则适用时，净救济扣除返还本金。超额可赔损失获得支持时，净额等于有效定金与该损失的较大值，精确至五分之一分。 | `art587_no_applicable_penalty`、`art588_deposit_topup_eq_max`、`art586_art588_deposit_cap_and_topup_concrete` |

[模型与证明](../CnLaw/Semantics/LiquidatedDamagesAdjustment.lean) · [民法典合同编](../corpus/civil_code_contracts.md) · [最高法合同编通则解释](../corpus/civil_code_contract_general_interp.md)

---

## 混合共同担保与保证期间

[民法典物权编第 392 条](../corpus/civil_code_property.md)、[合同编第 692–694 条](../corpus/civil_code_contracts.md)、[担保制度解释第 13、14、18 条](../corpus/civil_code_security_interp.md)对应同一 [Lean 模块](../CnLaw/Semantics/MixedJointGuarantee.lean) 的 21 个公开定理。

| 规则 | 模型与证明 |
|---|---|
| 已具备实现条件，顺序无约定或约定不明。债务人物保先行，第三人责任受上限约束。 | `art392Enforce`、`art392_conserved_and_debtor_collateral_first`、`art392_none_debtor_collateral_conserved` |
| 两名第三人约定相互追偿并按实付额分担时，按约定份额处理。连带共同担保、约定相互追偿但未定份额，或符合第 13 条第 2 款的同一合同书签章等情形，按已核定比例分担向债务人不能追偿的部分。其余情形不支持分担请求。 | `art13Contribution`、`art13_distinct_bases`、`art13_share_within_base`、`art13_loss_evidence`。实付额和不能追偿额分别输入，后者不明或高于实付额时，比例分担结果待核定。计算以精确分数表示，3 分的二分之一为 3/2 分。 |
| 担保人受让债权视为承担担保责任。其作为债权人的履行请求和作为担保人的分担请求有不同法律效果。 | `art14AssignedClaim`、`art14_claim_assignment_cannot_bypass_art13`、`art392_art13_art14_concrete` |
| 约定期间早于或同时届满，视为没有约定。没有约定或约定不明时采用已依法核实的六个月届满日，约定晚于主债务期限时按约定。 | `effectiveGuaranteeEndDay`、`art692_early_or_equal_resets_to_six_months`、`art692_later_agreement_preserved`。输入按日，第 692 条第 3 款的宽限期、历月末日及法定休假日均须先行核定。 |
| 一般保证取对债务人的首次有效起诉或仲裁；连带责任保证取首次有效请求保证人承担责任。记录不明时待核实；若查明截至保证期间届满仍无相应行为，期间要件未满足。 | `art693Timely`、`art693_general_only_uses_debtor_proceedings`、`art693_joint_only_uses_demand`、`art693_first_action_boundary`、`art693_absence_and_unknown`、`art692_art693_period_concrete` |
| 内部分担守恒。两个互补份额以同一分母表示时，精确金额之和等于分担基数。 | `art13_two_shares_conserved` |
| 按第 693 条及时行权后，第 694 条区分时效起算。一般保证取依法核定的拒绝权消灭日或对应解释第 28 条的起算日，连带责任保证取首次有效请求日。 | `art694StartDay`、`art694_general_trigger`、`art694_joint_first_timely_request`、`art694_requires_timely_action` |
| 《担保制度解释》第 18 条的对象是债务人。第三人承担担保责任或赔偿责任后，以实际承担额扣除已追回的款项为剩余追偿额；同一债务仍有债务人自己的有效物保时，可在余额内行使相应物保。 | `art18DebtorRecourse`、`art18_balance_and_security`、`art18_payment_forms_and_guard`、`art694_art18_concrete` |

第 392 条假定担保有效，第 13 条算例中尚无重复受偿。另定分担基数、三方以上的具体比例、撤诉等影响行权效力的情形均需另行认定。第 18 条赔偿责任须已依法承担。第 693、694 条只处理普通起诉、仲裁和请求路径；解释第 27 条公证债权文书直接执行等特别情形另行处理。第 28 条涉及的执行裁定送达、一年期间与可供执行财产及知道或应当知道等起算事实，须由外部查明；本模型限定该日期晚于主债务期限。

## 立法法（2023 年修正）

[查看全部 120 条的法源、规则前提与逐条核验记录](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/legislation-law.md)

国家立法权、法律保留和委托制定行政法规分别见第 10–12 条。第 13–16 条规定授权事项、范围和期限、授权终止、禁止转授权以及暂时调整或停止适用的条件。税收基本制度的例子检验国务院直接行使授权、地域范围、最后一日与另定期限。对第 12 条“等事项”的开放式排除须有法学复核依据。未查明其他除外事项或已查明存在除外事项的，均不能据此确认授权。法律保留事项是否涉及司法制度、期限的历法换算以及改革试点的实际范围由调用者提供。第 61、63、65 条的检验包括施行日期、修改后公布新文本、废止公布的例外和条款项目的编号方式。[2023 年版原文](../corpus/legislation_law.md) · [权限与法律结构](../CnLaw/Semantics/Legislation/Authority.lean)

第 98–104 条分别建模法定位阶、地域内的依法变通、同一机关的新法与特别规定、保护权利利益的溯及例外。第 105–106 条检验无法确定适用时的裁决机关。地方性法规与部门规章冲突须先由国务院提出意见；如认为应适用部门规章，才提请全国人大常委会裁决。查询结果区分事实不足、已知不具备第 105 条条件和已具备法定裁决条件。这些模型核验列明的条款，不推断具体案件中的事实、规范适用范围或冲突是否已成立。[效力与裁决](../CnLaw/Semantics/Legislation/Conflict.lean)

第 18、30 条的联名提案路径分别要求至少 30 名全国人大代表、10 名常委会组成人员。人数达标后仍须决定是否列入议程。第 27、44、52 条的表决以相应机关的全体成员为分母。模型验证过半数的充要条件、无效票数输入和出席者过半但全体未过半的情形。[程序模型](../CnLaw/Semantics/Legislation/Procedure.lean)

[第一至十六条逐条核验](legislation-foundations.md)

第 17–54 条的提案资格、程序先后、审议例外、听取意见、表决公布及法律解释详见[全国人大及其常委会立法程序逐条核验](legislation-npc.md)。

法律配套期限、国务院与地方立法、第 81 条批准和第 93 条规章实施满两年等条件见[第 55–97 条逐款核验](legislation-local.md)。

[第 98–120 条逐条核验：规范适用、备案审查与附则](legislation-review.md)

## 《民法典》第一编总则与继承开始日期

总则编于2020年5月28日通过，2021年1月1日施行。第一至二百零四条进入结构核验，共299款、78项。[总则编原文](../corpus/civil_code_general.md) · [最高人民法院公布的全文](https://www.court.gov.cn/zixun/xiangqing/233181.html)

| 依据 | 可验证规则 |
|---|---|
| 第46条 | 利害关系人可在下落不明满四年时申请宣告死亡。因意外事件下落不明者，满二年即可申请，有关机关证明不可能生存的，申请不受二年限制。 `ordinary_application_iff`、`accident_application_iff` 与 `application_boundaries` 分别检验申请资格、证明例外和期限端点。 |
| 第47条 | 同一人的利害关系人分别申请宣告失踪和宣告死亡，且符合死亡宣告条件时，法院应当宣告死亡。 `competing_applications_iff` 核验竞争申请的触发条件。 |
| 第48条、第1121条第1款、继承编解释（一）第1条 | 生理死亡时继承开始。法院作出死亡宣告时，通常取判决作出之日。因意外事件下落不明宣告死亡的，取意外事件发生之日。 `succession_dates` 和 `accident_date_independent_of_judgment` 连接两编。尚待宣告且无生理死亡事实时，模型不产生继承开始日期。 |

利害关系、下落不明原因、经过的完整法定年数、有关机关的证明及法院有无作出宣告，均由案件证据提供。[模型与定理](../CnLaw/Semantics/DeclarationOfDeath.lean) · [继承编原文](../corpus/civil_code_succession.md) · [继承编解释（一）](../corpus/civil_code_succession_interp1.md)

## 《民法典》第四编人格权与肖像许可使用

[人格权编](../corpus/civil_code_personality.md)收录第989—1039条，共51条、73款、30项。依第1022条第1款，许可期限未约定或约定不明确时，双方均可随时解除，同时负有合理提前通知义务。第2款处理期限约定明确的情形。肖像权人有正当理由的可以解除，并应合理提前通知。解除造成对方损失时，除不可归责于肖像权人的事由外，应赔偿损失。

`fixed_term_iff`、`indefinite_either_party` 与 `exercise_requires_both` 区分解除权与通知义务。第2款的末句由 `compensation_iff` 在依法解除固定期限许可的场景内验证，输入包括解除与损失间的因果关系和免责事由。正当理由、提前期限是否合理、损失及归责由个案认定。第1023条的姓名等许可使用与自然人声音保护分别参照肖像许可使用、肖像权保护的有关规定，`distinct_analogies` 区分两种参照范围。[模型与定理](../CnLaw/Semantics/PortraitLicence.lean)

## 《民法典》第五编婚姻家庭与协议离婚

[婚姻家庭编](../corpus/civil_code_family.md)收录第1040—1118条，共79条、127款、36项。第1076条要求双方自愿，签订载明子女抚养、财产和债务处理等合意的书面协议，共同亲自申请登记。第1077条规定两个相继的三十日期间。收到申请次日起算，第一个期间内任何一方不愿离婚可申请撤回。第一个期间届满次日起，双方可在第二个期间内亲自申请发证，逾期未申请视为撤回。第1078条要求登记机关查明自愿与协议内容后予以登记、发证。

`distinct_windows` 证明两个期间没有交叠，`late_without_joint_filing` 与 `timely_filing_prevents_lapse` 区分逾期未申请与已按时申请、等待审查。`actual_withdrawal_precludes_deemed` 证明已有效撤回的申请在第二个期间届满后仍保持实际撤回这一分类。模型以受理后经过的日序计时，以经核实的法定休假日顺延天数为输入，记录实际有效撤回和双方亲自申请。民政部《婚姻登记工作规范》第50条明确两段期间的起算与末日顺延。无顺延时，第30日仍可撤回，第31日至第60日可共同申请发证。[模型与定理](../CnLaw/Semantics/DivorceRegistration.lean) · [民政部规范](https://www.wxbh.gov.cn/doc/2025/05/12/4561089.shtml)

第1099条、第1103条中带项号的连续引文也纳入检查。回归测试逐一核对两条的八处条款引用，并查验第1093、1094条第3项和第1098条第1项在目标正文中的位置。[引用测试](../scripts/test_contract_corpus.py)

## 民法典的编、章、节引用

结构审计按正文印出的层级定位。第 497 条第 1 款第 1 项指向第一编第六章第三节（第 143–157 条），第 1001 条并列指向第一编和第五编。《民法典时间效力规定》第 20 条引“民法典第三编第四章和第五章”，两个目标分别为第 509–534 条和第 535–542 条。清单分别记录七编正文的 15 个目标及五份司法解释的 23 个目标出现次数，逐项附来源款、行号、引用文字和目的条号区间。适用其中哪些条文，还要读引文的限定语（例如第 285 条特指物业服务合同）。[机器生成的逐项记录](https://github.com/lean-cn-law/lean-cn-law/blob/main/reports/civil_structure_refs.json)

## 《民法典》第七编侵权责任与数人侵权

[侵权责任编](../corpus/civil_code_tort.md)收录第1164—1258条，共95条、120款、11项。第1168条的共同实施侵权、造成损害适用连带责任。第1170条要求多人实施危险行为，且其中一人或数人的行为确实致害。可以确定具体侵权人时由侵权人承担责任，不能确定时由行为人承担连带责任。

第1171条与第1172条均涉及分别实施侵权、造成同一损害。各人的侵权行为均足以造成全部损害时，第1171条规定连带责任。属于第1172条的按份责任时，能确定责任大小则各自承担相应责任，难以确定则平均承担。 `independent_sufficiency_controls` 与 `separate_acts_fallback` 核验两条交界。三人平均承担时每人份额为1/3。人数、共同实施、因果关系、行为是否各自充分及相应份额能否确定，均由个案认定。[模型与定理](../CnLaw/Semantics/MultipleTortfeasors.lean)

## 《民法典》七编与附则的全文核验

第一编1—204、第二编205—462、第三编463—988、第四编989—1039、第五编1040—1118、第六编1119—1163、第七编1164—1258，附则1259—1260。 `CnLaw.CivilCode.complete_numbering` 连接八份真实语料的 Lean 骨架，证明首条为1、其后每条递增1，合计1260条。[全编证明](../CnLaw/CivilCode.lean)

原文以2020年5月28日通过、2021年1月1日起施行的公布本为准，分别与最高人民法院全文及岳阳市政府刊载的主席令第四十五号核对。比较依次保留阿拉伯数字条号、每段正文及各项的换行和标点，仅忽略段内排版空白。两个公布文本与仓库全部1260条产生相同的 SHA-256。测试另扫描正文与项中的每个明确条号，共62次，逐一核对其对应的实际引用。合同编第466、474、475、484、485条分别指向总则第142、137、141、137、141条。全库现有外部目标中已无《民法典》条号。[最高人民法院全文](https://www.court.gov.cn/zixun/xiangqing/233181.html) · [岳阳市政府公布本](https://www.yueyang.gov.cn/web/2570/2611/3940/content_1738813.html) · [全文与引用回归测试](../scripts/test_civil_code_complete.py)

[附则](../corpus/civil_code_supplementary.md)第1259条规定“以上”“以下”“以内”“届满”包括本数，“不满”“超过”“以外”不包括本数。 `exact_endpoint` 验证端点分类，`within_iff`、`exceeds_iff` 用于具体数量区间。第1260条规定法典施行日期与九部法律同时废止。 `repeal_iff`、`nine_distinct_repeals`、`commencement_boundaries` 检验名单与生效日。具体案件的时间效力另按时间效力司法解释处理。[模型与定理](../CnLaw/Semantics/CivilCodeSupplement.lean) · [时间效力规定](../corpus/civil_code_time_effect.md)

<!-- phase:v0.3 -->

## 三类丧葬补助金的择一领取

[《社会保险法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e81d115419b4463ebb59ec46467fb136.html)（2018 年 12 月 29 日修正并施行）第 49 条第 2 款对应 `corpus/social_insurance_law.md` 和 `CnLaw.Semantics.FuneralAllowanceChoice`。`article_pinned` 核对款位。对同一死亡事件，调用方须汇总遗属拟兼领的项目，每个险种只记一次。

死亡事实、遗属身份和基本养老、工伤、失业三项资格均由外部核定。任一事实缺失时传入 `none`，返回待核。事实齐备但前提不成立时返回范围外，包括仅具备两项资格的情况。前提成立但尚未选择时也待核（`pending_iff`、`outside_scope`）。

`accept_iff` 与 `reject_iff` 证明单选保留原选项，兼领两项或三项均拒绝。`free_choice` 对任意整数分金额表成立，金额仅供展示。本模型不核定金额，也不处理第 1 款的抚恤金。

## 《工伤保险条例》第41条　下落不明期间的工资和待遇

[国家行政法规库](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=610) · [第39至41条节录](../corpus/work_injury_regulation_articles_39_41.md) · [WorkInjuryMissing.assess](../CnLaw/Semantics/WorkInjuryMissing.lean)

模型限于国务院令第586号修订文本自2011年1月1日起施行后发生的事故。职工因工外出期间发生事故或者在抢险救灾中下落不明，且查询月仍下落不明时，事故当月计作第1个月。以2026年11月30日为例，11月、12月和次年1月照发工资，2027年2月起停发。此时基金向符合条件的供养亲属按月支付供养亲属抚恤金。某位亲属的资格待核时，仅其抚恤金待核（`wage_window`、`from_fourth_month`、`november_example`）。

第2句以生活有困难为可预支一次性工亡补助金50%的条件。条文未单列预支起月，模型独立标记此项条件，困难事实不明则该项待核，不推断实际支付时间、次数或金额（`hardship_conditions`）。查询月已适用人民法院宣告死亡的，直接转第39条，不叠加下落不明期间的待遇判断（`court_referral_iff`）。不核算第39条待遇或抵扣。

事故情形、事故日期、查询年月或当期状态缺失，日期无效、早于本版范围或查询月早于事故月，均返回待核（`pending_iff`）。已核实不属两类情形或已生还的，退出本模型。事实认定、月内状态变化的处理及供养亲属资格由外部核定。

## 非因本人原因调动后的经济补偿工作年限

[《中华人民共和国劳动合同法实施条例》](../corpus/labor_contract_law_impl.md)第十条（国务院令第535号，2008年9月18日起施行）与[《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》](../corpus/labor_dispute_interp1.md)第四十六条第一款（法释〔2020〕26号，2021年1月1日起施行）。[Lean 模型](../CnLaw/Semantics/LaborTransferService.lean)限于两条均适用、劳动者非因本人原因被安排至新单位、新单位提出并依法解除或终止且应支付经济补偿的情形。调动认定（含第二款情形）由外部核实。

原单位未付经济补偿时合并两段工龄，已足额支付对应期间补偿时只计新单位工龄（`former_counted_once`）。未付且劳动者请求合并时，法院应予支持（`requested_unpaid_supported`）。仅接受一次调动、两段互不重叠的正整数月。关键事实缺失、部分支付、零月或范围外情形返回 `none`，不推断无权或驳回（`service_none_iff`、`supported_none_iff`）。不处理劳动者依据第三十八条解除、赔偿金、年限折算、封顶或金额。

## 口头变更劳动合同的书面形式异议

[《劳动合同法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html)（2012 年修正，2013 年 7 月 1 日起施行）第 35 条第 1 款允许双方协商一致变更约定内容，并要求采用书面形式。`CnLaw/Semantics/LaborContractChange.lean` 的 `meetsWritingRequirement` 只核对形式，不涉及第 2 款的文本持有。

[《劳动争议解释（一）》](https://www.court.gov.cn/zixun/xiangqing/282121.html)（法释〔2020〕26号，2021 年 1 月 1 日起施行）第 43 条对应 `assess`。双方协商一致口头变更，实际履行超过一个月，内容不违反法律、行政法规且不违背公序良俗时，法院不支持以未采用书面形式为由提出的变更无效主张（`unsupported_iff`）。其他无效理由另行审查。

任一关键事实未核实，模型优先返回待核（`pending_iff`）。事实齐备但要件不全时，仅标记本条未触发（`not_triggered_iff`）。履行期间由外部核定，不按固定天数折算。`job_change_boundary` 证明恰满一个月与此后任意正整数天的处理差异。

## 单方解除劳动合同未事先通知工会的诉前补正

[《劳动合同法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html)（2012 年修正，2013 年 7 月 1 日起施行）第 43 条要求用人单位事先将解除理由通知工会。[劳动争议司法解释（一）](https://www.court.gov.cn/zixun/xiangqing/282121.html)（法释〔2020〕26 号，2021 年 1 月 1 日起施行）第 47 条规定了赔偿金请求的支持条件与诉前补正例外。

`CnLaw.Semantics.UnionNoticeCure.assess` 限于已建工会、解除符合第 39 条或第 40 条、未依第 43 条事先通知工会且劳动者仅据此请求违法解除赔偿金的情形。第 40 条对劳动者的书面预告或额外支付一个月工资等条件须另行核实。`assessment_iff` 区分前提缺失、明确超出范围与进入时序判断三种情形。

`timing_exception_iff` 和 `timing_support_iff` 比较同一时间轴上首次有效补正与起诉的时点。严格早于起诉才排除仅据该理由的支持，同时、晚于起诉或确认未补正均支持。`timing_pending_iff` 覆盖起诉时点缺失或补正情况不明。同日先后不清用 `Cure.unknown`。补正效力与起诉时点由外部核实，模型不判断解除整体是否合法，也不计算金额。

## 多地劳动争议仲裁由哪一地管辖？

[《劳动争议调解仲裁法》](https://chinajob.mohrss.gov.cn/c/2022-07-15/356212.shtml)第21条（2008-05-01施行）与[《劳动人事争议仲裁办案规则》](https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20200617/t0035_1388307.html)第8条（人社部令第33号，2017-07-01施行）。输入为同一争议中已按第8条第1款认定并映射到仲裁委的实际工作地和一个单位所在地。单位所在地可取注册、登记地或主要办事机构所在地，未经注册、登记时按出资人、开办单位或主管部门所在地认定。

- `eligible_known` 核验两类地域资格。仅有一个履行地辖区时，双方分别向两地申请，履行地优先（`split_priority`）。没有分别申请时保留两地选择，同一辖区只返回一处。
- 多个履行地辖区时，模型在履行地仲裁委之间比较完整的受理记录，单位所在地仅凭该身份不参与排序（`multi_priority`、`first_accepted_iff`）。比较受理时间，申请顺序不参与计算。最早时间并列、记录为空、混入域外记录、履行地辖区重复或关键事实缺失均待核（`first_pending_iff`、`pending_iff`）。已认定履行地不明确时归单位所在地（`unclear_fallback`）。
- 依法受理后，仅地点改变不改变管辖（`jurisdiction_stable`）。不处理移送、指定管辖或诉讼管辖。[Lean 模型](../CnLaw/Semantics/LaborArbitrationJurisdiction.lean) · [认领 #508](https://github.com/lean-cn-law/lean-cn-law/issues/508)

## 劳动能力再次鉴定与复查鉴定的申请期限

[《工伤保险条例》](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=610)按国务院令第586号修订，自2011年1月1日起施行。`corpus/work_injury_regulation_articles_26_28.md` 连续节录第26至28条。`CnLaw/Semantics/WorkInjuryAssessment.lean` 以 `provisions_pinned` 核对第26、28条的条号和效力状态。第27条的公正与回避要求不在模型内。

| 申请条件 | 入口 | 定理 |
|---|---|---|
| 第26条。申请鉴定的单位或者个人不服设区的市级劳动能力鉴定委员会的结论，收到之日起15日内可向省、自治区、直辖市劳动能力鉴定委员会申请再次鉴定。省级结论为最终结论。 | `reassess` | `reassess_iff`, `receipt_boundaries`, `reassess_pending_iff` |
| 第28条。自结论作出之日起满一年，工伤职工、其近亲属、所在单位或经办机构认为伤残情况发生变化，可申请复查鉴定。 | `review` | `review_iff`, `decision_boundaries`, `review_pending_iff` |

分别输入截至申请时收到后已过日数和作出后已满日历月数。收到当日为0，第15日仍在期限内。满12个月按满一年处理。日期倒置或无法核实的事实应输入 `none`，仅相关路径待核。模型不计算日历日期、节假日顺延或鉴定结果。`expired_but_reviewable` 与 `acceptance_examples` 核验逾期后仍可复查、11与13个月及迟延收到的情形。

## 关联单位混同用工中的共同支付请求

[最高法劳动争议解释（二）](https://www.court.gov.cn/fabu/xiangqing/472691.html)（法释〔2025〕12号，2025年9月1日施行）[第3条第1款第（二）项及第2款](../corpus/labor_dispute_interp2.md#L15-L21)。[Lean 模型](../CnLaw/Semantics/LaborAffiliatePayment.lean)按同一劳动者、同组单位、同一期间逐项核验给付请求。个案时际适用及用工管理、工时、工作内容、报酬支付、社保缴费等因素的综合认定由外部提供。

- `scope_iff`、`outside_iff` 核对多个关联单位交替或同时用工、未订立书面劳动合同、符合前款第二项用工事实及劳动者请求共同支付等前提。任一前提确定不成立即超出模型范围。
- `support_iff`、`exception_iff`、`pending_iff` 区分支持、但书和未决。前提成立后，依法约定和劳动者同意缺一即可排除但书。两者均成立时仅停止由本款推出支持，不能据此判定全面免责。模型不判定连带责任或内部份额。

## 劳动诉讼中新增请求的处理

[《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》](https://www.court.gov.cn/zixun/xiangqing/282121.html)第十四条（法释〔2020〕26号，2021 年 1 月 1 日起施行）。`LaborAddedClaim.source` 定位到 `labor_dispute_interp1` 第 14 条第 1 款。

`LaborAddedClaim.assess` 逐项核验法院受理劳动争议案件后当事人增加的诉讼请求。与讼争的劳动争议具有不可分性时，法院应当合并审理（`hear_together_iff`）。属于独立的劳动争议时，法院应当告知当事人向劳动争议仲裁机构申请仲裁（`arbitration_notice_iff`）。关系由外部认定，未明时保留待判断状态（`pending_iff`）。受理前或没有新增请求时不适用本条（`outside_scope_iff`）。

## 企业年金个人缴费的计税基数与当期扣除

[财税〔2013〕103号](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5204162/content.html)第七条规定自 2014 年 1 月 1 日起执行。[财税〔2018〕164号](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5202364/content.html)第九条第（四）项自 2019 年 1 月 1 日起废止前者第三条第 1、3 项，第一条的缴费规则仍适用。第六条所引《企业年金试行办法》已于 2018 年 2 月 1 日由《企业年金办法》第 32 条废止。模型以已确认符合国家政策的企业年金个人缴费为前提。

| 第一条 | 规则与 [Lean](../CnLaw/Semantics/EnterpriseAnnuityDeduction.lean) 定理 |
|---|---|
| 第 4 项第一段 | 本人上一年度月平均工资按国家统计局规定列入工资总额统计的项目计算。以职工工作地所在设区城市上一年度职工月平均工资的 300% 为上限。模型要求城市均资为正。 `base_uncapped`、`base_capped`、`base_one_fen` |
| 第 2 项 | 当期个人缴费在基数 4% 以内（含等号）的部分暂从当期应纳税所得额中扣除。 `full_iff`、`first_excess_fen` |
| 第 3 项个人部分 | 超额并入当期工资、薪金所得。两部分合计等于实缴额。 `excess`、`wages_positive_iff`、`conserved` |

输入以整分计，输出以 1/25 分计，不推定申报舍入方式。第 4 项第二段的职业年金另有工资口径。单位缴费、代扣申报、领取和实际税款均在范围外。

## 派遣出境工作时，国内工伤保险关系是否中止

[《工伤保险条例》第44条](https://xzfg.moj.gov.cn/front/law/detail?LawID=610)，国务院令第586号于2010年12月20日修订，修订本自2011年1月1日起施行。模型限于已有国内工伤保险关系、被派遣出境工作的职工。

- 确认不在适用范围的单列为范围外。范围待查时，即使已知不能参加当地工伤保险，也须复核。
- 确认适用后，依据前往国家或者地区的法律应当参加当地工伤保险且已参加的，国内关系中止。
- 确认适用后，依法不能参加当地工伤保险的，国内关系不中止，不以查明一般参保义务为前提。
- 其余情形均待复核，包括自愿参保、应当且能够参保但尚未参加等。模型不裁断未履行参保义务时中止从何时发生。

前往地法律、适用协定的豁免和参保事实须按同一期间另行核实。固定这些事实后，改变已满月数（含零个月）不改变结论。

[Lean](../CnLaw/Semantics/WorkInjuryOverseas.lean) · `suspended_iff` · `not_suspended_iff` · `outside_iff` · `review_iff` · `duration_irrelevant`

## 借调期间的工伤保险责任与补偿约定

[《工伤保险条例》第43条第3款](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=610)适用2010年修订本，[国务院令第586号](https://www.moj.gov.cn/pub/sfbgw/zcjd/201012/t20101224_389943.html)自2011年1月1日起施行。[第43条节录](../corpus/work_injury_regulation_article_43.md)保留全部四款，模型只取路径 `[3]`。

[Lean 模型](../CnLaw/Semantics/WorkInjurySecondment.lean)以该版本适用于个案为前提。事故发生在借调期间且属于工伤事故伤害时，由原用人单位承担工伤保险责任，两单位可以约定补偿办法。任一前提已否定，本款不适用。没有前提被否定但仍有事实未明时，暂不判断。后两种结果均不指定责任单位，也不排除其他依据。工伤认定及第16条排除情形由外部核实。

`applies_iff` 同时核对责任主体和原样保留的约定信息。`agreement_independent` 证明无约定、约定借调单位负担费用、其他约定及约定情况未明之间的变化均不影响主体。[法释〔2014〕9号](https://www.court.gov.cn/fabu/xiangqing/6775.html)（2014年9月1日起施行）第3条第1款第（二）、（三）项分别涉及劳务派遣与单位指派。本模型不据此推定借调关系，也不把该条第2款针对第（四）、（五）项的追偿规则用于借调。

## 深圳市员工工资支付条例第十三条 · 离职结清

[深圳市人大常委会公告第二〇五号](https://www.sz.gov.cn/zfgb/2026/gb1402/content/post_12621646.html)公布第四次修正，2025 年 10 月 30 日通过，12 月 4 日获批，12 月 5 日公布施行。公报页面日期为 2026 年 1 月 26 日。[第九至十四条节录](../corpus/shenzhen_wage_payment.md)

依第二、三条先核实适用主体和工资性质，排除公务员、参公人员等及依法支付的解除劳动关系一次性补偿费。仅输入依法解除或终止时已核定的单项工资余额（分）。第十四条第二款所列支付周期未满的月度奖、季度奖、年终奖须先依劳动合同、集体合同、依法制定的企业规章制度的顺序核定，均无约定或规定时按实际工作时间折算。

第六、九、十条的按月至少支付一次、约定周期和支付日、年薪制或按考核周期支付时每月按不低于最低工资的标准预付部分工资等义务仍须另核。正周期由外部与一个月比较，不折算为固定天数。不足或恰好一个月，即使缺少约定日，也须自解除或终止之日起三个工作日内一次付清。超过一个月，仅对非加班工资且已核实有效约定日给出当日支付许可。第十一条约定日上限和节假日、休息日提前支付另核，不推算日历，不叠加第十二条延期。未确认适用的合法离职、零余额、长周期加班工资或长周期缺有效约定日返回 `none`，不表示免付。只核验本条，不裁断跨规范适用。

`lumpSum_iff` · `agreedDate_iff` · `unresolved_iff` · `meetsLumpSum_iff` · [Lean](../CnLaw/Semantics/ShenzhenWagePayment.lean)

## 非工伤第三人侵权医疗费的医保先行支付与追偿

依据[《社会保险法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e81d115419b4463ebb59ec46467fb136.html)第 28、30 条（2018 年 12 月 29 日修正）、[《社会保险基金先行支付暂行办法》](https://fgk.chinatax.gov.cn/zcfgk/c100013/c5192939/content.html)第 2、3、10–12 条（2018 年 12 月 14 日修订），适用自 2026 年 2 月 1 日起施行的[最高法关于基本医疗保险基金先行支付申请条件法律适用问题的批复（法释〔2026〕1号）](https://www.court.gov.cn/zixun/xiangqing/485751.html)。[Lean](../CnLaw/Semantics/MedicalAdvance.lean) · [#649](https://github.com/lean-cn-law/lean-cn-law/issues/649)

同一笔费用首次先付前，范围事实须已核实。参加基本医保的职工或居民因第三人侵权伤病，费用符合第 28 条，排除工伤、应由工伤保险基金或公共卫生负担、境外就医。第三人依法应负担部分不纳入普通医保支付，超过其责任部分另按国家规定处理。返回零仅表示本路径无须先付。

不支付包括全部拒付。无法确定第三人是独立事由，两者均不能由资料缺失推定。部分支付时仅单列已核实符合不支付条件的未付部分。手续齐备指参保地经办机构已收到个人书面申请、伤病原因及不支付或无法确定第三人的情况告知、原始票据等证据，且依法审核通过。经办机构应保留证据并要求申请人在先付凭据上签字确认。结算时个人已自行支付不影响申请权。统筹地区核定的相应金额按分输入，可以为零。范围内负担或支付事实待核时暂不给出金额。不支付或无法确定第三人时，若手续未齐、未付余额记为零、核定额缺失或超过未付额，也暂不给出金额。

基金实付后有权追偿。先核对个人后来是否已从侵权第三人处获得相应赔偿。已获赔的，依办法第 11 条由个人主动退还核实应退部分，经办机构不再向第三人追偿，退还不以有关部门定责为前提。未获赔的，依第 12 条，有关部门尚未定责时暂不列具体追偿额，定责后经办机构应要求第三人按责任偿还相应部分，逾期不还应依法起诉。模型仅判断首次分流，尚无清偿或退还。分摊不清、实付超核定或相应份额超实付均待核。

## 企业破产法第十八条的两项期限与担保请求

[《中华人民共和国企业破产法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html)（2006 年通过，2007 年 6 月 1 日起施行）第十八条两款。[Lean](../CnLaw/Semantics/BankruptcyContracts.lean) 的 `outside_iff` 排除未受理、受理前尚未成立、任一方已履行完毕或须特别处理的情形。[施行时未审结案件规定](https://www.court.gov.cn/zixun/xiangqing/1171.html)第二条另定起算点。[破产法规定（二）](https://www.court.gov.cn/zixun/xiangqing/5681.html)第 34 条（2020 年修正本该条未变）将约定所有权保留、所有权尚未依法转移时一方破产的买卖合同纳入双方均未履行完毕的范围。合同归类、第 26、69 条许可与报告事项另核。

- 第一款。以受理日为第 0 日，输入核定的二个月期末日序，零值报错。答复期从收到有效催告起算 30 日，另加已核定的顺延天数。按每日截止后观察，截止前及截止时的行为均计入。分别记录首次有效决定通知与首次有效答复，同一行为兼具两种效力时两处均记。空值表示确认没有该行为，事实不明时不运行。`lapse_iff` 和 `lapse_persists` 刻画任一期满未及时行动及其持续效力。`first_expiry` 证明持续沉默取两期较早者，无催告只看通知期。`express_termination_iff` 单列明示解除。
- 第二款。`timely_performance` 和 `security_iff` 区分继续履行及经要求不提供担保的拟制解除。担保状态按观察时点核定，尚待处理不推定为不提供，不另设担保期限。只核验本条效果，不评价损害赔偿或认定立法缺陷。

## 保理回款的分配（《民法典》第766、767条）

[民法典合同编](https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_20cf1a2e1b854924b5caa744c8045d1f.html)（2020年5月28日通过，2021年1月1日起施行）对应 `corpus/civil_code_contracts.md`。第766条允许保理人向债权人主张返还融资款本息或回购，也允许向债务人主张债权。第767条要求向债务人主张。这里只计算后一条路径上的实际回款。

限单一真实应收账款、已向债务人主张且只从债务人取得回款，排除已回购、重复受偿和多重转让。有追索权保理人一并起诉债权人与债务人本身不排除适用。未确认任一前提或约定不明时返回 `none`。本息及相关费用已核定，均以分计。保留额只表示扣除本次法定应返还额后的余额，不判断其他请求权或不足额追偿。

| 核验内容 | 定理 |
| --- | --- |
| 语料款位、拒绝及接受条件 | `source_exists`, `rejected_iff`, `accepted_iff` |
| 有追索时返还实收超过本息与相关费用之和的正差，无追索时无需返还。保留额加返还额等于实收 | `recourse_split`, `nonrecourse_split`, `conservation` |
| 正返还及两种返还额不同的充要条件、未超基准、零回款、超一分 | `refund_positive_iff`, `refunds_differ_iff`, `at_or_below`, `zero_collection`, `one_fen_over` |

[担保制度解释第66条](https://www.court.gov.cn/zixun/xiangqing/282721.html)涉及顺位、诉讼受理及返还本息或回购后的履行，均在模型外。[时间效力规定第12条](https://www.court.gov.cn/zixun/xiangqing/282051.html)明确民法典施行前订立的保理合同发生争议也适用合同编第十六章。模型不自行判定个案时际适用。 [FactoringSurplus](../CnLaw/Semantics/FactoringSurplus.lean)

## 破产受理时的到期日与计息终点

[《中华人民共和国企业破产法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html)（2006 年通过，依第 136 条自 2007 年 6 月 1 日起施行）第 44 条以受理时享有债权为程序起点。第 46 条第 1 款处理未到期债权，第 2 款规定附息债权自受理时起停息。两款分别作用于到期日和利息，即使债权已经到期，也要单独核对有效计息期间。

`CnLaw/Semantics/BankruptcyInterest.lean` 仅处理受理日前成立、受理时仍存续的无担保普通附息金钱债权。债权性质、正数本金和固定日息（分）、有效计息区间均由外部核定。排除第 42 条共益债务、受理后新融资和附条件债权（第 47 条允许申报）。[破产法司法解释（三）](https://fgw.sh.gov.cn/cmsres/24/24aa466173944f66a9b829b0de22caf2/6d67f5b5c1022694ddb3a54c3a0a1fa7.pdf)（2020 年修正）第 2 条处理符合条件的继续营业借款的清偿顺位，第 3 条规定受理后产生的该条所列滞纳金作为破产债权申报时不予确认，两者均不纳入本模型。`no_valuation_iff` 和 `excluded` 界定范围外、日期倒置、金额不合要求或受理前观察等输入，返回 `none` 不代表债权不存在。

`maturity` 保留已到期和当日到期的日期，提前其余到期日。按整日、左闭右开计算，`valuation` 的天数为 `max(0, min(stop, accepted) − first)`，其中 stop 为独立核定的计息终点。空区间或尚未起息时仅计本金（`principal_only`）。`day_increment` 逐日核验截断，`delay_invariant` 证明受理后观察日任意推迟均不改变本息。若受理日自身推迟一天，原受理日落在有效区间且两次均符合条件，则恰多计一天（`acceptance_shift`）。

## 公诉案件和解的两类准入与前史排除

[刑事诉讼法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_48b3b0c3f954448e996602a71fc6f878.html)（2018 年 10 月 26 日修正施行）第 288–290 条与[最高法刑诉解释](https://www.court.gov.cn/zixun/xiangqing/286491.html)（法释〔2021〕1号，2021 年 3 月 1 日施行）第 587、590 条。[Lean 模型](../CnLaw/Semantics/CriminalReconciliation.lean)限当事人本人参与、事实已核定的公诉案件。

- `eligibility_iff` 要求真诚悔罪、通过赔偿损失或赔礼道歉等获得被害人谅解、被害人自愿和解。可能判处的刑罚由外部评估，较轻、较重刑罚单列。因民间纠纷引起且涉嫌刑法分则第四或第五章犯罪的，界限为三年有期徒刑。非渎职过失犯罪的界限为七年。两项均含本数，可以重叠（`intentional_limit`、`negligent_limit`）。
- `recent_blocks`、`prepend_iff` 检查完整前史。参照[人民检察院刑事诉讼规则](https://www.spp.gov.cn/spp/xwfbh/wsfbh/201912/t20191230_451490.shtml)（2019 年 12 月 30 日施行）第 492 条第三、四款，从本次犯罪回看，故意犯罪无论是否已追究均计入。间隔由外部按日历月向上取整，恰五年计 60，超过一日即跨界。空表表示核实无前史。检察环节另以该条第二款所列明确谅解、双方自愿合法、特定或直接被害人、事实清楚且证据确实充分等条件已核实为前提。
- `court_duties` 区分事实清楚、证据充分时法院应告知可以自行和解与依申请可以主持协商。第 289 条下双方和解时，办案机关应听取当事人和其他有关人员意见、审查自愿性与合法性。按解释第 591 条及检察规则第 498 条，在相应阶段其他条件已满足且尚未制书时，审查通过才应主持制作协议书（`review_before_drafting`、`draft_iff`）。第 590 条另处理公安机关、检察院主持制作的协议书。提出异议时法院应审查，自愿且合法则确认，无需重制。否则认定无效，双方重新和解后法院应主持制作新协议书（`review_trigger`、`review_results`）。
- `discretion_iff` 仅核验第 290 条的不起诉选项。有效协议之外，还须犯罪情节轻微且无需判刑。未模拟实际决定、从宽建议、法院量刑、代为和解或协议履行。

## 全国社保基金境内委托投资的退任与交接

[《全国社会保障基金境内投资管理办法》](https://tfs.mof.gov.cn/caizhengbuling/202612/t20261207_4006050.htm)（财政部、人力资源社会保障部令第117号，令文落款2026年11月27日，财政部网站2026年12月7日发布）第2、59条。仅处理全国社会保障基金理事会境内委托投资的一次交接。输入为已校验的 YYYYMMDD 日期。2027年1月1日前返回 `none`，当日起适用本版，第12号令同时废止。模型不回推旧规。

- 第28、35条分别列出六项、五项事由。两类机构均看是否丧失相应资格（第25、33条）、是否发生各第2项所列机构变故、财政部或人力资源社会保障部或相关金融监管机构是否有充分理由认为不能继续履行相应职责，以及法律、行政法规、部门规章或相应合同规定的其他情形。违反第13条，经责令限期改正而逾期不改正的，按第52条单列为应退事由。各项均输入已核事实。
- 两条第（三）项分别构成独立事由。第28条要求社保基金会有充分理由认为更换投资管理人符合基金利益，第35条要求社保基金会有充分理由认为托管人应当退任。仅管理人另有托管人提议路径，须有充分理由认为更换符合基金利益并征得社保基金会同意。`consent_changes_iff` 证明同意改变应退判断的充要条件。
- 第29、36条。模型将应退事由成立或另已进入更换、退任程序作为交接起点。第57条重大损失等要件经核实后按规定和合同更换或退任，不一概计作应退。社保基金会应尽快聘任继任者，未确定时聘任及备案均待办。仅计算本次聘任向财政部、人力资源社会保障部和全部相关金融监管机构的备案，遗漏任一方即未齐。未设固定天数，不判断逾期或第12条其他备案。
- [Lean](../CnLaw/Semantics/NssfHandover.lean) 的 `transition` 和 `filing_pending_iff` 分别核验原任退任节点和备案。节点仅表示满足条文时序条件，不证明实际履职无间断。

## 买受人破产时的在途取回与继续交付

[《企业破产法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html)（2006 年通过，2007 年 6 月 1 日施行）第三十九条与[最高法破产法规定（二）](https://www.court.gov.cn/fabu/xiangqing/282631.html)（法释〔2013〕22号，依法释〔2020〕18号修正，修正版自 2021 年 1 月 1 日施行）第三十九条两款。`CnLaw.Semantics.Bankruptcy.Transit` 在 `BankruptcyTransit.lean` 中以 `sources` 核验三处款级定位。

- `outside_iff` 固定受理时点。未向债务人买受人发运、已收货或已付金额达到总价（含零价或超付），均不适用本条。`transit_iff` 判断仍在途时可否取回。
- `allow_iff`、`refuse_iff` 和 `no_application_iff` 区分到货后准许、拒绝及尚无请求。通知承运人、实际占有人等主张取回未果，或到货前已向管理人主张，任一路径均及时。两者可并存。到货后还须向管理人提出请求。
- `deliver_iff` 和 `one_fen_switch` 采用联读假设。已付金额冲抵总价，管理人补款达到余额且请求交付时，但书优先。付足但未请求时只输出原有资格或时点判断。条文未逐项规定抵扣计算和竞合顺序。`carrier_example` 以 10 万元、已付 9 万元、补款 1 万元验证切换。

仅输入已查明的事实，通知效力及其他等效方式由外部认定。排除取回已完成、所有权保留（规定二第三十四至三十八条）、破产法第三十八条等其他依据及独立抗辩。

## 有限责任公司设立时的出资缺口

[《公司法》](https://jiangsu.chinatax.gov.cn/art/2023/12/29/art_23636_979.html)（2023年修订，2024年7月1日起施行）第四十七至五十条。以本版适用且已核对出资特别规定为前提。同一出资项目只选一个分支。按章程设立时应实际缴纳的部分扣除实缴额。已实际出资的非货币财产，只有实际价额显著低于认缴额才计入差额。价额较低但显著性待认定时暂不输出金额，不设百分比。排除未届期认缴、设立后增资及转股责任。

[《民法典》](https://www.moj.gov.cn/pub/sfbgw/zwgkztzl/2025nianzhuanti/2025mfdxcy/)（2021年1月1日起施行）第五百二十条第一款。对同一缺口本金，各方已核实的每笔清偿只录入一次，单位为分。不处理赔偿、其他消灭事由及内部追偿。一人公司无其他设立股东，连带额度为零不免除本人出资义务。

[Lean](../CnLaw/Semantics/CompanyFormation.lean) · `CnLaw.Semantics.CompanyFormation`

- 条款定位 — `sources`
- 缺口 — `charter_positive` · `property_positive` · `pending_iff` · `excluded`
- 设立股东与后入者 — `joint_iff` · `no_partner` · `later_invariant`
- 清偿 — `credit_exact` · `shared_balance` · `formation_example`

## 强制医疗的决定条件与解除审批

[刑事诉讼法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_48b3b0c3f954448e996602a71fc6f878.html)（2018 年 10 月 26 日第三次修正并施行）第 302–306 条与[最高人民法院刑诉法解释](https://www.court.gov.cn/zixun/xiangqing/286491.html)（法释〔2021〕1号，2021 年 3 月 1 日起施行）。`CnLaw/Semantics/CompulsoryMedical.lean` 核验两者共同适用时的单案规则。事实由外部认定，分别记录成立、否定和未定。

- 第 302 条和解释第 630 条。`statutory` 要求实施暴力行为，危害公共安全或严重危害公民人身安全，经法定程序鉴定依法不负刑事责任的精神病人还有继续危害社会的可能。`eligible_iff` 另要求社会危害性达到犯罪程度。`personal_danger_boundary` 证明在人身安全分支满足且其余前提齐备时，结果取决于未来危险和犯罪程度的三值合取。
- 第 303–305 条和解释第 637–639 条。法院决定强制医疗。解释第 638 条规定，一审审理刑事案件时发现被告人可能符合条件，应依法进行法医精神病鉴定。经鉴定属于依法不负刑事责任的精神病人，应适用强制医疗程序审理。此时仍须审查其他条件才能决定强制医疗。受理申请后应组成合议庭，审理时应通知法定代理人到场，未委托诉讼代理人时还须通知法律援助机构指派律师（`hearingNotices`）。`deadline_iff` 证明法院经审理认定被申请人或被告人符合全部条件时，须在一个月以内作出强制医疗决定。`none` 仅表示未导出这项义务。期限按月表示，起算、顺延、移送、临时保护性约束、二审发回及向上一级法院申请复议均不计算。
- 第 306 条和解释第 645–647 条。执行期间机构应定期诊断评估。`report_iff` 要求人身危险性和继续强制医疗的必要性均已否定，机构才须及时提出解除意见并报原决定法院批准。本人、近亲属可独立向该院申请。法院另行审查，`release_iff` 只判断机构收到本案原决定法院解除决定书当日的执行义务。法院身份按外部核实的机构标识比对。再次申请的受理、报告调取与法院审查期限不在模型内。

## 分期履行的申请执行时效与逾期异议

[民事诉讼法](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5220330/content.html)（2023 年修正，2024-01-01 施行）第 250 条第 1、2 款与[民诉法解释](https://www.court.gov.cn/zixun/xiangqing/353651.html)（2022 年修正，2022-04-10 施行）第 481 条。限同一生效文书、给付义务均已到期、其他受理条件齐备的首次申请，无时效中止、中断。排除不作为义务、和解后恢复执行、继续执行及再次申请等情形（参见解释第 466、515、517、518 条）。

[Lean 模型](../CnLaw/Semantics/EnforcementLimitation.lean)用自 1970-01-01 起的公历日序。未定履行期间取生效日，单期取履行期间最后一日，分期取最后一期届满日。输入各期届满日的顺序不限。由最大值刻画（`anchor_le_iff`）证明任意位置增删较早日期均不改两年截止日（`earlier_dates`、`earlier_head`）。按第 85 条和解释第 125 条，起算当日不计入。参照民法典第 201–203 条取两年后的对应日，无对应日取月末。外部核定休假日等调整后的末日、考虑交邮规则的申请日及末日是否已过截止时点。提前至名义末日前的调整、缺日历依据、起算日前申请或末日缺时点依据，均不判定是否逾期。恰在截止时点仍及时。

例如首期 2024-01-12、末期 2026-01-12 届满，假设无顺延，2027-01-12 申请仍及时，2028-01-12 为末日。2028-01-13 申请逾期仍应受理。未提异议或异议被驳回，均不依此裁定不予执行。待审时保留结论。只有被执行人提出时效异议且法院审查成立、与逾期判断相符时，模型才输出裁定不予执行（`after_deadline`、`refusal_iff`）。若审查成立与计算冲突或缺少逾期依据，留待核对。依第 481 条第 2 款，全部或部分履行后仅以不知道时效届满请求执行回转，不予支持，其他理由未评价。本项为规则核验。

## 责任保险的直付请求与第三者直索

[《中华人民共和国保险法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4c715a53f3d4402c89f62ae77809f638.html)（2015 年 4 月 24 日第三次修正）第十八条第四款、第六十五条第一至四款与[最高人民法院保险法解释（四）](https://www.court.gov.cn/zixun/xiangqing/110571.html)第十四、十五条。解释自 2018 年 9 月 1 日施行，[修正决定第二十项](https://www.court.gov.cn/fabu/xiangqing/282631.html)自 2021 年 1 月 1 日施行，仅改引言和第二条。本专题限适用修正文本的案件，排除第二十一条所列施行前已终审的再审情形。

`CnLaw/Semantics/LiabilityInsurance.lean` 以分计。外部先确认普通责任保险、单一第三者受损、责任已确定、风险在承保范围、保险人尚未赔付。排除交强险、免赔和其他给付调整。依合同约定，给付为责任额与限额的较小值。第一款依法律或约定直接赔付的许可另行判断。

- `outside_iff` 将零责任、零限额及已有赔偿（含部分赔偿）送回另行核查。`unpaid_bar` 独立于诉讼，检验第三款对未赔时向被保险人支付任何正额保险金的禁止。未命中该条件不表示准许付款。
- `duty_iff`、`request_redirects` 核验第二款的请求直付义务。`mayFindDelay_iff` 区分零付款与不履行，以第三者起诉时的请求状态和两种被告组合检验第十五条。`discretion`、`claim_iff`、`unresolved_iff` 区分可认定与已认定。仅模拟该认定路径，未决保留其他依据。
- `claim_bounds`、`full_claim_iff`、`one_fen_short` 证明直索额为正、不超过两项上限，在第十五条条件满足且法院据此认定怠于请求后，限额覆盖责任时可全额直索，少一分即不能全额直索。责任 800 万分、限额 500 万分时，认定怠于请求后直索 500 万分。本项为规则核验。

## 社会保险法第 62 条的暂定应缴额与补报结算

[入库条文](../corpus/social_insurance_law.md)与[市场监管总局公布文本](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e81d115419b4463ebb59ec46467fb136.html)核对一致，采用 2018 年 12 月 29 日修正生效版本。[Lean 模型](../CnLaw/Semantics/SocialInsuranceAssessment.lean)以同一用人单位、同一缴费期为限（`source_valid`）。

- 前段要求用人单位未按规定申报应缴社会保险费数额。单凭欠缴不能推定漏报。尚未补办时，上月缴费额为 p 分，暂定应缴额为 11p 个十分之一分，保留精度，不指定舍入方式（`provisional_exact`、`zero_and_one_fen`）。
- 后段要求缴费单位补办申报后由社会保险费征收机构按照规定结算。模型比较本期实缴与核定应缴，实缴加应补等于核定应缴加多缴，两个差额不能同时为正。多缴只标记可供核对的退还或抵扣方向，具体处理依据另核（`settlement_exact`、`settlement_balance`、`settlement_boundaries`、`overpaid_500_yuan`）。
- 确认未触发漏报条件则不适用。触发事实、补办状态或当前阶段所需金额未知则待核。没有上月记录不能填零，补报结算无需重建暂定额（`outside_iff`、`review_iff`）。

## 养老保险公司季度投资集中度与报告

[《养老保险公司监督管理暂行办法》](https://app.www.gov.cn/govdata/gov/202312/16/510314/article.html)（金规〔2023〕13号，第51条规定自2023年11月25日印发之日起施行）。[PensionConcentration](../CnLaw/Semantics/PensionConcentration.lean) 假设已按第2条核定公司和受托管理的养老基金。第53条规定养老金管理公司参照适用，第52条三年过渡仅涉及业务范围变更。

- 第40条第2款第1、2项。输入两个经核实、完整去重的季末持仓清单，金额为分。共同投资范围、统一资产标识及法人归属由外部核定。按固定收益类、权益类、不动产类或其他金融资产中的单一资产汇总账面余额，另按单一法人主体（交易对手）汇总余额。两项可独立查询，空匹配计零。两分子各乘100，分母同为上季末两类资金总资产之和，合计为零时返回 `none`。见 `across_funds`、`same_entity_other_asset`、`same_asset_other_entity`、`exact_percentages`、`unavailable_iff`、`current_total_irrelevant`。不判断第1款另引的监管限额。
- 第47条。已向国务院保险监督管理机构及其派出机构报告第40条指标时，分别输入季末后工作日序号。任一为零不判定，两者均在1至10内才及时。日历、未报情形与第46条重大事项报告另查。见 `invalid_day_iff`、`timely_iff`、`late_iff`、`quarter_example`。

## 养老保险公司的独立董事席位

[《养老保险公司监督管理暂行办法》](https://app.www.gov.cn/govdata/gov/202312/16/510314/article.html)（金规〔2023〕13号，2023年11月25日印发，依第51条当日施行）第15条第1、2款。限第2条所指养老保险公司，不展开第53条的参照适用。第52条的三年期限针对业务范围变更。这里只核验席位比例，不判断独立资格、履职或报告义务。

[Lean 模型](../CnLaw/Semantics/PensionInsurerBoard.lean)以全体董事人数 n 为分母，零人返回 none。输入须列全已认定的控股股东，空表表示确认没有。出资额相对总资本、持股数相对总股数分别用分母为正、分子不超过分母的精确份额表示。任一项的分子加倍后严格大于分母即越线。控股股东为保险集团（控股）公司或保险公司时，养老保险公司可不受第二款比例限制。模型按外部确认的例外适用情况排除该股东的触发作用，保留第一款下限。

若存在越线且未适用例外的控股股东，独立董事人数 k 须满足 2k ≥ n，否则只需满足 3k ≥ n。对应下限为 (n + 1) 除以 2 或 (n + 2) 除以 3 取整数商。`heightened_iff`、`threshold_iff` 和 `feasible` 分别核验触发条件、下限的充要性和席位可行性。

## 合并、分立前发生的劳动争议由谁参加诉讼

[最高人民法院关于审理劳动争议案件适用法律问题的解释（一）](https://www.court.gov.cn/zixun/xiangqing/282121.html)（法释〔2020〕26号，2021年1月1日起施行）[第26条两款](../corpus/labor_dispute_interp1.md#L151-L153)。[解释（二）第21条](https://www.court.gov.cn/fabu/xiangqing/472691.html)自2025年9月1日起废止解释（一）第32条第1款，并规定冲突时以解释（二）为准。未见其改变第26条的列明规则。

[Lean 模型](../CnLaw/Semantics/LaborDisputeParties.lean)以争议发生时间为准。第1款规定，合并前的争议列合并后的单位，分立前的争议列分立后的实际用人单位。第2款未重述时间条件，本专题仅在分立前争议中核验该款。具体承受劳动权利义务的单位不明确时，分立后的单位全部列入。

调用者须核定版本适用、单位身份和完整名单。分立名单至少含两个不同单位且无重复。`division_membership` 逐一刻画任意单位是否列入，`result_shape` 证明有结果时名单非空、无重复，且仅在第2款分支有多个单位。`none_iff` 覆盖争议发生于变动时或之后、先后不明、分立事实认定待核及实际用人单位不在名单内的情形。无结果不表示无人可诉。

## 新设单位住房公积金登记与开户

[《住房公积金管理条例》](https://xzfg.moj.gov.cn/front/law/detail?LawID=1822)第 2 条、第 13 条第 2 款、第 14 条第 1 款、第 39 条。[国务院令第 844 号](https://nkj.moa.gov.cn/zcjd/202608/t20260821_6486871.htm)于 2026 年 8 月 10 日公布第三次修订，9 月 20 日起施行，原第 37 条改为第 39 条并调整罚额。[Lean 模块](../CnLaw/Semantics/HousingFundOpening.lean)仅核验全程适用该版的新设单位及其在职职工。

- 设立日为 0，按已核实的日序比较，假定无末日调整。未登记时只查 30 日登记期，实际登记日即使迟于第 30 日，仍从该日另算 20 日。见 `registration_window`、`opening_window`、`day30_example`。
- 每人限一个账户。已有账户、已办理（含补办）或未来登记日期均不输出开户阶段（`inactive`）。`none` 输出不能据以认定免责。第 14 条第 2 款的组织变动、第 15 条录用与离职、第 40 条欠缴少缴、第 49 条自愿缴存另行处理。
- 仅输入事实已查明的当前未办事项。责令输入为空表示确认未责令，非空须核实管理中心、单位和有关职工身份。模型拒绝错项、原期限内生效、尚未生效或末日早于生效日的记录（`invalid_order_iff`）。责令末日仍可办理，次日仍未办才越过门槛（`under_order_iff`、`order_boundary`、`fine_iff`）。
- `registration_fine_iff`、`opening_fine_iff` 分别核验同一事项及通常罚款闭区间 [5,000,000, 30,000,000] 分。既往迟办责任、行政处罚程序、不予或减轻处罚及个案定额留待另审。本项不登记缺陷。

## 广东生育医疗费用零星报销的申请地

[《广东省职工生育保险经办规程》](https://www.gdwc.gov.cn/zjwcybj/gkmlpt/content/1/1923/post_1923298.html)（[粤医保规〔2024〕5号政策解读](https://www.gdwc.gov.cn/zfxxgk/zjswcsylbzj/content/post_1923300.html)）第13至16、33条。[Lean 模型](../CnLaw/Semantics/GuangdongMaternityVenue.lean)只处理已核实享受待遇的参保人本人的单笔生育医疗费用。未就业配偶按第17条另查市级规定，境外人员、新规定和动态服务清单另核（第30至32条）。

- 分娩、终止妊娠或施行计划生育手术住院期间，因诊治妊娠合并症、并发症需要，按规定转至省内其他医保定点机构的，按规定由经办机构与医疗机构结算。第13条本身不证明已直结。
- 省内异地按规定在已开通相应生育医疗费用直结服务的医保定点机构就医，可以直结。跨省直结依国家规定。统筹区内凭医保电子凭证、有效身份证件或社会保障卡按规定在提供生育或计划生育服务的定点机构就医，个人凭票据结清自付部分，基金支付部分按规定直结。
- 仅在确认不能直结时，向上述事件发生时的参保地经办机构申请。已直结、仅待结算或情况不明均不返回申请地。申请不保证审核通过或拨付（第20条）。

另据[《广东省职工生育保险规定》](https://www.hengqin.gov.cn/lab/flfg/szfgz/content/post_3509368.html)（2022年修订）第20、21、26条，职工适用的省内异地备案等条件纳入 `compliant`，申请报销前个人先付已另核。一次性生育医疗费用补贴和市级支付标准不在本模型范围内。

第33条规定自2024年7月1日起实施，有效期3年，原试行规程（粤医保规〔2022〕4号）同时废止。模型仅在事件日和申请日均落在本版有效期内时给出申请地。独立的 `timely` 从事件次日起算，按公历比较至三年后对应日（含），仅比较合法日期。无对应日时以该月末为界，这是计算假设，未处理顺延。例：2024年8月15日分娩，2027年8月15日仍在名义窗口内，但已超出本版，须另核衔接规则。`venue_iff` 证明本版内的完整条件，`transfer_invariant` 证明转保不影响结果。

## 行政复议中单一罚款的变更与驳回请求

[《中华人民共和国行政复议法》](https://wb.flk.npc.gov.cn/flfg/PDF/5c541dd08bec4b6c9d24896f4a54f79e.pdf)（2023 年修订，2024 年 1 月 1 日施行）第六十三条第一款第一、二项均要求事实清楚、证据确凿、程序合法。第一项还要求适用依据正确但内容不适当，第二项要求未正确适用依据。第三项单独判断原属事实不清、证据不足且复议机关已查清事实和证据。[《中华人民共和国行政复议法实施条例》](https://hca.miit.gov.cn/zwgk/zcwj/flfg/art/2026/art_d9e594ea42ec4281aff00e309b40618b.html)（国务院令第 836 号）第五十五、五十六条所涉不适当和适用错误由外部认定，排除第五十七条依据本身不合法的情形。

依条例第七十七条，限已确认自 2026 年 7 月 1 日起适用新版的案件。仅比较两个正整数分金额，其他法律效果不变，已排除其他处理事由。依法律第六十三条第二款、条例第六十一条第一款第三项和第二款，依法应变更且增额时，无第三人相反请求须驳回复议请求，有相反请求才可按独立核定额增额。减额不受此限。相反请求资格和实体金额由外部核定。缺变更事由、日期过早、零额或同额均无模型结论。 [Lean](../CnLaw/Semantics/ReconsiderationFine.lean) · `ground_iff` · `dismiss_iff` · `vary_iff` · `exception_effect_iff`

## 社会保险基金监督举报的受理、移送与告知

[《社会保险基金监督举报工作管理办法》](https://app.www.gov.cn/govdata/gov/202304/27/500241/article.html)（人力资源社会保障部令第49号，2023年1月17日公布，第41条规定自2023年5月1日起施行，原第11号令同时废止）。[FundReportIntake](../CnLaw/Semantics/FundReportIntake.lean) 仅核验该版本的受理阶段规则，不作漏洞认定。

- 第2、7至11条。先排除另循法定途径、其他部门职责等第11条情形。按人社部门管理的基金、涉嫌行为和主体核定范围。参保单位、个人或中介，服务机构，经办机构，直接相关单位四组分别对应第7至10条（后三组含工作人员）。每组含兜底项，项号从零编码，命中一项即可。事实待核时不填范围外。
- 第20条。属地、层级、主管关系和必要时上级是否行使受理权由外部核定。交办、督办不自动视为上级受理。同级都有管辖权时取最先受理方（`peer_first`）。发生争议起5个工作日内协商，协商不成报请共同上一级，自其收到之日起另计5个工作日指定管辖（`dispute_late_iff`）。范围内管辖未决时暂缓输出最终分流。
- 第21条。接收后5个工作日内审查。范围外、对象无法确定、无有效线索、已办结同一事项再次举报无新有效线索均触发不予受理。未办结重复举报不触发最后一项，第23条合并办理另论。范围内无管辖权触发移送，两款同时命中时 `overlap_iff` 保留交叉供复核。前两款均不适用时，自接收日起受理（`accepted_iff`）。依第17条第4款，内容不详的实名举报须及时联系举报人补充材料。模型使用履行相关联系义务后核定的事实，不从材料暂缺推定无有效线索，也不因补充材料重算期限。
- 第15、21、22条。现场核有效证件原件，电话、传真、来信、网络等核复印件，均须真实有效联系方式，不符合的视为匿名。移送去向告知实名举报人。受理或不予受理决定须在接收起10个工作日内以纸质通知、电子邮件、短信等形式告知有告知要求的实名举报人（`overdue_iff`）。该期限不套用于去向告知。日期与各起点的工作日计数由外部核定，当日记零，只核验已发生行为的期限，不判断送达证据。

## 公司法第188、189条的股东代表诉讼

[公司法](https://jiangsu.chinatax.gov.cn/art/2023/12/29/art_23636_979.html)（2023 年修订，第266条规定自 2024 年 7 月 1 日起施行）与 [CompanyDerivativeSuit.lean](../CnLaw/Semantics/CompanyDerivativeSuit.lean) 对照如下。

- 第188条及第189条第1、4款。董监高履职违反法律、行政法规或章程并因此造成公司损失（`liability_iff`）。针对董事或高管向监事会请求，针对监事向董事会请求。全资子公司受损时用母公司股东资格和子公司机关（`routes`、`parent_cannot_receive`）。
- 有限责任公司股东无持股比例和期间门槛。股份有限公司按单独或去重合计的连续持股量，要求连续至少 180 日且股数乘 100 不小于总股数，排除零值和超额（`llc_request`、`stock_iff`、`exact_percent`、`one_share_short`）。
- 第189条第2、4款。通常路径分别核验同一组股东请求时与起诉时的资格，假定公司类型不变。适格机关收到书面请求后拒诉或满 30 日未诉均可触发。紧急且迟延将致难以弥补的损害可独立触发，仍须起诉时适格（`received_iff`、`emergency_without_request`、`ineligible_bar`）。`director_boundary` 从收件时恰满 180 日、持股 1% 起算，比较持续持股下满 29 与 30 日的结果。

仅适用于设董事会和监事会、机关可能起诉的普通股东场景。[证券法第94条第3款](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html)免除持有发行人股份的投资者保护机构在该款情形下的持股比例和期限限制，此类诉讼不在模型内。[九民纪要第25点](https://www.court.gov.cn/zixun/xiangqing/199691.html)涉及旧法下根本无此可能的情形，仅作背景。已届满日数及损失、紧急等事实由外部核定。不涉及第3、4款他人侵权、替代机关、重复起诉或股东自身损害，仅核验规则。

## 债务转移与债务加入中的债权人沉默

[民法典](https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_20cf1a2e1b854924b5caa744c8045d1f.html)（2021年1月1日起施行）第140、551、552条。[DebtAssumption](../CnLaw/Semantics/DebtAssumption.lean) 在合理期限届满时判断一次。限有效、到期、可转移的金钱债务，意思明确，无特殊约定、交易习惯或其他抗辩。期限、到达和意思表示由外部核实。金额按分计算，承担额须为正且不超过欠款，否则返回 `none`。

- 第551条第1、2款。债务人或第三人催告后，债权人同意才转移。全期未作表示视为不同意。
- 第552条。约定加入并通知债权人，或第三人直接向债权人表示愿意加入，期限内未明确拒绝即可请求承担连带债务。单有内部约定不足。已有表示但既未同意也未明确拒绝时，两条路径仍有区别。
- 第518条第1款、第520条第1款。`silence_contrast` 对比两种请求范围。`shared_discharge` 证明归入连带部分的履行同时减少双方对外负担，余额只扣一次。不判断抵充顺序。
- 第697条。`surety_tracks_original` 复用保证合同模型，仅比较初始分配时主合同内容不变、保证人未书面同意转移且无另约的保证基数。

[担保制度解释](https://www.court.gov.cn/zixun/xiangqing/282721.html)（2021年1月1日起施行）第12、36条涉及公司加入效力与增信文件定性，难以确定是保证还是加入的承诺不输入本模型。[合同编通则解释](https://www.court.gov.cn/zixun/xiangqing/419382.html)（2023年12月5日起施行）第51条的内部追偿另行判断。

## 连带债务的内部追偿与缺口分担

[《民法典》](https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_20cf1a2e1b854924b5caa744c8045d1f.html)（2020年5月28日通过，2021年1月1日起施行）第519条、第520条第1款。[JointDebtRecourse](../CnLaw/Semantics/JointDebtRecourse.lean) 以有理数元计算。调用者须先确认连带关系及各人身份，每人占一个位置。清偿人独自全额履行，指定被追偿人能全付或完全不能履行，其余人均能分担。仅在无抗辩且不损害债权人利益时计算。

- 第519条第1款。份额难以确定时统一赋权1（`equal_shares`）。`rejected_iff` 排除非正债额、未恰好全额清偿、少于三人、非正权重或保护条件未满足的输入。拒绝计算不表示没有追偿权。
- 第520条第1款与第519条第2款。`initial_recourse` 证明对外余额为零，按各人未履行份额列出的初始追偿额之和恰等于清偿人超出自身份额的正数部分。未模拟相应享有债权人权利的具体行使、抵销或提存。
- 第519条第3款。模型把比例解释为其余人各自原权重占其权重总和的比例。每人增负等于缺口乘该比例（`proportional_increases`、`gap_distributed`）。`unable_burdens` 证明清偿人也严格增负，`conserved` 证明本轮负担合计等于总债额。不判断日后恢复履行能力的效果，也不处理部分不能履行或多人不能履行。

## 共同犯罪案件的速裁准入、审限与转程序

[《中华人民共和国刑事诉讼法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_48b3b0c3f954448e996602a71fc6f878.html)（2018 年 10 月 26 日第三次修正并施行）第 222、223、225、226 条和[最高人民法院刑诉法解释](https://www.court.gov.cn/zixun/xiangqing/286491.html)（2021 年 3 月 1 日起施行）第 370、375 条。[Lean 模型](../CnLaw/Semantics/CriminalExpeditedTrial.lean)限同案受审的共同犯罪公诉案件。外部核实案件性质、各项事实及完整无重复的被告名单。少于两人时不输出审限，单人案件另行判断。

- **准入**。基层法院管辖，事实清楚，证据确实、充分，无重大社会影响或其他不宜情形。逐人核实可能刑罚、认罪、认罚与速裁同意。排除未成年人、盲聋哑中任一情形、尚未完全丧失辨认或控制自己行为能力的精神病人、辩护人作无罪辩护，以及与被害人或其法定代理人就附带民事诉讼赔偿等事项应处理而未达成调解或和解协议的情形。无此类事项不触发该项。任何一人对指控的犯罪事实、罪名、量刑建议或适用速裁有异议，全案均不能速裁（第 223 条第 4 项、解释第 370 条第 5 项，`joint_veto`）。检察院建议并非必要条件（解释第 369 条）。
- **审限**。按各人可能判处的刑罚判断，不相加。普通有期徒刑按整月输入，复用[刑法总则](../corpus/criminal_law_general.md)第 45 条通常下限 6 个月，排除第 50、69 条特殊计算。超过 36 个月或刑种更重即不适用。较轻刑种不触发延长。符合条件且法院决定适用时，受理后十日以内审结。至少一人可能判处 13 至 36 个月有期徒刑才可延至十五日（`extension_iff`、`term_boundaries`）。`none` 表示本模型不给出速裁审限。
- **庭审**。已适用速裁后，任何被告人的行为可能不构成犯罪（含确定不构成）、不应追究刑责、违背意愿认罪认罚或否认指控的犯罪事实，或案件疑难复杂、适用法律有重大争议及其他不宜速裁的情形，均须转普通或简易程序重新审理（`mustRetry_iff`）。模型只判断转换义务。具体去向另参[五部门认罪认罚从宽指导意见](https://www.court.gov.cn/zixun/xiangqing/506411.html)（高检发〔2026〕5号，第 71 点规定自发布日起施行）第 55 点，否认指控的犯罪事实应转普通程序。

## 行政复议附带审查的补提与分流

[行政复议法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_70518816df484be18f6b38fa295750bb.html)（2023 年修订，2024 年 1 月 1 日施行）与[实施条例](https://www.beijing.gov.cn/zhengce/gwywj/202611/t20261117_4949299.html)（国务院令第 836 号，2026 年 7 月 1 日施行）。[Lean](../CnLaw/Semantics/IncidentalReview.lean) 仅适用于上述版本共同适用且主申请成立的情形。

- 法第 13 条第 1 款第 1 至 4 项、第 2 款及条例第 53 条第 1 款。申请人认为行政行为所依据的规范性文件不合法，可一并申请。制定主体限国务院部门、县级以上地方各级人民政府及其工作部门、乡镇人民政府和法律、法规、规章授权的组织。规章本身排除在外。`supplement_iff` 要求原申请时尚不知该文件且补提严格早于决定作出。知情、分类及事件顺序均须核实。
- 法第 39 条第 1 款第 9 项、第 56、88 条及条例第 53 条第 2 款。`routing_iff` 按已查明的处理权限分流。自复议中止之日起，有权的三十日内依法处理，无权的七个工作日内转送有权处理的行政机关。三、七、十日均按工作日，不含法定休假日。三十日按一般期间计算。输入各步骤依法折算的独立计数，起始日、末日顺延和送达等由外部依第 88 条衔接民事诉讼法处理。
- 法第 58、59 条。有权时，复议机构在中止之日起三个工作日内书面通知制定机关就相关条款合法性书面答复，制定机关收到通知之日起十个工作日内提交书面答复及相关材料。复议机关认为条款合法的，在决定书中一并告知，认为越权或违反上位法的，决定停止该条款执行并责令制定机关纠正。`outcome_iff` 以该认定为输入。
- 不推定权限或实际违法，不处理条例第 54 条的实体认定、法第 57 条依职权审查、第 58 条第 2 款必要时要求当面说明及配合义务、第 60 条转送后回复。路径外仅表示本模型不适用。

## 行政处罚决定前的告知、听取与复核

[《中华人民共和国行政处罚法》](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html)（2021 年 1 月 22 日修订，2021 年 7 月 15 日施行）第 44 条、第 45 条两款、第 62 条。[Lean 模块](../CnLaw/Semantics/AdministrativePenaltyDefence.lean)用 `sources_exist` 校验四处款级定位。仅核验决定前已查明的事实。

- 第 44 条。`notice_complete_iff` 要求告知同一单项拟处罚款的准确金额、事实、理由、依据及全部适用权利。陈述、申辩、依法要求听证等权利是否已完整告知由外部核定，不推定人人有权要求听证。
- 第 62 条。`bar_iff` 和 `silence_and_waiver` 区分沉默与明确放弃。仅对外部确认放弃范围覆盖本次所涉权利的情形适用除外，不把放弃一种权利推及另一种。按本条明列事由，未适用除外时漏告上述金额、事实、理由、依据任一项或拒听陈述、申辩均阻断决定。除外不补足告知。`separate_duties` 将仅漏告权利和听取不充分但未拒听分别保留为义务检查，不据此直接推断本条禁令。
- 第 45 条第 1 款。`handled_iff` 仅用于已有意见的场景。须充分听取，并逐项复核当事人提出的事实、理由和证据，成立者须采纳。成立与否由外部认定。空清单只免去逐项检查，不能代替听取。
- 第 45 条第 2 款。`increase_boundary` 和 `full_review_no_exception` 以拟罚额为比较基准，按整数分比较同一罚款。即使充分听取并完成复核、采纳，因陈述或申辩增加一分也触发禁令。因果归属由外部查明，模型不裁断混合动因。未触发此项禁令不代表加罚有据。其他处罚的轻重、变更后重新告知、听证程序及决定整体效力均不在模型内。

## 股东查账资格、复制权与公司拒绝查阅时的答复义务

[《中华人民共和国公司法》](https://jiangsu.chinatax.gov.cn/art/2023/12/29/art_23636_979.html)于 2023 年 12 月 29 日修订，依第 266 条自 2024 年 7 月 1 日起施行。[ShareholderInspection](../CnLaw/Semantics/ShareholderInspection.lean)限适用该版本的非上市公司现股东。第 110 条第 4 款涉及的上市公司另受证券法等约束。[公司法司法解释（四）](https://www.court.gov.cn/zixun/xiangqing/57402.html)第 7、8 条涉及原股东起诉例外和有限责任公司不正当目的认定，参见[2020 年修正决定](https://www.court.gov.cn/fabu/xiangqing/282631.html)。模型不裁断诉讼资格或证据。

- 第 57 条第 1、5 款和第 110 条第 1、3 款。章程、股东名册、股东会会议记录、董事会会议决议、监事会会议决议和财务会计报告均可查阅、复制。全资子公司按母公司的规则分层，持股针对母公司。
- 第 57 条第 2 至 4 款和第 110 条第 2、3 款。查阅会计账簿、会计凭证须书面请求并说明目的。股份公司取单独或合计持股最近 180 日内的连续期最低百分比，未满 180 日即不合格。输入由事实层核定，使用精确有理数。章程比例取零仅作数学边界，不判断条款效力。章程降低至 p% 时，新增合格者恰为连续满 180 日且最低比例在 [p%, 3%) 的股东。可以委托会计师事务所、律师事务所等中介查阅，股东与受托机构仍须遵守国家秘密、商业秘密、个人隐私和个人信息等保护规定。委托与保密合规另核。
- 对符合条件的查账请求，公司有合理根据认为目的不正当且可能损害公司合法利益，才可据此拒绝。拒绝后股东可以起诉。独立检查自股东提出书面请求之日起十五日内是否书面答复并说明理由。按已核定的期间日数，第 15 日符合时限，第 16 日逾期。未答复时尚未履行，是否已过期另看时间。

## 公司法第227条增资优先权

[《中华人民共和国公司法》](https://jiangsu.chinatax.gov.cn/art/2023/12/29/art_23636_979.html)（2023 年 12 月 29 日修订，2024 年 7 月 1 日起施行）第 227 条第 1 款以实缴比例为有限公司同等条件下的默认优先认缴比例。全体股东约定不按出资比例优先认缴时，转查约定。第 2 款限股份有限公司为增资发行新股，默认无优先认购权。章程另有规定、股东会决议赋权或两者均赋权时，分别标记来源，不推算额度。

[Lean](../CnLaw/Semantics/CompanyCapitalIncrease.lean) 的 `assess` 接受核实完整、按股东一人一行的名册，认缴额为实缴与未缴之和。两款共用研究范围，要求同等条件、无特别发行限制、增资额和实缴总额均为正。范围外返回 `none`，这些限制不一概作为第 2 款法定要件。文件效力与内容由外部核定。`individual_quota` 和 `quotas_conserved` 证明逐人额度乘实缴总额等于增资额乘个人实缴额，且额度合计等于增资额（有理数分）。`unpaid_invariant` 覆盖同序实缴不变的任意未缴额变化。仅核验优先机会，不涉及行权、尾差处理或实际缴款。

## 有限公司临时股东会由谁召集和主持？

[《公司法》](https://jiangsu.chinatax.gov.cn/art/2023/12/29/art_23636_979.html)（2023 年修订，2024 年 7 月 1 日施行）第 61–63 条。[Lean 模型](../CnLaw/Semantics/CompanyMeeting.lean)限设董事会及监事会的多股东有限公司。首次会议适用第 61 条，由出资最多的股东召集和主持，排除在外。结合第 60、68、69、75、83 条，`rejected_iff` 排除范围外组织形式、董事不足三人、总表决权为零或计数越界。组织设置是否合法、提议及履职事实均由外部核实。

- 第 62 条第 2 款。按第 65 条计入章程安排后的表决权达到十分之一的股东、至少三分之一的董事、监事会，任一方提议即应召开（`triggered_iff`）。未触发仅指未满足这项提议规则。
- 第 63 条第 1 款。董事会召集，董事长主持。不能履职或不履职时依次转至副董事长、由过半数董事共同推举的一名董事。依第 68 条可不设副董事长，模型将未设视为无可用副职。推举未过半时仍待推举。
- 第 63 条第 2 款。董事会不能履行或不履行召集职责时由监事会召集和主持（`supervisors_iff`）。监事会也不召集和主持时，代表至少十分之一表决权的股东方可自行召集和主持（`self_iff`）。以会议应召开为前提，提议股东与拟自行召集股东分别计权。更换合法提议数据不改变顺位（`proposal_independent`）。不判断通知、决议效力或个案责任。

## 个人信息保护法第47条：删除与留存期间的处理限制

[《中华人民共和国个人信息保护法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f374e8245320413181742e6d1baf4366.html)（2021年8月20日通过，2021年11月1日起施行）第47条两款对应[删除模型](../CnLaw/Semantics/PersonalInfoDeletion.lean)。适用范围及事实须先查明，包括第72条的适用边界。对同一记录和处理目的，按第一款五项列出全部成立的事由：

1. 目的已实现、无法实现或为实现目的不再必要。
2. 停供产品或服务，或保存期限届满。
3. 个人撤回该处理所依赖的同意（参见第15条，撤回不影响此前基于该同意进行的处理活动的效力）。
4. 处理违反法律、行政法规或约定。
5. 法律、行政法规规定的其他情形。

任一事由成立即触发主动删除。未删时个人可请求删除（`request_iff`）。模型将第二款理解为限制履行方式，保留请求资格，不承诺立即执行。仅把法律、行政法规强制留存的剩余日数计入 `daysLeft`。零也可能表示无此要求，不能据此推定第二项成立。事由清单为空或已删除时不再输出删除任务。

对已触发且未删的记录，若强制留存期未满或技术上难以删除，仅存储与必要安全保护措施不在停止范围内（`stop_iff`）。在事由持续、未删且无新增留存要求时，经过日数达到剩余日数且届时技术可行，才转入主动删除路径（`release_iff`）。例如营销仅依同意，个人撤回后，假设该记录另须依法保存1日，当日须停营销。次日若仍难删除，限制持续；若可删除，应主动删除，未删可请求（`withdrawal_boundary`）。停止义务判定为假不授权营销。

[《个人信息保护合规审计指引》](https://www.cac.gov.cn/2025-02/14/c_1741233507681519.htm)第十六项第（六）目也核查上述限制。[《网络数据安全管理条例》](https://www.cac.gov.cn/2024-09/30/c_1729384452307680.htm)第24条在特定网络场景另有删除或匿名化规则，本模型不将其扩展到一般撤回场景。本专题仅验证规则。

## 已抵扣存货进项税额转出：增值税法第22条第3、4项至主表 0B04

[增值税法](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html)第22条第3、4项及[实施条例](https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html)第19、24条；[税务总局公告2026年第24号](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5254020/content.html)附件2主表（八）及附列资料（二）正表。仅处理同一境内非自然人一般纳税人、同一适用所属期的购进存货（不含固定资产），且对应进项税额已抵扣、未转出、可确知、正向整分，整批因已核实的非正常损失（2B03）或全批改用于集体福利（2B04）当期转出。一般项目 0B04 为 2B00 税额减 2C02 税额；本模型要求其余 2B 栏分别确认为零、2C02 确认为零。只在清单内对规范化税额批次编号查重，不判定业务事实、不替代跨期查重或归类。按实际成本计算、分摊、长期资产、负数转出与其他转出情形不在模型范围内；不代表这些情形依法不能填报。[Lean](../CnLaw/Semantics/VatInputTransfer.lean) · `accepted_matches_form`、`accepted_no_duplicates`、`mismatch_rejected`

### 增值税正式新表一般计税主线

实现：`CnLaw.Semantics.VatGeneralMainline`。依据[国家税务总局公告 2026 年第 24 号及附件 1、2](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5254020/content.html)，限已核定的一般项目、一般计税、0B10 整栏为零的切片；附列资料（一）仅校验完整的 6%、9%、13% 普通内销无差额扣除、整分行。

## 病残津贴距法定退休年龄恰满五年的重新核算

核验版本为人社部发〔2024〕72号，自 2025 年 1 月 1 日起施行。法定退休年龄、符合条件的申请时点所对应的最低缴费年限、含视同缴费的累计缴费年限，以及第 2、10 条所需的参保与有效鉴定事实，均须先核定。模型使用已核定的整月边界，不对不足整月的时间自行舍入。第 14 条下按旧政策已领取病退、退职待遇的人不在模型内。[第 1–14 条语料](../corpus/disability_allowance_measures.md) · [中国政府网原文](https://app.www.gov.cn/govdata/gov/202410/19/520811/article.html) · [认领 #313](https://github.com/lean-cn-law/lean-cn-law/issues/313)

| 条款 | 核验规则 | Lean 定理 |
|---|---|---|
| 第 3 条第 1 款 | 申请时已满最低缴费年限、距法定退休年龄不超过 60 月且尚未到龄，按待遇领取地退休人员基本养老金办法。 | `initialRoute_article3_iff` |
| 第 4 条第 1 款 | 申请时已满最低缴费年限且剩余超过 60 月，按待遇领取地退休人员基础养老金办法。 | `initialRoute_article4_iff` |
| 第 4 条第 2 款及经办通知第（十四）项 | 同一笔第 4 条待遇持续领取至剩余 60 月时，按第 3 条重新核算，不再审核最低缴费年限。次月才按新标准发放。 | `continued_recalculate_iff`、`continued_article4_after_boundary` |
| 第 5 条 | 申请时未满最低缴费年限的，月标准仍按基础养老金办法，不因剩余 60 月而进入第 4 条重新核算。 | `initialRoute_article5_iff`、`continued_article5_no_switch` |

算例的最低缴费和实际累计缴费均为 180 月。参保人剩余 62 月时申请，同一笔待遇在剩余 61 月时按基础养老金办法，在剩余 60 月当月按基本养老金办法重新核算，并在剩余 59 月时按新标准发放。若首次申请就在剩余 60 月，直接适用第 3 条，并非对原待遇重新核算。模型只选计发办法，不计算待遇金额、调整比例、领取期限或停发时间。是否仍在领取由外部核定，不由剩余月数推出。这是规则核验，不登记为缺陷。[人社厅函〔2024〕177号第（四）、（十二）、（十四）项](https://rst.fujian.gov.cn/zw/zfxxgk/zfxxgkml/zyywgz/ldgx/202412/t20241231_6600888.htm) · [Lean 模型及算例](../CnLaw/Semantics/DisabilityAllowance.lean)

## 增值税法第12、13条的税率边界

[增值税法](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html)第10、12、13条与[实施条例](https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html)第10条；只处理两个已核定且不同的普通正税率。分别核算指不同适用税率的销售额，不是分开发票；主要业务由外部事实认定。 [模型边界 / Scope](vat-rate-edges.md)

## 普通正税率境内销项额的精确复算

在税率已核定、无附表额外扣除的正向一般项目中，精确复算人民币不含税销售额乘 6%、9% 或 13%。不核定商品归类、不规定舍入，也不把乘法结果直接写入 0B01。 [Lean](../CnLaw/Semantics/VatDomesticOutput.lean) · [模型边界 / Scope](vat-domestic-output.md)

## 增值税法第16、22条：已核定专票与主表 0B02

[增值税法](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html)第16、22条；[实施条例](https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html)第11条、第12条第1项；[税务总局公告2026年第24号](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5254020/content.html)附件2主表（六）及附列资料（二）正表。一般项目本期 0B02 为 2A00 税额减 2C01 税额。仅处理同一纳税人、同一适用所属期、金额为正且整分的境内非农产品专票；外部核实其归入 2A01、本期抵扣用途、一般项目资格、无跨期重复抵扣和资料完整，且其余 2A 税额与 2C01 确认均为零。不推定缺失为零，不处理红字、混合用途分摊或另行计算的 0B04 进项转出。 [Lean](../CnLaw/Semantics/VatInputCredit.lean) · `accepted_matches_form`、`accepted_no_duplicate_ids`、`rejected_iff`

## 民间借贷的借期内利息与逾期责任（第 24、28 条）

| 条款 | 核验规则 | Lean 模型 | 定理 |
|---|---|---|---|
| 《民间借贷司法解释》第24条 | 借期内未约定利息的，法院不支持付息请求。付息合意经解释仍不明时，双方均为自然人的，作同样处理；其余情形由法院结合合同和交易事实确定。已约定付息、只是计息单位或利率数额待查的，须另行认定。 | `RateAgreement`、`termInterest` | `termInterest_evidence_iff`、`termInterest_agreed_600` |
| 《民间借贷司法解释》第28条 | 自逾期还款之日起审查出借人的请求。约定了正的逾期利率时，模型转入第一款，须另行核对合同成立时四倍一年期 LPR 的上限；第二款在逾期利率未约定或约定不明时，区分参照逾期首日一年期 LPR 和沿用受保护的借期内利率。 | `overdueInterest`、`overdueInterestAt` | `overdueInterest_statutory_iff`、`overdueInterestAt_after_default`、`overdueInterest_agreement_regressions` |

先核实补充协议，解释借期内和逾期各自的约定。模型将明确仅限借期内的免息条款与逾期免息条款分别处理。若无逾期付息约定，前者仍允许出借人自逾期首日起主张参照当日一年期 LPR 的违约责任；明确约定逾期利率为零的，逾期利息按该约定免除。东阿法院的案例报道中，借条未载利息，文末法官提示另谈及约定无息借款；该提示供理解实务口径，现行利率依据见第二十八条。[《民法典》第676、680条](../corpus/civil_code_contracts.md) · [最高法公布的第24、28条](https://cicc.court.gov.cn/html/1/380/385/12844.html) · [东阿法院案例说明](https://www.sdcourt.gov.cn/lcdafy/370795/370801/44565375/index.html)

若经解释仍不能确定是否约定借期内付息，且没有可确定的逾期付息约定，已确认双方均为自然人时，模型参照逾期首日一年期 LPR。至少一方不是自然人，或身份待查时，先查明事实。若已明确约定借期内或逾期付息，只是不清楚说的是月利率还是年利率，则相应利率仍待认定。借期内正利率已查明、而逾期利率未约定或经解释仍不明时，沿用受合同成立时四倍一年期 LPR 限制的借期内利率。`overdueInterestAt` 分别按合同成立日和逾期首日查询报价，后续观察日只用于判断是否已经逾期。模型输出利率依据和起算日，金额还取决于本金和期间。[最高法网站《法答网精选答问》第三批问题一](https://www.court.gov.cn/zixun/xiangqing/428772.html) · [法答网关于逾期利率取值日的答疑（转载，问题 C2024120300095）](https://www.thepaper.cn/newsDetail_forward_33699075)

在长乐区法院 2022 年审理的一起案件中，两名自然人的欠条记载利息万分之十三，却未写明按日、月还是年计算。单凭欠条，`termInterestWithFinding` 和 `overdueInterestAtWithFinding` 均将该利率转交认定。法院将该约定认定为不明，对借期内利息请求不予支持。双方也没有约定逾期利率，法院依第二十八条第二款第一项自2022年7月2日起按年利率3.70%计付逾期利息。单独录入法院关于借期内利率的认定即可复核这两个结果。最高法2024年答疑指出，对自然人已经约定付息、只是计息单位不清的，可按交易习惯等证据认定利率。若查明了年利率，模型对其适用第二十五条上限。[长乐区法院一审判决（转载）](https://zh.wikisource.org/wiki/Special:PermanentLink/7725034) · [最高法2024年法答网答疑，问题一](https://www.court.gov.cn/zixun/xiangqing/428772.html) [两案复测脚本](../scripts/judgments/private_lending.lean)


## 《保险法》第五十六条：财产保险中的重复保险

本模型适用于普通财产保险。依《保险法》第一百八十二条，海上保险优先适用《海商法》的有关规定，另行审查。依第五十六条第四款，应查明至少有两份分别与不同保险人订立的有效合同，承保同一标的、同一保险利益及同一事故，且相应保险金额总和**超过**保险价值。模型保留各合同的投保人，另行记录事故发生时就重合标的享有保险利益的人及其利益基础。两者须逐单查证。若一单保货主的所有权利益、另一单仅保承运人的责任利益，即使货物和事故相同，两单也不构成重复保险。其余条件可能满足而保险利益待查时，暂缓认定。[第五十六条原文](../corpus/insurance_law_2015_article_56.md) · [《保险法》第十二、四十八条](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5211796/content.html)

上海金融法院审理的一起工程设备搬运案中，业主和搬运商分别投保，两单都将业主列为被保险人。法院查明，两单对本次事故中同一套传输腔室均足额承保业主的所有权利益，认定构成重复保险。02M保单有六家共保人，仍只计一份合同。055保单是另一份，计入后共两份。仅取02M首席保险人承保的设备价值的30%，加上055唯一保险人承保的100%，已知保额就达到设备价值的130%，足以核实超额。结算复核所用的保险人名册不完整，结果待核。法院对这套设备按每份合同各半分摊。法院另按合同免赔率和已付赔款确定保险人之间的摊赔额，模型对此不作自动核算。[上海金融法院二审判决](https://www.hshfy.sh.cn/shfy/web/flws_view.jsp?pa=adGFoPaOoMjAyNaOpu6Y3NMPx1tUxNDe6xSZ3c3hoPTIPdcssz)

逐单核实权益人及权益依据后填入 `Risk.interest`，任一待查时填 `none`。`Portfolio.policyCount` 单独记录重合范围内不同有效合同的份数。一份合同由多家共保人共同承保时只计一份；份数待查时填 `none`。

核实属于同一风险的已知保额小计若已超过保险价值，即可确认超额。小计未超过时，须查齐才可排除超额。模型待全部承保人（含未被索赔者）查齐后，再以完整分母计算份额。已知名单不全、完整性不明、适用制度或承保事实待查，均暂缓结算。完整名单的总额等于保险价值时不构成重复保险。

依2026年5月1日起施行的《海商法》第二百五十一条，除合同另有约定外，被保险人可以向任何保险人索赔，合计受偿以标的受损价值为限；保险人支付超过其按保额比例应负担的金额时，可以向未足额负担者追偿。[《海商法》第二百五十一条](https://www.ssf.gov.cn/portal/rootfiles/2025/12/10/1767095839072960-1767095839080717.pdf#page=71)

应先逐份按第五十五条等规定查明有效保额，再将同一保险人的同一风险保额归并为一行。模型不将归并数自动截断至保险价值。保险人编号重复、保额为零，或保险价值为零却录入正的有效保额，须纠正数据。第二款的上限约束各保险人**合计赔款**，合同另有分摊约定时也适用。总赔款已核定且未超过保险价值，有适用的约定则依约分摊，否则各保险人按其有效保额占全部有效保额的比例承担。应赔总额或适用的条款待查时不出具分摊额。第一款的通知义务和第三款赋予投保人就超额部分请求各保险人按比例返还保险费的权利另行处理。[模型与定理](../CnLaw/Semantics/DoubleInsurance.lean)

保险价值100万元，保额分别为80万元和40万元，已核定应赔60万元时，法定分摊额分别为40万元和20万元。第二份保额降至20万元时，合计恰等于保险价值。 `two_insurer_awards` 与 `definition_boundaries` 核验上述两例。 `statutory_conserves` 证明任意数量保险人的分摊额合计等于已核定应赔总额。 `fractional_fen` 核验一分钱由两家等额承保的保险人分摊时，各负担精确的二分之一分，尚未作支付取整。

## 法学复核后如何验证一个具体结论

先确定待比较的事实、日期、适用地区和需要由有权机关确认的条件。`Candidate.eligibleAt` 同时检查候选解释的复核状态、依据的生效区间及对该案的适用性。`ConclusionAt` 要求至少有一条可适用的解释，并检查**所有**这类解释对该案是否给出同一结论。适用面只覆盖一部分案件的地方规则或特别规则，也会参与它所覆盖的个案。

首个实际回归来自公司法 #160、#169。模型按登记机关办理变更登记的日期选取材料规范。该日期与股东会作出决议的日期可以不同。对 2026 年 5 月 1 日前办理的登记，这组候选保留待查。自该日起，用同一组候选可复验扣除失权股权后的表决结果，章程另有规定时沿用已核实的章程输入。核验的是给定依据与事实下的表决条件。[公司法证明](../CnLaw/Semantics/CompanyLaw.lean) · [通用比较](../CnLaw/Kernel/Interpretation.lean) [总局通知第二部分第（一）项](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/djzcj/art/2026/art_3321d681741f48cfa3a8e6ef4b15cccd.html) · [附件二第 9 页](https://www.samr.gov.cn/cms_files/filemanager/1647978232/attach/20261/b16a7109d54e4cf6aff0a2b893ef6fc7.pdf#page=9)

## 单位未依法缴纳工伤保险费时的基金先行支付

| 条款 | 核验规则 | Lean 定义与定理 |
|---|---|---|
| 《社会保险法》第 41 条第 1 款、办法第 6 条 | 已认定工伤且单位未依法缴费，单位先依法支付待遇，不以书面申请或催告为前提。先行支付申请由职工或其近亲属持认定决定书及有关材料书面提出，并符合第 6 条第 2 款四项情形之一。是否符合由经办核实，不把仲裁或诉讼设为共同前提。 | `employerDuty`、`employer_duty_iff`、`application_boundaries` |
| 办法第 7–8 条 | 经办机构收到合格申请后应在 3 个工作日内发书面催告，要求单位在 5 个工作日内核实并依法支付，并告知先行支付后的偿还责任。期限届满未按时足额支付，基金仅先行支付核定基金项目中仍未支付的金额，不垫付单位专属项目。 | `notice_boundaries`、`payment_window_boundary`、`advance_due_iff`、`no_duplicate_or_zero_advance` |
| 《社会保险法》第 41 条第 2 款、办法第 7 条与第 13 条 | 实际先行支付后，单位负偿还义务，经办机构应责令其在 10 日内偿还。单位逾期未偿的，可依法按第 63 条追偿。模型输出责令单位在 10 日内偿还实际先行支付金额的分支，不表示已经责令、执行或追回。 | `assessRepayment`、`disbursement_unconfirmed_or_zero`、`repayment_principal_iff` |

复用 2018 年 12 月 29 日修正生效的《社会保险法》。办法原自 2011 年 7 月 1 日施行，本库收录人社部令第 38 号自 2018 年 12 月 14 日修订生效的第 1–18 条正文。该决定改动办法第 4 条，未改动第 6–8 条。第 8 条所涉项目以依法核定结果为输入，参照《社会保险法》第 38、39 条及《工伤保险条例》的待遇规则，不由模型自行分类或计价。[法律语料](../corpus/social_insurance_law.md) · [办法语料](../corpus/social_insurance_fund_advance_measures.md) · [国家税务总局修订文本](https://fgk.chinatax.gov.cn/zcfgk/c100013/c5192939/content.html) · [人社部第 38 号令](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201901/t20190103_780736.html) · [《工伤保险条例》](https://www.court.gov.cn/shenpan/xiangqing/2182.html)

模型在同批基金项目尚未先行支付时，按整数分记录原核定额及单位实付中逐项目核实可冲抵该项待遇的金额合计。同批内一项的超付不得径行抵另一项欠付，实付归属或单项超付的处理未核实则待核。其他所需事实缺失或合计冲抵额超过核定额时也待核。催告以经核实可据以计算期限的书面催告为前提，只比较已完整届满的付款工作日，不自行推算送达、节假日或催告迟发的后果。模型不处理第三人致伤、工伤认定期限、补缴后的新发生费用、跨基金结算、迟延受偿后的退款或实际追偿执行。[模型与定理](../CnLaw/Semantics/WorkInjuryFundAdvance.lean) · [认领 #374](https://github.com/lean-cn-law/lean-cn-law/issues/374)

验收例中，已认定工伤、已收到合格申请，核定基金项目为 6,000 元。单位在催告期限内足额支付，基金不重复支付。到期且在首次先行支付前仍分文未付，基金应先行支付 6,000 元。实际支付后，经办机构才应责令单位在 10 日内偿还 6,000 元。若只差 1 分，且该差额已归入同一批基金项目，到期仅先行支付 1 分。`acceptance_examples` 和 `one_fen_shortfall` 核验这些边界。

## 重新就业后再次失业的失业保险金期限

| 条款 | 核验规则 | Lean 定义与定理 |
|---|---|---|
| 《社会保险法》第 45 条 | 本轮新增资格要求重新计算的缴费满 12 月、非因本人意愿中断就业、已登记且有求职要求。 | `assess`、`eligibility_missing`、`eligibility_failed` |
| 《社会保险法》第 46 条、《失业保险条例》第 17 条 | 本轮缴费满 12／60／120 月分别进入 12／18／24 月国家上限档。核定新增不是上限本身。以本轮实际核定月数和旧余额相加，满 24 月按 24 月计。 | `nationalCeiling_tiers`、`nationalCeiling_monotone`、`new_award_exact`、`combinedMonths_boundary` |
| 《社会保险法》第 51 条第 1 项、《失业保险金申领发放办法》第 15 条第 2 项 | 领金期间重新就业时停止当期支付，但不注销前次应领未领余额。就业不满一年又失业且本轮缴费也不足一年时，经核实可续领旧余额，没有本轮新增。 | `balanceOnReemployment_some_iff`、`short_reemployment_exact`、`short_route_needs_review` |

语料分别锁定 2018 年 12 月 29 日修正生效的《社会保险法》、1999 年 1 月 22 日公布施行的《失业保险条例》、2024 年 6 月 14 日第三次修订生效的《失业保险金申领发放办法》。办法语料收录第 1 至 30 条正文，不含申领表和附录转引。第 46 条规定合并计算，第 17 条和办法第 15 条第 2 项用的是允许合并的表述。模型按第 46 条处理已核实的合并资格和月数，不把下位规范的表述建模为任意拒绝合并的权力。[法律语料](../corpus/social_insurance_law.md) · [全国人大常委会公报](https://wb.flk.npc.gov.cn/flfg/PDF/83b885a4998e4f34a6a8769abff572d2.pdf#page=1) · [条例语料](../corpus/unemployment_insurance_regulation.md) · [办法语料](../corpus/unemployment_benefit_measures.md) · [人社部第 15 条](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202406/P020240618570561406526.pdf#page=5)

模型用整数月分别记录本轮缴费、前次应领未领余额、本轮实际核定新增，以及短期续领所需的再就业时长。国家上限不替代地方核定。例如北京满一年不足两年的期限为 3 个月，低于国家 12 个月上限。短期续领路径沿用非自愿失业、登记和求职的已核实事实，不要求填入新增核定；不把缴费不足 12 月单独视为满足就业不足一年的证据。所需事实缺失或旧余额超过 24 月时待核。新增路径上，核定缺失、为零或超出国家档位时待核。短期路径接受录入零月，但录入正的新增核定与缴费不足 12 月不相容，仍须待核。已知不满足模型的支付条件不表示旧余额灭失。模型不处理地方核定公式、申请受理顺序、给付金额或临近退休延长待遇。[北京第 17 条](https://www.beijing.gov.cn/gongkai/zfxxgk/zc/gz/202112/t20211218_2564328.html) · [江门人社续领说明](https://www.jiangmen.gov.cn/bmpd/jmsrlzyhshbzj/zwgk/gzdt/content/post_3153045.html) · [人社厅发〔2024〕60 号第二、三部分](https://fgk.chinatax.gov.cn/zcfgk/c100013/c5237784/content.html)

本轮缴费应填经办核实后可计入的月数，而不是原始在职记录。跨省转移接续、留存缴费或视同缴费须依适用规则先核实，模型不推算这些折算或累计结果。[人社厅发〔2021〕85 号第一条第（三）项](https://chinajob.mohrss.gov.cn/h5/c/2021-12-29/337253.shtml)

机检算例不涉及上述调整。原核定 12 月、已领 5 月，领金期间重新就业并缴费 11 月后再次非自愿失业，登记和求职已核实，新增为 0、可续领 7 月。本轮缴费满 60 月且实际核定新增 18 月时，旧余额 6 月恰好到顶，7 月触发截断，两者合并后均可领 24 月。封顶只确定本次合计可领期限，不决定截去的月数归属于哪一部分。[Lean 模型和算例](../CnLaw/Semantics/UnemploymentBenefitDuration.lean)

## 港澳台受雇人员的分险种参保选择

[《香港澳门台湾居民在内地（大陆）参加社会保险暂行办法》](https://www.nhsa.gov.cn/art/2019/11/30/art_104_6466.html)（人力资源社会保障部、国家医疗保障局令第41号，2019年11月29日公布，依第十五条自2020年1月1日起施行）。[Lean 模型](../CnLaw/Semantics/HmtEmployeeInsurance.lean)按该版本核验。

- 第一条、第二条第一款。香港、澳门特别行政区居民中的中国公民和台湾地区居民，由在内地（大陆）依法注册或者登记的用人单位依法聘用、招用，原则上应参加五险。任一范围条件明确不符即退出本路径，无明确不符但资料不全则待核（`excluded`、`scope_pending`）。
- 第十二条。在上述范围内，有适用于所问事项的具体安排，按相关规定办理。是否适用尚未查明则待核（`arrangement_priority`）。
- 第十一条。无适用具体安排时，已在当地参保、继续保留关系、持相关授权机构出具的证明，本人可选择不参加职工基本养老保险和失业保险。模型将本人行使选择与资格事实分开（`mayOmit_iff`）。上述任一项明确为否，包括本人选择继续参保，五险均应参加（`all_required`、`terminated`）。无明确否定但信息不全时，两险待核（`election_pending`）。职工基本医疗保险、工伤保险和生育保险始终应参加（`three_required`）。

仅核验两险一并选择的情形，不推断能否单独选择其中一险，不鉴定证明真伪，不分配缴费份额，不覆盖第二条其他参保路径。

## 非因工死亡遗属待遇的五年门槛

《企业职工基本养老保险遗属待遇暂行办法》由人力资源社会保障部、财政部以人社部发〔2021〕18 号于 2021 年 2 月 26 日印发，自 2021 年 9 月 1 日起施行。语料收录第 1–10 条正文，不纳入吉林省转发通知。模型以第 2、3 条的一次性待遇和第 10 条的施行边界为前提，只复算已核实适用本办法的在职参保人员（含灵活就业等个人参保）因病或非因工死亡时的金额。退休人员、工亡待遇、旧案过渡、待遇地、申领资格及养老保险个人账户余额继承均不在模型内。[仓内语料](../corpus/enterprise_pension_survivor_measures.md) · [吉林省政府官方附件](https://xxgk.jl.gov.cn/PDFfile/202111/8305102.pdf#page=2) · [印发通知转载](https://www.xjnlk.gov.cn/xjnlk/c114584/202607/8a58d875e1794183b8c80c41851e89a9.shtml)

| 法条 | 模型边界 | 公开定理 |
|---|---|---|
| 第 4 条 | 以死亡时本省上一年度城镇居民月人均可支配收入为基数，名义丧葬补助金为基数的 2 倍。 | `assessment_nominal` |
| 第 5 条第（一）项及末款 | 缴费含已核定的实际和视同缴费月数。未满 60 月发 3 个月，60–119 月发 6 个月，120–180 月发 9 个月。超过 180 月时，每多缴 1 个月增加 1/12 个计发月，满 360 月达到抚恤金 24 个月上限。 | `pension_tiers`、`pension_extra_month`、`pension_max_iff` |
| 第 6 条 | 未满 60 月时，按两项名义合计与法定个人缴费额取较小值。个人参保以计入个人账户的缴费部分为限，不是账户余额。满 60 月不再读取该项上限。不推断封顶后各项实发金额。 | `assess_under_five`、`cap_boundary`、`assess_at_least_five`、`five_year_boundary` |

金额输入为整数分；不足整年的增量按精确比例计算，金额结果以 1/12 分为单位。甘肃省白银市平川区人社局公布的在职算例采用不足整年按月除以 12 的比例，吉林省在职对照表说明第 3 项另注明保留两位小数。本模型保留取整前精确值，不代替属地经办的取整或认定。人社厅函〔2023〕61 号的未转移跨省缴费经办事项，参见粤人社规〔2024〕17 号第 42 条，模型直接使用已核定的月数和金额。适用范围未确认、月数或有效基数缺失、基数为零，或不足五年却缺少个人缴费上限时，返回待核而不是零待遇。核实的零上限与缺失上限分开处理。[平川区按月折算算例](https://www.bypc.gov.cn/zfxxgk/bmdwxzjd/bmdw/qrsj/fdzdgknr/sbxx/art/2023/art_56994cf44f0a4ebfbab0539a0393335f.html) · [吉林在职对照表说明第 3、4 项](https://xxgk.jl.gov.cn/zcbm/fgw_97992/xxgkmlqy/202112/P020211214573626762650.pdf#page=2) · [广东经办规程第 42 条](https://www.jiangmen.gov.cn/jmshbj/gkmlpt/content/3/3170/post_3170813.html)

**机检算例。** 月计发基数 4,000 元，个人累计缴费 12,000 元。59 个月的名义合计为 20,000 元，封顶后合计 12,000 元。满 60 个月时，丧葬补助金 8,000 元，抚恤金 24,000 元，合计 32,000 元，不受 12,000 元缴费额限制。在固定正基数下，第 59 到第 60 个月必然增加合计待遇。这是明文制度阶梯的规则核验，未认定为立法缺陷。[Lean 模型与定理](../CnLaw/Semantics/NonWorkDeathSurvivorBenefits.lean) · [认领 #314](https://github.com/lean-cn-law/lean-cn-law/issues/314)

## 工亡抚恤金首次核定的地区差异

[#171](https://github.com/lean-cn-law/lean-cn-law/issues/171) 给出了同一家庭在不同地区的分配差异。模型限定于资格、经办地、适用版本和计发基数均已核定的配偶及普通受供养子女，且初算到达或超过全国上限。按全国条例的普通比例初算，配偶占 40%，其他亲属每人占 30%。[《工伤保险条例》第 39 条](https://www.court.gov.cn/shenpan/xiangqing/2182.html)

| 首次核定口径 | 月基数 13,000 元，配偶及三名子女 |
| --- | --- |
| 广东按比例压缩 | 配偶 4,000 元，每名子女 3,000 元 |
| 山西平均扣减超额 | 配偶 4,225 元，每名子女 2,925 元 |
| 陕西先核配偶，其余均分 | 配偶 5,200 元，每名子女 2,600 元 |

三种算法均以精确分数计算，证明一名配偶与至少两名子女的适用场景下总额守恒。只有两名子女时，三地算例均回到 5,200、3,900、3,900 元。用 `ConclusionAt` 比较时，地区未知则保留待查。该结果用于复核经办口径的差异。地方规则的授权范围及分数尾差的实际处理仍是法学复核事项。[广东第 152 条及第 210 条](https://www.shantou.gov.cn/stsshbxjj/zwgk/sbzc/gfxwj/content/post_2455534.html) · [山西第五部分第（三）项](https://rst.shanxi.gov.cn/zwyw/zcfg/bmwj/202301/t20230131_7894880.shtml) · [陕西第 80 条](https://www.shaanxi.gov.cn/zfxxgk/zfgb/2025/d4q/202504/P020250424578720819580.pdf#page=34) · [印发日期](https://www.shaanxi.gov.cn/zfxxgk/zfgb/2025/d4q/202504/P020250424578720819580.pdf#page=18) · [施行条款（第 165 条）](https://www.shaanxi.gov.cn/zfxxgk/zfgb/2025/d4q/202504/P020250424578720819580.pdf#page=46) · [Lean 证明](../CnLaw/Semantics/SurvivorPension.lean)

## 债权转让后的抵销依据

《民法典》第 549 条第（一）项同时检查两项事实。债务人接到转让通知时已对让与人享有债权，且该债权先于或同时于转让债权到期，才具备该项依据。第（二）项以两笔债权产生于同一合同为独立依据。模型输入已经核定的有效转让、通知送达及两笔债权的存在，两笔债权的到期时点采用同一时间轴。一般抵销要件及行使抵销通知的效力另按第 568 条和合同编通则解释第 55 条等规定核实。[《民法典》第 549、568 条](https://www.court.gov.cn/zixun/xiangqing/233181.html) · [合同编通则解释第 55 条](https://www.court.gov.cn/zixun/xiangqing/419382.html)

在 `maturity_boundary_example` 中，债务人接到转让通知时已持有反向债权，转让债权在第 10 日到期。两笔债权产生于不同合同时，反向债权第 10 日同一时点到期便具备第（一）项依据，第 11 日到期则两项依据均不成立。保持第 11 日，核实两笔债权来自同一合同后即具备第（二）项依据。全称定理验证任一项成立即可支持、两项均被排除才作否定、其余情形留待核验。[Lean 模型](../CnLaw/Semantics/AssignedClaimSetoff.lean) · [认领 #386](https://github.com/lean-cn-law/lean-cn-law/issues/386)

## 夫妻共同债务的认定与排除

模型核验第三人主张夫妻共同债务时《民法典》第 1064 条两款与《最高人民法院关于适用〈中华人民共和国民法典〉婚姻家庭编的解释（一）》（法释〔2020〕22 号）第 34 条两款的衔接。两份文本均自 2021 年 1 月 1 日施行。[《民法典》第 1064 条](https://www.court.gov.cn/zixun/xiangqing/233181.html) · [婚姻家庭编解释（一）第 34 条](https://www.court.gov.cn/fabu/xiangqing/282071.html)

| 已认定的事实 | 核验结果 |
| --- | --- |
| 双方共同签名、一方事后追认或其他共同意思表示 | 第 1064 条第 1 款的共同意思表示分支具备认定依据 |
| 婚内以个人名义为家庭日常生活需要举债 | 第 1064 条第 1 款的日常生活需要分支具备认定依据 |
| 婚内个人名义举债超出家庭日常生活需要 | 当且仅当债权人证明用于夫妻共同生活、共同生产经营或基于双方共同意思表示，才具备共同债务认定依据 |
| 一方与第三人串通虚构债务，或一方从事违法犯罪活动中所负债务 | 第 34 条对应的排除情形成立时，第三人的共同债务请求不受支持 |

第 1064 条第 2 款的三项事由各自记录已证明、核验结束未证明或待核验。任一项已证明即具备共同债务认定依据。三项均核验结束且均未证明时，依据不足。没有已证明的事由且至少一项待核验时，结果仍为待核验。三条全称定理覆盖这三种结论与全部证据组合。

`joint_business_evidence_pending_boundary` 复算同一笔婚内个人名义举借、已认定超出日常生活需要的债务。共同生活用途和共同意思表示均已核验且未证明时，共同生产经营用途从待核验变为已证明，结果由待核验变为具备认定依据。`art34_ground_controls` 核验第 34 条任一排除情形优先于所有第 1064 条分支，包括证据待核验的分支。家庭日常生活需要范围或第 34 条的审查尚待认定时，模型保留对应的未决状态。适用范围为共同债务资格，基础债务的效力和具体清偿责任须另行认定。[Lean 模型](../CnLaw/Semantics/SpousalJointDebt.lean) · [认领 #235](https://github.com/lean-cn-law/lean-cn-law/issues/235)

## 第三人致伤与工伤保险待遇

法释〔2014〕9号自2014年9月1日起施行。第八条处理职工因第三人原因受伤后，职工或者其近亲属有关工伤认定与待遇的请求。模型以致伤原因、诉讼经过、收款和医疗费归属的查明结果为输入。[最高人民法院公布文本](https://www.court.gov.cn/fabu/xiangqing/6775.html) · [归档条文](../corpus/work_injury_admin_interp.md) · [模型与定理](../CnLaw/Semantics/ThirdPartyWorkInjury.lean)

| 款次 | 审查问题 | 法律后果 |
|---|---|---|
| 第一款 | 行政部门是否以职工或其近亲属已起诉第三人或已获民事赔偿为由，不予受理申请或不予认定工伤？ | 所称事实属实，该理由依法不足；查明不实，理由与证据矛盾；尚未查明，需补充证据。确属其他理由时另行审查。工伤认定仍须审查其他要件。 |
| 第二款 | 行政部门已作出工伤认定，职工或其近亲属是否起诉请求经办机构支付待遇？ | 查明未起诉第三人**或者**尚未获得民事赔偿，法院即应支持请求。若两项均待查，或已起诉并获赔，该款本身不能确定请求结果。待遇项目与金额另行核定。 |
| 第三款 | 经办机构是否以职工或其近亲属已起诉致伤第三人为由拒付工伤待遇？ | 确已起诉，法院不支持该理由，第三人已实际支付的医疗费用除外；查明未起诉，理由与事实矛盾；起诉情况不明，待查。其他拒付理由另行审查。 |

例如，第三人或代其付款的保险人直接向医院支付4,000元，凭证能核对到职工的同一笔1万元账单，第三款例外就覆盖4,000元，余下6,000元仍须按待遇条件核验。医院收款本身不能确定职工或近亲属已获民事赔偿。有赔偿判决且查明该账单尚未支付时，例外金额为零。实付或款项归属不明、归入该笔费用的金额超过账单时，须核对证据。其他损失的赔款不计入该笔医疗费。

两件公开裁判说明第三款的适用边界。枣庄案判令经办机构在60日内审核并支付，公开报道未列出实付款如何分配到各笔账单。金川案的经办机构因已获民事赔偿而扣减伤残待遇，该扣减理由须另行审查。判例脚本分别核对这两项边界。[判例回放与来源](../scripts/judgments/third_party_work_injury.lean)

## 固定期限劳动合同的试用期上限与超期赔偿

模型复用 `maxProbationMonths` 核验《劳动合同法》2012 年修正本第 19 条第 1 款的试用期上限。依第 83 条，按实际履行的超期整月数乘以试用期满月工资计算赔偿，金额以整数分表示。适用场景为同一单位的全日制固定期限劳动合同，合同期限与首次试用期均已分别约定，期限和实际履行期间均已核定为整月。实际履行超过约定试用期或合同期限、合同期限或工资基数缺乏正值时，计算结果保留待核。[《劳动合同法》第 19、83 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html-0)

| 合同期限 | 约定试用期 | 已履行试用期 | 法定上限 | 第 83 条赔偿金 |
| --- | ---: | ---: | ---: | ---: |
| 11 个月 | 2 个月 | 2 个月 | 1 个月 | 8,000 元 |
| 12 个月 | 2 个月 | 2 个月 | 2 个月 | 0 元 |
| 11 个月 | 2 个月 | 1 个月 | 1 个月 | 0 元 |

三个算例的试用期满月工资均已核定为 8,000 元。`art83_compensation_exact` 核验精确金额，`art83_zero_iff` 证明有效输入下，实际履行恰好达到或低于法定上限时金额为零。`art83_unperformed_agreement_irrelevant` 证明实际履行量相同、均未超出各自约定时，只改变约定的试用期时长不改变赔偿。期限、工资基数和实际履行事实由外部核定。[Lean 模型](../CnLaw/Semantics/ProbationOverrun.lean) · [认领 #330](https://github.com/lean-cn-law/lean-cn-law/issues/330)

## 企业职工同年度换单位的年休假折算

《职工带薪年休假条例》（国务院令第514号，2008年1月1日起施行）第3条设定5、10、15天档。《企业职工带薪年休假实施办法》（人力资源和社会保障部令第1号，2008年9月18日起施行）第5条以新单位当年剩余日历天数折算可休天数，第12条以原单位当年已过日历天数折算并扣减已安排天数，计算离职未休年休假的计薪天数。两条均以365为分母并舍去不满整天的部分。第12条第3款保留已安排的超额天数，第13条保留较高标准。`termination_pay_exact` 验证先扣减再取整的精确算式，`termination_pay_zero_iff` 和 `termination_accounted_days` 核验零结算及已安排天数的边界。[《条例》](../corpus/annual_leave_regulation.md) · [《实施办法》](../corpus/annual_leave_measures.md) · [模型与定理](../CnLaw/Semantics/AnnualLeave.lean)

`five_day_band_split` 核验平年、全年连续就业、年内只换一次单位、全年处于5天档的每个切分点。原单位日历日数为73、146、219或292时，两段折算整天数之和为5，其余切分点为4。原单位工作151天并已休2天时，离职时另付工资报酬的计薪天数为0。新单位的214天折算为2天，安排并休完这2天时，全年实际休4天。实际休假天数须依据安排与休假记录判断。[验收线索 #170](https://github.com/lean-cn-law/lean-cn-law/issues/170)

人社厅函〔2009〕149号释明跨单位连续工作资格和累计工作时间。芜湖人社问答和中国就业网刊载的北仑仲裁案例分别说明资格与折算，但在2026年12月11日核对的这几份材料中未见同年度跨单位承接小数余量的规则。一天差额在此作为算术边界记录，补休或付款责任及其法学定性仍待复核。[人社部复函（江苏人社厅转发）](https://jshrss.jiangsu.gov.cn/art/2009/11/19/art_77279_9074962.html) · [芜湖人社问答](https://rsj.wuhu.gov.cn/ztzl/rsfy/8467328.html) · [中国就业网案例](https://chinajob.mohrss.gov.cn/c/2021-11-09/329686.shtml)

## 跨省就业后的基本养老金领取地

《城镇企业职工基本养老保险关系转移接续暂行办法》（国办发〔2009〕66号）自2010年1月1日起施行。第五条区分基本养老保险关系的转移与临时缴费账户的设立，第六条用于确定已达到待遇领取条件的参保人的省级待遇领取地。[政府公布文本](https://www.beijing.gov.cn/zhengce/gwywj/201001/t20100101_781119.html) · [锁定语料](../corpus/pension_transfer_measures.md) · [Lean 模型](../CnLaw/Semantics/PensionBenefitLocation.lean) · [#301](https://github.com/lean-cn-law/lean-cn-law/issues/301)

| 条款 | 核验规则 | Lean 定理 |
|---|---|---|
| 第五条第（一）至（三）项 | 返回户籍地就业参保，或者已核实符合批准调动例外，均转移关系。对在非户籍地新参保且适用年龄规则的人员，男满50周岁或女满40周岁时，基本关系留在原参保地，新地只设临时账户。未满相应年龄则转移关系。 | `placement_at_household`、`placement_for_approved_transfer`、`placement_retains_iff`、`placement_age_boundary`、`temporary_keeps_original`、`transfer_moves_relationship` |
| 第六条第（一）项 | 基本关系在户籍地，由户籍地办理，不以当地满120个月为条件。 | `resolve_household` |
| 第六条第（二）项 | 基本关系不在户籍地，且当前关系所在地累计缴费满120个月，由当前关系所在地办理。 | `resolve_current`、`current_119_120` |
| 第六条第（三）项 | 当前关系在非户籍地且当地不满120个月，按时间由近及远查找第一个累计满120个月的原参保省份。 | `resolve_former_iff`、`abc_chooses_b_then_c` |
| 第六条第（四）项 | 当前关系在非户籍地且所有候选省份均不满120个月，归集到户籍地，即使户籍地没有参保记录。 | `resolve_fallback_iff`、`resolve_empty_history` |
| 人社部发〔2010〕70号附件第四点 | 已核实没有一般关系且至少有一个临时缴费账户的，由户籍地归集归并，并在办理转入手续时登记参保信息。一般关系状况待查时不得走此分支。 | `resolveBenefit_temporaryOnly`、`resolveBenefit_unverified_relationship` |
| 同附件第五点 | 达到待遇领取条件后、办理手续前迁户籍，按达到领取条件的年龄时点的户籍确定。该户籍待查时不能以办理时户籍替代。 | `resolveBenefit_ignores_filing_household`、`resolveBenefit_missing_eligibility_household` |

**输入与适用范围。** 第五条只核验一次已查实的跨省就业参保对现有基本关系的影响，使用该次参保时已核实的户籍和年龄。非户籍目的地限于没有既存一般关系的新参保。第六条入口 `resolveBenefit` 接受已核实的当前一般关系和完整的原一般参保地清单，或已核实只有临时账户的状态。每省一条累计缴费月数记录，原参保省份按末次一般参保先后由近及远排列。只有临时账户的省份不参加普通顺位排序。临时账户存续期间迁入建账地的，按附件第五点从迁入次月起转换为基本养老保险关系，输入前须查明转换是否已生效。资格未确认、资格年龄时点户籍待查、关系状态不明或普通路径省份重复均不出具结果，不等于法定拒付。

缴费月数含依法计入当地的视同缴费月数，模型不核定归属、清理重复缴费或计算待遇金额。附件第七点的过渡情形另行办理：在2010年1月1日前已办理转移、此后未再因跨省流动就业转移基本关系的，由当前关系所在地办理，不套用上述普通顺位。模型也不判定退休资格、继续缴费地或经办流程。与人社部规〔2016〕5号不一致的规定，以该通知为准（第九部分）。其第一、三、八部分分别细化视同缴费归属、临时账户管理、户籍地归集责任。[2010年意见官方文本](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201009/t20100926_781284.html) · [锁定语料](../corpus/pension_transfer_opinions.md) · [2016年人社部通知](https://www.beijing.gov.cn/zhengce/zhengcefagui/201905/t20190522_59694.html)

**算例。** 非户籍地 A、B、C 先后累计缴费180、120、119个月，当前一般关系在 C，选最近满120个月的 B，而非缴费最多的 A。C 增加1个月至120个月，改选 C。这是顺位和法定门槛的核验，不记作漏洞。

**评审回归。** 已满足领取条件且 B、C 两地均只有临时账户的，归集到户籍地 H（`temporaryOnlyExample_chooses_h`）。若资格年龄时点的户籍在 H，办理前迁入 C，当前一般关系在 C 且仅119个月、原 B 有120个月，仍选 B（`movedHouseholdExample_chooses_b`）。

## 港澳台居民跨省职工养老保险待遇领取地

[《香港澳门台湾居民在内地（大陆）参加社会保险暂行办法》](https://www.nhsa.gov.cn/art/2019/11/30/art_104_6466.html)（人力资源社会保障部、国家医保局令第41号，2019年11月29日公布，2020年1月1日起施行）第八条第一、二款及第十二条。[Lean 模型](../CnLaw/Semantics/HmtPensionLocation.lean) · [#726](https://github.com/lean-cn-law/lean-cn-law/issues/726)

限第一条所指港澳居民中的中国公民和台湾地区居民，已参加职工基本养老保险且跨省流动就业。第十一条所涉免参保情形须先核实。第八条第二款要求跨省流动就业时转移关系。企业职工不适用临时缴费账户规定。模型只判定待遇领取地及已领后的转移限制，不处理转移流程、医保或第三款的继续缴费地。

| 条款 | 判定 | 定理 |
|---|---|---|
| 第十二条 | 适用具体安排时转按相关规定，是否适用待查时暂停 | `arrangement_priority` |
| 第八条第一款 | 无适用安排且已经领取养老保险待遇，不再办理基本养老保险关系转移接续 | `after_receipt` |
| 第八条第二款 | 达到待遇领取条件时，现关系地满120个月就在当地办理。否则转回最近一个满120个月的参保地办理 | `current_priority`、`latest_previous`、`ten_year_boundary` |
| 第八条第二款 | 各地均不足120个月，最长者归集关系和相应资金、办理并支付。并列时取其中末次参保最晚者 | `all_short`、`unique_last_longest`、`tied_eight_years` |

`resolveClaim` 以外部核实的待遇资格和完整记录为前提。每省汇总一次有效缴费月数，按末次参保由近到远排列，现关系地另行指定。仅在各地均不足十年时，归集地之前的记录必须严格更短，之后可并列。资格未确认或未达到、记录缺失、少于两省、省份重复、零月或现关系记录不匹配均不选址（`pending_or_missing`、`invalid_history`）。这是输入范围限制，不代表拒付。

## 代位权的请求范围与实际受偿

《民法典》第 535–537 条与合同编通则解释第 33、34、37 条分别决定何时可以向法院主张、什么权利可以主张、应向谁履行。第 33 条的条件允许法院认定怠于行使。已核准的生活必需费用从劳动报酬中扣除，恰好等额时没有超额部分。债权未到期时，时效将届满可请求向债务人履行，未及时申报破产债权时可向管理人申报。必要费用由债务人负担，相对人的抗辩需先处理。法院认定普通代位权成立后，由债务人的相对人向债权人履行；债权人接受履行后，两层债权债务在受领范围内相应终止。两层债权为 8 万、5 万元，实际收取 3 万元后分别余 5 万、2 万元。债务人破产或相关权利受保全、执行时转入相应程序。生活必需费用包括债务人及其所扶养家属所需。每次按同一裁判时点的两层余额和该裁判下累计受领额重算，累计受领不能超过获判额。两名债权人对同一债务人分别有 6 万、4 万元到期债权，分别起诉同一被告，法院可以合并审理。债务人对该被告可代位的债权为 5 万元，除法律另有规定外按比例分为 3 万元和 2 万元。金额用分，份额保留精确分母。《民法典》自 2021 年 1 月 1 日施行。通则解释第 69 条规定，该法施行后发生的法律事实引起的案件，在解释于 2023 年 12 月 5 日施行后尚未终审的适用该解释，此前已终审案件的再审另按该条排除。 [民法典](https://www.court.gov.cn/zixun/xiangqing/233181.html) · [合同编通则解释](https://cicc.court.gov.cn/html/1/380/385/12835.html) · [模型](../CnLaw/Semantics/CreditorSubrogation.lean)

## 合同提存的成立、领取与取回

第570条要求难以履行且具备法定事由，包括无正当理由拒绝受领、债权人下落不明、死亡后未确定继承人或遗产管理人、丧失民事行为能力后未确定监护人，以及法律规定的其他情形。不适于提存或费用过高时，可以依法变价提存。第571条以原物或依法变价所得交付提存部门为成立时点。另查第531条的部分履行条件和原物是否相符。在该部分依法可受领的单项同质给付中，欠100件、有效提存40件，则40件视为交付，剩余60件。变价路径仍按对应原物数量计算范围。

第572条要求及时通知适当的债权人、继承人、遗产管理人、监护人或财产代管人。适当收件人待查时，已成立的提存仍产生及时通知义务，死者本人不能作为收件人。提存后标的物毁损、灭失风险及费用由债权人负担，期间孳息归债权人。第574条第1款下，债权人对债务人负有到期债务且债务人提出要求时，履行或提供担保前应拒绝领取。

五年期限以公历和依法调整的末日计算。第203条规定一般截止于末日24时，有业务时间的以停止业务时为界；末日恰在截止时与截止后一分钟分别核验，截止时刻待查时保留未定。本模型在五年未行使的场景核验归属，通常扣费后归国家；债权人未履行对债务人的到期债务，或向提存部门书面放弃领取时，债务人负担费用后有权取回。另有独立的书面弃领路径。须查明在领取权存续时已向提存部门有效作出书面放弃，提存物仍可依法取回，且债务人负担费用。实物仍由提存部门保管与依法可取回是两个事实。放弃迟于五年截止时刻的算例不能开启取回路径，时刻未核定时结果待查。期限比较复用 `CivilTimeLimits.afterCutoff`，可供有同类截止时刻的规则使用。《提存公证规则》第26条用于核对公证场景的书面弃领形式，五年期限以《民法典》第574条为准。送达事实及实物变价金额另行审查。 [提存公证规则](https://www.moj.gov.cn/policyManager/attach/downloadFile?realfilename=5316f6e9c8a349158e8704fd4b5c160b-2021-12-28.pdf) [《民法典》第570至574条](https://www.court.gov.cn/zixun/xiangqing/233181.html)

[StatutoryDeposit](../CnLaw/Semantics/StatutoryDeposit.lean) · [#187](https://github.com/lean-cn-law/lean-cn-law/issues/187)

## 《立法法》2015 年与 2023 年版本沿革

2015 年修正本的记录区间自 2015 年 3 月 15 日起，至 2023 年 3 月 15 日 2023 年修正本生效时止。按日期查询条文时，得到当时对应的文本和语料摘要。条文沿革按 2023 年修改决定逐项登记。第 1 项把旧第 3 条拆成新第 3、4 条，第 19 项把旧第 61 条改为新第 65 条并增补第四款，第 24 项把旧第 72 条拆成新第 80、81 条，旧第 1 款单列为新第 80 条，旧第 2–6 款依次对应新第 81 条第 1–5 款。

正向和逆向查询共用同一组已核对的沿革关系。查到新第 65 条时可以追溯到旧第 61 条；条号相同本身不足以建立承继。当前事件记录了上述三项。其余条文的映射继续在 #137 核对，缺少记录时保持待查。版本查询提供文本版本，个案适用还要核对时际规则。[2015 年文本](https://www.ssf.gov.cn/portal/zcfg/zcfg/webinfo/2015/03/1632636003811927.htm) · [2023 年修改决定](https://www.shanghai.gov.cn/2023lhdt/20230314/03e15c5216414b09a5e3b9bf2f7674a3.html) · [法学复核 #137](https://github.com/lean-cn-law/lean-cn-law/issues/137)

## 《立法法》修改决定的逐款查询

修改决定第 19 项把旧第 61 条前三款依次转为新第 65 条前三款，并新增第 4 款。第 24 项将旧第 72 条第 1 款改为新第 80 条，该条只有一款，数据库支持整条和第 1 款两种定位。其余五款对应新第 81 条第 1 至 5 款。沿 `Event.successors?` 正查时，`some []` 表示有明确删除记录；沿 `Event.origins?` 反查时，同一结果表示明确新增。两个方向的 `none` 均表示未登记。核验覆盖三项修改决定、施行日和相反方向的查询。 [2015 年文本](https://www.gzns.gov.cn/rd/flfg/gjflfg/201601/t20160131_306092.html) · [修改决定](https://www.shanghai.gov.cn/2023lhdt/20230314/03e15c5216414b09a5e3b9bf2f7674a3.html) · [双向查询](../CnLaw/Kernel/Edition.lean)

## 税务文书送达、个人知情与实际补缴机会

《刑法》第 201 条第 4 款规定附条件的补救规则，第 211 条另规定单位犯罪中直接负责人员的责任。税收征管法实施细则第 101、102 条规定单位签收及送达回证。模型分别记录单位收件、负责人知悉文书实质内容、知悉是否及时，以及能否在经核定期限内履行或配合补缴。仅有单位收件证据时，个人的事实仍待查。个人受羁押、离任等情况需要结合实际转达和行动能力核实。

最高法公布的孟丙祥案中，单位人员于 2012 年 10 月 16 日收到文书，羁押中的负责人未收到也不知晓。再审宣告无罪，二审维持。回放核验个人补救机会的这一项事实。梁某尧案的公开转载记载文书复印转交和多次要求配合。对照回放可记录个人知情，法律上是否有充分期限和实际履行条件仍取决于核定事实。补缴、滞纳金、行政处罚履行和既往处罚等条件，应按适用版本另核。法释〔2024〕4 号第 3 条自 2024 年 3 月 20 日施行，用于核对其适用时期的补救规则。两个案例的终局裁判均早于该解释施行。

[最高法再审案例第五案](https://www.mee.gov.cn/home/ztbd/2022/sthjpf/sthjshpcdxal/202311/t20231106_1055113.shtml) · [梁某尧案案例库材料转载](https://www.055110.com/xs/1/24768.html) · [《刑法》](https://jiangsu.chinatax.gov.cn/art/2023/12/29/art_23636_976.html) · [孟案送达时的实施细则（2002 年版）](https://xzfg.moj.gov.cn/front/law/detail?LawID=1385) · [梁案送达时的实施细则（2016 年版）](https://xzfg.moj.gov.cn/front/law/detail?LawID=602) · [两高司法解释](https://www.court.gov.cn/fabu/xiangqing/428482.html) · [Lean 回放](../scripts/judgments/tax_notice_opportunity.lean) · [法学复核 #234](https://github.com/lean-cn-law/lean-cn-law/issues/234)

## 判决执行前先行羁押如何折抵刑期

按[《刑法》第四十一、四十四、四十七条](https://czt.ln.gov.cn/czt/attachDir/2026/05/2026050715041524122.pdf#page=7)（2023 年修正，2024 年 3 月 1 日起施行），三种刑期均从判决执行之日起计算。先行羁押一日，管制折抵二日，拘役、有期徒刑折抵一日。

[CriminalCustodyCredit](../CnLaw/Semantics/CriminalCustodyCredit.lean) 输入单一刑种和本次折抵前已核定的刑期日数。日期、归属和记录完整性由外部核实，不换算月数，不处理并罚。`assess` 仅计判决执行日之前的羁押日期，按日去重，排除标为监视居住或已经折抵的日期。冲突记录须另核。指定居所监视居住另按[《刑事诉讼法》（2018 年修正）第七十六条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_48b3b0c3f954448e996602a71fc6f878.html)折抵。

任意日数下，有效折抵加剩余等于输入刑期，有效折抵加超额等于换算日数。排除清单不变时，补录羁押日期不会增加余刑。管制刑期为 t 日时，羁押满 ⌈t/2⌉ 日余刑归零，满 ⌊t/2⌋ + 1 日开始超额。零值仅作算术边界，超额只提示核验，不推断法律后果。

## 《刑法》第 69 条同种并罚与异种吸收的月数边界

两个判决宣告前的罪行分别判拘役 5 个月与 6 个月时，第 69 条第 1 款允许在 6–11 个月内酌定，10 个月是其中一种结果。仅将第一罪的主刑换为有期徒刑 6 个月时，第 2 款规定执行有期徒刑 6 个月。Lean 复用 `principalPlan` 验证两组输入。对第二罪为合法的 1–6 个月拘役的所有情况，第二罪超过 1 个月时，这一转换会使可决定执行的主刑月数上限下降。

上海虹口法院（2024）沪0109刑初448号判决记载过 5 与 6 个月拘役并罚为 10 个月的既往裁判。上面的两组输入是控制同一因素的规则比较。主刑种类和判决月数分别记录。羁押折抵、附加刑和实际执行另按适用规定处理；法答网第三十八批第 1 问讨论的是特定漏罪情形的羁押折抵。[《刑法》第 42、45、69 条](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250311_1958931.html) · [虹口法院文书](https://www.hshfy.sh.cn/shfy/web/flws_view.jsp?pa=adGFoPaOoMjAyNKOpu6YwMTA50Myz9TQ0OLrFJndzeGg9MQPdcssPdcssz) · [最高法答问](https://www.court.gov.cn/zixun/xiangqing/504661.html) · [讨论 #232](https://github.com/lean-cn-law/lean-cn-law/issues/232)

## 超龄再就业时的养老、医保待遇与工伤缴费

返聘人员已享受基本养老保险待遇，尚未享受职工医保退休人员待遇，选择续缴职工医保，双方未就单位缴纳医保费达成一致。适用规定且继续工作时，养老待遇继续享受，职工医保可以个人身份续缴。单位仍须为其参加工伤保险并缴费，个人工伤保险费为 **0 元**（`mixedBenefits`）。

[《超龄劳动者基本权益保障暂行规定》](https://www.cncaprc.gov.cn/xwllxw/771633.jhtml)（五部门令第56号，2026年5月10日公布）第2、23、24条限定了[模型](../CnLaw/Semantics/OverageInsurance.lean)的适用范围。以继续工作当日距2026年7月1日的整数日差为准，施行当天起纳入境内用人单位招用、超过法定退休年龄、受其劳动管理并从事其安排的有报酬劳动者，也纳入符合规定提前退休后被用人单位招用者。调用方先核实用工类别，按国家规定弹性延迟退休期间单列，适用劳动合同法等规定。该期间、其他范围外情形或施行前返回 `none`，不据此免除义务（`outside_iff`、`effectiveBoundary`）。

| 条款 | 核验规则 |
| --- | --- |
| 第16、17条各第1款 | 养老和医保分别核实上述待遇。已享受的继续享受，不推定金额固定（`unchanged_iff`）。 |
| 第16、17条各第2款 | 未享受相应待遇且未选择续保时，本条不推出续缴路径（`noElection_iff`）。选择续保可个人续缴对应职工保险。未协商一致时仅列此路径（`individual_iff`）。协商一致后单位也可按规定缴纳，采用单位路径时由单位代扣代缴个人应缴部分（`bothRoutes_iff`）。 |
| 第15条 | 任意两险状态下，适用范围内的单位参保缴费义务和个人零缴费均不变（`duties_iff`，金额单位为分）。不处理工伤认定、劳动能力鉴定或待遇核定。 |

## 弹性延迟退休的劳动合同终止节点

本模型只核验已有效约定弹性延迟退休的原有普通企业劳动关系，且没有其他解除、终止事由。达到法定退休年龄、结束弹性延迟退休、开始依法享受基本养老保险待遇是三个节点。到龄本身不能在有效延迟期间触发终止。到约定的退休时间，或者双方在延迟期间协商一致实际结束延迟退休时，劳动关系终止并按规定办理退休手续。养老金起领不决定这个终止节点。[仓内《劳动合同法》第44条](../corpus/labor_contract_law.md) · [市场监管总局文本](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) · [仓内《实施条例》第21条](../corpus/labor_contract_law_impl.md) · [国家行政法规库](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=284)

| 法条及版本 | 建模边界 | Lean 核验 |
| --- | --- | --- |
| 人大常委会批准的[国务院《办法》](../corpus/gradual_retirement_decision.md)第3条，2025-01-01施行；人社部发〔2024〕94号[《暂行办法》](../corpus/flexible_retirement_interim_measures.md)第4、14条，同日施行 | 双方协商一致，在到龄前一个月书面明确，延迟不得超过三年，确定后不得再延长。过渡排除、书面手续和三年上限均按实际日期另行核实。模型另查两个端点跨月且月差不超过36，同月内开始并结束的初始约定不在模型范围内。 | `resolve_none_iff`、`delay_length_boundary`、`outside_date_window_rejected`、`resolved_months_bounded` |
| 《劳动合同法》2012年修正版第44条第（六）项、《实施条例》国务院令第535号第21条，与《暂行办法》第5、6条一并适用 | 有效延迟期间按第5条延续，按第6条在结束节点终止。单位或职工的单方提议不改变约定。双方在延迟期间协商一致可以提前结束。 | `agreed_period_and_endpoint`、`unilateral_proposals_do_not_change`、`mutual_end_iff`、`mutual_endpoint_and_next_month` |
| 《劳动合同法》第44条第（二）项与《暂行办法》第7–9条 | 最低缴费年限按**法定到龄年份**核定。对应的退休时间经经办机构审核通过后，养老金从该退休时间的**次月**起领，并非从审核发生月份的次月起领。未核实缴费达标、未获审核通过或审核的退休月份和实际结束月份不符时，模型不推断起领月。 | `pension_start_iff`、`pension_unscheduled_iff`、`pension_ground_iff`、`terminated_iff_end_reached` |

本节复用 #299 收录的官方语料《决定》及其《办法》和《实施弹性退休制度暂行办法》。国务院《办法》与批准决定正文、四张附表构成具有法律效力的整体，因此该语料按全国人大常委会法律性决定的组成部分登记，不作独立行政法规处理。决定所附《办法》第3条提供法律依据，人社部发〔2024〕94号落实延迟期间及结束节点的规则。本模型不复算退休年龄或缴费阶梯。第4条第二款、第10、13、14条及国家另有规定的情形须先核对。这里不评估特殊人员、人事关系、已领基本养老金者、没有有效约定的超龄用工，或独立的辞职、解除和其他终止事由。月度结果表示事件发生后，不能推断事件当月的具体日序。双方提前结束也须先核实协商发生在延迟期间。[全国人大常委会公报2024年第5号，第738页](https://npcobserver.com/wp-content/uploads/2024/10/2024-NPCSC-Retiremeng-Age-Decision_Gazette.pdf#page=4) · [国务院《办法》及附表](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202501/t20250102_3979012.html) · [《暂行办法》原文](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202509/t20250929_4213668.html) · [人社部等部门答记者问](https://chinajob.mohrss.gov.cn/h5/c/2025-01-02/421886.shtml) · [福建省人社厅协议示范文本，使用说明第3、4项](https://rst.fujian.gov.cn/zw/gsgg/202507/t20250714_6967162.htm)

交叉核验，人社部等五部门令第56号《超龄劳动者基本权益保障暂行规定》第23条自2026-07-01起确认，依国家规定弹性延迟退休期间适用劳动合同法等规定。法释〔2025〕12号第16条第（二）项是违法解除或终止后，法院**可以**认定合同不能继续履行的事由，不是到龄自动终止规则。第21条自2025-09-01起同时废止解释（一）第32条第1款，不废止该条其余部分，也未废止《实施条例》第21条。模型不判定违法性、继续履行救济或赔偿。[五部门令第56号第23、24条](https://www.cncaprc.gov.cn/xwllxw/771633.jhtml) · [最高法解释（二）第16、21条](../corpus/labor_dispute_interp2.md)

**验收。** 2026-10到龄、书面约定至2027-10，到龄时合同不终止。2027-04单位单方提出提前退休，不改变合同延续和原约定。没有有效提前结束时，2027-10终止，审核通过的起领月为2027-11。双方若协商一致于2027-04结束，合同于该月终止，审核通过的起领月为2027-05。省略延迟例外的对照模型会在到龄后、有效结束前同时报终止和延续。完整模型在任意查询月排除该冲突，并分别核验延续和终止的适用区间。这是遗漏规则的回归样本，不新增立法缺陷。[模型与定理](../CnLaw/Semantics/DelayedRetirementTermination.lean) · [认领 #291](https://github.com/lean-cn-law/lean-cn-law/issues/291)

## 无固定期限劳动合同续订的法学复核

Penryn-wu 在 [#239](https://github.com/lean-cn-law/lean-cn-law/issues/239) 对照了最高人民法院 2024 年张某与某公交公司典型案例、法答网第六批第 2 问和自 2025 年 9 月 1 日施行的法释〔2025〕12 号第 10、11 条。典型案例明确，在符合第 14 条续订条件且劳动者作出相应请求的场景，用人单位不能以自己不同意为由拒绝。第 10 条核验连续订约次数，第 11 条规定期满继续用工及符合无固定期限合同条件的续订请求。第 39 条、第 40 条第一、二项排除及劳动者提出固定期限合同的情形仍按法条核对。

`mustSignOpenEndedAt` 复用原次数与请求条件，通过现有多解释内核核验解释的生效日期和个案适用。原先使用“双方同意”得到相反结果的定理留作历史比较。2025 年 8 月 31 日不能调用这项新解释作答，个案是否适用解释未核实也保留待查。施行日与已确认的典型输入组合时，单位不同意不改变结果。违法终止、继续履行与赔偿仍须各查具体依据。[最高法解释](https://www.court.gov.cn/fabu/xiangqing/472691.html) · [2024 年典型案例二](https://www.court.gov.cn/zixun/xiangqing/431252.html) · [法答网第六批](https://www.court.gov.cn/zixun/xiangqing/434921.html) · [Lean 模型](../CnLaw/Semantics/LaborContract.lean)

## 租赁期限与转租

| 条款 | 已查明的事实与计算结果 | Lean 定理 |
|---|---|---|
| 705 | 固定租期截至约定末日与二十年上限中的较早者。期满续订的，从续订之日另算。 | `term_end_spec`、`renewal_excess_only` |
| 707 | 恰好六个月即应书面订立。未书面订立且期限无法确定时，视为不定期租赁。 | `writing_threshold`、`unwritten_indefinite_iff`、`invalid_term_dates` |
| 716 | 经同意转租，原合同继续有效，第三人造成租赁物损失时由承租人赔偿。未经同意转租，出租人可以解除合同。 | `sublet_effects`、`consent_resolution` |
| 717 | 已获同意、期限已知且出租人与承租人无其他约定时，超出剩余租期的部分对出租人无约束力。另有约定须审查其内容。 | `sublet_term_domain`、`sublet_term_partition`、`eight_months_remaining` |
| 718 | 从出租人知道或应当知道转租时起算，末日截止时刻仍可异议。已核实期满无异议形成的同意可用于第716、717条。证据未知时保留待查。 | `deemed_consent_silent`、`deemed_consent_objection`、`deemed_consent_domain`、`unknown_objection_record`、`silent_sublet` |

固定租期按公历日序核定二十年和六个月的界点。第718条另按知情时点核定末日及截止时刻，适用第203条的节假日与业务时间规则。观察时点、首次有效异议及截止时刻须用同一时间单位，必要时精确到日内。异议记录分为未知、截至观察时无异议和已查明首次异议。缺少事实或时序矛盾时返回待查。[合同编原文](../corpus/civil_code_contracts.md) · [总则编第200–204条](../corpus/civil_code_general.md) · [模型与证明](../CnLaw/Semantics/LeaseTerms.lean)

## 遗产分割与税债清偿

| 条款 | 模型适用条件与输出 | Lean 定理 |
|---|---|---|
| 1153 | 个人财产、夫妻共有财产和其余家庭共有财产互不重叠。先析出家庭其他成员的财产。夫妻共有财产默认对半析出，另有约定依核定金额处理。 | `ownership_domain`、`default_spouse_half`、`ownership_conserved` |
| 1159 | 在只有一名待审查继承人的算例中，两项条件须落在同一人身上。遗产为正时，依法核定的必要保留额须大于零且不超过遗产。 | `qualified_reserve_iff`、`reserve_requires_both_conditions` |
| 1161 | 输入已分配给该继承人的税债及其实际所得。强制清偿须留足所得内受第1159条保护的部分。对超出实际所得总值的税债，自愿用自有资金支付的金额单列。有效放弃继承者可免负该项清偿。 | `accepting_heir_limits`、`protected_receipt`、`renunciation_needs_confirmation` |
| 1162 | 在已扣除前序保留的现金中，执行遗赠须留下足以清偿税债的部分。按遗赠额与清偿后余额两者中的较低者确定执行上限。 | `cash_legacy_exact_limit`、`reserved_cash_legacy` |
| 1163 | 已确认法定继承与遗嘱继承或遗赠并存。先以法定继承所得清偿，其余受领人按各自所得比例分担余额，以所得为限。 | `mixed_domain`、`mixed_priority_and_shares`、`mixed_conservation`、`mixed_individual_cap`、`mixed_cash_example` |

分割前先核实权属、共同债务、必要管理费用及应缴税债。第1153条输入按整分估值，默认对半析出的结果以半分表示。后续规则中所有金额须采用同一单位。第1163条保留精确分数和未清偿余额，法定继承人内部份额另行判断。[继承编原文](../corpus/civil_code_succession.md) · [继承编解释（一）第32–35条](../corpus/civil_code_succession_interp1.md) · [模型与证明](../CnLaw/Semantics/EstateDebts.lean)

## 跨地区招用的残疾职工如何计数

[《残疾人就业保障金征收使用管理办法》](https://www.mof.gov.cn/gkml/caizhengwengao/wg2015/201510wg/201602/t20160202_1662806.htm)（财税〔2015〕72号，第30条规定自2015年10月1日起施行）第4条、第7条第1至3款对应 `CnLaw.Semantics.DisabilityEmployment`。只考察直接招用的非在编职工，全年实际在岗、在就业年龄内，持第4条所列七类之一的有效残疾人证且等级不变。证件和年龄由外部核实。全年在岗是算例范围。按[罗定市2026年联网认证通知](https://www.luoding.gov.cn/ldsrmzf/zwgk/ztzl/yshj/ysdt/content/post_1995752.html)所示逐月核对，地方细则另核。

`assess` 在范围外返回 `none`。范围内按单份依法签订的劳动合同期限（完整月）检验一年门槛，逐月比较按当地口径核定的实际支付工资与当地最低工资（正数，单位为分），并检查社保是否足额缴纳。罗定通知明确工资包括个人缴纳的社保部分，不能只看银行到账净额。任一条件不满足，该月本路径计零。通过后一级、二级计2人，三级、四级计1人，跨地区招用同样计入。11个月测试只判断该份合同，不推断续签或全年用工事实。

在编录用、服务协议、残疾军人证（1至8级，其中1至3级加倍）另核。派遣依[财政部公告2019年第98号](https://shanghai.chinatax.gov.cn/zcfw/zcfgk/fssr/202004/t453322.html)第二项协议归属一方，不重复计数。第12条另要求按期申报，逾期未申报视为未安排，最终人数由残疾人就业服务机构审核确定。本模型不替代审核或计算征缴额。

## 上海残疾人就业保障金的三十人免征边界

适用上海普通企业 2025 年度、2026 年 8 月 19 日开始征收，试点只覆盖当年内的申报。税务指南第三部分对职工人数四舍五入，残联核定就业人月则按实际参保月数计算平均值。指南第十部分和财政部公告规定，企业取整后职工人数不超过 30 时免征。地方实施办法第 8 条以核定的社保缴费基数之和计算，优惠公告规定低于 1% 按 90% 缴纳、达到 1% 但低于上海 1.5% 的按 50% 缴纳。[上海实施办法](https://shanghai.chinatax.gov.cn/zcfw/zcfgk/fssr/202008/t455007.html) · [有效期通知](https://shanghai.chinatax.gov.cn/zzzb/zcwj/202601/t479013.html) · [财政部公告](https://app.www.gov.cn/govdata/gov/202303/29/498539/article.html) · [上海 2025 年度申报指南](https://shanghai.chinatax.gov.cn/tax/xwdt/ztzl/zcgll/cjrbzj/jfzy/202608/t481322.html)

`smallEnterpriseThreshold` 对任意非零参保月数证明，月均至少 30.5 时跨出免征线。`assess` 分开处理主体、年度、免征、就业认证和费率。普通申报用已核定的计费基数和残联认可的人月，非免征支路中就业数据未核定则保留待核。受集中就业豁免及特殊减免等影响的主体需按各自依据处理。主模型以申报表取整后的人数判断免征，并将同一人数用于第 8 条的就业比例。第 8 条对照模型保留免征判断，仅对就业比例改用未取整的人数。两种算法均给出精确分数，系统实际使用的分母和中间精度留作实务核验。[Lean 源码](../CnLaw/Semantics/ShanghaiDisabilityFund.lean) · [讨论 #223](https://github.com/lean-cn-law/lean-cn-law/issues/223)

## 跨单位年休假的档位与余数

《条例》自2008年1月1日起施行，《办法》自2008年9月18日起施行。本专题只适用于两项公式均已生效的完整平年，且限同一平年内一次无缝换单位、全年适用同一法定档位的普通企业职工。累计工龄包括依法认定的视同工作期间，连续工作满12个月可以跨单位。连续资格须在年初已具备。以年初和年末已核实的累计工龄核对同档，年内跨档或工龄倒退时返回待核。年度排除按实际发生顺序核定。档位是全年基准，实际休假还须查安排及休假记录。[国务院令第514号](https://xzfg.moj.gov.cn/front/law/detail?LawID=208) · [人社部令第1号](https://rsj.sjz.gov.cn/atm/7/20220324094537932.pdf) · [人社厅函〔2009〕149号](https://jshrss.jiangsu.gov.cn/art/2009/11/19/art_77279_9074962.html)

| 依据 | 可复算的边界 | 代码 |
| --- | --- | --- |
| 《条例》第2、3条，《办法》第3、4条 | 连续11与12个月决定资格，累计119/120、239/240个月分别跨入10天、15天档。工龄矛盾或符合资格但年度排除待查，返回待核。 | `statutory_days_eligible`、`uncertain_or_inconsistent` |
| 《条例》第4条，《办法》第7、8条 | 寒暑假严格多于全年应休天数，按规定不扣薪事假满20天，病假按工龄档分别累计满2、3、4个月。先休年假后发生第4条第（二）至（五）项时须核定次年影响。因工作需要寒暑假不足所需补足天数另核。 | `art4Circumstances`、`service_and_exclusion_edges` |
| 《办法》第5、12条 | 151/214日两段分别取整。10天档得到4和5，原单位已安排2天时离职计薪2天。15天档得到6和8，原单位已安排8天时离职计薪0天，已安排的8天保留。 | `two_employer_examples`、`no_clawback` |
| 同两条的组合 | 旧段日历天数乘全年档位除以365，分子恰能整除时两段合计全年档位，否则少1天。三个档位共同保全的4个切分点为第73、146、219、292日，其余360个各少1天。 | `separate_floors`、`exact_cut_all_bands` |
| 议题提出的比较方案 | 后段取平年剩余日数。只向后段加入前段未发整天的余数，原单位折算整天与后段假设整天之和恰为全年档位。15天档中6+9=15，原单位已安排8天则保留8天，8+9=17。 | `carry_conserves` |

《办法》第13条保留劳动合同、集体合同或用人单位规章中的较高标准。算例以没有其他折抵的法定基准为限，工资金额、实际休假、年内跨档及闰年全年切分均须另算。第5、12条公式明定分母365。查核上述规范和人社部复函，未见要求跨单位传递小数余量的条款。原议题由 Nimm0ny 提出，tongkeliu 的独立工作核验了5天档的四个完整切分点并收录两部法规。这里复用其151/214日及146/219日作为对照。[模型与定理](../CnLaw/Semantics/AnnualLeaveTransfer.lean) · [议题 #170](https://github.com/lean-cn-law/lean-cn-law/issues/170) · [五天档与语料 PR #177](https://github.com/lean-cn-law/lean-cn-law/pull/177)

## 交强险的同时起诉与先诉预留

适用同一事故、同一交强险限额、两名受害者已知的场景。2020 年修正的道交损害赔偿司法解释第 19 条处理同时起诉，按各被侵权人损失比例确定交强险赔偿额。粤高法发〔2024〕3 号第 4 条另规定，部分当事人先起诉时，应通知其他已知被侵权人，并为未表示放弃的人预留份额。地方指引是否适用于个案须先核实。2026 年 6 月 30 日起施行的解释（二）另处理多项道交赔偿问题。[第 19 条原文](../corpus/traffic_accident_interp1.md) · [最高法 2020 年修正决定第 24 项](https://www.court.gov.cn/zixun/xiangqing/282621.html) · [广东高院指引第 4 条转载](https://www.szline.cn/law/2024/1215/903.html) · [深圳市律师协会转载](https://www.szlawyers.com/file/upload/20240305/file/20240305112024_4e15f9d473274917b95150484e267a42.pdf#page=5) · [最高法解释（二）](https://www.court.gov.cn/zixun/xiangqing/499051.html)

`outstandingNotice` 记录法定通知是否已经履行。`reservesUnderGuangdong` 核验该指引要求的预留。已收通知和尚未起诉可以同时成立，此时查明没有有效的弃权表示，仍应预留。查明有效弃权时，本项预留义务不成立；弃权证据待查则返回待核。具体预留金额由法院结合案情酌定，保险机构理赔流程、后诉救济及其他地区做法各自核验。[Lean 证明](../CnLaw/Semantics/TrafficVictimReservation.lean) · [讨论 #230](https://github.com/lean-cn-law/lean-cn-law/issues/230)

## 欠薪案件的专门从宽和总则免刑

《刑法》第276条之一第3款与法释〔2013〕3号第6条第一款涉及尚未造成严重后果且已付清报酬、依法承担相应赔偿的案件。模型分别处理刑事立案前、立案后至公诉前、公诉后至一审宣判前三个时段。严重后果已查明时，第6条第三款的酌情从宽条件另核，使用按该款核定的宣判前事实。补发或赔偿是否已经完成、适用时点和后果待查时，输出保留待核。[刑法原文](https://jiangsu.chinatax.gov.cn/art/2023/12/29/art_23636_976.html) · [最高法司法解释第5、6条](https://www.court.gov.cn/fabu/xiangqing/5041.html)

第67条第一款下的免刑资格需要核实自首及犯罪较轻。第37条需要法院核定犯罪情节轻微且无须处罚。模型核验两条总则路径所需的事实。深圳案二审适用两条总则免刑；绍兴典型案例记录了自首、判前补发工资和缓刑。第二案的公开材料不足以直接填入法院是否认定犯罪较轻、是否认为无须处罚等全部模型字段。公开裁判中的结果用于对照，Lean 输出为相应条款的可适用条件。 [深圳中院判决转载](https://www.dpxq.gov.cn/ztzl/gzqxjxs/qxrz/content/post_10036062.html) · [最高法与人社部典型案例五](https://www.court.gov.cn/zixun/xiangqing/453301.html) · [模型源码](../CnLaw/Semantics/UnpaidWagesSentencing.lean)

## 增值税正式新表加计抵减明细衔接

[国家税务总局公告2026年第24号](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5254020/content.html)附件1、2：一般项目 2D01 第7列进入主表 0B09。已确认的 0B07、扣减项及计算后可抵减额须非负；起始余额可有符号。不判定主体资格。 [模型边界 / Scope](vat-additional-credit.md)

## 增值税混合用途设备购进与后续调整边界

依据[增值税法实施条例](https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html)第 25 条及[财政部、税务总局 2026 年第 15 号公告附件](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5247500/content.html)第 1–4、6、9（一）、10、11 条，限一般纳税人 2026 年起直接购入且按会计制度应从 2026 年起作为资产核算的完整单项设备。须确认同时用于一般计税与至少一项不得抵扣用途、取得时原值和合格凭证对应的可抵扣进项，原值不是发票总价或账面净值。不处理租赁、资产拆分、用途变更、迟到凭证、资本化改造或调整计算；超范围不等于不准抵扣。 [Lean](../CnLaw/Semantics/VatMixedUseEquipment.lean)

## 增值税正式新表一般项目的应补税额

核验主表一般项目本期数 0B07、0B09、0B11、0B20、0C01 至 0C02，仅适用于 0B10 整栏为零且金额已核定的非负切片。拒绝超过可用税额的抵减行，不判资格或退税。 [Lean](../CnLaw/Semantics/VatCurrentSettlement.lean) · [模型边界 / Scope](vat-current-settlement.md)

### 增值税一般计税与留抵换表

| 依据 | 申报位置与已核验边界 | Lean 声明 |
| --- | --- | --- |
| 增值税法第14、16、21、22条及旧表表样 | 一般项目第17、18、20栏；合计非负且第15、16栏为零。第19栏仅在实际加计抵减为零时等于模型的抵减前税额 | `VatCreditTransition.split_conserves`、`split_branches` |
| 国家税务总局公告2026年第24号第四条及官方解读第七节 | 仅一般项目，旧表第20栏到首次新表第0B03行，不推断退税资格 | `VatCreditTransition.migrate_preserves_ending` |

适用条件及官方表样见[换表映射](vat-credit-transition.md)。

## 国家赔偿精神损害抚慰金的通常比例与例外

《国家赔偿法》第35条要求造成严重后果，才适用抚慰金救济。2014 年最高法意见第七部分以人身自由和生命健康赔偿金合计的 35% 为原则上限。2021 年 4 月 1 日施行的法释〔2021〕3号第 8 条改为通常在 50%（含）以内酌定。经核实后果特别严重，或经查不具备第 7 条第二款列明情形、且确有证据证明通常比例不足以抚慰的，可以超过 50%。第 7 条列出可支持严重程度认定的情形，第 9 条要求结合多个因素确定金额。模型把上述认定作为已核实的输入。[国家赔偿法](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958899.html) · [旧意见](https://www.court.gov.cn/fabu/xiangqing/13604.html) · [新解释](https://www.court.gov.cn/zixun/xiangqing/292671.html)

吴春红案在新解释施行时已立案且尚未审结。过渡依据按（2020）最高法委赔25号决定引述的法〔2021〕83号第一条核对。案例回放保留人身自由赔偿 1,945,961 元，并分别检验 68 万元在旧比例以内、120 万元可以按已确认的特别严重情形进入新规则的超比例分支。通常比例为 972,980.50 元，终局金额超过这一数额 227,019.50 元，较原决定增加 520,000 元。缺少例外证据时保留待核；具体金额采用裁判记载。模型范围限于抚慰金通常比例和例外，其他救济和金额裁量另查对应依据。[最高法典型案例一](https://www.court.gov.cn/zixun/xiangqing/432492.html) · [赔偿决定全文转载](https://www.chinalawyer.co/blog/wuchunhong202512222316/) · [Lean 模型](../CnLaw/Semantics/StateCompensationDiscretion.lean)

## 耐用商品和装饰装修等服务的瑕疵举证

[《中华人民共和国消费者权益保护法》](https://www.samr.gov.cn/zt/ndzt/2019n/bjspjsqjxcjwljxyjsckpxc/zcfg/art/2023/art_5004b2b0f4154c76acfca499fe9c737a.html)（2013 年 10 月 25 日第二次修正，2014 年 3 月 15 日起施行）第二条、第二十三条第三款。[模型](../CnLaw/Semantics/ConsumerDefect.lean)限经营者提供的单件商品或单项服务。生活消费、耐用商品或装饰装修等服务的归类、有关瑕疵的争议均须先核实。列举是开放的。第一款已知瑕疵且不违反强制性规定的但书针对质量保证。第六十二条农业生产资料参照适用另论。

在适用[《民法典》](https://www.mee.gov.cn/home/ztbd/2022/sthjpf/fgbzjd/202405/t20240513_1073122.shtml)（2021 年 1 月 1 日起施行）第二百至二百零四条一般期间规则的场景，接受日不计入期间长度，模型将接受后同日发现视为及时。六个月取对应日，无对应日取月末。按自然日末截止，适用的顺延天数由外部核定，特殊截止时刻另论。范围成立时，发现日或顺延信息缺失、发现早于接受均返回待核实，同日先后不明按发现日未知处理。

`operator_iff` 给出完整输入下的充要条件。`crossing_iff` 证明在范围成立、日期有序且末日固定时，推迟发现恰在跨过末日时改变分配。`filing_independent` 允许任意改变起诉日或尚未起诉。仅核验本款，不判断瑕疵事实、赔偿或其他举证规则。

## 消费欺诈：三倍增加赔偿与500元下限（第三阶段）

对应路线图“市场交易与消费金融”赛道，认领 [#189](https://github.com/lean-cn-law/lean-cn-law/issues/189)。新增两部官方全文骨架，不主张发现立法漏洞，不改变既有发现定性。

| 法源与版本 | 模型与机检内容 |
|---|---|
| 《消费者权益保护法》2013年修正，第2、55条第1款 | `ConsumerFraud.additionalFen` 以整数分计算 `max (3 × 价款或服务费用) 50000`，只计算增加赔偿。`additional_floor_iff` / `additional_triple_iff` 证明分界分别为不超过16666分、至少16667分；`additional_monotone` / `additional_one_fen_bound` 证明金额不倒挂，价款增加1分时增加赔偿最多增加3分。 |
| 《消费者权益保护法实施条例》2024年版本，第49条第1款 | `benignDefect` 须同时具备本次请求仅以该材料瑕疵为依据、不影响商品或服务质量、不造成误导三个已查明条件；不能只因标签存在错误便排除赔偿。`benign_defect_iff` 为全称充要证明。 |
| 条例第49条第2款 | 已认定存在骗赔或敲诈勒索行为时，默认第55条第1款路径排除；不自行判定行政或刑事责任。 |
| 法律第55条第1款末句 | 其他法律另有规定时返回 `specialLaw`，由外部判断具体制度，不机械叠加食品等特殊赔偿。 |
| 已知事实与金额证据 | `evaluate_award_iff` 证明获算增加赔偿必须满足全部资格且基数为正。`evaluate_none_iff` 完整刻画已知事实下的待核分支；`evaluate_unknown_facts` 保证事实待核时不输出确定金额。未请求、非本模型消费者交易、未认定欺诈、例外、特殊法分别返回不同结果。 |

验收例：同一已查明的普通有偿欺诈交易，166.66元价款对应增加赔偿500元，166.67元对应500.01元，1分钱对应500元。零基数或缺少基数时待核；本次请求仅以标签等材料瑕疵为据，且同时不影响质量、不误导时排除，若会误导则不能仅凭该例外排除，仍须独立确认欺诈。上述分支在 `acceptance_examples` 中机检，`ordinaryClaim` 给出可满足全部资格的实例。

`soleMaterialDefectBasis` 仅表示本次请求的依据只有标签、说明书、宣传材料等瑕疵，不能把同一交易中无关的轻微错字用作独立欺诈的免责事由。经证据确认存在虚报数量等独立欺诈时，应令该字段为 `false`，并将 `operatorFraud` 设为已证实；`independent_basis_not_benign` 证明此时不触发瑕疵例外，`independent_fraud_with_unrelated_typo` 给出同一交易同时有无害错字与独立欺诈的保留赔偿例。

事实接口：`Facts` 中消费者交易、经营者欺诈、消费者请求、特殊法适用、骗赔行为和材料瑕疵请求依据三条件均为外部已查明的法律/事实判断；任一所需判断尚未查明，应传入 `none`，不得默认成 `false`。已查明的消费者购买商品价款或接受服务费用基数由 `Option Nat` 提供；本次只处理单笔有偿交易的正整数分基数。原始算式在零点的值不代表零价交易可获500元；免费赠品、优惠券分配、合并/拆分交易、按人或按次计数、农民依第62条参照执行、退款、利息、诉讼费用及第55条第2款不在本模型范围。返回 `outsideScope` / `excluded` / `notRequested` 仅指本次默认增加赔偿路径，不等于不存在其他请求权。

版本与法源核对（2026-12-11）：[辽宁省农业农村厅转载法律全文](https://nync.ln.gov.cn/nync/index/lnsnyfzfwzx/zcfg/E881B0F5E554459297B7D07DA96041B0/index.shtml)、[市场监管总局法律全文交叉核对](https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_615af9ed6bcd4974bf853dd2e02bc663.html)、[生态环境部转载国务院令第778号及条例全文](https://www.mee.gov.cn/zcwj/gwywj/202403/t20240320_1068830.shtml)。法律本次修正版自2014-03-15施行；第63条仍保留原法1994-01-01日期，不据此倒推2013年新增规则。条例自2024-07-01施行，接口组合适用于该版本，较早事实的时际适用另核。两份全文经抓取脚本生成、正文摘要锁定；条例至法律第55条第1款的交叉引用可在库内定位。相关现库网络消费司法解释（一）第1–3、6条约束格式条款与网络经营主体责任，不能据此省略本模型所需的欺诈和赔偿基数认定。

源码：[`CnLaw/Semantics/ConsumerFraud.lean`](../CnLaw/Semantics/ConsumerFraud.lean)。本节留在第三阶段，不进入第一、二期研究报告。

## 破产普通欠薪与返还工资的法学复核

[《企业破产法》第 113 条第 3 款](../corpus/enterprise_bankruptcy_law.md)使用企业职工平均工资作为董监高工资的计算依据。最高法《破产法规定（二）》第 24 条第一款第（二）项及第三款处理普遍拖欠职工工资期间取得的工资性收入返还后形成的债权。按企业职工平均工资确定工资清偿顺位，高出部分可以作为普通破产债权。须先查明收入性质、实际返还和司法解释适用。普通欠薪另行核定，特别是本人工资低于平均工资的情形。[最高法规定（二）第 24 条，2020 年修正、2021 年 1 月 1 日施行](https://www.court.gov.cn/fabu/xiangqing/282631.html) · [Penryn-wu 的复核 #239](https://github.com/lean-cn-law/lean-cn-law/issues/239)

`reviewExecutiveWageClaim` 分开接收普通欠薪、已核实属于第 24 条的返还债权和来由待查的输入。普通欠薪返回待复核的算式对照；符合返还条款的输入复用 `returnedExecutiveRanking`。同样的月数与平均工资，普通欠薪 24,000 元的字面替换为 36,000 元，返还 24,000 元的低额情形仍待解释，已核实返还 45,000 元的工资性收入则分列为 36,000 元工资顺位和 9,000 元普通债权。当前发现库将 `5a5903d5a125` 计入待复核。[Lean 源码](../CnLaw/Semantics/Bankruptcy.lean)

## 上海生育待遇申领的历史与现行材料核验

旧《上海市城镇生育保险办法》第 13、17 条把计划内生育和相关证明纳入当时申领条件。沪民基发〔2020〕23 号分两步调整办事渠道，2020 年 12 月 29 日起社区和一网通办入口停止受理新的独立计生审核，2021 年 1 月 1 日起出生“一件事”也停止受理新审核。历史已受理事项另按通知处理。张萌后来获得津贴是另行申请的结果。[旧办法](https://www.shanghai.gov.cn/xxzfgzwj/20210608/e22a61db3a8a4274b45d5df50039d3b5.html) · [经办调整通知](https://www.shanghai.gov.cn/nw49248/20210108/5e1459d237f44c0e99de48374cc26a8e.html) · [当事人回访](https://static.cdsb.com/micropub/Articles/202403/b1bfcda0e42b4f30657be2ac72212535.html)

国务院《社会保险经办条例》第 20、31 条规定生育津贴申领及证明材料事项。沪医保规〔2026〕5 号自 2026 年 7 月 1 日起实施，有效至 2027 年 6 月 30 日。适用该通知的从业妇女，核实第一部分的参保缴费、医疗机构及其他法定条件后，按第六部分核验身份、生育及医疗证明。可依法调取的材料无需重复提供，允许告知承诺的生育证明适用该程序。缴费不足、基金与单位支付责任、具体给付金额另核。回放另设假设的 2026 年申请，以校验旧证明和婚姻状况不改变该通知范围内的检查；申请时点及适用依据仍需查明。[国务院条例](https://app.www.gov.cn/govdata/gov/202309/01/506777/article.html) · [2026 年上海通知](https://www.shanghai.gov.cn/gwk/search/content/79e981546eaf4727ae47502f4de955b8) · [浦东现行办事页面](https://zwdt.sh.gov.cn/govPortals/bsfw/item/1ec26fae-2a0d-418b-9db6-c7ac5c00e8c6) · [Lean 模型](../CnLaw/Semantics/ShanghaiMaternityBenefit.lean)

## 业主名册与未回票的计票边界

适用场景为2026年12月一个住宅小区对续聘物业服务人作出的普通单项纸质表决。输入包括完整名册、全小区统一的身份编号和面积单位、经核实的明示表决、有效送达及截止事实。稳定身份、共有代表、代理、会议召集及其他程序由外部依法核定。[《民法典》第140、278条](https://www.court.gov.cn/zixun/xiangqing/233181.html) · [区分所有权司法解释第8、9条（2020年修正）](../corpus/condominium_ownership_interp.md)

| 依据 | 输入和结果 | 代码 |
| --- | --- | --- |
| 司法解释第9条 | 按其允许的口径，同一买受人持有三套计一人，三套面积相加。建设单位的未售及已售未交付部分合并计一人。重复房号、争议身份或同一人的多套表态不一时待核。 | `countRegister`、`title_grouping_example` |
| 司法解释第8条 | 依次用登记面积、确认尚未登记时的实测面积、确认尚未实测时的合同面积。优先证据未知、选用面积缺失或为零时待核。 | `parcelArea`、`missing_area_iff`、`missing_evidence_blocks_count` |
| 《东莞市物业管理条例》第17条 | 明示弃权的业主计入参与人数和面积，未投票者不计入参与。 | `abstention_and_silence` |
| 上海《业主大会议事规则示范文本》第13条 | 以小区已依法采用的处理条款为准。有效送达、截止未表态，才按选项不计参与、计为弃权或随多数。自定选项、选项不明、送达待查均须外部核定。 | `tally`、`missing_silence_rule` |
| 《民法典》第278条 | 将名册得到的两个维度交给已有的参与和同意门槛。100名等面积业主中35赞同、25反对、40未回，按不计参与、随多数、视为弃权得到参与/同意60/35、100/75、100/35。 | `decision`、`three_renewal_tallies` |

每个专有部分有一张纸票。“随多数”仅在同一意见按已表态的业主人数、专有面积及原始纸票张数都严格过半时给出结果。一位业主的三套房各1面积单位并均投反对，另两位各10面积单位并投赞成。赞成在人头和面积上占优，票张却为2比3，随多数返回待核。平票、三种口径分歧或其他未明条件均须依实际规则解释。该限定是计算的适用范围。第278条的数量结果不能证明决议效力。在假设算例中，所有明示票均有效，所有未回票均已有效送达，续聘事项不涉特别程序。原议题另列的海悦花园案涉及2021年业主表决，上海二中院案号为（2022）沪02民初16号。2026年市级示范文本仅供依法采用其选项的小区使用。[东莞条例（2024年6月1日施行）](https://dgrd.dg.gov.cn/dgrd/ggtz/202404/c8388556f9874bf6a574b507d6149ab6.shtml) · [沪房物业〔2026〕85号及附件](https://fgj.sh.gov.cn/wyglgw/20260625/f2fddba1721d4bb89b37deeef47248a7.html) · [模型](../CnLaw/Semantics/OwnersBallots.lean) · [原议题 #174](https://github.com/lean-cn-law/lean-cn-law/issues/174)

## 离职竞业限制补偿

离职竞业义务的效力、已履行的月份及劳动者的支付请求由事实认定。全国解释（一）第36条适用于约定竞业而未约定离职补偿的情形，月额取离职前十二个月平均工资的30%与履行地最低工资中的较高者。第37条下有效的金额约定经核定后按约执行，另有约定需先审查。仅有低额比例时可保留待裁判状态。只有补偿条款被认定无效且裁判采纳第36条补充计算时，才进入该金额分支。已约定补偿但金额待查时，仍须查明约定。解释（二）第13条自2025年9月1日施行，现行审查所需的秘密接触和限制相称性判断作为前提，上海案例的裁判早于该解释。

上海二中院（2023）沪02民终6942号中，法院结合统一预拟且反复使用的格式条款、24个月的期限、100万元违约金及每月2,590元补偿，认定补偿标准条款无效。约定金额约为工资的5.8%，这一案件事实本身不足以确定条款效力。2021年8月至2022年6月的11个月，按45,000元的30%得每月13,500元，减已付2,590元，补差共120,010元。后来完全未付的期间另计。模型逐月计算已证明的正差额，实际结算舍入、跨月冲账和不足整月的金额须另有依据。

深圳条例第2条限定于特区内企业技术秘密保护，第21条列明适用人员。在第24条范围内，未约定或约定低于离职前十二个月平均工资一半，采用一半；约定恰好达到或高于该标准时保留约定。在约定限制和补偿、离职后因用人单位原因三个月未付款的情形，解释（一）第38条支持劳动者的解除请求。本项函数只判定全国解释第38条的请求条件。深圳条例第25条另规定未按月支付后，劳动者在违反约定之日起30日内可要求一次付清未付补偿并继续履行；未在30日内作该要求的，可通知解除。实际请求、通知和解除日期须另行确定。 [解释（一）第36至38条](https://www.court.gov.cn/zixun/xiangqing/282121.html) · [解释（二）第13条](https://www.court.gov.cn/fabu/xiangqing/472691.html) · [上海二中院案例](https://m.thepaper.cn/newsDetail_forward_27013295) · [深圳条例第2、24条](https://www.sz.gov.cn/zfgb/2020/gb1164/content/post_8047987.html)

[NoncompeteCompensation](../CnLaw/Semantics/NoncompeteCompensation.lean) · [#175](https://github.com/lean-cn-law/lean-cn-law/issues/175)

## 《公司法》董事会双过半与上市公司关联董事回避（`CnLaw/Semantics/CompanyBoardRecusal.lean`，共 24 条公开语义定理）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《公司法》第68条第1款、第73条第2–3款、第120条第2款、第124条第1–2款 | 普通董事会过半出席与全体过半通过充要条件、4 人董事会出席过半非全体过半反例、偶数董事会 `k:k` 对半僵局 | `OrdinaryBoardTally`, `OrdinaryBoardResult`, `ordinaryBoardVote` | `ordinary_none_iff`, `ordinary_approved_iff`, `ordinary_quorum_not_met_iff`, `ordinary_rejected_iff`, `ordinary_approval_implies_quorum`, `ordinary_attending_majority_insufficient`, `ordinary_even_board_split_deadlock` |
| 《公司法》第139条（对照第124条） | 上市公司关联董事回避双门槛、零关联等价性、无关联董事不足三人强制移交股东会，以及从三人减至两人时决策机关切换的两组对偶定理 | `ListedRecusalTally`, `DecisionOrgan`, `Art139Outcome`, `art139BoardVote` | `art139_none_iff`, `art139_refer_iff`, `art139_quorum_not_met_iff`, `art139_approved_iff`, `art139_rejected_iff`, `art139_unrelated_total_lt_three_always_refers`, `art139_zero_related_agrees_with_ordinary`, `art139_three_to_two_recusal_organ_shift`, `art139_three_unrelated_attendance_three_to_two_shift`, `art139_four_unrelated_three_present_requires_unanimous` |
| 《公司法》第125条第1款、第139条第2句 | 按已核实的参会和书面委托计票、关联董事投票和代理禁令，以及关联董事缺席与回避的计票等价 | `SeatAction`, `DirectorSeat`, `tallySeats`, `evalListedBoardSeats` | `seat_related_nonrecusal_rejected`, `seat_related_proxy_rejected`, `seat_counts_consistent`, `tallySeats_produces_valid_tally`, `seat_level_fifth_director_four_way_contrast` |

适用边界：以公司依法设三人以上董事会（不含第 75、128 条单名董事公司）、会议经合法召集通知、关联关系、代理人为实际出席的其他董事、书面授权范围及席位未重复代理均已经核实为前提；不涉及第 135 条重大资产/担保及第 162 条股份回购等特别门槛，不新增 `SEMANTIC_FAULTS`。

## 非全日制用工的工时、小时工资与结算周期

本节使用《劳动合同法》2012 年修正本，修正决定自 2013 年 7 月 1 日起施行。模型直接定位库内第 68 条以及第 72 条第 1、2 款，既有第 70 条试用期模型不变。[仓内法条](../corpus/labor_contract_law.md) · [官方修正本](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) · [Lean 模块](../CnLaw/Semantics/NonFullTimeWork.lean) · [#311](https://github.com/lean-cn-law/lean-cn-law/issues/311)

| 条款 | 核验规则 | 模型与定理 |
|---|---|---|
| 第 68 条（日均） | 同一用人单位一般平均每日不超过 4 小时。核实平均所用期间和应计日数后，以工作分钟数比较 `240 × 日数`，不做除法取整，也不把 4 小时当作单日硬上限。 | `checkDaily`、`daily_pending_iff`、`daily_threshold`、`daily_boundary` |
| 第 68 条（周累计） | 同一用人单位经核实的一周累计不超过 24 小时。24 小时达标，24 小时零 1 分钟超限。 | `checkWeekly`、`weekly_pending_iff`、`weekly_threshold`、`weekly_boundary` |
| 第 72 条第 1 款 | 小时计酬标准按整数分/小时与单位所在地人民政府规定的适用最低小时工资标准比较。恰等于标准达标，低 1 分未达标。例如假设标准为 25.00 元/小时，25.00 元达标，24.99 元未达标。 | `checkHourlyWage`、`hourly_wage_pending_iff`、`hourly_wage_threshold`、`hourly_wage_boundary` |
| 第 72 条第 2 款 | 结算支付周期以核实后的日数输入，不以任意两笔转账间隔代替。15 日达标，16 日超限。只有经核实整个周期长度为 0 时才传入 0；在结算当日付款并不缩短周期。 | `checkPaymentCycle`、`payment_cycle_pending_iff`、`payment_cycle_threshold`、`payment_cycle_boundary` |

《最低工资规定》第 5、7、12 条区分小时与月标准，并涉及地区差异及正常劳动下的比较口径。首先核定单位归属、当地标准和适用期间、可比工资项目以及实际结算支付周期。最低小时工资不由月标准倒算，分/小时输入不对无法以整数分精确表达的费率取整。日均分母为零、分钟数超过相应天数或一周所能容纳的时间、或最低小时工资输入为零，均作为无效输入待核，并非法条新增门槛。[《最低工资规定》](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211230630480094696.pdf)

`assess` 为一名劳动者在一家用人单位分别输出四项结果。归属待核时四项均待核，不合并不同单位的工作时间。第 72 条适用性待核时两项报酬结果均待核，不影响工时比较。其余缺失事实只影响对应项。例如，已核定按 7 日作平均的算例中，累计 1,441 分钟超出周上限，但日均仍达标。是否以小时计酬为主、是否存在劳动关系及用工性质均不由该模型推定。这是规则核验，不登记为缺陷。

## 首次用工未签书面劳动合同的二倍工资期间

适用范围是同一用人单位首次用工并连续至补签或满一年边界，且已核定个案适用法释〔2025〕12 号。法源为《劳动合同法》2012 年修正本（2013-07-01 起施行）、国务院令第 535 号（2008-09-18 起施行）和《劳动争议司法解释（二）》（2025-09-01 起施行）。这是现行规则核验，不涉及续签、劳动关系提前终止、工资基数或仲裁时效。[劳动合同法](../corpus/labor_contract_law.md) · [实施条例](../corpus/labor_contract_law_impl.md) · [解释（二）](../corpus/labor_dispute_interp2.md) · [Lean 模块](../CnLaw/Semantics/FirstHireDoubleWage.lean)

| 条款 | 核验规则 | 模型与定理 |
|---|---|---|
| 《劳动合同法》第 10 条第 2 款、第 82 条第 1 款，实施条例第 6 条第 2 款、第 7 条 | 从用工满一个月的次日起计，至补签前一日与满一年前一日二者中较早的一日。满一年仍未签的，末日为满一年前一日。若截至起算日已经补签，期间为空。 | `Facts.stop`、`signed_inclusive_bounds`、`unsigned_inclusive_bounds`、`no_period_at_or_before_first_chargeable` |
| 解释（二）第 6 条 | 已核定的完整计算月按月计。不满月只计算落在起止区间内、且未由整月覆盖的已核定实际工作日；同一日不重复计入。缺少零头考勤时，不把未知计为零。 | `Calendar.completedEnds`、`completed_month_iff`、`partial_workday_iff`、`partial_workdays_pending` |
| 解释（二）第 7 条 | 分开记录无成立的例外、用人单位已举证证明例外、例外尚待查明。例外按已核定的三类法定事由区分：不可抗力、劳动者本人故意或重大过失、法律或行政法规规定的其他情形。用人单位须证明该事由导致未订立。例外只涉及部分期间或范围尚未核定时，本模型不对整个期间作豁免或应付认定。 | `Art7Evidence`、`Art7Ground`、`art7_proved`、`art7_pending` |
| 《劳动合同法》第 14 条第 3 款、实施条例第 7 条、解释（二）第 9 条 | 满一年仍未签，当日起视为已订立无固定期限合同，用人单位应当立即补订书面合同。劳动者的补订请求仍可支持，但不因未及时补订而续计拟制期间的二倍工资。若仅知补签与满一年是同一天，期间仍止于前一日，模型不从日粒度数据推断当日二者的先后。满一年后有书面合同的，签署日能够确定，但该文本是否完成对已拟制合同的书面补订仍需核实。 | `YearResult`、`unsigned_at_year`、`signed_on_year`、`signed_after_year`、`no_wages_on_or_after_anniversary` |

输入采用连续公历日序号。首个计付日、满一年日及二者之间所有完整计算月的分段由外部核定，Lean 检查日期顺序和分段约束，不用固定天数代替月或年，也不预断个案应采用哪种月度划分。签约日是核定的首份书面合同实际订立日，不是追溯生效日。只有查明截至核验日确未订立时，才能输入未签。签约状态不明不作判定。整月对齐且无成立的例外时，`legacy_aligned_grace` 和 `legacy_aligned_cutoff` 证明结果与保留的 `doubleWagePenaltyMonths` 一致，包括 11 个月封顶。

两个验收例均于 2026-06-01 入职且无例外。2026-08-05 补签的，计算 2026-07-01 至 2026-08-04，8 月 1–2 日未工作、3–4 日工作，得到 1 整月和 2 个实际工作日（`august_fifth_example`）。至 2027-06-01 仍未签的，计算 2026 年 7 月至 2027 年 5 月共 11 整月，自 2027-06-01 起适用合同拟制、可请求补订且不续计二倍工资（`anniversary_example`）。

## 用人单位能查职工哪些社保记录？

[《社会保险个人权益记录管理办法》](https://fgk.chinatax.gov.cn/zcfgk/c100013/c5195216/content.html)（[人社部令第 14 号](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229562915427822.pdf)，2011 年 6 月 29 日公布，7 月 1 日起施行）第 15 条第 3 款允许参保用人单位凭有效证明文件向经办机构免费查询。[Lean 模型](../CnLaw/Semantics/EmployerInsuranceQuery.lean)区分两类请求。

- 本单位缴费情况单独判断，不受某一职工在职期间限制（`own_iff`）。
- 对职工记录，只有请求中属于该职工在本单位工作期间、且落入第 2 条第（一）或（二）项的字段才保留，包括登记、缴费和相关补贴。即使在职，第（三）至（五）项中的待遇资格及领取、缴费年限及个人账户、其他权益信息也不能据此提供（`employee_iff`）。

甲单位已参保且持有效证明，职工 7 月入职并持续在职。6 月原单位缴费早于入职，8 月待遇领取超出项目范围，三项中只保留 8 月本单位缴费（`july_hire`）。月份仅用于此例。每次固定一家单位和一名职工，按核定的记录归属时点及任职事实逐字段判断，可表示多段任职。单段示例以首个在职时点和首个不再在职时点为界，空区间或倒置区间不放行职工字段（`spell_boundaries`）。

第 22 条禁止经办机构向任何单位和个人提供全库交换或超范围信息。全库交换、单位未参保或证明无效时，本路径均返回空列表（`blocked`）。模型不判定其他依据下的权限，包括第 15 条第 2 款本人或委托查询、第 17–21 条其他使用及查询程序，也不处理第 31 条的会计等材料特别规定和其他监管规则。

## 《企业年金办法》第 15 条的年度缴费上限

人力资源社会保障部、财政部令第 36 号，2017 年 12 月 18 日公布，2018 年 2 月 1 日起施行。核验第 15 条第 1 款前两句。[官方原文](https://zhrsj.zhuhai.gov.cn/gkmlpt/content/2/2714/mmpost_2714680.html) · [入库文本](../corpus/enterprise_annuity_measures.md) · [Lean](../CnLaw/Semantics/EnterpriseAnnuityCaps.lean)

以分为单位，W、E、P 分别为同一企业同一年度经核定的职工工资总额、企业缴费和全体职工个人缴费之和。第一句要求 `100 × E ≤ 8 × W`，第二句要求 `100 × (E + P) ≤ 12 × W`。`check` 分别给出两项结果，`passes_iff` 证明两项都满足才通过，且两项满足即通过。任一金额缺失时待核（`pending_iff`）。工资总额确为零时，仅两项缴费均为零才通过（`zero_payroll_iff`）。

`both_at_limit` 证明两项均取各自允许的最大整分额时通过。此时职工再多缴一分，仅合计超限（`combined_only_over`）。工资总额至少 25 分时，从职工缴费中移一分给企业承担，合计不变，仅企业超限（`employer_only_over`）。25 分是保证有一分可移的充分条件。模型不推定职工固定缴费 4%，也不核验协商过程、代扣代缴或方案整体合规性。

## 《企业年金办法》第 18 条个人账户分配额的五倍上限

人力资源社会保障部、财政部令第 36 号，自 2018 年 2 月 1 日起施行。模型核验第 18 条第二句的数值上限。第一句要求合理确定差距，第 17 条要求按方案分配，两者另行核实。

同一企业、同一期、同一组经核定的 n 名参加职工，以分计量企业缴费实际计入这些个人账户的总额 T 和最高额 M。排除个人缴费、收益及第 21 条暂未分配款。仅在当期企业缴费全部计入这组账户时，才可直接使用缴费总额。任一事实缺失、n = 0、M > T 或 T > M × n 时待核。人数为正、全部入账额为零时满足乘积不等式。

对一致的输入，`compliant_iff` 和 `exceeds_iff` 以 M × n ≤ 5 × T 和严格超出区分结果，无需舍入平均额。固定人数和总额，降低最高额且数据仍可实现时保持合规。在最高额增加一分仍不超过总额的前提下，恰好跨过上限的充要条件为 M × n ≤ 5 × T < M × n + n（`one_fen_crossing`）。

[第 18 条 / Art. 18](https://zhrsj.zhuhai.gov.cn/gkmlpt/content/2/2714/mmpost_2714680.html) · [Corpus](../corpus/enterprise_annuity_measures.md#L91) · [Lean](../CnLaw/Semantics/EnterpriseAnnuityAllocation.lean) · [#533](https://github.com/lean-cn-law/lean-cn-law/issues/533)

## 企业年金基金管理机构数量与角色冲突

[《企业年金基金管理办法》](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229553899666697.pdf#page=2)第 5–6 条。四部门令第 11 号于 2011 年 2 月 12 日公布，依第 88 条自同年 5 月 1 日施行，原试行办法同时废止。采用[人社部令第 24 号](https://www.moj.gov.cn/pub/sfbgw/flfggz/flfggzbmgz/201506/t20150624_145554.html)于 2015 年 4 月 30 日公布施行的[修订文本](../corpus/enterprise_annuity_fund.md)。

[AnnuityFundRoles](../CnLaw/Semantics/AnnuityFundRoles.lean) 按同一计划的完整名册和统一主体编号核验。受托人、账户管理人、托管人各须恰有一个主体，缺位或多家均不通过，重复记录只算一家。托管人不得是受托人或任一投资管理人。企业成立理事会受托时，该企业也不得是托管人。只有法人受托机构兼任账户管理人或投资管理人时，才能分别按相应业务资格援引第 6 条第 2 款。逐项核对不裁断同时兼任两职的许可范围。

结果仅覆盖上述机构条件。投资管理人名单即使为空，也只据此检查有无身份重叠。另须核查第 3 条合同、第 5 条按资产规模选任适量投资管理人、第 6 条第 1 款人员兼职限制及第 7 条业务隔离等要求。第 65 条第 1 款另要求法人受托机构设立集合计划时确定至少三名投资管理人。依第 87 条，国务院另有规定的从其规定。

## 企业年金基金管理办法第 56 条的账户管理费

[人社部等四部门令第 11 号，第 22 页](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229553899666697.pdf#page=22)。2011 年 2 月 12 日公布，第 88 条规定自同年 5 月 1 日起施行。采用 2015 年 4 月 30 日修订文本。适用前须排除第 59 条所涉改变本限额的调整和第 87 条所指国务院另有规定的情形。

> 第五十六条　账户管理人的管理费按照每户每月不超过5元人民币的限额，由建立企业年金计划的企业另行缴纳。
>
> 保留账户和退休人员账户的账户管理费可以按照合同约定由受益人自行承担，从受益人个人账户中扣除。

`CnLaw.Semantics.AnnuityAccountFee` 将第二款理解为承担方式的例外，两款共用 500 分上限。普通户指两类例外以外的账户。核验的是条文允许的路径，具体合同是否要求采用某一路径另行判断。

输入须先合并同户同月的全部收费，每户月恰好一行。账户类别和合同授权由外部核实。户数乘月数只适用于各月户数相同且记录齐全的情形，户数变动时按实际户月数计算。

## 企业年金方案何时因无异议生效

[《企业年金办法》](https://zhrsj.zhuhai.gov.cn/gkmlpt/content/2/2714/mmpost_2714680.html)（人力资源社会保障部、财政部令第 36 号，2017 年 12 月 18 日公布，2018 年 2 月 1 日起施行）第十条原文：

> 人力资源社会保障行政部门自收到企业年金方案文本之日起15日内未提出异议的，企业年金方案即行生效。

以第 6–8 条的建立和方案条件已经核实为前提。第 9 条按企业情况确定报送机关，中央所属、跨省和省内跨地区企业有专门规定。第 11 条变更后重新报送的文本另建记录。第 32 条废止原试行办法，施行时已生效方案的过渡变更另论。

[EnterpriseAnnuity.lean](https://github.com/lean-cn-law/lean-cn-law/blob/main/CnLaw/Semantics/EnterpriseAnnuity.lean) 中，每份 `Filing` 代表一次报送。主管部门未收到文本或收件早于报送，`objectionDeadline` 不给出期限。以收件为零点，按已核定的法定日序计，首次异议偏移量 0 至 15 均阻断本路径，空值表示已确认截至观察时无异议。证据不全不能按无异议输入。`silence_event_iff` 刻画 `effectiveBySilence` 返回生效时点的充要条件。期满后首次提出异议不改变期满时的判断，后续效力另论。

[人社部发〔2025〕77 号](https://rst.ln.gov.cn/rst/ztzl/shbxxx/cjshbxqk/2026020316041143738/index.shtml)涉及简易范本和网上备案。[上海办事指南](https://zwdt.sh.gov.cn/govPortals/bsfw/item/c6f5b2bd-ffe3-4363-9dd0-3c4eea01865e)列明受理后出具复函的时限。模型仅核验第十条，不以受理或复函替代收件，不推算具体日历日期或节假日顺延。

## 企业年金补缴的两项上限

《企业年金办法》第 16 条（人力资源社会保障部、财政部令第 36 号，2017 年 12 月 18 日公布，2018 年 2 月 1 日起施行）。实行企业年金后，企业因经营亏损、重组并购等当期不能继续缴费，经与职工一方协商可以中止。事由消失后，企业和职工恢复缴费，并可根据本企业实际情况按中止时的方案补缴。[部令原文](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211230641789213268.pdf) · [语料](../corpus/enterprise_annuity_measures.md) · [Lean](../CnLaw/Semantics/EnterpriseAnnuityMakeup.lean)

`check` 以已依法中止并恢复缴费为前提。输入同一次实际中止的时长和按中止时方案核定的对应金额，缺少依据时返回待核定（`pending_iff`）。模型约定拟补缴总量含此前已补部分，覆盖时段去重，两侧用相同的精确时间单位，金额用分。仅当两项均未超限时，两项超出值才同时为零（`within_caps_iff`）。恰好达到两项上限也符合这两项限制。即使金额有余量，多补一个月仍超期一个月，反之亦然。

这是一般规则核验。通过两项检查仍需另核方案对具体时段和金额的约定。模型不认定中止事由、协商事实或行业附加条件，不处理第 31 条参照适用和第 32 条旧方案过渡。

## 《企业年金办法》第 19–22 条：权益归属与换岗账户处理

人力资源社会保障部、财政部令第 36 号于 2017 年 12 月 18 日公布，自 2018 年 2 月 1 日起施行。第 32 条同时废止《企业年金试行办法》，并要求不一致的既有方案自施行之日起一年内变更。本次锁定整部 32 条正式文本，语义核验只覆盖第 19–22 条。 [人社部规章库 PDF](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211230641789213268.pdf) · [中国政府网转载](https://www.gov.cn/zhengce/2022-08/31/content_5711313.htm) · [锁定语料](../corpus/enterprise_annuity_measures.md) · [Lean 模块](../CnLaw/Semantics/EnterpriseAnnuity.lean) · [认领 #303](https://github.com/lean-cn-law/lean-cn-law/issues/303)

| 条款 | 核验规则 | 模型与定理 |
| --- | --- | --- |
| 第 19 条第 1、2 款 | 个人缴费及其投资收益自始全归个人。已计入个人账户的企业缴费及其投资收益可按约定自始全归个人，或随本企业工龄增加逐步归属，最长八年完全归属。法律没有统一的逐年比例。 | `VestingPlan`、`personal_always_vested`、`from_outset_full`、`agreed_rate_nondecreasing`、`full_at_or_after_eight_years` |
| 第 20 条第（一）至（五）项 | 任一事由成立即完全归属。分别记录达到法定退休年龄、完全丧失劳动能力、死亡、第 12 条方案终止、非因职工过错由企业解除、因企业违法由职工解除、合同期满因企业原因不续订、方案约定的其他情形。无成立事由才按方案的工龄归属比例。 | `FullVestingGround`、`ground_overrides_schedule`、`agreed_rate_without_ground`、`full_rate_vests_only_allocated` |
| 第 21 条第 1、2 款 | 暂未分配的企业部分与已入个人账户但未归属的企业部分，连同各自收益，计入企业年金企业账户，不是退还企业的自有资产。后续按方案确定的比例和办法计入职工个人账户。模型核验给定的再分配记账总额不超过企业账户余额，不推定计划比例、受领人或时点。 | `settle`、`settlement_conserves`、`one_fen_split_exactly`、`credits_rejected_iff`、`credits_conserve` |
| 第 22 条第 1、2 款 | 换单位后新单位已建立企业年金或职业年金的，个人账户权益应随同转入对应年金。新单位两种年金均未建立，或处于升学、参军、失业期间，可暂由原管理机构继续管理，或由法人受托机构发起的集合计划的保留账户管理。此保留分支中，原受托人是企业年金理事会的，由企业与职工协商选择法人受托机构。 | `accountTreatment`、`must_transfer_iff`、`corporate_retention_without_receiving_plan`、`council_retention_requires_agreement`、`account_handling_preserves_worker_equity` |

验收例固定一份每满一年归属八分之一的示例方案。第六年末，个人缴费 1,000 元及收益 200 元在两案均全归个人。已入账户的企业缴费 3,200 元及收益 800 元，在普通主动离职且无其他完全归属事由时归属 3,000 元，其余 1,000 元计入企业年金企业账户。改为非因职工过错由企业解除，适用第 20 条第（三）项，企业部分 4,000 元全归个人。新单位有接收计划时，两案个人账户权益分别为 4,200 和 5,200 元，均依第 22 条转移。八分之一是例设，不是法定比例。 [机检算例](../CnLaw/Semantics/EnterpriseAnnuity.lean)

模型以已核定的完整本企业工龄月、按整月节点生效的归属表和已查明的事由为输入。未查明不等于无事由。使用按缴费来源区分的非负账户净额，投资盈亏已反映在各余额，不另算收益或损失，也不对分数分取整。未建模的事项包括第 23 条方案终止后的账户处理、个案能否参加新计划、实际划拨、税和待遇领取。

配套经办规则核对至 2026 年 12 月 11 日。《企业年金基金管理办法》第 69 条补充企业年金转移及集合计划保留账户；人社部规〔2017〕1 号第六部分及第七部分第（四）项，以及人社厅发〔2017〕7 号第 10、15、16 条另规定企业年金与职业年金的衔接及经办。人社厅函〔2026〕89 号第 4、6、7 条规定归属比例与转移金额确认、基金项目及争议处理，第 11 条将企业年金与职业年金互转交由前述规则处理；该规程自 2027 年 1 月 1 日实施。本模型不提前适用这些经办流程。 [基金管理办法](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229553899666697.pdf#page=26) · [人社部规〔2017〕1 号](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202008/t20200818_1985413.html) · [人社厅发〔2017〕7 号](https://jlsi.jl.gov.cn/zcfgjjd/jgsydwylbx/201703/t20170315_7254213.html) · [人社厅函〔2026〕89 号](https://rsj.panjin.gov.cn/2026_07/27_08/content-569698.html)

这是现行规则核验，不登记为立法缺陷。

## 《企业年金办法》第 24、25 条的本人领取条件

人力资源社会保障部、财政部令第 36 号于 2017 年 12 月 18 日公布，自 2018 年 2 月 1 日起施行。模型仅核验在世职工本人从其企业年金个人账户直接领取的条件。适用的国家规定退休年龄和劳动能力丧失程度由外部核定。距该年龄的时间差在到龄前为负，恰好到龄为零，须用精确单位保留正负号。

依第 24 条第（一）项，达到该年龄或完全丧失劳动能力，任一条件即足以按月、分次或一次性领取，两者可以同时成立。以全部或部分账户资金购买商业养老保险产品的选择及相应合同待遇和继承权不在模型内。

第 25 条在各项事由均不成立时禁止提前提取。仅有第 24 条第（二）项出国（境）定居事由时，可根据本人要求一次性支付给本人。未提出要求时，模型不据此许可支付，也不推定定居事由不存在。第（三）项处理职工或退休人员死亡后的余额继承，超出在世职工本人领取的范围。

[部门规章原文](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211230641789213268.pdf#page=7) · [仓内语料](../corpus/enterprise_annuity_measures.md#L121-L129) · [Lean](../CnLaw/Semantics/EnterpriseAnnuityWithdrawal.lean)

## 《劳动争议调解仲裁法》第 27 条：申请仲裁时效

法律自 2008 年 5 月 1 日起施行。本次收录全部 54 条，语义核验只覆盖第 27 条。另核人社部《劳动人事争议仲裁办案规则》第 26–28 条。第 27 条所问的是申请是否在时效期间内。诉讼中能否提出仲裁时效抗辩仍由《劳动争议司法解释（二）》第 20 条的独立模型处理。[法律语料](../corpus/labor_arbitration_law.md) · [国家信访局转载全文](https://www.gjxfj.gov.cn/gjxfj/fgwj/flfg/webinfo/2014/05/1601761496835395.htm) · [办案规则](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229545889175624.pdf) · [解释（二）](../corpus/labor_dispute_interp2.md)

| 第 27 条 | 核验规则 | Lean 定理 |
| --- | --- | --- |
| 第 1 款 | 普通争议从已核定的知道或应当知道权利受侵害之日起适用一年期间。最后一日截止时点本身仍在期间内，晚于截止时点或次日才提交则超期。 | `ordinary_without_events`、`last_day_and_next`、`leap_year_example` |
| 第 2 款 | 一方对对方主张权利、向有关部门请求救济，或对方同意履行，已核实且发生在期间内时，从该日重新算一年。已届满后的行为不能作为该次中断。 | `timely_interruption_restarts`、`late_interruption_cannot_restart`、`known_expiry_never_becomes_timely` |
| 第 3 款 | 已核实的不可抗力或其他正当理由导致无法申请时，按完整暂停日核算。障碍消除后接续剩余期间，不重新取得一年。 | `suspension_preserves_remaining`、`suspension_on_nominal_end_resumes_with_zero_days` |
| 第 4 款 | 劳动关系存续期间发生的欠薪，劳动者在职时申请不受一般一年时效限制；劳动关系终止后，时效从终止日起算。 | `wage_exception_iff`、`wage_termination_starts_clock`、`wage_example` |

**复算。** 同一笔工资自 2022-06-20 起拖欠。劳动者如果在 2024-06-17 在职时申请，不受一年时效限制。如果劳动关系于 2024-06-18 终止，且没有其他时效事件，取核定的最后一日 2025-06-18，则当日截止时点或之前仍在期间内，次日已超期。普通争议也从 2024-06-18 起算时，若 2025-03-18 有一次有效中断，新的最后一日为 2026-03-18。同日开始中止且于 2025-06-18 恢复的独立对照中，原期间暂停 92 天，最后一日为 2025-09-18。对 2025-12-01 的申请，前者仍在期间内，后者已超期。两例均假设所列最后一日不顺延。[模型与复算](../CnLaw/Semantics/LaborArbitrationLimitation.lean) · [认领 #270](https://github.com/lean-cn-law/lean-cn-law/issues/270)

`assess` 接受已认定的请求性质、欠薪发生或权利受侵害的起算事实、劳动关系终止日及同一请求的有序时效事件。已核定的日历分别给出未顺延的一年末日和适用节假日等规则后的最后一日，不把一年写死为 365 天，也不把旧末日的顺延天数计入中止后剩余期间。最后一日还须输入是否晚于适用截止时点。日历或必要的截止时点待查、所录日期倒置，或中止区间不合条件时，限定期间分支保留 `none`。办案规则第 19 条允许在其未规定仲裁期间算法时参照民事诉讼规则，模型不据此预设第 27 条时效一律适用某种算法。

中止按完整日核算，首个暂停日须晚于模型已处理日期，不直接处理同日起算与中止、日内障碍或仅从顺延日开始的中止。两段连续且已核实的障碍可合并录入。其他同日事件的实际先后仍须事先核实。终止分支只接受起算日起的事件，主张、救济或履行承诺是否确属同一请求须先认定。核验不等于判定仲裁受理、时效抗辩或实体请求结果，也不判断届满后履行承诺对抗辩的其他影响。[办案规则第 19 条](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229545889175624.pdf#page=6) · [广州人社对终止后中断、中止的说明](https://rsj.gz.gov.cn/zmhd/cjwt/ldbz/content/post_11008913.html)

## 劳动仲裁开庭前的两道期限（第 35 条）

[《中华人民共和国劳动争议调解仲裁法》第 35 条](https://chinajob.mohrss.gov.cn/h5/c/2022-07-15/356212.shtml)（2008 年 5 月 1 日起施行）规定仲裁庭的通知义务、当事人的延期请求和委员会的决定权。[《劳动人事争议仲裁办案规则》](https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20200617/t0035_1388307.html)（人社部令第 33 号，2017 年 7 月 1 日起施行）第 38 条重申该程序，第 80 条明确规则中的五日、三日均为工作日。

在上述规则适用的一般程序中，取开庭日为工作日序号 H，向前数时不计开庭日，计入倒排所得的截止日。仲裁庭最迟应在 H − 5 将开庭日期和地点书面通知双方。分别核对申请人和被申请人的有效送达日，任一方未获通知、迟收、非书面或缺少日期或地点，均不满足双方法定通知要求（`notified_iff`、`both_iff`、`either_missing`、`either_late`）。

一方最迟可在 H − 3 以正当理由请求延期。两个截止日相差两个工作日，申请期限从开庭日倒排，独立于各方收件日。双方均在 H − 5 收到完整书面通知，一方在 H − 3 有正当理由提出请求，符合条件，仍须等劳动争议仲裁委员会决定。当天无正当理由只满足时间要求，H − 2 才申请则即使有正当理由也已迟于该期限。模型分别记录是否及时、是否符合请求条件和委员会决定（待定、同意或拒绝），不从前两项推导决定（`deadline_spacing`、`request_iff`、`decision_preserved`、`boundary_cases`）。

[Lean 模型](../CnLaw/Semantics/LaborArbitrationHearing.lean)要求事先核定同一工作日历上的序号、送达事实和理由是否正当。通知输入的 `none` 表示确认未通知。规则第 19、20 条涉及期间计算和送达，包括特定情形下的视为送达。模型不处理节假日换算、送达认定、简易处理（第 59、60 条）、集体争议特别通知（第 64 条）或缺席后果。

## 跨年弹性退休的最低缴费年限核验

全国人大常委会《决定》于 2024 年 9 月 13 日通过，第四项批准国务院《办法》，第五项自 2025 年 1 月 1 日起施行，并停止施行两份旧暂行办法中有关退休年龄的规定。人社部发〔2024〕94 号于 2024 年 12 月 31 日印发，自 2025 年 1 月 1 日起施行。语料保留《决定》全文、国务院《办法》第 1–9 条及四份附件，以及人社部发〔2024〕94 号印发通知正文及《暂行办法》第 1–14 条。骨架在《决定》语料中索引国务院《办法》的条、款，不把《决定》的五项改写成条。附件按出生年月展开合并单元格，不改变单元格文字，核验覆盖 408 个出生月和 15 个年度门槛。[《决定》及四份附件](../corpus/gradual_retirement_decision.md) · [中国政府网正式发布](https://www.gov.cn/yaowen/liebiao/202409/content_6974294.htm) · [附件表格的政府转载](https://www.guide.gov.cn/zwgk/fdzdgknr/flfg/gjfg/content_400014140) · [《暂行办法》语料](../corpus/flexible_retirement_interim_measures.md) · [北京市政府转载](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202509/t20250929_4213668.html)

| 法源 | 核验规则 | Lean 定义或定理 |
| --- | --- | --- |
| 《决定》第一、四、五项，国务院《办法》第 1 条、附件 1–3，《暂行办法》第 14 条 | 按已核定的原法定年龄组（男 60 周岁、女 55 或 50 周岁）从出生年月计算法定退休年月。以原法定退休月是否在 2025 年 1 月及以后判断改革边界，逐步加月并封顶。改革前已达到原退休年龄者不进入核验。 | `statutoryMonth`、`statutory_before_reform`、`statutory_first_step`、`statutory_capped`、`assess_none_iff` |
| 国务院《办法》第 2 条、附件 4 | 2025–2029 年为 180 月，2030 年起每年增 6 月，2039 年及以后为 240 月。 | `minimum_baseline`、`minimum_ramp`、`minimum_cap` |
| 国务院《办法》第 3 条，《暂行办法》第 1、2、4 条 | 日历窗口最多提前或延迟 36 月，提前不得早于原法定退休月。恰好 36 月仍在窗口内，但提前仍须满足原年龄下限。第 2 条的提前至少 3 个月书面告知及第 4 条的协商一致、提前 1 个月书面约定、不再延长和有关人员按龄办理，须独立核实。 | `DateAllowed`、`date_allowed_early_iff`、`date_allowed_at_or_after_iff`、`early_limit_iff`、`delayed_limit_iff` |
| 《暂行办法》第 7、9 条及国务院《办法》第 2 条 | 提前退休取所选退休年，按龄或延迟取法定退休年。经办机构核准的退休月次月开始领养老金，首领月及其年份不参与取档。 | `assess_early`、`assess_at_or_after`、`delayed_across_rising_year`、`early_december_threshold` |

**复算。** 1969 年 9 月出生的男职工法定退休月为 2030 年 12 月。选 2029 年 12 月提前退休，门槛为 180 月。179 月不达标，180 月恰好达标。若退休月获核准，2030 年 1 月开始领养老金，门槛仍是 180 月，不是 186 月。延迟至 2031 年 1 月退休，185 月不达标，186 月恰好达标，不改用 2031 年的 192 月。`acceptance` 核对上述数值，`assess_credited_boundary` 核对任一有效窗口的零缴费、少一个月和达到门槛的情形。[模型与定理](../CnLaw/Semantics/FlexibleRetirement.lean) · [认领 #289](https://github.com/lean-cn-law/lean-cn-law/issues/289)

本模型核验普通职工的日期和已核定缴费月数。`none` 表示日期不在模型适用范围，`some` 中的 `false` 表示日期有效而缴费不足。不认定职工年龄组、缴费记录、特殊工种或其他特别规定、延长缴费或一次性补缴资格、书面手续及经办审批结果。第 7 条已明确跨年取档，此处不登记为漏洞。[三部门有关司局答记者问](https://chinajob.mohrss.gov.cn/h5/c/2025-01-02/421886.shtml)

## 普通标准住宅尾盘分季申报

国家税务总局 2026 年第 3 号公告第六至八项适用于 2026 年 1 月 1 日前税务机关尚未出具清算受理通知书的项目。在有账可查、依法查账计征的项目中，按项目、所属季度和已核实的普通标准住宅类别归集完整的不含增值税收入与扣除额。单位面积扣除额以税务机关审核结果为依据，剔除清算时的相关转让税金，再据实扣除当次尾盘转让税金。审核结论出具前应递延申报的收入按第六项归入审核后的首个申报期。若有这类收入须归入某期，该期整体交由第六项的规则另行处理。[总局公告](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5246543/content.html) · [实施细则第 10、11 条](https://zhejiang.chinatax.gov.cn/art/1995/1/27/art_8409_11964.html)

模型证明当期增值额不超过扣除额 20% 时免税，超过 20% 且不超过 50% 时对全额增值按 30% 计算。总局算例中，收入 3,000 万元、扣除 2,800 万元，免税。对同一项目的两笔假设成交，119 万元和 121 万元各扣除 100 万元，同季申报为零，分季申报为 0 元和 63,000 元。模型使用分作输入，按百分之一分保存精确计算结果。算例给出各季申报时的计算值，售罄后是否重算及实际缴款取决于适用规则和实务证据。[总局解读及算例](https://fgk.chinatax.gov.cn/zcfgk/c100015/c5246546/content.html) · [#224](https://github.com/lean-cn-law/lean-cn-law/issues/224) · [Lean 模型](../CnLaw/Semantics/LandAppreciationTail.lean)

## 道路交通安全法及实施条例的语料骨架

[《中华人民共和国道路交通安全法》](../corpus/road_traffic_safety_law.md)收录 2021 年 4 月 29 日第三次修正版本的第 1–124 条。[《中华人民共和国道路交通安全法实施条例》](../corpus/road_traffic_safety_law_impl.md)收录 2017 年 10 月 7 日修订版本的第 1–115 条。语料清单锁定正式来源、版本及文件摘要，Lean 骨架核验条号连续性和可定位的条、款引用。两份文本保留原条文所列的 2004 年初次施行日期。[国家法律法规数据库（法律）](https://flk.npc.gov.cn/detail?id=ff8081817ab231eb017abd617ef70519) · [国家法律法规数据库（条例）](https://flk.npc.gov.cn/detail?id=ff8080816f3cbb3c016f40f566c10e23) · [法律官方转载](https://www.sdcourt.gov.cn/jningweisfy/385991/385992/7417885/index.html) · [国家行政法规库](https://xzfg.moj.gov.cn/front/law/detail?LawID=75)

实施条例第 52、69 条分别引用第 51、68 条的特定项。生成的引用边定位目标条，原文与项路径保留具体范围。道路交通事故损害赔偿司法解释第一部第 11 条两款可定位至道路交通安全法第 76 条，两部交通事故司法解释继续作为后续事故责任建模的补充法源。本次增量的验证范围为文本、编号、条款项结构与可解析引用。

## 增值税正式新表的跨期留抵

国家税务总局公告2026年第24号附件1主表、附件2主表填写说明（七）至（十二）：一般项目 0B03 取上一所属期 0B08；0B05、0B06 按表内有符号算式计算。只核验同一纳税人连续两个正式新表所属期，0B01、0B02、0B04 及起始 0B03 须为非负整数分。不判定抵扣资格或最终应纳税额。 [原始法源 / Official source](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5254020/content.html) · [模型边界 / Model scope](vat-credit-carryforward.md)

## 非居民企业股权转让分期收款的成本回收

国家税务总局公告2017年第37号第三条、第七条第三款、第十七条。仅对已确认适用源泉扣缴且已选择先回收成本的同一笔直接股权转让，复算分期收款的应税所得基数。不判断扣缴义务或适用税率。 [原始法源 / Official source](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5194755/content.html) · [模型边界 / Model scope](nonresident-equity-installments.md)

## 阆中河滩地租金案的救济范围

2020 年，四川阆中一村民小组在租金分配方案中排除符合该家庭条件的出嫁妇女。听证时村组只同意把史某某一人纳入。史某某坚持起诉，检察机关支持起诉，同年 12 月法院撤销涉案条款。省检察院的公开记录载明，村组随后依判决调整方案，将史某某等数十名妇女纳入并重新分配租金。公开材料可核到重分配，个人实领金额和日期待进一步材料确认。[四川省检察院案例材料，第 14–16 页](https://www.sc.jcy.gov.cn/tzgg/jcgg/202404/P020240428616488473495.pdf#page=14)

本案发生时，2018 年修正的《妇女权益保障法》第 32、33 条保护集体收益分配中的平等权利，《物权法》第 63 条第 2 款提供撤销侵权决定的救济。现行法对照见《妇女权益保障法》第 55、56 条、《民法典》第 265 条第 2 款，以及 2025 年 5 月 1 日起施行的《农村集体经济组织法》第 8、13、18、56、57、64 条。现行法下，婚后是否已取得另一农村集体经济组织的成员身份，要单独核实。原案记载在嫁入地未取得承包地，该事实与成员身份分开记录。村民小组在何种条件下依法代行相关职能也须核实。[案发时的妇女权益保障法](https://www.12371.cn/2020/06/10/ARTI1591746655756849.shtml) · [物权法](https://www.audit.gov.cn/n7/n34/n58/c109665/content.html) · [现行妇女权益保障法](https://www.spp.gov.cn/spp/fl/202210/t20221030_591251.shtml) · [民法典](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html) · [农村集体经济组织法](https://fgs.moa.gov.cn/flfg/202409/t20240911_6462349.htm)

模型给其他分配条件均已核实的两名参与人输入相同的排除条件。给一人破例只改变这一个人的入选结果，撤销共同适用的排除条款才使两人均可入选。其他分配资格仍不明时，结果继续待核，实际付款另据记录。两人算例中的第二人用于对照，无需提供其真实身份或个人收款。 [#262](https://github.com/lean-cn-law/lean-cn-law/issues/262) · [Lean 模型](../CnLaw/Semantics/CollectiveDistributionRemedies.lean)

## 残疾人机动轮椅车登记中的住所和户籍

北京市交管局 2026 年 12 月 2 日发布的首次登记指南在第四部分分别列出本市住所和本市户籍要求。自 2026 年 5 月 1 日施行的《北京市非机动车管理条例》第 14、15、20 条规定登记、材料与查验，并授权制定登记具体办法。北京专项登记规定第三部分另将普通居民的首次登记指向户口所在地，对军人规定按居住地办理。本节复算指南的市级住所和户籍条件，具体机关按专项规定另核。个案实际结果及户籍门槛的依据仍需经办决定或其他权威材料支持。[北京指南](https://jtgl.beijing.gov.cn/jgj/93950/jwgk/fjdcgl/744001086/index.html) · [北京条例](https://www.bjrd.gov.cn/rdzl/dfxfgk/dfxfg/202512/t20251201_4315157.html) · [北京专项登记规定](https://jtgl.beijing.gov.cn/jgj/93950/jwgk/fjdcgl/606505/index.html)

杭州 2018 年修订的旧《杭州市残疾人机动轮椅车管理办法》第 8 条第 2 项要求本市市区常住户口。地方性法规于 2026 年修改为向车辆所有人住所地申请。杭州市政府令第 355 号修订后的办法第 5、8 至 10 条在住所地办理，允许非本市户籍申请人提交居住登记凭证或居住证，其他身体、材料、车辆及驾驶安全条件分别核实。2025 年全国人大常委会法工委备案审查报告涉及此类户籍限制，报告没有列出北京个案。[杭州旧办法](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=66635) · [杭州修法决定](https://hzdaily.hangzhou.com.cn/hzrb/2026/04/14/article_detail_1_20260414A053.html) · [杭州市政府令第 355 号](https://zfgb.hangzhou.gov.cn/9/106220263/t109220263064/530493.shtml) · [备案审查报告](https://news.bjd.com.cn/2025/12/27/11489497.shtml)

两个假设申请人具有相同本地住所和有效住所材料，其他条件均经核实，仅户籍不同。北京指南与杭州旧户籍条件筛出不同结果，杭州现行居住凭证路径允许二人均通过该项核验。模型把住所资格筛查与具体办理机关分开。按住所地确定办理机关的函数用于杭州现行这类路径。非本市户籍申请人是否持有有效居住凭证待查时，杭州居住凭证路径仍待核。旧版地域范围由适用依据先核定。 [#245](https://github.com/lean-cn-law/lean-cn-law/issues/245) · [Lean 模型](../CnLaw/Semantics/WheelchairRegistration.lean)

## 遗赠接受期限与诉讼当事人

本题适用2021年1月1日起施行的《民法典》和继承编解释（一）。旧《继承法》第25条使用“两个月”，跨时期事实需另审时际适用。依解释（一）第34条，诉讼中口头放弃经法院制作笔录并由本人签名也可成立。有效遗嘱将个人财产指定给法定继承人与赠与法定继承人范围以外的朋友，分别接入既有继承人与受遗赠人规则。遗嘱继承人放弃继承须在遗产处理前依法表示。继承开始后才知道遗赠的受遗赠人，按有证据支持的知悉日计算。无法确定日期时保留待认定结果。

生前已知遗赠的对照保留两项依据。石景山法院案例释法以死亡日为起点，原案的受遗赠人很快知道死讯。最高法2026年11月10日公布的征求意见稿第12条第1款提出从知道死亡之日起计算，作为拟议规则单列。截至2026年12月11日，此处引用的是公开征求意见文本。设1月10日死亡、3月26日知死讯、3月27日作出有效接受表示。按两种口径，第60日分别为3月11日与5月25日，前者逾期，后者及时。这是迟知75天的假设算例。若死亡当日即知死讯，两种口径在末日不顺延的情形下均判第60日在期内、第61日逾期。通用多解释内核记录同一见证的结论分歧。将案例外推到迟知场景尚待实证，征求意见稿按拟议分支处理，两者均不作为该假设的既定现行规则。

期间从次日计数，依法确定的首个工作日承接落在法定休假日的末日。末日接受与次日接受分列；最后一日依《民法典》第203条确定适用截止时刻。`proceduralStep` 分别核验最后一日的声明和程序审查时点。时刻待证时保留待核。解释（一）第44条适用于诉讼开始后。已及时接受遗赠，或者尚在期内且没有放弃权利的人，不愿参诉时应追加为共同原告。声明本身或其日期待证时保留待核。受遗赠人及时放弃或届满沉默则不再列为当事人。 [《民法典》第201、203、1121、1124、1133条](https://www.court.gov.cn/zixun/xiangqing/233181.html) · [解释（一）第44条](https://www.court.gov.cn/zixun/xiangqing/282091.html) · [石景山法院案例](https://sjsqfy.bjcourt.gov.cn/article/detail/2024/02/id/7818576.shtml) · [解释（二）征求意见稿第12条](https://www.court.gov.cn/hudong/xiangqing/516691.html)

[LegacyAcceptance](../CnLaw/Semantics/LegacyAcceptance.lean) · [#172](https://github.com/lean-cn-law/lean-cn-law/issues/172)

## 《公司法》公积金提取、补亏顺位与简易减资分红限制（`CnLaw/Semantics/CompanyReservesWaterfall.lean`，共 37 条公开语义定理）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《公司法》第210条第1–4款 | 先补以前年度亏损、10% 法定公积金按分上取整精确等价、50% 停提线“字面触发 vs 差额补足”双口径对照及年度利润分配下限与守恒核验 | `statReserve50PctReached`, `halfRegCapitalCeilFen`, `tenPctCeilFen`, `ReserveCapMode`, `AnnualProfitInput`, `minStatutoryReserveFen`, `maxPostStatutoryProfitFen`, `ProfitAllocationPlan`, `profitAllocationFloorAndBalance` | `halfRegCapitalCeilFen_iff`, `tenPctCeilFen_iff`, `tenPctCeilFen_le_self`, `tenPctCeilFen_eq_div_of_dvd`, `art210_prior_loss_absorption_conserved`, `art210_none_iff`, `art210_no_profit_after_loss_zero_extraction`, `art210_literal_50pct_cliff_universal`, `art210_literal_vs_capped_concrete`, `art210_capped_monotone_distributable`, `art210_capped_never_overshoots_50pct`, `art210_capped_agrees_away_from_cap`, `art210_allocation_conserved`, `art210_no_dividend_when_loss_uncovered` |
| 《公司法》第214条第2款、第225条第1–2款（联动财政部财资〔2025〕101号一（一）） | 任意公积金 → 法定公积金 → 合规可补亏资本公积金 → 简易减资补亏严格顺位瀑布、全账目守恒与简易减资金额与公告条件、按同一账目核对已先补亏的凭证 | `LossCoverScope`, `LossCoverInput`, `LossCoverResult`, `coverLossWaterfall`, `Art225ReductionRequest`, `art225ReductionPlanChecks`, `art225AfterReservesApplied` | `loss_waterfall_none_iff`, `loss_waterfall_conserved`, `loss_waterfall_stat_priority`, `loss_waterfall_capital_reserve_priority`, `loss_waterfall_simple_reduction_priority`, `loss_waterfall_scope_bounds`, `art225_request_none_iff`, `art225_request_valid_iff`, `art225_request_rejects_violations` |
| 《公司法》第225条第3款（联动第210条第1、3款） | 简易减资完成瞬间必禁分红、单靠 10% 法定公积金的 5 倍利润解禁下界（单年、多年度整除及上取整尾差界）、任意公积金 0.5 倍加速解禁及第210条提取义务分离效应 | `art225DividendLockCleared`, `totalFloorTenPct`, `totalCeilTenPct` | `art225_dividend_lock_none_iff`, `art225_dividend_lock_pass_iff`, `art225_post_reduction_blocks_immediate_dividend`, `art225_statutory_only_requires_5x_profit`, `totalFloorTenPct_mul_le`, `art225_multiyear_statutory_floor_requires_5x_profit`, `totalCeilTenPct_mul_le`, `art225_multiyear_statutory_ceil_requires_5x_bound`, `art225_discretionary_reserve_accelerates_unlock`, `art225_unlock_does_not_waive_art210_statutory_extraction`, `art225_full_lifecycle_concrete` |

适用边界：与既有 `CompanyLaw.lean` 第 214 条第 3 款转增资本 25% 留存底线互不重叠；以注册资本为正、经审计财务数据及财资〔2025〕101 号可补亏资本公积金净额范围经外部核实为前提；决议程序、债权人公告/附注披露、第 210 条第 4 款分红比例约定及第 211、226 条违规责任另行核定，不新增 `SEMANTIC_FAULTS`。

## 机关事业单位职业年金办法第 4、6、7 条

国办发〔2015〕18 号于 2015 年 3 月 27 日印发，财政部于 2015 年 4 月 6 日公布。依第 16 条，自 2014 年 10 月 1 日起实施。锁定语料收录 17 条正文，生成骨架为 `CnLaw.Generated.OccupationalAnnuityMeasures`。[财政部原文](https://www.mof.gov.cn/zhengwuxinxi/zhengcefabu/201504/t20150406_1213145.htm) · [锁定语料](../corpus/occupational_annuity_measures.md) · [Lean 模型](../CnLaw/Semantics/OccupationalAnnuity.lean) · [认领 #322](https://github.com/lean-cn-law/lean-cn-law/issues/322)

| 条款 | 核验规则 | Lean 定理 |
|---|---|---|
| 第 4 条第 1 款、第 7 条第 1 款 | 单位按工资总额缴费 8%，个人按本人缴费工资缴费 4%（由单位代扣）。单位和个人缴费基数与机关事业单位工作人员基本养老保险缴费基数一致。计入该个人账户的单位份额另按个人缴费基数乘 8%，个人缴费直接计入。 | `contribution_rates_exact`、`post_total` |
| 第 6 条第 1 款 | 个人缴费均为实账。财政全额供款单位的单位缴费先记账，非财政全额供款单位的单位缴费直接实行实账积累。 | `post_fully_fiscal`、`post_not_fully_fiscal`、`post_personal_always_cash`、`post_zero`、`post_one_fen` |
| 第 6 条第 1 款，退休前记实 | 在财政全额供款单位的退休路径上，以核实的同级财政实际拨付为依据，将尚未记实的单位余额转为实账。按日核验时，退休日前一日符合时间条件。同日凭证不能证明先于退休，不据此判断迟延或不合规。已经实账积累的部分不重复计入。 | `fund_some_iff`、`fund_none_iff`、`fund_last_day`、`fund_retirement_day`、`fund_conserves`、`fund_cannot_repeat` |

个人缴费基数为 10,000 元时，个人 400 元在两类单位都进入实账。单位计入本人账户的 800 元，在财政全额供款单位先记账、待退休前由同级财政按规定拨付记实，在非财政全额供款单位直接进入实账（`ten_thousand_yuan_postings`）。这是缴费本金算例，仅凭此例不能确定退休前实际应拨金额。

模型输入已核定的缴费基数和供款类别，以二十五分之一分保留精确结果，不推定舍入。第 6 条规定按国家统一公布的记账利率每年计息，模型不计算利息。退休前记实以外部核定的尚未记实本息余额，以及已核对归属于该个人账户的实际到账凭证为输入。未足额拨付或凭证不符时，模型不确认已全额记实，不判断部分实收如何入账、补拨程序或退休资格。第 4 条第 2 款的费率调整机制、第 6 条的利息和投资运营、第 7 条第 2 款的收益入账，以及其他记实路径、年金转移和待遇均不在模型内。本题是规则核验，不登记缺陷。

财会〔2021〕19 号自 2022 年 1 月 1 日起施行。附件第三（一）区分未记实前备查登记本息与记实时按实收金额确认缴费收入。附件明细科目 40010202、40010203 另涵盖政策调整以及退休以外的记实情形，本模型不处理这些路径。[财政部印发通知](https://kjs.mof.gov.cn/zt/zfkjzz/fylkj/202109/t20210910_3752030.htm) · [会计处理规定附件](https://kjs.mof.gov.cn/zt/zfkjzz/fylkj/202109/P020210910543309722538.pdf)

## 机关事业单位职业年金办法第 9 条第（一）项

国办发〔2015〕18 号，自 2014 年 10 月 1 日起实施。工作人员达到国家规定的退休条件并依法办理退休手续后，由本人选择按月领取职业年金待遇的方式。[财政部原文](https://www.mof.gov.cn/zhengwuxinxi/zhengcefabu/201504/t20150406_1213145.htm) · [锁定语料](../corpus/occupational_annuity_measures.md) · [Lean 模型](../CnLaw/Semantics/OccupationalAnnuityElection.lean) · [认领 #535](https://github.com/lean-cn-law/lean-cn-law/issues/535)

| 问题 | 核验规则 | Lean 定理 |
|---|---|---|
| 能否首次选择 | 退休条件、合法手续、本人选择、既往选择状态、申请方式任一不明即待核。事实齐备时须满足前三项，并确认此前未选，才能首次选择。 | `pending_iff`、`prerequisites_unmet_iff`、`first_choice` |
| 两种方式有何区别 | 一次性购买商业养老保险产品后，依据保险契约领取待遇并享受相应继承权。另一种方式按本人退休时对应的计发月数计发月待遇，发完为止，个人账户余额可继承。 | `insurance_terms`、`account_terms` |
| 选定后能否更改 | 同一方式维持原选择。两种方式自选定起均不得改为另一种，涵盖尚未领取及按计发月数领取 3 个月后改选的情形。 | `same_method`、`change_denied_iff`、`before_first_payment`、`after_three_months` |

既往选择以已核实的本人有效选择为前提。模型不计算待遇金额，不解释保险契约，不确定继承人，不处理第（二）（三）项。本次规则核验不登记缺陷。

## 城乡养老保险制度衔接暂行办法第 5–7 条

[财政部发布的办法](https://www.mof.gov.cn/gp/xxgkml/shbzs/201403/t20140304_2512271.htm)为人社部发〔2014〕17 号，2014 年 2 月 24 日印发，第 11 条规定自 2014 年 7 月 1 日起施行。[锁定语料](../corpus/pension_system_transition.md)收录正文 11 条，生成骨架为 `CnLaw.Generated.PensionSystemTransition`，条号检查见 `pension_system_transition_numbering_ok`。语义见 [PensionSystemTransition.lean](../CnLaw/Semantics/PensionSystemTransition.lean)。

| 条款 | 核验规则 | Lean 定理 |
|---|---|---|
| 第 5 条，居保转职保 | 居保个人账户全部储存额划转；居保缴费月不并入、不折算。 | `to_employee_keeps_months_and_transfers_balance` |
| 第 6 条，职保转居保 | 职保个人账户全部储存额划转；职保缴费月并入居保，与不重叠的居保月合计。 | `to_resident_combines_months_and_transfers_balance`、`to_resident_month_iff` |
| 第 7 条，两向相同 | 比对公历年月，重叠月只保留职保来源。对应的居保个人缴费和集体补助退还本人。 | `resident_only_iff`、`credited_nodup`、`refund_eq_annual_formula`、`no_overlap_no_refund`、`settlement_conserves` |

输入为已依法确定的转入方向、两边已核定的缴费月、清退前的个人账户储存额（分）及按年度核定的居保两项本金。人社厅发〔2014〕25 号附件 2《城乡养老保险制度衔接经办规程（试行）》第 6–8 条区分划转和由转入地清退。每年的清退额为个人缴费本金与集体补助本金（含社会资助）之和除以 12，再乘同年实际重叠月数，各年分别计算后相加。模型分别列出两项清退，不把政府缴费补贴或利息列入第 7 条的本人退款。以十二分之一分精确记账，不推定舍入、地方特殊口径或实际入账结果。[经办规程官方转载](https://www.hlj.gov.cn/hlj/c108094/201407/c00_30644466.shtml) · [人社部发〔2019〕84 号第 68 条仍指向该经办规程](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202509/t20250930_4214790.html)

验收算例中，居保为 2024 年 1–6 月，职保为 3、4、9 月。职转居将职保账户的 500 元划入居保，3、4 月仅以职保来源计一次，合计 3 个职保月和 4 个居保月，共 7 个月。居转职将居保账户的 200 元划入职保，仅计 3 个职保月。年度个人缴费本金 120 元、集体补助本金 36 元，两向均清退个人缴费 20 元及集体补助 6 元，转入方清退后的账户对账值均为 674 元。两向算例由 `six_months_to_resident` 和 `six_months_to_employee` 核验。

重复月份、重复居保年度、空的居保年度记录和居保余额不足清退均返回 `none`，表示台账须复核，不是法律上的资格否决。月册有效且居保余额恰好等于清退额时可完成对账，清退后只余职保账户原有储存额（`exact_resident_balance_accepted`）。模型不核定缴费月本身、退休资格、领取地、养老金金额或第 8 条重复领取待遇的追退。此处是规则核验，不登记缺陷。

## 《公司法》股东催缴失权生命周期状态机与减资窗口挤压（`CnLaw/Semantics/CompanyForfeitureLifecycle.lean`，共 32 条公开语义定理）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《公司法》第47条第1款、第98条第1款、第107条 | 有限责任公司 5 年历法出资截止日精确边界、股份有限公司发起人成立前全额实缴充要条件及第 51、52 条跨组织形式适用 | `CompanyForm`, `art51Art52AppliesTo`, `llcFiveYearDueDayValid`, `jscPromoterPaidUpfrontValid` | `art47_llc_due_day_none_iff`, `art47_llc_due_day_valid_iff`, `art47_llc_five_year_exact_boundary`, `art98_jsc_upfront_none_iff`, `art98_jsc_upfront_valid_iff` |
| 《公司法》第51条第1款、第52条第1–2款（联动第73、75、124、128条与《民法典》第201、203条） | 确定性催缴失权状态机、书面催缴与 ≥ 60 日宽限期、最后一日提前失权拒否、部分缴款与已实缴股权保护、失权后不可普通缴款恢复及 6 个月处置与逾期补缴互斥 | `BoardApproval`, `boardApprovalValid`, `EquityState`, `stepPay`, `art51CallRequired`, `stepSendCallNotice`, `GraceCutoff`, `stepSendForfeitureNotice`, `stepDisposeWithin6Months`, `stepTriggerOtherShareholdersLiability` | `boardApproval_multi_none_iff`, `boardApproval_multi_pass_iff`, `art52_stepPay_conserves_capital`, `art52_stepPay_full_clears_debt`, `art52_stepPay_partial_reduces_unpaid_only`, `art52_pay_after_forfeiture_none`, `art52_call_some_iff`, `art52_call_rejects_defects`, `art52_forfeiture_requires_prior_call`, `art52_forfeiture_some_iff`, `art52_forfeiture_rejects_last_day_of_grace`, `art52_forfeiture_rejects_oral_or_invalid_board`, `art52_forfeiture_preserves_paid_equity`, `art52_disposal_and_liability_exclusive`, `art52_post_forfeiture_preserves_capital`, `art52_backfill_requires_verified_noncompletion`, `disposal_capital_distinguishes_cancellation` |
| 《公司法》第52条第1–3款、第224条第2款（对照第225条第1款） | 发信生效 vs 到达起算 30 日异议起诉时间差、异议期跨过早期股权转让节点，以及第 224 条第 2 款 45 日债权人公告异议期对 6 个月处置期的全称窗口挤压与全链路具体算例 | `art52ObjectionDeadline`, `art52ObjectionFilingTimely`, `Art224ReductionSchedule`, `art224NominalScheduleValid`, `art224NominalCreditorWindowEnd`, `art224NominalCreditorWindowFits`, `art224CanApplyInDisposalWindow`, `art224CreditorProtectionEndsByDeadline` | `art52_objection_rejects_impossible_receipt`, `art52_objection_missing_receipt`, `art52_objection_timely_iff`, `art52_dispatch_vs_receipt_asymmetry`, `art52_objection_window_can_outlive_early_disposal`, `art224_fits_none_iff`, `art224_announcement_window_requires_later_day`, `art52_art224_window_squeeze_universal`, `art52_art224_max_announce_delay_squeeze`, `art52_full_lifecycle_concrete` |

适用边界：与既有 `CompanyLaw.lean`（第 52 条第 2 款+第 66 条第 3 款表决权分母多解释复核及按分最大余数法补缴算法）及 `CompanyTransactions.lean`（第 266 条第 2 款存量公司过渡）互不重叠；5 年及 6 个月自然历法届满日由调用方依《民法典》第 201–203 条核定后传入；会议召集通知、失权股东兼任董事回避争议、非货币出资评估交付及第 49–51 条赔偿责任另行核定，不新增 `SEMANTIC_FAULTS`。

第 51 条的催缴义务独立于第 52 条失权所需的宽限期。失权通知与股东异议分别使用核定的截止日期和时刻。处置模型接收已核实依法完成的事件，其他股东补缴须查明两种处置均未按期完成。2026 年登记材料规范适用时，公告第 45 日若恰为六个月末日，期限内已无申请日。

## 标准工时制全日制加班费与补休

《劳动法》1994 年本自 1995 年 1 月 1 日起施行。入库的是自 2018 年 12 月 29 日起生效的第二次修正本，共 107 条。第 44 条规定三类加班的最低报酬，第 51 条规定法定休假日期间依法支付工资。人社部发〔2025〕2 号自 2025 年 1 月 1 日实施，第三部分同时废止劳社部发〔2008〕3 号。二号通知的正文采用中国政府网版本，实施日期以商务部法规库登记交叉核对。 [《劳动法》语料](../corpus/labor_law.md) · [市场监管总局文本](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d9aa750028b14b99a776cb93726a360d.html) · [2018 年修改决定](https://www.caac.gov.cn/XXGK/XXGK/FLFG/201901/t20190110_193990.html) · [工资折算通知语料](../corpus/work_time_wage_conversion_2025.md) · [商务部法规库](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=101414)

| 法条或段落 | 适用规则与边界 | 机检定理 |
| --- | --- | --- |
| 《劳动法》第 44 条第（一）项 | 用人单位安排延长工作时间，最低为小时工资基数 × 加班小时 × 150%。补休不改变该最低额。 | `minimum_extended`、`comp_irrelevant_outside_rest_day` |
| 第 44 条第（二）项 | 休息日安排工作又不能安排补休，最低为小时工资基数 × 加班小时 × 200%。已安排且经核定足以替代所核算时段的补休，该时段不触发这项 200% 给付。待核定的补休不能按已安排处理。 | `minimum_rest_without_comp`、`minimum_zero_iff`、`unavailable_iff` |
| 第 44 条第（三）项、第 51 条 | 法定休假日安排工作，最低另付小时工资基数 × 加班小时 × 300%。补休不改变该最低额，也不影响第 51 条的普通工资义务。 | `minimum_holiday`、`comp_irrelevant_outside_rest_day`、`payable_positive` |
| 人社部发〔2025〕2 号第一、二部分 | 制度月工作日为 `(365 − 104 − 13) / 12 = 248 / 12`，通知列示为 20.67 天。折算日、小时工资时保留 13 天带薪法定节假日，月计薪天数为 `(365 − 104) / 12 = 21.75`，折合 174 小时。已核定的月工资基数按 174 小时折算小时工资。 | `notice_divisors` |

已核定月工资基数 17,400 元，按每日 8 小时折合 100 元/小时。用人单位安排加班 2 小时，即使另安排补休，延长工作时间仍至少应付 300 元，法定休假日仍至少应另付 600 元。休息日安排了符合要求的补休时，该项加班费为 0 元，不能安排补休时最低为 400 元。模型用整数分作输入、用正分母分数保留不足一分的结果，不预设取整规则。补休在三类情形中的差异与《工资支付暂行规定》第 13 条、人社部中国就业网的标准工时案例说明一致。 [Lean 模型与 `acceptance` 算例](../CnLaw/Semantics/LaborOvertime.lean) · [《工资支付暂行规定》](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020220105606656151693.pdf#page=3) · [中国就业网案例说明](https://chinajob.mohrss.gov.cn/h5/c/2021-06-21/310654.shtml)

本节只核验现行规则。模型假定全日制标准工时、用人单位安排工作、加班类别及分钟数均已查明，不认定工资基数构成、补休是否足量或及时，也不判断加班安排本身是否合法。不能仅以周末或连休日期判断其法律类别。零工资基数不予计算，正基数下零加班时长应付加班费为零。模型不覆盖特殊工时制度、普通工资、既付款追抵或个案责任，不登记缺陷或修法建议。 [议题 #334](https://github.com/lean-cn-law/lean-cn-law/issues/334)

## 劳务派遣劳动合同的书面形式与两年下限

[人社部令第 22 号](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229555505969637.pdf)于 2014 年 1 月 24 日公布，2014 年 3 月 1 日起施行。[《劳务派遣暂行规定》第 5 条](../corpus/labor_dispatch_interim_rules.md#L33)规定：“劳务派遣单位应当依法与被派遣劳动者订立2年以上的固定期限书面劳动合同。”

[《劳动合同法》第 58、59 条](../corpus/labor_contract_law.md#L325-L331)（2012 年修正，2013 年 7 月 1 日起施行）和暂行规定第 7 条第（三）、（十）项区分劳动合同期限、派遣期限和派遣协议期限。劳动合同也要载明派遣期限。仅有单位间协议时，劳动合同情况待核。第 3 条的 6 个月界限针对临时性岗位的存续时间。

[模型](../CnLaw/Semantics/LaborDispatchContract.lean)限于施行后新订合同的核验，适用时点和主体关系由外部查明。第 2 条范围内，第 25 条仅豁免岗位和比例限制，第 27 条已认定实为派遣的名义外包等照常检查。第 26 条所列派往境外工作或派往家庭、自然人处提供劳动的情形排除。未认定的关系待核。

已确认未订合同或未采用书面形式的，缺少书面合同。其他书面合同期限类型单列，仅说明与本条固定期限类型不符，不裁断无固定期限合同的效力。只有书面固定期限合同按约定整月数比较，1 至 23 个月不足，24 个月起满足。零值、未查明或无法精确用整月表示的期限交回复核，不取整。任务期限在所有分支均不影响结果。

## 派遣劳动者职业病诊断与鉴定

[《劳务派遣暂行规定》](https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20240813/t0035_1427021.html)（人社部令第 22 号，2014 年 1 月 24 日公布，3 月 1 日起施行）[第十条第二款](../corpus/labor_dispatch_interim_rules.md#L87)适用于被派遣劳动者申请职业病诊断、鉴定时。先核定时际和第 2 条主体范围。第 26 条排除将本单位劳动者派往境外工作或派往家庭、自然人处提供劳动的情形。第 27 条纳入名为承揽、外包等而实际按派遣用工的情形。第 25 条的岗位和比例豁免不免除本款义务。

[DispatchDiagnosis](../CnLaw/Semantics/DispatchDiagnosis.lean) 在范围外或未申请时返回 `none`。申请诊断、鉴定或两者时，即使材料清单为空，也单独核验用工单位是否负责处理。逐案查明所需材料及归属，分别按项去重后输入。用工单位须如实提供职业史、职业危害接触史、工作场所职业病危害因素检测结果等所需资料，模型分列缺件与不实。劳务派遣单位须提供其他所需材料，单列缺件。三条材料归属定理对任意清单逐项给出充要条件。

`workplace_test_only` 核验四类材料均需要的情形。用工单位已办理并如实提供两份历史资料，派遣单位已交齐其他材料，仍仅列用工单位缺检测结果。本模型不判断第一款的工伤责任、诊断结论或诉讼举证责任。

## 劳务派遣 10% 上限与第 25 条豁免

《劳动合同法》2012 年修正本自 2013 年 7 月 1 日起施行。第 66 条第 3 款授权国务院劳动行政部门规定比例。《劳务派遣暂行规定》为人社部令第 22 号，2014 年 1 月 24 日公布，3 月 1 日起施行。入库正文共 29 条，以上海市人社局官方转载为来源，与税务总局法规库全文交叉核对。仅在常态比例规则经核定适用时才计算比例，经核定的第 25 条豁免单独输出。模型不计算第 28 条的过渡调整或既有协议继续履行。第 26 条所列排除情形也不作比例判定。 [第 66 条官方文本](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) · [上海市人社局全文](https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20240813/t0035_1427021.html) · [税务总局法规库](https://fgk.chinatax.gov.cn/zcfgk/c100013/c5195227/content.html) · [语料快照](../corpus/labor_dispatch_interim_rules.md)

| 法条 | 规则及输入边界 | Lean 声明 |
|---|---|---|
| 《劳动合同法》第 66 条第 3 款、暂行规定第 4 条第 1–3 款 | 以依法可以与劳动者订立劳动合同的用人单位为核算主体。采用同一主体、同一时点、去重后的人数，分母为单位订立劳动合同人数加使用的被派遣劳动者人数。分母为正时，精确比较 `10 × 派遣人数 ≤ 用工总量`。零用工总量不计算比例。 | `Counts.workforce`、`ExactRatio`、`ordinary_within_cap_iff`、`ordinary_above_cap_iff`、`ordinary_no_workforce_iff` |
| 暂行规定第 25 条 | 明列外国企业常驻代表机构、外国金融机构驻华代表机构，以及船员用人单位以派遣形式使用国际远洋海员。豁免仅覆盖依法核定的派遣使用范围，不是比例达标或整体合法。其他情形不能仅凭条文中的“等”推定为豁免。普通与豁免派遣并存而核算口径未定时，保留待复核，不推定全单位豁免，也不自行从分子或分母扣人。 | `Article25Basis`、`Scope`、`art25_exemption`、`unconfirmed_scope_requires_review` |
| 暂行规定第 27 条 | 以承揽、外包等名义但已查明按派遣用工形式使用的人员，同时计入分子和分母。真正外包人员不计入。模型不认定外包性质，证据或人数未核定时不把未知人数当作零。 | `Counts.dispatched`、`art27_counts_both`、`genuine_outsourcing_irrelevant`、`ordinary_needs_counts` |

90 名直签加 10 名派遣为 `10/100 = 10%`，未超限。增 1 名派遣（包括另 1 名已查明实为派遣的名义外包人员）是 `11/101 > 10%`。如额外 1 人属于真正外包，仍为 `10/100`。`at_cap_then_one_more` 证明任何正用工总量恰达上限时，同一单位直签人数不变，增加 1 名按第 27 条计入的派遣人员即超限。第 25 条也涉及岗位“三性”限制，但模型仅核验比例，不判断岗位、合同、处罚或个案责任。这是现行规则核验，不新增缺陷或修法建议。 [Lean 模型](../CnLaw/Semantics/LaborDispatchRatio.lean) · [人社部劳动关系司答记者问](https://rst.ln.gov.cn/rst/zxzx/ldgx/2C16CCA86098493D85AE5710378542C6/index.shtml) · [议题 #304](https://github.com/lean-cn-law/lean-cn-law/issues/304)
---

## 劳务派遣退回后的按月报酬下限

[《劳务派遣暂行规定》第 12 条第 2 款](https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20240813/t0035_1427021.html)（人社部令第 22 号，2014 年 1 月 24 日公布，3 月 1 日起施行）规定退回后无工作期间派遣单位按月支付报酬的下限。参见《劳动合同法》（2012 年修正）第 58 条第 2 款。先按规定第 2、25–27 条核定范围，排除第 26 条所列情形，纳入第 27 条已认定的名义外包等实际派遣。第 25 条仅放宽岗位和比例限制。第 12 条第 1 款、第 13 条涉及的退回条件与第 14–16 条涉及的合同解除、终止分别核定。

[Lean 模型](../CnLaw/Semantics/DispatchMonthlyPay.lean)按同一劳动者每月一行录入。须确认规定适用、已退回、整月劳动合同存续且整月无工作。金额为当月适用的当地月最低工资标准与派遣单位归属该月的实付额，单位为分。条件未确认、金额缺失或标准为零时保留该月位置且不核算（`gap_none_iff`）。空表不作结论。各月差额最低为零，不受其他月份影响（`month_in_context`）。不足整月、地域选择、支付日期及补发归属另行核定。

## 跨地区劳务派遣的社会保险（第 18、19 条）

[《劳务派遣暂行规定》](https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20240813/t0035_1427021.html)（人社部令第 22 号，2014 年 1 月 24 日公布，3 月 1 日起施行）第五章适用于已核定的跨地区派遣。[模型](../CnLaw/Semantics/LaborDispatchInsurance.lean)由调用方按第 2、26、27 条核定适用范围。第 26 条排除用人单位将本单位劳动者派往境外工作或派往家庭、自然人处提供劳动的情形，名为外包等但查明实为派遣的按派遣处理。第 25 条的岗位和比例豁免不扩及本章。

以甲市派遣单位向乙市用工单位派遣为例，第 18 条要求在乙市参保，按乙市规定缴费（`region_iff`），待遇按国家规定享受。第 19 条两款区分谁办理参保手续并缴费。

| 派遣单位在乙市的分支机构 | 经办主体 | 定理 |
|---|---|---|
| 已设 | 乙市分支机构 | `local_branch_iff` |
| 未设 | 用工单位代派遣单位办理 | `host_as_agent_iff` |
| 情况待核 | 仅主体待核，参保地仍为乙市 | `handler_pending_iff` |

同地区等范围外情形（`outside_iff`）与适用前提待核（`scope_pending_iff`）均不据本章指定主体。模型不以地名差异认定跨地区，不推断费用最终负担或待遇金额。


---

## 退回后拒绝重新派遣，派遣单位能否解除劳动合同？

[《劳务派遣暂行规定》](../corpus/labor_dispatch_interim_rules.md)（[人社部令第 22 号](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229555505969637.pdf)，2014 年 1 月 24 日公布，3 月 1 日起施行）第 15 条以第 12 条退回为前提。[模型](../CnLaw/Semantics/LaborRedispatch.lean)限于本规定适用、劳动合同仍有效且已有重新派遣方案的情形。须先核定退回合法性（含第 13 条保护限制）、方案与劳动合同约定条件的整体比较及劳动者意思。事实未明时暂不输入。

- 不属于第 12 条规定的合法退回，或劳动者未拒绝方案，第 15 条不提供判断依据（`outside_iff`）。
- 依第 12 条合法退回且劳动者拒绝时，条件维持或提高，派遣单位依第一款可以解除（`may_iff`）。条件降低，依第二款不得据此解除（`prohibition_iff`），但劳动者提出解除的除外（`exception_iff`）。拒绝本身不等于提出解除。但书只排除该款禁止，不能据此推导派遣单位有单方解除权或合同已解除。

其他条件不变，依第 12 条合法退回后拒绝重新派遣且劳动者未提出解除，原月薪 6000 元降至 5999 元时不得据此解除，维持 6000 元或提高至 6000.01 元时可以解除。降至 5999 元且劳动者拒绝并提出解除时适用但书。`pay_boundary` 覆盖任意正整数分月薪，`acceptance` 核对上述四例。其他解除依据、第 14 条通知和第 17 条经济补偿另行判断。[议题 #676](https://github.com/lean-cn-law/lean-cn-law/issues/676)

---

## 《民法典》按份共有处分与优先购买权分层规则（`CnLaw/Semantics/CoOwnershipPreemption.lean`）

语料依据：`corpus/civil_code_property.md`（第 301、305、306 条）与 `corpus/civil_code_property_interp1.md`（第 9、11、12、13 条）。本专题为现行规则正面实现核验（10 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 301 条：按份共有 2/3 精确交叉乘法边界、共同共有全体同意及零总份额防御 | `isDisposalApproved` | `art301_two_thirds_and_joint_concrete`, `art301_zero_total_share_rejected` |
| 解释第 11 条第 1–4 项：通知短于 15 日自动抬升至 15 日底线、全 `none` 兜底 180 日与四层截止日断崖 | `preemptionDeadlineDay`, `evaluatePreemption` | `interp1_art11_notice_floor_at_least_15`, `interp1_art11_all_none_fallback_180`, `interp1_art11_deadline_cliffs_concrete` |
| 解释第 9、12、13 条：继承/遗赠排除、内部转让排除、实质变更拒绝与未主张 `none` 分支 | `evaluatePreemption` | `interp1_art9_inheritance_excluded`, `interp1_art13_internal_transfer_excluded`, `interp1_art12_material_alteration_and_none_claim` |
| 第 306 条第 2 款：两名以上共有人竞合按原有份额比例分配守恒与具体算例 | `allocateCompetingPreemption` | `art306_competing_allocation_conserved`, `art306_competing_allocation_concrete` |

**建模边界：**“同等条件”综合认定（解释第 10 条）、共有人“另有约定”之合同效力、6 个月自然月日历差异（模型按 180 日计）与仅诉请撤销合同之救济限制（解释第 12 条第 2 项）由外部审查。
---

## 《民法典》不动产异议登记、预告登记与善意取得阻断（`CnLaw/Semantics/RegistryProtectionBonaFide.lean`）

语料依据：`corpus/civil_code_property.md`（第 220、221、311 条）与 `corpus/civil_code_property_interp1.md`（第 4、5、14、15、20 条）。本专题为现行规则正面实现核验（10 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 220 条第 2 款：异议登记 15 日未起诉失效断崖与全称失效定理 | `isObjectionValid` | `art220_objection_15day_cliff_concrete`, `art220_no_lawsuit_after_15_days_expires` |
| 第 221 条、解释第 4–5 条：预告登记 90 日失效断崖、未经同意不生物权效力与债权消灭即时失效 | `isPreNoticeValid`, `preNoticeAllowsPropertyEffect` | `art221_prenotice_90day_cliff_concrete`, `art221_valid_prenotice_unconsented_blocks_both`, `interp1_art5_extinguished_claim_invalidates_prenotice` |
| 解释第 15、20 条：有效异议登记、查封限制与无效/被撤销合同绝对阻断善意取得 | `isImmovableTransfereeGoodFaith`, `immovableBonaFideAcquires` | `interp1_art15_valid_objection_blocks_bona_fide`, `interp1_art15_seizure_blocks_bona_fide`, `interp1_art20_invalid_contract_blocks_bona_fide` |
| `Option.none` 未登记/未具备本登记条件分支与阻断解除完整联验算例 | `isObjectionValid`, `isPreNoticeValid`, `immovableBonaFideAcquires` | `option_none_registry_branches`, `bona_fide_block_and_release_concrete` |

**建模边界：**异议登记不当赔偿与无权处分赔偿数额、“合理的价格”及受让人其他实际知情/重大过失事实认定、具备本登记条件之日判断属外部审查事项。
---

## 《民法典》动产善意取得与遗失物回复规则（`CnLaw/Semantics/LostPropertyAcquisition.lean`）

语料依据：`corpus/civil_code_property.md`（第 311、312、314、317、318 条）与 `corpus/civil_code_property_interp1.md`（第 14、16、20 条）。本专题为现行规则正面实现核验（10 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 311、312 条：委托物即时善意取得 vs 遗失物 730 日回复断崖与有偿/无偿回复具体算例 | `evaluateMovableTransfer` | `art311_art312_cliff_and_reimbursement_concrete` |
| 第 312 条：2 年内回复全称保护、未知情 `none` 分支永不超期与补偿额=追偿额守恒 | `evaluateMovableTransfer` | `art312_lost_property_recoverable_within_2_years`, `art312_unknown_transferee_never_expires`, `art312_reimbursement_equals_recourse` |
| 第 311 条：欠缺善意时即便超 2 年仍不得善意取得 | `evaluateMovableTransfer` | `art311_missing_good_faith_blocks_acquisition` |
| 第 317 条：拾得人侵占失权（保管费与悬赏归零）与诚实拾得保护 | `evaluateFinderClaim` | `art317_embezzlement_forfeits_all_claims`, `art317_honest_finder_preserves_claims` |
| 第 318 条：招领公告 365 日 vs 366 日归国家断崖、未公告 `none` 分支与 1 年内全称保护 | `evaluatePublicNoticeEscheat` | `art318_one_year_escheat_cliff_concrete`, `art318_no_notice_never_escheats`, `art318_within_365_days_never_escheats` |

**建模边界：**“合理的价格”与交易习惯重大过失认定、平年 730/365 日与闰年自然日历差异、动产原有担保物权消灭例外（第 313 条）及漂流物/埋藏物特别规则（第 319 条）不在本模块内。
---

## 《民法典》流押流质清算、留置宽限期与最高额抵押确定（`CnLaw/Semantics/SecurityLiquidationAndLimits.lean`）

语料依据：`corpus/civil_code_property.md`（第 401、413、419、423、428、453、455 条）。本专题为现行规则正面实现核验（10 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 401、413、428、455 条：流押/流质条款零影响不变性、多退少补双守恒与具体清算算例 | `settleWithForfeitureRule` | `art401_art428_forfeiture_clause_invariance`, `art413_art455_liquidation_double_conservation`, `art401_art413_liquidation_concrete` |
| 第 453 条：留置权 60 日宽限期断崖、未满 60 日全称禁变现与鲜活易腐豁免 | `requiredLienGraceDays`, `canRealizeLien` | `art453_lien_60day_and_perishable_cliff_concrete`, `art453_non_perishable_none_blocked_before_60`, `art453_perishable_waives_grace` |
| 第 419 条：抵押权主债权诉讼时效边界与未行使 `none` 分支 | `isMortgageProtectedByCourt` | `art419_mortgage_limitation_protection` |
| 第 423 条：最高额抵押满 2 年（730 日）确定断崖、双 `none` 未确定分支与法定事由即时确定 | `isMaxMortgageCrystallized` | `art423_max_mortgage_2year_cliff_concrete`, `art423_none_period_none_request_uncrystallized`, `art423_statutory_event_immediately_crystallizes` |

**建模边界：**履行期届满后以物抵债协议、主债权诉讼时效中止中断、2 年平年 730 日与闰年差异以及拍卖变卖程序费用由外部审查。
---

## 《民法典》用益物权期限、居住权与占有 1 年除斥期间（`CnLaw/Semantics/UsufructHabitationPossession.lean`）

语料依据：`corpus/civil_code_property.md`（第 235、332、359、366–371、462 条）。本专题为现行规则正面实现核验（10 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 332、359 条：耕地/草地/林地承包年限阶梯、包含关系与住宅自动续期二分 | `isValidRuralContractTerm`, `evaluateConstructionLandRenewal` | `art332_art359_usufruct_terms_and_renewal_concrete`, `art332_rural_term_inclusion_ladder` |
| 第 368–370 条：未登记 `none` 未设立、不得转让继承绝对禁止、死亡恒消灭及期限/出租算例 | `isHabitationActive`, `habitationDispositionPermissions` | `art368_unregistered_habitation_never_active`, `art369_transfer_and_inheritance_always_prohibited`, `art370_death_always_extinguishes_habitation`, `art368_to_370_habitation_and_mortgage_priority_concrete` |
| 居住权与抵押权登记顺位：先居后抵对抗抵押、先抵后居抵押优先 | `compareHabitationAndMortgage` | `habitation_mortgage_strict_registration_order` |
| 第 462 条第 2 款 vs 第 235 条：1 年除斥期间免疫中止延长、`none` 未主张分支与第 365 vs 366 日断崖 | `isPossessionRecoveryAlive`, `isOwnerVindicationBarredByArt462` | `art462_exclusion_period_immune_to_suspension`, `art462_none_claim_not_alive`, `art462_vs_art235_one_year_cliff_concrete` |

**建模边界：**住宅续期费用减免细则、非住宅续期审批、遗嘱设立居住权（第 371 条）效力审查、平年 365 日与闰年差异及妨害排除/损害赔偿请求权不在本模块内。
---

## 《民法典》六类遗嘱形式要件与见证人资格排除（`CnLaw/Semantics/WillFormalityRequirements.lean`）

语料依据：`corpus/civil_code_succession.md`（第 1134–1140 条）。本专题为现行规则正面实现核验（10 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 1140 条：无见证能力人、继承人/受遗赠人及利害关系人三类见证人排除 | `isQualifiedWitness`, `countQualifiedWitnesses` | `art1140_disqualified_witness_never_counts`, `art1139_1140_notarized_and_witness_exclusion_concrete` |
| 第 1134–1135 条：自书遗嘱三要件与年月日 `Option Nat` 完备性；代书遗嘱 2 名合格见证人门槛 | `hasCompleteYMD`, `isFormallyValidWill` | `art1134_holographic_requires_all_three_and_ymd`, `art1135_scribed_requires_two_qualified_witnesses` |
| 第 1136 条：打印遗嘱逐页签名与日期全称校验、第 2 页缺签名算例及空页拒绝 | `isValidPrintedPage`, `isFormallyValidWill` | `art1136_printed_missing_page2_signature_invalid_concrete`, `art1136_printed_any_invalid_page_invalidates_will`, `art1136_printed_empty_pages_invalid` |
| 第 1137–1139 条：录音录像姓名/肖像要件、口头遗嘱“危急消除 + 能改立”双条件失效与公证遗嘱办理 | `isFormallyValidWill` | `art1137_audiovideo_requires_identity_date_and_witnesses`, `art1138_oral_invalid_when_emergency_ended_and_capable`, `art1138_oral_survives_if_emergency_ongoing_or_incapable_concrete`, `art1139_1140_notarized_and_witness_exclusion_concrete` |

**建模边界：**遗嘱人完全民事行为能力与意思表示真实（第 1143 条）、必留份保留（第 1141 条）、数份遗嘱内容抵触以最后为准（第 1142 条）、笔迹/音视频真伪鉴定及公历日期合法性由外部审查。
---

## 《民法典》保证合同核心规则（`CnLaw/Semantics/SuretyshipContract.lean`）

语料依据：`corpus/civil_code_contracts.md`（第 686–690、692–697、699–702 条）与 `corpus/civil_code_security_interp.md`（第 32 条）。本专题为现行规则正面实现核验（10 条公开定理），与 `MixedJointGuarantee.lean`（以第 392 条混合共同担保为背景、以外部核定日历届满日建模第 692–694 条）互补，不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 686–687 条：无约定/约定不明默认一般保证、先诉抗辩权及四项法定除外 | `resolveGuaranteeMode`, `hasDefenseOfPriorExecution` | `art686_default_mode_is_general`, `art687_prior_execution_defense_and_exceptions_concrete` |
| 第 692 条、解释第 32 条：“直至本息还清为止”及早于/等于主债务届满日重置为 180 日与 `dueDay = none` 兜底 | `effectiveGuaranteePeriodEnd` | `interp32_until_paid_off_falls_back_180`, `art692_early_agreed_resets_to_180_and_none_due` |
| 第 693–694 条：180 日断崖、一般/连带行权方式双分支失效、诉讼时效起算及双 `none` 恒消灭 | `evaluateGuaranteePeriod` | `art692_art693_180day_cliff_and_dual_branch_concrete`, `art693_unclaimed_always_extinguishes` |
| 第 690、695、697 条：最高额限额截断、未经同意加减债分流、债务转移免责与第三人加入不受影响 | `maxAmountSuretyCap`, `evaluateMainContractChange` | `art690_max_amount_never_exceeds_cap`, `art695_unconsented_increase_capped_reduction_passes`, `art697_unconsented_transfer_released_joinder_unaffected` |
| 第 699、701、702 条：按份/连带共同保证份额、债务人放弃抗辩后保证人仍可援引与抵销/撤销扣减 | `evaluateCoSuretyAndDefenses` | `art699_701_702_defenses_and_cosurety_concrete` |

**建模边界：**6 个月按 180 日平年整日算术近似；保证合同效力（如越权担保）、宽限期合理长度（第 692 条第 3 款）、第 698 条财产举证估值及第 700 条内部追偿份额由外部审查。
---

## 《民法典》离婚冷静期全 `Option Nat` 日期状态机（`CnLaw/Semantics/DivorceCoolingOff.lean`）

语料依据：`corpus/civil_code_family.md`（第 1077 条）与 `corpus/civil_code_general.md`（第 201 条第 1 款）。本专题为现行规则正面实现核验（10 条公开定理，与采用相对天数并含节假日顺延的 `DivorceRegistration.lean` 分工互补），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 1077 条：全 `none` 未申请兜底与两段 30 日窗口严格互斥 | `evaluateDivorceCoolingOff`, `isValidUnilateralWithdrawal`, `isValidJointCertApplication` | `art1077_all_none_no_application`, `art1077_windows_strictly_disjoint` |
| 第 1077 条第 1 款、第 201 条第 1 款：受理当日（第 100 日）不计入、第 101–130 日撤回有效与第 131 日失效断崖、有效撤回阻断发证 | `isValidUnilateralWithdrawal`, `evaluateDivorceCoolingOff` | `art1077_phase1_30day_withdrawal_cliff_concrete`, `art1077_valid_withdrawal_blocks_certificate`, `art1077_late_withdrawal_ignored_under_para1` |
| 第 1077 条第 2 款：第二段 30 日（第 131–160 日 vs 第 161 日）领证断崖、未申请视为撤回、过早/逾期拒绝及双方亲自到场要件 | `isValidJointCertApplication`, `evaluateDivorceCoolingOff` | `art1077_phase2_30day_cert_cliff_concrete`, `art1077_no_joint_apply_after_60_deemed_withdrawn`, `art1077_single_party_cannot_apply_for_cert`, `art1077_early_cert_apply_during_cooling_rejected`, `art1077_late_cert_apply_after_60_rejected` |

**建模边界：**法定节假日顺延（《民法典》第 203 条，见 `DivorceRegistration.lean`）、第 1076 条书面离婚协议内容审查及第 1078 条婚姻登记机关实质审查由外部处理。
---

## 《民法典》合同解除权行使期限、通知解除与解除后果（`CnLaw/Semantics/ContractTermination.lean`）

语料依据：`corpus/civil_code_contracts.md`（第 563–566 条）。本专题为现行规则正面实现核验（10 条公开定理，与 `CivilTimeLimits.lean` 条文不重叠），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 563 条：五项法定解除事由与不定期持续性合同合理期限前通知要件 | `StatutoryTerminationGround`, `hasTerminationRight` | `art563_indefinite_contract_requires_advance_notice` |
| 第 564 条：法定/约定期限、一年（365 日平年近似）与催告后合理期限双截断及 `none` 未行使兜底 | `evaluateTerminationRightPeriod` | `art564_one_year_and_demand_cliff_concrete`, `art564_unexercised_none_always_unexercised`, `art564_statutory_or_agreed_deadline_exact_cliff`, `art564_after_one_year_always_extinguished`, `art564_demand_grace_shortens_one_year` |
| 第 565 条：普通通知到达日、附宽限期通知届满日（期内履行阻断）与直接起诉/仲裁确认后副本送达日 | `terminationEffectiveDay` | `art565_notice_cure_and_litigation_concrete`, `art565_cure_performance_prevents_auto_termination` |
| 第 566 条：终止履行、恢复原状/赔偿、违约解除违约责任与主合同解除后担保人责任延续默认规则 | `evaluateTerminationConsequences` | `art566_not_terminated_yields_none`, `art566_breach_and_guarantor_default_rules` |

**建模边界：**一年按 365 日平年整日算术近似（不替代闰年/节假日顺延核算）；法定解除事由的实体认定、“合理期限”长短、解除异议确认程序与恢复原状/损失具体数额由外部裁量。
---

## 确认婚姻无效时的登记日与起诉日

[民法典](https://www.court.gov.cn/zixun/xiangqing/233181.html)第1047条、第1051条第1、2、3项与[婚姻家庭编解释（一）](https://www.court.gov.cn/zixun/xiangqing/282071.html)第9、10条自2021年1月1日起施行。[解释（二）](https://www.court.gov.cn/zixun/xiangqing/452771.html)第1、23条自2025年2月1日起施行。[Lean 模型](../CnLaw/Semantics/MarriageInvalidity.lean)限前一日期起登记、后一日期起由婚姻当事人起诉的案件，不推断此前案件如何适用法律。

- 登记时构成重婚且双方已达龄。起诉时合法前婚已经离婚或配偶已经死亡，若被告据此抗辩后婚自该事件发生时转为有效，法院不支持该抗辩（`defense_iff`、`either_cause`）。前婚仍存续时只标记重婚持续（`continuing_iff`）。
- 仅未达婚龄。以男满22周岁、女满20周岁各自经核实的达龄日中较晚者为界。该日迟于登记日且不晚于起诉日，法院不支持确认无效请求（`claim_iff`）。起诉时仍有一人未达龄，只标记事由尚存（`age_remains_iff`）。
- `none_iff` 覆盖日期门槛、零值、时序矛盾、禁止结婚的亲属关系、多事由及无目标事由。使用已校验的日历日期，同日须另核实登记、前婚终止、起诉的先后。事实不明时不输入，前婚不存在须经确认。不处理补办登记、婚龄变通、利害关系人起诉或其他抗辩。

## 《民法典》诉讼离婚分居期间、再次起诉与离婚请求权限制（`CnLaw/Semantics/DivorceLitigation.lean`）

语料依据：`corpus/civil_code_family.md`（第 1079–1082 条）。本专题为现行规则正面实现核验（10 条公开定理，与建模协议登记离婚的 `DivorceRegistration.lean`、`DivorceCoolingOff.lean` 分工互补），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 1079 条：分居满二年（730 日近似）、判后又分居满一年（365 日近似）、宣告失踪与调解无效要件 | `hasFullTwoYearSeparation`, `hasFullOneYearPostDenialSeparation`, `shouldGrantLitigationDivorce` | `art1079_separation_2yr_and_refiling_1yr_concrete`, `art1079_declared_missing_grants_divorce`, `art1079_post_denial_one_year_grants_divorce`, `art1079_general_breakdown_requires_failed_mediation` |
| 第 1080 条：离婚登记完成或判决书/调解书生效即解除婚姻关系 | `isMarriageDissolved` | `art1080_dissolution_triggers_iff` |
| 第 1081 条：现役军人配偶离婚同意要件及军人重大过错例外 | `militarySpouseDivorceAllowed` | `art1081_military_consent_or_major_fault` |
| 第 1082 条：怀孕期间、分娩后一年（365 日近似）、终止妊娠后六个月（180 日近似）男方起诉限制、两项例外及全 `none` 兜底 | `isHusbandDivorceFilingBarred` | `art1082_bar_and_exceptions_concrete`, `art1082_wife_filing_or_court_necessity_lifts_bar`, `art1082_pregnancy_always_bars_husband_without_exception`, `art1082_all_none_not_pregnant_not_barred` |

**建模边界：**二年（730 日）、一年（365 日）、六个月（180 日）均为平年整日算术近似；感情确已破裂、军人重大过错及法院认为确有必要受理男方离婚请求均以布尔事实承载，属外部司法裁量。
---

## 《民法典》债权人撤销权成立、一年/五年期间与行使范围（`CnLaw/Semantics/CreditorRevocation.lean`）

语料依据：`corpus/civil_code_contracts.md`（第 538–542 条）与 `corpus/civil_code_contract_general_interp.md`（第 42、45 条）。本专题为现行规则正面实现核验（10 条公开定理，与 `CreditorSubrogation.lean` 互补并与 `CivilTimeLimits.lean` 口径一致），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 538–539 条、解释第 42 条：无偿/有偿处分要件、相对人恶意、70%/130% 精确交叉乘法与亲属/关联关系例外 | `isUnreasonablyLowPrice`, `isUnreasonablyHighPrice`, `hasSubstantiveRevocationRight` | `interp42_price_threshold_cross_mul_concrete`, `art538_gratuitous_no_counterparty_knowledge_needed`, `art539_onerous_requires_counterparty_knowledge`, `interp42_related_party_not_bound_by_70_130_threshold` |
| 第 540 条、解释第 45 条：可分标的全称以债权额为限截断、不可分标的全部撤销 | `revocableAmount` | `art540_divisible_revocable_le_claim`, `interp45_indivisible_revokes_full_act` |
| 第 541 条：一年（365 日近似）与五年（1825 日近似）双除斥期间截断及 `none` 未行使兜底 | `evaluateRevocationPeriod` | `art541_one_year_and_five_year_cliff_concrete`, `art541_five_year_absolute_cap_extinguishes`, `art541_unexercised_none_is_unexercised` |
| 第 542 条：行为被撤销后自始没有法律约束力 | `isBindingAfterRevocation` | `art542_revoked_act_void_ab_initio` |

**建模边界：**一年（365 日）与五年（1825 日）为平年整日算术近似；影响债权实现、相对人明知/应知、必要费用数额核定及诉讼管辖合并审理（解释第 44、46 条）由外部裁量。
---

## 《民法典》不安抗辩权中止履行、通知与恢复履行（`CnLaw/Semantics/InsecurityDefense.lean`）

语料依据：`corpus/civil_code_contracts.md`（第 527、528 条）。本专题为现行规则正面实现核验（10 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 527 条：先履行主体限定、四类法定事由与确切证据门禁、无确切证据/无事由中止违约责任 | `InsecurityGround`, `evaluateInsecurityDefense` | `art527_four_grounds_all_valid_with_evidence`, `art527_no_evidence_suspension_is_breach`, `art527_no_ground_suspension_is_breach`, `art527_not_first_performer_not_applicable` |
| 第 528 条：及时通知、提供适当担保或恢复履行能力恢复履行、宽限期届满（第 130 vs 131 日）视为表明不履行可解除及 `none` 保守兜底 | `evaluateInsecurityDefense` | `art527_528_state_machine_concrete`, `art528_must_notify_after_valid_suspension`, `art528_appropriate_security_requires_resumption`, `art528_restored_capacity_prevents_termination`, `art528_missing_grace_or_dates_never_auto_terminates`, `art528_grace_expired_without_cure_allows_termination` |

**建模边界：**确切证据证明标准、四类经营/信用恶化事实、适当担保与合理期限长短均由外部事实认定；解除生效时点与解除后果衔接第 565、566 条。
---

## 《民法典》买卖合同检验期间、质量保证期与二年通知期限（`CnLaw/Semantics/SaleInspectionPeriod.lean`）

语料依据：`corpus/civil_code_contracts.md`（第 620–623 条）。本专题为现行规则正面实现核验（10 条公开定理，未引用 `corpus/sale_contract_interp.md`），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 620–621 条：约定检验期怠于通知、二年上限（730 日近似）、质保期替代二年、出卖人恶意豁免与收货日 `none` 兜底 | `evaluateInspectionNotice` | `art621_two_year_and_warranty_switch_concrete`, `art621_seller_bad_faith_always_unrestricted`, `art621_missing_delivery_day_undetermined`, `art621_agreed_period_no_notice_deemed_conforming`, `art621_warranty_overrides_two_year_cap` |
| 第 622 条：约定检验期过短仅限外观瑕疵、法定最低期限底线不可缩短 | `effectivePeriodWithStatutoryFloor`, `evaluateInspectionNotice` | `art622_art623_short_period_and_receipt_concrete`, `art622_statutory_floor_never_shortened`, `art622_too_short_agreed_period_only_binds_apparent` |
| 第 623 条：未约定检验期限时签收单载明数量型号规格的推定与相反证据推翻 | `receiptPresumesApparentInspection` | `art623_contrary_evidence_rebuts_presumption`, `art623_presumption_requires_no_agreed_period_and_listed_specs` |

**建模边界：**二年按 730 日平年整日算术近似；合理期限长短、约定过短与交易习惯、出卖人明知/应知及相反证据推翻标准由外部事实认定。
---

## 《民法典》建设工程价款优先受偿权行使期限、顺位与放弃限制（`CnLaw/Semantics/ConstructionPricePriority.lean`）

语料依据：`corpus/civil_code_contracts.md`（第 807 条）与 `corpus/construction_contract_interp1.md`（第 35、36、37、41、42 条）。本专题为现行规则正面实现核验（10 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 807 条、解释一第 35、37 条：承包人主体资格、工程适宜折价拍卖与装饰装修工程适用 | `evaluateConstructionPriority` | `art807_unsuitable_project_denied`, `interp35_non_contractor_denied`, `interp37_decoration_suitable_supported` |
| 解释一第 36 条：优先于抵押权和其他债权顺位及工程变价款三层分配严格守恒 | `claimantRank`, `allocateConstructionProceeds` | `interp36_contractor_outranks_mortgage_and_ordinary`, `interp36_allocation_conservation_concrete`, `interp36_proceeds_conserved` |
| 解释一第 41 条：18 个月（540 日平年整日近似）法定上限与合理期限双边界及 `none` 兜底 | `effectivePriorityDeadline`, `evaluateConstructionPriority` | `interp41_18month_and_reasonable_cliff_concrete`, `interp41_effective_deadline_never_exceeds_540` |
| 解释一第 42 条：放弃/限制约定在损害建筑工人利益时不予支持 vs 未损害时阻断 | `evaluateConstructionPriority` | `interp42_waiver_harming_workers_invalid`, `interp42_waiver_not_harming_workers_denies` |

**建模边界：**十八个月按 540 日（`18 × 30` 平年整日算术近似）计；工程质量合格（解释一第 38 条）、价款排除违约金（第 40 条）、商品房消费者超级优先权竞合及损害工人利益举证由外部认定。
---

## 《民法典》机动车交通事故三层赔偿顺位与好意同乘减责（`CnLaw/Semantics/TrafficCompensationOrder.lean`）

语料依据：`corpus/civil_code_tort.md`（第 1213、1217 条）。本专题为现行规则正面实现核验（10 条公开定理，与 `TrafficVictimReservation.lean` 分工互补），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 1213 条：交强险→商业险→侵权人三层赔偿顺位、金额守恒、限额约束、非本方责任 `none` 及无商业险（`none`）由侵权人补足 | `TierAllocation`, `allocateThreeTierCompensation` | `art1213_three_tier_boundaries_concrete`, `art1213_allocation_conserved`, `art1213_not_at_fault_returns_none`, `art1213_within_compulsory_limit_zero_commercial_and_tortfeasor`, `art1213_no_commercial_insurance_tortfeasor_pays_remainder`, `art1213_tier_caps_respected` |
| 第 1217 条：非营运无偿搭乘减责充要条件、营运车辆排除与故意/重大过失除外 | `GratuitousRideInput`, `shouldReduceGratuitousRideLiability` | `art1217_gratuitous_ride_all_branches_concrete`, `art1217_operating_vehicle_no_reduction`, `art1217_intentional_or_gross_negligence_bars_reduction`, `art1217_reduction_iff` |

**建模边界：**现行交强险责任限额未收录于 `corpus/`，作为显式参数输入；交强险三分项限额拆算、商业险免赔条款审查、好意同乘具体减责比例裁量及未投保交强险时投保义务人责任由外部处理。
## 《民法典》第1176、1198、1217条：自甘风险、安全保障义务与好意同乘（`CnLaw/Semantics/TortLiabilityBoundaries.lean`，第三阶段 v0.3 增量）

本专题对《民法典》第一千一百七十六条、第一千一百九十八条、第一千二百一十七条作正面核验，不新增 `SEMANTIC_FAULTS`，不主张立法缺陷，也不提出修法方案。模型使用布尔标签表示已经外部认定的事实；“相应补充责任”“减轻”的具体比例、过错与因果关系、活动是否属于“具有一定风险的文体活动”、场所性质、机动车是否营运、搭乘是否无偿等，均由外部法律适用与证据认定提供。

### 1. 第1176条：自甘风险

`selfRiskParticipantOutcome` 只在“自愿参加 + 具有一定风险的文体活动 + 因其他参加者行为受损”三项前提均成立时进入本条；其他情形返回 `otherLawApplies`。前提成立且其他参加者对损害的发生无故意、无重大过失时免责（`noLiability`）；对损害的发生有故意或重大过失时按一般侵权规则处理（`ordinaryLiability`）。

| 规则 | Lean 入口 | 定理 |
|---|---|---|
| 免责完整条件 | `selfRiskParticipantOutcome` | `selfRisk_noLiability_iff` |
| 故意/重大过失阻断免责 | 同上 | `selfRisk_exception_blocks_exemption` |
| 组织者另依第1198—1201条 | `organizerRoute` | `organizerRoute_iff` |

### 2. 第1198条：安全保障义务

`safetyObligationOutcome` 区分：未覆盖主体/场所时交回其他规则（`otherLawApplies`）；第三人行为造成损害且未尽到安全保障义务时承担补充责任（`supplementaryLiability`）；无第三人行为且未尽到义务时承担直接责任（`ordinaryLiability`）；已尽义务时不承担本条责任（`noLiability`）。`recourseAgainstThirdParty` 仅在补充责任时允许向第三人追偿。

| 规则 | Lean 入口 | 定理 |
|---|---|---|
| 直接责任条件 | `safetyObligationOutcome` | `safety_direct_iff` |
| 补充责任条件 | 同上 | `safety_supplementary_iff` |
| 已尽义务不承担本条责任 | 同上 | `safety_no_liability_iff` |
| 第三人原因不产生直接责任 | 同上 | `third_party_never_direct` |
| 补充责任后的追偿 | `recourseAgainstThirdParty` | `recourse_iff` |

### 3. 第1217条：好意同乘

`goodSamaritanRideOutcome` 要求非营运机动车、交通事故、无偿搭乘、属于机动车一方责任四项前提均成立；前提成立且无故意/重大过失时减轻责任（`reducedLiability`），有故意/重大过失时不减轻（`ordinaryLiability`），前提不成立时本条不适用（`otherLawApplies`）。该条只规定“减轻”，不规定免责，`ride_never_exempts` 证明本条任何输入都不会产生 `noLiability`。

| 规则 | Lean 入口 | 定理 |
|---|---|---|
| 减责完整条件 | `goodSamaritanRideOutcome` | `ride_reduced_iff` |
| 故意/重大过失阻断减责 | 同上 | `ride_exception_blocks_reduction` |
| 本条不免责 | 同上 | `ride_never_exempts` |

### 4. 跨条边界

`fault_blocks_self_risk_and_ride_leniency` 证明：故意或重大过失同时阻断第1176条免责与第1217条减责。第1176条第2款的组织者责任、第1198条的场所/活动安全保障义务与第1217条的好意同乘是三条独立入口，不能互相替代；组织者是否承担责任仍须另依第1198—1201条判断。

本专题不判断活动风险程度、故意/重大过失、因果关系、场所性质、营运/无偿属性及“相应”“减轻”的具体幅度；上述事实与裁量均由外部认定。原文以2020年5月28日通过、2021年1月1日起施行的《民法典》公布本为准，见[侵权责任编语料](../corpus/civil_code_tort.md)。
## 企业破产中的债务抵销

按 2006 年《企业破产法》第 40 条，核对受理前是否负有债务、受理后是否取得他人债权，以及明知后负债、取债的两种情形。法定原因和破产申请一年前的原因分别检验；日期按公历，恰在周年界线的法律判断留作已核实输入。解释（二）第 41 条限定管理人主动抵销，第 42 条区分约定期限和收到通知起三个月。2025 年 1 月 31 日收到通知，未顺延时三个月对应 4 月 30 日。管理人起诉后的实体结果由法院决定，驳回抵销无效请求时效力回到通知到达日。第 43 条列出的未届期和标的不同，与第 46 条股东欠缴、抽逃出资等异议有不同后果。受理前已实际清偿的撤销及第 45 条特定优先权需依各自规则另查。 明知指在负债或取债时已知债务人不能清偿到期债务或已有破产申请。对债权人主张核验通知效力。管理人主动抵销须使债务人财产受益；受益已证时进入独立程序，后续效力另行认定。 [企业破产法](../corpus/enterprise_bankruptcy_law.md) · [破产法解释（二）](../corpus/bankruptcy_interp2.md) · [模型](../CnLaw/Semantics/InsolvencySetoff.lean)
## 网购无理由退货的商品、通知和退款

对生活消费的网购商品，《消费者权益保护法》第 25 条、暂行办法第 6–11、13、17、18、20 条和网络消费解释（一）第 2、3 条分别核验退货范围和两个期限。法定除外的商品仍可有商家自愿退货承诺。依性质排除退货的第 7 条商品须在该次购买中显著确认。必要拆封且商品完好可退，价值贬损程度有争议时待查。签收次日为第一日，发出通知和寄件分别记时。以连续日序号计，第 100 日签收、第 107 日通知，第 111 日商家收到完好退件，未顺延时第 118 日退回实际支付的 88 元仍在期限内。普通退回运费由消费者承担，另有约定从其约定。示例限单件现金实付；组合优惠、积分及原包邮条件另查。 办法第 11 条要求商家及时提供真实、准确的退货信息；消费者获得该信息后应及时退回商品。程序分别核对通知、寄件、商家签收的先后，“及时”仍须结合事实判断。 [消费者权益保护法](https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_615af9ed6bcd4974bf853dd2e02bc663.html) · [市场监管总局规章定本](https://sjfg.samr.gov.cn/law/file/pdf/3235243/1663578568290.pdf) · [网络消费解释（一）](../corpus/online_consumer_interp1.md) · [模型](../CnLaw/Semantics/OnlineReturns.lean)
## 建工解释（二）第10、23条：固定总价合同解除后的比例结算

| 条款 | 核验规则 | Lean 定义与定理 |
|---|---|---|
| 第23条第1、2款 | 自2026年6月30日起，对新受理的一审建设工程施工合同纠纷案件适用本解释。输入为已核实的一审受理日。 | `constructionIIArt23`、`art10_before_effective`、`art10_missing_first_instance` |
| 第10条 | 固定总价合同已解除、已施工部分质量合格。当事人已有适用于该部分价款的约定（含补充协议），或者就该价款协商一致，分别标记。经查明既无约定、也不能协商一致的，由法院决定是否采用比例法。 | `art10`、`art10_substantive_barriers`、`art10_agreement_controls`、`art10_court_choice_required` |
| 第10条比例计算 | 法院选用比例法后，录入已查明的合同固定总价和可比参考价。参照依据取合同订立时适用的工程所在地建设行政主管部门发布的计价标准、方法或工程建设领域相关规范。 | `art10_pricing_path`、`art10_pricing_evidence`、`art10_invalid_ratio_iff`、`priceByRatio_bounds`、`priceByRatio_boundary`、`priceByRatio_invalid_iff` |

价款按「合同固定总价 × 已施工部分参考价 ÷ 全部工程参考价」计算为以分为单位的精确有理数，供后续结算使用。分母为零或已施工部分参考价超过全部参考价时，比例输入无效。参考总价固定时，已施工部分参考价增加、或合同固定总价增加，结果均不减。固定合同总价和已施工部分参考价时，参考总价增加，结果不增。质量、约定的效力和适用范围、计价口径及法院选择均由案件事实给出。 [条文原文](../corpus/construction_contract_interp2.md) · [Lean 模型](../CnLaw/Semantics/ConstructionTerminationPrice.lean)
## 不当得利返还与利益已经不存在

模型以《民法典》第 985 条的一般要件已经核定、三项例外均不适用为前提。依第 986 条，得利人不知道且不应当知道缺乏法律依据，且已取得的利益全部不存在时，免除返还义务。依第 987 条，得利人知道或应当知道时，受损失人可以请求返还利益并依法赔偿损失。模型分别输出返还和第 987 条赔偿的请求依据，利益是否确已不存在、返还方式及可赔损失由外部核定。[《民法典》第 985–987 条](https://www.court.gov.cn/zixun/xiangqing/233181.html)

`exhausted_benefit_boundary` 固定利益全部不存在这一事实，仅改变知情认定，分别得出免除返还，以及具备第 987 条返还和损失赔偿的请求依据。`existing_benefit_pending_knowledge` 核验利益仍存且知情事实待查时，返还依据成立，损失赔偿路径仍待核验。全称定理覆盖这两项判断的已确认、已排除和待核状态。[Lean 模型](../CnLaw/Semantics/UnjustEnrichment.lean) · [认领 #387](https://github.com/lean-cn-law/lean-cn-law/issues/387)
### 居民企业所得税年度汇算

依据[国家税务总局公告2025年第1号](https://12366.chinatax.gov.cn/bzds/common/common01.html)采用的 A100000 行次与相关附表。具体政策依据、表式版本和适用限制见[年度汇算验收](domestic-annual-tax-acceptance.md)；下列形式化均位于 `CnLaw.Semantics.DomesticAnnualTaxPipeline`。

| 申报位置 | 本模型核验内容 | Lean 声明 |
| --- | --- | --- |
| A105000 及相关附表 → A100000 第20、21、24行 | 核验调增、调减至调整后所得的衔接；视同销售收入与成本分别列示 | `tax_base_reconciles`、`deemed_sales_rows_separate` |
| A100000 第24、25行 | 项目全免扣除受调整后正所得限制；正常亏损不因第25行为零而被拒绝 | `full_exemption_limit_iff`、`ordinary_losses_not_rejected` |
| A106000 → A100000 第26行及年度结转 | 按模型适用窗口连接期初、本年扣减和下一年度，含端到端亏损算例 | `balances_and_next_year`、`acceptance_loss_from_one_year_to_next` |
| A100000 年度结算 | 对补税、零额、退税分支提供可运行的验收例；未建模事项不据此推断 | `acceptance_pay_zero_refund` |

A100000 第27行（A107030 已核实的当年抵扣额）须不超过第24行减第25、26行后的非负余额；超限返回错误，不截为零，不建模投资资格或投资抵扣结转。[税务总局 2025 年第 1 号公告附件](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5237968/content.html)
### 普通内销的价税拆分：增值税法第 7、16、17 条

依据[增值税法](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html)第 7、16、17 条及[实施条例](https://szs.mof.gov.cn/zhengcefabu/202512/t20251230_3980881.htm)第 16 条。只核验境内普通交易、已确定的 6%、9%、13% 税率、人民币整数分及已确定的含税或不含税口径。含税收入与不含税销售额、销项税额守恒；整分拆分存在时唯一，不存在时不舍入。税率、合同口径和计税销售额组成的事实认定由外部核实；不处理差额扣除、外币、红字、混合税率或直接填主表。[Lean](../CnLaw/Semantics/VatGrossNet.lean)
### 增值税法第 11 条、第 14 条第 2 款：简易计税法定基准

[增值税法](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html)于 2026 年 1 月 1 日施行。模型对已经核定适用简易方法、非负人民币不含税销售额，复算 3% 的法定基准；精确单位为百分之一分，整分入口不舍入。不从第 9 条的小规模身份自动推出适用简易计税，也不计算第 23 条起征点、免税、[2026 年第 10 号公告](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5247434/content.html)的限期减按征收，或实际预缴及应缴金额。不处理含税换算、负数调整和申报表栏次。[Lean](../CnLaw/Semantics/VatSimplifiedBaseline.lean) · `wholeFen_iff`、`noWholeFen_iff`、`baseline_add`
### 普通内销货物的纳税义务日期：增值税法第 28 条第 1 款第 1 项

[增值税法](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html)第 28 条第 1 款第 1 项、[实施条例](https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html)第 39 条。仅处理已核实不适用特殊规则的一笔普通境内货物交易、全额口径。收款只接受交易过程中或完成后的合格全额实收；索款凭据日期取书面合同确定的付款日期，在核实无书面合同或合同未确定付款日期时取货物发出日。合格发票先于普通触发日时取开票日，同日为同一日期。证据不完整和未核实不存在的记录不作为缺省；排除交易前收款、分期、特殊预收、视同交易、进口、扣缴与更正。不计算申报期或期限。[Lean](../CnLaw/Semantics/VatGoodsTaxPoint.lean)
### 小规模月度起征点与减按征收：增值税法第 23 条

[增值税法](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html)第 23 条、[财政部和税务总局公告 2026 年第 10 号](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5247434/content.html)第一条和第三条第（三）项第 6 点、[税务总局公告 2026 年第 4 号](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5247426/content.html)第一、四条。本模型要求 2026–2027 年同一个已核定为小规模且适用简易计税的纳税人的完整月份，只含符合减按条件的普通境内货物销售，无其他政策或调整，未全部或部分放弃这两项优惠。不含税月销售额不足 10 万元免税，达到则按符合条件的全额乘 1%。结果不自行舍入。季度、按次、不动产及土地使用权、预缴和其他情形不纳入；不替代资格或申报核定。[Lean](../CnLaw/Semantics/VatMonthlySmallPolicy.lean)
## 增值税月季归期及申报基准

依据[增值税法](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html)第 30 条第 1、2、4 款及第 38 条和[实施条例](https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html)第 43 条，仅接收 2026 年及以后已确定的境内纳税义务发生日、已由主管税务机关核定且适用的完整公历月或季。输出期间首尾及期满后第十五日的未顺延基准；不核定周期，不从发票等事实推断义务日，不处理海关、按次、十日或十五日周期、特殊过渡期间、节假日顺延及实际申报截止。 [Lean](../CnLaw/Semantics/VatFilingBaseline.lean)

## 经济性裁员的人数门槛与程序

本模型只核验《劳动合同法》2012 年修正本（2013 年 7 月 1 日起施行）第 41 条第 1 款。模型固定仓内现有语料的第 41 条第 1 款及第（一）至（四）项位置，不从案情推定法定事由。确认任一项时，须先核实该项全部事实。例如，第（三）项还要求变更劳动合同后仍需裁减人员。已核实四项均不成立与尚未核实分别处理。[仓内语料](../corpus/labor_contract_law.md) · [市场监管总局文本](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) · [商务部法规库版本信息](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=4545)

| 核验项 | 输入与判定 | Lean 定理 |
|---|---|---|
| 人数门槛 | 以已核定的同一企业职工总数 `total` 和拟裁人数 `planned` 为输入。拟裁至少 20 人，或拟裁不足 20 人且 `10 * planned ≥ total`，即达到门槛。总数为零、拟裁人数超过总数或任一人数未核实，返回待核。正总数下拟裁 0 人不达门槛。 | `threshold_pending_iff`、`threshold_met_iff`、`threshold_below_iff`、`count_boundaries`、`exact_tenth_boundary` |
| 触发与程序 | 人数达标且至少一项法定事由已确认时，核验是否在拟裁减前至少 30 日向工会或者全体职工说明情况，随后听取工会或者职工的意见，并在听取意见后、裁减前向劳动行政部门报告裁减人员方案。报告不等于请求批准。必要事实未核实，返回待核。 | `procedure_required_iff`、`procedure_pending_iff`、`procedure_met_iff`、`procedure_unmet_iff`、`disclosure_day_boundary` |

验收例均假设法定事由已经确认。180 人企业拟裁 17 人不达门槛，拟裁 18 人恰达 10%，触发程序核验。201 人企业拟裁 19 人不达门槛，拟裁 20 人虽不足 10%，仍因达到绝对人数门槛而触发。其余程序条件均已满足时，提前 29 日说明不满足该款的时间条件，恰满 30 日满足。

模型不确定人数统计口径、统计时点或期间起算事实。不达人数门槛不意味着可以直接单方解除劳动合同。即使本款程序核验通过，优先留用、再招用义务、第 42 条的解除限制、第 43 条的工会通知及经济补偿等仍须另查。劳部发〔1994〕447 号《企业经济性裁减人员规定》第 4 条可交叉核对程序顺序，其方案材料、当地经办要求及其他规则不纳入本次判定。这是规则核验，不登记缺陷。[人社部第 4 条文本](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229611872422552.pdf) · [Lean 模块](../CnLaw/Semantics/EconomicLayoff.lean) · [认领 #326](https://github.com/lean-cn-law/lean-cn-law/issues/326)

## 专项培训服务期违约金的剩余分摊上限

核验企业为劳动者支付专项培训费用并进行专业技术培训后的约定服务期。采用《劳动合同法》2012 年修正本（修正决定自 2013 年 7 月 1 日起施行）及国务院令第 535 号《劳动合同法实施条例》（2008 年 9 月 18 日公布并施行）。不改语料，不认定个案时际适用、证据真实性或协议效力。[仓内劳动合同法](../corpus/labor_contract_law.md) · [官方修正本](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193025/content.html) · [仓内实施条例](../corpus/labor_contract_law_impl.md) · [国家行政法规库](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=284) · [Lean 模块](../CnLaw/Semantics/TrainingServicePeriod.lean) · [认领 #340](https://github.com/lean-cn-law/lean-cn-law/issues/340)

| 条款 | 核验规则 | Lean 接口与证明 |
|---|---|---|
| 《劳动合同法》第 22 条第 1 款、《实施条例》第 16 条 | 只纳入同一劳动者、同一培训中经核定由企业支付的有凭证培训费、培训期间差旅费及因培训产生并用于该劳动者的其他直接费用，去重后求和。未核定的费用不当作零。 | `Scope`、`Fees.qualifiedFen`、`scope_gates`、`stipulated_needs_fees_and_allocation` |
| 《实施条例》第 26 条第 1 款 | 劳动者依据《劳动合同法》第 38 条解除，不属于违反服务期约定，不得要求该项违约金。用人单位非因劳动者过错解除也不据此计算违约金。 | `Departure`、`departure_gates` |
| 《实施条例》第 26 条第 2 款第（1）至（5）项 | 用人单位因解除主张本项违约金，须核定解除合法且基于所列事由之一：严重违纪；严重失职或营私舞弊并造成重大损害；双重劳动关系严重影响完成本单位工作任务或经单位提出仍拒不改正；劳动者以欺诈、胁迫或乘人之危导致用人单位背离真实意思订立或变更合同；劳动者被依法追究刑事责任。第 39 条第（一）项试用期不符合录用条件不在五项中，不自动进入计算。其他事由（含协商解除）或有争议的分类待核。 | `Art26Ground.provision`、`provisions_pinned`、`employer_art26_same_caps` |
| 《劳动合同法》第 22 条第 2 款 | 约定额不得超过合格培训费用，此项不以是否离职、履行时长或分摊口径为前提。已核定劳动者违反服务期约定，或属于上述五项依法解除之一，才进入请求金额核验。可请求的金额还不得超过约定额和未履行部分应分摊费用。约定额超过合格费用时单独标记，输出的数值仍只表示算术上界，不确认超限条款全部或部分有效。已查明没有约定违约金时，不支持本项请求。 | `checkAgreement`、`agreement_checks_iff`、`assess`、`trigger_needs_agreement`、`trigger_without_agreed_penalty`、`assessed_bounds`、`assessed_claim_iff` |

仅在均匀分摊口径已经核定时计算。以同一单位计量服务期总量与已履行量，后者超过前者或总量为零时待核。设合格培训费为 `F`（分）、约定额为 `A`（分）、总期为 `T`、已履行为 `S`，则整数分的最大请求上界为 `min(A, ⌊F × (T − S) / T⌋)`。乘法后才除，等价于精确比较 `请求额 × T ≤ F × (T − S)`，不把向下取整主张为法律规定的结算规则。完全未履行时剩余费用为全额，履行完毕时为零，不足一分时没有正的整数分可请求。缺少约定额、费用、时长或核定分摊口径时待核，已查明存在阻却事由的无需等待金额证据。[定理与回归算例](../CnLaw/Semantics/TrainingServicePeriod.lean)

以合格培训费 24,000 元、服务期 36 个月、已履行 18 个月为例。确认均匀分摊且具备计算违约金的事由时，约定 20,000 元对应上限 12,000 元，约定 10,000 元对应上限 10,000 元。约定 25,000 元另会被标记为超过合格培训费，不能从数值上界反推协议效力。第 22 条第 3 款的正常工资调整、实施条例第 17 条关于合同期满后续延的规则不在计算范围。

法源交叉核对至 2026 年 12 月 11 日。最高法劳动争议解释（二）（法释〔2025〕12 号，2025 年 9 月 1 日起施行）第 12 条处理约定服务期限并提供特殊待遇时的损失赔偿，不是本条培训违约金公式。法释〔2026〕14 号（2026 年 7 月 30 日起施行）第 1、2 条处理事业单位工作人员脱产参加全日制学历教育，不能套用本模型。此为现行规则核验，不登记缺陷或修法建议。[最高法解释（二）](https://www.court.gov.cn/fabu/xiangqing/472691.html) · [最高法事业单位学历教育批复](https://www.court.gov.cn/fabu/xiangqing/507301.html)

---

## 《劳动合同法实施条例》第 14 条：异地用工的月最低工资标准

本节补齐第八节所列的第 14 条地区标准选择缺口，限于全日制月最低工资，不改动试用期或非全日制工资模型。复用[既有语料](../corpus/labor_contract_law_impl.md#L41)，对应国务院令第 535 号（2008 年 9 月 18 日公布并施行）。《最低工资规定》第 5 条区分全日制月标准与非全日制小时标准，第 7 条允许同一省级行政区域内的不同地区采用不同标准。模型不查询地方标准、不核算实际应付工资，也不处理第 14 条所列其他事项。[国家行政法规库第 14 条](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=284) · [《最低工资规定》第 5、7 条](https://fgw.sh.gov.cn/ys-laogong-1.5.2.2-h5/20240125/aec0ebbdd6ac4528a636db6eb39aabfb.html)

[`CrossLocalMinimumWage`](../CnLaw/Semantics/CrossLocalMinimumWage.lean) 的 `article14` 指向既有骨架。调用方须先确认适用第 14 条；本模型不处理《劳动合同法》第 61 条跨地区劳务派遣的特别规则。将已核实的两地关系、标准和约定事实传给 `selectMonthlyMinimum`，未知项用 `none`，约定待核不等于已确认无约定。输入标准为同一适用期间的整数分/月，输出同时给出所选地区和金额。双方明确约定按注册地规定执行，且注册地标准严格高于履行地，才选择注册地。约定内容、成立与效力由外部核实，模型不额外要求书面形式。[《劳动合同法》第 61 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html)

| 核验情形 | 证明定理 |
|---|---|
| 注册地标准严格较高且有上述约定，才选择注册地 | `registration_iff` |
| 已核实没有上述约定，或者已核实注册地标准不高于履行地，则选择履行地（即使另一事实缺失） | `performance_iff` |
| 履行地标准未知、两地关系待核，或决定例外的必要事实缺失，都不返回金额。已确认两地相同则不属本模块；零金额输入无效。此三类情形均返回 `none` | `pending_iff`、`zero_rates_pending` |
| 两地同额仍选履行地；注册地仅高一分时，有上述约定才适用注册地，约定待核时不选 | `one_fen_boundary` |

假设履行地标准为 2,500 元/月、注册地为 2,800 元/月，确认没有上述约定时选 2,500 元，有上述约定时选 2,800 元。注册地若为 2,400 元/月，即使有约定仍选 2,500 元。这些金额仅为算例。本节核验现行规则，不报告新缺陷或提出修法。

## 多重劳动关系下的工伤保险责任单位

[《最高人民法院关于审理工伤保险行政案件若干问题的规定》](https://www.court.gov.cn/fabu/xiangqing/6775.html)（法释〔2014〕9号，2014 年 9 月 1 日起施行）第 3 条第 1 款第（一）项。[在库语料](../corpus/work_injury_admin_interp.md) · [Lean 模块](../CnLaw/Semantics/WorkInjuryMultipleEmployers.lean) 中的 `source_exists` 核验第 3 条路径 `[1, 1]`。

- `responsible_iff` 刻画社会保险行政部门认定哪家单位承担工伤保险责任时法院应予支持。工伤事故已确认，事故时职工实际为乙工作，且与乙和至少一家其他单位同时存在已确认的劳动关系，才返回乙。单位编号仅表示身份。
- `only_assigned_employer` 证明即使还有其他单位，也只返回乙，排除甲和共同归责。
- `pending_iff` 覆盖全部待核情形。重复记录不能凑足两家。工伤事故未获确认、关系证据不足、未执行任何单位任务、履职对象不唯一或不在已确认名单内，均返回 `none`。这仅表示本项无法选定单位。事实由外部查明，模型不处理第（二）至（五）项、追偿或待遇支付。

## 工伤认定申请期限与重叠耽误时间

《工伤保险条例》2010 年修订本自 2011 年 1 月 1 日起施行。第 17 条完整节录入库，模型只核验前两款。最高法工伤保险行政案件规定（法释〔2014〕9 号）自 2014 年 9 月 1 日起施行，第 7 条复用既有语料。模型不判断历史案件的时际适用。[条例第 17 条](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=610) · [第 586 号国务院令](https://www.moj.gov.cn/pub/sfbgw/zcjd/201012/t20101224_389943.html) · [最高法规定第 7 条](https://www.court.gov.cn/fabu/xiangqing/6775.html) · [条例节录](../corpus/work_injury_regulation_article_17.md) · [最高法语料](../corpus/work_injury_admin_interp.md)

| 条文 | 规则与证明 |
|---|---|
| 条例第 17 条第 1 款 | 自事故伤害发生或职业病诊断、鉴定起，单位通常有 30 日申请。遇特殊情况并获社会保险行政部门同意时，才计入已核定的延长日数。第 7 条扣除不进入本模型的单位申请分支。`employer_ordinary_iff`、`employer_approved_iff`、`employer_boundary`。 |
| 条例第 17 条第 2 款 | 单位未按规定申请时，职工、近亲属、工会可从同一起算事件起 1 年内直接申请，不从单位 30 日或延长期届满时另起算。单位已按时申请时，模型返回本款途径不可用。`direct_unavailable_iff`、`direct_assessed`。 |
| 最高法规定第 7 条第 1、2 款 | 仅扣除依法查明确因非职工或其近亲属自身原因耽误的日数。模型区分第 2 款五项事由及其他已依法确认的事由，不以事由标签代替因果和日期认定。第 7 条点名职工和近亲属，工会申请有无扣除须另行核定。各段与实际已过窗口取交后按并集计日，重叠不重复扣，重复录入、乱序均不影响计数。`excluded_offsets_exact`、`excluded_offsets_unique`、`excluded_duplicate`、`excluded_reorder`。 |

调用方按适用规则核定起算日、1 年的基准届满日，再将已过时间和耽误期间放在同一日坐标。区间左闭右开只是计日约定。模型不计算闰年日历，单位和直接申请的结果都只是日数比较。若适用休假日顺延规则，须按实际届满日另行核定，不把未扣除延误时的顺延日数预先计入 1 年基准。申请早于起算、区间倒置、延长或扣除待核定等情形不作期限判断。`direct_none_iff`、`direct_same_day`。本模型不判断管辖、受理、工伤认定或待遇费用。

**验收。** 假定职工的 1 年基准届满日在第 366 日，已确认耽误区间为 `[10, 20)` 和 `[15, 25)`。两段各 10 日、重叠 5 日，只扣 15 日。第 381 日申请时计入 366 日，恰好未超期。第 382 日申请时计入 367 日，超期。`overlap_acceptance` 核对算例。`direct_boundary` 证明在任意有效 1 年基准下，已计入日数恰达基准且下一日不属扣除时，再晚一天即超期。[模型与定理](../CnLaw/Semantics/WorkInjuryFilingPeriod.lean) · [认领 #309](https://github.com/lean-cn-law/lean-cn-law/issues/309)

《工伤认定办法》第 4、5 条重述两条申请路径。《意见（二）》第 8 点补充了申请逾期中延误不计入的行政执行口径。《意见（三）》第 10 点规定了受理阶段劳动关系确认及有争议时告知通过仲裁、诉讼确认的程序，并不规定本例的重叠计日。本专题核验现行规则的算术实现，不登记立法缺陷。[工伤认定办法](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229575169955860.pdf) · [意见（二）](https://www.qingxin.gov.cn/bmxz/bm/qxqshbxjjglj/gzwj/zcwj/content/mpost_690124.html) · [意见（三）解读](https://www.gsjn.gov.cn/zfxxgk/zfbmxxgk/rsj/fdzdgknr/zcjd/art/2026/art_defabad146024df39abb444fc207c06b.html)

## 上海城乡居保服刑停发与期满恢复

[沪人社规〔2024〕4号](https://rsj.sh.gov.cn/tshbx_17729/20240424/t0035_1423725.html)第五部分第（五）项对应[固定语料](../corpus/shanghai_resident_pension_implementation.md#L55)的无条号路径 `[5, 5]`。第十三部分规定的有效期为 2024 年 5 月 1 日至 2029 年 4 月 30 日。`corpus_window` 核对首尾日及相邻两日。个案适用该版本、上海城乡居保身份和同日事件先后由外部核定。

[Lean 模型](../CnLaw/Semantics/ShanghaiPensionResumption.lean)跟踪同一次服刑。`suspended_iff` 和 `community_excluded` 限定停发条件。领取养老金期间服刑的人员中，社区矫正对象不进入本项停发和恢复流程。其他停发事由另行判断。

服刑期满后，本人应携相关材料到经办机构办理申请。`completion_alone` 和 `before_review` 分别保留待申请、待审核状态。申请早于期满或审核早于申请时，模型提示日期矛盾。`reviewed_iff` 和 `next_month_exact` 证明经审核可恢复时，申请月前进一个自然月即为起发月。即使 12 月申请、次年 1 月审核，起发月仍为 1 月。模型不推断实际到账日、补发安排或停发的具体起始日。

## 上海原镇保缴费年限转入城乡居保

[沪人社规〔2024〕4号](https://rsj.sh.gov.cn/tshbx_17729/20240424/t0035_1423725.html)第十部分第（二）项（[固定语料](../corpus/shanghai_resident_pension_implementation.md#L121)，路径 `[10, 2]`）允许到达养老金领取年龄的参保人员申请转入。第十三部分规定的有效期为 2024 年 5 月 1 日至 2029 年 4 月 30 日，含首尾两日。第（一）项涉及转入职保并按原镇保标准计发，另行处理。

[Lean 模型](../CnLaw/Semantics/ShanghaiTownPensionTransfer.lean)以参保、到龄、方向和依申请办妥转入为外部核定事实。`application_alone` 区分可申请与已转入。`none_iff` 和 `overlap` 限定计算范围，原镇保记录为空、同一制度内月份重复或两制月份重叠时均不计算，不据此判断申请能否获准。`credit_iff` 对同一时间轴上的已核定月份证明合并结果和原镇保养老统筹基金转移额。原镇保 96 个月与城乡居保 84 个月互不重叠，合计 180 个月（15 年），该基金转移 0 分。个人账户、领取资格和养老金数额另核。

## 上海城乡居民养老保险同档缴费的补贴边界

两份上海市行政规范性文件均于 2024 年 3 月 20 日印发，自 2024 年 5 月 1 日起施行，有效期至 2029 年 4 月 30 日（含当日）。沪人社规〔2024〕4 号第四部分第（四）项按**办理补缴时**的年度缴费标准选档，不按中断年度的旧标准选档。第（五）项区分补缴和继续按年缴费，前者不享受政府缴费补贴，后者仍享受。沪人社规〔2024〕5 号第一部分列明正常按年缴费的七档及相应补贴。语料以无条号正文记录，结构路径分别为 `[4, 4]`、`[4, 5]` 和 `[1]`，不改称“第四条”“第一条”。[4 号官方文本](https://rsj.sh.gov.cn/tshbx_17729/20240424/t0035_1423725.html) · [4 号固定语料](../corpus/shanghai_resident_pension_implementation.md#L41) · [5 号官方文本](https://www.shanghai.gov.cn/gwk/search/content/t0035_1423726) · [5 号固定语料](../corpus/shanghai_resident_pension_subsidy.md#L13)

《社会保险法》第 20、22 条提供筹资与城乡居民养老制度合并的法律依据。国发〔2014〕8 号第四部分第（一）、（三）项分别规定省级政府可增设缴费档次、确定缴费补贴具体标准和办法。沪府规〔2023〕18 号第 6、8 条分别规定自主选档和区政府缴费补贴，第 9 条规定具体标准报市政府批准后公布，第 27 条允许相关部门制定实施细则。补缴不补贴的直接依据是上海 4 号第四部分第（五）项，不能从国家缴费补贴下限直接推算补缴金额，也不能将上海的零补贴规则外推为全国规则。本试点不判断地方文件的合法性或效力位阶争议。截至 2026 年 12 月 11 日核对的上海人社政策问答分别印证办理时选档、补缴无补贴以及正常按年缴费的七档金额。[《社会保险法》](../corpus/social_insurance_law.md) · [国务院意见](https://rst.fujian.gov.cn/zw/zfxxgk/zcfg_63859/sjwj_63861/202411/t20241108_6563659.htm) · [上海市政府办法](https://www.shanghai.gov.cn/202402zfwj/20240221/425342e34f1c4da0a2e2df062d810e1f.html) · [补缴问答](https://rsj.sh.gov.cn/tjbbfcx_17559/20240207/t0035_1421158.html) · [缴费及补贴问答](https://rsj.sh.gov.cn/tjbbfcx_17559/20240611/t0035_1424612.html)

`subsidyFen` 以已核定的上海普通城乡居保缴费、缴费类型和办理日期为前提，金额用整数分。同为 1,700 元有效档次，正常按年缴费补贴 450 元，补缴中断年度补贴 0 元。`same_tier_boundary` 将该差异推广到七个有效档次，`subsidy_none_iff` 和 `zero_subsidy_iff` 区分越域、过期、无效档次与合法的零补贴。此差异是明文政策区分，不登记为立法瑕疵或解释空白。模型不认定个人是否有权补缴或继续按年缴费，也不计算困难群体代缴、集体补助、养老金待遇或职工与居民养老保险互转。[Lean 模型](../CnLaw/Semantics/ShanghaiResidentPensionSubsidy.lean) · [认领 #321](https://github.com/lean-cn-law/lean-cn-law/issues/321)

## 个人养老金跨行换户的额度守恒

[《个人养老金实施办法》](https://app.www.gov.cn/govdata/gov/202211/06/493994/article.html)（人社部发〔2022〕70号）按第五十一条自2022年10月26日印发之日起施行。[语料](../corpus/personal_pension_measures.md)收录第一章至第五十一条。[模型](../CnLaw/Semantics/PersonalPensionTransfer.lean)按分计算，限定同一参加人、同一自然年度和本版上限。

| 条款 | 核验内容 | Lean 定理 |
|---|---|---|
| 第八、九条，第十一条第二款，第二十九条 | 当年各行累计实缴加平台发给新行的剩余额度须等于12,000元。转移资产总额不能代替当年实缴。次年另起账。 | `carry_iff`、`carry_exact`、`no_reset` |
| 第十一条第一款、第二十八条 | 向原行申请、平台确认、新行开户及两行核验、转移、报送等手续由外部核定。未确认办结、缺失或矛盾的账目均待核。 | `carry_pending`、`provisions_pinned` |
| 第二十六条 | 新户单笔正额缴存恰好用尽额度可受理，多一分即提示并拒收。受理后原累计、新缴、剩余之和仍为上限。缺金额或零金额待核，零值处理为输入校验。 | `assess_pending`、`accepted_iff`、`reject_iff`、`exact_limit`、`one_fen_over`、`transfer_example` |
| 第三十条 | 当日已缴存则不应办理换户。办理期间原户不得缴存、投资、支取。两项分别判断，相关状态未知则对应项待核。 | `change_missing_iff`、`change_restricted`、`original_missing`、`original_restricted` |

各项仅判断本项限制。换户所需的资产划转不作为原户支取测试。适用范围及[人社部发〔2024〕87号第一部分第（一）、（二）项](https://fgk.chinatax.gov.cn/zcfgk/c100013/c5236500/content.html)规定的全国实施时间和每年两次换行安排由外部核定。

## 上海城乡居民养老个人账户的起息月与见分进角

[国发〔2014〕8 号](https://www.mof.gov.cn/gp/xxgkml/shbzs/201402/t20140226_2512269.htm)第五部分和[沪府规〔2023〕18 号](https://www.shanghai.gov.cn/202402zfwj/20240221/425342e34f1c4da0a2e2df062d810e1f.html)第 10 条规定个人账户储存额按国家规定计息，后者第 27 条授权有关部门制定实施细则。次月起息和进位直接依据上海市行政规范性文件[沪人社规〔2024〕4 号](https://rsj.sh.gov.cn/tshbx_17729/20240424/t0035_1423725.html)第六部分第（三）项（[语料路径 `[6, 3]`](../corpus/shanghai_resident_pension_implementation.md#L65)）。该文件于 2024 年 3 月 20 日印发，第十三部分规定有效期为 2024 年 5 月 1 日至 2029 年 4 月 30 日，含首尾两日。

[单笔模型](../CnLaw/Semantics/ShanghaiResidentPensionInterest.lean)限已核定的上海城乡居保当年缴费，假设账户无其他余额、补贴或收支，缴费留存至年末。市人社局会同市财政局逐年制定记账利率。输入年利率须能以百万分之一为单位精确表示。`next_month` 以记账月 m（1 至 12）确定当年计息月数 12 − m，1 月计 11 个月，12 月计 0 个月。利息为本金乘年利率再乘计息月数除以 12，存满全年则适用全年利率。模型保留分以下精度，最后对本息合计一次向上取整至角，整角不变（`rounding_least`）。这是对中间精度的建模选择，不能逐笔进位后相加。

`pending_iff` 区分待核和零息。缺少任一事实、未确认适用上海制度、月份无效、缴费为零或版本未覆盖从记账月到年末的期间均返回 `none`。2029 年前四个月记账仍需核对后续规则。假设 9 月记账 800 元，年利率 3.01%，10 至 12 月利息为 6.02 元，本息 806.02 元进至 806.10 元。该利率仅供演算。[Issue #538](https://github.com/lean-cn-law/lean-cn-law/issues/538)

## 个人养老金领取条件中的失业保险金月数

[人社部发〔2025〕39号](https://app.www.gov.cn/govdata/gov/202508/19/534954/article.html)第一条第（五）项、第三条及第七条（2025年7月13日署发，9月1日起实施）。[语料](../corpus/personal_pension_withdrawal_notice.md#L25)首段路径为 `[1, 5]`。

[模型](../CnLaw/Semantics/PersonalPensionUnemployment.lean)接收参加人按申请日核定的领金记录，从近到远每月一位，停领月也占一位。月份划分、补发归属和去重由经办核实。记录未核实或不足24个月时，模型保留待核状态（`needs_review_iff`）。通知实施前的申请另列（`before_effective_day`）。

`verified_window` 证明申请日前两年内至少12个月领取失业保险金即满足本项，更早记录不影响判断。`separated_periods` 证明任意停领间隔两侧的领金月数相加。`one_month_boundary` 证明其余23个月已领11个月时，剩下一个月是否领金恰好决定本项是否达标。

## 个人养老金身故继承与资金账户注销

[《个人养老金实施办法》](https://jdjc.mof.gov.cn/fgzd/202211/t20221109_3850485.htm)（人社部发〔2022〕70号，2022年10月26日印发，第51条规定自印发之日起施行）第15条第1款以身故为条件。账户内现金和产品权益均可继承，社保卡注销与继承人确定不影响这一范围。第2款处理资金去向。模型选取社保卡因身故注销时由继承人指定账户、因出国（境）定居注销时由本人指定账户两种情形。模型只核对谁指定收款账户，不判断账户归属或第三方账户能否使用。没有正数现金、主体资格或指定及银行审查未核实、其他注销原因或未注销时，模型均不指定去向。

[银保监规〔2022〕16号](https://www.ssf.gov.cn/portal/rootfiles/2023/01/06/1674645067833569-1674645067856452.pdf#page=11)（2022年11月17日印发，所附暂行办法第62条规定自印发之日起施行）第27条另及无社保卡情形，要求银行审查并符合有关规定，产品赎回等按继承人要求办理。第28条列明换户并转移完成、达到领取条件且领完并完成个税代扣代缴，以及其他规定情形。身故本身不能证明换户。第26条假名或虚假代理开户另行处理。[人社部发〔2025〕39号](../corpus/personal_pension_withdrawal_notice.md)（2025年9月1日起实施）第一、二、三部分重申死亡可继承，已购产品适用产品规则，参加人一般领取另有核验和划款程序。

[Lean 模型](../CnLaw/Semantics/PersonalPensionInheritance.lean)的 `closure_iff` 分别核验第16条的转移完成和领取完毕。按同一业务、同一结算口径，以分对照原现金和产品权益各自的应办与已办金额，赎回款不重复计算。路径依据、税务等手续及账面外未结权益（含零估值产品）由外部核实。路径不明、原总额为零或任一类超额均待核，不能仅凭当前余额为零推定办结。少一分或其余条件未满足均暂缓。模型不认定继承人、分配份额或决定产品如何变现。

验收例中，继承人已确定，社保卡因身故注销，银行审查通过。现金2万元已转至继承人指定账户，3万元产品尚未转移，`cash_only_pending` 证明此时不能按转移完成销户。剩余权益依法全部转移且其余条件已核实时，银行注销该资金账户。

## 个人养老金医保费用领取事由

| 法定位置 | 核验规则 | Lean 定理 |
|---|---|---|
| 人社部发〔2025〕39号第一条第（四）项 | 只累计申请日前12个月内本人、配偶或未成年子女与基本医保相关的、扣除医保报销后的目录内个人自付。累计额严格超过适用省级行政区上一年度居民人均可支配收入，才触发本项。 | `includes_iff`、`aligned_iff`、`contribution_covered`、`outside_catalogue_cannot_close_gap`、`assess_verified`、`equality_and_one_fen` |
| 第三条、第七条 | 通知自2025年9月1日实施。无法经信息共享核实的事实由经办机构核实材料，模型不把可能计入但事实缺失的记录当零。 | `before_effective_day`、`contribution_missing`、`total_missing_iff`、`assess_needs_review_iff` |

语料锁定2025年7月13日署发版本，从文号收录至第七条（落款和网页附属内容不入正文）。原文以“一、”至“七、”标记正文段，机器按原序号索引，第一条第（四）项为首段首款下的 `[1, 4]`。核对了《个人养老金实施办法》第十二条第（四）项及人社部发〔2024〕87号第四条第（一）、（二）项。前者保留国家规定的其他领取情形，后者规定重大疾病等情形的具体办法另行制定，并明确申领渠道与经办核实。两份文件均未给出医保金额门槛。39号通知第一条第（四）项给出该门槛。 [官方原文](https://app.www.gov.cn/govdata/gov/202508/19/534954/article.html) · [锁定语料](../corpus/personal_pension_withdrawal_notice.md) · [《实施办法》](https://app.www.gov.cn/govdata/gov/202211/06/493994/article.html) · [87号通知](https://fgk.chinatax.gov.cn/zcfgk/c100013/c5236500/content.html)

**事实边界。** 模型接收适用省、自治区或直辖市已经核定的统计基准，以及已查全去重、经办口径已核定可纳入同一次累计的账单。不同人员的支出能否合并若未核实，账单集合仍为待核输入。模型验证基准年份与申请年份相差一年，但不确定跨省情形应采用哪一省的标准，也不从原始发票推断目录归类、人员关系或报销结算。日期按公历回推12个月同日，计入起日而不计入申请日。申请日为2月29日、上年无同日时返回待核，不自行选定替代截点。已知不合口径的记录即使缺少金额也不计入，可能计入的记录缺少关键事实则返回待核。

**验收。** 假定适用省级基准为40,000元（4,000,000分）。合规目录内自付为4,000,000分时本项未触发，增至4,000,001分才触发。若目录内为3,999,999分，另有2分目录外费用，即使合计超过基准，本项仍未触发。这是明示门槛的规则核验，不新增立法缺陷，不判断失业保险、低保等其他领取事由或申请是否获准。 [Lean 模型和算例](../CnLaw/Semantics/PersonalPensionMedicalExpenses.lean) · [认领 #319](https://github.com/lean-cn-law/lean-cn-law/issues/319)

## 共同劳动争议的代表人数与处分授权

[《劳动争议调解仲裁法》](https://chinajob.mohrss.gov.cn/c/2022-07-15/356212.shtml)第 7 条（2008-05-01 施行）允许有共同请求的十人以上劳动者推举代表参加调解、仲裁或者诉讼。人数或共同请求事实不明时，`mayElect` 返回待核。

[《劳动人事争议仲裁办案规则》](https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20200617/t0035_1388307.html)（人社部令第 33 号，2017-07-01 施行）第 62 条第 1 款另将履行集体合同争议纳入本节。任一事由成立即可确认范围。第 2 款下，`sectionRestrictions` 区分符合第 56 条第 1 款条件与实际采用简易处理，二者均确认时免受本节限制。未核实是否简易处理或简易处理依据存疑时待核。

仅在适用本节限制的共同请求仲裁中，`slate_iff` 核验第 63 条第 1 款的三至五名代表。推举资格成立但代表人数未知时待核。第 2 款的工会或代表申请仲裁路径另行判断。对代表关系已确认的特定当事人，通常仲裁行为对其发生效力。变更、放弃仲裁请求、承认对方仲裁请求或和解须逐项核对本人同意。行为或所需同意不明时待核。`disposition_requires_consent` 只判断该项授权。 [Lean](../CnLaw/Semantics/LaborDisputeRepresentatives.lean)

## 劳动仲裁审限与重新起算

[《劳动争议调解仲裁法》](../corpus/labor_arbitration_law.md)第 43 条第 1 款（2008 年 5 月 1 日起施行）与[《劳动人事争议仲裁办案规则》](../corpus/labor_arbitration_case_rules.md)第 45、46 条（人社部令第 33 号，2017 年 7 月 1 日起施行）。[法律原文](https://chinajob.mohrss.gov.cn/c/2022-07-15/356212.shtml) · [规章原文](https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20200617/t0035_1388307.html) · [Lean 模型](../CnLaw/Semantics/LaborArbitrationPeriod.lean) · [认领 #511](https://github.com/lean-cn-law/lean-cn-law/issues/511)

- 第 43 条第 1 款、第 45 条。仲裁委员会受理申请之日起普通审限为 45 日。案情复杂需要延期时，法律规定主任批准，办案规则明确由主任或其委托的仲裁院负责人书面批准，并书面通知当事人。`limit` 仅计本期间手续齐备的实际延长日数（1 至 15 日）。`limit_bounds`、`maximum_extension` 和 `deadline_boundary` 核验单期上限 60 日、届满当日及次日。
- 第 46 条第（一）（三）至（五）项。`Restart` 分别以仲裁庭决定追加当事人或第三人、受理增加或变更的请求、合并处理时受理反申请、接受移送之日为界。`restart_counted` 只计新期间日数。仅提出请求或反申请、反申请另案处理时，原案按 `continuing_counted` 累计。
- 第（二）项补正材料影响收到申请的时间，模型从受理开始。第（六）项中止审理、公告送达期间已从输入日数中扣除。第（七）项另行计算的特殊规则须另核。

`assess` 使用已核实的最近一次重算事由或继续计时事实及分段日数。关键事实缺失、延期手续不符或日数越界返回待核（`counted_none_iff`、`extended_none_iff`、`assess_none_iff`）。模型不判定手续瑕疵的效力，不换算日历截止日，不判断申请时效或逾期起诉。

## 劳动支付令督促程序终结后的直接起诉

[劳动争议解释（一）](../corpus/labor_dispute_interp1.md)（法释〔2020〕26号，2021 年 1 月 1 日起施行）第 13 条第 2、3 款以法院裁定终结督促程序、劳动者随后直接起诉为共同前提。[Lean 模型](../CnLaw/Semantics/LaborPaymentOrder.lean)按劳动者实际申请支付令的依据分流。

| 申请依据 | 起诉依据与法院处理 | 充要条件 |
|---|---|---|
| [劳动合同法](../corpus/labor_contract_law.md)（2012 年修正）第 30 条第 2 款，拖欠或未足额支付劳动报酬 | 就劳动争议事项起诉，法院应告知先向劳动争议仲裁机构申请仲裁 | `arbitration_iff` |
| [劳动争议调解仲裁法](../corpus/labor_arbitration_law.md)（2008 年 5 月 1 日起施行）第 16 条，就拖欠劳动报酬、工伤医疗费、经济补偿或赔偿金达成调解协议，用人单位在约定期限内未履行，劳动者持协议书申请 | 依据同一调解协议起诉，法院应予受理 | `acceptance_iff` |

`pending_iff` 覆盖关键事实缺失或条件不符，包括仅知支付令失效、未核实终结裁定以及改据其他协议起诉。待核不等于不予受理。模型限于正金额，零额待核（`zero_pending`）。从一分钱起金额不影响分流（`positive_amount_irrelevant`），同为欠薪 20,000 元（2,000,000 分）的两条路径见 `same_wage_arrears_20000`。不判断第 1 款的支付令申请受理、终结事由或实体胜诉。

## 劳动仲裁先予执行的条件与裁量

[《劳动争议调解仲裁法》第 44 条](https://chinajob.mohrss.gov.cn/c/2022-07-15/356212.shtml)（2008 年 5 月 1 日施行）与[《劳动人事争议仲裁办案规则》第 51 条](https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20200617/t0035_1388307.html)（人社部令第 33 号，2017 年 7 月 1 日施行）各款对应一致。

- 第一款及第二款第一、二项。追索劳动报酬、工伤医疗费、经济补偿或者赔偿金的案件，当事人已申请先予执行，权利义务关系明确，且不先予执行将严重影响申请人的生活，仲裁庭可以裁决先予执行。案件归类和两项事实由外部查明。任何一项欠缺都不能依据本条裁决（`mayOrder_iff`、`blocked_iff`）。
- 仲裁庭可决定不予先予执行。若裁决先予执行，则移送人民法院执行（`discretion_iff`）。模型不判断法院执行结果。
- 第三款。劳动者申请时可以不提供担保（`security_iff`）。不能据此推断其他申请人必须提供担保。

[Lean 模型](../CnLaw/Semantics/LaborAdvanceExecution.lean)用正整数分记录追索额，正数是输入约定。第 47 条的终局裁决金额门槛不参与判断（`amount_irrelevant`）。

## 工资欠条与直接起诉

[最高人民法院关于审理劳动争议案件适用法律问题的解释（一）第十五条](https://www.court.gov.cn/zixun/xiangqing/282121.html)（法释〔2020〕26号，2021 年 1 月 1 日起施行）与[仓库语料](../corpus/labor_dispute_interp1.md#L101)正文逐字一致。

[LaborDispute.WageIOU.route](../CnLaw/Semantics/LaborDispute.lean) 限于劳动者直接起诉追索欠薪。调用者核定劳动者是否以用人单位的工资欠条为证据，并列出诉请涉及的全部劳动关系其他争议。证据条件成立且列表为空时，视为拖欠劳动报酬争议，法院按照普通民事纠纷受理。确认劳动关系请求出现在列表任何位置都排除本条路径。

`accept_iff` 和 `outside_iff` 分别刻画两个分支。`amount_independent` 证明在模型所取的正整数分范围内，追索额不影响分流。模型不认定欠条真伪、个案时际适用或实体给付责任，也不从 `outsideArticle15` 推出必须先仲裁。

## 劳动仲裁不到庭与中途退庭

[《中华人民共和国劳动争议调解仲裁法》](https://chinajob.mohrss.gov.cn/h5/c/2022-07-15/356212.shtml)（2007 年 12 月 29 日公布，2008 年 5 月 1 日施行）第 35、36 条与[《劳动人事争议仲裁办案规则》](https://chinajob.mohrss.gov.cn/h5/c/2022-07-15/356204.shtml)（人社部令第 33 号，2017 年 7 月 1 日施行并取代第 2 号令）第 38、39、59 条共同限定[本模型](../CnLaw/Semantics/LaborArbitrationAttendance.lean)的适用范围。限两者共同适用、仍应开庭的同一请求。是否延期、送达事实、正当理由和仲裁庭同意均须另行认定。

- 第 36 条第 1、2 款分别对应 `withdrawal_iff` 和 `default_iff`。逐方检查收到书面开庭通知后无正当理由拒不到庭或未经仲裁庭同意中途退庭的情形。申请人一侧可以视为撤回仲裁申请，被申请人一侧可以缺席裁决。正常出庭、有正当理由未到庭或经同意退庭均不触发该方措施（`attendance_bar`）。
- 未收到书面通知时，两种行为均不足以触发相应措施。简易处理案件以简便方式送达书面开庭通知时，按规则第 59 条第 2 款的“或者”逐项检查。未经当事人确认或缺少其他收悉证据，任一情形均阻却相应措施（`notice_bar`）。模型不判定电话等方式是否满足书面要求。
- `one_party_only` 验证通常书面通知下仅一方无故拒不到庭或擅自退庭、另一方正常到庭时的两种结果。`permissions` 仅分别列出授权条件是否满足，双方都触发时不推断并用或先后。不处理规则第 39 条的重新申请问题，也不把按撤回处理等同于第 35 条的自行撤回。

## 劳动仲裁裁决后的起诉与撤销申请

双方同日收到第 47 条终局裁决书，劳动者未起诉。到第 20 日，劳动者的通常起诉期已过。单位有证据证明仲裁委无管辖权，仍可向仲裁委所在地中院申请撤销。若法院裁定撤销，双方各自收到撤销裁定书后，又有 15 日可就该劳动争议事项起诉。[模型](../CnLaw/Semantics/LaborAwardRemedies.lean)中的 `asymmetric_interval_iff` 将同日收件时的差异精确到第 16 至 30 日及证据条件，`day_twenty` 和 `new_suit_window` 分别核验上述两步。

| 依据 | 谁能采取什么行动 | 收件人及起算文书 |
|---|---|---|
| 第 48 条 | 不服终局裁决的劳动者可向法院起诉 | 劳动者收到裁决书，15 日 |
| 第 49 条第 1、2 款 | 单位可凭证据向仲裁委所在地中院申请撤销。合议庭审查核实任一法定情形后，法院应裁定撤销 | 单位收到裁决书，30 日 |
| 第 49 条第 3 款 | 裁决被撤销后，双方均可起诉 | 各自收到撤销裁定书，15 日 |
| 第 50 条 | 不服非终局裁决的任一方可起诉。期满不起诉的，裁决书发生法律效力 | 各自收到裁决书，15 日 |

`Ground` 依第 49 条第 1 款六项列举。输入一个有证据证明的事由即可，单纯不服不足。衔接意见（一）第 17 条针对符合简易处理条件且已保障当事人陈述意见权利的案件。仲裁委依案情确定举证期限、开庭日期、审理程序、文书制作等事项并作出终局裁决，单位据此以违反法定程序为由申请撤销，法院不予支持。该条涉及审查结果，不能据此推导不予受理。模型不认定证据或推定撤销结果，也不从一方逾期推断裁决生效。

劳动争议解释（一）第 21 条适用于劳动者已依第 48 条向基层法院起诉的情形。中院对单位的撤销申请不予受理，已受理的裁定驳回申请。劳动者被驳回起诉或撤诉后，单位收到相应裁定书另起 30 日申请撤销。第 22 条规定的驳回申请裁定不会触发双方的 15 日起诉期。

限类型已明确的单份普通裁决。解释（一）第 18 至 20 条涉及的未标明类型、同书混合事项，以及衔接意见（一）第 12 至 14 条的分别制书、合并审查事由和部分调解另行处理。输入为相应收件后已过日数，收件当日为 0，含第 15 或 30 日。送达认定、假日顺延、期间耽误和执行另计。此为规则核验。

[调解仲裁法](https://chinajob.mohrss.gov.cn/h5/c/2022-07-15/356212.shtml)（2007 年 12 月 29 日通过，2008 年 5 月 1 日施行） · [解释（一）](https://www.court.gov.cn/zixun/xiangqing/282121.html)（法释〔2020〕26 号，2021 年 1 月 1 日施行） · [衔接意见（一）](https://www.court.gov.cn/zixun/xiangqing/347641.html) · [解释（二）](https://www.court.gov.cn/fabu/xiangqing/472691.html)（2025 年 9 月 1 日施行，废止解释（一）第 32 条第 1 款，不涉及上述条款）

## 劳动仲裁终局裁决的执行与撤销并行

[最高人民法院关于审理劳动争议案件适用法律问题的解释（一）](https://www.court.gov.cn/zixun/xiangqing/282121.html)（法释〔2020〕26号，2021 年 1 月 1 日施行）第 25 条对应 [LaborAwardEnforcement](../CnLaw/Semantics/LaborAwardEnforcement.lean)。[解释（二）](https://www.court.gov.cn/zixun/xiangqing/472691.html)第 21 条自 2025 年 9 月 1 日废止解释（一）第 32 条第 1 款，未废止第 25 条。

1. 第 1 款。对同一劳动争议仲裁终局裁决，劳动者向法院申请执行，单位向仲裁机构所在地中院申请撤销。两项申请并存时，法院应裁定中止执行。缺少任一条件，`orders` 返回空表，表示本模型不作判断。
2. 第 2 款。中止后，单位撤回撤销申请或申请被驳回，法院应裁定恢复执行。裁决被撤销，法院应裁定终结执行。
3. 第 3 款。以单位提出不予执行抗辩时为准。此前撤销申请已被驳回，单位又在执行程序中以相同理由抗辩，法院不予支持。即使驳回在申请执行之前，`defenseBarred` 也不要求曾经中止。撤回或理由不同等情形不能据此推断抗辩获支持。

终局性、法院是否符合要求、同一次申请的处理结果及理由是否相同均由外部查明。劳动者起诉与单位申请撤销并行见第 21 条，其他不予执行事由及证据审查见第 24 条，均不在本模型中判定。

## 劳动仲裁终局裁决的单项金额门槛

《劳动争议调解仲裁法》由主席令第八十号公布，自 2008 年 5 月 1 日起施行，复用现有语料。《劳动人事争议仲裁办案规则》为人社部令第 33 号，2017 年 5 月 8 日公布，自 7 月 1 日起施行，同时废止第 2 号令。本次收录第 33 号令全部 81 条，以上海市人社局官方转载为底本，与人社部中国就业网转载交叉核对。 [法律语料](../corpus/labor_arbitration_law.md) · [办案规则语料](../corpus/labor_arbitration_case_rules.md) · [上海市人社局](https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20200617/t0035_1388307.html) · [人社部中国就业网](https://chinajob.mohrss.gov.cn/h5/c/2022-07-15/356204.shtml)

| 法条 | 核验规则 | Lean 声明 |
|---|---|---|
| 调解仲裁法第 47 条第（一）项、办案规则第 50 条第 1 款 | 对劳动者依法追索且已归类的劳动报酬、工伤医疗费、经济补偿或赔偿金，以**裁决确定数额**而非申请数额比较 `单项金额 ≤ 12 × 当地月最低工资标准`。各项按整数分独立比较。 | `AwardKind`、`itemWithinCap`、`item_within_iff`、`item_above_iff`、`at_cap_and_one_fen_above` |
| 办案规则第 50 条第 1 款的数项情形 | 所有纳入核验的事项均不超限，即满足全项终局金额条件，合计数额不参与判定。有一项超限时，不能判为全项均满足，也不改变其他项的金额判定。 | `allItemsWithinCap`、`group_within_iff`、`group_above_iff`、`sum_above_but_items_within` |

月最低工资标准为 2,000 元，单项门槛为 24,000 元。工资裁决 24,000 元和经济补偿裁决 18,000 元分别达标，合计 42,000 元仍符合全项终局金额条件。若工资或其他单项为 24,000.01 元或 24,001 元，该项超限。零工资基准或空的事项列表返回 `none`，不是非终局结论。已认定的零金额仅就算术而言落在门槛内，模型不从驳回请求推导裁决类型。 [Lean 模型与验收定理](../CnLaw/Semantics/LaborArbitrationFinality.lean) · [认领 #337](https://github.com/lean-cn-law/lean-cn-law/issues/337)

模型不涵盖用人单位向劳动者追索赔偿，不划分裁决事项，不认定请求类别、适用的当地最低工资标准或第 47 条第（二）项，也不判断仲裁时效、裁决书类型或救济。办案规则第 50 条第 4 款规定终局与非终局事项并存时分别制书并告知救济权利。人社部、最高法衔接意见（一）第 10 条列举适用单项阈值的事项，第 11 条规定涉及确认劳动关系的同一案件作非终局裁决，第 12 条处理不涉及确认劳动关系且分别制书时的受理。《劳动争议司法解释（一）》第 19 条针对裁决书未标明类型且各项均不超限的情形，第 20 条针对终局和非终局事项已经写在同一裁决且当事人不服起诉的情形，法院按非终局裁决处理。程序上如何处理与各项金额应否合计是两个问题。此项是规则核验，不登记缺陷或修法建议。 [衔接意见（一）](https://www.court.gov.cn/zixun/xiangqing/347641.html) · [司法解释（一）语料](../corpus/labor_dispute_interp1.md) · [最高法原文](https://www.court.gov.cn/zixun/xiangqing/282121.html)

## 同一仲裁裁决中仅部分劳动者起诉

《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》第 17 条（法释〔2020〕26 号，2021 年 1 月 1 日起施行）按劳动者区分裁决效力。第 16 条处理对部分裁决事项起诉，另属不同情形。

- `scope_iff` 要求确认同一裁决，提供完整、不重复的劳动者编号名单，本人在列，且至少一人依法起诉、至少一人未起诉。
- `ineffective_iff` 与 `effective_iff` 分别刻画起诉者和未起诉者的效力。对未起诉者，模型另要求本人相关起诉期限均已届满且用人单位未就其部分起诉。这是保守核验前提，不是第 17 条明文。期限和起诉合法性由外部核实。
- `pending_iff` 覆盖范围外或关键事实不足的情形。`mustAccept_iff` 与 `acceptance_pending_iff` 仅在对本人已生效且本人申请执行时给出应当受理，其余返回 `none`，不推断不予受理。

甲、乙、丙收到同一份仲裁裁决，仅甲在法定期限内依法起诉。其他相关起诉期限均已届满，用人单位也未起诉。裁决对甲不发生法律效力，对乙、丙发生法律效力。乙、丙申请执行时，人民法院应当受理。受理申请不保证执行到位。 [three_workers_example](../CnLaw/Semantics/LaborAwardEffect.lean) · [语料](../corpus/labor_dispute_interp1.md) · [最高法原文](https://www.court.gov.cn/zixun/xiangqing/282121.html) · [认领 #518](https://github.com/lean-cn-law/lean-cn-law/issues/518)

## 项目工资资金的执行限制

[《保障农民工工资支付条例》第33条](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=449)（国务院令第724号，2019年12月30日公布，2020年5月1日起施行）对应 [WageFundProtection](../CnLaw/Semantics/WageFundProtection.lean)。对查封、冻结、划拨，`prohibition_iff` 证明禁令成立的充要条件为该笔资金属于受保护的农民工工资专用账户资金或工资保证金、无法律另有规定，且目的并非支付为本项目提供劳动的农民工工资。即使用人单位相同，也按该笔工资对应的实际劳动项目判断。

法律另有规定时转由该法判断。普通资金或本项目相应工资不因本条获得执行授权。缺少影响结论的事实时待核。划拨例按整数分记录，不计算可执行额。

[人社部发〔2020〕93号第1至5项](https://rst.ln.gov.cn/rst/zfxx/fdzdgknr/lzyj/rstgfxwj/qtwj31/2025091216410127021/index.shtml)用于界定输入。须先核定具体资金性质。冻结或划拨时，法院认定专户资金同时明显超出工程施工合同约定和足额支付本项目农民工工资所需全部人工费，或保证金超出主管部门公布的存储规定的，超出部分另行判断。预冻结、解除监管、执行异议和保函兑付均不在模型内。通知本身不作为“法律另有规定”输入。

## 工程项目欠薪的先行垫付与清偿

《保障农民工工资支付条例》由国务院令第 724 号于 2019 年 12 月 30 日公布，自 2020 年 5 月 1 日起施行。入库正文共 64 条，以国家行政法规库为准。与中国政府网公布本逐条对照，仅有章名排版和部分列项括号字形差异，第 29、30 条的正文及段落一致。 [国家行政法规库](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=449) · [中国政府网公布本](https://app.www.gov.cn/govdata/gov/202001/07/452792/article.html) · [语料快照](../corpus/migrant_worker_wage_payment_regulation.md)

| 法条 | 规则及输入边界 | Lean 声明 |
|---|---|---|
| 第 29 条第 2 款 | 须查明建设单位未按合同约定及时拨付工程款，并且该迟延导致相关农民工工资拖欠。法定限额是同一工程未结清的工程款，应垫付额取该限额与相关欠薪额的较小值。假定足额垫付后，未覆盖部分仍为欠薪。 | `assessArt29`、`art29_bounded_and_conserves`、`art29_balance_shortfall`、`art29_balance_covers`、`art29_zero_balance`、`art29_one_fen_boundary` |
| 第 30 条第 1、3 款 | 分包单位对所招用农民工的工资支付负直接责任。查明分包单位拖欠该工资后，施工总承包单位先行清偿核定的欠薪，再依法追偿。本模型核验第 3 款的清偿额，并在结果中标示先清偿、后依法追偿。不套用第 29 条限额，不判断实际支付或追偿资格，也不计算追偿金额。 | `assessArt30`、`art30_clears_full_wages` |

金额按整数分输入，两个入口分别判断。足以确定不触发该款（该款要件被排除或已核定欠薪为零）时返回不触发，其余关键事实缺失时返回待核，不把未知事实当作否或把未知金额当作零。两个入口都可针对同一项目分别核验，不表示两个主体应付金额可直接相加或欠薪可重复受偿。本模型不认定证据、因果关系、结算口径、责任竞合或追偿请求是否成立，不涵盖第 30 条第 4 款的转包情形及第 36、37 条的其他清偿事由。 [Lean 模型](../CnLaw/Semantics/ConstructionWageAdvance.lean) · [议题 #341](https://github.com/lean-cn-law/lean-cn-law/issues/341)

已查明建设单位未按约及时拨款导致欠薪 100,000 元。未结清工程款为 60,000 元时，应垫付 60,000 元，足额垫付后仍有 40,000 元未覆盖。未结清工程款为 120,000 元时，法定限额仍为 120,000 元，但应垫付额为 100,000 元。 [验收定理](../CnLaw/Semantics/ConstructionWageAdvance.lean)

法释〔2026〕12 号自 2026 年 6 月 30 日起施行，第 8 条明确法院依法支持依据条例第 29、30、36、37 条提出的相应工资请求，并未另定第 29 条限额。最高人民法院建设工程施工合同纠纷典型案例二中，总包与分包尚未进行工程结算，法院仍支持劳动者向分包和总包主张已查明的欠薪。最高人民法院治理欠薪典型案例三中，法院判令建设单位在欠付工程款范围内先行垫付，该案另涉及代位诉讼中的受偿顺位，本模型不作顺位裁判。这是现行规则核验，不新增缺陷或修法建议。 [建工解释（二）第 8 条](https://www.court.gov.cn/zixun/xiangqing/504221.html) · [建工典型案例二](https://www.court.gov.cn/zixun/xiangqing/504211.html) · [治理欠薪典型案例三](https://www.court.gov.cn/zixun/xiangqing/518671.html)

## 工伤职工生活护理费的三级计发标准

[《工伤保险条例》第三十四条](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=610)采用国务院令第 586 号修订、2011 年 1 月 1 日起施行的[两款原文](../corpus/work_injury_regulation_article_34.md)。第一款规定，工伤职工已评定伤残等级，且经劳动能力鉴定委员会确认需要生活护理的，由工伤保险基金按月支付。第二款以生活自理能力确定比例。生活完全不能自理、生活大部分不能自理、生活部分不能自理分别按统筹地区上年度职工月平均工资的 50%、40%、30% 计发。基数为 9,000 元时，每月分别为 4,500、3,600、2,700 元。

[模型](../CnLaw/Semantics/WorkInjuryLivingCare.lean)以工伤事实已确定为前提。尚未核实伤残等级已评定、未取得委员会确认、护理等级或工资缺失时，金额待核。零基数也按数据异常待核。工资按分输入，结果精确保留到十分之一分，不预设取整规则。护理依赖程度和工资中任一项提高、另一项不变或提高时，金额不会下降。[Issue #501](https://github.com/lean-cn-law/lean-cn-law/issues/501)

## 一级至四级工伤职工退休后的待遇差额

《工伤保险条例》第35条第（三）项适用国务院令第586号修订文本，自2011年1月1日起施行。节录第35条全条，骨架定位为第1款第（三）项 `[1, 3]`。模型以已核定的工伤伤残等级、是否达到适用退休年龄并依法办妥退休手续、原月伤残津贴及同一给付期核定的月基本养老保险待遇为输入。《社会保险法》第40条同样规定停发伤残津贴、享受基本养老保险待遇和由工伤保险基金补差。本模型不推算退休日期、劳动合同终止时点、养老金领取资格或两项金额。[国家行政法规库](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=610) · [第586号令](https://www.moj.gov.cn/pub/sfbgw/zcjd/201012/t20101224_389943.html) · [第35条节录](../corpus/work_injury_regulation_article_35.md) · [《社会保险法》第40条](../corpus/social_insurance_law.md)

适用时停发原伤残津贴。工伤保险基金仅补足基本养老金低于原伤残津贴的差额，合计是两者中的较高额。必要事实未查明则待核，已查明等级或退休事实不符合适用前提则不适用本项。定理穷尽适用、待核及不适用三种分支，并以整数分核验等额、相差一分和零金额边界。原月伤残津贴为5,000元时，月基本养老金为4,200／5,000／5,500元，基金补差分别为800／0／0元，合计分别为5,000／5,000／5,500元。此为规则核验，不认定法规缺陷。[模型与定理](../CnLaw/Semantics/WorkInjuryRetirementSupplement.lean) · [认领 #350](https://github.com/lean-cn-law/lean-cn-law/issues/350)

## 非因工病休的医疗期额度与累计窗口

《企业职工患病或非因工负伤医疗期规定》（劳部发〔1994〕479 号，1994 年 12 月 1 日公布，1995 年 1 月 1 日起施行）全文九条以人社部规章 PDF 为准。入库时只移除页眉页脚并合并视觉换行，保留原文字词、标点与第 3 条的两项结构。 [人社部原文](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229611332535578.pdf#page=1) · [语料快照](../corpus/medical_leave_regulation.md)

| 法条 | 核验规则 | Lean 声明 |
|---|---|---|
| 第 3 条第（一）、（二）项 | 实际工作年限与在本单位工作年限分别输入，共决定六档医疗期。用精确年数比较，不向下取整。相邻档次的“以上／以下”用到同一数值，本模型不代替适用机关选定相等点的口径。恰满总工龄 10 年、恰满本单位 5 年，以及在适用第（二）项时恰满本单位 10、15、20 年，均转人工核定。 | `art3Band`、`art3_under_ten`、`art3_over_ten`、`art3_exact_total_ten` |
| 第 4 条 | 额度与观察窗口分别为 3／6、6／12、9／15、12／18、18／24、24／30 个月。同一窗口内多段已核定的病休时长精确相加。中途返岗的时段不计入，也不清零。累计达到额度即用满，少一个记账单位则未用满。 | `all_quota_window_pairs`、`assess_result`、`assess_return_to_work_keeps_balance`、`threshold_exact_and_one_unit_short` |

劳部发〔1995〕236 号第一部分说明从首次病休的第一天起累计，病休期间包含公休、假日和法定节日。核验器接受已据适用规则核定的窗口起止、病休记录和精确时长，不把自然月换成固定天数。跨边界病休须先核定窗口内部分再传入。按先后排列且不重叠的记录才能进入累计，缺少适用范围、工龄、窗口或完整台账均不视为零病休。地区特别规则、特殊疾病延长、跨窗口重启、病假待遇及解除劳动合同均不在模型判定范围。 [劳部发〔1995〕236 号全文](https://www.lg.gov.cn/zwfw/zdfw/sb/zcfg/content/post_2837855.html) · [广州市人社局对实施通知的说明](https://rsj.gz.gov.cn/zmhd/cjwt/ldbz/content/post_10319021.html)

验收算例中，实际工作 8 年、本单位工作 2 年，适用医疗期 3 个月、观察窗口 6 个月。窗口内先病休 1 个月，返岗后再病休 2 个月，累计 3 个月恰好用满额度。这是现行一般规则的核验，不新增缺陷或修法建议。 [Lean 模型与证明](../CnLaw/Semantics/MedicalLeave.lean) · [议题 #351](https://github.com/lean-cn-law/lean-cn-law/issues/351)

---

## 跨统筹地区转移基本医疗保险关系

[《社会保险经办条例》](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1693)（国务院令第765号，2023年8月16日公布，2023年12月1日起施行）第13条前两款分别规定两种制度内转移。[Lean 模型](../CnLaw/Semantics/MedicalInsuranceTransfer.lean)以已确认的参保关系为前提，第3款的跨制度转移另依规定。

| 条款 | 跨统筹地区的事实 | 关系转移的效果 |
|---|---|---|
| 第1款，职工医保 | 就业 | 随同转移 |
| 第2款，城乡居民医保 | 迁移户籍或者变动经常居住地，任一项成立即可 | 可以按照规定随同转移 |

每项事实单独核实是否跨统筹地区。区内迁户加上跨区出差，不能拼成跨区迁户。居民两项均否定才判定本款未触发；一项未明且另一项未获肯定时保留未决。职工跨区就业事实未明时同样保留未决。未触发仅限所查条款。

**办理边界。** [《基本医疗保险关系转移接续暂行办法》](https://www.nhsa.gov.cn/art/2021/11/26/art_37_7408.html)（医保办发〔2021〕43号，2021年12月1日起实施）第2、5条所称职工医保参保人员不含退休人员。跨区就业者在转出地已中止参保、在转入地按规定参加职工医保的，应申请接续。对因户籍或常住地变动跨区流动的居民，原则上当年度在转入地不再办理，按转入地规定参加下一年度居民医保后可申请。模型沿用条例的“经常居住地”，不推定其与办法的“常住地”在个案中等同，也不判断申请、办结或待遇。

## 用人单位欠缴社会保险费的滞纳金与罚款

[《社会保险法》第 86 条](../corpus/social_insurance_law.md)采用 2018 年 12 月 29 日修正生效的版本，已核对[政府公布文本](https://www.gsjn.gov.cn/zfxxgk/zfbmxxgk/rsj/fdzdgknr/xyxx/art/2023/art_afe662ed845c4c48b09eff9616d75f61.html)。[SocialInsuranceArrears](../CnLaw/Semantics/SocialInsuranceArrears.lean)适用于已确认用人单位未按时足额缴费且欠缴本金不变的期间（`source_valid`）。

| 法定后果 | 核验规则 | 定理 |
| --- | --- | --- |
| 滞纳金 | 自欠缴之日起按日加收万分之五。以万分之一分为单位，`lateFee` 返回欠缴本金（分） × 计收天数 × 5，保留不足一分的部分。 | `lateFee_exact`、`one_fen` |
| 行政罚款 | 社会保险费征收机构责令限期缴纳或者补足后，逾期仍不缴纳，`fine` 才返回有关行政部门适用的欠缴本金 1 至 3 倍闭区间。未责令、期限未届满或按期履行均不触发。 | `fine_range_iff`、`fine_notTriggered_iff` |
| 待核 | 本金缺失或为零时两项均待核。天数缺失或为零时滞纳金待核。责令履行状态不明时罚款待核。 | `lateFee_pending_iff`、`fine_pending_iff` |

欠缴 10,000 元计收 10 日，滞纳金为 50 元。限期未届满时不触发罚款，逾期仍未缴纳时罚款区间为 10,000 至 30,000 元（`ten_days_example`）。模型不推算期限、舍入金额或选定罚款倍数。

---

## 领取失业保险金期间的职工医保

[《社会保险法》第 48 条第 1、2 款](../corpus/social_insurance_law.md)采用 2018 年 12 月 29 日修正并生效的版本，已与[市场监管总局公布文本](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e81d115419b4463ebb59ec46467fb136.html)逐字核对。[Lean 模块](../CnLaw/Semantics/UnemploymentMedicalInsurance.lean)用 `sources_valid` 核验两款的位置和效力标记。

| 依据 | 同一期间的核验结果 | 定理 |
| --- | --- | --- |
| 第 1 款 | 失业人员领取失业保险金期间，参加职工基本医疗保险并享受基本医疗保险待遇。 | `coverage_iff` |
| 第 2 款 | 失业保险基金全额支付核定应缴的基本医疗保险费，个人缴费为零。已核定的 0 分和 1 分均按原额处理。 | `fund_pays_full_premium`、`zero_or_one_fen` |
| 事实边界 | 领金事实不明则待核。确认不在领金期间时，本条不适用，其他医保权益和缴费责任另行判断。已确认领金但金额不明时，仅基金支付额待核。 | `receipt_needs_review_iff`、`outside_period_iff`、`pending_amount_iff` |

`monthly_400_yuan` 核验当月领金且应缴 40,000 分时，基金支付 40,000 分，个人缴纳 0 分。领金状态与应缴金额由外部核定。模型不计算领金资格、缴费基数、费率或医疗费用报销额。

## 离境定居后职工基本养老保险个人账户的保留与一次性支付

[《社会保险法》第 14 条语料](../corpus/social_insurance_law.md)复用 2018 年 12 月 29 日修正生效的版本，已与[国家税务总局公开文本](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5192937/content.html)逐字核对。[《实施〈中华人民共和国社会保险法〉若干规定》语料](../corpus/social_insurance_law_implementation.md)锁定[文化和旅游部转载的人社部令第 13 号正文](https://www.mct.gov.cn/preview/whhlyqyzcxxfw/zhgl/202105/t20210513_924442.html)，2011 年 6 月 29 日公布、7 月 1 日起施行，收录正文引言与第 1 至 30 条，不含公布令和页面附加内容。第 6 条第 1 款的程序也与[嘉峪关市人社局转载](https://www.jyg.gov.cn/rsj/zwxxgk/zc/xzfg/cxjmshbx/art/2022/art_1b39cf5c3a8342d7ad7a3612242a83cd.html)交叉核对。形式化见 [PensionAccountAbroad.lean](../CnLaw/Semantics/PensionAccountAbroad.lean)。

| 条款 | 模型结论 | 证明 |
| --- | --- | --- |
| 法第 14 条、规定第 6 条第 1 款前两句 | 职工基本养老保险个人账户不得提前支取。达到法定领取基本养老金条件前离境定居，默认保留个人账户。仅离境而未丧失国籍的，不能走本条的一次性支付路径。 | `sources_valid`、`out_of_scope`、`retain_if_nationality_kept` |
| 规定第 6 条第 1 款后两句 | 丧失中华人民共和国国籍后，本人在离境时或离境后书面提出终止申请。经办机构收到申请后须书面告知保留账户的权利及终止关系的后果，之后须由本人书面确认。已核实某一步未完成的，账户仍保留。 | `retain_if_no_application`、`retain_if_no_notice`、`retain_if_no_confirmation` |
| 规定第 6 条第 1 款末句 | 已核实适用范围、国籍及完整程序，且储存额已核定的，模型才返回终止职工基本养老保险关系并向本人一次性支付全部储存额。零分和一分均按核定值处理。 | `terminate_and_pay_iff`、`zero_or_one_fen` |
| 事实输入层 | 按参保、离境定居、离境时的领取资格、本次核验时是否仍未达到领取条件且未开始领取待遇、国籍和文书顺序核对。走到某一步时该事实未核实则返回待核，不当作已核实不成立。金额仅在可进入支付分支时影响结论。 | `needs_review_iff` |

**验收算例。**离境定居前未达到领取条件、本次核验时仍未达到领取条件且未开始领取待遇，已丧失国籍，账户有 80,000 元。仅有本人书面申请，且确定尚未书面告知和确认时，不终止、不支付。经办机构书面告知并由本人书面确认后，模型返回终止关系并一次性支付 8,000,000 分，即 80,000 元。见 `application_only_retains_80000_yuan` 与 `notified_and_confirmed_pays_80000_yuan`。

**边界。**资格锚定离境定居时，并非只判断是否达到法定退休年龄。模型不计算年龄或缴费资格、待遇或利息，也不认定国籍或文书真伪。本次核验时已达到领取条件或已开始领取待遇的，模型返回不适用。这是本模块的范围限制，不是给第 6 条新增法定条件。死亡继承、其他参保群体的离境处理与规定第 3 条的另一条终止路径也不在范围内。保留账户不是核定养老金待遇。渐进式延迟退休及最低缴费年限属于资格判断，《社会保险经办条例》第 18 条调整通常的养老金申领，均未替代本处第 6 条的书面程序。本专题只核验现行规则，不新增缺陷记录或修法建议。[延迟退休决定及所附办法第 2 条](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202501/t20250102_3979012.html) · [社会保险经办条例第 18 条](https://app.www.gov.cn/govdata/gov/202309/01/506777/article.html) · [福建省人社厅关于失籍后申请的答复](https://rst.fujian.gov.cn/wz/cjwt/czzgly/202311/t20231113_6294781.htm)

## 上海特殊工种提前退休的工作年限合并

上海市人力资源和社会保障局 2026 年 7 月 24 日印发的[沪人社规〔2026〕16 号](https://www.shanghai.gov.cn/gwk/search/content/t0035_1443100)属于行政规范性文件。[正文第一部分第（二）项](../corpus/shanghai_enterprise_pension_notice.md#L17)对应无条号节点路径 `[1, 2]`。[模型](../CnLaw/Semantics/ShanghaiSpecialWorkDuration.lean)限于参加企业职工基本养老保险、按特殊工种提前申领的情形。依第一、五部分，待遇领取地须确认为上海，申领手续办理日须在 2026 年 8 月 16 日至 2031 年 8 月 15 日之间（含首尾两日）。

**上位依据与权限边界**　[全国人大常委会关于实施渐进式延迟法定退休年龄的决定第四项及所附国务院办法第八条](../corpus/gradual_retirement_decision.md#L19)自 2025 年 1 月 1 日起施行。决定允许国务院补充、细化，办法保留符合条件的特殊工种职工申请提前退休的路径。两处均未直接授权上海另定工种目录或规定跨工种算法。此处仅按上海通知核验本地口径。

选择合并时，按已核实且互不重复的实际工作整月汇总。高空和特别繁重体力劳动为 120 个月，井下和高温为 108 个月，其他有害身体健康工种为 96 个月。同档先合计，跨档再相加。`longest_standard` 证明总月数须为正且达到每个有实际工作记录的档次所要求的月数，等价于取其中最长门槛。这里不计第一部分第（一）项所涉折算工龄，不推定不足整月的处理方式。

日期无效、日期或领取地未知时待核。确认异地或超出版本期则不适用。在适用范围内，任一档分类、去重或月数未核清均待核，确认未从事填零，三档全零未达标。工种认定、年龄、最低缴费年限及最终资格另核。[认领 #529](https://github.com/lean-cn-law/lean-cn-law/issues/529)

## 上海工伤辅助器具异地配置与更换

[《上海市工伤保险辅助器具配置管理实施办法》](https://rsj.sh.gov.cn/tshbx_17729/20241220/t0035_1429542.html)（沪人社规〔2024〕23号）第二、七、二十四条。限上海认定工伤、因日常生活或就业需要且已确认配置需要的外省市办理场景。有效期为 2024-11-30 至 2029-11-29（含首尾）。施行前已确认、需要配置或达到最低使用年限后需要更换的也适用。适用期、确认及更换手续由外部核实。先排除第十三条第二款规定的最低使用年限内因质量、服务或本人使用不当而维修、更换的费用。

| 条文 | 模型与证明 |
| --- | --- |
| 第十四、十五条 | 假牙应在本市定点医疗机构配置，`dentures_separate` 留待另核。`eligible_iff` 要求异地长期居住、常驻异地工作、异地转诊转院至少一项成立，且市社保经办机构同意、外省市机构协议资格已核实为真。 |
| 第十五、十六条 | `standard_iff` 对符合其余规定的普通费用原样传递适用的上海目录标准（分），缺值仍为空，不计算实付额。第十三、二十二条的基金支付及应参未参、未按规定缴费期间的用人单位支付另核。 |
| 第二十条 | `noncontracted` 判定在非协议机构配置由本人承担。`unknown_provider` 对资格未知留待核实。`contracted_charges` 区分协议机构违规擅自超出配置项目范围和最高限额标准（机构承担）与本人要求超出（本人承担）。按已归类的费用判断，不拆分差额，单项超出或归因不清留待复核。 |

[Lean](../CnLaw/Semantics/ShanghaiAwayDevice.lean)

## 上海企业职工过渡性养老金的两段计发与进位

沪人社规〔2026〕16 号是上海市人力资源和社会保障局于 2026 年 7 月 24 日印发的行政规范性文件。国发〔2005〕38 号第六部分要求省级人民政府制定具体过渡办法，本模型不把上海公式推广至其他地区。锁定语料收录通知第一至第五部分正文，不含基础养老金附件。通知的中文分段编号在无条号正文节点中按 `[1]` 至 `[5]` 定位，不转写为“第一条”至“第五条”。[市政府原文](https://www.shanghai.gov.cn/gwk/search/content/t0035_1443100) · [市人社局原文](https://rsj.sh.gov.cn/tshbx_17729/20260813/t0035_1443100.html) · [国务院决定](https://fgk.chinatax.gov.cn/zcfgk/c102440/c5193739/content.html) · [固定语料](../corpus/shanghai_enterprise_pension_notice.md) · [Lean 模型](../CnLaw/Semantics/ShanghaiTransitionalPension.lean) · [认领 #362](https://github.com/lean-cn-law/lean-cn-law/issues/362)

| 通知位置 | 模型核验 |
|---|---|
| 第三部分第 1 段，参照第一部分 | 待遇领取地确认为上海、满足企业职工基本养老金申领条件，并在 1992 年底以前参加工作。资格和待遇领取地由外部核定，不能仅凭户籍、参保地或工资金额推定。 |
| 第三部分第 2、3 段 | 第一段月额为申领时上年度上海全口径城镇单位就业人员月平均工资 × 本人经核定的 1992 年底以前视同缴费年限 × 1.2%。第二段月额为申领时 1993–1997 年对应的“虚账实记”总额 ÷ 120。依法补缴的，采用补缴后核定的对应总额，不以个人账户总余额代替，也不反推记账金额。 |
| 第四部分 | 两段先精确相加，再对过渡性养老金合计额见分进角。已是整角则保持不变。不计算基础养老金或个人账户养老金。 |
| 第五部分 | 闭区间为 2026 年 8 月 16 日至 2031 年 8 月 15 日，判定用办理申领手续日期，不用首个发放月。沪人社规〔2021〕32 号和〔2021〕27 号在生效日废止，本模型不回推旧版本，也不对期满后办理申领手续的案件适用本版本。 |

金额输入用整数分，年限输入用万分之一年表达已经核定的值。第一部分提到剩余月数折年保留四位小数，但本模块不从原始月数推定核定年限或精度规则。计算以固定正分母保留不足一分的中间值，将见分进角建模为把精确合计向上取到整角。通知没有另外给出先将合计处理到整分的步骤，本模型不假定该步骤，也不声称验证了经办系统的中间精度。关键事实未核定、日期不合法或工资为零时返回待核。已知不适用区别于待核，已核定的年限或“虚账实记”为零也区别于缺失。

市人社局同期政策问答核对了申领年龄、最低缴费年限改依国家规定及新旧文件的切换日期。2026 年 9 月 11 日的计发问答重申两段计算、折年保留四位小数及见分进角，未另定过渡性养老金不足一分时的中间精度。[官方政策问答](https://rsj.sh.gov.cn/tzcjd_17352_17352/20260814/t0035_1443109.html) · [官方计发问答](https://rsj.sh.gov.cn/tyljjfbf_17557/20260911/t0035_1443673.html)

验收例固定 5 整年、适用月均工资 12,000 元、“虚账实记”总额 24,006 元，两段分别为每月 720 元和 200.05 元，合计 920.05 元，见分进角后为 **920.10 元/月**。Lean 核验两段精确性、整角与一分钱边界、适用日期两端、地域及缺失事实，不登记为缺陷。

## 职工个人账户养老金的计发月数

国发〔2005〕38号《国务院关于完善企业职工基本养老保险制度的决定》2005 年 12 月 3 日发布实施。模型只复算第六部分第二段的个人账户养老金月标准。正文取自中国政府网，附件中的 31 组数据逐项对照国务院原附表与中山市人社局转载的广东实施文件附表。骨架把无条号正文登记为一个节点，目标段落为正文的第 10 段。Lean 的查表数据由锁定的 Markdown 附表生成。 [中国政府网原文](https://www.gov.cn/zhengce/zhengceku/2008-03/28/content_7376.htm) · [国务院原附表](https://www.gov.cn/zhengce/zhengceku/2008-03/28/W020230524580341594488.jpg) · [中山市人社局转载](https://hrss.zs.gov.cn/zcfg/shbx/content/post_1192715.html) · [语料](../corpus/employee_pension_decision.md)

| 法条与核验范围 | Lean 接口与证明 |
|---|---|
| 附件《个人账户养老金计发月数表》。查到计发月数当且仅当整岁年龄在 40 至 70 周岁内，查到的除数恒为正。首末行分别为 233、56 个月。 | `scheduleMonths?`、`scheduleMonths_none_iff`、`scheduleMonths_pos`、`schedule_endpoints` |
| 第六部分第二段。月标准是已核定的储存额（整数分）除以查到的计发月数，保留精确有理数。零元与一分钱储存额均是数值事实，不等同于缺失。 | `monthlyStandard`、`monthlyStandard_of_schedule`、`monthlyStandard_zero_and_one_fen` |
| 缺少已核定的年龄或储存额、非整岁及超出范围时返回待核。不作截断、舍入、插值或外推。 | `monthlyStandard_none_iff` |

同为 139,000 元储存额，60 周岁对应 139 个月、1,000 元/月，62 周岁对应 125 个月、1,112 元/月。由 `same_balance_examples` 复核。适用该表与退休年龄由调用方先核实，2025 年 1 月 1 日起施行的渐进式延迟退休及其弹性安排不由本模型推算。不计算基础养老金、过渡性养老金或发放期限，也不将待核归为漏洞。 [渐进式延迟退休决定](../corpus/gradual_retirement_decision.md) · [计发月数不等于领取期限](https://www.cqspb.gov.cn/bm/qrlsbj_63800/bmzn_63827/sbfw_63828/202112/t20211201_10058898.html) · [Lean 模型](../CnLaw/Semantics/EmployeePensionPaymentMonths.lean)

## 哺乳期排班限制和多胞胎哺乳时间

《女职工劳动保护特别规定》（国务院令第 619 号）于 2012 年 4 月 28 日公布并施行。语料收录 16 条及附录，语义限第 9 条两款。[司法部国家行政法规库](https://xzfg.moj.gov.cn/front/law/detail?LawID=343) · [锁定语料](../corpus/women_workers_protection.md) · [Lean 模型](../CnLaw/Semantics/BreastfeedingProtection.lean)

| 条款 | 核验规则 | 定理 |
|---|---|---|
| 第 9 条第 1 款 | 女职工哺乳未满 1 周岁婴儿时，用人单位不得延长劳动时间，也不得安排夜班。 | `applied_duties`、`one_infant_under_one` |
| 第 9 条第 2 款 | 每天在劳动时间内安排 1 小时。同次生育多胞胎且所哺乳婴儿均未满周岁时，每多实际哺乳 1 名加 1 小时，不按出生人数直接给时。已确认没有多胞胎加时时，有未满周岁且仍在哺乳的婴儿即安排基础 1 小时。 | `one_infant_under_one`、`multiple_birth_hours`、`no_multiple_birth_base_hour` |
| 两款适用边界 | 单名婴儿恰满周岁即不再触发。身份、实际哺乳对象或年龄未核实，以及需核实的多胞胎事实，不能当作不适用。 | `one_infant_at_or_above_one`、`all_at_or_above_one`、`unknown_worker_needs_review`、`unknown_nursing_facts_need_review`、`unconfirmed_multiple_birth_needs_review`、`mixed_age_bands_need_review` |

`assess` 接收已经核实的用人单位及女职工身份，以及实际哺乳婴儿的完整且不重复的已满月龄清单。12 从第一个周岁生日算起，不用固定天数近似。空清单表示确认没有哺乳，缺失清单则待核。多名未满周岁婴儿的同次多胞胎生育事实未核实，或清单横跨周岁边界且不能排除多胞胎加时时，哺乳时间待核，但保留第 1 款的两项排班禁令。同次生育与年龄是外部核实事实。算例中哺乳两名 10 个月大的双胞胎为 2 小时、哺乳一名 10 个月大的婴儿为 1 小时，两例均禁止延长劳动时间和安排夜班。模型不认定个案排班是否合规，不涉及产假、生育津贴或其他条款的保护。
---

## 《民法典》所有权保留买卖取回权、75% 悬崖与再出卖清算（`CnLaw/Semantics/RetentionOfTitleSale.lean`）

语料依据：`corpus/civil_code_contracts.md`（第 641、642、643 条）与 `corpus/sale_contract_interp.md`（法释〔2020〕17号第 26 条，2021-01-01 生效）。本专题为现行规则正面实现核验（10 条公开定理，与 `SaleInspectionPeriod.lean`、定金模块及担保物权编模块分工互补），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 641 条：所有权保留约定与登记对抗——未经登记不得对抗善意第三人，登记状态 × 第三人善意 → 对抗效力 | `canOpposeThirdParty`, `canOpposeGoodFaithThirdParty` | `art641_opposition_truth_table_concrete`, `art641_unregistered_good_faith_requires_registration` |
| 第 642 条第 1 款：取回权三类事由（未按约定付款经催告后合理期限内仍未支付／未按约定完成特定条件／不当处分）+ 造成损害 + 另有约定排除；第 2 款：协商取回与参照担保物权实现程序分流 | `RetrievalInput`, `hasRetrievalRight`, `RetrievalChoice`, `retrievalChoice` | `art642_retrieval_right_iff`, `art642_retrieval_grounds_concrete`, `art642_effective_right_and_route_concrete` |
| 买卖合同解释第 26 条第 1 款：已支付总价款 75% 以上（含本数）取回不予支持——精确整数双向悬崖 | `retrievalBarredBy75Percent`, `effectiveRetrievalRight` | `interp26_75_percent_cliff_concrete`, `interp26_75_cliff_iff_quarter_ratio` |
| 第 643 条第 1 款：回赎期限内消除取回事由可请求回赎（第 201 条次日起算口径，期限未定回赎存续）；第 2 款：到期未回赎可再出卖、回赎成功阻断再出卖，清算返还剩余与不足清偿分支及金额守恒 | `RedemptionInput`, `redemptionPossible`, `mayResellToThirdParty`, `ResaleLiquidation`, `liquidateResale` | `art643_1_redemption_period_discipline`, `art643_2_redemption_blocks_resale`, `art643_2_liquidation_conserved` |

**建模边界：**催告效力与“合理期限”长短、合理回赎期限的具体约定或指定（以 `Option Nat` 参数承载）、再出卖“合理价格”认定、买卖合同解释第 26 条第 2 款第三人善意取得阻断取回的个案认定以及“参照适用担保物权的实现程序”的具体程序规则均属外部范围；金额以非负整数元计量，回赎期限按自然日序数整日近似。
---

## 《人身损害赔偿解释》残疾赔偿金、死亡赔偿金、丧葬费与被扶养人生活费（`CnLaw/Semantics/PersonalInjuryDamages.lean`）

语料依据：`corpus/personal_injury_interp.md`（第 12、14、15、16、17 条）。本专题为现行规则正面实现核验（10 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 12 条第 1 款：残疾赔偿金二十年分段、六十周岁以上每增一岁减一年、七十五周岁以上五年、未定残本项金额尚不发生 | `compensationYears`, `disabilityCompensation` | `interp12_15_17_years_age_cliffs_concrete`, `interp12_15_17_years_bounded_5_to_20`, `interp12_disability_compensation_both_branches`, `interp12_15_tiered_amounts_concrete` |
| 第 14 条：丧葬费 = 上一年度职工月平均工资 × 六个月总额 | `funeralExpenses` | `interp14_funeral_expenses_six_months_concrete` |
| 第 15 条：死亡赔偿金二十年分段与同构年龄递减、二十年上限 | `deathCompensation` | `interp12_15_tiered_amounts_concrete`, `interp15_death_compensation_capped_at_20_year_income` |
| 第 16 条、第 17 条第 1 款、第 2 款前句：被扶养人生活费计入残疾/死亡赔偿金、未成年人计算至十八周岁、成年被扶养人二十年同构分段与被扶养人范围要件 | `dependentSupportYears`, `dependentLifeSupportAmount` | `interp17_dependent_minor_years_to_eighteen`, `interp17_dependent_adult_qualified_years`, `interp17_dependent_adult_unqualified_none`, `interp17_dependent_amounts_concrete` |

**建模边界：**收入、消费支出与职工月平均工资依第 22 条属政府统计数据，作为显式参数输入；第 12 条第 2 款酌情调整、第 17 条第 2 款后两句扶养份额与年赔偿总额上限、第 18 条住所地或经常居住地标准选择、年龄评估时点事实认定及第 19-21 条继续给付与定期金由外部处理。
---

## 行政处罚当场决定与当场收缴（`CnLaw/Semantics/AdministrativeOnSiteFine.lean`）

[《中华人民共和国行政处罚法》](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html)（2021 年 1 月 22 日修订，依第八十六条自 2021 年 7 月 15 日施行）。`sources_live` 核对库内条文状态及第六十八条两项路径。限单项警告或罚款，金额按分计算。

- 第五十一条的 `mayDecide` 要求违法事实确凿、有法定依据。法律另有规定时转交外部判断。警告无罚款可收，零金额不作为罚款。公民上限为 200 元，法人或其他组织为 3000 元。
- 第五十三条、第六十七条至第六十九条的 `mayCollect` 区分资格与实际程序。没有决定就不能收缴。第六十八条要求实际依第五十一条当场决定，仅授权执法人员，条件为依法罚款不超过 100 元或不当场收缴事后难以执行。涉及特别规定的第五十一条路径返回 `none`，其他程序要件由外部核实。
- 第六十九条允许行政机关及其执法人员在依第五十一条或第五十七条作出罚款决定后当场收缴，须同时满足边远、水上、交通不便地区之一、当事人到指定银行或者通过电子支付系统缴款确有困难、当事人提出。第五十七条输入表示已有合法罚款决定，独立于第五十一条资格。两项困难均由外部认定。
- 第七十条的 `mayRefuseForReceipt` 独立检查当场收缴时是否出具国务院财政部门或省、自治区、直辖市人民政府财政部门统一制发的专用票据。开票不能赋予收缴权限。模型不计算缴款期限或判断其他拒缴事由。

## 《行政处罚法》追责时效分档、一事不再罚款与从旧兼从轻（`CnLaw/Semantics/AdministrativePenaltyLimitation.lean`）

语料依据：`corpus/administrative_penalty_law`（第 29、36、37 条，2021 年修订）。本专题为现行规则正面实现核验（10 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 36 条第 1 款：二年/五年追责时效分档、五年档领域与后果双要件、"法律另有规定的除外"、期间末日双向断崖（第 730/731 与 1825/1826 日） | `limitationVerdict` | `art36_two_year_discovery_cliff_concrete`, `art36_five_year_tier_discovery_cliff_concrete`, `art36_two_year_in_time_iff`, `art36_out_of_scope_none` |
| 第 36 条第 2 款：连续或继续违法自行为终了之日起算、起算位移断崖、进行中发现的时效内定性 | `limitationVerdictContinuous` | `art36_continuous_start_shift_cliff_concrete`, `art36_continuous_in_time_iff` |
| 第 29 条：一事不再罚款、按罚款数额高者处罚、罚款次数守恒 | `SingleFine`, `highestFine` | `art29_higher_norm_single_fine_concrete`, `art29_single_fine_conservation` |
| 第 37 条：从旧兼从轻、新规定较轻或不认为是违法时适用新规定、规定未变动时适用行为时规定 | `ApplicableRule`, `newRuleLenient`, `applicableRule` | `art37_from_old_plus_lighter_new_concrete`, `art37_apply_new_iff` |

**建模边界：**期间按平年整日近似（二年 730 日、五年 1825 日）建模并在模块说明显式声明；次日起算口径与 `CivilTimeLimits.lean`、`DivorceCoolingOff.lean` 一致；"发现"、危害后果、规定是否已被修改或废止均为外部查明事实输入；两个以上法律规范的竞合、罚款以外处罚种类的轻重排序、立案与调查程序不在本模块建模范围。
---

## 广东单位食堂急性中毒何时视同工伤

[《广东省工伤保险条例》](https://rsj.gz.gov.cn/zcfg/flfg/content/post_9333933.html)第十条第一款第（三）项、第二款及第十一条，限[2019 年修改决定](https://www.szgm.gov.cn/szgm/132104/132207/132452/content/post_8481690.html)自 2019 年 7 月 1 日施行后的修正版适用案件。[Lean 模型](../CnLaw/Semantics/GuangdongAcutePoisoning.lean)以同一职工、同一事件的事实已核定为前提。因果关系、验证机关资格与排除事由均由外部认定，证据待查时不能填作否定。

- 职工因在用人单位食堂就餐造成急性中毒，因而住院抢救治疗，经县级卫生防疫部门验证，且无排除事由，视同工伤（`countyCanteen`）。县级以上均可。工作环境存在有毒有害物质造成急性中毒也是独立原因，两条路径共用救治和验证要求（`deemed_iff`）。按第二款前段享受有关待遇，第五项的一次性伤残补助金例外不适用于本项。具体给付条件和金额另核。
- 无排除事由时，仅门诊留观、未获验证、仅有县级以下验证或两种因果关系均不成立，均须另查第九条及第十条其他各项（`outpatientOnly`、`checkOtherRoutes_iff`）。
- 故意犯罪、醉酒、吸毒、自残、自杀或法律、行政法规规定的其他情形，任一成立即阻断原可成立的认定和视同路径（`statutoryBar_iff`）。模型不判定其他路径的基础要件，也不处理第十三、十四条的申请材料、调查和举证问题。

## 《工伤保险条例》突发疾病48小时视同工伤与上下班途中工伤认定（`CnLaw/Semantics/WorkInjuryFortyEightHours.lean`）

语料依据：`corpus/work_injury_admin_interp.md`（法释〔2014〕9号第一条、第六条）；《工伤保险条例》第十五条第一款第（一）项、第十四条第一款第（六）项、第十六条第一款第（一）项条文文本经聚法数据库现行有效版本核对（未收录于 `corpus/`）。本专题为现行规则正面实现核验（10 条公开定理，与 `ThirdPartyWorkInjury.lean` 分工互补），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第十五条第一款第（一）项：在工作时间和工作岗位突发疾病死亡或者在48小时之内经抢救无效死亡的视同工伤；48小时闭区间双向悬崖与抢救中未死亡分支 | `SuddenIllnessCase`, `withinFortyEightHours`, `deemedSuddenIllness` | `forty_eight_hour_boundary_anchors`, `deemed_within_window_iff`, `sudden_illness_undetermined_death_not_deemed` |
| 第十四条第一款第（六）项：上下班途中（法释〔2014〕9号第六条四种情形 × 合理时间/合理路线）× 交通事故 × 非本人主要责任，三要素缺一不可 | `CommutePattern`, `CommuteAccidentCase`, `commuteOnWay`, `recognizedCommuteAccident` | `commute_accident_all_branches_concrete`, `commute_pattern_all_four_admissible`, `recognized_commute_iff_three_elements` |
| 第十六条第一款第（一）项：故意犯罪的不得认定为工伤或者视同工伤（排除优先）；双轨结论唯一且互斥 | `WorkInjuryEvent`, `InjuryKind`, `InjuryConclusion`, `concludeWorkInjury` | `conclusion_paths_and_exclusion_anchors`, `intentional_crime_excludes_both_tracks`, `track_predicates_disjoint`, `conclude_mutually_exclusive` |

**建模边界：**48小时窗口以发病（送医）时点为第 0 分钟、按闭区间 [0, 2880] 分钟建模（时长算术，非自然历日期间，与 `CivilTimeLimits.lean`/`DivorceCoolingOff.lean` 的历日口径互不冲突）；合理时间、合理路线、非本人主要责任、交通事故、故意犯罪均以布尔参数承载为外部认定结果，其中非本人主要责任与故意犯罪依法释〔2014〕9号第一条应以有权机构出具的事故责任认定书、结论性意见和人民法院生效裁判等法律文书为依据；工伤保险待遇给付数额与项目、第十五条第（二）（三）项视同情形、第十六条第（二）（三）项排除情形均不在本模块建模。
---

## 《民法典》分期付款买卖五分之一解除悬崖与双选择权（`CnLaw/Semantics/InstallmentSaleTermination.lean`）

语料依据：`corpus/civil_code_contracts.md`（第 634 条两款）。本专题为现行规则正面实现核验（16 条公开定理，与同批 `RetentionOfTitleSale`（第 641–643 条取回权悬崖）及既有 `ContractTermination`（第 563–566 条解除一般规则）分工互补、条文不重叠），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 634 条第 1 款：五分之一硬悬崖（精确整数交叉乘法）、催告与合理期限届满（第 201 条第 1 款次日起算、届满日含当日）三重要件判定及 `none` 兜底 | `sellerDualRightEstablished`, `electSellerRemedy` | `art634_one_fifth_cliff_boundary_concrete`, `art634_grace_period_boundary_concrete`, `art634_below_one_fifth_no_remedy`, `art634_grace_period_none_blocks_remedy`, `art634_prerequisites_exhaustive`, `art634_established_election_stands`, `art634_elect_seller_remedy_iff`, `art634_cliff_monotone`, `art634_remedy_available_on_grace_end_day` |
| 第 634 条第 1 款：请求支付全部价款（加速到期）请求权数额守恒与双分支后果互斥 | `fullPaymentClaim`, `accelerationConsequence`, `exerciseDualRemedy` | `art634_full_payment_claim_concrete`, `art634_full_payment_claim_conserved`, `art634_acceleration_and_termination_consequences_concrete`, `art634_acceleration_keeps_contract_alive`, `art634_dual_remedy_mutually_exclusive` |
| 第 634 条第 2 款：解除后果中使用费请求以出卖人主张为前提、请求额依主张确定 | `terminationConsequence` | `art634_termination_without_use_fee_claim`, `art634_use_fee_claim_passthrough` |

**建模边界：**合理期限为显式参数（长短裁量属外部事实认定）；分期付款的认定（买卖合同解释第 27 条：至少分三次支付）、使用费数额的确定（同解释第 28 条第 2 款参照租金标准）及解除后第 566 条恢复原状、损害赔偿清算均属外部范围，不在本模块建模；期间按平年整日偏移近似，不替代个案的闰年或自然年日历核算。
---

## 《民法典》合同编提存制度（`CnLaw/Semantics/PerformanceDeposit.lean`）

语料依据：`corpus/civil_code_contracts.md`（第 570–574 条）。本专题为现行规则正面实现核验（20 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 570 条第 1 款：情形（一）至（四）法定情形与难以履行债务门槛下的提存许可 | `DepositGrounds`, `mayDeposit` | `art570_five_scenarios_all_branches_concrete`, `art570_may_deposit_iff_ground_and_difficulty` |
| 第 570 条第 2 款：不适于提存或费用过高时拍卖、变卖并提存所得价款，未提存价款 `none` 兜底 | `AuctionSaleDeposit`, `proceedsDeposited` | `art570_proceeds_deposit_branches_concrete`, `art570_proceeds_follows_auction_ground_iff` |
| 第 571 条：交付提存部门时提存成立，提存范围内视为交付自成立时点生效 | `DeliveryToOffice`, `depositEstablishedDay`, `deemedDeliveryEffective` | `art571_establishment_switch_concrete`, `art571_deemed_delivery_iff_after_establishment` |
| 第 572 条：及时通知义务、无法通知公告分支（建模扩展）与怠于通知判定 | `NoticeDuty`, `noticeDutyFulfilled`, `noticeNeglect` | `art572_notice_duty_all_branches_concrete`, `art572_notice_duty_iff` |
| 第 573 条：毁损灭失风险、孳息、提存费用在提存成立后转由债权人承担 | `Bearer`, `riskBearerAt`, `fruitsCreditorSide`, `feesCreditorSide` | `art573_risk_switch_concrete`, `art573_risk_bearer_flips_exactly_at_establishment`, `art573_risk_bearer_switch_at_delivery_day`, `art573_fruits_fees_risk_burden_switch_iff` |
| 第 574 条第 1 款：随时领取原则与到期债务未履行未担保时的拒绝领取义务 | `CreditorClaimInput`, `depositOfficeMustRefuse`, `creditorMayClaim`, `creditorMayWithdraw` | `art574_refusal_rule_iff`, `art574_refusal_cliff_concrete`, `art574_withdraw_window_refusal_concrete` |
| 第 574 条第 2 款：领取权五年悬崖（1826/1827 日）、提存物扣除费用后归国家所有与债务人取回权 | `claimRightAlive`, `depositGoesToState`, `DebtorRetrievalInput`, `debtorMayRetrieve` | `art574_five_year_cliff_concrete`, `art574_claim_window_iff`, `art574_state_ownership_iff`, `art574_debtor_retrieval_iff`, `art574_debtor_retrieval_concrete` |

**建模边界：**第 574 条第 2 款五年按 `1826` 日平年整日加一闰日近似建模（与 `CompanyForfeitureLifecycle.lean` 第 47 条口径一致，`CreditorRevocation.lean` 第 541 条的 `1825` 日近似系其自身条文独立口径），不替代具体个案的闰年与自然年日历核算；第 572 条无法通知时的公告分支其规范文本（提存公证规则等）未收录于 `corpus/`，如实声明为建模扩展；第 574 条第 1 款拒绝领取的债务人要求程序前提、怠于通知的损害赔偿数额、提存费用数额与扣缴、归国家所有后的移交程序及拍卖变卖的依法程序均属外部范围。
---

## 《民法典》法定抵销与约定抵销（`CnLaw/Semantics/StatutoryOffset.lean`）

语料依据：`corpus/civil_code_contracts.md`（第 568、569 条）。本专题为现行规则正面实现核验（13 条公开定理，与 `AssignedClaimSetoff.lean`、`InsolvencySetoff.lean` 分工互补），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 568 条第 1 款：互负债务 × 标的物种类品质相同 × 双方债务均届期（届期日均不晚于抵销通知到达日，任一未届期即不成立）× 不属于依债务性质、按照当事人约定或者依照法律规定不得抵销的债务 | `OffsetElements`, `bothDebtsDue`, `statutoryOffsetAvailable` | `art568_availability_cliffs_concrete`, `art568_availability_iff`, `art568_any_undue_debt_bars`, `art568_proviso_bars` |
| 第 568 条第 2 款：抵销通知自到达对方时生效；到达前双方债务独立存在；到达当日等额（较小者）同时消灭与金额守恒；抵销不得附条件或者附期限 | `DebtState`, `setoffEffect` | `art568_equal_extinction_concrete`, `art568_notice_before_arrival_no_effect`, `art568_conditional_notice_invalid`, `art568_notice_effect_at_arrival`, `art568_extinction_conserved`, `art568_surplus_unaffected` |
| 第 569 条：标的物种类品质不相同的，经协商一致也可以抵销，不受种类品质相同要件约束；未经协商一致不得抵销 | `consensualOffsetAvailable` | `art569_consensual_offset_iff`, `art569_no_consensus_no_offset`, `art569_different_kind_consensus_enables` |

**建模边界：**日期以绝对整日在同一时间轴上比较，期间的起算（第 200–201 条）与节假日顺延（第 203 条）属外部核定；抵销通知应采取的形式、通知效力争议的举证、超过诉讼时效债务或自然债务的抵销限制、约定抵销中协商一致的个案认定及法定与约定抵销竞合的选择属外部范围；`AssignedClaimSetoff.lean` 第 549 条转让场景中由外部核定的一般抵销要件由本模块第 568、569 条的核验补足。

## 全国 300 部现行法律语义扫雷的 10 项新发现

2026 年 12 月针对 300 部现行全国性法律（23,257 条，锁定 `lexifina/china-law@8cfb75cfc5`）开展双推理模型通读、逐字原文校验与跨模型盲审后，对首批全部通过反方盲审且均为双模型独立共识（`CONFIRMED_HIGH` + `dual_model_consensus`）的 10 项跨部门规范缺陷建立纯 Lean 4.36.0 模型与修法补丁证明（共 27 条公开定理，均纳入 `CnLaw/AxiomAudit.lean` 全量审计）。[Lean 模型](../CnLaw/Semantics/NationalSweepDiscoveries.lean) · [分部门核查清单](../reports/national_300_semantic_audit/README.md)

| 涉及法律与条款 | 问题类型与核验内容 | Lean 公开定理（`CnLaw.Semantics.NationalSweepDiscoveries.*`） |
|---|---|---|
| 《国家赔偿法》第 19 条第（三）项 × 2018《刑事诉讼法》 | 所引第 15、173(2)、273(2)、279 条在 2018 年刑诉法中全部顺移错位；改引第 16、177(2)、284(2)、290 条后 4/4 命中免责实体条文。 | `stateComp_art19_all_four_refs_shifted`、`stateComp_art19_ref15_hits_plea_leniency`、`stateComp_art19_patched_all_four_valid` |
| 《选举法》第 31 条第 2 款 | 换届间接选举应选 1 名代表时 `6n ≤ 5c ∧ 2c ≤ 3n` 无自然数解；对比 2 名唯一解与直接选举恒有解，并证明单名额补丁对任意 `n ≥ 1` 恒有解。 | `election_art31_indirect_one_seat_no_solution`、`election_art31_indirect_two_seats_unique_three`、`election_art31_direct_always_solvable`、`election_art31_indirect_patched_always_solvable` |
| 《耕地占用税法》（2018）第 7 条 × 第 8 条 | 第 8 条改变用途补税明文限定第 7 条第 1、2 款，漏列第 3 款农村住宅与第 4 款农村困难群体减免；扩至第 1–4 款后全覆盖。 | `farmlandTax_art8_omits_para3_and_para4`、`farmlandTax_art8_patched_covers_all_four_tiers` |
| 《保险法》（2015）第 159 条 | 违法所得 49,999 元上限 30 万元、50,000 元反降至 25 万元（`[5 万, 6 万)` 全区间倒挂）；25 万封顶与 6 万分界两套补丁全称单调。 | `insurance_art159_ceiling_inversion_witness`、`insurance_art159_inversion_band`、`insurance_art159_patchA_monotone`、`insurance_art159_patchB_monotone` |
| 《刑法》第 333 条第 2 款 × 第 234 条第 1 款 | 暴力强迫卖血未致伤下限 60 个月，字面转致故意伤害轻伤上限反为 36 个月（倒挂 24 个月）；明确采用“从一重处断”后轻伤与普通重伤下限均不低于 60 个月。 | `criminal_art333_minor_injury_ceiling_below_no_injury_floor`、`criminal_art333_patched_floor_monotone` |
| 《矿产资源法》（2024）第 64 条 | 无证采矿市场价值 99,999 元上限 100 万元、100,000 元反降至 50 万元（`[10 万, 20 万)` 全区间倒挂）；分界线调至 20 万元后全称单调。 | `mineral_art64_ceiling_inversion_witness`、`mineral_art64_inversion_band`、`mineral_art64_patched_monotone` |
| 《证券投资基金法》第 58 条 | 封闭式基金写“达到 80% 以上”（`≥`），开放式基金却写“超过最低募集份额总额”（`>`），恰达最低募集额本身反被字面排除；统一为 `≥` 后消除冲突。 | `fundLaw_art58_exact_minimum_excluded_by_strict_gt`、`fundLaw_art58_patched_includes_minimum` |
| 《证券法》第 103、124 条 × 2023《公司法》 | 两处仍静态援引《公司法》第 146 条（2023 年修订后已改为类别股表决），改引第 178 条后全部精确命中董监高任职禁令。 | `securities_art103_art124_company_ref_shifted`、`securities_art103_art124_patched_valid` |
| 《消费者权益保护法》第 56 条 | 在无其他特别法优先适用时，零违法所得上限 50 万元，有 1 元违法所得按 10 倍上限反仅 10 元（`(0, 5 万)` 全区间倒挂）；低额兜底扩至不足 5 万元后全称单调。 | `consumer_art56_one_yuan_inversion_witness`、`consumer_art56_inversion_band`、`consumer_art56_patched_monotone` |
| 《特种设备安全法》第 72 条 × 第 90、91 条 | 第 72 条明定四级事故，但第 90、91 条本法罚则档位均漏列特别重大事故（实务须援引《安全生产法》补救）；补齐第四档后四级严格递增。 | `specialEquip_art90_art91_omit_extraordinary`、`specialEquip_patched_all_four_levels_strictly_increasing` |
---

## 《民法典》债权转让通知效力与债务人抵销权（`CnLaw/Semantics/DebtAssignmentNotice.lean`）

语料依据：`corpus/civil_code_contracts.md`（第 546–549 条）。本专题为现行规则正面实现核验（19 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 546 条第 1 款：未通知对债务人不发生效力、清偿对象于通知到达日（含当日）切换、向原债权人清偿的有效区间 | `NoticePayment`, `paymentToAssignorDischarges`, `paymentToAssigneeDischarges` | `art546_payment_switch_concrete`, `art546_no_notice_payment_to_assignor_effective`, `art546_before_arrival_payment_to_assignor_effective`, `art546_on_or_after_arrival_must_pay_assignee` |
| 第 546 条第 2 款：通知不得撤销，经受让人同意的除外 | `revocationEffective` | `art546_notice_irrevocable_iff`, `art546_notice_irrevocable_concrete` |
| 第 547 条：从权利随主债权转移（专属性除外）、登记/占有不阻碍取得 | `AccessoryRight`, `accessoryAcquired` | `art547_accessory_acquired_iff`, `art547_registration_possession_non_blocking`, `art547_accessory_concrete` |
| 第 548 条：债务人对让与人的抗辩可以向受让人主张 | `DebtorDefense`, `canAssertDefenseAgainstAssignee` | `art548_defense_continuation_iff`, `art548_defense_concrete` |
| 第 549 条：债务人向受让人的抵销依据（先于/同时到期或同一合同）、到期比较悬崖、抵销金额守恒 | `SetoffWindow`, `canAssertSetoffAgainstAssignee`, `setoffExtinguishedAmount`, `remainingDebtorClaim`, `remainingAssignedDebt` | `art549_earlier_or_same_due_allows_setoff`, `art549_same_contract_allows_later_due_setoff`, `art549_later_due_without_same_contract_bars_setoff`, `art549_setoff_gate_iff`, `art549_setoff_concrete_threestate`, `art549_setoff_amount_conserved`, `art549_no_setoff_without_eligibility`, `art549_setoff_amount_concrete` |

**建模边界：**期间按自然整日序数近似（与 `CivilTimeLimits.lean`、`DivorceCoolingOff.lean` 口径一致），"通知到达日当日即发生清偿对象切换"为本模块口径；转让通知的形式与到达认定（第 137 条）、债权转让合同自身效力、部分/多重转让顺位、第 550 条履行费用负担及抵销权行使方式（第 568 条第 2 款）属外部核定。与同批 `StatutoryOffset.lean`（第 568–569 条一般抵销）分工：第 549 条为转让场景特别抵销权，两模块条文不重叠；与既有 `AssignedClaimSetoff.lean`（第 549 条证据待核式依据判断）接口不同、结论一致、互为补充；`MortgagePriority.lean`/`SuretyshipContract.lean` 中"债权转让"为负面范围声明。

---

## 《民法典》时间效力司法解释深度形式化（`CnLaw/Semantics/CivilCodeTimeEffect.lean`）

语料依据：`corpus/civil_code_time_effect.md`（最高人民法院法释〔2020〕15号，第 1–5、8、14–15、20、23、25、27–28 条，2021-01-01 施行）。本专题为 M3.5 司法解释深度可执行建模（22 条全称与边界公开定理），显式刻画终审再审不溯及红线、一般时际路由及第 23 条双施行前遗嘱跨施行日死亡的解释边界（`interpretiveGap`），不新增 `SEMANTIC_FAULTS`。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 28 条联动第 5 条：`2021-01-01` 施行，适用于未审结一审/二审及施行后终审再审，排除施行前已终审再审 | `CaseStage`, `appliesArt28` | `art28_before_commencement_false`, `art28_applies_on_or_after_iff` |
| 第 1–5 条：施行前终审再审一律适用旧法红线、施行后恒适用民法典、施行前特别溯及但书、跨越施行日持续事实、第 2 条“三更有利”有利溯及、第 3 条空白填补可溯及（`mayApplyCivilCode`）与三项除外红线、第 4 条原则性旧法 + 民法典具体说理 | `GeneralCase`, `FactTiming`, `OldLawState`, `GoverningRegime`, `resolveGeneral` | `art5_final_judgment_retrial_always_old`, `art1_para1_after_always_code`, `art1_para2_special_override_code`, `art1_para3_spanning_iff`, `art2_beneficial_retroactivity_iff`, `art3_gap_filling_iff`, `art4_principle_only_reasoning` |
| 第 8 条：施行前成立但旧法无效、民法典有效的合同救济有效（受第 5 条终审红线约束） | `resolveArt8ContractValidity` | `art8_rescues_pre2021_contract_iff` |
| 第 14 条：被继承人施行前死亡、**遗产无人继承又无人受遗赠**且遗产未在施行前处理完毕时，侄甥代位继承溯及适用民法典第 1128 条第 2、3 款 | `resolveArt14NieceNephewSubrogation` | `art14_subrogation_retroactive_iff` |
| 第 15 条：施行前打印遗嘱在遗产未于施行前处理完毕时溯及适用民法典第 1136 条 | `resolveArt15PrintedWill` | `art15_printed_will_retroactive_iff` |
| 第 20 条：跨施行日履行合同按引发争议的履行行为时段在 `2021-01-01` 切分（施行后适用民法典第三编第四章和第五章） | `Art20Regime`, `resolveArt20SpanningContract` | `art20_applies_civil_code_iff`, `art20_boundary_anchors` |
| 第 23 条：针对施行前公证遗嘱与后立非公证新遗嘱抵触场景，校验时间顺序有效性、施行前死亡适用旧法、跨法新遗嘱适用民法典第 1142 条第 3 款，并将两份遗嘱均立于施行前（含同日）而死亡于施行后显式标注为 `bothPre2021DeathPost2021Gap` | `Art23WillOutcome`, `resolveArt23NotarizedWill` | `art23_invalid_chronology_iff`, `art23_cross_era_new_will_uses_civil_code`, `art23_pre2021_death_uses_old_law`, `art23_both_pre2021_death_post2021_gap_iff` |
| 第 25 条：显式校验全部四项前提（施行前合同、旧法无规定、当事人无约定、对方未催告）与第 5 条，施行前知悉自 `2021-01-01` 起算一年，施行后知悉适用民法典第 564 条第 2 款（一年或催告后合理期限） | `Art25Case`, `Art25TerminationWindow`, `resolveArt25TerminationWindow` | `art25_one_year_from_commencement_iff`, `art25_post_commencement_uses_art564_iff` |
| 第 27 条：显式校验施行前成立保证合同且主债务在施行前届满，支持未届满的旧法过渡保证期间（约定不明 24 个月 / 无约定 6 个月，区别于民法典第 692 条第 2 款统一 6 个月新规） | `SuretyClauseKind`, `Art27Case`, `art27SupportedTransitionalMonths` | `art27_ambiguous_supported_iff`, `art27_omitted_supported_iff` |

**建模边界：**第 2 条“三更有利”与第 3 条三项除外情形属开放价值判断，由外部布尔前提输入；第 27 条以主债务届满至施行日已满整月数（向下取整）刻画“不满二年/不满六个月”；第 6–7、9–13、16–19、21–22、24、26 条其余具体溯及与衔接条款待后续按专题补充。

---

## 最高法涉彩礼纠纷司法解释深度形式化（`CnLaw/Semantics/BridePriceRules.lean`）

语料依据：`corpus/bride_price_rules.md`（最高人民法院法释〔2024〕1号，第 1–7 条，2024-02-01 施行）联动 `corpus/civil_code_family_interp1.md`（最高人民法院法释〔2020〕22号，第 5 条）。本专题为 M3.5 司法解释深度可执行建模（12 条全称与边界公开定理），无新增 `SEMANTIC_FAULTS`。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 2 条：以彩礼为名借婚姻索取财物无论是否登记结婚、共同生活、离婚或生活困难均应予支持返还 | `TransferNature`, `ReturnCase`, `decideReturn` | `art2_extortion_always_returns` |
| 第 3 条第 2 款：节日纪念日小额礼金、日常感情消费支出、其他价值不大财物不属于彩礼 | `qualifiesAsBridePrice` | `art3_exclusions_not_bride_price` |
| 第 4 条：婚约财产纠纷可列实际给付父母为共同原告、实际接收父母为共同被告；离婚纠纷严格限定夫妻双方 | `SuitKind`, `parentsCanBeCoParties` | `art4_divorce_bars_parent_co_parties`, `art4_engagement_allows_actual_parents_iff` |
| 第 5 条联动婚姻家庭编解释（一）第 5 条：已登记未离婚不得直接判令返还常规彩礼；未登记未共同生活或已登记离婚且确未共同生活/导致生活困难的予以支持返还；已登记共同生活离婚且未致生活困难时，须同时满足“共同生活时间较短 ∧ 彩礼数额过高”方进入“是否返还以及返还的具体比例”裁量通道，单要件不足 | `ReturnDisposition`, `decideReturn` | `art5_married_without_divorce_requires_divorce`, `family_interp1_art5_unmarried_no_cohab_supported`, `family_interp1_art5_divorced_grounds_supported`, `art5_married_cohabited_exception_iff`, `art5_single_prong_insufficient` |
| 第 6 条：未办理结婚登记但已共同生活的，统一进入综合考量“是否返还以及返还的具体比例”通道 | `decideReturn` | `art6_unmarried_cohabited_discretionary` |
| 第 7 条：`2024-02-01` 施行，适用于施行后未审结一审/二审及施行后终审再审，排除施行前已终审再审 | `ProceduralStage`, `appliesArt7` | `art7_before_effective_false`, `art7_on_or_after_effective_iff` |

**建模边界：**“生活困难”“共同生活时间较短”“彩礼数额过高”以及“是否返还与具体返还比例”均属司法综合裁量要素，由布尔前提输入与 `discretionaryWhetherAndProportion` 通道承接；`returnSupported` 忠实对应条文“人民法院应当予以支持”，不夸大为无条件全额 100% 返还。

---

## 最高法指导性案例第 18 号、第 183 号与司法解释边界回放（`scripts/judgments/guiding_cases_labor_and_time_effect.lean`）

本脚本将 M3.5 判例回放扩展至最高人民法院公开发布的指导性案例与上述两件最高法司法解释深度模型（已接入 `scripts/verify.py` 全量回归）：
- **指导性案例 18 号**（中兴通讯（杭州）诉王鹏，`(2011)杭滨民初字第885号`）：官方裁判要点明确 C 类（含 C1、C2）合计占 10% 的末位等次不等同于不能胜任工作；在显式反推假设下（折算工龄 6 年、已付补偿恰为 `1N`、反推月均工资 `6,099.38` 元低于三倍社平上限，并诚实注明公开文本仅载明基本工资 `3,840` 元而未拆列销售提成），校验 `2N` 守恒及扣除 `1N` 后的差额与生效判决余额 `36,596.28` 元一致；
- **指导性案例 183 号**（房玥诉大都会人寿，`(2018)沪02民终11292号`，`2019-03-04` 终审）：官方裁判要点针对非因劳动者过失/主动辞职解除时的年终奖给付；同时复验裁判结果中 5 个月未续签书面劳动合同二倍工资差额 `192,500` 元（注明本案系期满未续签而 `LaborContract.doubleWagePenaltyMonths` 按入职首月宽限建模，二者月数 `5` 一致），并对改判税前年终奖 `138,600` 元在 `2019-03-04` 判决后适用财税〔2018〕164号单独计税模型作补充税后复算（净额 `124,950` 元）与相邻 `144,000 → 144,001` 元税负断崖对照（注明税后净额系延伸模型分析，非判决主文数额）；
- **最高法司法解释边界回放**：同步回归验证 `CivilCodeTimeEffect`（第 5、23、25、27 条）与 `BridePriceRules`（第 4、5 条及婚姻家庭编解释（一）第 5 条）可执行判定结果。
---

## 《民法典》第三人欺诈可撤销要件（`CnLaw/Semantics/ThirdPartyFraudVoidable.lean`）

语料依据：`corpus/civil_code_general.md`（第 149 条，第 553 行）。本专题为现行规则正面实现核验（14 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 149 条：第三人实施欺诈行为、使一方在违背真实意思的情况下实施、民事法律行为已实施、对方知道或者应当知道该欺诈行为四要件齐备 | `FraudElements`, `fraudElementsComplete`, `counterpartyBadFaith`, `revocable` | `art149_revocation_cliffs_concrete`, `art149_revocable_iff`, `art149_third_party_fraud_required`, `art149_against_true_intent_required` |
| 第 149 条但书：“对方知道或者应当知道”择一充分与相对人善意悬崖 | `counterpartyBadFaith`, `counterpartyGoodFaith`, `revocable` | `art149_good_faith_bars`, `art149_counterparty_bad_faith_iff`, `art149_knew_suffices`, `art149_ought_to_know_suffices` |
| 善意与非善意互补守恒、要件齐备下的非善意等价 | `counterpartyGoodFaith`, `counterpartyBadFaith`, `revocable` | `art149_good_faith_iff_not_bad_faith`, `art149_faith_exhaustive`, `art149_given_elements_revocable_iff_bad_faith` |
| 第 149 条后段：撤销请求的现实可提性（请求日 `Option Nat`，`none` 分支显式） | `RevocationRequest`, `revocationRequestAvailable` | `art149_request_day_none_unavailable`, `art149_request_available_iff`, `art149_request_cliffs_concrete` |

**建模边界：**本模块只核验撤销权的成立要件，不建模第 152 条除斥期间（一年、九十日、五年最长期间）与第 188/192/195/199 条时效——该部分由 `CnLaw/Semantics/CivilTimeLimits.lean` 以 `Calendar` 参数化建模，本模块与之互补；不建模第 148 条一方欺诈、第 150 条胁迫（同批 `duress-revocable-window` 专题，不同条、不同起算点）、第 151 条显失公平的构成要件；“应当知道”的个案认定标准、欺诈事实的举证责任分配、撤销声明的具体方式以及人民法院或者仲裁机构的程序规则均属外部范围，由审理者认定。
---

## 《民法典》意思表示生效时点（`CnLaw/Semantics/ContractFormationTiming.lean`）

语料依据：`corpus/civil_code_general.md`（第 137 条，第 511、513 行；第 137 条位于总则编，合同编第 474、484 条明文援引之）。本专题为现行规则正面实现核验（16 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 137 条第 1 款：以对话方式作出的意思表示，相对人知道其内容时生效 | `ExpressionForm.conversational`, `DeclarationFacts.knowsContentDay`, `conversationalEffectiveDay`, `effectiveDay`, `effectiveOn` | `art137_conversational_knowledge_cliff_concrete`, `art137_conversational_effective_iff` |
| 第 137 条第 2 款第 1 句：以非对话方式作出的意思表示，到达相对人时生效 | `ExpressionForm.nonConversationalPaper`, `DeclarationFacts.arrivalDay` | `art137_nonconversational_arrival_cliff_concrete`, `art137_nonconversational_effective_iff` |
| 第 137 条第 2 款第 2 句前段：相对人指定特定系统接收数据电文的，进入该特定系统时生效 | `ExpressionForm.dataMessageDesignated`, `DeclarationFacts.designatedEntryDay` | `art137_designated_entry_cliff_concrete`, `art137_designated_effective_iff` |
| 第 137 条第 2 款第 2 句后段：未指定特定系统的，相对人知道或者应当知道该数据电文进入其系统时生效（进入不是生效扳机） | `ExpressionForm.dataMessageUndesignated`, `DeclarationFacts.undesignatedEnterDay`, `DeclarationFacts.knowsOrShouldKnowEntryDay` | `art137_undesignated_knowledge_cliff_concrete`, `art137_undesignated_effective_iff`, `art137_undesignated_effective_day_is_knowledge_not_entry` |
| 第 137 条第 2 款第 3 句：当事人对数据电文意思表示生效时间另有约定的，按照其约定（仅约束数据电文形式） | `DeclarationFacts.agreedEffectiveDay` | `art137_agreement_override_cliff_concrete`, `art137_agreement_only_binds_data_message` |
| 第 137 条整体：四种形式规则互斥、同一表示不产生两个生效时点、生效时点锚定事实日、`none` 永不生效 | `effectiveDay`, `effectiveOn` | `art137_rule_isolation_concrete`, `art137_missing_fact_never_effective`, `art137_no_dual_effective_point`, `art137_effective_day_among_fact_days`, `art137_effective_on_iff` |

**建模边界：**知道或者应当知道的个案认定、到达的具体认定标准（信箱投入、代收、领取等）、同一日内时分秒粒度的时点先后均属事实认定，由审理者核定，本模块以整日粒度近似并显式声明；第 138 条无相对人意思表示（表示完成时生效）与第 139 条公告方式（公告发布时生效）属相邻条文，不在本模块建模；第 141 条撤回时序由同批 offer-withdrawal-priority 专题核验；第 490–492 条合同成立方式与时点属备选池 formation-modes 专题；本模块只判定生效事件时点、不计算期间，知道之日作为第 152 条等期间起算事实与 `CivilTimeLimits.lean` 衔接；第 137 条位于总则编，语料为 `corpus/civil_code_general.md`，`DebtAssignmentNotice.lean` 头部列为未建模范围的转让通知到达时点认定由本模块补洞。
---

## 《民法典》要约撤回时序与撤回优先顺序（`CnLaw/Semantics/OfferWithdrawalPriority.lean`）

语料依据：`corpus/civil_code_general.md`（第 141 条，行为人可以撤回意思表示；撤回通知应当在意思表示到达相对人前或者与意思表示同时到达相对人）与 `corpus/civil_code_contracts.md`（第 475 条，要约可以撤回，要约的撤回适用本法第一百四十一条的规定）。本专题为现行规则正面实现核验（16 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 141 条：撤回通知到达日不晚于意思表示到达日的，撤回有效；时点悬崖两侧算例（第 100 日到达 × 第 99/100/101 日撤回） | `withdrawalSucceedsOn`, `offerSurvivesWithdrawalOn` | `art141_withdrawal_cliff_concrete`, `art141_succeeds_iff_not_after`, `art141_survives_iff_strictly_after` |
| 第 141 条：撤回有效与要约存活互斥穷尽（守恒），且不得同时成立 | `withdrawalSucceedsOn`, `offerSurvivesWithdrawalOn` | `art141_priority_partition`, `art141_mutual_exclusion` |
| 第 141 条：先于到达（`W < D`）、同时到达（`W = D`）、后于到达（`D < W`）三态规则 | `withdrawalSucceedsOn`, `offerSurvivesWithdrawalOn` | `art141_before_arrival_succeeds`, `art141_simultaneous_arrival_succeeds`, `art141_after_arrival_bars_withdrawal` |
| 第 141 条：到达日缺失（`none`）不作认定、已知时返回 `some` 判定；先于/同时/后于/不能认定四态分类 | `WithdrawalTiming`, `bothArrivalsKnown`, `withdrawalEffective`, `offerWithdrawn`, `offerNotWithdrawn`, `classifyWithdrawal` | `art141_option_branches_concrete`, `art141_option_known_some_iff`, `art141_option_unknown_none`, `art141_class_decide_concrete`, `art141_class_before_iff`, `art141_class_simultaneous_iff`, `art141_class_after_iff` |
| 一致性/不变量：到达日整体平移同一日数不改变撤回效力与要约存活结论 | `withdrawalSucceedsOn`, `offerSurvivesWithdrawalOn` | `art141_translation_invariant` |

**建模边界：**本模块仅比较既定的到达日，不计算期间（期间起算第 200–201 条与节假日顺延第 203 条属外部核定，口径与 `CivilTimeLimits.lean` 一致）；不建模第 137 条意思表示生效时点本身（同批 `ContractFormationTiming` 模块核验对话/非对话/数据电文的到达与生效规则，本模块仅以其到达日为输入，两者互补不重叠）；不建模第 477 条要约撤销与撤回的区分及撤销规则；不建模撤回通知的形式、到达的举证与事实认定、数据电文进入指定系统的时点核算，以及撤回后当事人之间的返还与损害赔偿（衔接 `ContractTermination.lean` 第 563–566 条合同权利义务终止的一般规则，本模块不重复建模）。
---

## 《民法典》通谋虚伪表示与隐藏行为效力（`CnLaw/Semantics/ShamContractHiddenAct.lean`）

语料依据：`corpus/civil_code_general.md`（第 143、146、153 条；第 146 条实际载于总则编语料，专题菜单标注的 `corpus/civil_code_contracts.md` 未收录该条）、`corpus/civil_code_contracts.md`（第 502 条）、`corpus/civil_code_contract_general_interp.md`（合同编通则解释第 14 条）。本专题为现行规则正面实现核验（22 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 146 条第 1 款：行为人与相对人以虚假的意思表示实施的民事法律行为无效 | `ShamTransaction`, `surfaceActValid` | `art146_surface_void_iff_false_declaration`, `art146_surface_void_concrete` |
| 第 146 条第 2 款：隐藏行为效力依照有关法律规定处理（第 143 条有效要件、第 153 条无效情形、第 502 条批准生效） | `hiddenActValid`, `mandatoryClauseOk`, `approvalClauseOk` | `art146_hidden_act_valid_iff`, `art146_capacity_required`, `art146_true_intent_required`, `art146_hidden_branches_concrete` |
| 第 153 条第 1 款：违反强制性规定无效，但书（该规定不导致无效）除外；第 2 款：违背公序良俗无效 | `mandatoryClauseOk` | `art146_mandatory_proviso_iff`, `art146_mandatory_proviso_concrete`, `art146_public_order_void` |
| 第 502 条：应当办理批准等手续的，未办理批准等手续影响合同生效 | `approvalClauseOk`（`approvalDay : Option Nat`） | `art146_approval_none_not_effective`, `art146_approval_some_effective`, `art146_approval_cliff_concrete` |
| 隐藏价款价额关系（`none` 分支不静默归零） | `hiddenPriceDivergence`（`hiddenPrice : Option Nat`） | `art146_hidden_price_divergence_iff`, `art146_hidden_price_none_branch`, `art146_hidden_price_divergence_concrete` |
| 第 146 条第 1、2 款双分支结构化判定 | `ShamValidityBranch`, `shamValidityBranch` | `art146_branch_iff`, `art146_branch_concrete` |
| 单一评价守恒（同一事实不被双重评价） | `LegalAct`, `effectiveAct`, `effectiveActCount` | `art146_single_evaluation_invariant`, `art146_effective_act_iff`, `art146_hidden_independent_of_surface` |
| 合同编通则解释第 14 条：规避强制性规定/批准手续的隐藏行为效力认定 | `hiddenActValid`, `mandatoryClauseOk`, `approvalClauseOk` | `art146_evasion_mandatory_branch`, `art146_evasion_approval_branch` |

**建模边界：**金额以分（fen）计量；日期以日序号自然数表示，本模块仅以批准日作时点标记，不计算期间，期间起算（第 201 条）与末日顺延（第 203 条）属外部核定，口径与 `CivilTimeLimits.lean` 一致。通谋虚伪的认定、隐藏行为与表面行为的同一性识别、隐藏行为真实内容的事实查明、规避目的的动机认定均属事实认定与裁量范围，不在本模块建模。本模块不建模合同解除规则（第 563–566 条，`ContractTermination.lean`）、意思表示生效时点（第 137 条，`contract-formation-timing`）、附条件法律行为的条件拟制（第 159 条，`conditions-fabricated`）以及欺诈、胁迫、重大误解、显失公平等可撤销事由（第 147–151 条）；`CompanyLaw.lean`、`CompanyTransactions.lean` 的 `art146_*` 系《公司法》第 146 条，不同法不同条。
---

## 《民法典》胁迫撤销权除斥期间起算点与一年窗口（`CnLaw/Semantics/DuressRevocableWindow.lean`）

语料依据：`corpus/civil_code_general.md`（第 150 条、第 152 条第 1 款第（二）项、第 201 条）。本专题为现行规则正面实现核验（15 条公开定理，与 `CivilTimeLimits.lean` 互补、与同批 `third-party-fraud-voidable`（第 149 条）不重叠），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 150 条：“一方或者第三人”胁迫行为人 × 违背真实意思 → 受胁迫方撤销权 | `DuressGround`, `hasDuressGround` | `art150_duress_ground_cliffs_concrete`, `art150_duress_ground_iff`, `art150_third_party_ground_iff` |
| 第 152 条第 1 款第（二）项：一年除斥期间自胁迫行为终止之日起算，届满日仅由终止日决定 | `RevocationWindow`, `revocationDeadline`, `revocationDeadlineAt` | `art150_one_year_cliff_concrete`, `art150_deadline_determined_by_termination`, `art150_correct_anchor_not_earlier` |
| 起算点悬崖：行为日/知道日起算 vs 终止日起算（第 420 日、第 465 日算例） | `revocationDeadline`, `evaluateRevocation` | `art150_act_anchor_wrong_concrete`, `art150_knowledge_anchor_wrong_concrete` |
| 撤销权状态三态划分、两两互斥、存续/消灭互补与状态一致性 | `RevocationStatus`, `evaluateRevocation`, `revocationAlive`, `revocationExtinguished` | `art150_status_trichotomy`, `art150_status_mutex`, `art150_alive_extinguished_conserved`, `art150_status_consistency` |
| 期间长度守恒（届满日 − 终止日 ≡ 365 日） | `oneYearDays`, `revocationDeadline` | `art150_window_length_conserved` |
| `Option Nat` 终止日兜底：胁迫未终止时期间未起算、撤销权恒存续不消灭 | `RevocationWindow.coercionEndDay`, `evaluateRevocation`, `revocationAlive`, `revocationExtinguished` | `art150_unterminated_alive_iff`, `art150_unterminated_not_extinguished` |

**建模边界：**本模块仅建模第 150 条的起算点“自胁迫行为终止之日”与第 152 条第 1 款第（二）项的一年期间长度口径；一年按 `365` 日平年整日近似（依第 201 条第 1 款次日起算、闭区间），第 200–204 条末日规则已被 `CivilTimeLimits.lean` 参数化为 `Calendar` 输入，本模块不重复建模，两者互补。不建模撤销裁决的实体审查（胁迫认定、举证、管辖与仲裁机构选择）、撤销效力（第 155 条）、五年绝对除斥上限（第 152 条第 2 句，由 `CivilTimeLimits.lean` 建模）、第 152 条第 1 款第（一）（三）项事由以及第 148 条欺诈与第 149 条第三人欺诈（由同批 `third-party-fraud-voidable` 建模）。
---

## 《民法典》附条件法律行为双向拟制（`CnLaw/Semantics/ConditionsFabricated.lean`）

语料依据：`corpus/civil_code_general.md`（第 158、159 条；第 159 条位于总则编，专题菜单标注的 `corpus/civil_code_contracts.md` 实未收录本条）。本专题为现行规则正面实现核验（24 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 159 条：为自己利益不正当阻止条件成就（条件未成就）→ 视为条件已经成就；不正当促成条件成就（条件已成就）→ 视为条件不成就；四象限行为矩阵 | `Conduct`, `PartyConduct`, `distortionCore`, `distortion`, `deemedFulfilled` | `art159_four_quadrants_concrete`, `art159_improper_prevention_deems_achieved`, `art159_improper_promotion_deems_unachieved` |
| 第 159 条：拟制适用三要件（为自己利益 × 不正当 × 行为与真实成就状态相衔接）的充要刻画 | `distortionCore`, `distortion` | `art159_distortion_core_iff`, `art159_distortion_iff` |
| 第 159 条：拟制结果与真实成就状态必然相反（守恒/不变量） | `deemedFulfilled`, `distortion` | `art159_deemed_opposite_iff`, `art159_distortion_flips_actual`, `art159_no_distortion_preserves_actual`, `art159_deemed_iff` |
| 第 159 条：正当行为、非为自己利益、未实施行为、阻止/促成未奏效均不拟制 | `distortion`, `deemedFulfilled` | `art159_proper_conduct_no_fiction`, `art159_not_for_own_benefit_no_fiction`, `art159_neither_conduct_no_fiction`, `art159_incoherent_prevention_no_fiction`, `art159_incoherent_promotion_no_fiction` |
| 第 159 条：视为成就日 `Option Nat` 与视为成就状态一致；不正当阻止以拟制适用日填充；视为不成就/未成就返回 `none` | `deemedFulfillmentDay`, `actualFulfilled` | `art159_deemed_day_some_iff_deemed`, `art159_unachieved_day_none`, `art159_actual_unfulfilled_iff_day_none`, `art159_improper_prevention_day`, `art159_promotion_deemed_day_none` |
| 第 159 条衔接第 158 条分类：附生效条件视为成就即生效、附解除条件视为成就即失效的效果切换 | `ConditionKind`, `actEffective` | `art159_efficacy_switch_concrete`, `art159_efficacy_iff` |
| 第 159 条：已实现利益数额的 `none` 分支不静默归零 | `realizedBenefitFen` | `art159_benefit_none_not_zero`, `art159_realized_benefit_some_iff`, `art159_benefit_preserved_when_effective` |

**建模边界：**本模块不建模第 137 条意思表示生效时点本身（同批 `ContractFormationTiming` 模块核验对话/非对话/数据电文的到达与生效，本模块仅以条件成就状态为输入，两者互补不重叠）；不建模第 146 条通谋虚伪表示与隐藏行为（同批 `ShamContractHiddenAct` 模块核验，条件拟制与双行为效力结构不同制度）；不建模第 563–566 条合同解除规则（`ContractTermination.lean` 核验，本模块的“解除条件”仅指条件成就时法律行为失效，与合同解除权不同）；不建模第 158 条附条件/附期限分类及生效失效一般规则本身，仅衔接其效果方向；不建模“为自己的利益”与“不正当”的动机与裁量认定、条件成就与否的事实查明、拟制适用时点的具体核定，以及条件成就后当事人之间的返还与损害赔偿。日期以日序号表示，金额以分（fen）计量；本模块不计算期间，期间口径与 `CivilTimeLimits.lean` 一致。
---

## 《民法典》无权代理三段悬崖（`CnLaw/Semantics/UnauthorizedAgencyTriple.lean`）

语料依据：`corpus/civil_code_general.md`（第 171 条，第 629–635 行，全条四款逐字引用）。本专题为现行规则正面实现核验（21 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 171 条第 1 款：没有代理权、超越代理权、代理权终止后三种形态同一规则；未经追认对被代理人不发生效力 | `AuthorityDefect`, `unauthorizedAgency`, `effectiveAgainstPrincipal` | `art171_three_defects_all_unauthorized_concrete`, `art171_three_defects_same_outcome` |
| 第 171 条第 2 款：自收到通知之日起三十日内追认（第 129/130 日有效、第 131 日无效）；未作表示视为拒绝追认 | `lastRatificationDay`, `withinRatificationWindow`, `classifyRatification`, `silenceDeemedRefusalAt` | `art171_ratification_window_cliffs_concrete`, `art171_within_window_iff`, `art171_effective_iff_timely_ratification`, `art171_silence_deemed_refusal_cliffs_concrete`, `art171_explicit_refusal_never_effective`, `art171_late_ratification_is_refusal` |
| 第 171 条第 2 款后段：追认前善意相对人的撤销权与追认/撤销竞合（先到先得、三态互斥穷尽） | `timelyRatificationDay`, `validRevocationDay`, `resolveEffect`, `AgencyEffect` | `art171_revocation_before_ratification_wins_concrete`, `art171_ratification_before_revocation_wins_concrete`, `art171_no_revocation_means_effective_concrete`, `art171_ratification_revocation_mutually_exclusive`, `art171_effect_trichotomy`, `art171_bad_faith_no_revocation` |
| 第 171 条第 3 款：未被追认时善意相对人的履行/赔偿选择权及履行利益上限 | `recoverableDamages`, `goodFaithReliefAvailable` | `art171_damages_cap_concrete`, `art171_recoverable_damages_capped`, `art171_recoverable_none_when_expected_none`, `art171_recoverable_none_when_claimed_none`, `art171_bad_faith_bars_good_faith_relief` |
| 第 171 条第 4 款：相对人知道或应当知道时无权代理的过错分担（份额和恒等于 100%） | `actorFaultShare` | `art171_fault_shares_conserved`, `art171_fault_liability_iff` |

**建模边界：**本模块不建模相对人善意的事实认定、催告与撤销通知的形式及到达时点、三十日窗口的闰年与休假日日历调整、履行利益与赔偿额的事实核算及过错比例裁量。日期按绝对整日在同一时间轴上比较，三十日窗口以“收到日加 30 日为最后可追认日”建模，期间的起算（第 200–201 条）与节假日顺延（第 203 条）已被 `CivilTimeLimits.lean` 参数化为 `Calendar` 输入，由该模块另行核定，个案末日调整须另行核定。与同批 `self-dealing-agency`（第 168 条自我交易）分工互补；与 `ContractTermination.lean`（第 563–566 条合同解除）条文不重叠。
---

## 破产分配额提存后的再分配

[《中华人民共和国企业破产法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html)（2006 年 8 月 27 日通过，2007 年 6 月 1 日起施行）第 118、119 条。[Lean 模型](../CnLaw/Semantics/BankruptcyDeposit.lean)从管理人已提存的一笔货币分配额开始。排除第 117 条附生效条件或解除条件的债权。

| 分配时的分类 | 再分配条件 | 法律效果与执行主体 |
|---|---|---|
| 第 118 条，限已确定可领取而未领取 | 自最后分配公告之日起满二个月仍不领取 | 视为放弃受领分配的权利，管理人或者人民法院应分给其他债权人 |
| 第 119 条，诉讼或者仲裁未决 | 自破产程序终结之日起满二年仍不能受领分配 | 人民法院应分给其他债权人，本条未规定视为放弃 |

`collectible_iff` 和 `pending_iff` 包含恰好届满的时点。输入为外部核定的整月数（二年按 24 个月表示），不按固定天数折算。起点未发生记为 `none`。相应受领状态持续时，起点未发生或期限未满均继续提存（`hold_iff`）。固定受领事实，改变另一类起点不影响判断（`closure_irrelevant`、`notice_irrelevant`）。未决款已能受领但未领取，不触发第 119 条。状态变化后的给付或改类另核。

`process` 仅记录向其他债权人的转出。每笔固定类别，每次沿用上次余额（分）。`transfer_iff` 核对主体与正余额，`release_then_stop`、`single_transfer` 和 `conservation` 证明任意次处理至多全额转出一次，转出总额加余额等于初始金额。外部须核实事实、时间顺序及同笔身份，不模拟重新入账或其他债权人之间的分摊。

## 《民法典》自己代理与双方代理的同意/追认除外（`CnLaw/Semantics/SelfDealingAgency.lean`）

语料依据：`corpus/civil_code_general.md`（第 168 条，第 615–617 行，全条两款逐字引用）。**语料卷册更正（三处声明之三）**：第四批菜单标注 `civil_code_contracts`，但第 168 条属总则编代理节，实际收录于 `corpus/civil_code_general.md`，本模块按语料实际归属逐字引用。本专题为现行规则正面实现核验（17 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 168 条第 1 款：自己代理禁止；经被代理人同意或者追认的除外 | `AgencyShape.selfDealing`, `PrincipalApproval`, `approved`, `approvalsSufficient` | `art168_self_consent_exception_iff`, `art168_self_prohibited_without_approval` |
| 第 168 条第 2 款：双方代理禁止；经被代理的双方同意或者追认的除外 | `AgencyShape.dualAgency`, `counterpartyApproved`, `approvalsSufficient` | `art168_dual_both_required_iff`, `art168_dual_one_sided_ineffective` |
| 同意与追认等值；追认日 `Option Nat`（`none` 未追认 / `some d` 已追认） | `approved`, `effectOf`, `resolveEffect` | `art168_consent_ratification_equivalent`, `art168_consent_alone_sufficient`, `art168_ratification_alone_sufficient`, `art168_ratification_none_not_approval`, `art168_ratification_some_is_approval` |
| 效力与交易对价独立（500,000 分算例，含 `none` 缺省） | `SelfDealingCase.consideration`, `resolveEffect` | `art168_consideration_independent`, `art168_consideration_independence_concrete` |
| 效力二态穷尽、互斥与批准数守恒（自己 1 方 / 双方 2 方） | `TransactionEffect`, `requiredApprovals`, `presentApprovalCount`, `approvalCount`, `counterpartyApprovalCount` | `art168_effect_trichotomy`, `art168_effect_mutex`, `art168_effect_iff_approval_count_conserved` |
| 两维四象限悬崖锚与追认锚（同意/未同意 × 自己/双方；第 30 日追认） | `selfCase`, `dualCase`, `resolveEffect` | `art168_self_dealing_quadrant_cliffs_concrete`, `art168_dual_agency_quadrant_cliffs_concrete`, `art168_ratification_suffices_concrete` |

**建模边界：**本模块不建模被代理人同意或追认的意思表示形式与到达时点、双方代理中各方被代理人的认定、交易对价与合同履行的事实核算，以及经同意或追认后行为的撤销事由（第 147–151 条撤销权簇另行核验）。本条不涉期间计算，无起算与末日规则；期间的日历调整（第 200–204 条）由 `CivilTimeLimits.lean` 参数化为 `Calendar` 输入，与本模块无重叠。与同批 `unauthorized-agency-triple`（第 171 条无权代理）分工互补——本模块处理第 168 条禁止及例外，不处理无权代理；与既有 `ContractTermination.lean`（第 563–566 条合同解除权行使期限与解除后果）条文不重叠。
---

## 《民法典》减损义务的损失切割与合理费用负担（`CnLaw/Semantics/DamageMitigationSplit.lean`）

语料依据：`corpus/civil_code_contracts.md`（第 591 条，语料实际位置第 539 行）。本专题为现行规则正面实现核验（17 条公开定理），与既有 `ContractTermination`（第 563–566 条解除规则）及同批 `UnforeseeableDamagesCap`（第 584 条可预见性上限）分工互补、条文不重叠，不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 591 条第 1 款：未采取适当措施且致使损失扩大时不得就扩大部分请求赔偿的构成要件与损失切割 | `MitigationFacts`, `disallowedLossFen`, `compensableLossFen`, `totalLossFen` | `art591_loss_split_concrete`, `art591_disallowed_eq_expanded_iff`, `art591_disallowed_pos_iff`, `art591_no_causation_no_disallowance`, `art591_omission_without_causation_concrete`, `art591_zero_expansion_concrete` |
| 第 591 条第 1 款：采取适当措施不发生切割、切割额锁定与单调边界 | `compensableLossFen`, `disallowedLossFen` | `art591_mitigated_full_compensation`, `art591_mitigated_expansion_concrete`, `art591_mitigation_taken_increases_compensable`, `art591_cut_equals_expanded_when_omission`, `art591_disallowed_monotone`, `art591_compensable_le_total`, `art591_compensable_eq_total_iff_no_disallowance` |
| 第 591 条第 2 款：防止损失扩大支出的合理费用由违约方负担、`Option Nat` 兜底与违约方负担守恒 | `breacherMitigationCostFen`, `breacherTotalBurdenFen` | `art591_cost_some_passthrough`, `art591_cost_none_zero`, `art591_total_burden_conserved` |

**建模边界：**何者为「适当措施」的裁量认定、未采取适当措施与损失扩大之间因果关系的举证与认定、损失数额与扩大数额的事实核定、减损费用的合理性认定与数额核定，均属外部事实认定，不在本模块建模。与同批 `UnforeseeableDamagesCap`（第 584 条可预见性上限）分工：第 584 条划定违约方赔偿责任的上限，本模块在该上限之内再行减损切割，两模块先后衔接、条文不重叠。与既有 `ContractTermination`（第 563–566 条）分工：解除权成立与解除后果由他模块建模，本模块仅以违约已发生为前提，不处理解除。第 592 条双方违约与有过失的酌减亦不在本模块建模。金额以分（fen）计量；日期以日序号自然数表示；第 591 条不含期间规则，期间口径与 `CivilTimeLimits.lean` 一致（第 201 条次日起算、闭区间），第 200–204 条末日规则已被该模块参数化为 `Calendar` 输入，与本模块无交叉。

## 破产受理与管理人接管财产的程序效力

[《企业破产法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html)（2006 年 8 月 27 日通过，2007 年 6 月 1 日施行）第十三、十九、二十条。[BankruptcyProcedure.lean](../CnLaw/Semantics/BankruptcyProcedure.lean) 按同一申请的事件先后计算，不要求跨日。受理时指定管理人，接管指管理人实际接管债务人财产。只输入已核实事项，事实不全传入 `none`。输出 `none` 表示本模型不作判断。

| 范围 | 证明 |
|---|---|
| 任意记录中，进入接管阶段当且仅当存在先受理、后接管的事件对。受理前误录的接管不算。 | `taken_iff` |
| 受理时债务人财产上的既有保全应解除、未完执行应中止，后续任意接管或重复受理记录不改变要求。 | `property_after_accept` |
| 有关债务人、已开始未终结且无特别规则的民事诉讼或仲裁先中止，接管后继续。追加接管恰在等待接管阶段改变此类案件的处理要求。 | `dispute_after_accept`、`takeover_change_iff` |
| 受理前、事实缺失或范围外的完整分支，包括新保全、已终结案件和特别规则。 | `outside_iff` |

联核[《破产法规定（二）》](https://www.court.gov.cn/fabu/xiangqing/282631.html)（2020 年修正，2021 年 1 月 1 日起施行）。第五、七条分别涉及未中止执行的纠正和相关单位知悉受理后及时解除保全。第六条的破产保全、第八条的宣告前驳回申请或依主法第一百零八条终结程序时的恢复机制另行处理。第二十一条所列个别清偿诉讼由调用方标为特别规则，其后续处理另查。第二十二条所述生效判决或调解书未执行完毕的，相关执行仍归第十九条。第二十三条涉及受理后另行起诉，超出未决案件范围。

## 行政强制执行的中止与终结

[《中华人民共和国行政强制法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_c5b6bfc45a5e45ca91b4a1ad2a1d2d93.html)（2011 年 6 月 30 日通过，2012 年 1 月 1 日起施行）。全国库 `CnLawNational.S.Administrative.S057` 的 `s_39`、`s_40` 对应 `CnLaw/Semantics/EnforcementSuspension.lean`。下表概括条文条件。

| 条款 | 输入与效果 | 定理 |
| --- | --- | --- |
| 第 39 条第 1 款第 1 至 4 项 | 履行确有困难或暂无履行能力、第三人对执行标的的权利主张确有理由、执行可能造成难以弥补的损失且中止不损害公共利益、行政机关认为需要中止的其他情形，任一项成立即中止执行，另有终结事由时按下述约定处理 | `stay_iff`、`start_iff` |
| 第 39 条第 2 款 | 全部中止事由消失且无终结事由时应恢复。没有明显社会危害、当事人确无能力履行、连续中止满三年未恢复，三者须同时具备才不再执行 | `resume_iff`、`remain_iff`、`cease_iff`、`time_alone_insufficient`、`three_year_boundary`、`restart_clock` |
| 第 40 条第 1 至 5 项 | 公民死亡且无可执行遗产，或法人、其他组织终止且无可执行财产，两类均还须无义务承受人。执行标的灭失、据以执行的行政决定被撤销、行政机关认为需要终结的其他情形，各自足以终结 | `party_conditions`、`terminate_iff`、`termination_final` |

模型只处理第 34 条范围内同一次行政机关执行，排除第 3 条另依其他规范处理的措施、第 41 条回转救济、第 42 条协议履行和法院执行。将确无能力视为当前无能力，暂时无能力不能反推确无能力。事实认定与裁量由外部提供。复查须覆盖事由变化和期限届满，按应有结果推进，未模拟机关迟延。按同一起点核定已满日历月，`addedMonths` 仅计新增整月数，恢复后再中止重新计时。同时符合多项时先判终结，同一程序中终结和不再执行均不再转出。这是模型对竞合与后续复查的处理约定。

## 专利侵权产品的合法来源抗辩（`CnLaw/Semantics/PatentLawfulSource.lean`）

合读[《中华人民共和国专利法》第七十七条](https://ipc.court.gov.cn/zh-cn/news/view-6241.html)（2020 年修正，[2021 年 6 月 1 日起施行](https://www.cnipa.gov.cn/art/2020/10/18/art_53_153525.html)）与[《最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）》第二十五条](https://ipc.court.gov.cn/zh-cn/news/view-6238.html)（2020 年修正，[修正决定自 2021 年 1 月 1 日起施行](https://www.court.gov.cn/xinshidai/xiangqing/282641.html)）。仅对两版共同适用的案件逐项评价被诉行为。

- `exempt_iff` 对应第七十七条和第二十五条各款。为生产经营目的使用、许诺销售或销售未经专利权人许可而制造并售出的专利侵权产品，行为人实际不知道且不应当知道这一事实，通过合法销售渠道、通常买卖合同等正常商业方式取得产品，并以符合交易习惯的证据证明来源，方可据此免赔。制造和进口行为不在列。
- `decideClaim` 返回 `some` 即免赔。`unrequested` 区分未提出停止请求，`support_iff` 与 `exception_iff` 刻画第二十五条第一款的应予支持及使用者例外。`payment_changes_iff` 证明固定其他认定后，补足已付合理对价的证明恰在抗辩成立且权利人请求停止使用时改变结果。`use_vs_resale` 对照三种行为。`outside_iff` 中的 `none` 不推定应赔或应停止。
- [《最高人民法院关于知识产权民事诉讼证据的若干规定》第四条](https://www.court.gov.cn/fabu/xiangqing/272241.html)（2020 年 11 月 18 日起施行）涉及购货渠道、合理价格、直接供货方等及不知情推定。模型接收证据评价后的认定，区分来源证明与已付合理对价的证明，不自动推定善意。解释（二）第二十六条基于国家利益、公共利益以合理费用替代停止行为的裁量另行处理。

## 企业破产法第 62、63 条的会议排期（`CnLaw/Semantics/BankruptcyMeeting.lean`）

[企业破产法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html)（2006 年 8 月 27 日通过，2007 年 6 月 1 日施行），库内文本见 `corpus/enterprise_bankruptcy_law.md`。

- 第 62 条第 1 款与第 63 条。按日序排除申报期满当日，限无顺延情形。首次须法院召集，期满后第 1 至 15 日均在窗口内（`first_iff`）。普通程序下，仅就这两条，存在可行首次会议日期当且仅当法院召集且管理人至迟于申报期满日已通知每位已知债权人。取期满后第 15 日即可（`first_feasible`）。
- 第 62 条第 2 款。法院认为必要、管理人或债权人委员会向主席提议均可独立触发（`independent_ground`）。债权人向主席提议按债权总额计算，区别于第 64 条表决口径。总额和同一提议群体去重后的金额由外部核定，以分计。最低额为总额的四分之一向上取整，任意等额拆分不改变结果（`quarter_iff`、`split_claim`）。无提议且法院未认为必要时不触发。仅依债权人提议且总额为零或提议超额时，依据无法核定（`quarter_invalid`）。
- 第 63 条。输入完整名册，每位已知债权人对应一个管理人有效通知日或缺通知标记，空表仅限确无已知债权人。漏通知或提前量不足即返回否，否则保留召开依据的判定，包括未定（`missing_notice`、`short_notice`、`unresolved_iff`）。

[法发〔2020〕14号](https://www.court.gov.cn/fabu/xiangqing/227391.html)第 13、16 点的快速审理口径单列。仅在已查明适用快速审理且全体已知债权人同意具体缩期时使用 `fastAgreed`（覆盖 1 至 14 日）。不核验另行告知议案内容的三日期限、第 14 条法院通知公告、第 84、96 条特别召集安排或该意见第 12 点的撤销救济。结果不作漏洞定性。

## 未就业配偶的生育医疗费用与生育津贴 (`CnLaw/Semantics/MaternityBenefits.lean`)

[《社会保险法》（2018 年修正）](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e81d115419b4463ebb59ec46467fb136.html)第 54–56 条，复用 `corpus/social_insurance_law.md`。身份与法定类别由外部核定。`none` 表示必要事实待核，`some true` 表示进入国家规定的待遇核验，`some false` 仅排除本次主张的依据。其他独立依据及第 56 条第 2 款的工资计发规则不在本模型范围内。

| 条款与边界 | 模型 | 定理 |
|---|---|---|
| 第 54 条第 1 款，缴费或身份不明时两项均待核，确认未缴费或两种身份均不符时排除本路径 | `Claim`, `Basis` | `missing_common_facts`, `unpaid`, `neither_basis` |
| 第 54 条第 1、2 款及第 55 条，职工和未就业配偶均核验生育、计划生育及法律法规规定的其他项目 | `medical`, `Expense` | `same_medical_scope`, `medical_scope`, `missing_expense`, `outside_expense` |
| 第 56 条第 1 款，女职工生育享受产假、计划生育手术休假或法律法规规定的其他情形 | `allowance`, `Circumstance` | `employee_allowance_scope`, `missing_employee_event`, `outside_event` |
| 第 54–56 条，配偶单凭该身份不能取得津贴，职工休假事实不影响这一结果 | `medical`, `allowance` | `spouse_no_allowance`, `spouse_joint_claim` |
## 《工伤保险条例》第20条　工伤认定决定期限（`CnLaw/Semantics/WorkInjuryDecisionPeriod.lean`）

沿用仓内[第17条节录](../corpus/work_injury_regulation_article_17.md)和[第35条节录](../corpus/work_injury_regulation_article_35.md)的版本（国务院令第586号修订，2011年1月1日起施行）。第20条原文另据[国家行政法规库](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=610)核对，见模块开头。

| 条款 | 核验规则 | 定理 |
|---|---|---|
| 第1、2款 | 社会保险行政部门自受理起一般有60日作出决定。事实清楚且权利义务明确时为15日。无中止且经过16日仍未决定，仅后一类超期。 | `limit_cases`、`day_sixteen` |
| 第3款 | 必须以司法机关或有关行政主管部门的结论为依据时，仅扣除该结论尚未作出期间。扣除后恰满15日或60日仍在期内，再过一个计入期限的日子即超期。 | `overdue_eq`、`last_day`、`next_day`、`fully_suspended` |
| 第1至3款的输入校验 | 任一明确性判断、计时终点或中止情况未知，或中止日数超过经过日数，`overdue` 返回 `none`（待核）。 | `pending_review_iff` |

`Endpoint` 记录受理至核验日（未决定）或实际决定日的经过日数。`Suspension` 由外部核实，汇总截至该终点已结束和仍在持续的法定中止期间，重叠日只计一次。模型不推算日历起讫、节假日顺延，也不核验第17条申请期限或第20条第1款的书面通知义务。

## 深圳工资延期支付的五日与十五日界限

[《深圳市员工工资支付条例》第十二条](https://www.sz.gov.cn/zfgb/2026/gb1402/content/post_12621646.html)（市人大常委会公告第二〇五号，第四次修正文本自 2025 年 12 月 5 日起施行）。本次修正未改第十二条。

> 第十二条　用人单位因故不能在约定的工资支付日支付工资的，可以延期五日；因生产经营困难，需延期超过五日的，应当征得本单位工会或者员工本人书面同意，但是最长不得超过十五日。

`CnLaw/Semantics/ShenzhenWageDelay.lean` 的 `assess` 只判断本条是否允许该次延期。调用前按第 2、3 条确认主体与工资范围，排除公务员、参照公务员管理的人员等。按第 9–11 条确定普通工资支付日。首月合并支付、支付日遇法定休假节日或休息日须在之前的工作日支付，以及第 13 条解除或终止劳动关系的结算，均不在模型内。输入为已核定的总延期日数及事实，模型不推算日历或认定证据。

- `noDelay_iff` 仅在零日返回未延期。`through_five` 证明第 1–5 日须因故不能按约支付，书面同意不能替代该前提。
- `six_to_fifteen` 证明第 6–15 日须因生产经营困难确需该次延期，且本单位工会或员工本人至少一方书面同意。`no_writing` 排除超过五日而双方均未书面同意的情形。
- `past_cap` 证明任何理由与同意组合均不能突破十五日。第 58 条第（四）项在界定无故拖欠工资时排除不可抗力。超出第十二条许可范围不能单独推出无故拖欠或处罚结论。

## 提前退休一次性补贴的分年计税

[财税〔2018〕164号](https://12366.chinatax.gov.cn/bzds/081/081-5-15.html)第五条第（二）项单独适用综合所得税率表。第九条第（十三）项自2019年1月1日起废止[国家税务总局公告2011年第6号](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5194213/content.html)第二条的按月算法。模型取其第一条所述情形，居民个人尚未到法定退休年龄，正式办理提前退休手续，机关或企事业单位按统一标准发给一次性应税补贴。该分类由调用者核实。第五条第（一）项解除劳动关系补偿、第（三）项内部退养补贴、2019年前取得或年度数为零均返回 `none`（`excluded_iff`）。

[个税法（2018年修正）](https://www.chinatax.gov.cn/chinatax/n810219/n810744/n3752930/n3752974/c3970366/content.html)第六条第一款第一项和税率表一提供每年6万元费用标准和七档税率。速算扣除数对照[税务总局公告2023年第3号附件1](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5196795/content.html)，仅用该表核数。办理手续至法定退休年龄的实际年度数 n 须已核定为正整数。模型不推算退休年龄、零头月份折年或申报舍入。

[Lean](../CnLaw/Semantics/EarlyRetirementTax.lean) 以分计补贴，扣除 6,000,000 × n 分后取非负余额 x。按 x/n 选档时将门槛乘 n，避免截断。合计税额以百分之一分表示，等于 x × 税率百分数减去年度速算扣除数（分）× n × 100。`assessed` 和 `tax_eq_progressive` 核对边际累加，`zero_iff` 刻画零税额，`thresholds` 核对六道上限及总额多一分的档位，`annual_agreement` 与已有单年整分模型对照。[认领 #608](https://github.com/lean-cn-law/lean-cn-law/issues/608)

## 委托招聘材料与审查（`CnLaw/Semantics/EntrustedRecruitment.lean`）

[《人力资源市场暂行条例》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d0f9fd2e7dcb4286a55c87b188f38bbc.html)（国务院令第700号，2018年6月29日公布，2018年10月1日起施行）第2、26条。第2条的适用范围、特别规定是否优先、机构是否接受用人单位委托招聘人员均由外部核定。

| 核验问题 | 模型与证明 |
| --- | --- |
| 境内通过人力资源市场招聘，无优先适用的法律、行政法规或国务院特别规定，且机构已接受委托时，分别返回机构是否要求提供全套材料、所交种类是否齐全、审查情况。其余情形不作判断。 | `check_iff`、`outside_iff` |
| 招聘简章、经办人的身份证件、用人单位的委托证明均必需。营业执照与有关部门批准设立的文件至少有一种，可兼有。 | `complete_iff`、`establishment_alternatives`、`no_establishment_evidence`、`missing_mandatory` |
| 无材料可审时返回空值。清单非空时，逐份检查是否审查真实性和合法性，含同类多份和种类不齐的情形。任何齐全清单都可能有漏审。 | `review_none_iff`、`review_done_iff`、`review_pending_iff`、`complete_without_review` |

材料归类、要求提供的行为和每份材料的审查行为均为输入。已审查不保证材料真实、合法。[《人力资源服务机构管理规定》第16条](https://www.lxs.gov.cn/lxs/zwgk/zjdbmxx/bm/lxsrlzyhshbzj/fdzdgknr/BMWJ/art/2023/art_4983af2c5d3f47919ecbda14d353c848.html)（人社部令第50号，2023年8月1日起施行）亦将两种设立凭据并列为选择项。可依法通过企业银行结算账户等途径确认委托关系，模型不限定证明载体。招聘信息管理制度、存档备核、招聘外国人的特别要求及法律责任另行判断。

## 上海工伤辅助器具的更换、重新确认和费用

[《上海市工伤保险辅助器具配置管理实施办法》](https://rsj.sh.gov.cn/tshbx_17729/20241220/t0035_1429542.html)（沪人社规〔2024〕23号，2024-11-30 至 2029-11-29）。`CnLaw/Semantics/ShanghaiAssistiveDevice.lean` 对符合第二条的本市普通合规配置分别判断以下事项。

| 条款 | 判断与后果 | 定理 |
|---|---|---|
| 第十二条第一款、第十一条 | 达到最低使用年限且需要更换，先到市社保经办机构办手续，再持确认书自主选择协议机构。机构按目录和服务协议及时服务并如实记录配置及更换信息。 | `agency_iff`、`no_replacement`、`at_minimum` |
| 第十二条第二款 | 伤残变化需配置、原器具无法继续使用需重新配置、原阶段性器具需再次配置，任一情形均按第七、八条办理确认。与上款可同时触发，两款间的顺序另核。 | `confirmation_iff`、`concurrent_at_minimum` |
| 第十三条第二款 | 年限内确需维修或更换时，质量或服务问题由协议机构负责维修、更换并承担费用。本人使用不当由工伤人员承担费用。原因不明、混合或其他原因留待核实。 | `provider_iff`、`worker_iff`、`pending_iff`、`outside_iff` |

最低期限取目录核定的正月数，已用整月按第十一条记录的起始日期核定，期限届满即退出年限内分支。维修、更换按实际所需项目处理，金额以分输入。`last_month_before_minimum` 和 `initial_zero_and_one_fen` 检查期满前一个月和起始时的费用边界。模型只标记程序，未核验服务记录是否完整。

第十三条第一款规定合规配置费用含安装、维修、培训等，由基金支付，市社保经办机构与协议机构结算（假牙配置除外）。模型不从第二款未定责推断基金支付。假牙、异地配置或更换、超范围或超限额及非协议机构、应参未参或未按规定缴费分别另核第十四、十五、二十、二十二条。第二十四条也将实施前已确认、现需配置或达到最低使用年限后需更换的情形纳入本办法。

## 基层工会人员劳动合同的自动延长

[《中华人民共和国工会法》第十九条](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=94673)（2021 年 12 月 24 日修正，2022 年 1 月 1 日起施行）适用于基层工会主席、副主席或者委员。以下核验限于任职日仍有剩余期限的固定期限劳动合同。`CnLaw/Semantics/UnionContractExtension.lean` 以同一单位的正整数表示各段期限。

- 无例外时，专职人员在原剩余期限上加实际任职期间（`fullTime_adds_service`）。非专职人员仅在剩余期限短于任期时补足至任期期满，等长或更长均保持原值（`nonFullTime_short`、`nonFullTime_equal_or_longer`）。
- 任职期间个人严重过失或达到法定退休年龄，任一项成立即排除两类人员的本条增量（`excluded`）。`fullTime_extends_iff` 和 `nonFullTime_extends_iff` 分别给出严格增加的充要条件。`never_shortens` 仅说明本条计算不会扣减原期限，不能据此认定合同继续履行。
- 若任职期间等于任期且无例外，两者的差额等于原剩余期限与任期的较小值（`same_duration_gap`）。例如任职日剩 12 个月，任职期间和任期均为 36 个月，专职加总为 48 个月，非专职补足至 36 个月。

**裁判边界。** [最高法工会法司法解释第二条](https://www.court.gov.cn/zixun/xiangqing/282621.html)（法释〔2020〕17 号修正，2021 年 1 月 1 日起施行，沿用修法前第十八条编号）将个人严重过失限定为劳动法第二十五条第（二）至（四）项情形。模型接收已核定的过失和退休年龄事实。该解释规定，法院在劳动争议中确定专职人员延长的劳动合同期限时，从工会职务任职期限届满之日起计算，延长时长等于任职期间。上述 48 个月仅表示任职日原剩余期限与法定增量之和，不据此推算裁判中的合同到期日。

## 上海鉴定前辅助器具配置（`CnLaw/Semantics/ShanghaiAssistiveReview.lean`）

[《上海市工伤保险辅助器具配置管理实施办法》](https://rsj.sh.gov.cn/tshbx_17729/20241220/t0035_1429542.html)（沪人社规〔2024〕23号，第24条规定2024年11月30日至2029年11月29日有效）。限本市认定工伤、劳动能力鉴定前因伤情需要配置且申请已受理的情形。第3、8条指向作出工伤认定所在地的区劳鉴委。本人因身体等原因无法申请时，近亲属或用人单位可代办初次申请。第7条鉴定时确认、第10条住院康复阶段性配置和第24条施行前已确认的过渡情形另论。第12条第二款转引第7、8条时仅取符合本模型前提的路径。

第8条第三款的 `confirmationOK` 核验受理后60日内组织专家确认并出具。输入假定专家确认在出具前或当日完成。`deliveryOK` 从作出日起分别核验15日内送达本人和单位，另核验已告知市社保经办机构，未计算告知日期。第9条的 `review` 从本人收到日起算15日，有异议并向原劳鉴委申请的，由该委另行组织专家复核并作出本次确认的最终意见。未将另行组织解释为专家必须全部更换。

日序以各起点为偏移0，包含上限，不处理节假日顺延。送达迟延不改变收件起点。收件日未知时不能判断及时性，模型不推断其他救济或逾期后果。

## 劳动仲裁中申请书副本的送达与答辩

[《中华人民共和国劳动争议调解仲裁法》第 30 条](../corpus/labor_arbitration_law.md#L143)（2007 年 12 月 29 日通过，2008 年 5 月 1 日施行）与[《劳动人事争议仲裁办案规则》第 33 条](../corpus/labor_arbitration_case_rules.md#L159)（人社部令第 33 号，2017 年 7 月 1 日施行）共同适用。按规则第 80 条，以下均按工作日核验。[法律原文](https://chinajob.mohrss.gov.cn/h5/c/2022-07-15/356212.shtml) · [规章原文](https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229545889175624.pdf)

| 起算事件 | 期限内应完成的行为 | Lean 边界定理 |
|---|---|---|
| 仲裁委受理申请 | 5 个工作日内将申请书副本送达被申请人 | `service_boundary` |
| 被申请人收到副本 | 10 个工作日内向仲裁委提交答辩书 | `reply_boundary`、`unanswered_effect` |
| 仲裁委收到答辩书 | 5 个工作日内将答辩书副本送达申请人 | `forwarding_active_iff`、`forwarding_boundary` |

[模型](../CnLaw/Semantics/LaborArbitrationReply.lean)限通常程序首次申请，送达与收件一致。按规则第 19、20 条在外部核定期间和送达事实，各段分别输入经过的工作日数，当日记 0。末日完成仍及时，超过末日区分尚未完成与迟延完成。提交后尚在途不启动转送期限，迟交后仲裁委收到仍启动。排除第 44 条增加或变更请求及第 58 条简易处理经与被申请人协商同意后缩短或取消答辩期的情形。

受理后第 5 个工作日送达，收件后第 11 个工作日仍未提交，答辩已逾期，未答辩本身不阻碍仲裁，转送义务尚未触发（`day_eleven_unanswered`）。不据此提前结束答辩期或推断其他程序条件。[认领 #718](https://github.com/lean-cn-law/lean-cn-law/issues/718)

## 劳动仲裁调解书何时生效（第 42 条）

[《中华人民共和国劳动争议调解仲裁法》第 42 条](https://chinajob.mohrss.gov.cn/h5/c/2022-07-15/356212.shtml)（主席令第八十号，2008 年 5 月 1 日施行）与[《劳动人事争议仲裁办案规则》第 71–73 条](https://chinajob.mohrss.gov.cn/h5/c/2022-07-15/356204.shtml)（人社部令第 33 号，2017 年 7 月 1 日施行）。模块 `CnLaw.Semantics.LaborArbitrationMediation` 仅核验仲裁庭就全部请求调解的程序，排除部分请求先行出书及调解协议的仲裁审查。

| 第 42 条 | 程序事实与结论 | 定理 |
| --- | --- | --- |
| 第 1、2、4 款 | 裁决前应先调解。调解中有别于调解不成。达成协议且未反悔时应制作调解书，调解不成应及时裁决。 | `procedure` |
| 第 3 款 | 未反悔时，核对仲裁请求、协议结果、仲裁员签名和劳动争议仲裁委员会印章。缺项交复核，不推断当然无效。形式完备时须双方签收才生效。 | `effective_iff`、`incomplete_review`、`pending_iff`、`second_signature` |
| 第 4 款 | 达成协议后，制作前或制作后双方均未被送达时，任一方反悔均应及时裁决。已有一方被送达时反悔，交复核。 | `repudiation_before_issue`、`repudiation_before_service`、`repudiation_after_service_review` |

例如，形式完备且无人反悔，今天仅劳动者签收，调解书尚未生效，明天单位签收时生效。两次观察之间无需等待法定天数。送达由外部认定，不能由未签收推断未送达。反悔以当时的送达情况为准。模型不判定协议本身的效力，也不给“及时”设定固定期限。

## 原内地居民返内地参保时的缴费年限

[《香港澳门台湾居民在内地（大陆）参加社会保险暂行办法》](https://www.nhsa.gov.cn/art/2019/11/30/art_104_6466.html)（人力资源社会保障部、国家医保局令第41号，2019年11月29日公布，第十五条规定自2020年1月1日起施行）。下表对应 `CnLaw/Semantics/ReturnInsurance.lean`。

| 依据 | 已核实的事实与处理 | 定理 |
| --- | --- | --- |
| 第十二条 | 适用于本事项的具体安排优先，转按相关规定办理。适用性待查时暂停计算。 | `arrangement_priority`、`unknown_arrangement` |
| 第一条、第七条第二款 | 无适用安排时，核实是否为已取得香港、澳门居民身份的中国公民或已取得台湾居民身份者，且原为内地（大陆）居民。身份不符、身份待查、离开时的选择待查均不推算月数。 | `outside_scope`、`unknown_status`、`status_alone_insufficient` |
| 第七条第二款前段 | 离开时选择保留，返内地就业或居住并继续参保，才合并原年限。条件未成就与事实待查分别标记。 | `combine_iff`、`retained_pending`、`retained_months` |
| 第七条第二款后段 | 离开时已选择终止，原年限不再合并。该判断不以返内地续保为前提。 | `exclude_iff`、`terminated_months` |

`months` 仅汇总同一险种已核定、互不重叠的前后两段整月数。后段尚无计入月份时填零，未知月数不能以零代填。`no_total_iff` 刻画不输出合计的全部分支。模型不引入第一款的养老金条件或书面申请要件，不裁断第二款所涉个人账户储存额的一次性支付、按第十一条免参保的资格或待遇领取资格。

## 就业见习补贴的对象与期满留用率

[《就业补助资金管理办法》财社〔2026〕1号](https://sbs.mof.gov.cn/zxzyzf/jybzzj/202601/t20260119_3982161.htm)第五条第（一）项、第九、十条。通知落款为2026年1月9日，财政部网页标注1月19日发布。第二十六条规定自发布之日起施行，同步废止财社〔2023〕181号。第二十五条将中央财政相关支出的实施期限列至2030年底。以下以已确认适用本版为前提。

- 单位已吸纳人员参加就业见习。`EmploymentTraineeship.target` 接受离校2年内未就业高校毕业生（包括技工院校高级工班、预备技师班、技师班和特殊教育院校职业教育类毕业生）或16至24岁登记失业青年。年龄和离校期限按核定事实输入。`graduate_independent` 证明第一条路径独立于年龄和失业登记。
- `passes_iff` 和 `barred` 核对个人、单位同一项目与失业保险补贴重复享受的限制，以及不得向机关事业单位在编人员发放补贴的规定。收款对象须另核，不能仅凭见习人员身份推定单位被排除。第十条第一款八类禁止支出由资金管理环节另核。末款允许个人或单位自行确定已申领获得资金的具体用途，明确不受第十条限制。第五条列举见习期间基本生活费、人身意外伤害保险和指导管理费用。模型不将用途例外扩展到其他条文，也不据此解除发放限制。
- `retention` 接收同一单位按适用口径核定的期满总人数和其中留用人数，不自行划定统计期或处理提前退出。总人数为零或留用人数超出总人数时返回 `none`。有效时，`may_raise_iff` 证明最低留用人数为总人数的一半向上取整。省级人力资源社会保障、财政部门结合当地实际确定具体标准。另见[两部门2026年青年就业通知](https://chinajob.mohrss.gov.cn/h5/c/2026-11-06/631916.shtml)第（十二）项，见习期未满签订劳动合同的剩余期限补贴政策执行至2026年12月31日，单独处理。

## 欠薪名单的信用修复与移出

《拖欠农民工工资失信联合惩戒对象名单管理暂行办法》[商务部转载的人社部修订全文](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=107184) · [Lean 模型](../CnLaw/Semantics/WageListCreditRepair.lean)。第 45 号令原办法自 2022 年 1 月 1 日施行，本专题按第 59 号令自 2026 年 11 月 27 日施行的修订本核验。仅讨论普通列入记录，排除第 15 条撤销修复、恢复列入并重新计期及原信息三年禁申情形，第 19 条破产重整、破产和解企业信用修复另按国务院有关规定办理。事实、周年和工作日均由外部核定。

| 条款 | 核验规则 | 定理 |
|---|---|---|
| 第 11、12 条第 1 款 | 自列入决定作出日起算。尚无移出事由时，用人单位满一年、已改正违法行为并已书面承诺不再拖欠农民工工资，才具备申请资格。 | `application_iff`、`first_anniversary` |
| 第 12 条第 2 款、第 14 条第 1 款 | 通过“信用中国”网站向作出列入决定的人社部门提交书面申请、改正证据和书面信用承诺。材料符合要求应在三个工作日内受理，否则在同一期限内通过该网站告知并说明理由。渠道或机关不符时模型不判断处理结果。 | `intake_cases`、`intake_boundary` |
| 第 13 条 | 即使符合第 12 条，列入期间再次发生拖欠农民工工资违法行为，或因涉嫌拒不支付劳动报酬犯罪正在刑事诉讼期间或已经被追究刑事责任，或有法律、法规和党中央、国务院政策文件规定的其他情形，均不得准予。其他情形须外部核定。 | `passes_iff`、`repeat_blocks` |
| 第 14 条第 2、3 款 | 自受理日起七个工作日内决定。因案情复杂或需核查致无法按期决定且实际采用延期时，延长十个工作日。准予时其他当事人一并修复。决定书制作、交付或送达、同时向网站提供结果及不予修复说明理由等义务未作程序验证。 | `decision_boundary`、`grant_effects` |
| 第 16、17 条 | 作为依据的责令限期支付工资文书依法撤销，原决定机关应撤销列入决定。列入决定已依法撤销、已准予修复、三年期限届满任一项即触发移出、停止在本部门门户网站公开并告知第 9 条有关网站的义务。移出后及时向同级信用信息共享平台共享信息及相关部门按规定终止联合惩戒措施另行落实。 | `revocation_iff`、`revocation_steps`、`removal_iff`、`expiry_boundary` |

## 外国人请求确认劳动关系的三条资格路径

[最高人民法院关于审理劳动争议案件适用法律问题的解释（二）](https://www.court.gov.cn/fabu/xiangqing/472691.html)（法释〔2025〕12号，2025年7月31日公布）[第4条](../corpus/labor_dispute_interp2.md#L23)及[第21条](../corpus/labor_dispute_interp2.md#L111)对应 [ForeignWorkerRecognition](../CnLaw/Semantics/ForeignWorkerRecognition.lean)。

规范查询日从2025年9月1日当日起纳入。个案适用该解释须另行确认。外国人已与中华人民共和国境内的用人单位建立用工关系，并请求确认与该单位存在劳动关系，才进入资格判断。用工事实与待确认的劳动关系分开处理。

| 第4条 | 已认定的事实 | 定理 |
|---|---|---|
| 第（一）项 | 已取得永久居留资格，独立满足 | `permanent_suffices` |
| 第（二）项 | 已取得工作许可，且在中国境内合法停留居留。排除另两项后，两个条件缺一不可 | `permit_route_iff`、`permit_alone_insufficient` |
| 第（三）项 | 按照国家有关规定办理相关手续，独立满足。具体手续是否合规由外部认定 | `formalities_suffice` |

任一项成立即依法支持，多项可并存。`support_iff` 和 `outside_iff` 刻画全部输入，后者仅表示本条未触发支持。`commencement_boundary` 对照施行前一日与施行日，并分别验证三项单独成立。

第21条明示同时废止[解释（一）](https://www.court.gov.cn/zixun/xiangqing/282121.html)（法释〔2020〕26号）第32条第1款。对第33条等此前司法解释规定，与解释（二）不一致的，以解释（二）为准。模型不裁断第33条在具体案件中的适用。

## 违法解除或者终止后，法院认定劳动合同不能继续履行的依据

[最高人民法院《关于审理劳动争议案件适用法律问题的解释（二）》](https://www.court.gov.cn/fabu/xiangqing/472691.html)（法释〔2025〕12号，2025年7月31日公布）第16、21条。对照 `corpus/labor_dispute_interp2.md` 与 `CnLaw/Semantics/LaborContinuedPerformance.lean`。

| 条款 | 核验范围 | 定理 |
|---|---|---|
| 第21条、第16条首句 | 规范查询日自2025年9月1日起，个案适用该解释，且已认定用人单位违法解除或终止。任一前提不满足即超出模型范围 | `outside_iff`, `discretionary_iff` |
| 第16条第（一）（四）项 | 仲裁或诉讼中期满，须同时排除依法应续订、续延的情形。单位解散，须排除因合并或分立需要解散的情形 | `expiry_iff`, `dissolution_iff`, `merger_alone_insufficient` |
| 第（五）项 | 已与其他用人单位建立劳动关系，且严重影响完成原单位工作任务，或在该关系成立的前提下，经原单位提出仍不与其他单位解除劳动合同 | `other_employment_iff` |
| 第（二）（三）（五）（六）项 | 两处例外并存时，仍须独立检查开始依法享受基本养老保险待遇、单位被宣告破产、第（五）项及其他客观不能履行情形 | `exceptions_preserve_other_grounds`, `no_ground_iff` |
| 第16条裁量 | 具备依据时，法院可以作出该认定，也可以不据此认定 | `both_choices_iff`, `pension_preserves_discretion` |

`assess` 接受外部核定的有效日期（YYYYMMDD）与完整事实。第（六）项须有独立的客观事实支持。没有本条依据不能推出合同一定可以履行。模型不决定案件时际适用、实际裁判或《劳动合同法》第48条救济。第21条同时废止解释（一）第32条第1款，既有 `LaborDispute` 模块已核验该边界。此前最高法司法解释与本解释不一致时以本解释为准，具体冲突由外部判断。

## 期满后继续工作的三类请求

[劳动争议解释（二）第十一、二十一条](../corpus/labor_dispute_interp2.md) · [Lean 模型](../CnLaw/Semantics/LaborExpiryClaims.lean) · [请求对照](labor-judicial-interpretations.md)

法释〔2025〕12号的规范快照自 2025-09-01 起有效。有效日期用 YYYYMMDD 表示。个案适用、实际期满、期满后继续工作均须另行确认。逐项调用 `supports`，无相应请求、缺少必要事实、超出范围或一个月时长为零均返回 `none`（`outside_scope`、`unresolved`）。`some false` 仅表示该款要件未齐。

- 第一款按相同起点、相同单位核定未异议时长和一个月的时长，不固定按 30 天计算。异议已提出时，未异议期间止于异议，不能以全部在岗时间替代。`renewal_iff` 和 `one_month_boundary` 证明严格超过的充要条件及恰满与再多任意正时长的差别。
- 第二款的资格另行核定（`open_ended_result`）。涉及劳动合同法第十四条第二款第三项时，`article14_handoff` 保留同日 `mustSignOpenEndedAt` 的结果，包括待查，不重复计算订约次数。
- 第三款的 `termination_result` 单独核对单位解除事实。该款支持承担法定后果的请求，具体赔偿数额不由本模型确定。

## 个人养老金产品赎回款能否退回原缴费银行卡

本人通过普通银行结算账户缴费，款项进入个人养老金资金账户，再由资金账户扣款购买产品。没有另行规定时，赎回所得 5,200 元（520,000 分）应回到资金账户，直接退到原缴费卡不符合第36条。仅核同一参加人的资金路径，假定制度适用、账户身份和交易性质已经核实。[Lean 模型](../CnLaw/Semantics/PersonalPensionRedemption.lean) · [Issue #775](https://github.com/lean-cn-law/lean-cn-law/issues/775)

依据[《个人养老金实施办法》](https://jdjc.mof.gov.cn/fgzd/202211/t20221109_3850485.htm)（人社部发〔2022〕70号，依第51条自2022年10月26日印发之日起施行）。

| 条文 | 核验范围 | 定理 |
|---|---|---|
| 第25条 | 资金账户应支持通过商业银行结算账户、非银行支付机构、现金缴费。其他渠道留待核实。银行提供交易划转服务的义务不决定赎回去向。 | `listed_iff`、`unlisted_open` |
| 第36条 | 无另行规定且两端已知时，对任意正整数分赎回款，购买扣款和赎回入账均须用该参加人的个人养老金资金账户。普通卡直接扣款或收款均不符合。 | `positive_route`、`ordinary_debit`、`ordinary_return`、`redemption_5200` |
| 第36条例外 | 优先核实是否另有适用规定。有则转核特别规定，未知则待核。普通规则下任一端或金额缺失、金额为零也待核，这是模型的数据检查。 | `special_iff`、`review_iff` |
| 第37条 | 发行、销售机构应提供便利的购买、赎回等服务。仅核支持产品转换的前提，监管规则和产品合同均符合才满足，任一已知不符合即不满足，其余待核。两项均满足也不自动改变资金路径。 | `conversion_iff` |

赎回与领取分开处理。按[人社部发〔2025〕39号](https://app.www.gov.cn/govdata/gov/202508/19/534954/article.html)第二、三、七条（2025年9月1日起实施），已购买产品的按产品相关规定执行，领取申请核实通过后另有代扣代缴税款和划转至本人社会保障卡银行账户的程序。模型不判领取资格、交易整体效力或立法缺陷。

## 离岗前职业健康检查与继续履行请求

[最高人民法院《关于审理劳动争议案件适用法律问题的解释（二）》](https://www.court.gov.cn/fabu/xiangqing/472691.html)（法释〔2025〕12号，2025年7月31日公布）[第17条](../corpus/labor_dispute_interp2.md#L93-L97)、[第21条](../corpus/labor_dispute_interp2.md#L111)对应 [ExitHealthCheck](../CnLaw/Semantics/ExitHealthCheck.lean)。文本核验日相对施行日 2025-09-01 的天数从零起计，负数排除。最高人民法院此前发布的司法解释与本解释不一致时以本解释为准。个案时际适用另行确认。

- `outside_iff` 核对版本和个案适用、接触职业病危害作业、单位未按规定组织离岗前职业健康检查、双方解除劳动合同后劳动者请求继续履行。任一前提不满足即退出。
- `exception_iff` 与 `support_iff` 遍历同一案件中单位组织的全部相关检查。按已查明的事件顺序，以安排位置加非负间隔表示检查确认未患职业病或无正当理由拒检的位置。模型要求相应事实整体早于一审法庭辩论终结，不另设报告送达期限。仅安排、查出职业病或有正当理由拒检均不能单独触发例外。
- `late_irrelevant` 覆盖恰在终结时及此后，`refusal_then_late_check` 对照此前拒检有无正当理由。空表表示确认无相关安排。事实不全、先后不明或正当理由待认定时暂不输入。

## 网络招聘平台的服务完成起算与两类信息保存（`CnLaw/Semantics/OnlineRecruitment.lean`）

[《网络招聘服务管理规定》](https://rsj.pds.gov.cn/contents/44485/690203.html)（人社部令第44号，2020年12月18日公布，依第41条自2021年3月1日起施行；[北京市政府现行有效文本](https://www.beijing.gov.cn/zhengce/zhengcefagui/202203/t20220301_2619144.html)）。适用于以网络招聘服务平台方式从事网络招聘服务的人力资源服务机构。

- 第25条的 `admissionOK` 核对是否要求申请入驻的人力资源服务机构提交营业执照、地址、联系方式、人力资源服务许可证等真实信息，是否核验、登记、建档和定期核验更新。第26条的三年下限不直接套用于登记档案。
- 第26条第二句规定“招聘信息、服务信息保存时间自服务完成之日起不少于3年。”对同一服务，先从外部确认完成事实和两类信息的归属。`check` 按招聘信息、服务信息的顺序分别返回结果。招聘信息发布早于施行日、完成日缺失或早于发布日、招聘信息保存截止或观察日早于其发布日，整体返回 `none`（`refused_iff`）。服务信息的发布日期与保存时间须另行核对。招聘信息在发布后、完成前中断仍可核验。在范围内变动发布日期不改变起算点（`completion_controls`）。
- 每类取自该类信息发布起连续保存的最后完整日。已中断且未留足或确认从未记录，返回 `some false`；仍在观察且未到期或证据不明，该项返回 `none`（`observation_pending_iff`）。两类都留足才通过时长核验（`both_iff`、`either_short`）。第26条第一句的完整性、保密性、可用性另查。通过不授权删除。
- 第37条的 `referral` 仅处理已独立认定的不履行核验、登记义务或不履行保存义务。按任一项成立建模，由人力资源社会保障行政部门依《电子商务法》第80条处罚，法律、行政法规对处罚另有规定的从其规定（`override_iff`）。处罚例外按具体行为输入，两项适用规定不同时分别调用。不从时长结果自动认定违法或计算罚款。公共人力资源服务机构另查第38条的责令改正和拒不改正处分，不进入此函数。

按公历三周年对应日届满核算，无对应日取当月末日。这是模型约定，第26条未细化闰日算法。2022年1月1日发布，7月1日完成，任一类仅留至2025年1月15日结束后即删除，另一类留足也无法补足。留至6月30日仍差一天，两类均留至7月1日届满才达到下限（`january_loss`、`july_boundary`）。

## 非定点就医的急诊、抢救例外与代结算禁令（`CnLaw/Semantics/DesignatedMedicalSettlement.lean`）

[《医疗机构医疗保障定点管理暂行办法》](https://www.nhsa.gov.cn/art/2021/1/8/art_37_4243.html)（国家医疗保障局令第 2 号，2020 年 12 月 30 日公布，2021 年 2 月 1 日起施行）。本项只核验该版本适用期间的支付与结算规则。

参保人在非定点医疗机构普通门诊花费 800 元（80,000 分），既非急诊也非抢救，基金不支付。若同一笔费用已认定为急诊，即使没有抢救，也不能仅因“非定点”拒付，其他支付条件仍须审核。定点医院仍不得为该非定点机构提供医保结算（`outpatient800`）。

| 条款与主体 | 判断边界 | 定理 |
|---|---|---|
| 第 33 条，参保人员就医费用 | 定点就医或已认定急诊、抢救任一项时，`classify` 保留原费用供其他条件审核。其余情形按本条排除。金额为任意自然数分，含零，不推算报销额。 | `excluded_iff`、`checkOtherConditions_iff` |
| 第 14 条第 1 款末句，提供结算的定点医疗机构 | `settlementBarred` 仅看接受结算服务的医疗机构是否非定点。急诊、抢救可并存，均不解除禁令。 | `settlementBarred_iff`、`exception_with_bar_iff` |
| 第 32 条，经办机构 | 定点医疗机构违规申报费用经审查核实，`agencyMustRefuse` 才标记本条不予支付。待核实或未发现违规均不推出应支付。 | `agencyMustRefuse_iff`、`exception_and_refusal_iff` |

急诊、抢救和违规核实均由外部认定。拟代结算本身不能证明已违规申报。本项不涉及第 14 条其他义务、第 33 条的政策咨询或具体报销程序。

## 残保金减免与缓缴申请上限（`CnLaw/Semantics/DisabilityFundRelief.lean`）

[《残疾人就业保障金征收使用管理办法》](https://www.mof.gov.cn/gkml/caizhengwengao/wg2015/201510wg/201602/t20160202_1662806.htm)（财税〔2015〕72号，第30条规定自2015年10月1日起施行）第17条第1、2款适用于用人单位。

- 第1款。`Facts` 分别记录不可抗力自然灾害或其他突发事件，以及是否已确认因该事由遭受重大直接经济损失。`unconfirmed_iff` 证明任一前提未确认时，两种申请都停在前提核验，金额再小也不能补足前提。
- 第2款。`check` 每次核验一项申请。减免以分为单位，最多为1年的保障金应缴额。缓缴按整月核验，最多6个月。`reduction_within_iff`、`reduction_over_iff` 和对应的 `deferral` 定理给出充要条件。`endpoints` 对两类事件和任意应缴额证明等号在内，分别多1分、1个月即超限。零值只作算术比较。

一年应缴额由外部核定，包括另行适用的[财政部公告2023年第8号](https://xj.mof.gov.cn/zcfagui/202310/t20231027_3913362.htm)第1至3项分档减缴及企业免征政策（2023年至2027年，在职职工30人及以下的企业免征）。本模型不推断优惠叠加顺序。省级财政部门规定的具体办法和审批结果另行核对，第17条第3款获批名单年度公告不参与上限判断。

## 事业单位多项处分的执行种类与期限（`CnLaw/Semantics/PublicInstitutionDiscipline.lean`）

[《事业单位工作人员处分规定》](https://zsgx.mohrss.gov.cn/zsgx/htmlDocument/2024-01-10/detail_49961.html)（人社部发〔2023〕58号，2023年11月6日发布，第45条规定自发布之日起施行）与[原暂行规定废止决定](https://www.moj.gov.cn/pub/sfbgw/flfggz/flfggzbmgz/202409/t20240905_505354.html)衔接。先按第42条核实旧案适用版本。仅纳入已确定应负纪律责任、适用本规定实体规则的在职非管理人员。第2条第2款将任免机关、事业单位对从事管理的人员给予处分的实体规则转至政务处分法第二、三章，程序、申诉等仍适用本规定。第14条已退休人员不再作出处分决定。

| 场景 | 执行规则与证明 |
|---|---|
| 第4、5、6条及第8条第1款，分别确定处分后 | `months` 将警告、记过、降低岗位等级分别映射到 6、12、24 个月。决定作出即生效，处分期从生效日起算。开除终止人事关系，无月数可加。空表、单项或范围外输入不进入同时合并（`simultaneous_none_iff`）。 |
| 同时同类，开除除外（兼第43条） | 单期为 m 个月、共 n 项时，两端均可取，范围为 [m, min(48, m × n)]（`same_kind`、`interval_bounds`）。两项以上降低岗位等级均为 24 至 48 个月，三项也不能直接定为 72 个月（`repeated_downgrade`、`three_downgrades`）。具体期限留待裁量。 |
| 同时异类或含开除 | 按第4条列举顺序由轻到重，仅返回最重种类。即使最重种类重复，也不在异类分支推定期限。含开除一律执行开除（`mixed`、`dismissal_controls`）。 |
| 第8条第2款，在受处分期间受到新处分 | `subsequent_exact` 将尚未执行的余期与已核定的新期限相加，满 48 个月即封顶。余 30 个月再受 24 个月处分，结果为 48 个月（`thirty_plus_downgrade`）。 |

仅处理准确的整月输入，不折算零散天数。余期须在 1 至 48 个月内，新期限可含已合并的结果，须在 6 至 48 个月内。范围外、开除或新期限不明时不计算（`subsequent_none_iff`）。零余期不推定第32条自动解除条件成立。模型不判定行为定性、第10条从重情节或第40、41条参照执行及部门具体办法的适用。

## 超龄用工报酬的货币实付、月度频率与最低工资（`CnLaw/Semantics/OveragePay.lean`）

[《超龄劳动者基本权益保障暂行规定》](https://www.cncaprc.gov.cn/xwllxw/771633.jhtml)（五部门令第56号，2026年5月10日公布）第2、23、24条。按本版自2026年7月1日起核验完整月份。外部核实境内用人单位招用超过法定退休年龄、受其劳动管理并从事其安排的有报酬劳动者，也包括符合规定提前退休后被招用的情形。弹性延迟退休期间另适用相关法律法规。限定无扣款、按月同口径的普通报酬，排除第16、17条涉及的代扣等情形。月份无效、施行前、范围不符或当地月最低工资缺失（以零表示）时，`check` 返回空（`accepted_iff`、`rejected_iff`）。

| 条文 | 核验事实与边界 | 定理 |
|---|---|---|
| 第10条 | 具体数额或计酬标准至少明确一项，支付周期、时间、方式均明确。另据协议或计酬标准核定当月应付，未知时保留空值 | `specified_iff`、`agreed_unassessed_iff` |
| 第11、12条 | 仅全月正常劳动时比较当地月最低工资。独立比较约定应付。只计截至核验时归属该月、实付本人的货币（整数分）。抵薪购物券等单列，未定价实物记为 `some 0`，无替代记为 `none`，额外福利不录入 | `minimum_unassessed_iff`、`minimum_met_iff`、`agreement_met_iff`、`substitute_never_credited` |
| 第12条 | 截至核验月，逐月记录连续完整支付月的货币付款次数，各月均须核实适用范围，含未付的零次。跨入施行前的序列返回空（`crossing_effective_month`）。每月均有付款才通过频率核验 | `monthly_iff`、`quarterly_settlement` |

2026年8月全月正常劳动，约定月薪3000元，当地月最低工资假设为2500元。一次支付本人2400元现金，另用600元购物券抵薪。最低工资差100元，约定报酬差600元，补600元即可同时补足（`august_vouchers`、`both_short`、`top_up_iff`）。若7至9月只在季末一次付清9000元，9月归属3000元，两项差额均为零，次数序列仍为 `[0, 0, 1]`。本模型不推断约定日是否逾期、克扣或拖欠事由、救济及处罚。

## 事业单位处分的新旧规定适用（`CnLaw/Semantics/InstitutionDisciplineTransition.lean`）

[《事业单位工作人员处分规定》](https://zsgx.mohrss.gov.cn/zsgx/htmlDocument/2024-01-10/detail_49961.html)（人社部发〔2023〕58号）第45条规定自发布之日起施行。[发布日期为2023年11月6日](https://www.bjcc.gov.cn/article/600373200.html)。`basis` 仅选择任免机关、事业单位给予事业单位工作人员处分的实体依据。

| 条文与案件事实 | 选择结果 | 全称证明 |
|---|---|---|
| 第2条第2款，从事管理的人员 | 转《中华人民共和国公职人员政务处分法》第二、三章。处分程序、申诉等仍适用本规定 | `managerial_route_iff` |
| 第2条第1款、第45条，其他工作人员在施行当日或以后发生的行为 | 本规定 | `publication_inclusive` |
| 第42条，其他工作人员施行前已结案 | 需复核或申诉时适用当时规定。两者均无时不启动本条选法 | `closed_then_iff`、`closed_no_request_iff` |
| 第42条，其他工作人员施行前的行为，施行时尚未结案 | 行为时认定违规违纪违法，且新规不再认定或处理较轻，才适用新规。行为时不认定，或两者均认定且处理相同或加重，均适用行为时规定 | `pending_new_iff`、`pending_old_iff` |

假设非管理人员施行前的行为按行为时规定应记过，新规仅警告，已核实新规处理较轻。施行时未结案适用新规；若施行前已结案、施行后才申请复核，仍适用当时规定（`lighter_pending_vs_closed_review`）。模型保留已结案分支的“当时”表述，不指定某一旧文件。行为时点、结案状态、行为定性及处理轻重均需另行核实，不判断跨期持续行为的归属或复核、申诉能否受理。

## 超龄用工争议的逐项处理

[《超龄劳动者基本权益保障暂行规定》](https://www.cncaprc.gov.cn/xwllxw/771633.jhtml)（五部门令第56号，2026年5月10日公布）第2、23、24条。[OverageDisputes](https://github.com/lean-cn-law/lean-cn-law/blob/main/CnLaw/Semantics/OverageDisputes.lean) 以2026年7月1日为第0日。境内单位招用超过法定退休年龄、受其劳动管理并从事其安排的有报酬劳动者，或符合规定提前退休后被招用者，由外部确认适用。施行前、适用未确认或处于国家规定的弹性延迟退休期间，模型不输出本规定的依据。第23条指向劳动合同法、事业单位人事管理条例等规定。

| 条款 | 每项请求单独核对 | 输出边界 |
| --- | --- | --- |
| 第19条第1、2款 | 本规定明确的劳动报酬、休息休假、劳动安全卫生、工伤保障争议依劳动争议调解仲裁法处理。其他事项可依法向人民法院起诉 | 未定性时保留未决。模型不判断后续诉权、受理或胜诉 |
| 第20条 | 已确认违反第9条第2款（加班）、第11条（提供正常劳动时的当地最低工资）或第12条（报酬支付）任一规定 | 可向人社行政部门投诉。监察依据为劳动合同法第85条第（一）至（三）项及劳动保障监察条例。仅有争议类别不足以推出违法 |
| 第21条 | 已确认违反安全生产法、职业病防治法等相关法律法规和规章 | 负有相应监管职责的部门应依法处理。该职责独立于第20条投诉依据 |

各违法标记只记录用人单位与该项相关且已核实的违法。第21条限于安全生产、职业病防治监管职责范围。未标记仅表示未据此得出肯定结论。一般定理 `per_claim` 保持输入顺序和逐项对应，`arrears_concurrent` 证明第12条欠酬违法与报酬争议并存时两个渠道均有依据。

## 住房公积金个人起缴时间和工资基数

[《住房公积金管理条例》](https://xzfg.moj.gov.cn/front/law/detail?LawID=1822)第16至18条，2026年8月10日第三次修订，[国务院令第844号](https://nkj.moa.gov.cn/zcjd/202608/t20260821_6486871.htm)自2026年9月20日起施行。[Lean 模型](../CnLaw/Semantics/HousingFund.lean)限第2条范围内已查明身份的在职职工个人常规缴存。

| 依据 | 计缴月份与基数 | 定理 |
|---|---|---|
| 第16条第1款 | 一般月份用本人上一年度月平均工资 | `regular_base` |
| 第17条第1款 | 新参加工作的第二个月起缴，首笔用第二个月工资 | `first_job` |
| 第17条第2款 | 自调入单位首次发薪之日起缴，首笔用发薪当月工资 | `transfer_payday` |

`assess` 用连续月序号和发薪事件表示起点。相同入职月下，调入者仅在当月发薪时起缴月更早。若且仅若次月首次发薪，两人在相同工资表下起缴月和基数均相同（`transfer_earlier_iff`、`same_month_and_base_iff`）。首次发薪事件及月份须已知。模型不推断日历日期、后续调基、第16条第2款单位缴存额或第19条汇缴期限。

第18条具体比例由住房公积金管理委员会拟订、本级政府审核、省级政府批准。输入已核定的个人比例与适用国家上限，均用基点表示。`amount` 检查5%至该上限（含两端），另以100%作为比例输入的防御性上界。工资用整数分，乘积以万分之一分表示。零基数、比例越界或上限无效返回 `none`，表示超出计算范围。见 `amount_none_iff`、`amount_some_iff`、`endpoints`、`zero_base` 和 `one_fen`。不处理地方基数调整、取整及第20条第2款获批降比或缓缴。

## 广东伤残职工户籍迁回原籍（`CnLaw/Semantics/GuangdongInjuryReturn.lean`）

[《广东省工伤保险条例》](https://rsj.gz.gov.cn/zcfg/flfg/content/post_9333933.html)第 29 条、第 64 条第 2 款。采用 2019 年 5 月 21 日修正本，[修正决定](https://www.szgm.gov.cn/szgm/132104/132207/132452/content/post_8481690.html)自 2019 年 7 月 1 日起施行。限于已确认适用该版本、由社会保险经办机构经办且伤残津贴可继续领取的情形。第 28 条待遇路径、第 37、38 条资格认证与停发、第 55 条单位支付责任及第 63 条适用范围均由外部核定。

- `assess` 核对同一次户籍迁移的两端。一级至四级伤残职工户籍从单位所在地迁回原籍，用人单位应发安家补助费，并按因公出差标准另行报销所需交通费、住宿费、行李搬运费和伙食补助费等。费用项目与金额按实际情况核定。仅搬家、迁移任一端不符或五至十级均不触发第 29 条，不据此否定其他待遇。等级超出 1–10 返回 `none`（`applies_iff`、`outside_iff`、`address_only`、`invalid_grade_iff`）。
- `schedule_choice` 证明经办机构可按标准每半年发一次津贴，也可沿用通常发放方式。发放频率不改变单位义务，模型不重算津贴。
- `payableFen` 以分计。省上年度职工月平均工资与用人单位所在地地级以上市同期标准相比，市标准更高才改用市标准，安家补助费为基数的六倍（`provincial_rate`、`higher_city_rate`）。任一数据缺失或为零时暂不计算金额，结合 `assess` 区分金额待核与本条不适用（`pending_iff`、`no_amount_iff`）。
- 四级职工符合迁户条件，省市标准同为 9,000 元，单位应付安家补助费 54,000 元。若市标准为 9,000.01 元，补助费为 54,000.06 元（`grade_four_return`、`city_one_fen_above`）。

## 广东领失业金期间生育津贴的参保时点与工资年度 (`CnLaw/Semantics/GuangdongMaternity.lean`)

### 适用范围

[广东省医保局《广东省职工生育保险经办规程》](https://www.gdwc.gov.cn/zjwcybj/gkmlpt/content/1/1923/post_1923298.html)（2024 年 5 月 20 日印发）第 32、33 条规定新规优先，自 2024 年 7 月 1 日起实施，有效期三年，试行版同时废止。模型限该版适用且生育月在 2024 年 7 月至 2027 年 6 月的广东个案。第 6 条第 2 款规定领金期间在职工医保参保地同步参加生育保险。依第 9 条第 1、2 款和[广东省三部门参保通知](https://www.yuexiu.gov.cn/ggfw/ztfw/hysy/sy/content/post_9322696.html)第一至三项（2022 年 12 月 4 日起实施，有效期五年），单位按时足额缴费或失业保险基金缴费的次月起享受待遇，停缴次月起停止。通知涉及的追溯补缴、出院或门诊就诊时间另行核实。

调用者须核实生育时身份、对应的一段连续缴费、适用地区和应付天数。新参保单位的缴费段须与首次参保年度一致，算例取当年 1 月缴费、2 月生育。月份偏移量从一月的 0 开始。仅有失业事实不足以选择领金分支。第 9 条所列未就业配偶、参加职工医保的灵活就业人员、因工致残一至四级且已办伤残退休手续的职工、享受职工医保待遇的退休人员按该版归入医疗费用分支。身份转换争议、境外人员特殊规则、手术与假期合并、超过 30 天的连续参保要求及发放程序均不在此核算。

### 工资与证明

第 21 条按生育时点选基数。领金人员取上述参保地上上年度指标。一般职工取所在单位上一自然年度各月缴费工资之和除以各月参保职工数之和。本年度新参保单位取已核定的本年度参保职工月平均工资。按整数分录入，除以 30 再乘天数，全程保留有理数分，不规定支付舍入。

`active_iff` 和 `allowance_some_iff` 刻画起止月与出金额的充要条件。`recipient_independent` 证明其他记录无关，`thirty_days` 证明在有效窗口及待遇期内 30 天金额等于基数。`allowance_none_iff` 覆盖版本或待遇期外、零天数与无可用基数。缺记录、零工资或零人次按防御性约定不出金额，`none` 不代表核定为零或一律无权。本题只验证计发规则。

## 广东停工留薪期内外死亡的待遇项目

[《广东省工伤保险条例》](https://rsj.gz.gov.cn/zcfg/flfg/content/post_9333933.html)第35条第1至3款、第64条第2款，按2019年5月21日修正文本核验。[修改决定](https://www.szgm.gov.cn/szgm/132104/132207/132452/content/post_8481690.html)自2019年7月1日起施行。施行前已受伤或患职业病、尚未完成工伤认定的，适用修改决定；此前已完成认定的，施行后发生的待遇适用修改决定。版本适用、伤残职工身份及停工留薪期起止由外部确认。

[模型](../CnLaw/Semantics/GuangdongInjuryDeath.lean)每次只核验一项依据。第1款以已确认因工死亡为前提。第2款要求伤残职工在期内因工伤导致死亡，两款均列丧葬补助金、供养亲属抚恤金和一次性工亡补助金。第3款只看期满后死亡的伤残职工是否为一级至四级，近亲属可以享受前两项。五级归入其他等级。某款不适用不排除其他依据。抚恤金仅指符合供养范围、生前主要生活来源及无劳动能力等条件者的项目，不核定资格、比例、总额上限分配或第4款年度调整。

[《广东省工伤保险业务规程》](https://www.shantou.gov.cn/stsshbxjj/zwgk/sbzc/gfxwj/content/post_2455534.html)（粤人社规〔2025〕21号，第210条规定自2025年7月1日起实施，有效期5年）第147条以工伤发生时的上年度核定前两款的两项一次性金额，期满后则对按月领取伤残津贴的一级至四级工伤职工按死亡时的上年度核定丧葬补助金。第149条规定，同时符合工伤和职工基本养老保险两套丧葬、抚恤待遇条件的，由近亲属择一。模型只列省条例项目，经办条件与竞合选择另核。下例假设两个基准年度的工资相同，跨年金额可以不同。

金额以分计。丧葬补助金取全省与用人单位所在地地级以上市上年度职工月平均工资较高值的6倍，一次性工亡补助金取上年度全国城镇居民人均可支配收入的20倍。所需事实不明则项目待核，统计值缺失或为零只令相应金额待核。后者是输入校验约定。省、市均为9000元、全国收入为50000元时，期内因工伤死亡的两项金额为54000元和100万元；三级期满后仅依第3款保留54000元丧葬补助金和合格亲属抚恤金。此为规则核验。[认领 #823](https://github.com/lean-cn-law/lean-cn-law/issues/823)

## 北京社保基金监督举报奖励（`CnLaw/Semantics/BeijingFundReward.lean`）

[《北京市社会保险基金监督举报奖励暂行办法》](https://rsj.beijing.gov.cn/xxgk/2024zcwj/202406/t20240617_3717271.html)（京人社督发〔2022〕50号，官网标为现行有效）第十二条。网页实施日期列为 2022-12-30，按第二十条正文自 2023-01-01 施行，原京劳社督发 2008 年第 101、109 号文件同时废止。

`assess` 限北京基本养老、失业、工伤保险基金。假定已核实第二条、第五至十一条的范围、排除情形和举报人资格，已查实并结案。负有相应监督职责者不适用，分别举报按受理顺序奖励首位，联名按一人额度。致损主体与举报人分开判断。损失及可能损失以分输入，已奖合计和输出以百分之一分计，不推定支付舍入方式。

- 第（一）至（三）项。单位低档全额 2%（最低 500 元），高档全额 4%，共同致损从单位标准。个人全额 10%（最低 200 元）。`floors` 给出最低额区间至 25000 元、2000 元（含），仅用于正损失。`crossing` 证明同等已奖额下，跨档严格增加当且仅当剩余额度大于低档计算额。
- [官方问答第六问](https://rsj.beijing.gov.cn/xxgk/2024zcjd/202406/t20240617_3717894.html)沿用“查实金额50万以下（含50万元）”和“查实金额50万元以上的”。`reading` 分列两项文义条件。若以上含本数，恰好 50 万元同时命中，`overlap_iff` 保留 1 万、2 万元两个候选各自受限后的结果。已奖达到 9 万元时金额相同，仍保留提示（`overlap_distinct_iff`）。仅作规则核验，不认定漏洞。
- 第（四）项。违法违规但尚无损失时，结合行为性质、可能损失等酌定。`no_loss_iff` 区分可能损失的 1% 参考值、一般上限 500 元和硬性余额，不自动发奖。
- 第十二条首段。`available_iff` 给出单笔和同一举报事项合计 10 万元限制下的最大可用额，余额不足最低额时仅表示上界。`cumulative` 对任意候选额序列证明逐次取上界后的累计额等于原已奖额加候选总额与 10 万元的较小值。此前已超限返回 `none`（`invalid_iff`），恰好用尽则余额为零。

## 公司法第八十八条的股权转让出资责任

[Lean 模型](../CnLaw/Semantics/CompanyEquityTransfer.lean) · [库内原文](../corpus/company_law.md#L483-L485)

[《中华人民共和国公司法》](https://jiangsu.chinatax.gov.cn/art/2023/12/29/art_23636_979.html)于 2023 年 12 月 29 日修订，依第二百六十六条自 2024 年 7 月 1 日起施行。依据[法释〔2024〕7号](https://www.court.gov.cn/fabu/xiangqing/436481.html)第一条及[法释〔2024〕15号](https://www.court.gov.cn/zixun/xiangqing/450831.html)（2024 年 12 月 24 日施行），以转让行为发生日划界。后者专就第八十八条第一款明确不溯及，前者第四条第一项与批复不一致的部分不再适用。模型只处理施行日及以后有限责任公司单次转让的一笔出资，排除加速到期和失权。

向 `assess` 传入经校验的 `DatedReference.Day`（YYYYMMDD）及整数分。第一款的 `unmatured none` 表示在转让时观察，`unmatured (some n)` 表示已到期，转让后至届期新增缴款为 n 分（可为零）。第二款按转让时已缴额或实际价额计算。

- `rejected_iff` 列出全部拒绝条件。施行前、零认缴、超额计入或既存瑕疵却无缺口均返回外层 `none`。有效输入恰好缴足时返回 `satisfied`。
- `before_deadline`、`supplementary_iff`、`defect_orders` 和 `exclusive_orders` 核对缴纳义务和顺位。正缺口下，已有届期缴款结果的第一款与第二款两类责任互斥且穷尽。
- `conservation` 证明每个成功结果的金额等于剩余缺口，不超过转让时余额。该金额与转让时已计入额、其后按期新增额之和恰等于认缴额。

## 行政行为的撤销、确认违法与确认无效

[《中华人民共和国行政诉讼法》](https://ipc.court.gov.cn/zh-cn/news/view-396.html)（2017 年第二次修正，7 月 1 日起施行）第 70、74、75 条与[最高法适用解释](https://www.court.gov.cn/fabu/xiangqing/80342.html)（法释〔2018〕1 号，2018 年 2 月 8 日起施行）第 94、96、99、162 条。全国库 `Procedural.S002` 已有条文和 Norm IR。[AdministrativeJudgment.lean](../CnLaw/Semantics/AdministrativeJudgment.lean) 复用 `RulePair.Rule.active`，对法院已认定的事实作规则核验。

仅讨论已进入实体审理、原行为仍有可撤销内容且排除第 77 条变更等特别路径的案件。第 74 条第 2 款的无可撤销内容、改变原行为后仍求确认违法、判决履行已无意义等情形另行处理。解释第 162 条排除对 2015 年 5 月 1 日前作出的行为提起确认无效之诉。模型不计算起诉期限，不选择撤销范围、重作、补救或赔偿。

| 法源 | 输入与定理 |
| --- | --- |
| 第 75 条、解释第 94、99 条 | `invalid_iff` 覆盖无行政主体资格、减损权利或增加义务而无法律规范依据、内容客观不能实施及其他重大且明显违法。请求确认无效或请求撤销均确认无效。若未认定无效，`failed_request` 区分释明后及时改求撤销、逾期改求撤销和拒绝变更，分别继续审理、裁定驳回起诉和判决驳回诉讼请求。 |
| 第 70 条、第 74 条第 1 款第 1 项 | 以下仅讨论排除无效事由后进入撤销审查的情形。`outside_iff` 在六项事由均缺时退出本规则。`major_harm_iff` 证明即使撤销会给国家利益或社会公共利益造成重大损害，仍须有撤销事由才能在此确认违法不撤销。无此损害时，主要证据不足、适用法律法规错误、超越职权、滥用职权或明显不当中任一独立撤销事由均不受程序例外抵消（`independent_ground`）。 |
| 第 70 条第 3 项、第 74 条第 1 款第 2 项、解释第 96 条 | 仅有程序违法且无上述重大损害时，`procedural_iff` 与 `annul_iff` 给出互补条件。处理期限、通知送达或其他程序瑕疵须属轻微情形，且未实质损害听证、陈述、申辩等重要程序权，才满足模型的轻微性判断（`substantial_damage`）。还须对原告权利无实际影响。 |

## 赠与撤销的主体、期间和返还请求

[《中华人民共和国民法典》](https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_20cf1a2e1b854924b5caa744c8045d1f.html)（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）。[GiftRevocation](../CnLaw/Semantics/GiftRevocation.lean) 每次核验一个主体就一个事由的行使。多个事由分别核验，各自起算。

| 条款 | 核验规则 | 定理 |
| --- | --- | --- |
| 第 658 条两款 | 赠与人可在权利转移前任意撤销。公证或依法不得撤销的救灾、扶贫、助残等公益、道德义务性质赠与除外。交付与权利转移分别认定。 | `atWill_iff`、`excluded_atWill` |
| 第 663 条第 1 款第 1 至 3 项、第 2 款 | 受赠人严重侵害赠与人或者其近亲属的合法权益，对赠与人有扶养义务而不履行，或不履行赠与合同约定的义务，赠与人适用一年期间。 | `oneYear_iff`、`statutory_iff` |
| 第 664 条两款 | 按相应身份配对，受赠人违法行为致赠与人死亡时核验继承人，致其丧失民事行为能力时核验法定代理人，均为六个月。 | `sixMonths_iff`、`statutory_survives` |
| 第 199、200 至 204 条及第 663、664 条第 2 款 | 取该权利人对该事由首次知道或应知的较早日。起日不计入期间，事由已具备时可当日行使。按公历对应日或月末日计算，加入已核实的法定休假日顺延，复用 CivilTimeLimits.afterCutoff。末日截止时刻仍可行使，届满后该项权利消灭，不套用诉讼时效中止、中断和延长。 | `anchor_single_or_known_first`、`earlier_shouldKnow`、`timely_iff`、`last_day`、`expired`、`calendar_examples` |
| 第 665 条 | 撤销权人实际有效撤销后可向受赠人请求返还赠与的财产。 | `return_iff`、`notarized_heir_example` |

适用通常期间规则。单侧日期缺省须已排除该侧更早起算。法定期间缺起点、行使早于起点、顺延天数未知或末日缺截止时刻比较时保留未决（`missing_anchor`、`reversed_dates`、`missing_extension`、`last_day`）。身份及行使资格、违法因果关系、事由成立、同日先后、撤销表示及其生效要件由外部核实。模型只判断返还请求依据，不判断实际可返还财产、执行或特别规则。

## 行政诉讼期间停止执行（`CnLaw/Semantics/AdministrativeLitigationStay.lean`）

[《中华人民共和国行政诉讼法》第五十六条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_ba3b20d736d14aeeb1ace665f0f51a21.html)（2017 年修正，修正决定自 2017-07-01 施行）第 1 款以诉讼期间不停止行政行为的执行为原则。`mustStay_iff` 列出四项可并存的裁定停执事由。

1. 被告认为需要停止执行。
2. 原告或利害关系人申请，法院认为执行会造成难以弥补的损失，且停执对国家利益、社会公共利益均无损害。
3. 法院认为执行会给国家利益或社会公共利益造成重大损害。
4. 适用的法律或法规规定停止执行。

`independent_suffices` 证明第（一）（三）（四）项中任一项成立即足够。`application_changes_result_iff` 证明从无人申请变为有人申请，恰在其余三项均不成立且第（二）项的法院判断全部具备时改变结果。模型接收这些判断，不衡量损害程度。

依 `noStay_iff`，仅原告申请，法院认为执行会造成难以弥补的损失，但停执损害社会公共利益，且无其他事由时，仍不停止执行。反之，即使无人申请，法院认为执行会给社会公共利益造成重大损害即应裁定停执。

[最高法适用行政诉讼法的解释](https://www.court.gov.cn/zixun/xiangqing/80342.html)（2018-02-08 施行）第 101 条第 1 款第（七）项明确停执或驳回停执申请适用裁定。默认不停止执行不代表已有裁定。依第 56 条第 2 款，`review_iff` 和 `no_repeat_review` 按同一当事人、同一裁定计次，对停执或不停止执行裁定不服均可申请复议一次。模型不推断复议结果或复议期间的执行效力。

### 有限责任公司股权转让中的优先购买权

[《公司法》第八十四、八十五条](https://jiangsu.chinatax.gov.cn/art/2023/12/29/art_23636_979.html)（2023 年修订，2024 年 7 月 1 日起施行） · [库内原文](../corpus/company_law.md#L469) · [Lean 模型](../CnLaw/Semantics/CompanyEquityPreemption.lean)

| 场景 | 模型如何处理 | 证明 |
|---|---|---|
| 股东之间转让全部或部分股权 | 默认允许。内部或自愿对外转让有适用的章程特约时，转按章程处理 | `internal_default`、`charter_controls` |
| 自愿对外转让，适用法定规则 | 逐人核实书面通知载明数量、价格、支付方式、期限等事项及接收事实。同等条件下期内行权才纳入分配。自接到书面通知之日起，满 30 日仍未答复才视为放弃 | `notice_complete_iff`、`incomplete_notice`、`qualified_iff`、`silence_before_expiry`、`ordinary_waiver_iff` |
| 法院依法强制执行转股 | 核对法院通知公司和全体股东。自法院通知之日起满 20 日未在同等条件下行权，视为放弃。仅答复不足以行权。模型只判定个人状态 | `court_notice_iff`、`court_qualified_iff`、`enforcement_open`、`enforcement_timely`、`enforcement_waiver_iff` |

普通对外转让中，假定交易继续、行权人愿按同等条件承购全部待转股权。仅一人行权时可买全部。多人先协商，协商不成时，每人可买数量等于转让数量乘以本人转让时出资额，再除以全体行权人当时的出资总额。转让 90 份，两人出资比为 1 比 2，均及时行权且协商不成时分别可买 30、60 份。若第二人全期未答复，第一人可买 90 份。`proportional`、`conserved` 和 `nonbuyer_irrelevant` 分别证明该比例、精确有理数总量守恒及任一未行权人出资变化不影响结果。

输入按完整的其他股东名册一人一项，输出按行权人在册顺序排列。日数为已届满的法定日数，答复和行权记录仅含截至观察时点的期内事实。送达、期间计算、同等条件和出资口径由外部核定。通知待核、尚可答复、答复含义未明或尝试行权条件不符时，普通分配暂缓。零转让量或比例分配中有零权重也暂停计算（`blocked`、`zero_weight`）。这些保护措施不判定权利消灭或交易效力。

## 诉前财产保全的担保与后续程序（`CnLaw/Semantics/PreActionPreservation.lean`）

[《中华人民共和国民事诉讼法》第104条](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5220330/content.html)（2023 年修正，[2024 年 1 月 1 日起施行](https://www.court.gov.cn/xinshidai/xiangqing/410562.html)）。限利害关系人在起诉或申请仲裁前，因情况紧急、不立即申请保全将使其合法权益受到难以弥补的损害，向有管辖权的法院申请且法院已接受的普通财产保全。依[最高法《关于人民法院办理财产保全案件若干问题的规定》](https://www.court.gov.cn/fabu/xiangqing/282661.html)（2020 年修正）第28条排除海事请求保全。

- 第1款的 `securityDecision` 以已核实的担保事实为输入。不提供担保应裁定驳回，已提供仅通过这一项审查。担保数额及其裁量另行认定。第2款要求接受申请后四十八小时内裁定，裁定采取措施的应立即开始执行。`assess` 仅用于已实际采取措施的案件，不评价上述履职时效。
- 第3款的 `lag_invariant` 证明，固定实际采取日、末日调整、观察日及两条路径的记录，改变接受日至采取日的间隔不影响结果。第85条下用连续序日计算，采取日不计入三十日，`extra` 为已核实的末日法定休假顺延天数。按日终观察，输入措施后首次依法起诉和首次依法申请仲裁的日期（同日须另核先后），`none` 表示确认截至当日未发生。观察早于措施、记录早于措施或晚于观察均返回无效。交邮及在途影响须先核定，排除第86条耽误期限申请顺延等特别情形。
- 以接受日为第0日，第1日采取措施且末日无需顺延。第30日日终两路皆无仍在期限内，第31日是法定第30日，当日申请仲裁即可排除本项解除。若届满仍未依法启动任一路径，法院应解除，迟至第32日申请不改变这一判断。`timely_either` 与 `lift_iff` 分别证明任一路径及时的效果及届满时应解除的充要条件。另参上述规定第17、23条，措施自动转化、申请人申请解除的义务及其他解除事由均另论。本项只核验规则。

## 民事二审独任审理与转合议庭

[民事诉讼法（2023 年修正，2024 年 1 月 1 日起施行）](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5220330/content.html) · [专题说明](https://github.com/lean-cn-law/lean-cn-law/blob/main/docs/civil-appeal-panel.md) · `CnLaw/Semantics/CivilAppealPanel.lean`

| 条款 | 建模范围 | 证明 |
| --- | --- | --- |
| 第四十一条第二款 | 已合法进入二审的案件，中院独任许可与来源限制 | `permission_iff`、`source_switch` |
| 第四十二条第一至六项 | 任一禁止事由优先，群体性纠纷还需判断社会稳定风险 | `any_bar_denies`、`group_boundary`、`denial_iff`、`pending_iff` |
| 第四十三条两款 | 审中发现、异议审查及裁定 | `discovery_requires_transfer`、`objection_duties`、`transfer_iff` |

## 未成年人附条件不起诉的准入与考验期终局

[刑事诉讼法第 282–284 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_48b3b0c3f954448e996602a71fc6f878.html)（2018 年 10 月 26 日修正施行）与[人民检察院刑事诉讼规则第 469–480 条](https://www.dali.jcy.gov.cn/jwgk/jwzn/202008/P020200825644822944870.pdf#page=65)（2019 年 12 月 30 日施行）共同限定[模型](../CnLaw/Semantics/JuvenileConditionalNonprosecution.lean)的范围。

- **准入**。第 282 条第 1 款和规则第 469 条对应 `permission_iff`。未成年人涉嫌刑法分则第四至六章犯罪，初审符合起诉条件且有悔罪表现。预测刑罚为较轻刑种或不超过一年的普通有期徒刑。后者按[刑法第 45 条](../corpus/criminal_law_general.md)取 6 至 12 个月，排除第 50、69 条特殊情形。决定前须听取公安机关、被害人、本人、法定代理人及辩护人的意见并制作笔录附卷。手续未齐时暂不能作出该决定，齐备后仍有裁量。
- **共同意见**。只处理本人和法定代理人意见一致的情形。第 282 条第 3 款与规则第 470 条对应 `objection_iff` 和 `innocence`。双方仍反对该处理方式时应起诉，无罪辩解经审查成立时应不起诉。仅反对条件或考验期、起诉决定前已撤回异议均保留裁量。第 282 条第 2 款及规则第 472、478 条的救济程序另行处理。
- **已作出决定后**。第 283 条第 2 款和规则第 473 条对应 `invalid_iff`。从决定日起按月分段，6 至 12 个月含两端。首月编号 0，已满月数为 `elapsed`。日历边界由外部核定，当月只录入截至观察时已发生的事实。第 283 条的监督、管教和遵守义务由外部认定履行情况。
- **终局**。第 284 条和规则第 479、480 条对应 `revoke_iff`、`observing_iff`、`expiry_iff`。期内实施新罪、期内发现决定前另有需追诉的犯罪，或期内治安管理、监督管理任一类违规造成严重后果或达到多次，均须撤销并公诉。多次由外部按类别认定。无触发事由时继续考察，期满应不起诉。规则第 477 条的报请检察长决定和不起诉前听取被害人意见仍须履行。模型给出应有结果，不判断手续是否已经履行。

## 未成年人犯罪记录封存、前科报告与依法查询

[刑事诉讼法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_48b3b0c3f954448e996602a71fc6f878.html)（2018 年 10 月 26 日修正施行）第 286 条两款分别规定封存和提供限制。[刑法](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023 年修正，2024 年 3 月 1 日起施行）第 99 条明确以下包括本数，第 100 条两款规定入伍、就业时的如实报告义务及豁免。仅刑法三处款位由 `criminal_sources` 在核心语料中核验。

`CnLaw/Semantics/JuvenileRecord.lean` 的 `assess` 接受犯罪与判决时的周岁、单罪生效有期徒刑的宣告月数和查询请求。零月或判决年龄小于犯罪年龄返回 `none`（`rejected_iff`）。对所有其余输入，`protections_iff` 和 `report_required_iff` 证明封存与免报告同步，恰限犯罪时未满 18 周岁且不超过 60 个月。`one_month_transition_iff` 刻画唯一的加一月转换点，`judgment_age_irrelevant` 排除判决年龄影响，`boundaries` 对照 17/19 岁的 60、61 个月与犯罪时 18 岁。正整月是阈值比较域，定罪、刑责年龄及刑法第 45 条刑期合法性另行审查。

[两高两部《关于未成年人犯罪记录封存的实施办法》](https://www.moj.gov.cn/pub/sfbgwapp/zwgk/tzggApp/202205/t20220530_456107.html)（2022 年 5 月 30 日施行）第 4、9、11、15–19 条限定适用范围。假定应封存的已完成封存。司法办案或有关单位依国家规定查询，须书面申请并经审核，许可结果由外部给定。`confidential_query_iff` 与 `withhold_iff` 区分获准后限用途、范围并须保密的查询和无依据或尚未获准时不得提供。许可还须告知保密要求、签署保密承诺书，不等于开放全卷。未触发封存时 `outsideSealingRule` 不判断一般查询权限。

排除跨 18 周岁的多行为、再审改判、漏罪或新罪。本人或法定代理人申请无犯罪记录证明、涉嫌再次犯罪接受调查时的供述、司法机关开展重新犯罪预防工作的查询另按办法处理，均不编码为 `noGround`。

## 《行政处罚法》第 30、31 条的年龄与能力规则

`CnLaw/Semantics/AdministrativePenaltyCapacity.lean` 对照[2021 年修订文本](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html)（第 86 条规定自 2021 年 7 月 15 日施行）。`assess` 接受违法行为发生时已认定的周岁和 `State`。假定无特别规定，其他处罚要件具备，排除第 32、33 条等独立事由。能力分级只用于精神病人、智力残疾人，间歇性精神病人在精神正常时单列。

| 条文 | 交叉适用口径 | 充要条件证明 |
| --- | --- | --- |
| 第 30 条前段、第 31 条第一句 | 未满 14 周岁，或法定主体不能辨认或不能控制自己行为，均不罚 | `noPenalty_iff` |
| 第 30 条后段 | 已满 14 未满 18 周岁且不属上述不罚情形，应当从轻或者减轻 | `mustLessen_iff` |
| 第 31 条第三句 | 已满 18 周岁，法定主体至少一项能力部分受损且两项均未完全丧失，可以从轻或者减轻 | `mayLessen_iff` |
| 第 31 条第二句 | 已满 18 周岁的间歇性精神病人在精神正常时应罚 | `mustPenalize_iff` |
| 两条的适用边界 | 其余成年人（第 31 条主体之外，或两项能力均完好且非上述精神正常期分支），两条未决定处罚 | `noRule_iff` |

两条未明列交叉顺序。模型先排除不罚，再判断处罚轻重，精神正常期的应罚规定仍受年龄规则约束。`age_capacity_boundaries` 固定 13、14、17、18 周岁算例。监护人管教、看管和治疗命令及具体处罚幅度另行处理。

## 公司强制注销的异议与重启

[公司法第 241 条](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html)（2023 年修订，2024 年 7 月 1 日施行）与[强制注销公司登记制度实施办法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2025/art_696b5a2d68c44a058d0ff9c3eac7bc95.html)（市场监管总局令第 105 号，2025 年 10 月 10 日施行）。[Lean 证明](https://github.com/lean-cn-law/lean-cn-law/blob/main/CnLaw/Semantics/CompanyDeregistration.lean)

| 条款 | 可执行判断与边界 |
| --- | --- |
| 办法第 2、3、20 条 | 自吊销营业执照、责令关闭或被撤销起满三年未申请注销，登记机关可以启动。法律、行政法规或国务院决定规定注销前须经批准的公司排除在外。拟强制注销时应通过国家企业信用信息公示系统公告并记于公司名下。90 日满足公司法至少 60 日的下限。 |
| 第 4、5 条 | 只处理一件异议，外部核实相关部门、债权人或其他利害关系人的身份，公示系统或书面渠道，以及理由与材料。第 1 至 90 日均可提出。自收到申请起 7 个工作日内形式审查。材料不齐或形式不符且机关认为需要补正时，一次性告知补正材料和期限。待审或待补正均阻断制书。成立应终止程序，不成立应说明理由并书面告知。 |
| 第 6 条 | 终止后公司应及时清算并依法申请注销。`mayStart` 按最新程序历史判断，历史不明不放行。重启只取本办法下的终止日，满三年仍未申请才可再次启动。 |
| 第 7 条 | 按公告届满且无异议或届满且异议不成立进入制书阶段，10 个工作日内制作决定书，参照民事诉讼法送达。因通过登记的住所或经营场所无法联系被列入经营异常名录的，可以通过公示系统公告送达，发出公告经过 30 日视为送达。 |
| 第 9 条、公司法第 241 条第 2 款 | 实际强制注销登记之日公司终止，原公司股东与清算义务人各自已有责任保持不变。 |

分阶段核验，假定前序程序合法。日期键、各起点至评估日的完整日历月数、已过公告日数和工作日数由外部核定。第 7 条没有单列异议不成立的计时公式，本模型按公告届满与不成立认定两者均已具备时核定制书起点。逾期不推定审查结果。公告及决定书内容、材料真伪、名称管理、分公司参照适用与注销后恢复登记另行核实。
