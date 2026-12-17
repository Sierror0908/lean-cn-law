---

## 出境入境管理法第58–64条：盘问、拘留审查、限制活动范围、遣送出境与羁押

《中华人民共和国出境入境管理法》（`cn_04_058`）2012-06-30 通过，2013-07-01 施行，现行有效。官方公开来源：[国家法律法规数据库](https://flk.npc.gov.cn/)（核对日期 2026-12-15）。本专题只使用任务提供的现行文本第58–64条。[Lean 模块](../../../CnLaw/Semantics/Administrative/EntryExit/DetentionAndRepatriation.lean)的定理前缀为 `CnLaw.Semantics.EntryExit`。

以“单次措施、单个主体、单一时点”为单位记录事实。事实三值分别为已证实、已否定和未核定；未知事实不推定为已满足或已违反。期限以日计，二十四小时以小时计；一年按完整年数比较。主体身份、措施类别、批准、查清日期和实际羁押场所均须外部核定。

| 条款 | 判断与边界 | 公开定理 |
|---|---|---|
| 第58条 | 五类措施的共同实施主体为县级以上地方人民政府公安机关或者出入境边防检查机关，两类择一；不判断具体机关管辖权或个案授权。 | `implementationAuthority_iff` |
| 第59条第1款 | 涉嫌违反出境入境管理可当场盘问；已经当场盘问并具有非法出境入境、协助非法出境入境、外国人非法居留或就业、危害国家安全和利益等四项嫌疑之一，才可继续盘问。四项逐项列明，任一成立即可。 | `inquiryGrounds_iff`、`questioningRoute_iff` |
| 第60条第1款 | 外国人具有第59条第1款情形之一，经当场或者继续盘问后嫌疑仍未排除，且需要进一步调查，才可拘留审查。 | `mayDetainReview_iff` |
| 第60条第2款 | 须出示拘留审查决定书，并在二十四小时内询问；发现不应当拘留审查的，立即解除。第二十四小时含本数，第二十五小时越界；询问时距未核定保留未定。 | `detentionProcedure_spec`、`releaseCompliance_iff` |
| 第60条第3款 | 一般上限三十日；案情复杂并经上一级地方人民政府公安机关或者出入境边防检查机关批准，延长至六十日，六十日为延长后的总上限。国籍、身份不明者自查清之日起算。三十日、六十日均含本数，次日越界。已起算案件统一受六十日硬上限约束：已计入日数不超过三十日时确定在限内，超过六十日时确定越界；只有延长资格未核定且已计入日数在三十一日至六十日之间时才因上限具体取值待核而保留未定（需与“是否已经超限待核”区分）。 | `detentionClock_limit30`、`detentionClock_limit60`、`detentionClock_countedKnown`、`detentionClock_countedUnknown`、`detentionClock_withinThirty`、`detentionClock_withinSixty`、`detentionClock_thirtyBoundary`、`detentionClock_sixtyBoundary`、`detentionClock_hardCap60`、`detentionClock_withinThirtyAlways`、`detentionClock_unknownApproval_band`、`detentionClock_unknownIdentity` |
| 第61条第1款 | 四类情形之一的外国人，不适用拘留审查，可以限制其活动范围：严重疾病、怀孕或哺乳自己不满一周岁婴儿、未满十六周岁或已满七十周岁、不宜适用拘留审查的其他情形。第四项为开放兜底，仍须外部认定。 | `restrictionGrounds_iff`、`restrictionDecision_iff` |
| 第61条第2款 | 被限制活动范围人员须按要求接受审查；未经公安机关批准不得离开限定区域；期限不超过六十日，身份不明者自查清之日起算。第六十日含本数，第六十一日越界。 | `restrictionAreaCompliance_iff`、`restrictionWithinSixty`、`restrictionSixtyBoundary`、`restrictionUnknownIdentity` |
| 第62条第1款 | 外国人具有四项情形之一，可以遣送出境：限期出境未在规定期限离境、有不准入境情形、非法居留或非法就业、违反本法或者其他法律、行政法规需要遣送出境。第四项为开放转致。 | `repatriationGrounds_iff`、`foreignerRepatriation_iff` |
| 第62条第2款 | 其他境外人员有前款四项情形之一，可以依法遣送出境；主体类别与前款情形分别核实。 | `otherOverseasRepatriation_iff` |
| 第62条第3款 | 被遣送出境人员自遣送出境之日起一至五年内不准入境；一年和五年均为合法年限端点，零年和六年越界。年限届满当日不再处于该期间。 | `entryBan_duration_iff`、`entryBan_endpoints`、`entryBan_activeBoundary` |
| 第63条 | 被拘留审查或者被决定遣送出境但不能立即执行的人员，应当羁押在拘留所或者遣返场所，二者择一。该条字面只写场所，未写出遣送前羁押的期限上限或复查周期；模型把场所义务与“本条明文是否写出期限或复查周期”分开记录。 | `custodyPlaceDuty_iff`、`custodyTerms_noStatedLimit` |
| 第64条第1款 | 外国人对继续盘问、拘留审查、限制活动范围、遣送出境四类措施不服，可以依法申请行政复议，该复议决定为最终决定。 | `foreignerReconsideration_iff`、`foreignerReconsideration_final` |
| 第64条第2款 | 其他境外人员仅对遣送出境措施不服申请行政复议时，适用前款终局规定；不扩及继续盘问、拘留审查或限制活动范围。 | `otherOverseasReconsideration_iff`、`otherOverseasReconsideration_final` |

### 合成回归

固定其他事实，只改变一个条件：询问时距二十四小时通过、二十五小时不通过；一般拘留审查三十日通过、三十一日不通过；复杂且经批准延长后六十日通过、六十一日不通过；限制活动范围六十日通过、六十一日不通过；不准入境年限一年和五年通过，零年和六年不通过；个人实际已超过遣送前九十日不改变第63条“本条未写期限”的记录。身份不明且尚未查清时，第60条第3款和第61条第2款不产生确定日数结论，而不是自动认定超期或未超期。延长批准未核定而案情复杂的回归：第三十日为在限内、第三十一日与第六十日为待核、第六十一日为越界；批准与否均不改变第六十一日越界和第三十日未超限的结论。

### 第63条待法学复核事项

统一缺陷账本线索 `2ab6e49cd826` 指向第60、62、63条：第60条对拘留审查设三十日/六十日上限，第61条对限制活动范围设六十日上限，但第63条对被决定遣送出境但不能立即执行人员的羁押未在本条写出期限上限、复查机制或期限届满后的处理。本模块只做如下分层记录（全国语义覆盖中的现行规则登记不包含下列研究性假设）：

- `custodyTerms_noStatedLimit` 证明第63条字面文本在触发遣送前羁押时只产生拘留所或者遣返场所的场所指向，`maxDaysStated` 与 `reviewIntervalDaysStated` 均为 `none`。这是“本条明文是否写出”的记录，不是“其他法律、行政法规没有规定”的结论。
- 研究性对照 `ProposedCustodySafeguard`（最长六十日、每三十日复查）以 `legal_auxiliary` 标明，仅用于展示修法或解释对照，非现行明文，不进入现行规则。
- 该线索的最终定性（`legislativeDefect`、`interpretiveGap` 或 `constructiveLeave`）以及是否由其他配套规范填补，待法学复核；本模块不将其认定为新增缺陷，`build_defect_ledger` 扫描本模块应无新增条目。
- 第60条身份不明起算已有全国审计发现 `8e4fe227e627`；本模块只做正面期限与起算模型，不重复该发现的缺陷定性。

### 未建模边界

《人民警察法》上的当场盘问和继续盘问具体程序、《治安管理处罚法》上的传唤程序、行政复议的申请期限、复议机关和审理程序、签证与口岸检查、具体不准入境情形的实体依据、其他境外人员的身份分类、疾病严重程度、年龄与怀孕哺乳事实、批准机关的具体层级和形式、实际日期与日数计算、第62条第3款个案在一年至五年区间内确定的具体年限，均未展开。第63条的调查性对照不是现行法规则。
