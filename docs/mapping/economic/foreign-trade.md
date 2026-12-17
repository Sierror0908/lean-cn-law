---

## 对外贸易法 · 国营贸易、涉外反制措施与法律责任

[全国人大官网公布的《中华人民共和国对外贸易法》](http://www.npc.gov.cn/npc/c2/c30834/202512/t20251227_450709.html)（2025-12-27 第十四届全国人大常委会第十九次会议修订通过，中华人民共和国主席令第六十七号公布，2026-03-01 施行，`cn_05_020`）。所引全部条款逐字核对自全国人大官网发布文本，并与仓库固定镜像 `lexifina/china-law@8cfb75cf` 逐条比对，两者无异文。

新模块 `CnLaw.Semantics.Economic.ForeignTrade.RestrictionsAndLiability`，定理命名空间 `CnLaw.Semantics.Economic.ForeignTrade`。金额统一以整数分（`Nat`）计量，拟定禁业期限以整月（`Nat`，1 年 = 12 个月）计量，外部事实与上位法覆盖状态采用三值 `FactStatus`（成立、否定、未定）。第71条和第73条第3款以审查日减去外部核定的三年届满日计算日差。日差未核定时，需校验期限的措施保持未定，其他必要条件已否定时优先判否。

| 条款 | 核验问题与边界 | 定理 |
| --- | --- | --- |
| 第82条 | 中华人民共和国的单独关税区不适用本法；归属未定时保持未定。 | `art82_applicable_iff`、`art82_separate_customs_boundary` |
| 第13条第1、3款 | 国营贸易管理货物须同时核对经授权主体及“国家允许部分数量由非授权企业经营”的但书例外；构成违反时触发海关不予放行。 | `art13_stateTradingBreach_iff`、`art13_quota_exception_changes_outcome`、`art13p3_customsRefusal_iff` |
| 第40条第1、2款 | 第1款仅针对境外个人、组织且须具备三项法定情形之一（境内主体排除）；第2款反规避禁令面向任何个人、组织，涵盖六类明列服务及其他支持、协助、便利，并以生效措施与规避关联为前提。 | `art40p1_trigger_iff`、`art40p1_domestic_subject_excluded`、`art40p2_evasion_iff`、`art40p2_requires_measure_and_evasion`、`prohibition_months_art40p1_unspecified` |
| 第71条 | 未经授权擅自进出口国营贸易货物“可以处”50万元以下罚款（0 分至 50,000,000 分在内，50,000,001 分越界）；情节严重且行政处罚决定生效后，可在三年内不受理申请（含届满日，次日越界）。逾期后，若三年仅限定不受理，仍可撤销其他国营贸易授权；若同时限定两项措施，则不可撤销。 | `art71_fineCap_iff`、`art71_fineCap_edges`、`art71_seriousMeasure_iff`、`art71_seriousMeasure_day_boundary`、`art71_revocation_divergence` |
| 第72条（补登记） | [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 已在 `CnLaw.Semantics.Administrative.FixedFines.Economic` 中核验自由进出口技术合同未备案且拒不改正的必处罚款（1 至 5,000,000 分，0 分为漏罚），此前未在覆盖分片登记，本次补登记。 | `CnLaw.Semantics.FixedFine.TradeFiling.admissible_iff`、`edges1` |
| 第73、74、75、76条（转致与罚款档） | 第73条第1款货物违法全归海关依法处理处罚，不进入本法兜底罚款；第73条第2款、第74条第1款仅“法律、行政法规”优先转致，第76条第1款扩大至“法律、行政法规、部门规章”优先转致；三条共用兜底罚款在 50 万元（50,000,000 分）处上下档连续相接且单调无倒挂，但 49,999,999 分至 50,000,000 分时罚款上限由 50,000,000 分跃升至 250,000,000 分（+200,000,000 分）。 | `fallback_goods_never_applies`、`fallback_tech_service_iff`、`fallback_art76_iff`、`fallback_dept_rule_asymmetry`、`fallback_unverified_preemption_pending`、`fallbackFine_below_iff`、`fallbackFine_atOrAbove_iff`、`fallbackFine_threshold_step`、`fallbackFine_bounds_monotone` |
| 第73条第3款、第74条第2款、第75条第2款、第76条第2款（从业限制与禁业期限） | 均以对应前款行政处罚决定生效或刑事处罚判决生效为前提；第73条第3款另允许三年内不受理配额/许可证申请（含届满日，次日越界）；第73、74、75条禁业为 1 至 3 年（12–36 个月），第76条加重为 1 至 5 年（12–60 个月，37–60 个月仅在第76条合法）。 | `prohibition_months_art73_74_75_iff`、`prohibition_months_art76_iff`、`prohibition_months_art76_strictly_wider`、`art73_quota_refusal_iff`、`art73_quota_refusal_day_boundary`、`art74_prohibition_iff`、`art75_prohibition_iff`、`art76_prohibition_iff` |
| 第77条 | 仅依第40条第1款及第73至76条“被禁止”从事有关对外贸易活动且“在禁止期限内”，触发海关不予办理报关验放及人民银行、外汇管理部门、金融机构不予办理结售汇与收付汇、跨境人民币结算等资金收付手续；第71条措施与单纯“限制”措施均不落入本条。 | `art77_block_iff`、`art77_excludes_art71`、`art77_excludes_restriction_only`、`art77_term_boundary` |

**配套规范核查**（核查日期 2026-12-14）：
- 《中华人民共和国货物进出口管理条例》（国务院令第332号，2024-03-10 修订，2024-05-01 施行）：配套国营贸易目录及货物配额/许可管理，具体海关处罚仍衔接《海关法》与《海关行政处罚实施条例》。
- [《中华人民共和国技术进出口管理条例》](https://xzfg.moj.gov.cn/front/law/detail?LawID=575)（2020-11-29 修订，国务院令第732号）。尚不够刑事处罚且由国务院外经贸主管部门处罚时，两条均规定警告、没收违法所得，罚款按行为区分。
  - 第43条规定，进出口禁止进出口的技术，或者未经许可擅自进出口限制进出口的技术，处违法所得 1 至 5 倍罚款。
  - 第44条规定，擅自超出许可范围进出口限制进出口的技术，处违法所得 1 至 3 倍罚款。
  - 《对外贸易法》第73条第2款所涉行为是否已有法律、行政法规规定，仍须逐案核定，包括违反第18、19条必要措施的情形。
- 《不可靠实体清单规定》（商务部令2020年第4号，2020-09-19 公布并施行）第10条：作为部门规章，对列入清单的外国实体可采取进出口禁限与相应数额罚款，恰与第76条第1款新增的“部门规章”转致层级对应。

**待法学复核事项（暂不认定立法缺陷）**：
1. **50 万元临界点上限阶梯（`constructiveLeave` 候选）**：`fallbackFine_threshold_step` 证明 49,999,999 分与 50,000,000 分处法定上限相差 200,000,000 分（200 万元），同时下档上限与上档下限恰在 50,000,000 分连续相接、全称单调无倒挂（对照全国语义扫雷记录 `bb94179bad3b`），属立法阶梯设计，执法裁量基准待复核。
2. **第40条第1款与第77条“在禁止期限内”衔接（`interpretiveGap` 候选）**：第40条第1款未规定固定禁业年限上下限且并列“禁止或者限制”，而第77条以“被禁止”且“在禁止期限内”为前提；若第40条第1款作出未载明截止期的禁止决定或仅作限制决定，海关与金融协同阻断的边界有待实务规范澄清。
3. **第71条“三年内”的修饰范围（`interpretiveGap` 候选）**：第71条“可以自行政处罚决定生效之日起三年内，不受理……申请，或者撤销……授权”中，“三年内”是否同时限定撤销其他国营贸易授权，以及“或者”是否允许并处，留待法学复核。
4. **第76条第1款部门规章优先转致的适用边界**：《不可靠实体清单规定》第10条仅规定“根据情节轻重给予相应数额的罚款”而未定具体倍数区间，此类概括性部门规章是否构成第76条第1款“部门规章有规定”从而排除 50 万元/1至5倍兜底罚款，待法学复核。
