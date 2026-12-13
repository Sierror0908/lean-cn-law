---

## 精神卫生法第42、43条：手术禁令与特殊治疗程序

《中华人民共和国精神卫生法》（`cn_04_059`）2012-10-26 通过，2013-05-01 起施行，本专题使用 [2018-04-27 修正文本](https://wjw.nmg.gov.cn/ztlm/dqzt/fzjs/flfg/gjflfg/202606/t20260602_2911179.html)。[Lean 模块](../../../CnLaw/Semantics/Administrative/MentalHealth/Treatment.lean)的定理前缀为 `CnLaw.Semantics.MentalHealth.Treatment`。

以精神障碍患者为对象，按同一措施分别判断禁止、程序适用范围和程序事实。事实分已证实、已否定和未核定。住院依据、医疗判断、监护资格及批准真实性均须外部核实。

| 条款 | 判断与边界 | 公开定理 |
|---|---|---|
| 第42条 | 依第30条第2款住院、外科手术、以治疗精神障碍为目的三者同时成立即禁止。即使第43条第2款双批准齐备，禁令仍可成立。 | `surgeryBan_iff`、`approvals_do_not_lift_ban` |
| 第43条第1款第1、2项 | 导致器官丧失功能的手术，或与精神障碍治疗有关的实验性临床医疗。两类可重叠。 | `listed_iff` |
| 第43条第1款 | 医疗机构向患者或监护人履行告知，并取得患者书面同意。无法取得意见时查监护人书面同意及本机构伦理委员会批准。把无法取得意见改为明确拒绝，监护人签字和伦理批准即不足；意见可得性缺证则路径未定。 | `ordinary_iff`、`consent_boundaries` |
| 第43条第2款 | 仅第一项手术因紧急查找不到监护人时触发。分别检查触发条件和本机构负责人、伦理委员会两项批准。单纯相关实验不触发，少一项批准即不齐备。 | `urgentDuty_iff`、`urgent_iff` |
| 第43条第3款 | 实验性临床医疗与治疗该患者精神障碍无关时禁止。关联性未知时保留未定。 | `experimentBan_iff` |

`listed`、`urgentDuty` 分别判断适用范围，`ordinary`、`urgent` 分别判断对应范围及程序事实是否同时成立。结果不直接给出施治许可。待法学复核第2款双批准对第1款告知、书面同意义务的影响，尤其患者仍能表达意见时。未认定新增缺陷。

### 既有成果补登记

- [#1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) 的[全国审计](../../../CnLaw/Findings/NationalAudit/Administrative.lean)涉及第44条出院程序（`mentalHealth_art44_para5_item2_discharge_gap`，`29edd307e42e`）及第83条监护人旧法引用（`mentalHealth_art83_stale_gpcl_guardian_ref`，`99b360c24e69`）。保留原审计范围与待复核状态，不据此确定个案监护人。
- [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的[定额罚款](../../../CnLaw/Semantics/Administrative/FixedFines/Administrative.lean)涉及第76条第1款第1项心理咨询人员越权诊疗，罚款闭区间为 500000 至 1000000 分（`Counselling.admissible_iff`、`Counselling.edges1`）。
