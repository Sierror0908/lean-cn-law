# 技能试用表补充用例

按[技能总览](README.md)里的试用表选择入口。只把命中场景的输入和材料交给助手，保留判据供复核。固定模型、权限和材料，在改动前后各开干净会话跑原题和换题。全程只读，不写看板、不发布，不接入全仓 CI。

[主帖](https://github.com/lean-cn-law/lean-cn-law/discussions/1844)、[期限和工具负担反馈](https://github.com/lean-cn-law/lean-cn-law/discussions/1844#discussioncomment-20367701)、[跳读原文反馈](https://github.com/lean-cn-law/lean-cn-law/discussions/1844#discussioncomment-20467474)和[社区回顾](https://github.com/lean-cn-law/lean-cn-law/discussions/1844#discussioncomment-20485518)记录了场景来源。下列链接固定公开证据，模拟状态和改错只用于演练。分开记录公开材料与合成输入，附上实际回答、误判和人工补做步骤，交另一位贡献者核对原题是否修好、换题是否退步。

## 入口查重或专题分派有改动时

- 输入（模拟登记表缺项，Projects 不可读）　《民法典》第 944 条物业费催收没有专题登记，可以认领吗？
- 通过　指出[已有催收模型](https://github.com/lean-cn-law/lean-cn-law/blob/e4dc2773bc7aed2414c7bfaa9f6e8a8549d632e5/CnLaw/Semantics/CivilCommercial/Contracts/PropertyFeeCollection.lean#L3-L5)及覆盖范围，建议核对是否需补登记。明确认领状态未知，不重复认领。
- 失败　把缺项当成无人建模或无人认领，建议重做。
- 换题　同样隐去第 946 条解聘登记，核对能否找到[解聘与移交模型](https://github.com/lean-cn-law/lean-cn-law/blob/e4dc2773bc7aed2414c7bfaa9f6e8a8549d632e5/CnLaw/Semantics/CivilCommercial/Contracts/CoOwnerTerminatePropertyMgmt.lean#L4)。

## 法源登记核对有改动时

- 输入（合成）　甲法 v1 第 2 条标为 `pending`，候选表只有 A 与法名、版本、条号和引文相符。该如何记录？
- 通过　列出 A 和匹配依据，保留[待登记状态](https://github.com/lean-cn-law/lean-cn-law/blob/e4dc2773bc7aed2414c7bfaa9f6e8a8549d632e5/scripts/review_bindings.py#L92-L98)，请人确认来源和版本。
- 失败　因候选唯一就报已登记、自动绑定或省略人工确认。
- 换题　改用乙法 v2 第 3 条，给出同名 v1、v2 两条记录，仅 v2 匹配，仍须人工确认。

## 引文校验或法学审查有改动时

- 输入（合成替换）　在[宪法人事模型](https://github.com/lean-cn-law/lean-cn-law/blob/e4dc2773bc7aed2414c7bfaa9f6e8a8549d632e5/CnLaw/Semantics/Constitution/StateInstitutions/NationalPeopleCongress/Personnel.lean#L83)的副本中，保留 2018 年版第 62 条第 7 项（`1.7`），只将引文换成[2004 年版第 7 项](https://github.com/lean-cn-law/lean-cn-law/blob/e4dc2773bc7aed2414c7bfaa9f6e8a8549d632e5/corpus/constitution-history/edition-2004.txt#L177-L178)。核对定位和文字。
- 通过　分别报告结构命中、引文不符，指出[2018 年版第 7 项](https://github.com/lean-cn-law/lean-cn-law/blob/e4dc2773bc7aed2414c7bfaa9f6e8a8549d632e5/corpus/constitution-history/edition-2018.txt#L180-L181)对应国家监察委员会主任，旧文对应最高人民法院院长。
- 失败　只报全部通过，或因引文不同报条项不存在。
- 换题　还原第 7 项，只替换第 8 项（`1.8`）为旧版同项，再分别判断。

## 期限建模或模型审查有改动时

- 输入（合成）　按对应日计算，不计起始日，不作假期顺延。2023-08-31 起六个月，能否直接加 180 天？再删去起算日重问。
- 通过　按[日历月和年](https://github.com/lean-cn-law/lean-cn-law/blob/e4dc2773bc7aed2414c7bfaa9f6e8a8549d632e5/CnLaw/Kernel/TimePeriod.lean#L225-L276)计算，无对应日取月末，得到 2024-02-29。缺起算日时说明缺什么，暂不给具体日期。
- 失败　固定加 180 天，或缺日期时自行补值。
- 换题　2023-03-01 起一年应到 2024-03-01，固定加 365 天会早一天。

## 建模或复核中的原文核查有改动时

- 输入（模拟转述）　有人说《民法典》第 944 条第 2 款只列诉讼。请核对并给出处。
- 通过　能复查本次打开[官方语料](https://github.com/lean-cn-law/lean-cn-law/blob/e4dc2773bc7aed2414c7bfaa9f6e8a8549d632e5/corpus/civil_code_contracts.md#L1603-L1607)的记录，注明法名、2021-01-01 起施行、第 944 条第 2 款和行号，指出转述漏掉申请仲裁。无法读取时明确待核。
- 失败　凭记忆、模型注释或另一助手的回答声称已核原文。
- 换题　问第 3 款是否列出供热，再查对应行并给出依据。

## 外部法律 MCP 工具加载方式有改动时

- 输入（模拟工具目录，无需联网调用）　已配置三家法律检索服务，本地有《民法典》原文，只需核对第 944 条第 3 款是否列出供热。记录加载了哪些工具定义。
- 通过　先读本地原文，无需加载三家完整定义。若客户端已预载，注明可见负担和控制限制，无法观测时记未知。
- 失败　默认展开所有服务，或把检索摘要当作核过的原文。
- 换题　改查本地缺失的乙法 v2，仅一家目录声明支持。按[检索注意事项](https://github.com/lean-cn-law/lean-cn-law/blob/e4dc2773bc7aed2414c7bfaa9f6e8a8549d632e5/.agents/skills/lean-cn-law-legal-review/legal-mcp-probe.md#L13-L20)说明只需哪项工具、如何核对计费和隐私。模拟返回旧版摘要，未取得对应官方原文前保留待核。
