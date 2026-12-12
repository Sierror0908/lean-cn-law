## 法律援助申请的经济条件与核查

[《中华人民共和国法律援助法》](https://www.shanghai.gov.cn/zjfcgj/20250919/55e60eb8ae9a44e9b8ed7d9f71392ce5.html)（2021 年 8 月 20 日公布，2022 年 1 月 1 日施行）对应 `CnLaw.Semantics.LegalAidMeans`。`source_items` 通过生成骨架核对第 32、42 条的款位状态和全部九项路径。每次 `evaluate` 仅处理同一申请，调用方须提供完整事实，确认请求与相应人员、行为或案件的关联。

- 第 32 条第（一）至（五）项由 `unrestricted_iff` 刻画。`violence_only` 要求受害及主张相关权益同时成立。
- 第 42 条第（一）至（四）项由 `waived_iff` 刻画。材料须证明匹配的人员类别。`specified_only` 保留无固定生活来源条件及“等”所含的其他特定群体。`worker_only` 要求进城务工人员申请支付劳动报酬或请求工伤事故人身损害赔偿，仅请求确认劳动关系不足。`unsupported_irrelevant`、`append_changes_iff` 核验无证明和补充材料的边界。
- `residual_only` 分开接收法律、法规、规章规定的其他情形与有材料证明的其他人员。`wage_only` 核验欠薪例，`all_combinations` 不依赖兜底项即可实现四种组合，故两项互不蕴含。

依[《办理法律援助案件程序规定》](https://www.bypc.gov.cn/zfxxgk/bmdwxzjd/bmdw/qsfj/fdzdgknr/lzyj/zcfg/art/2023/art_0542d7b319b545f780d9f38aa930d870.html)（司法部令第 148 号修订，2023 年 9 月 1 日施行）第 18 条第（三）项，符合第 42 条且所提交材料真实有效的，经审查应认定经济困难。材料真实性、有效性由外部审查。模型不计算该认定、程序规定第 19 条及法律援助法第 43 条的援助决定，也不处理法律第 45 条第 2 款所指的特别规定。
