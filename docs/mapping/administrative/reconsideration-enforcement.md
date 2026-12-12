## 行政复议文书的执行主体与权限

[《行政复议法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_70518816df484be18f6b38fa295750bb.html)（2023 年 9 月 1 日修订，2024 年 1 月 1 日施行）第 78 条第（一）至（三）项。全国库 S036 已收录结构，专题模块 `ReconsiderationEnforcement` 补充规则核验。文书生效（第 73、75 条）、义务到期未履行和诉讼期限状态由外部核定。第 77 条的被申请人履行制度另行处理。

- `route_iff`、`none_iff`、`final_independent` 限定申请人或第三人。通常须逾期不起诉又不履行；不履行最终裁决的行政复议决定时，无须再查起诉期限和起诉状态。调解书不能标为最终裁决。未触发或文书不属三项时，模型仅排除本条路径。
- `original_iff`、`reviewing_iff` 证明维持归作出行政行为的行政机关，变更、调解归行政复议机关。`power_iff`、`same_power`、`court_switch` 证明只有负责机关对具体义务的权限影响路径。依[《行政强制法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_c5b6bfc45a5e45ca91b4a1ad2a1d2d93.html)（2012 年 1 月 1 日施行）第 13 条，有法定授权才标记直接执行权，确认无权则走法院申请路径，权限未明则待核。

不推断有权时能否另行申请法院，不判断催告、申请期限、受理或准予执行（参见《行政强制法》第 53 至 58 条）。本专题不作漏洞认定。
