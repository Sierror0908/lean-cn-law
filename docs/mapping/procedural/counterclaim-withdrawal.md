## 本诉撤诉许可与反诉存续

`CnLaw.Semantics.CounterclaimWithdrawal` 对照[《中华人民共和国民事诉讼法》](https://ipc.court.gov.cn/zh-cn/news/view-6231.html)（2023 年修正，2024 年 1 月 1 日起施行）第 148 条第 1 款和[最高人民法院关于适用《中华人民共和国民事诉讼法》的解释](https://ipc.court.gov.cn/zh-cn/news/view-6228.html)（2022 年修正，2022 年 4 月 10 日起施行）第 238、239 条。全国库 `CnLawNational.N.Procedural.S003.i_236` 已记录本诉裁定程序。

限适用上述版本的一审普通民事案件，反诉已受理且待审，本诉原告在宣判前申请撤诉。事实由外部核定，特别规则另行处理，包括解释第 288 条规定的公益诉讼辩论终结后不得准许撤诉。任一范围条件不满足时 `review` 返回 `none`（`outside_iff`）。不判断反诉受理条件、按撤诉处理或第 148 条第 2 款的缺席判决。

- `ground_iff`、`no_ground_iff`、`permission_iff` 分别核验当事人有违反法律的行为需要依法处理、原告在法庭辩论终结后申请且被告不同意。两项可并存。待裁定时任一项成立即有第 238 条明示的不准许权限。两项均无也不能推出必须准许。`review_boundaries` 区分等待裁定、缺少明示权限与不作后续推断。
- `action_iff`、`successive_duties`、`objection_sequence` 以实际裁定为输入。未准许时不推断准许后的效果。准许后应继续审理反诉，被告随后在宣判前另请撤回反诉时应予准许。这里仅记录本诉申请时的违法事由，不裁断撤回反诉本身另涉第 238 条时的适用关系。
