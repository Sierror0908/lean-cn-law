---

## 母婴保健法第四章 · 医学技术鉴定

[《中华人民共和国母婴保健法》](https://banshi.beijing.gov.cn/pubtask/bhyjs/baby/mybjf.pdf)
（`cn_06_011`，2017 年 11 月 4 日第二次修正，修正决定自 11 月 5 日施行）与
[《中华人民共和国母婴保健法实施办法》](https://xzfg.moj.gov.cn/front/law/detail?LawID=1680)
（司法部 LawID 1680，2023 年 7 月 20 日第三次修订）。

新模块及命名空间为 `CnLaw.Semantics.Social.MaternalInfantHealth.Appraisal`。
事实分为已证实、已否定、未核定。下表只说明各项判断的范围。

| 条款 | 判断及边界 | 公开定理 |
| --- | --- | --- |
| 第25条 | 县级以上地方人民政府有权设立组织。婚前医学检查、遗传病诊断、产前诊断任一结果有异议即属列明事项。结果类别不明且异议未被否定时待定。 | `establishment_iff`、`disputed_result_iff`、`unknown_result` |
| 第26条第1款、办法第31条第2款第1、2项 | 临床经验与医学遗传学知识均须具备。县级含主治医师，设区的市级和省级须达副主任医师。仅达主治时，层级不明会改变判断的确定性。 | `rank_iff`、`rank_unresolved_iff`、`qualification_iff`、`credential_examples` |
| 第26条第2款 | 卫生行政部门提名与同级人民政府聘任缺一不可。 | `appointment_iff` |
| 第27条 | 与当事人有利害关系且可能影响公正即应回避。风险待核且利害关系成立时保留未定。 | `recusal_iff`、`recusal_pending_iff` |
| 第27条与办法第33条第1款 | 另有 3 名相关专业委员参加时，加 1 人仍不足。另有 4 人时，第五人参加、应回避、回避待核分别对应足额、不足、待定。另有至少 5 人时均足额，回避义务仍须单独判断。 | `quorum_cases`、`quorum_pending_iff`、`quorum_examples` |

人数预测假定其他实际参加者已按人去重，另有一名相关专业委员仅因本条回避退出。
个案利害关系、公正性风险、职级与专业归属需外部核定。未判断申请受理、期限、其他参会障碍或意见效力。
请复核回避两要素的关系及上述计数前提。合成算例尚待独立 Norm 对照和法学复核。

第10条另补登记 [PR #1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718)
的 `CnLaw.Findings.NationalAudit.Social.maternalHealth_art10_stale_marriage_law_ref`。
该证明比较但书所引旧法与民法典下的疾病禁婚规则（复核编号 `fb08a5bb7034`），未判断具体婚姻效力。
