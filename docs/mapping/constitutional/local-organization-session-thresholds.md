## 地方人大会议中，联名、出席和赞成分别需要多少人？

[《中华人民共和国地方各级人民代表大会和地方各级人民政府组织法》](https://wb.flk.npc.gov.cn/flfg/PDF/44f2b4433377411b91c4ea4e29ef34df.pdf)（`cn_02_001`）于 2022-03-11 第六次修正，[2022-03-12 施行](https://www.court.gov.cn/zixun/xiangqing/350581.html)。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf)列此版本。所引分句与公报、固定镜像一致。

模块 `CnLaw.Semantics.Constitutional.LocalOrganization.SessionThresholds`，命名空间 `CnLaw.Semantics.LocalOrganization.SessionThresholds`。

| 条款 | 法定条件和判断范围 | 证明 |
| --- | --- | --- |
| 14(3–4) | 县级以上常委会或乡级主席团认为必要，或者至少 1/5 代表提议，即有临时召集事由。举行大会还需至少 2/3 代表出席。 | `proposal_threshold`, `necessity_suffices`, `independent_ground`, `plenary_outcome` |
| 22(2–3) | 本级职权内议案，乡级至少 5 人、县级以上至少 10 人联名。列入议程后，提案人在交付表决前要求撤回且主席团同意，审议即终止。 | `filings`, `termination_iff` |
| 24(1) | 质询各级均需至少 10 人联名，须书面写明对象、问题和内容。乡级 5 人只够上述议案人数。 | `filings`, `incomplete_filings` |
| 25 | 选举和决议均须全体代表过半数赞成。60 人中 40 人出席，30 票未过，31 票达到门槛。选举另核排名和名额。 | `plenary_outcome`, `present_majority_insufficient` |
| 26(2–3) | 书面联名下限依次为省、自治区、直辖市 30 人，设区的市、自治州 20 人，县级 10 人，乡级 10 人。主席团、每一代表参与联合提名的候选人数各自不得超过应选名额。 | `nomination_threshold`, `nomination_limit`, `unresolved_inputs` |
| 31(1–3,5) | 会议期间代表联名罢免，县级以上至少 1/10，乡级至少 1/5，并须写明理由。县级以上转入调查须主席团提议、全体会议决定。 | `removal_threshold`, `investigation_route`, `removal_missing`, `removal_unknown_level` |
| 51(3–4) | 常委会出席和决议赞成均须超过全体组成人员的 1/2。列席人员不计入。 | `standing_outcome`, `missing_counts` |

“以上”含本数，“过半数”排除恰好一半。代表比例按本级全体代表计算，用整数交叉相乘，不足一人的最低要求向上取整。联名计不同代表。第 14 条的召集许可不强制开会，代表人数不明时，法定机关确认必要仍独立满足召集事由。

以本级会议、代表资格、适格职位或受质询机关已核实为适用范围。范围外不据此判断。未核实层级或计数传空值，总数为零、部分超过总数或赞成超过出席时，相应计数待核。书面等事实可为未定，必要条件已明确不满足时即可否定该项组合。否认主席团提议却确认全会同意该提议的记录待核。

第 22 条的议程决定仍属主席团。第 31 条第 5 款另有审议后提请全体会议表决的路径。调查路径由下次会议据报告审议决定，模型只核启动调查的条件，不推断罢免结果。第 27 条正副职差额、委员比例与第 29 条另行选举另查。第 25 条算例说明分母误用会改变结果，未据此认定法律缺陷。
