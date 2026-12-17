## 外商投资从准入到行政救济

[《中华人民共和国外商投资法》](https://www.samr.gov.cn/djzcj/zcfg/fl/art/2023/art_d917c2bd3c314c919b8e0beb78f363fc.html)于2019-03-15通过，2020-01-01施行。[截至2026-08-28的现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)列明2019年通过的版本。所引片段与仓库固定镜像一致。全国目录编号为 `cn_05_055`，模块为 `CnLaw.Semantics.Economic.ForeignInvestment.Regime`，命名空间为 `CnLaw.Semantics.ForeignInvestment.Regime`。

| 条款 | 事实与法律效果 | 证明 |
| --- | --- | --- |
| 4(2), 4(4) | 清单外核准入待遇是否不低于本国一方。待遇低于底线与存在可选择的更优惠条约依据可以同时成立。清单内或分类不明时，这项清单外比较未决。 | `treatment_and_choice`、`list_limits` |
| 36(1–2) | 禁止领域直接适用恢复原状要求。限制领域不符合条件须先责令限期改正，逾期不改正才转入前款。没收另须有违法所得。主体或分类未核定时三项均未决。 | `escalation_iff`、`correction_first`、`enforcement_evidence` |
| 20(1–2) | 征收原则上禁止。对已经发生的征收或征用，分查特殊情况、公共利益需要和法律依据，以及法定程序和补偿的及时、公平、合理。及时、公平、合理的补偿也无法补正程序欠缺。 | `taking_requirements`、`defective_procedure` |
| 25(1–2) | 地方政府或有关部门对外国投资者或外商投资企业依法作出的承诺、依法订立的合同应履行。因国家利益、社会公共利益需要而改变时，核法定权限和程序。因改变造成的损失应依法补偿，程序有瑕疵仍核损失。 | `change_conditions`、`loss_independent` |
| 26(2–3) | 企业或其投资者认为行政行为侵害合法权益即可申请协调。固定各自法定条件后，是否申请协调不改变复议和诉讼两项判断。 | `filing_neutral`、`suit_without_review` |
| 34(2) | 即使信息确有必要，部门共享可得时再要求报送仍违反禁令。共享可得性未核实时，不能认定已满足必要且无法共享取得两项条件。 | `repeat_bar`、`necessity_insufficient` |
| 35(1–2) | 潜在影响即可触发安全审查。只有确有依法作出的安全审查决定才确认终局性，其余未决。 | `review_and_finality`、`potential_alone` |
| 42(2) | 逐一核对合资、外资、合作企业的旧法依据和设立日。须在2020-01-01前设立。旧法依据未核定、设立日缺失、无效或与旧法身份抵触时未决。 | `prior_formation`、`formation_unknown` |
| 42(1–2) | 符合资格者从2020-01-01至2024-12-31可继续保留原组织形式。2025-01-01起不能再援引这5年安排。查询日缺失或不存在时未决。 | `retention_window`、`missing_date`、`transition_edges` |

每次核同一投资的同一事项。缺证或证据相互矛盾的事实记为未定。投资时的分类沿用 `MarketDuties.Transactions` 中第28条模型。第36条先看当初有无违规，再查经责令限期改正后是否逾期仍未改正。第29条项目手续和 `FixedFines.Economic` 中第37条罚款另核。[最高人民法院外商投资法司法解释](https://www.court.gov.cn/fabu/xiangqing/212921.html)第2–5条涉及投资合同争议，生效裁判前满足限制条件或清单调整可能改变合同效力主张的处理。这里的行政处置不判断合同效力。

[《外商投资法实施条例》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f074179e9ce74e6e81f9c441ac8345f0.html)第21、27–28、30、39–40、44条用于校准输入和边界。征收另核非歧视方式和市场价值。政策承诺须在外部核实书面形式和权限，变更的法定利益需要也由外部认定。单凭换届不得违约。条例第28条对损失补偿的及时、公平、合理要求另核。条例第44条印证过渡期终点，期满本身不能推出企业解散。

[《外商投资企业投诉工作办法》](https://www.mofcom.gov.cn/zcfb/wgtzgl/art/2020/art_0007e3c9dd814b7a827aac22ff08d62f.html)第8条和第14条第9项表明，法定救济时限仍须遵守。同一事项已进入或完成复议、诉讼等程序，投诉工作机构不予受理。模型只核申请协调对两项救济的影响，不计算期限、不判投诉受理，也不据此推断安全审查决定可诉。
