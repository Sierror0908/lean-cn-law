## 检察官考核、惩戒异议与调离保障

模块 `CnLaw.Semantics.Constitutional.ProcuratorDiscipline.AssessmentAndReview`，命名空间 `CnLaw.Semantics.ProcuratorDiscipline.AssessmentAndReview`。

[《中华人民共和国检察官法》司法部全文](https://xzfy.moj.gov.cn/c/2021-01-06/487587.shtml)（`cn_02_027`，2019-04-23 修订，2019-10-01 施行）见[全国人大现行有效法律目录第27项](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=5)。所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/检察官法` 一致。第11、54条印刷项号在司法部网页用半角括号，镜像用全角括号，引文略去项号。

考核结果能直接决定晋档吗？对考核结果和惩戒审查意见有异议时，各走哪道程序？

| 条款项 | 事实与边界 | 证明 |
| --- | --- | --- |
| 43.1–2, 60.2 | 优秀、称职、基本称职、不称职均可作为调整等级、工资和奖惩、免职、降职、辞退的依据。只有前两等满足按规定晋升工资档次的等次要求。等次不明时不返回事项清单，晋档条件待定。 | `basis_all`, `step_iff`, `missing_grade`, `procurator_uses_actions_result`, `procurator_annual_result` |
| 44 | 检察官与考核结果已核实时，首项照录书面通知状态。无论已通知、未通知或通知待核，能否申请复核只取决于本人是否有异议，异议未核则待定。 | `review_without_notice`, `assessment_notice_eq_notified`, `assessment_review_eq_disputed`, `procurator_assessment_result` |
| 45 | 检察工作中有显著成绩和贡献，或者另有突出事迹，均触发奖励义务。未核第46条具体表现。 | `reward_iff`, `procurator_reward_result` |
| 49.2 | 按全体委员计，代表人数乘2不小于总人数。6人中2人不足、3人恰足、4人超过，7人至少4人。缺数、总数为0或代表多于全体时比例待定。组成还须有其他法律职业人员和有关方面代表。 | `ratio_unknown`, `ratio_iff`, `half_boundary`, `composition_iff`, `procurator_ratio_result`, `procurator_composition_result` |
| 49.1 | 外部确认属于第47条第4、5项所涉审查事项。核委员会专业审查、意见先于检察院依规决定及相应处理。意见不决定惩戒结论。 | `decision_iff`, `procurator_decision_result` |
| 50 | 委员会审议惩戒事项时，当事检察官可申请有关人员回避、陈述、举证、辩解。 | `hearing_iff`, `procurator_rights_actions_result`, `procurator_hearing_result` |
| 51 | 当事检察官与审查意见已核实且材料一致时，已送达则无需再送达，未送达则尚待送达，送达未核则待定。能否提出异议只取决于本人是否有异议，异议未核则待定。已向委员会提出后，须审查异议及理由并作出决定。确认未提出或是否提出尚待核实时，无论后三项事实如何，委员会履行情况均待核。 | `outstanding_service`, `pending_service_eq_not_served`, `procurator_objection_eq_disputed`, `response_iff`, `response_undetermined_of_filing_not_established`, `procurator_objection_result`, `procurator_response_result` |
| 11.1.2 | 调离、免职、降职、辞退、处分均须法定事由和法定程序。 | `safeguard_iff`, `procurator_measures_actions_result`, `procurator_safeguard_result` |
| 54.1.1–5 | 按规定须任职回避、实行任职交流、机构或员额变化导致工作调整需要、违纪违法导致不适合本岗、其他法律规定情形，任一成立仍须另查程序。五项全否才否定事由，无一成立但仍有未核项时事由待定。仅任职交流成立时，事由始终成立，第二项随程序状态变化。 | `transfer_iff`, `exception_without_procedure`, `no_exception`, `unresolved_other`, `procurator_exceptions_result`, `procurator_transfer_result` |

个案按同一人、同一事项核实。主体不符、材料矛盾或适用范围未核时，个案判断待定。每名委员按其代表的席位计一次，名册不全或归类未明时不判组成。调离例外逐项输入完整事实，包括第3、4项的因果联系。模型不决定实际晋档、惩戒或调离，也不推算退休条件。

第44、51条仅区分权利和通知、送达状态。另见[最高检公布的《检察官惩戒工作程序规定（试行）》](https://www.spp.gov.cn/xwfbh/wsfbt/202203/t20220305_546982.shtml)第18条关于收到意见后10日内书面提出异议的要求。模型不判断申请是否符合形式与期限，也不认定提前提交有效。
