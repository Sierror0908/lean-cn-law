---

## 《中华人民共和国教师法》教师资格、聘任与考核结果

[法条原文](https://www.gjxfj.gov.cn/gjxfj/fgwj/flfg/webinfo/2014/05/1601761496653503.htm)（`cn_04_020`，本版 2009-08-27 施行，2026-12-15 核对）。

模块 `CnLaw.Semantics.Administrative.Teachers.QualificationReview` · 命名空间 `CnLaw.Semantics.Teachers.QualificationReview`

同一罪项的故意和刑罚分别输入，数罪并罚的归属、判决效力及缓刑问题另核。完整性标志仅说明相关罪项是否已查全，剥夺政治权利另行取证。[教师资格条例第18、19条](https://xzfg.moj.gov.cn/law/download?LawID=1443&t=1776399433271&type=pdf#page=6)区分丧失后不能重新取得和撤销后五年内不得重新申请认定。本专题仅计算第14条的障碍与丧失，不套用撤销期限。

聘任按已实施聘任制的同一学校和教师核对。考核内容、质量与结果使用分别核实，不从瑕疵直接推定合同无效，也不把结果视为自动晋薪或解聘的决定。

| 条款 | 事实与前提 | 结论与边界 | 公开定理 |
|---|---|---|---|
| 第14条 | 另无剥夺政治权利且罪项已查全 | 须同一罪项既属故意又受有期徒刑以上处罚。跨罪拼接不成立。 | `bar_iff`, `no_cross_count` |
| 第14条 | 剥夺政治权利或记录不完整 | 剥夺可独立触发。记录不全且未见肯定事由时结果未定。 | `independent_deprivation`, `incomplete_record` |
| 第14条 | 另核事由发生前是否取得资格 | 先前已有资格且有法定障碍才发生丧失。 | `loss_requires_prior` |
| 第10条第2款 | 中国公民，逐项核定守法、热爱教育、品德、教学能力及认定等 | 学历与国家考试至少满足一项，认定及其余条件仍须满足，并排除第14条障碍。 | `entry_iff`, `exam_without_recognition` |
| 第14条 | 同一人、同一时点证据 | 已证丧失排除在同一障碍事实下通过取得条件。 | `loss_excludes_entry` |
| 第17条第1款 | 已经签订聘任合同 | 仍需双方地位平等，明确双方权利、义务与责任。 | `terms_after_signature`, `unequal_terms` |
| 第22条第1款 | 学校或其他教育机构考核教师 | 须覆盖政治思想、业务水平、工作态度和工作成绩，成绩不能替代态度。 | `coverage_iff`, `scores_alone` |
| 第23条 | 客观、公正、准确已证 | 仍须充分听取教师本人、其他教师和学生的意见。 | `voices_iff` |
| 第24条 | 核对受聘任教、工资晋升或奖惩决定 | 已形成且实际采用结果，与没有充分听取学生意见可以并存。 | `basis_independent`, `result_despite_omitted_students` |
