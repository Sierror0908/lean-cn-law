## 《引渡法》第 36、38、40、42、43、52 条：决定授权、移交期限与暂缓/临时引渡衔接

[《中华人民共和国引渡法》](https://zfgb.fujian.gov.cn/7261)（2000 年 12 月 28 日公布施行，`cn_09_006`，2000-12-28 版）对应[全国法律骨架](../../../CnLawNational/S/Procedural/S006.lean)的 `s_36`、`s_38`、`s_40`、`s_42`、`s_43`、`s_52`。本专题处理统一缺陷账本两条待复核线索 `5923cc3cbf2a`（第 52 条授权部门决定与第 36、38、42、43 条触发衔接）和 `ea7527f40293`（第 38、40 条约定期限未定时释放时钟无法起算）；仅证成模型层面的授权路径触发分歧与期限起算缺位，不认定 `legislativeDefect`，最终定性待法学复核。

模型位于 [`CnLaw/Semantics/Procedural/Extradition/HandoverAndAuthorization.lean`](../../../CnLaw/Semantics/Procedural/Extradition/HandoverAndAuthorization.lean)，命名空间 `CnLaw.Semantics.ExtraditionHandover`。第 36、38、42、43、52 条共用 `GrantDecision`（国务院本体决定、授权部门决定、授权有效存在三项外部事实）与两种并列读法：`continuationReading` 将第 52 条有效授权下的部门决定视为延续国务院决定路径，`stateCouncilOnlyReading` 仅承认国务院本体决定。两项 `Interpretation.Candidate` 均标为 `unverified`，并证明其 `isCurrent = false`，不把任一读法写成现行法结论。

| 条款 | 模型要点 | 公开定理 |
|---|---|---|
| 第 52 条 | 是否引渡依法本由国务院决定且必要时，国务院“得授权”有关部门决定；授权权限与两种候选读法分别建模。同一有效授权部门决定上两候选读法相反。 | `article52_may_authorize_iff`、`article52_candidates_not_current`、`article52_disagree_on_department_grant` |
| 第 36 条 | 被承认的准予引渡决定触发通知最高人民法院；尚未被引渡逮捕时同时触发人民法院立即决定引渡逮捕。通知与准予决定各自双向对应；未获有效授权的决定既不触发通知也不触发引渡逮捕。 | `article36_iff`、`article36_no_valid_grant_no_duties` |
| 第 38 条 | 引渡由公安机关执行；被承认的准予引渡决定触发外交部通知公安部并通知请求国与公安部约定移交时间、地点、方式等。条文未规定完成约定的固定期限。 | `article38_iff` |
| 第 42 条 | 被承认的准予引渡决定且境内司法机关因其他犯罪正在进行刑事诉讼或执行刑罚时，进入“可以同时决定暂缓引渡”的裁量范围，不推断必须暂缓。 | `article42_iff` |
| 第 43 条 | 以第 42 条暂缓引渡入口成立为前提，并须具备暂缓引渡“可能”给请求国刑事诉讼造成严重障碍（保留法定可能性标准）、不妨碍境内诉讼、请求国立即无条件送回保证与请求国请求；第二款决定仍由国务院征得最高人民法院或者最高人民检察院同意后作出，授权读法不扩张该决定主体。 | `article43_trigger_iff`、`article43_decision_iff` |
| 第 40 条 | 外部核定 `agreedHandoverDate : Option Nat`、`currentDay`、接收日、申请日、批准日与批准事实；十五日期间自约定移交日起算，`countFirst` 选择首日是否计入（任意起算日末日为起算日加 14 或 15，另有任意起算日公式及末日/次日、延长生效/未生效界点定理）。期限内未接收才触发自动放弃、公安机关立即释放及外交部可对同一请求国就同一人同一犯罪的再次请求不再受理；因无法控制原因不能接收时，可在上述期限内申请延长，延长天数须为正且不超过三十日，批准作为已发生的外部事实；亦可依第 38 条在上述期限内因无法控制原因重新约定。`art40Outcome` 仅作事后记录评估；`art40CurrentAuthority` 先校验接收、申请、批准均已在当前时点前发生，未来接收、未来申请或未来批准分流为待核，不得倒推当前权限。`mayRefuseReaccept` 只表示原案形成该权限，不是必须拒绝，也不及于同一被请求人的其他犯罪或另一请求国。 | `article40_no_date_no_trigger`、`article40_abandonment_iff`、`article40_extension_cap_iff`、`article40_extension_effective_iff`、`article40_reagreement_iff`、`article40_release_and_refusal_iff`、`article40_inconsistent_input_pending`、`article40_consistent_current_matches_record`、`article40_future_receipt_pending`、`article40_future_application_pending`、`article40_initialDeadline_any_start`、`article40_effective_deadline_formula`、`article40_deadline_day_boundary`、`article40_extension_expiry_boundary` |

**关键结论。** `article52_downstream_divergence` 对同一有效授权部门决定和其余条件均满足的案件，证明两种读法对第 36 条通知最高法、第 38 条通知公安部、第 42 条暂缓引渡入口及第 43 条临时引渡决定要件分别给出肯定与否定结论；这只是模型层面的候选解释分歧，不等于任何一读已是现行法。`article40_future_receipt_pending` 证明约定日 200、今日 205、无法控制原因且接收日填为未来 210 时保持待核而非否定重新约定；`article40_future_application_pending` 证明今日 199 时未来申请 210 与未来批准不产生已生效延长。`article40_no_date_no_trigger` 证明 `agreedHandoverDate = none`（包括拖延约定场景）时，十五日与延长末日均为 `none`，自动放弃、立即释放、可不再受理、延长申请与重新约定入口全部不触发。合成边界回归：约定第 100 日、`countFirst = false` 时，第 115 日仍在期间内，第 116 日未接收或在第 116 日才接收均触发自动放弃；延长三十日可至第 145 日，申请三十一日不获延长；未获批准或不在期限内申请均不延长；期限内无法控制原因可重新约定，逾期后不可再按第 40 条重新约定。任意起算日的期间通用公式与末日/次日、延长生效/未生效界点由 `article40_initialDeadline_any_start`、`article40_effective_deadline_formula`、`article40_deadline_day_boundary`、`article40_extension_expiry_boundary` 证明；首日计入时末日相应提前一日。

**建模假设与边界。** 日期以外部核定的同一日序表示，首日计入口径保留为 `countFirst` 参数；延长期限解释为增加的期限长度不超过三十日，若另解为自约定日起总期限不超过三十日，须再由法学复核确认；延长批准机关、批准日、重新约定后的新日期及实际日期计算均由外部事实输入。当前时点判断必须使用 `art40CurrentAuthority`；未来或不一致输入保持待核，不当作已经发生的权限事实。模型不涵盖第 35、37、39、41、44、50、51 条，也不判断授权部门的具体范围、授权形式或外交裁量。本专题未另给修法草案对照。

**核对范围与日期。** 条文引文采用任务给定的 2026-12-15 北大法宝现行文本核对口径，并于 2026-12-14 访问公开官方来源页面 https://zfgb.fujian.gov.cn/7261 核对页面存在与条号位置；[`449-extradition-review.md`](449-extradition-review.md) 记载的 2026-12-12 检索仅针对第 25、26 条复核期限，不能替代本专题检索。本专题未对引渡配套司法解释、部门规章或外交移交细则另行系统检索，相关配套规则范围保留待法学复核。上述两条线索仅作为模型层面分歧/期限起算缺位登记，属于立法瑕疵、解释空白还是其他规范现象均待法学复核。
