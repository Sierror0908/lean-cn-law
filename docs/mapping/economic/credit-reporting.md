## 征信异议和投诉从哪一天起算

[《征信业管理条例》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f06d5be45fcf464abe3fbdb9b2b3b37c.html)（国务院令第631号，2013年3月15日起施行）第25、26、32条。[《征信业务管理办法》](https://www.pbc.gov.cn/zhengwugongkai/attachDir/2025/11/2025111914572495786.pdf)（2022年1月1日起施行）第26条指向条例及相关规定。投诉按[《征信投诉办理规程》](https://app.www.gov.cn/govdata/gov/202403/17/513050/article.html)（银发〔2024〕37号，2024年4月15日起施行，原2014年规程同时废止）核对。

模块 `CnLaw.Semantics.Economic.CreditReporting.ObjectionComplaint`，命名空间 `CnLaw.Semantics.CreditReporting`。

| 依据 | 核对的问题 | 模型与证明 |
| --- | --- | --- |
| 条例第25条第1款、第26条第1款、第32条，规程第4条 | 信息主体认为信息有误或遗漏，可向征信机构或信息提供者提出异议，要求更正。认为自身权益受侵害，可提出投诉，信息使用者也可成为被投诉人。通常由被投诉人所在地的人民银行分支机构管辖。管辖有争议时可报请共同上级单位指定。两条均适用于金融信用信息基础数据库运行机构。提出投诉无需先提异议。 | `routes`、`routes_iff`、`userOnly`、`databaseOperator` |
| 条例第25条第2款 | 收到异议后核对是否按规定标注、是否自收到之日起20日内核查处理、是否书面答复结果。只对核查处理计算20日，异议答复的具体到期日留待另核。 | `objectionSteps`、`objectionSteps_iff`、`missingDate`、`missingDate_status`、`markedOnTime`、`handlingLate` |
| 条例第25条第3款 | 确有错误或遗漏时，信息提供者和征信机构应更正。确认无误且无遗漏时应取消标注。核查后仍不能确认时应记载核查情况和异议内容。尚无核查结论时保持待核。 | `followUp`、`correction_iff`、`cancellation_iff`、`followUp_cases`、`followUp_none_iff`、`recordFindings_iff`、`recordObjection_iff`、`dualRecord_iff` |
| 规程第11条 | 收到材料起10个工作日内审查，收到补正材料后重算。按第3项受理时，以告知之日为受理日。 | `complaintSteps`、`review_iff`、`reviewOutcomes`、`noAcceptance` |
| 条例第26条第2款，规程第16、18条 | 受理后应及时核查处理。分别核对受理起30日内作出处理结论并制作意见书、30日内书面答复投诉人。及时性另核。 | `decision_iff`、`reply_iff`、`handlingAfterAcceptance`、`decisionOutcomes`、`replyOutcomes`、`complaintEdges` |

例如，收件后第31日书面答复，若依法核定自受理仅经过29日，答复仍在期限内。受理后第30日制作意见书、第31日才书面答复，则只有前一项在期限内。

使用前须核定适用版本、主体、管辖、程序状态和行为证据。输入为依法核定至各行为的经过日数，20日、30日按自然日口径，10个工作日单计。起算日、休假日、补正和中止恢复均由外部核定，投诉办理日数已扣除依法中止期间。缺少日数不推定逾期。规程第20条要求决定合并处理后重新受理，第21条另规定盖章及领取、寄送方式。模型不自行选定寄出或收到为答复时点。模型不决定受理条件、终止或合并处理、诉讼、删除信息及个案责任。
