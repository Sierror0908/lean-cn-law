## 计量器具的强制检定、使用禁止与争议数据依据

[《中华人民共和国计量法》](https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_5fde74a478f44491a30b1fefcca087d7.html)（2018-10-26 第五次修正，2018-10-26 施行，`cn_05_005`）。模块及命名空间 `CnLaw.Semantics.Economic.Metrology.VerificationEvidence`。

| 条文与证明 | 核验问题与边界 | 定理 |
| --- | --- | --- |
| [第9条](../../../CnLaw/Semantics/Economic/Metrology/VerificationEvidence.lean#L47) | 工作计量器具须命中适用强检目录，且实际用于贸易结算、安全防护、医疗卫生或环境监测至少一项。只有目录条件不够。 | `working_iff`、`listing_alone`、`monitoring_needs_listing` |
| [第9条](../../../CnLaw/Semantics/Economic/Metrology/VerificationEvidence.lean#L70) | 社会公用计量标准器具和部门、企业、事业单位使用的最高计量标准器具任一即进入强检。 | `CnLaw.Semantics.Economic.Metrology.VerificationEvidence.standard_iff`、`unit_highest_only` |
| [第9条](../../../CnLaw/Semantics/Economic/Metrology/VerificationEvidence.lean#L86) | 强检范围内，未依法申请或检定不合格均触发禁止使用。已申请不抵消不合格。尚无结果不自动判为不合格。 | `CnLaw.Semantics.Economic.Metrology.VerificationEvidence.bar_iff`、`filing_does_not_cure_failure`、`working_bar_iff` |
| [第9条](../../../CnLaw/Semantics/Economic/Metrology/VerificationEvidence.lean#L121) | 其余标准器具和工作器具适用第2款。核对自行定期检定或送其他计量检定机构检定，强检属性未明时不预设落入本款。 | `other_route_iff`、`neither_verification_route`、`unknown_scope_preserved` |
| [第10条](../../../CnLaw/Semantics/Economic/Metrology/VerificationEvidence.lean#L149) | 既要按国家计量检定系统表，又要执行适用检定规程。仅有前者不能认定后者。 | `CnLaw.Semantics.Economic.Metrology.VerificationEvidence.procedure_iff`、`chart_alone` |
| [第20条](../../../CnLaw/Semantics/Economic/Metrology/VerificationEvidence.lean#L172) | 机构路径包括有权部门设置及其授权其他单位的计量检定机构，执行人员另须考核合格。 | `task_iff`、`authorization_does_not_qualify_person` |
| [第21条](../../../CnLaw/Semantics/Economic/Metrology/VerificationEvidence.lean#L191) | 准确度纠纷指定两类检定数据。一个单位的最高标准可以须强检，却不当然属于国家计量基准或社会公用标准。 | `CnLaw.Semantics.Economic.Metrology.VerificationEvidence.dispute_iff`、`highest_not_enough` |
| [第22条](../../../CnLaw/Semantics/Economic/Metrology/VerificationEvidence.lean#L216) | 向社会提供公证数据的产品质量检验机构须经省级以上政府计量行政部门考核，能力和可靠性均须合格。通过此项不能代替第21条数据来源。 | `CnLaw.Semantics.Economic.Metrology.VerificationEvidence.assessment_iff`、`wrong_authority`、`assessment_not_a_dispute_basis` |

按同一时点先核实器具类别，只调用对应的强检入口。目录范围、用途、申请、结果、任务授权、执行人员及争议数据来源须有独立事实依据。第10条的适用规程外核，无国家规程时另查部门和地方规程。第20条按同一机构和具体任务核对。第22条按同一次考核核对机关、计量检定与测试的能力和可靠性。未明事项保留待定。

另核[强制检定管理办法](https://www.samr.gov.cn/jls/zt/jlfwzxqy/zcfg/art/2023/art_2e0bce6712174a7e91369516b8f3613a.html)第2、5至7条，[实施细则](https://www.samr.gov.cn/jls/zcfg/jlfg/art/2023/art_41061647ce67439b948f1a7ff833bd97.html)第11、12、22、25至30、34至36条和[市场监管总局2020年第42号公告](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/jjjzs/art/2023/art_d095685b12544ed3aa6dbc3aaf7c136e.html)第2、4、5项。目录中仅有型式批准不计入强检，具体器具还须核实时点、目录说明及首次或周期检定要求。公告允许其他工作计量器具选择非强制检定或校准。只校准、未自行定期检定也未送检时，第9条第2款两种明列检定路径均未命中，不能据此认定违法。公告的校准选择不外推到所有计量标准器具。

未触发第9条使用禁止不等于允许使用。工作岗位缺合格印证、超周期以及教学示范例外须另查实施细则第22条。本专题不推定机关实际职权，不判具体检定周期、仲裁检定、证据真实性、数据冲突或责任。算例为合成事实，未做独立 Norm 对照。
