## 无障碍社会服务与考试便利的改正及处分条件

[《中华人民共和国无障碍环境建设法》](https://gxca.miit.gov.cn/zwgk/zcwj/flfg/art/2024/art_340a68cb6a8e45ae81c121630dd37346.html)（2023-06-28 通过，2023-09-01 施行，`cn_06_029`）。模块及命名空间 `CnLaw.Semantics.Social.AccessibleServices.ServiceAndExam`。

| 法条与证明 | 事实与结论 | 定理 |
| --- | --- | --- |
| [第39条](../../../CnLaw/Semantics/Social/AccessibleServices/ServiceAndExam.lean#L47) | 必要设备和辅助器具、指引、服务均达标，仍可能因未保留传统服务方式而违反第二款。仅线上办理的缺口取决于服务事项。 | `baseline_iff`, `traditional_lapse_iff`, `digital_only` |
| [第40条](../../../CnLaw/Semantics/Social/AccessibleServices/ServiceAndExam.lean#L72) | 低位台与无障碍窗口可以择一。设了窗口仍要配齐设备并提供服务。 | `counter_iff`, `window_instead`, `equipment_still_needed` |
| [第41条](../../../CnLaw/Semantics/Social/AccessibleServices/ServiceAndExam.lean#L98) | 第一款主体从事相应活动时，老年人身份即足以满足对象条件。仅属第二款鼓励范围不触发第一款。 | `legal_duty_iff`, `older_participant`, `encouragement_alone` |
| [第43条](../../../CnLaw/Semantics/Social/AccessibleServices/ServiceAndExam.lean#L126) | 国家举办的列举考试与学校组织的统一考试两路并列，均须是有残疾的考生。只走学校路径须再核统一考试。 | `accommodation_iff`, `school_only`, `listed_exam` |
| [第68条](../../../CnLaw/Semantics/Social/AccessibleServices/ServiceAndExam.lean#L169) | 有公共服务职责且未依法提供服务，应由本级政府或上级主管部门责令限期改正。应责令而尚未责令时不进入后段。 | `public_first_iff`, `order_outstanding` |
| [第68条](../../../CnLaw/Semantics/Social/AccessibleServices/ServiceAndExam.lean#L174) | 已责令且逾期未改，针对直接责任人员处分无需另证拒不改正。 | `public_discipline_iff`, `public_overdue` |
| [第69条](../../../CnLaw/Semantics/Social/AccessibleServices/ServiceAndExam.lean#L204) | 第43条第二款路径中，举办者或组织者未依法提供便利，应由相同层级机关批评并责令改正。处分另查实际责令、拒不改正及直接责任。 | `exam_first_iff`, `exam_discipline_iff` |
| [第69条](../../../CnLaw/Semantics/Social/AccessibleServices/ServiceAndExam.lean#L216) | 逾期时拒不改正待查，其他条件均成立也不能肯定处分依据。已证拒不改正则无须再证逾期。 | `overdue_not_refusal`, `refusal_independent_of_time` |

公共场所及第40条机构身份、必要设备和辅助器具、标注指引、显示屏手写板语音提示等设备是否达标分别外部核定。第39条第二款覆盖医疗健康、社会保障、金融业务、生活缴费等事项，传统服务包括现场指导、人工办理等。第41条第一款限司法机关、仲裁机构及法律援助机构的相应活动。每次按一个身份、同一事项评价。

第43条第二款国家举办的考试分支纳入教育、职业资格、技术技能、招录招聘考试。高考具体便利申请、评估和告知另见[教育部、中国残联管理规定](https://www.moe.gov.cn/srcsite/A15/moe_776/s3258/201704/t20170428_303388.html)第7条。模型不把高考程序套用到所有考试，也不判断第43条第一款的教育场所建设。

第68条中，设施不符是否构成未依法提供无障碍社会服务须另核。处分考察同一责令及直接负责的主管人员或其他直接责任人员。履行期限、拒不改正和直接责任按事实输入，未核实保留待定。不判断实际处分、竞合或其他法律责任。示例为合成输入，未作独立 Norm 对照。
