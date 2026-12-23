## 车船税纳税人、法定免征、代收代缴、义务发生时间、按年申报与协助征收管理

《中华人民共和国车船税法》 · cn_05_044 · 2019-04-23 修正施行 · 核对 2026-12-17

模块 `CnLaw.Semantics.Economic.VehicleVesselTax.TaxpayerAndFiling` · 命名空间 `CnLaw.Semantics.Economic.VehicleVesselTax.TaxpayerAndFiling`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 1 | 境内、附表税目两要件与所有人或者管理人身份同时成立才是纳税人；境内或附表税目被否定、或所有人与管理人均被否定时不是本条纳税人。所有人或管理人任一成立时另一身份未定不影响结论；要件未定且可能影响结果时保留未定，要件被否定时即使其余未定也否定。 | `taxpayerStatus_established_iff`, `taxpayerStatus_negated_iff`, `taxpayerStatus_role_alone_suffices`, `taxpayerStatus_undetermined_cases` |
| 3 | 捕捞养殖渔船、军队武装警察部队专用车船、警用车船、悬挂应急救援专用号牌的国家综合性消防救援车辆和专用船舶、依法应当免税的外国驻华使领馆和国际组织驻华代表机构及其有关人员车船，五类任一成立即免征；五类均被否定时不依本条免征；无一成立且有未定时保留未定，一类成立时其余未定不影响结论。 | `statutoryExemption_established_iff`, `statutoryExemption_negated_iff`, `statutoryExemption_undetermined_cases` |
| 6 | 从事机动车第三者责任强制保险业务的保险机构身份与收取保险费时点同时成立时，代收车船税并出具代收税款凭证的义务成立；任一被否定时该时点义务不成立；一要件成立、另一未定时保留未定。应代收税额不在本专题内。 | `withholdingDuty_established_iff`, `withholdingDuty_negated_iff`, `withholdingDuty_undetermined_cases` |
| 8 | 纳税义务发生月即取得车船所有权或者管理权的当月，合法月份1至12原样给出；月份为0或大于12属非法输入，不产生结果；结果月份恒在1至12内且等于取得月份。1月与12月为两端边界。 | `obligationMonth_some_iff`, `obligationMonth_result_bounds`, `obligationMonth_invalid_none`, `obligationMonth_january_december` |
| 9 | 按年申报缴纳，具体期限由省、自治区、直辖市人民政府规定。省级期限以申报年度内的日序数编码其最后一日：已规定且日序数在该年度天数内时给出申报年度与期限日序数，未规定、年度为0、日序数为0或超出该年度天数时不产生结果。不同地区可以规定相同期限；期限配置按地区与申报年度给出，同一地区不同年度可规定不同期限，仅当两年度配置相同时期限日序数相同；日序数366在闰年2024年有效、在平年2023年无效。 | `annualFilingDeadline_resolves`, `annualFilingDeadline_missing_none`, `annualFilingDeadline_invalid_none`, `annualFilingDeadline_result_bounds`, `annualFilingDeadline_same_deadline_allowed`, `annualFilingDeadline_annual_recurrence`, `annualFilingDeadline_years_may_differ`, `annualFilingDeadline_leap_boundary` |
| 10.1 | 公安、交通运输、农业、渔业等车船登记管理部门、船舶检验机构、车船税扣缴义务人的行业主管部门三类主体任一成立，即负在提供车船有关信息等方面协助税务机关加强征收管理的义务；三类均被否定时不依本款负协助义务；无一成立且有未定时保留未定，一类成立时其余未定不影响结论。 | `assistanceDuty_established_iff`, `assistanceDuty_negated_iff`, `assistanceDuty_undetermined_cases` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S044），全法共13条。第2条已有既有登记，第4、5、7条与第10条第2款已有减免权限、纳税地点与车辆手续专题登记，本专题不重证；第11、12、13条不在本专题内。资格类判断一律三态，未定只在可能影响结果时传播。待法学复核：第3条五类均被否定与第4、5条减免的衔接；第6条免征车船的代收金额与凭证处理；第8条取得所有权与管理权在不同月份时义务发生月的确定及当年税额折算；第9条省级期限以最后一日日序数编码的口径及期限顺延处理。
