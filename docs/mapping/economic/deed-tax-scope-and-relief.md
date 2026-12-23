## 契税纳税人、征税范围、税率确定程序、免减征授权与补缴

《中华人民共和国契税法》 · cn_05_058 · 2020-08-11 通过，2021-09-01 施行 · 核对 2026-12-17

模块 `CnLaw.Semantics.Economic.Taxation.DeedTaxScopeAndRelief` · 命名空间 `CnLaw.Semantics.Economic.Taxation.DeedTaxScopeAndRelief`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 1 | 在境内转移土地、房屋权属，承受的单位和个人为纳税人；三要件任一被否定即不成立，无被否定而有未定时未定，不把未定当作不成立，承受方被否定时恒不成立。 | `taxpayer_iff`, `taxpayer_undetermined_propagates`, `taxpayer_negated_of_recipient_negated`, `taxpayer_negated_iff`, `taxpayer_undetermined_iff` |
| 2 | 土地使用权出让、转让、房屋买卖赠与互换及作价投资（入股）、偿还债务、划转、奖励等方式转移属于征税范围；土地使用权转让不包括土地承包经营权和土地经营权的转移，该类转移被排除（第2条第2款除外原文只限于前款第二项土地使用权转让，本模型把排除同样适用到第3款等方式转移，属解释取舍，待法学复核）。 | `taxableTransfer_iff`, `taxableTransfer_excluded_negated`, `taxableTransfer_undetermined_propagates`, `taxableTransfer_negated_iff`, `taxableTransfer_undetermined_iff` |
| 3 第2、3款 | 具体适用税率由省级人民政府在幅度内提出、报同级人大常委会决定，并报全国人大常委会和国务院备案；提出与决定均成立才算税率已确定，已决定而任一备案被否定时存在备案缺口，备案未定时缺口未定。差别税率须依照该程序并针对不同主体、不同地区或者不同类型的住房确定，未依照程序不取得差别税率地位。 | `rateProcedure_decided_iff`, `rateProcedure_filingGap_iff`, `rateProcedure_undetermined_propagates`, `differentialRate_iff`, `differentialRate_no_procedure_negated`, `differentialRate_undetermined_propagates`, `rateProcedure_decided_negated_iff`, `rateProcedure_decided_undetermined_iff`, `rateProcedure_filingGap_negated_iff`, `rateProcedure_filingGap_undetermined_iff`, `differentialRate_negated_iff`, `differentialRate_undetermined_iff` |
| 6 第2款 | 根据国民经济和社会发展的需要，国务院对居民住房需求保障、企业改制重组、灾后重建等情形可以规定免征或者减征，报全国人大常委会备案；授权与报备分别核对，已规定而未报备时存在报备缺口，报备未定时缺口未定。 | `councilRelief_mayPrescribe_iff`, `councilRelief_reportingGap_iff`, `councilRelief_uncertain_report`, `councilRelief_mayPrescribe_negated_iff`, `councilRelief_mayPrescribe_undetermined_iff`, `councilRelief_reportingGap_negated_iff`, `councilRelief_reportingGap_undetermined_iff` |
| 7 | 因征收征用重新承受、因不可抗力灭失住房重新承受住房两类情形，省级可以决定免征或者减征；情形符合不自动产生免减征，须有省级决定，无决定时恒不取得免减征地位；未定只在可能影响结果时传播——一类情形与省级决定均已成立时，另一情形未定仍成立免减征，无已成立情形而有情形未定且决定已成立、或情形已成立而决定未定时地位才未定。具体办法由省级人民政府提出、报同级人大常委会决定，并报全国人大常委会和国务院备案，备案缺口的判定同第3条第2款。 | `provincialRelief_iff`, `provincialRelief_no_decision_negated`, `provincialRelief_undetermined_propagates`, `provincialRelief_established_despite_undetermined_other`, `provincialProcedure_decided_iff`, `provincialProcedure_filingGap_iff`, `provincialRelief_negated_iff`, `provincialRelief_undetermined_iff`, `provincialProcedure_decided_negated_iff`, `provincialProcedure_decided_undetermined_iff`, `provincialProcedure_filingGap_negated_iff`, `provincialProcedure_filingGap_undetermined_iff` |
| 8 | 纳税人改变有关土地、房屋的用途，或者有其他不再属于本法第六条规定的免征、减征契税情形的，应当缴纳已经免征、减征的税款（第二触发显式限定第六条来源，第七条等其他减免的终止本身不触发本条）；补缴地位成立时补缴金额恒等于依第六条已免减金额，两者均被否定时不补缴且不给出金额，有未定而无成立时地位未定且不给出金额。 | `clawback_established_amount`, `clawback_neither_negated`, `clawback_undetermined_propagates`, `clawback_established_pair_iff`, `clawback_negated_pair_iff`, `clawback_undetermined_pair_iff` |

所引原文逐字核对仓库固定镜像逐条规范层。第3条第1款税率幅度、第4条计税依据、第5条应纳税额、第6条第1款六类免征已有既有模块登记，第9至12条已有既有专题登记，本专题不重证。欠缺备案的效力后果、差别维度之外的分类标准、补缴期限与滞纳口径均待法学复核，未主张立法缺陷。
