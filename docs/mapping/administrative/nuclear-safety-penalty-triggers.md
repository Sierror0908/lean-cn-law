## 核安全法罚款触发门控与处罚触发

《中华人民共和国核安全法》 · cn_04_066 · 2018-01-01 施行本 · 核对 2026-12-18

模块 `CnLaw.Semantics.Administrative.NuclearSafety.PenaltyTriggers` · 命名空间 `CnLaw.Semantics.Administrative.NuclearSafety.PenaltyTriggers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 78 | 在规划限制区内建设可能威胁核设施安全的易燃、易爆、腐蚀性物品的生产、贮存设施或者人口密集场所任一确立时，触发责令限期拆除、恢复原状并处十万元以上五十万元以下罚款；两类建设对象独立入参，一类未定另一类确立时区间与触发均成立。 | `article78_established`, `article78_gates`, `article78_fine_characterization`, `article78_trigger_iff`, `article78_trigger_negated_undetermined_iff` |
| 80 | 核设施营运单位列举五项情形任一确立时触发责令改正、给予警告，情节严重时处五十万元以上二百万元以下罚款，情节严重未确立不产生罚款区间；造成环境污染且逾期不采取治理措施时触发指定有能力的单位代为履行且费用由污染者承担，污染事实未定不污染罚款区间。列举项原文镜像止于冒号，以项次逐项入参。 | `article80_established`, `article80_gates`, `article80_fine_characterization`, `article80_triggers_iff`, `article80_triggers_negated_undetermined_iff` |
| 81 | 核设施营运单位未实施监测或者未按照规定报告监测结果任一确立时，触发责令改正并处十万元以上五十万元以下罚款；两项独立入参。 | `article81_established`, `article81_gates`, `article81_fine_characterization`, `article81_trigger_iff`, `article81_trigger_negated_undetermined_iff` |
| 82 | 受委托的技术支持单位出具虚假技术评价结论时，单位处二十万元以上一百万元以下罚款、责任人员处十万元以上二十万元以下罚款，两区间在二十万元相接；有违法所得时触发没收违法所得，违法所得未定不污染罚款区间。 | `article82_established`, `article82_gates`, `article82_fines_characterization`, `article82_trigger_iff`, `article82_trigger_negated_undetermined_iff` |
| 83 | 列举两项情形任一确立时，触发责令改正（独列第一触发），单位处五十万元以上一百万元以下罚款、责任人员处二万元以上十万元以下罚款；有违法所得时触发没收违法所得。责令改正对任意违法所得事实保持，列举项待核时改正未定而非否定。列举项原文镜像止于冒号，以项次逐项入参。 | `article83_established`, `article83_gates`, `article83_fines_characterization`, `article83_triggers_iff`, `article83_correction_eq`, `article83_triggers_negated_undetermined_iff` |
| 84 | 核设施营运单位或者核安全设备制造、安装、无损检验单位聘用未取得相应资格证书人员从事核设施安全专业技术工作任一确立时，触发责令改正（独列第一触发）并对单位处十万元以上五十万元以下罚款；责令改正对任意拒不改正事实保持，聘用待核时改正未定而非否定。拒不改正时触发暂扣或者吊销许可证并对责任人员处二万元以上十万元以下罚款，责任人员罚款按句式结构以拒不改正为前提。 | `article84_established`, `article84_gates`, `article84_fines_characterization`, `article84_triggers_iff`, `article84_correction_eq`, `article84_triggers_negated_undetermined_iff` |
| 87 | 核设施营运单位列举三项情形任一确立时，触发责令改正，单位处十万元以上五十万元以下罚款、责任人员处二万元以上五万元以下罚款。列举项原文镜像止于冒号，以项次逐项入参。 | `article87_established`, `article87_gates`, `article87_fines_characterization`, `article87_trigger_iff`, `article87_trigger_negated_undetermined_iff` |
| 88 | 核设施营运单位未按照规定公开相关信息时触发责令改正，拒不改正时处十万元以上五十万元以下罚款；拒不改正未定不污染责令改正触发，未公开未确立时拒不改正不单独产生罚款。 | `article88_established`, `article88_gates`, `article88_fine_characterization`, `article88_trigger_iff`, `article88_trigger_negated_undetermined_iff` |
| 89 | 从事核安全活动的单位拒绝或者阻挠依法进行的监督检查任一确立时，触发责令改正（独列第一触发）并可以处十万元以上五十万元以下罚款，区间为裁量可处范围；拒不改正时触发暂扣或者吊销许可证。责令改正对任意拒不改正事实保持：拒绝确立、阻挠否、拒改否时改正成立而许可证不触发，拒绝待核、阻挠否、拒改否时改正未定，与三者皆否的改正否定相区分，不靠区间存在与许可证触发反推。镜像引文止于许可证分句，其后分句不在结论内。 | `article89_established`, `article89_gates`, `article89_fine_characterization`, `article89_triggers_iff`, `article89_correction_eq`, `article89_triggers_negated_undetermined_iff` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Administrative.S066），全法共94条。既有登记第75、76、77、79、85、86、90、91、92、93条不重证；既有模块 NuclearSafetyPenalties 已固定第77至89条罚款数额区间并明示触发、裁量条件不在该模块建模，本专题补齐第78、80至84、87至89条未登记条文的三态触发门控。第94条施行日期不在本专题内，不另写本地日期比较。罚款区间以整数分计、档次含本数；门控事实未确立时区间无结果，不编码为零罚款；第89条「可以处」区间为裁量可处范围。责令改正、警告、限期拆除、恢复原状、没收违法所得、代为履行费用承担、暂扣或者吊销许可证只核触发。待法学复核：第80、83、87条列举项原文补齐（镜像引文止于冒号）、第84条责任人员罚款是否以拒不改正为前提、第89条镜像引文其后分句补齐与裁量罚款口径。
