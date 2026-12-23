## 出口管制违法经营额罚款档次与拒绝、阻碍监督检查的罚款

《中华人民共和国出口管制法》 · cn_05_059 · 2020-10-17 通过，2020-12-01 施行 · 核对 2026-12-17

模块 `CnLaw.Semantics.Economic.ExportControl.PenaltyBands` · 命名空间 `CnLaw.Semantics.Economic.ExportControl.PenaltyBands`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 34 | 未经许可擅自出口、超出许可范围出口或者出口禁止出口的管制物项，违法经营额五十万元以上的并处五倍以上十倍以下罚款，恰五十万元时为二百五十万元以上五百万元以下，任意已核经营额达到五十万元以上的下限为经营额五倍、上限为经营额十倍（如五十一万元为二百五十五万元以上五百一十万元以下，乘数基数不封顶于门槛）；没有或者不足五十万元的并处五十万元以上五百万元以下罚款。没有经营额与经营额未核定严格区分，后者不产生档次；已核经营额为负不产生档次；没有经营额时金额入参不参与计算。 | `unlicensedExportFine_at_threshold`, `unlicensedExportFine_below`, `unlicensedExportFine_no_amount`, `unlicensedExportFine_undetermined`, `unlicensedExportFine_at_or_above`, `unlicensedExportFine_above_threshold`, `unlicensedExportFine_negative_none` |
| 35 | 以欺骗、贿赂等不正当手段获取或者非法转让许可证件，经营额二十万元以上并处五倍以上十倍以下、没有或者不足二十万元并处二十万元以上二百万元以下；伪造、变造、买卖许可证件，经营额五万元以上并处五倍以上十倍以下、没有或者不足五万元并处五万元以上五十万元以下。恰达门槛落入倍数档，任意已核经营额达到各自门槛以上的下限为经营额五倍、上限为经营额十倍（如二十一万元为一百零五万元以上二百一十万元以下、六万元为三十万元以上六十万元以下，乘数基数不封顶于门槛）；未核定或已核经营额为负不产生档次。 | `licenceFraudFine_at_threshold`, `licenceFraudFine_below`, `licenceFraudFine_no_amount`, `licenceFraudFine_undetermined`, `licenceForgeryFine_at_threshold`, `licenceForgeryFine_below`, `licenceForgeryFine_no_amount`, `licenceForgeryFine_undetermined`, `licenceFraudFine_at_or_above`, `licenceFraudFine_above_threshold`, `licenceFraudFine_negative_none`, `licenceForgeryFine_at_or_above`, `licenceForgeryFine_above_threshold`, `licenceForgeryFine_negative_none` |
| 36 | 明知出口经营者从事违法行为仍提供代理、货运、寄递、报关、第三方电子商务交易平台和金融等服务，经营额十万元以上并处三倍以上五倍以下（如十一万元为三十三万元以上五十五万元以下，乘数基数不封顶于门槛）、没有或者不足十万元并处十万元以上五十万元以下罚款；未核定或已核经营额为负不产生档次。 | `knowingServiceFine_at_threshold`, `knowingServiceFine_below`, `knowingServiceFine_no_amount`, `knowingServiceFine_undetermined`, `knowingServiceFine_at_or_above`, `knowingServiceFine_above_threshold`, `knowingServiceFine_negative_none` |
| 37 | 违反本法规定与列入管控名单的进口商、最终用户进行交易的，经营额五十万元以上并处十倍以上二十倍以下（如五十一万元为五百一十万元以上一千零二十万元以下，乘数基数不封顶于门槛）、没有或者不足五十万元并处五十万元以上五百万元以下罚款；恰五十万元时为五百万元以上一千万元以下。仅列入管控名单或与名单主体交易本身不推出违反本法规定（第18条另有特殊交易申请渠道），本条金额档次只在违法已认定后适用；未核定或已核经营额为负不产生档次。 | `controlListTradeFine_at_threshold`, `controlListTradeFine_below`, `controlListTradeFine_no_amount`, `controlListTradeFine_undetermined`, `controlListTradeFine_at_or_above`, `controlListTradeFine_above_threshold`, `controlListTradeFine_negative_none` |
| 38 | 拒绝、阻碍监督检查并处十万元以上三十万元以下罚款，不以违法经营额为据；未成立或者未定时本条不给出罚款。情节严重的责令停业整顿直至吊销资格：后果成立当且仅当拒绝、阻碍与情节严重均成立；后果被否定当且仅当任一条件被否定；后果未定当且仅当两条件均未被否定且至少一项未定（如阻碍未定、严重已确立时为未定）。 | `obstructionFine_established`, `obstructionFine_not_established_none`, `obstructionSeriousConsequence_established_iff`, `obstructionSeriousConsequence_negated_cases`, `obstructionSeriousConsequence_negated_iff`, `obstructionSeriousConsequence_undetermined_iff` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S059）。第9、10、12、18、19、39条已有既有模块，第33条已有既有登记，本专题不重证；警告、责令停止违法行为、没收违法所得、撤销许可等非金额后果不在本专题内。金额以人民币元精确有理数计，已核定经营额为负不产生档次。待法学复核：违法经营额的认定口径与没有经营额的证明标准；停业整顿与吊销资格之间的裁量选择。
