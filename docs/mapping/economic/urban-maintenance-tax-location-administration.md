## 城市维护建设税纳税人所在地确定、计税依据办法授权、征收管理与法律责任

《中华人民共和国城市维护建设税法》 · cn_05_057 · 2021-09-01 施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxLocationAndAdministration` · 命名空间 `CnLaw.Semantics.Economic.Taxation.MaintenanceTaxLocationAndAdministration`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 2.3 | 计税依据具体确定办法未由国务院规定时确定办法缺口成立；办法已规定而未报全国人民代表大会常务委员会备案时备案缺口成立；两项缺口不能同时成立。办法是否规定未定且未备案时两项缺口均未定；办法未规定时即使备案事实未定，备案缺口亦不成立。两项缺口的否定与未定亦有全称充要：确定办法缺口否定当且仅当办法已规定、未定当且仅当是否规定未定；备案缺口否定当且仅当办法未规定或者已备案、未定当且仅当办法已规定而是否备案未定，或者是否规定未定且未确立已备案。 | `baseMethod_determinationGap_iff`, `baseMethod_filingGap_iff`, `baseMethod_determinationGap_negated_iff`, `baseMethod_determinationGap_undetermined_iff`, `baseMethod_filingGap_negated_iff`, `baseMethod_filingGap_undetermined_iff`, `baseMethod_gaps_not_both_established`, `baseMethod_undetermined_propagation`, `baseMethod_complete` |
| 4.2 | 纳税人住所地或者与生产经营活动相关的其他地点任一确立，纳税人所在地条件即确立；两者均被否定才否定；一未定一否定时保持未定，已有地点确立时另一地点未定不影响确立。 | `taxpayerLocation_established_iff`, `taxpayerLocation_negated_iff`, `taxpayerLocation_undetermined` |
| 4.2、4.1 | 省、自治区、直辖市确定具体地点属外部配置，配置键含省级行政区、具体地点与年度，同一省级行政区同一年度不同具体地点可分别适用三档；所在地确立且配置税率为百分之七、百分之五、百分之一三档之一时适用税率即该档，且恒在百分之一与百分之七之间。配置缺失、配置税率在三档之外、所在地未定或者被否定时不产生结果，不编码为零税率；该无结果保证对任意配置成立，即使配置已返回百分之七，所在地未定或者被否定仍无结果，所在地确立时才给出该档。同一省级行政区不同年度、不同具体地点配置可以不同；仅在两年度同一具体地点配置显式相同时适用税率才相同。 | `applicableRate_formula`, `applicableRate_is_statutory_tier`, `applicableRate_bounds`, `applicableRate_invalid_config_none`, `applicableRate_missing_or_unlocated_none`, `applicableRate_nonestablished_location_none`, `applicableRate_configured_but_unlocated_none`, `applicableRate_years_may_differ`, `applicableRate_locations_may_differ`, `applicableRate_same_config_recurrence` |
| 9 | 征收管理须同时满足由税务机关实施、依照本法、依照税收征收管理法三项条件；任一被否定即不合本条要求，任一未定且无否定项时保持未定，已有否定项时未定不改变否定结论。 | `collectionAdministration_established_iff`, `collectionAdministration_negated_iff`, `collectionAdministration_undetermined` |
| 10 | 纳税人、税务机关及其工作人员三类主体并列触发：任一违反本法规定即进入依照税收征收管理法和有关法律法规追究法律责任的范围，一类确立不因其他类未定而受阻；三类均未违反才不触发；一未定两否定时保持未定。 | `liabilityTrigger_established_iff`, `liabilityTrigger_negated_iff`, `liabilityTrigger_independent_subjects` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S057），全法共11条。既有登记第1、6、7、8条与第2条计税依据登记不重证；第2条第1、2款、第3条、第4条第1款、第5条已有既有模块，本专题仅以第4条第1款三档税率为支撑条款。事实未定时按强克莱尼三值语义传播，未定只在可能影响结果时使结果未定。待法学复核：省级确定具体地点的年度调整与纳税人跨地区经营时所在地的认定；计税依据办法欠缺备案的效力后果；第11条施行与同时废止待共享效力事件登记后绑定、本专题不另设本地日期比较；第10条具体责任形式与税收征收管理法的衔接。
