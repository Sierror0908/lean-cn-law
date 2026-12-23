
## 专属经济区和大陆架的海域范围、资源与管辖列举、航行飞越自由

《中华人民共和国专属经济区和大陆架法》 · cn_02_032 · 1998-06-26 通过、公布并施行 · 核对 2026-12-17

模块 `CnLaw.Semantics.Constitutional.EEZContinentalShelf.ExtentAndRights` · 命名空间 `CnLaw.Semantics.Constitutional.EEZContinentalShelf.ExtentAndRights`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 2 | 专属经济区为领海以外并邻接领海、从测算领海宽度基线量起延至二百海里的区域：距基线超过二百海里恒不在专属经济区内，二百海里以内由“在领海以外并邻接领海”的外部事实三态决定，未定保留未定；距离为负属非法输入。二百海里界限线计入专属经济区一侧，待法学复核。 | `eezStatus_none_iff`, `eezStatus_established_iff`, `eezStatus_negated_iff`, `eezStatus_undetermined_iff`, `eezStatus_boundaries` |
| 2 | 大陆架扩展到大陆边外缘，基线至大陆边外缘不足二百海里则扩展至二百海里：外缘距基线恒不小于二百海里，不足时为二百海里，达到或超过时即大陆边外缘，且随大陆边外缘距离单调不减；条文未设外缘上限，不引入条文之外的封顶数值。 | `shelfOuterLimit_none_iff`, `shelfOuterLimit_ge_200`, `shelfOuterLimit_eq_200_iff`, `shelfOuterLimit_eq_edge_iff`, `shelfOuterLimit_mono`, `shelfOuterLimit_boundaries` |
| 3、4 | 专属经济区自然资源为生物资源和非生物资源两类；大陆架自然资源列举为矿物、其他非生物资源与属于定居种的生物三项；两区域管辖事项均为人工岛屿设施结构的建造使用、海洋科学研究、海洋环境保护和保全三类。 | `eezResourceKinds_count_nodup`, `shelfResourceKinds_count_nodup`, `jurisdictionMatters_count_nodup` |
| 6 | 主管机关养护和管理对象为跨界种群、高度洄游鱼种、海洋哺乳动物、溯河产卵种群（限源自中华人民共和国河流者）、降河产卵鱼种（限在中华人民共和国水域内度过大部分生命周期者）五类。 | `managedSpecies_count_nodup`, `managedSpecies_anadromous_mem` |
| 11 | 任何国家在遵守国际法和中华人民共和国法律、法规的前提下，在专属经济区享有航行、飞越自由：两项守法任一被否定即不按本条享有，无被否定而有未定则未定。铺设海底电缆和管道另须路线经主管机关同意：三要件任一被否定即不成立（任一守法被否定时不论路线同意成立、否定或未定均为否定），无被否定而有未定才未定——路线同意未定仅在两项守法均未被否定时使整体未定；路线同意不门控航行飞越自由。 | `freedom_iff`, `freedom_negated_of_any_negated`, `freedom_undetermined_propagates`, `cableRoute_iff`, `cableRoute_consent_negated_blocks`, `cableRoute_compliance_negated_blocks`, `cableRoute_negated_iff`, `cableRoute_undetermined_iff`, `cableRoute_undetermined_propagates`, `freedom_without_route_consent` |

所引原文逐字核对仓库固定镜像逐条规范层。第5、7、9条涉外活动审批已有既有专题登记，本专题不重证；主张重叠的协议划界（第2条第3款）、历史性权利（第14条）不在本专题内确定。距离与事实认定由外部测绘核定，领海宽度按《领海及毗连区法》核定、本模型不跨法预设下限数值。独立原文对照与法学复核均待开展，未主张立法缺陷。
