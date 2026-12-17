---

## 县级以下人大代表直接选举的若干规定｜选举机构、特殊选民权利、选区名额与跨法联名门槛

[《全国人民代表大会常务委员会关于县级以下人民代表大会代表直接选举的若干规定》](https://www.thnet.gov.cn/ztzl/thqrddbhjxj/flfg/content/post_7434481.html)（`cn_02_008`，1983 年 3 月 5 日第五届全国人民代表大会常务委员会第二十六次会议通过并施行，仍列于 2026 年 3 月 12 日[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf)宪法相关法第 8 项；逐字正文核对自固定镜像 `lexifina/china-law@8cfb75cf` 及官方公开文本，未发现异文）。对照援引[《中华人民共和国全国人民代表大会和地方各级人民代表大会选举法》](https://wb.flk.npc.gov.cn/flfg/PDF/806564dfba8d4e23bf132d25a01035fe.pdf)（`cn_02_002`，2020 年 10 月 17 日第七次修正、2020 年 10 月 18 日施行）。

模块：`CnLaw.Semantics.Constitutional.Election.DirectElectionProvisions`（[源码](../../../CnLaw/Semantics/Constitutional/Election/DirectElectionProvisions.lean)），命名空间 `CnLaw.Semantics.Constitutional.DirectElection`，[登记分片](../../../data/semantic_coverage/direct-election-provisions.json)（首次登记 `cn_02_008` 全文 `body`）。

| 条项 | 核验规则与关键边界 | Lean 证明 |
|---|---|---|
| 第一、二项 | 七类县级以下行政单位设立选举委员会；县级四类选委会组成人员由本级人大常委会任命，县级选委会指导乡级选委会（7 项职权），乡级三类由县级人大常委会任命（6 项核心职权）。 | `appointing_and_guidance_iff`、`committee_power_count_by_level` |
| 第三项 | 精神病患者须同时满足“不能行使选举权利”与“经选举委员会确认”两要件，方不行使选举权利；任一要件否定则不排除，未核定则保留 `.undetermined`。 | `mental_illness_not_exercised_iff` |
| 第四项、第五项第（二）项 | 两项均须被羁押且正在受侦查、起诉或审判。第四项另须因反革命案或其他严重刑事犯罪案被羁押且检法决定停止，限羁押期间。第五项（二）另须检法未决定停止，无须核定案情严重性。已知否定优先排除对应合取，两项均排除为 `.outsideScope`，必要事实仍待核定为 `.undetermined`。 | `detained_suspension_iff`, `detained_permission_iff`, `detained_outside_scope_iff` |
| 第五项第一、二款 | 五类（八种细分情形）人员准予行使选举权利并可经流动票箱或委托代为投票；仅拘役、受拘留处罚、被劳动教养三类明文允许在选举日回原选区参加选举。 | `return_to_constituency_iff`、`non_custodial_gap_witness` |
| 第六、七项 | 县/自治县政府驻市区内所属单位职工强制参加县/自治县选举、不参加市/市辖区选举；驻乡镇非县级以下政府领导企事业组织职工可以只参加县级选举（许可性规则）。 | `employee_participation_iff` |
| 第八项 | 选区大小严格限定为每一选区选 1 至 3 名代表（0 名与 4 名以上均不符合）。 | `valid_constituency_seats_iff` |
| 第九项 | 临时外出选民书面委托须满足不能回原选区、原居住地选举委员会认可、书面委托、受托人有选举权四要件；迁居未转户口须取得原选区选民资格证明方可在现居住地参选。 | `proxy_cap_divergence`、`relocated_vote_iff` |
| 第十项 | 按一人发起、另三人以上附议理解，推荐人数为 1 至本选区应选名额（1 至 3 名）。第二款逐一核对身份标识出现次数，甲乙对调通过。若将“调换”扩及位置互换，严格等序读法拒绝同例。第三款独立检验预选后正式名单对应的票数非递增，允许同票。 | `nomination_1983_bounds`, `nomination_threshold_divergence`, `candidate_list_unaltered_iff`, `candidate_list_same_order_iff`, `candidate_order_divergence`, `ordered_by_votes_desc_iff` |

### 文本差异、规范空白与待法学复核事项

1. **联名门槛**　在上述附议解释及名额条件下，`nomination_threshold_divergence` 证明恰有 4 至 9 人满足第十项第一款模型但未达到 2020 年版《选举法》第 30 条第 2 款十人门槛。适用关系待法学复核。
2. **第五项第二款非羁押人员的执行机关与返区投票空白**：第五项第一款将“管制”“取保候审”“被监视居住”三类非羁押/非监禁人员纳入准予行使选举权利名单，但第二款第一句仅列明“执行监禁、羁押、拘留或者劳动教养的机关”作为与选举委员会共同决定机关，第二句仅列明拘役、拘留处罚、劳动教养三类可回原选区投票。`non_custodial_gap_witness` 显性证出该三类人员在第二款中的文本空白，待法学复核定性为 `interpretiveGap` 或立法技术瑕疵。
3. **委托上限**　第九项第一款四条件成立时，`proxy_cap_divergence` 证明加入 2020 年版第 42 条三人上限后，恰在已有至少三份委托时判断不同。第九项未载上限不能推出历史上第四份委托合法。[2015 年版《选举法》](https://xzfy.moj.gov.cn/c/2021-01-06/487591.shtml)第 29、41 条已有十人联名与三人上限，两项证明均不确定首次规定时间。
4. **历史术语与机关职权**　保留 1983 年文本中“反革命案”“劳动教养”等历史用语。第二项第二款由县级选举委员会指导乡级选举委员会，2020 年版第 9 条第 2 款由县级人大常委会领导乡级选举委员会。两者主体不同，不推定后者替代前者。
