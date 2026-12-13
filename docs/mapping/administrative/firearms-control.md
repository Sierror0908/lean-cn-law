## 枪支管理法第七章的行政处罚边界

[《中华人民共和国枪支管理法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_03a88157bf8a49c19f6b35a2e3ce5c19.html)（[第44条摘录](https://www.sac.gov.cn/xxgk/flfg/art/2015/art_47c26ec1b5bc4c478d1a63e80382d5da.html)）采用 2015 年 4 月 24 日第二次修正文本，[修改决定](https://slhp.ezhou.gov.cn/zwgk/zc/qt/202110/t20211022_434577.html)当日施行。[模型](../../../CnLaw/Semantics/Administrative/FirearmsControl/Penalties.lean)按日、分核对上限，“以下”含本数。责任人指涉案个人或单位负有直接责任的主管人员、其他直接责任人员。

| 条款 | 可核对的结论 | 公开定理 |
| --- | --- | --- |
| 第43条第5款 | 违法出租、出借，情节轻微且未构成犯罪，没收涉案枪支。责任人身份未定时仍可单独核对没收依据。对责任人处拘留，可不并处罚款。15 日和 500000 分均在上限内，16 日或 500001 分越界。 | `rental_caps_iff`、`rental_person_unknown`、`rental_crime_unknown` |
| 第44条第1、2款 | 已核定违反本法的五项行为均列警告或十五日以下拘留。仅第（四）项未列入第二款，不能据此免除第一款责任。第（一）至（三）项没收其枪支，可并处罚款，上限 500000 分。 | `detention_iff`、`warning_without_additional_iff`、`unlisted_iff_lateReport`、`fixed_cap_iff` |
| 第44条第2款转引第（五）项 | 没收仿真枪，可并处罚款。基数 0、1、100001 分对应上限 0、5、500005 分，缺证时上限未定。情节严重时吊销营业执照，严重性未定则保留未定。 | `missing_amount`、`fivefold_boundary` |

上限检查不确认零日、零元处罚有效。第43条的空值表示不并处罚款，第44条的空值表示计罚基数或上限未知。按项分别核对，不合并金额或决定刑行衔接。制造与销售重合时如何认定基数、机构改革后职权承继均待复核。

**既有证明补登记**　[PR #1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) 的[行政法审计](../../../CnLaw/Findings/NationalAudit/Administrative.lean#L380)将第9、10、30条关联至 `3f285a6c8e9d`。按 `tcm_art28_and_firearms_art30_prefecture_city_gap` 的名称只登记第30条。该定理只证明模型中两类区划的层级谓词为否，不能据此断言现实中无受理机关。
