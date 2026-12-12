## 共同犯罪中主犯的归责范围

[《中华人民共和国刑法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_890f1333b6284c3cbb225c3cd2647c4b.html)第25、26条，参照第97条。采用[修正案（十二）](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5233391/content.html)（2023年12月29日通过，2024年3月1日起施行）后的总则文本，修正案未改动这三条。

[CriminalPrincipalScope.lean](../../../CnLaw/Semantics/Criminal/GeneralProvisions/CriminalPrincipalScope.lean) 处理同一案件中已认定的事实。人数按人去重。第25条要求二人以上共同故意犯罪。共同过失排除在外，应负刑事责任的各按所犯罪行分别处罚。第26条第2款的集团认定另查三人以上、为共同实施犯罪而组成、组织较为固定三个条件。

第26条第1、3、4款由 `classify` 和 `scope` 实现。组织、领导该犯罪集团进行犯罪活动的首要分子按集团所犯全部罪行处罚。该身份由外部认定，不能仅凭第97条所涉聚众犯罪中的首要分子身份或指挥某一罪行推定。其余在共同犯罪中起主要作用者按参与、组织、指挥的罪行并集处罚。各表均以犯罪事实编号，成员个人另犯之罪不自动进入集团表。`scope_iff` 按成员关系刻画去重结果，`empty_iff` 覆盖空输入及不适用分支。空表只表示本条未列出罪行，不推断无罪或免罚。
