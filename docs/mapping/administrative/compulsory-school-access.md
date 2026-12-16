---

## 《中华人民共和国义务教育法》入学保障、随班就读与开除禁令

[法条原文](https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3517364.html)（`cn_04_008`，本版 2018-12-29 施行，2026-12-15 核对）。

模块 `CnLaw.Semantics.Administrative.CompulsoryEducation.SchoolAccess` · 命名空间 `CnLaw.Semantics.CompulsoryEducation.SchoolAccess`

以同一受教育地点核对监护人联系与户籍，不指定具体学校。适龄依第11条另核，学区划分、省级实施细则和第12条第3款保障另查。随班就读按对该生负有招生职责的普通学校核对。缺证时保留未定，其他独立事由仍可触发改正。

[中小学教育惩戒规则（试行）第10条](https://www.moe.gov.cn/srcsite/A02/s5911/moe_621/202012/t20201228_507882.html)所列开除学籍限于高中阶段。此处只处理义务教育。第57条各事实须对应同一组行为与同一名被核查人员，学生违纪的轻重不能代替对学校情节的认定。

| 条款 | 事实与前提 | 结论与边界 | 公开定理 |
|---|---|---|---|
| 第12条第1款 | 适龄，在户籍地就学 | 免试且地方各级政府应保障就近入学。 | `home_access` |
| 第12条第2款 | 同一受教育地与监护人的联系 | 异地工作或居住任一即可。户籍地未明不影响适龄儿童免试。两个地点条件不能同时成立。 | `nonlocal_links`, `unknown_home`, `no_double_location` |
| 第19条第2款 | 残疾适龄学生、普通教育能力、实际拒收 | 三项齐备才认定该拒收。能力待核时不推定。另核学习与康复帮助。 | `refusal_iff`, `missing_capacity`, `support_separate` |
| 第27条 | 对违反学校管理制度的学生采取措施 | 批评教育后仍不得开除。未批评教育可与未开除并存。 | `education_no_defence`, `omission_without_expulsion` |
| 第57条 | 县级政府教育行政部门应责令限期改正 | 还须情节严重且属直接责任人员，才对该人触发处分。 | `sanction_iff` |
| 第57条 | 随班就读拒收或因违纪违法开除 | 任一即触发限期改正，其他事由可仍未定。 | `refusal_correction`, `expulsion_correction` |
| 第57条 | 分设重点班和非重点班，或选用未经审定的教科书 | 分班情节不严重仍应改正。教材情形严重而直接责任待核时，个人处分待核。 | `correction_without_sanction`, `textbook_missing_responsibility` |
