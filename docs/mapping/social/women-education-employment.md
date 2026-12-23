## 从义务教育到就业的妇女权益保障

模块 `CnLaw.Semantics.Social.WomenEducationEmployment.AccessAndContracts`，命名空间 `CnLaw.Semantics.Social.WomenEducationEmployment.AccessAndContracts`。

[《中华人民共和国妇女权益保障法》](https://gzca.miit.gov.cn/zwgk/zcwj/zcfg/art/2022/art_47b4c78a8f52484587e1b198c52fa909.html)（`cn_06_007`）于2022-10-30修订，2023-01-01施行。2026-12-19核对[全国人大常委会公报](https://wb.flk.npc.gov.cn/flfg/PDF/7beea84685184f02979044b09caf7844.pdf)及上列官方转载，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/妇女权益保障法` 一致。

| 条款 | 核验条件和边界 | 定理 |
| --- | --- | --- |
| 36.2 | 适龄女性未成年人的父母或其他监护人无正当理由不送其入学，触发纠正。当地乡镇人民政府或县级人民政府教育行政部门有管辖权时，查批评教育和依法责令限期改正，缺一不可。管辖或触发任一未确证时，履职待核。条文未定天数或先后。对象已核实且无正当理由时，若未送入学事实待核，触发也待核。 | `schooling_trigger_iff`, `schooling_trigger_status`, `schooling_measures_iff`, `schooling_wrong_authority`, `schooling_measures_status` |
| 37.2 | 学校因性别拒录女性或提高对女性的录取标准，任一即可。国家规定的特殊专业排除本款禁止。因性别拒录且未提标时，若特殊专业例外待核，结论也待核。 | `school_sex_bar_iff`, `school_sex_bar_status`, `school_major_boundary` |
| 39.2 | 核对各级人民政府或有关部门组织的整体措施是否回应城乡妇女需要，并兼有职业教育和实用技术培训。只开展前者不足。无需每名妇女同时参训。 | `women_training_iff`, `women_training_incomplete`, `women_training_status` |
| 42.1 | 各级人民政府或有关部门防止和纠正就业性别歧视的措施可以独立核查。就业困难确证后，另查必要扶持和援助是否齐备。困难待核不阻断前项。 | `women_job_support_iff`, `women_job_measures_independent`, `women_job_measures_status`, `women_job_support_status` |
| 44.2 | 职工一方与用人单位订立的集体合同须涵盖男女平等和女职工权益保护。另查有无相关专章、附件或专项集体合同。三种形式皆无，内容仍可齐备。一类内容已确认、另一类待核时，内容是否齐备待核。仅附件待核、另两种形式均无时，形式待核。 | `women_collective_content`, `women_collective_formats`, `women_collective_content_status`, `women_collective_formats_status` |
| 49.1 | 人力资源和社会保障部门对明列就业环节按性别歧视事实判断监察范围。评聘专业技术职称和职务分列。未匹配明列环节时，还须核定是否属于“等”涵盖的过程。其他过程已确认受涵盖但歧视事实待核时，监察条件待核。 | `women_inspection_named`, `women_inspection_open`, `women_inspection_open_status` |

同一事实未核或证据冲突记未定。第39、42条另核主体及职责，职责未确证时履职未定。各结论只核表内要件，不推断处罚。

第44条第1款已有 `CareAndAccess.Work` 涉及。公报网页提取文本作“不得”，官方转载和镜像作“并不得”。本专题只引第2款，按已核定属于该合同的材料判断内容，不裁断专项合同能否替代。第37条的学校录取本身不能证明第49条的就业环节成立。
