---

## 慈善捐赠协议的交付请求与用途监督

[《中华人民共和国慈善法》](https://mzt.fj.gov.cn/mgj/flfg/202409/t20240906_6513071.htm) · cn_06_024 · 施行日 2024-09-05 · 核对日 2026-12-15

模块 `CnLaw.Semantics.Social.Charity.DonationAgreement` · 命名空间 `CnLaw.Semantics.Charity.DonationAgreement`

| 条文 | 前提、结果与边界 | 定理 |
| --- | --- | --- |
| 39.1 | 慈善组织接受捐赠且捐赠人要求时负签署书面协议义务。是否已签未查明，不直接认定尚未履行。 | `signature_pending`, `uncertain_signature` |
| 40.1 | 约定用途和受益人时，直接或变相指定捐赠人的利害关系人为受益人均被禁止。 | `indirect_counts`, `relationship_needed` |
| 41.2 | 公开承诺或书面签订后显著恶化，严重影响生产经营或家庭生活，向承诺地或签署地县级以上政府民政部门报告且向社会公开说明，才可据本款不再履行。 | `hardship_iff`, `report_without_explanation`, `neither_location`, `earlier_deterioration` |
| 41.1 | 违反协议且逾期未交付，适格受赠人须另有媒体公开承诺或书面协议加第3条前三项用途。单纯促进教育不满足后一用途限制。司法救济还须拒不交付。 | `delivery_iff`, `refusal_step`, `written_alone`, `independent_media`, `no_breach` |
| 41.1 | 联读民诉法第225条。请求金钱或有价证券、无其他债务纠纷且可送达才通过支付令筛查。要求交付特定实物不符合。 | `order_iff`, `specific_goods` |
| 56 | 确需变更募捐方案与捐赠协议用途时，分别查向原备案机关备案和捐赠人同意，备案不能替代同意。 | `filing_and_consent`, `both_changes` |
| 42.2 | 慈善组织违反约定用途且滥用财产，捐赠人可要求改正。拒不改正后可向县级以上政府民政部门投诉、举报或向法院起诉。 | `escalation_iff`, `unresolved_refusal` |

同一捐赠逐项核对。可不再履行与已经行使权利分开，违约须结合实际抗辩核定。未触发本项特别路径不排除[民法典第660、666条](https://www.court.gov.cn/zixun/xiangqing/233181.html)等另有依据。[民事诉讼法第225条](https://www.jyg.gov.cn/fgj/zwxxgk/zc/zcfg/art/2023/art_d1d69a3a8b09493197dbe412a37115fb.html)所指有管辖权的基层法院、申请材料及个案受理另核。

独立 Norm 对照和法学复核均待开展。本专题不主张立法缺陷。
