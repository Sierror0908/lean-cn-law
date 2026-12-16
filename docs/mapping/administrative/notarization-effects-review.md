---

## 公证效力、复查与诉讼路径

[《中华人民共和国公证法》](https://xzfy.moj.gov.cn/c/2021-01-06/487828.shtml) · cn_04_047 · 施行日 2018-01-01 · 核对日 2026-12-15

模块 `CnLaw.Semantics.Administrative.Notarization.EffectsAndReview` · 命名空间 `CnLaw.Semantics.Notarization.EffectsAndReview`

| 条文 | 前提、结果与边界 | 定理 |
| --- | --- | --- |
| 36 | 法定范围内的事项经公证，应作为认定事实的根据。反证足以推翻时排除本项要求，证明力待查则保留未定。 | `reliance_iff`, `rebuttal_threshold` |
| 37.1 | 给付类债权文书须经公证并载明自愿接受强制执行的承诺。不履行或不适当履行均可满足履行障碍条件。 | `enforcement_iff`, `undertaking_required`, `improper_performance` |
| 37.2 | 满足申请条件仍可能查明确有错误而应裁定不予执行。另核实际裁定书送达债权人、债务人和公证机构。 | `independent_checks`, `full_service`, `parties_only` |
| 38 | 只有适用法律或行政法规明确规定且欠缺公证，才触发本条转致的效力否定。不能反推一般有效。 | `no_general_invalidity`, `regulation_suffices` |
| 39 | 当事人或利害关系人认为有错可向原出证机构申请复查。主观认为有错与错误查实分别处理。 | `review_iff`, `wrong_office` |
| 39 | 基本内容违法或失实须撤销并公告，证书自始无效。单纯更正须排除两项基本内容问题，且有其他可更正错误。 | `separate_routes`, `correction_only`, `unresolved_content` |
| 40 | 当事人或利害关系人须争议所公证的民事权利义务。单求改变证书不符合。具有强制执行效力的债权文书一般不能直接起诉，法院已裁定不予执行的除外。 | `ruling_exception`, `document_challenge`, `distinct_remedies` |

联读[最高法涉公证民事案件规定第2、3条](https://www.court.gov.cn/fabu/xiangqing/282651.html)（2021-01-01 起施行的修正文本）。仅核通常直接起诉限制。[执行规定](https://www.court.gov.cn/fabu/xiangqing/121151.html)第3、5条的执行证书等材料及第7、8、22条等特别路径另核。[程序规则第63条](https://fsssfj.fushun.gov.cn/sfj/96c612bd-21d1-4288-9ef1-565c510854ba/dddfb591-cb42-4b54-878a-0361e3aa7f5a/20220726131851077117.pdf#page=21)所列部分瑕疵、程序缺漏或严重程序违法另核。未裁断期间、赔偿、管辖或个案受理。

独立 Norm 对照和法学复核均待开展。本专题不主张立法缺陷。
