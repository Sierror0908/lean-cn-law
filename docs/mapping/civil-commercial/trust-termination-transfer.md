---

## 信托终止后的权利归属与清算

[《中华人民共和国信托法》](https://www.nfra.gov.cn/cbircweb/download/downloadPdf?docId=879933&itemId=927&zcfg=0#page=3) · cn_03_016 · 施行日 2001-10-01 · 核对日 2026-12-15

模块 `CnLaw.Semantics.CivilCommercial.Trust.Termination` · 命名空间 `CnLaw.Semantics.Trust.Termination`

| 条文 | 前提、结果与边界 | 定理 |
| --- | --- | --- |
| 54 | 先依文件。无规定才依次查受益人或其继承人、委托人或其继承人。前序未明不能直接进入后序，第一顺位成立排除另外两条路径。 | `instrument_controls`, `settlor_last`, `priority_exclusive`, `earlier_uncertain` |
| 55 | 归属依据成立且已具体确定归属人，在向其转移财产过程中，信托视为存续且归属人视为受益人。仅有指定或已经完成转移均不足。 | `no_transfer`, `recipient_needed`, `statutory_transfer` |
| 56 | 信托终止后，法院依第17条执行原信托财产时，以权利归属人为被执行人。转移期间的拟制不能证明已依法执行。 | `respondent_iff`, `distinct_execution` |
| 57 | 受托人依法行使报酬或补偿请求权时可选择留置财产，或向归属人请求。请求对象错误不排除留置。按第35–37条等分别核定基础权利。 | `wrong_addressee`, `no_underlying_right`, `claim_needs_recipient` |
| 58 | 终止即应作清算报告。限报告已列事项、适格主体无异议且排除受托人不正当行为时才据此免责。无异议待核不等于已无异议。 | `release_iff`, `unlisted`, `misconduct_defeats_release`, `unresolved_objections` |

普通信托，每次核对同一财产和报告事项。第52、53条的终止事实另查。受托人辞任本身不证明信托终止。无效指定、继承份额、多人异议、公益信托第59、70–72条另核。信托公司另见[管理办法第45–47条](https://www.ssf.gov.cn/portal/rootfiles/2025/12/10/1767095839146210-1767095839152752.pdf#page=15)（2026-01-01施行）。

独立 Norm 对照和法学复核均待开展。本专题不主张立法缺陷。
