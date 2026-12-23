## 行政诉讼中申请再审是否影响执行

模块 `CnLaw.Semantics.Procedural.AdministrativeLitigation.RetrialExecution`，命名空间 `CnLaw.Semantics.AdministrativeLitigation.RetrialExecution`。

[《中华人民共和国行政诉讼法》](https://wb.flk.npc.gov.cn/flfg/PDF/23d1a3847d2440d88dda4ccc34f39ef2.pdf)（`cn_09_002`），[2017-06-27 第二次修正，2017-07-01 施行](https://www.spp.gov.cn/zdgz/201706/t20170628_194097.shtml)。2026-12-19 核对全国人大常委会公报，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/行政诉讼法` 一致。检索[2026-08-28 现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)及此后修改决定，未见已通过的新版本。

| 条款项 | 核验场景和边界 | 定理 |
| --- | --- | --- |
| 90 | 当事人认为生效判决或裁定确有错误，可向上一级法院申请再审。已申请时，申请本身不停止执行。文书不明或为调解书，两问均待核。 | `petition_effects_iff`、`petition_effects_negative`、`petition_missing_doc` |
| 91(1.2, 1.5) | 新证据须足以推翻原裁判。程序违法须可能影响公正审判。任一路成立即触发应当再审。两路均排除但其余六项是否有任一成立仍未核清时，结论待定。 | `retrial_ground_positive`、`retrial_ground_negative` |
| 94, 90 | 判决、裁定、调解书生效后，负有义务的当事人必须履行。即使对判决或裁定已申请再审，单凭申请也不能免去该义务。 | `execution_duty_scope`、`petition_and_duty` |
| 95 | 公民、法人或其他组织拒履，适格行政机关或第三人可向一审法院申请。行政机关自行执行另查法定依据，缺证不影响已成立的申请路径。义务人类别未明、以行政机关身份负担义务或文书生效待查时，三项均待核。 | `private_execution_routes`、`private_execution_status` |
| 96(1.1, 1.3) | 行政机关拒履，一审法院可公告。即使可公告，也须有应退罚款或应付款额才可通知银行从该机关账户划拨。未确认义务人以行政机关身份负担义务或文书生效待查时，公告和划拨均待核。 | `agency_execution_measures`、`agency_refund_or_payment`、`agency_execution_status` |
| 94–96 | 同一义务人按第95条被申请执行的条件成立时，第96条两项权限均不作判断。文书或义务人未核定、文书未生效却报拒履时，两条路径均待核。 | `refusal_routes_exclusive`、`execution_unknown_doc`、`execution_debtor_unverified`、`execution_inconsistent_refusal` |
| 97 | 行政行为须同时满足法定期限内未诉和未履行。法定期限内已起诉或已履行即排除本条共同条件。行政机关申请法院和自行执行各查其余条件，主体不符则待核。 | `act_execution_conditions`、`act_execution_negative`、`act_execution_outside` |

第91条限程序条件已具备的当事人申请，其余六项合并由外部核实。第95、96条按同一文书和同一给付核对，拒绝履行须单独取证。主体不符或材料冲突时相关事实交回核实。第96条仅查公告与划拨。第97条由外部核定期间，期限未满且尚未起诉时未诉条件待核。

[最高法行政诉讼法解释](https://www.court.gov.cn/zixun/xiangqing/80342.html)（2018-02-08 施行）第116、118条涉及申请审查及决定再审后的中止与例外，第152至158条涉及执行申请、期间和管辖。上述细则不在模型内。可申请不代表法院准予执行。
