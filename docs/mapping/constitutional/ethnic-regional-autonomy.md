## 自治地方的建立、自治机关人员与条例报批

[《中华人民共和国民族区域自治法》](https://xzfy.moj.gov.cn/c/2021-01-06/487588.shtml)（`cn_02_009`）于 1984 年通过，[2001 年修正决定](https://zfgb.fujian.gov.cn//7533)自 2001-02-28 公布之日起施行。[现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)截至 2026-08-28 仍列该版。2026-12-17 逐字核对司法部网页与固定镜像，所引文字一致。

模块 `CnLaw.Semantics.Constitutional.EthnicRegionalAutonomy.Organs`，命名空间 `CnLaw.Semantics.EthnicRegionalAutonomy.Organs`。每次只核同一地方、同一事项、同一时点。事实取已证实、已否定、未定三种状态。对同一事实的矛盾证据按未定输入。

| 条款 | 核验条件和边界 | 定理 |
| --- | --- | --- |
| 14(1) | 建立、划界、定名分别查上级国家机关会同有关地方国家机关、和有关民族代表充分协商拟定、先拟后报及依法报请。报请本身不能证明已批准。 | `initial_steps` |
| 14(2) | 只查已定界线的变动。确有需要仍不能免除法定程序。上级国家机关有关部门和自治机关须充分协商拟定，随后依法报请。若声称程序已履行却欠缺必要步骤，步骤判断为否，禁止是否触发未定。未核实确有需要时不判拟报步骤。 | `need_no_waiver`、`consultation_missing`、`inconsistent_procedure` |
| 15(2) | 自治地方政府向本级人大和上一级国家行政机关负责并报告工作。按一般责任持续的读法，闭会期间另查本级人大常委会。只核责任关系，不要求同日作报告。 | `recess_requirements`、`recess_matters` |
| 16(3)、17(1) | 实行区域自治的民族的公民担任常委会主任或至少一名副主任即可，两类均符合也可以。自治区主席、自治州州长、自治县县长须本人符合。副主任符合不能补足正职身份。名册、民族和职务由外部核实，非对应正职未定。 | `standing_iff`、`chief_iff`、`wrong_office`、`deputy_only` |
| 17(1)、18 | 政府其他组成人员与自治机关所属工作部门干部，分组核实范围及实行区域自治的民族和其他少数民族人员的合理配备。合理性由外部评价，不设比例。作为取证约定，某组评价未覆盖两类人员时，该组结果未定。 | `both_staffs`、`department_unassessed` |
| 19 | 本级人大有权依当地民族的政治、经济和文化特点制定自治条例和单行条例。政府作为制定者时未定。把制定核验结果传入相应层级的批准判断。自治区须全国人大常委会批准。 | `government_not_congress`、`regional_requires_national` |
| 19 | 自治州、自治县须报所属省、自治区或直辖市人大常委会批准。向全国人大常委会和国务院备案，两处缺一即不齐备。备案与生效所需批准分查。实际隶属、有效批准及备案分别取证，不推算公布或施行日。 | `lower_approval`、`two_filings`、`municipal_separation`、`filing_lists_differ` |

[宪法第 116 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_175349a7be7e4765a8bbe77b6d161232.html)列省或自治区，备案明列全国人大常委会。本法第 19 条还列直辖市和国务院。[立法法第 85 条及第 109 条第 1 款第 3 项](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_4e6af5cd28844e98b847ac2d7c0487a4.html)也分别列明批准层级和两处备案。仅比较明列范围，不能从宪法未列国务院推出禁止向其备案。报送主体和期限未建模。

第 20 条仅衔接既有 `CnLaw.Semantics.StatutoryPeriods.Autonomy`。上级国家机关的决议、决定、命令和指示不适合当地实际情况时，自治机关可以报经该上级国家机关批准后变通或停止执行。上级机关应在收到报告之日起 60 日内答复。`authorization_iff` 和 `late_approval` 区分批准与答复及时性，逾期未答不能代替批准。本次未重证或登记该条。
