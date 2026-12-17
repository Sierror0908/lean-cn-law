# 追加一家高资质单位就可以共同承包吗？

[《中华人民共和国建筑法》](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230719_3165353.html)于2019-04-23 第二次修正并施行。第24至29条按实际参与主体分别核验。外部先确认同专业许可范围确实嵌套，给各许可范围和项目最低要求按能力从低到高编号，数值不表示资质证书的字面等级。单位名册须完整去重。

Lean · `CnLaw.Semantics.Economic.Construction.JointContracting`

| 条号与证明 | 命题 | 定理 |
|---|---|---|
| [24](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L43) | 应由一个单位完成、已拆分发包且承包单位至少两家 | `CnLaw.Semantics.Economic.Construction.JointContracting.division_iff` |
| [24](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L49) | 只有一个承接单位不触发该禁令 | `one_recipient` |
| [25](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L66) | 由承包人采购时，发包人指定物品、生产厂或供应商任一项即触发禁止 | `designation_iff` |
| [25](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L71) | 单独指定供应商已足够，采购分工不明则待定 | `supplier_alone` |
| [26](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L103) | 依法取得证书及业务范围同时满足 | `CnLaw.Semantics.Economic.Construction.JointContracting.qualification_iff` |
| [27](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L124) | 大型或结构复杂、至少两家、各自持证且范围满足 | `CnLaw.Semantics.Economic.Construction.JointContracting.joint_iff` |
| [27](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L132) | 两家持证时，许可上限按较低者确定 | `lower_limit` |
| [27](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L138) | 追加单位不能消除已经存在的超范围 | `no_upgrade` |
| [27](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L145) | 区分单一承包人、两家达标及持证情况未明 | `two_firms_boundary` |
| [28](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L166) | 整体转包或全部肢解后假借分包分别转包 | `CnLaw.Semantics.Economic.Construction.JointContracting.pass_iff` |
| [28](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L171) | 第24条前端未肢解发包仍可能在后端发生全部转包 | `award_and_pass_differ` |
| [29](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L205) | 部分工程、有资质、合同约定或建设单位认可、符合主体结构要求 | `subcontract_iff` |
| [29](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L215) | 认可可补约定缺失，不能补资质或放宽主体结构要求 | `approval_limits` |
| [29](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L234) | 交给无资质单位与分包后再分包独立判断 | `independent_bars` |
| [29](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L257) | 与第27条对照，两种连带责任须分别核实实际关系与履行范围 | `shared_scope` |
| [27](../../../CnLaw/Semantics/Economic/Construction/JointContracting.lean#L262) | 共同承包合同履行范围与第29条分包工程对建设单位的责任范围可以不同 | `separate_scopes` |

资质和工程类别、实际分包及合同责任关系均须外部认定。第24条的承包单位数按不同发包对象计，不能用合同份数或联合体内部人数代替。第29条第2款同时有总包按约对建设单位、分包按约对总包负责的规定，这里单独核对连带范围。未核事实保持待定，已知不符合的必要条件仍会阻断许可。

[《建设工程质量管理条例》第78条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e42ecef60e9146af83cf9846821fac6c.html)另有肢解发包、违法分包和转包的定义。[建市规〔2019〕1号第12条](https://gzw.sz.gov.cn/zwfw/cjwt/content/post_12631515.html)的行政认定另有钢结构工程例外及劳务作业区分。这里只核《建筑法》字面要求，不用输出直接判断行政违法、合同效力或赔偿数额。
