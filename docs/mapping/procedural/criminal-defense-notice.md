## 刑事辩护的通知与申请分流（CriminalDefenseNotice）

`CnLaw/Semantics/Procedural/CriminalProcedure/CriminalDefenseNotice.lean` 对同一犯罪嫌疑人或被告人在同一阶段首次判断是否通知。以已核实的事实为输入，年龄按判断时周岁计。以下为自 2022 年 1 月 1 日起所列版本的交集，属于规则核验。

- [刑事诉讼法（2018 年 10 月 26 日第三次修正）](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_48b3b0c3f954448e996602a71fc6f878.html)第 35 条第 2、3 款、第 278 条、第 293 条与[法律援助法（2022 年 1 月 1 日施行）](https://sfj.beijing.gov.cn/sfj/zwgk/2024zcwj/744120751/fl91/744123065/index.html)第 25 条第 1 款第 1 至 7 项。未有效委托时，办案机关遇任一事由即应通知。分别输入盲、聋、哑与视听言语残疾，分别判断尚未完全丧失辨认或控制自己行为能力的精神病人和不能完全辨认自己行为的成年人。其余包括未成年人、可能判无期或死刑、复核申请、缺席审判和法律法规规定的其他人员。缺席审判由法院核查被告人及近亲属双方的委托。见 `aid_sources`、`duty_iff`、`each_ground`、`absent_iff`、`retained_blocks`。
- [最高法刑诉解释（2021 年 3 月 1 日施行）](https://www.court.gov.cn/fabu/xiangqing/286491.html)第 47、564 条及[两部门死刑复核法律援助规定（试行，2022 年 1 月 1 日施行）](https://www.court.gov.cn/zixun/xiangqing/339361.html)。高院复核死刑独立触发。最高法复核另核归属于被告人本人的有效申请，不将复核本身作为可能判死刑重复输入。无其他事由的成年被告人见 `review_boundary`。死缓期间故意犯罪案件依解释第 47 条第 3 款按相应阶段判断。
- 第 25 条第 2 款仅在其他普通程序审判中给法院通知裁量。见 `permission_iff`、`ordinary_age`、`acceptance`。刑诉法第 35 条第 1 款与法律援助法第 24 条另允许因经济困难或其他原因未委托者本人及近亲属申请。一般申请路径上，提出申请且经认定符合条件才输出指派义务，见 `application_iff`。申请与通知可并存，经济原因不改变通知，见 `notice_independent`。
- `overlapping` 证明多项重合只输出一个通知义务，不推定律师人数上限。`none_iff` 刻画全部空结果，包括已委托，或无强制事由且不在普通程序审判中。解释第 48 条等其他裁量依据、代申请效力认定、期限、律师资历、拒绝及更换均在范围外。
- 年龄示例不叠加地方规定和律师辩护全覆盖试点。[2017 年试点办法](https://www.court.gov.cn/fabu/xiangqing/62912.html)第 2 条第 3 款在其适用范围内要求对其他普通程序一审未委托辩护人的被告人也应通知。适用上述法条基线时须另核时间和地域。
