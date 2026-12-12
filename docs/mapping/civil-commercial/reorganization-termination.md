## 重整期间终止重整并宣告破产 (`CnLaw/Semantics/CivilCommercial/Bankruptcy/ReorganizationTermination.lean`)

[《企业破产法》第78条 (2007-06-01)](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html) 按第72条确定重整期间。管理人或利害关系人请求，且具备任一事由，法院应裁定终止重整程序并宣告债务人破产。第（一）项要求经营和财产状况均继续恶化且缺乏挽救可能。第（二）项涵盖债务人欺诈、恶意减少债务人财产或其他显著不利于债权人的行为。第（三）项要求债务人行为致管理人无法履职。后两项即使仍可挽救也适用。仅经营恶化不足。本条未触发不排除第79条第3款、第88条等其他依据。

模型以已认定的事实为输入。仅将缺乏挽救可能改为仍可挽救，恰在期间与请求条件齐备且原先仅第（一）项成立时，才会改变本条裁判义务。

| 建模符号 | 全称定理 |
|---|---|
| `Art78Facts`, `art78Duty` | `art78_trigger_iff`, `art78_missing_prerequisite`, `art78_deterioration_only`, `art78_rescuable`, `art78_debtor_prevents_performance`, `art78_rescue_changes_duty_iff` |
