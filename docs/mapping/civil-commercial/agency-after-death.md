## 《民法典》被代理人死亡后的代理行为（`CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencyAfterDeath.lean`）

依据 `corpus/civil_code_general.md` 总则编第七章第三节。委托代理事实由外部查明，包括应知、继承人承认及行为目的。事件序号表示先后，不按日取整。首次实施指同一事务的实际代理，单纯准备不计。第 174 条第 2 款关于法人、非法人组织终止的参照适用留在模型外。

| 条款与边界 | 可执行定义 | 全称定理 |
|---|---|---|
| 第 173 条第 4 项被代理人死亡一支。非自然人、待评行为不晚于死亡、超出原授权、有其他终止事由或首次实施晚于待评行为均在范围外 | `Facts`, `deathGround`, `inScope` | `outside_iff` |
| 第 174 条第 1 款四项择一与四项全无 | `assess`, `Result` | `effective_iff`, `no_basis_iff` |
| 明知或应知排除第 1 项。仅改变明知事实影响结果的充要条件 | `knows`, `shouldKnow` | `aware_iff`, `knowledge_changes_iff` |
| 前三项排除且明知时，第 4 项严格要求死亡前已经实施并为继承人利益继续代理 | `firstAct`, `death`, `forHeirsBenefit` | `continuation_iff`, `late_start` |
