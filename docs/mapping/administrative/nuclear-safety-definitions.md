## 《核安全法》第 93 条用语定义专题（CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyDefinitions.lean）

定位与认领：本模块与 `CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyCore.lean` 分工互补，同属认领 [#1249](https://github.com/lean-cn-law/lean-cn-law/issues/1249)。文本来源为仓内骨架 `CnLawNational/N/Administrative/S066/Part002.lean` 第 93 条（i_170–i_179 共 10 项 = 第 1 款导语 + 9 个定义用语），已逐项积极核对款号、归属条文 `s_93` 与 definition 类别，正向核验通过（positive verification）。共 10 条公开定理。

| 法定条款项 / 问题组 | 建模符号 | 证明定理 |
|---|---|---|
| 核事故（第 93 条第 2 款）：来源合取结构为「来源四项至少一项（核燃料、放射性产物、放射性废物、运入运出核设施的核材料）∧（危害类型至少一项（放射性、毒害性、爆炸性、其他危害性）∨ 一系列事故）」；无来源者永不构成核事故，「或者」读作含括析取（单次危害事故与一系列事故可并存） | `NuclearAccidentFacts`, `isNuclearAccident` | `art93_nuclearAccident_iff`, `art93_nuclearAccident_requires_source`, `art93_nuclearAccident_boundary_concrete` |
| 核安全设备（第 93 条第 5 款）：「在核设施中使用 ∧ 执行核安全功能 ∧ 为设备」三条件合取；不执行核安全功能者永不构成（与子类标记无关）。「包括核安全机械设备和核安全电气设备」为说明性列举，子类标记全假时三条件齐备仍成立、仅有子类标记而核心条件不备不成立——标记本身不产生资格 | `NuclearSafetyEquipmentFacts`, `isNuclearSafetyEquipment` | `art93_nuclearSafetyEquipment_iff`, `art93_equipment_requires_safety_function`, `art93_nuclearSafetyEquipment_boundary_concrete` |
| 乏燃料（第 93 条第 6 款）：「核燃料 ∧ 在反应堆堆芯内受过辐照 ∧ 从堆芯永久卸出」三条件合取；边界算例逐一翻转任一字段（非核燃料、未受辐照、未永久卸出）即不成立 | `SpentFuelFacts`, `isSpentFuel` | `art93_spentFuel_iff`, `art93_spentFuel_boundary_concrete` |
| 停闭（第 93 条第 7 款）：「已经停止运行 ∧ 不再启动」合取；翻转其一（已经停止但仍将启动，或尚未停止但不再启动）均不成立 | `ShutdownFacts`, `isShutdown` | `art93_shutdown_iff`, `art93_shutdown_boundary_concrete` |

**其余 5 个定义用语的处置：**核设施营运单位（第 93 条第 4 款）已在 `NuclearSafetyCore` B 组建模（`OperatorFacts`/`isNuclearOperator`，锚 i_173 并衔接第 79、85 条），本模块只作交叉引用、不重复定义。纵深防御（第 3 款）、退役（第 8 款）、经验反馈（第 9 款）、托运人（第 10 款）四项**已由后续模块 `NuclearSafetyScopeDefinitions` 按外部认定 Bool 条件组合补建**（其文件头记录原「不建模」理由与补建口径：目的条款 excluded、「等」字非封闭列举以外部认定字段处理、经验反馈六步合取为最强读法）；至此第 93 条 9 个定义用语全部有条件组合模型，本节原处置不改。

**建模边界：**各 `Facts` 布尔字段均为定义文本条件的外部认定参数，模块只刻画条件组合；不主张词与词之间的不交/排斥关系（如乏燃料与放射性废物、核材料分类之间），未发现定义文本自身的重叠矛盾，不作任何缺陷断言。
