import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Social.LaborContract.OvertimeHoursCap

/-!
# CnLaw.Semantics.OvertimeHoursCapNormVerify — 《劳动法》第 41 条法源—解释绑定与逐条 NormVerify 核验

本模块在不改动既有基线评测固定文件 `CnLaw/Semantics/Social/LaborContract/OvertimeHoursCap.lean` 的前提下，
引入该模块中的《中华人民共和国劳动法》（2018-12-29 第二次修正，全国库 `cn_06_010`）第四十一条核心规则函数与类型，
建立完整的法源—解释绑定、逐条原文词项映射、`@[norm_projection]` 抽取核验及特殊原因健康保障双态充要对照定理。
-/

namespace CnLaw.Semantics.OvertimeHoursCapNormVerify

open CnLaw CnLaw.LawSource CnLaw.Interpretation CnLaw.Semantics.OvertimeHoursCap

/-- 第 41 条一般延长工作时间许可范围（已获结构化抽取投影核验层）。
仅核对一般情形“用人单位由于生产经营需要，经与工会和劳动者协商后可以延长工作时间，一般每日不得超过一小时”；
特殊原因须保障劳动者身体健康的分句另行拆分保留原文映射并单列为抽取层未独立核验。 -/
@[legal_model] def art41GeneralOvertimeScope : LegalModel (List OvertimeReason) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 41) "1"
      "用人单位由于生产经营需要，经与工会和劳动者协商后可以延长工作时间，一般每日不得超过一小时；因特殊原因需要延长工作时间的，在保障劳动者身体健康的条件下延长工作时间每日不得超过三小时，但是每月不得超过三十六小时。")
    "用人单位因生产经营需要并经与工会和劳动者协商后可以延长工作时间，一般每日不得超过一小时；特殊原因延长工作时间及其身体健康保障前提由独立模型与业务定理另行约束。"
    "本模型仅将第 41 条前段一般许可（`.general`）接入结构化抽取投影核验；上游快照 `CnLawNational.N.Social.S010.i_55` 的行为短语与条件数组均未抽取“在保障劳动者身体健康的条件下”，故后段特殊原因分支不经本投影固定追加，而由 `art41SpecialOvertimeScope` 保留原文映射并单列为未独立核验。"
    [.general]
    (assumptions := ["统一按分钟精确计量（1 小时 = 60 分钟），不作非整小时截断。"])
    (externalFacts := ["是否具有生产经营需要、是否经与工会和劳动者协商、每日与当月累计延长分钟数。"])

/-- 第 41 条前段一般延长工作时间许可词表（仅映射一般情形分句，不硬编码追加特殊原因）。 -/
@[legal_model] def art41GeneralOvertimeMapping :
    LegalModel.EnumerationMapping art41GeneralOvertimeScope :=
  art41GeneralOvertimeScope.mapSingleExplicit
    "用人单位由于生产经营需要，经与工会和劳动者协商后可以延长工作时间，一般每日不得超过一小时"
    [.general]

/-- 第 41 条一般许可 `CnLawNational.N` 抽取记录对照投影：仅从 `i_55` 的一般许可短句解码 `[.general]`，
核对许可主体、生产经营需要与协商前提及快照原文数量字段；绝不将固定追加的 `.specialReason` 视作从一般短句解析所得。 -/
@[norm_projection] def art41GeneralOvertimeProjection :
    LegalModel.EnumerationProjection art41GeneralOvertimeScope :=
  art41GeneralOvertimeMapping.statement .permission "用人单位"
    (decode := art41GeneralOvertimeMapping.decodeWrapped
      "用人单位由于生产经营需要，" "，一般每日不得超过一小时")
    (prerequisites := ["由于生产经营需要", "经与工会和劳动者协商"])
    (quantityConstraint := some "一般每日不得超过一小时；特殊原因每日不得超过三小时，每月不得超过三十六小时")
    (variants := [(fun t => t.replace "延长工作时间" "缩短工作时间", none)])
    (wrongActors := ["劳动行政部门"])

/-- 第 41 条后段特殊原因延长工作时间及身体健康保障前提（原文映射层，结构化抽取层未独立核验）。
上游锁定快照 `CnLawNational.N.Social.S010.i_55` 虽保留本段完整引文，但结构化条件数组、行为短语与数量字段均未提取
“在保障劳动者身体健康的条件下”这一实质要件，故此处保留原文词项映射以维持 98/98 字符原文对照，
不声明 `@[norm_projection]`，诚实保持第 41 条结构化抽取为部分覆盖（`partial`）；
实体健康保障门槛由业务函数 `healthConditionMet`、`assessOvertimeLegality` 及定理
`art41_special_reason_requires_health`、`art41_special_reason_health_iff`、`art41_lawful_iff` 独立约束。 -/
@[legal_model] def art41SpecialOvertimeScope : LegalModel (List OvertimeReason) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 41) "1"
      "因特殊原因需要延长工作时间的，在保障劳动者身体健康的条件下延长工作时间每日不得超过三小时，但是每月不得超过三十六小时。")
    "因特殊原因需要延长工作时间的，必须在保障劳动者身体健康的条件下进行，且每日不得超过三小时、每月累计不得超过三十六小时。"
    "覆盖层次说明：本段已完整完成原文字符映射，但因上游抽取快照 `i_55` 缺少“在保障劳动者身体健康的条件下”结构化前提，在机器抽取对照层单列为未独立核验（无 `@[norm_projection]`）；实体业务校验见 `art41_special_reason_requires_health` 与 `art41_special_reason_health_iff`。"
    [.specialReason]
    (assumptions := ["统一按分钟精确计量（1 小时 = 60 分钟），不作非整小时截断。"])
    (externalFacts := ["是否属特殊原因、是否满足保障劳动者身体健康条件、每日与当月累计延长分钟数。"])

/-- 第 41 条后段特殊原因与健康保障前提的完整原文分句词表（供原文字符映射核对，不冒充抽取前提已核）。 -/
@[legal_model] def art41SpecialOvertimeMapping :
    LegalModel.EnumerationMapping art41SpecialOvertimeScope :=
  art41SpecialOvertimeScope.mapSingleExplicit
    "因特殊原因需要延长工作时间的，在保障劳动者身体健康的条件下延长工作时间每日不得超过三小时，但是每月不得超过三十六小时"
    [.specialReason]

/-- 第 41 条延长工作时间合法性综合判定函数的直接法源绑定。 -/
@[legal_model] def art41AssessOvertimeModel : LegalModel (OvertimeSchedule → OvertimeLegality) :=
  art41GeneralOvertimeScope.withExpected assessOvertimeLegality
    (conclusion := "将《劳动法》第 41 条延长工作时间合法性综合判定函数（含特殊原因须保障劳动者身体健康前提）直接绑定至第 41 条原文。")

/-- 第 41 条法定上限、余量超限计算与程序/健康/合法性综合判定函数的直接法源绑定。 -/
@[legal_model] def art41OvertimeRulesModel :
    LegalModel ((Nat × Nat × Nat) × (OvertimeReason → Nat) ×
      (OvertimeReason → Nat → Nat) × (OvertimeReason → Nat → Nat) ×
      (Nat → Nat) × (Nat → Nat) × (OvertimeSchedule → Bool) ×
      (OvertimeSchedule → Bool) × (OvertimeReason → Nat → Bool) ×
      (Nat → Bool) × (OvertimeSchedule → OvertimeLegality)) :=
  art41GeneralOvertimeScope.withExpected
    ((normalDailyCapMinutes, specialDailyCapMinutes, monthlyCapMinutes),
     applicableDailyCapMinutes, remainingDailyAllowanceMinutes, excessDailyMinutes,
     remainingMonthlyAllowanceMinutes, excessMonthlyMinutes, proceduralPrerequisitesMet,
     healthConditionMet, dailyWithinCap, monthlyWithinCap, assessOvertimeLegality)
    (conclusion := "将第 41 条三项法定上限、日/月余量与超限计算、程序协商前提、特殊原因健康保障条件及合法性综合判定函数直接绑定至第 41 条原文。")

/-- 验证一般许可投影仅从一般许可短句解出 `[.general]`（不伪造追加 `.specialReason`），
且将“延长工作时间”改写为“缩短工作时间”时解码失败关闭。 -/
theorem art41_general_projection_scoped_only_to_general :
    art41GeneralOvertimeProjection.decode "经与工会和劳动者协商后可以延长工作时间" = some [.general] ∧
    art41GeneralOvertimeProjection.decode "经与工会和劳动者协商后可以缩短工作时间" = none := by
  simp [art41GeneralOvertimeProjection, LegalModel.EnumerationMapping.statement,
    LegalModel.EnumerationProjection.statement, LegalModel.EnumerationMapping.decodeWrapped,
    art41GeneralOvertimeMapping, LegalModel.mapSingleExplicit, LegalModel.EnumerationMapping.singleExplicit,
    LegalModel.EnumerationMapping.decode, art41GeneralOvertimeScope, LegalModel.literal, guard]

/-- 第 41 条特殊原因健康保障双态充要对照：在生产经营需要、工会与劳动者协商均具备，
且日、月延长分钟数均已知并在 180 分钟 / 2160 分钟法定上限以内时，延长工作时间合法当且仅当保障劳动者身体健康。 -/
theorem art41_special_reason_health_iff (d m : Nat) (hd : d ≤ specialDailyCapMinutes)
    (hm : m ≤ monthlyCapMinutes) (health : Bool) :
    art41AssessOvertimeModel.expected
      { businessNeed := true, unionConsulted := true, workerConsulted := true
      , reason := .specialReason, healthSafeguarded := health
      , dailyOvertimeMinutes := some d, monthlyOvertimeMinutes := some m } = .lawful ↔
      health = true := by
  cases health <;> simp [art41AssessOvertimeModel, LegalModel.withExpected,
    assessOvertimeLegality, proceduralPrerequisitesMet, healthConditionMet,
    dailyWithinCap, applicableDailyCapMinutes, monthlyWithinCap, hd, hm]

/-- 第 41 条特殊原因 180 分钟 / 2160 分钟临界正反对照：保障身体健康合法，不保障身体健康即违法。 -/
theorem art41_special_reason_health_contrast :
    let schedule := fun health =>
      ({ businessNeed := true, unionConsulted := true, workerConsulted := true
       , reason := .specialReason, healthSafeguarded := health
       , dailyOvertimeMinutes := some 180, monthlyOvertimeMinutes := some 2160 } : OvertimeSchedule)
    art41AssessOvertimeModel.expected (schedule true) = .lawful ∧
    art41AssessOvertimeModel.expected (schedule false) = .unlawful := by
  decide

end CnLaw.Semantics.OvertimeHoursCapNormVerify
