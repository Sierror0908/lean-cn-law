import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.WorkTimeWageConversion2025 — 人力资源社会保障部关于职工全年月平均工作时间和工资折算问题的通知（自动生成结构骨架）

来源：`corpus/work_time_wage_conversion_2025.md`
共 1 个无条号正文节点，3 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.WorkTimeWageConversion2025
open CnLaw

def sec_0 : Sec :=
  { id := "work_time_wage_conversion_2025#body"
    lawId := "work_time_wage_conversion_2025"
    articleNo := 0
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/work_time_wage_conversion_2025.md"
    lineNo := 15 }

def sections : List Sec :=
  [sec_0]

def statute : Statute :=
  { id := "work_time_wage_conversion_2025"
    titleZh := "人力资源社会保障部关于职工全年月平均工作时间和工资折算问题的通知"
    titleEn := "MOHRSS Notice on Average Working Time and Wage Conversion"
    level := NormLevel.normativeDocument
    enactedDate := "2025-01-01"
    effectiveDate := "2025-01-01"
    chinaLawPath := ""
    expectedStartArticle := 0
    sections := sections }

end CnLaw.Generated.WorkTimeWageConversion2025
