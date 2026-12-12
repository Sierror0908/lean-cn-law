import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.BeijingPensionAdjustment2025 — 关于2025年调整本市退休人员基本养老金的通知（自动生成结构骨架）

来源：`corpus/beijing_pension_adjustment_2025.md`
共 1 个无条号正文节点，4 款，10 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.BeijingPensionAdjustment2025
open CnLaw

def sec_0 : Sec :=
  { id := "beijing_pension_adjustment_2025#body"
    lawId := "beijing_pension_adjustment_2025"
    articleNo := 0
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce), ("4", Status.inForce)]
    childPaths := [[2, 1], [2, 2], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [2, 7, 1], [2, 7, 2], [2, 8], [4, 1], [4, 2]]
    openTexture := []
    sourceFile := "corpus/beijing_pension_adjustment_2025.md"
    lineNo := 13 }

def sections : List Sec :=
  [sec_0]

def statute : Statute :=
  { id := "beijing_pension_adjustment_2025"
    titleZh := "关于2025年调整本市退休人员基本养老金的通知"
    titleEn := "Beijing Notice on the 2025 Adjustment of Basic Pensions for Retirees"
    level := NormLevel.normativeDocument
    enactedDate := "2025-07-25"
    effectiveDate := "2025-01-01"
    chinaLawPath := ""
    expectedStartArticle := 0
    sections := sections }

end CnLaw.Generated.BeijingPensionAdjustment2025
