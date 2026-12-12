import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.WorkInjuryRegulationArticle37 — 工伤保险条例（第三十七条节录）（自动生成结构骨架）

来源：`corpus/work_injury_regulation_article_37.md`
共 1 条，1 款，2 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.WorkInjuryRegulationArticle37
open CnLaw

def sec_37 : Sec :=
  { id := "work_injury_regulation_article_37#art37"
    lawId := "work_injury_regulation_article_37"
    articleNo := 37
    status := Status.inForce
    subs := [("1", Status.inForce)]
    childPaths := [[1, 1], [1, 2]]
    openTexture := []
    sourceFile := "corpus/work_injury_regulation_article_37.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_37]

def statute : Statute :=
  { id := "work_injury_regulation_article_37"
    titleZh := "工伤保险条例（第三十七条节录）"
    titleEn := "Work Injury Insurance Regulations (Article 37 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2003-04-27"
    effectiveDate := "2011-01-01"
    chinaLawPath := ""
    expectedStartArticle := 37
    sections := sections }

end CnLaw.Generated.WorkInjuryRegulationArticle37
