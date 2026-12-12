import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.WorkInjuryRegulationArticle35 — 工伤保险条例（第三十五条节录）（自动生成结构骨架）

来源：`corpus/work_injury_regulation_article_35.md`
共 1 条，2 款，3 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.WorkInjuryRegulationArticle35
open CnLaw

def sec_35 : Sec :=
  { id := "work_injury_regulation_article_35#art35"
    lawId := "work_injury_regulation_article_35"
    articleNo := 35
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3]]
    openTexture := []
    sourceFile := "corpus/work_injury_regulation_article_35.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_35]

def statute : Statute :=
  { id := "work_injury_regulation_article_35"
    titleZh := "工伤保险条例（第三十五条节录）"
    titleEn := "Work Injury Insurance Regulations (Article 35 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2003-04-27"
    effectiveDate := "2011-01-01"
    chinaLawPath := ""
    expectedStartArticle := 35
    sections := sections }

end CnLaw.Generated.WorkInjuryRegulationArticle35
