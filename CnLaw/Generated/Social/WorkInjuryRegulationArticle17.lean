import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.WorkInjuryRegulationArticle17 — 工伤保险条例（第十七条节录）（自动生成结构骨架）

来源：`corpus/work_injury_regulation_article_17.md`
共 1 条，4 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.WorkInjuryRegulationArticle17
open CnLaw

def sec_17 : Sec :=
  { id := "work_injury_regulation_article_17#art17"
    lawId := "work_injury_regulation_article_17"
    articleNo := 17
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce), ("4", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay, OpenTextureTag.reasonableScope]
    sourceFile := "corpus/work_injury_regulation_article_17.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_17]

def statute : Statute :=
  { id := "work_injury_regulation_article_17"
    titleZh := "工伤保险条例（第十七条节录）"
    titleEn := "Regulation on Work Injury Insurance (Article 17 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2003-04-27"
    effectiveDate := "2011-01-01"
    chinaLawPath := ""
    expectedStartArticle := 17
    sections := sections }

end CnLaw.Generated.WorkInjuryRegulationArticle17
