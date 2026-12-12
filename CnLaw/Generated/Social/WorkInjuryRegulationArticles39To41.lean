import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.WorkInjuryRegulationArticles39To41 — 工伤保险条例（第三十九条至第四十一条节录）（自动生成结构骨架）

来源：`corpus/work_injury_regulation_articles_39_41.md`
共 3 条，5 款，3 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.WorkInjuryRegulationArticles39To41
open CnLaw

def sec_39 : Sec :=
  { id := "work_injury_regulation_articles_39_41#art39"
    lawId := "work_injury_regulation_articles_39_41"
    articleNo := 39
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3]]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/work_injury_regulation_articles_39_41.md"
    lineNo := 9 }

def sec_40 : Sec :=
  { id := "work_injury_regulation_articles_39_41#art40"
    lawId := "work_injury_regulation_articles_39_41"
    articleNo := 40
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/work_injury_regulation_articles_39_41.md"
    lineNo := 21 }

def sec_41 : Sec :=
  { id := "work_injury_regulation_articles_39_41#art41"
    lawId := "work_injury_regulation_articles_39_41"
    articleNo := 41
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/work_injury_regulation_articles_39_41.md"
    lineNo := 23 }

def sections : List Sec :=
  [sec_39, sec_40, sec_41]

def statute : Statute :=
  { id := "work_injury_regulation_articles_39_41"
    titleZh := "工伤保险条例（第三十九条至第四十一条节录）"
    titleEn := "Work Injury Insurance Regulations (Articles 39–41 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2003-04-27"
    effectiveDate := "2011-01-01"
    chinaLawPath := ""
    expectedStartArticle := 39
    sections := sections }

end CnLaw.Generated.WorkInjuryRegulationArticles39To41
