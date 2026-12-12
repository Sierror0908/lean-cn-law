import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.WorkInjuryRegulationArticles26To28 — 工伤保险条例（第二十六条至第二十八条节录）（自动生成结构骨架）

来源：`corpus/work_injury_regulation_articles_26_28.md`
共 3 条，3 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.WorkInjuryRegulationArticles26To28
open CnLaw

def sec_26 : Sec :=
  { id := "work_injury_regulation_articles_26_28#art26"
    lawId := "work_injury_regulation_articles_26_28"
    articleNo := 26
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/work_injury_regulation_articles_26_28.md"
    lineNo := 9 }

def sec_27 : Sec :=
  { id := "work_injury_regulation_articles_26_28#art27"
    lawId := "work_injury_regulation_articles_26_28"
    articleNo := 27
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/work_injury_regulation_articles_26_28.md"
    lineNo := 11 }

def sec_28 : Sec :=
  { id := "work_injury_regulation_articles_26_28#art28"
    lawId := "work_injury_regulation_articles_26_28"
    articleNo := 28
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/work_injury_regulation_articles_26_28.md"
    lineNo := 13 }

def sections : List Sec :=
  [sec_26, sec_27, sec_28]

def statute : Statute :=
  { id := "work_injury_regulation_articles_26_28"
    titleZh := "工伤保险条例（第二十六条至第二十八条节录）"
    titleEn := "Regulation on Work Injury Insurance (Articles 26–28 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2003-04-27"
    effectiveDate := "2011-01-01"
    chinaLawPath := ""
    expectedStartArticle := 26
    sections := sections }

end CnLaw.Generated.WorkInjuryRegulationArticles26To28
