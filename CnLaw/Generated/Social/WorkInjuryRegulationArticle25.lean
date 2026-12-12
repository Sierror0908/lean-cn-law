import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.WorkInjuryRegulationArticle25 — 工伤保险条例（第二十五条节录）（自动生成结构骨架）

来源：`corpus/work_injury_regulation_article_25.md`
共 1 条，2 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.WorkInjuryRegulationArticle25
open CnLaw

def sec_25 : Sec :=
  { id := "work_injury_regulation_article_25#art25"
    lawId := "work_injury_regulation_article_25"
    articleNo := 25
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay, OpenTextureTag.reasonableScope]
    sourceFile := "corpus/work_injury_regulation_article_25.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_25]

def statute : Statute :=
  { id := "work_injury_regulation_article_25"
    titleZh := "工伤保险条例（第二十五条节录）"
    titleEn := "Work Injury Insurance Regulations (Article 25 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2003-04-27"
    effectiveDate := "2011-01-01"
    chinaLawPath := ""
    expectedStartArticle := 25
    sections := sections }

end CnLaw.Generated.WorkInjuryRegulationArticle25
