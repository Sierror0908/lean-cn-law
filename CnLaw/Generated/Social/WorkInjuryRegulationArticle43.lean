import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.WorkInjuryRegulationArticle43 — 工伤保险条例（第四十三条节录）（自动生成结构骨架）

来源：`corpus/work_injury_regulation_article_43.md`
共 1 条，4 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.WorkInjuryRegulationArticle43
open CnLaw

def sec_43 : Sec :=
  { id := "work_injury_regulation_article_43#art43"
    lawId := "work_injury_regulation_article_43"
    articleNo := 43
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce), ("4", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/work_injury_regulation_article_43.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_43]

def statute : Statute :=
  { id := "work_injury_regulation_article_43"
    titleZh := "工伤保险条例（第四十三条节录）"
    titleEn := "Work Injury Insurance Regulations (Article 43 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2003-04-27"
    effectiveDate := "2011-01-01"
    chinaLawPath := ""
    expectedStartArticle := 43
    sections := sections }

end CnLaw.Generated.WorkInjuryRegulationArticle43
