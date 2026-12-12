import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.WorkInjuryRegulationArticle44 — 工伤保险条例（第四十四条节录）（自动生成结构骨架）

来源：`corpus/work_injury_regulation_article_44.md`
共 1 条，1 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.WorkInjuryRegulationArticle44
open CnLaw

def sec_44 : Sec :=
  { id := "work_injury_regulation_article_44#art44"
    lawId := "work_injury_regulation_article_44"
    articleNo := 44
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/work_injury_regulation_article_44.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_44]

def statute : Statute :=
  { id := "work_injury_regulation_article_44"
    titleZh := "工伤保险条例（第四十四条节录）"
    titleEn := "Work Injury Insurance Regulations (Article 44 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2003-04-27"
    effectiveDate := "2011-01-01"
    chinaLawPath := ""
    expectedStartArticle := 44
    sections := sections }

end CnLaw.Generated.WorkInjuryRegulationArticle44
