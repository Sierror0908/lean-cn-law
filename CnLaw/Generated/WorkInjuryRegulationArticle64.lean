import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.WorkInjuryRegulationArticle64 — 工伤保险条例（第六十四条节录）（自动生成结构骨架）

来源：`corpus/work_injury_regulation_article_64.md`
共 1 条，2 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.WorkInjuryRegulationArticle64
open CnLaw

def sec_64 : Sec :=
  { id := "work_injury_regulation_article_64#art64"
    lawId := "work_injury_regulation_article_64"
    articleNo := 64
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/work_injury_regulation_article_64.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_64]

def statute : Statute :=
  { id := "work_injury_regulation_article_64"
    titleZh := "工伤保险条例（第六十四条节录）"
    titleEn := "Work Injury Insurance Regulations (Article 64 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2003-04-27"
    effectiveDate := "2011-01-01"
    chinaLawPath := ""
    expectedStartArticle := 64
    sections := sections }

end CnLaw.Generated.WorkInjuryRegulationArticle64
