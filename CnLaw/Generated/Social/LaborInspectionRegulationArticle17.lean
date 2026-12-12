import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.LaborInspectionRegulationArticle17 — 劳动保障监察条例（第十七条节录）（自动生成结构骨架）

来源：`corpus/labor_inspection_regulation_article_17.md`
共 1 条，1 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.LaborInspectionRegulationArticle17
open CnLaw

def sec_17 : Sec :=
  { id := "labor_inspection_regulation_article_17#art17"
    lawId := "labor_inspection_regulation_article_17"
    articleNo := 17
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/labor_inspection_regulation_article_17.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_17]

def statute : Statute :=
  { id := "labor_inspection_regulation_article_17"
    titleZh := "劳动保障监察条例（第十七条节录）"
    titleEn := "Regulation on Labor and Social Security Inspection (Article 17 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2004-10-26"
    effectiveDate := "2004-12-01"
    chinaLawPath := ""
    expectedStartArticle := 17
    sections := sections }

end CnLaw.Generated.LaborInspectionRegulationArticle17
