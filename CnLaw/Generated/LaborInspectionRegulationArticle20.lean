import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.LaborInspectionRegulationArticle20 — 劳动保障监察条例（第二十条节录）（自动生成结构骨架）

来源：`corpus/labor_inspection_regulation_article_20.md`
共 1 条，2 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.LaborInspectionRegulationArticle20
open CnLaw

def sec_20 : Sec :=
  { id := "labor_inspection_regulation_article_20#art20"
    lawId := "labor_inspection_regulation_article_20"
    articleNo := 20
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/labor_inspection_regulation_article_20.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_20]

def statute : Statute :=
  { id := "labor_inspection_regulation_article_20"
    titleZh := "劳动保障监察条例（第二十条节录）"
    titleEn := "Regulations on Labor Security Inspection (Article 20 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2004-10-26"
    effectiveDate := "2004-12-01"
    chinaLawPath := ""
    expectedStartArticle := 20
    sections := sections }

end CnLaw.Generated.LaborInspectionRegulationArticle20
