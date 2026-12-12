import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.PublicInstitutionPersonnelArticle14 — 事业单位人事管理条例（第十四条节录）（自动生成结构骨架）

来源：`corpus/public_institution_personnel_article_14.md`
共 1 条，1 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.PublicInstitutionPersonnelArticle14
open CnLaw

def sec_14 : Sec :=
  { id := "public_institution_personnel_article_14#art14"
    lawId := "public_institution_personnel_article_14"
    articleNo := 14
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/public_institution_personnel_article_14.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_14]

def statute : Statute :=
  { id := "public_institution_personnel_article_14"
    titleZh := "事业单位人事管理条例（第十四条节录）"
    titleEn := "Regulations on Personnel Management in Public Institutions (Article 14 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2014-04-25"
    effectiveDate := "2014-07-01"
    chinaLawPath := ""
    expectedStartArticle := 14
    sections := sections }

end CnLaw.Generated.PublicInstitutionPersonnelArticle14
