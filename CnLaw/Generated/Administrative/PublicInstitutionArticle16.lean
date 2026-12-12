import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.PublicInstitutionArticle16 — 事业单位人事管理条例（第十六条节录）（自动生成结构骨架）

来源：`corpus/public_institution_article_16.md`
共 1 条，1 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.PublicInstitutionArticle16
open CnLaw

def sec_16 : Sec :=
  { id := "public_institution_article_16#art16"
    lawId := "public_institution_article_16"
    articleNo := 16
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/public_institution_article_16.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_16]

def statute : Statute :=
  { id := "public_institution_article_16"
    titleZh := "事业单位人事管理条例（第十六条节录）"
    titleEn := "Regulations on Personnel Management of Public Institutions (Article 16 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2014-02-26"
    effectiveDate := "2014-07-01"
    chinaLawPath := ""
    expectedStartArticle := 16
    sections := sections }

end CnLaw.Generated.PublicInstitutionArticle16
