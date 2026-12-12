import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.SocialInsuranceAdministrationArticle46 — 社会保险经办条例（第四十六条节录）（自动生成结构骨架）

来源：`corpus/social_insurance_administration_article_46.md`
共 1 条，1 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.SocialInsuranceAdministrationArticle46
open CnLaw

def sec_46 : Sec :=
  { id := "social_insurance_administration_article_46#art46"
    lawId := "social_insurance_administration_article_46"
    articleNo := 46
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/social_insurance_administration_article_46.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_46]

def statute : Statute :=
  { id := "social_insurance_administration_article_46"
    titleZh := "社会保险经办条例（第四十六条节录）"
    titleEn := "Social Insurance Administration Regulations (Article 46 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2023-08-16"
    effectiveDate := "2023-12-01"
    chinaLawPath := ""
    expectedStartArticle := 46
    sections := sections }

end CnLaw.Generated.SocialInsuranceAdministrationArticle46
