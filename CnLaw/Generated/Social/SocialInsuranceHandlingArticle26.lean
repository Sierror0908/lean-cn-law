import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.SocialInsuranceHandlingArticle26 — 社会保险经办条例（第二十六条节录）（自动生成结构骨架）

来源：`corpus/social_insurance_handling_article_26.md`
共 1 条，2 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.SocialInsuranceHandlingArticle26
open CnLaw

def sec_26 : Sec :=
  { id := "social_insurance_handling_article_26#art26"
    lawId := "social_insurance_handling_article_26"
    articleNo := 26
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/social_insurance_handling_article_26.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_26]

def statute : Statute :=
  { id := "social_insurance_handling_article_26"
    titleZh := "社会保险经办条例（第二十六条节录）"
    titleEn := "Regulations on Social Insurance Administration (Article 26 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2023-08-16"
    effectiveDate := "2023-12-01"
    chinaLawPath := ""
    expectedStartArticle := 26
    sections := sections }

end CnLaw.Generated.SocialInsuranceHandlingArticle26
