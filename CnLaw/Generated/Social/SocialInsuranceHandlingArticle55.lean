import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.SocialInsuranceHandlingArticle55 — 社会保险经办条例（第五十五条节录）（自动生成结构骨架）

来源：`corpus/social_insurance_handling_article_55.md`
共 1 条，1 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.SocialInsuranceHandlingArticle55
open CnLaw

def sec_55 : Sec :=
  { id := "social_insurance_handling_article_55#art55"
    lawId := "social_insurance_handling_article_55"
    articleNo := 55
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/social_insurance_handling_article_55.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_55]

def statute : Statute :=
  { id := "social_insurance_handling_article_55"
    titleZh := "社会保险经办条例（第五十五条节录）"
    titleEn := "Regulations on Social Insurance Administration (Article 55 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2023-07-21"
    effectiveDate := "2023-12-01"
    chinaLawPath := ""
    expectedStartArticle := 55
    sections := sections }

end CnLaw.Generated.SocialInsuranceHandlingArticle55
