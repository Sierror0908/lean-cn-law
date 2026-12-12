import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.SocialInsuranceHandlingArticle20 — 社会保险经办条例（第二十条节录）（自动生成结构骨架）

来源：`corpus/social_insurance_handling_article_20.md`
共 1 条，3 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.SocialInsuranceHandlingArticle20
open CnLaw

def sec_20 : Sec :=
  { id := "social_insurance_handling_article_20#art20"
    lawId := "social_insurance_handling_article_20"
    articleNo := 20
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/social_insurance_handling_article_20.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_20]

def statute : Statute :=
  { id := "social_insurance_handling_article_20"
    titleZh := "社会保险经办条例（第二十条节录）"
    titleEn := "Regulations on Social Insurance Administration (Article 20 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2023-07-21"
    effectiveDate := "2023-12-01"
    chinaLawPath := ""
    expectedStartArticle := 20
    sections := sections }

end CnLaw.Generated.SocialInsuranceHandlingArticle20
