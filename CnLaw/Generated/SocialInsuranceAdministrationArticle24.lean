import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.SocialInsuranceAdministrationArticle24 — 社会保险经办条例（第二十四条节录）（自动生成结构骨架）

来源：`corpus/social_insurance_administration_article_24.md`
共 1 条，3 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.SocialInsuranceAdministrationArticle24
open CnLaw

def sec_24 : Sec :=
  { id := "social_insurance_administration_article_24#art24"
    lawId := "social_insurance_administration_article_24"
    articleNo := 24
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/social_insurance_administration_article_24.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_24]

def statute : Statute :=
  { id := "social_insurance_administration_article_24"
    titleZh := "社会保险经办条例（第二十四条节录）"
    titleEn := "Regulations on Social Insurance Administration (Article 24 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2023-07-21"
    effectiveDate := "2023-12-01"
    chinaLawPath := ""
    expectedStartArticle := 24
    sections := sections }

end CnLaw.Generated.SocialInsuranceAdministrationArticle24
