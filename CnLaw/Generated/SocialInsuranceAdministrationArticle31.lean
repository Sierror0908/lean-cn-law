import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.SocialInsuranceAdministrationArticle31 — 社会保险经办条例（第三十一条节录）（自动生成结构骨架）

来源：`corpus/social_insurance_administration_article_31.md`
共 1 条，1 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.SocialInsuranceAdministrationArticle31
open CnLaw

def sec_31 : Sec :=
  { id := "social_insurance_administration_article_31#art31"
    lawId := "social_insurance_administration_article_31"
    articleNo := 31
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/social_insurance_administration_article_31.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_31]

def statute : Statute :=
  { id := "social_insurance_administration_article_31"
    titleZh := "社会保险经办条例（第三十一条节录）"
    titleEn := "Regulations on Social Insurance Administration (Article 31 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2023-07-21"
    effectiveDate := "2023-12-01"
    chinaLawPath := ""
    expectedStartArticle := 31
    sections := sections }

end CnLaw.Generated.SocialInsuranceAdministrationArticle31
