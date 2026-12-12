import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.PublicInstitutionAbsence — 事业单位人事管理条例（第十五条节录）（自动生成结构骨架）

来源：`corpus/public_institution_absence.md`
共 1 条，1 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.PublicInstitutionAbsence
open CnLaw

def sec_15 : Sec :=
  { id := "public_institution_absence#art15"
    lawId := "public_institution_absence"
    articleNo := 15
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/public_institution_absence.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_15]

def statute : Statute :=
  { id := "public_institution_absence"
    titleZh := "事业单位人事管理条例（第十五条节录）"
    titleEn := "Regulations on Personnel Management of Public Institutions (Article 15 excerpt)"
    level := NormLevel.adminRegulation
    enactedDate := "2014-02-26"
    effectiveDate := "2014-07-01"
    chinaLawPath := ""
    expectedStartArticle := 15
    sections := sections }

end CnLaw.Generated.PublicInstitutionAbsence
