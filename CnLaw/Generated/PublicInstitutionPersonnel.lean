import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.PublicInstitutionPersonnel — 事业单位人事管理条例（第十二条、第十三条节录）（自动生成结构骨架）

来源：`corpus/public_institution_personnel.md`
共 2 条，2 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.PublicInstitutionPersonnel
open CnLaw

def sec_12 : Sec :=
  { id := "public_institution_personnel#art12"
    lawId := "public_institution_personnel"
    articleNo := 12
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/public_institution_personnel.md"
    lineNo := 9 }

def sec_13 : Sec :=
  { id := "public_institution_personnel#art13"
    lawId := "public_institution_personnel"
    articleNo := 13
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/public_institution_personnel.md"
    lineNo := 11 }

def sections : List Sec :=
  [sec_12, sec_13]

def statute : Statute :=
  { id := "public_institution_personnel"
    titleZh := "事业单位人事管理条例（第十二条、第十三条节录）"
    titleEn := "Regulations on Personnel Management in Public Institutions (Articles 12–13)"
    level := NormLevel.adminRegulation
    enactedDate := "2014-02-26"
    effectiveDate := "2014-07-01"
    chinaLawPath := ""
    expectedStartArticle := 12
    sections := sections }

end CnLaw.Generated.PublicInstitutionPersonnel
