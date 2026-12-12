import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.PublicInstitutionPersonnelInterp — 最高人民法院关于人民法院审理事业单位人事争议案件若干问题的规定（自动生成结构骨架）

来源：`corpus/public_institution_personnel_interp.md`（对照 `lexifina/china-law`: `司法解释/最高人民法院/最高人民法院关于人民法院审理事业单位人事争议案件若干问题的规定`）
共 3 条，3 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.PublicInstitutionPersonnelInterp
open CnLaw

def sec_1 : Sec :=
  { id := "public_institution_personnel_interp#art1"
    lawId := "public_institution_personnel_interp"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/public_institution_personnel_interp.md"
    lineNo := 11 }

def sec_2 : Sec :=
  { id := "public_institution_personnel_interp#art2"
    lawId := "public_institution_personnel_interp"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/public_institution_personnel_interp.md"
    lineNo := 13 }

def sec_3 : Sec :=
  { id := "public_institution_personnel_interp#art3"
    lawId := "public_institution_personnel_interp"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/public_institution_personnel_interp.md"
    lineNo := 15 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3]

def statute : Statute :=
  { id := "public_institution_personnel_interp"
    titleZh := "最高人民法院关于人民法院审理事业单位人事争议案件若干问题的规定"
    titleEn := "SPC Provisions on Personnel Disputes Involving Public Institutions"
    level := NormLevel.judicialInterpretation
    enactedDate := "2003-08-27"
    effectiveDate := "2003-09-05"
    chinaLawPath := "司法解释/最高人民法院/最高人民法院关于人民法院审理事业单位人事争议案件若干问题的规定"
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.PublicInstitutionPersonnelInterp
