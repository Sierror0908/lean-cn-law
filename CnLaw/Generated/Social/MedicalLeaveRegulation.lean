import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.MedicalLeaveRegulation — 企业职工患病或非因工负伤医疗期规定（自动生成结构骨架）

来源：`corpus/medical_leave_regulation.md`
共 9 条，9 款，2 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.MedicalLeaveRegulation
open CnLaw

def sec_1 : Sec :=
  { id := "medical_leave_regulation#art1"
    lawId := "medical_leave_regulation"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/medical_leave_regulation.md"
    lineNo := 9 }

def sec_2 : Sec :=
  { id := "medical_leave_regulation#art2"
    lawId := "medical_leave_regulation"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/medical_leave_regulation.md"
    lineNo := 11 }

def sec_3 : Sec :=
  { id := "medical_leave_regulation#art3"
    lawId := "medical_leave_regulation"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce)]
    childPaths := [[1, 1], [1, 2]]
    openTexture := []
    sourceFile := "corpus/medical_leave_regulation.md"
    lineNo := 13 }

def sec_4 : Sec :=
  { id := "medical_leave_regulation#art4"
    lawId := "medical_leave_regulation"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/medical_leave_regulation.md"
    lineNo := 19 }

def sec_5 : Sec :=
  { id := "medical_leave_regulation#art5"
    lawId := "medical_leave_regulation"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/medical_leave_regulation.md"
    lineNo := 21 }

def sec_6 : Sec :=
  { id := "medical_leave_regulation#art6"
    lawId := "medical_leave_regulation"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/medical_leave_regulation.md"
    lineNo := 23 }

def sec_7 : Sec :=
  { id := "medical_leave_regulation#art7"
    lawId := "medical_leave_regulation"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/medical_leave_regulation.md"
    lineNo := 25 }

def sec_8 : Sec :=
  { id := "medical_leave_regulation#art8"
    lawId := "medical_leave_regulation"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/medical_leave_regulation.md"
    lineNo := 27 }

def sec_9 : Sec :=
  { id := "medical_leave_regulation#art9"
    lawId := "medical_leave_regulation"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/medical_leave_regulation.md"
    lineNo := 29 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9]

def statute : Statute :=
  { id := "medical_leave_regulation"
    titleZh := "企业职工患病或非因工负伤医疗期规定"
    titleEn := "Provisions on the Medical Leave Period for Enterprise Employees with Illness or Non-Work Injury"
    level := NormLevel.departmentalRule
    enactedDate := "1994-12-01"
    effectiveDate := "1995-01-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.MedicalLeaveRegulation
