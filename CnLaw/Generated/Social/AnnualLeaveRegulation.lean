import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.AnnualLeaveRegulation — 职工带薪年休假条例（自动生成结构骨架）

来源：`corpus/annual_leave_regulation.md`
共 10 条，15 款，5 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.AnnualLeaveRegulation
open CnLaw

def sec_1 : Sec :=
  { id := "annual_leave_regulation#art1"
    lawId := "annual_leave_regulation"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/annual_leave_regulation.md"
    lineNo := 9 }

def sec_2 : Sec :=
  { id := "annual_leave_regulation#art2"
    lawId := "annual_leave_regulation"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/annual_leave_regulation.md"
    lineNo := 11 }

def sec_3 : Sec :=
  { id := "annual_leave_regulation#art3"
    lawId := "annual_leave_regulation"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/annual_leave_regulation.md"
    lineNo := 15 }

def sec_4 : Sec :=
  { id := "annual_leave_regulation#art4"
    lawId := "annual_leave_regulation"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5]]
    openTexture := []
    sourceFile := "corpus/annual_leave_regulation.md"
    lineNo := 19 }

def sec_5 : Sec :=
  { id := "annual_leave_regulation#art5"
    lawId := "annual_leave_regulation"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/annual_leave_regulation.md"
    lineNo := 31 }

def sec_6 : Sec :=
  { id := "annual_leave_regulation#art6"
    lawId := "annual_leave_regulation"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/annual_leave_regulation.md"
    lineNo := 37 }

def sec_7 : Sec :=
  { id := "annual_leave_regulation#art7"
    lawId := "annual_leave_regulation"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/annual_leave_regulation.md"
    lineNo := 41 }

def sec_8 : Sec :=
  { id := "annual_leave_regulation#art8"
    lawId := "annual_leave_regulation"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/annual_leave_regulation.md"
    lineNo := 43 }

def sec_9 : Sec :=
  { id := "annual_leave_regulation#art9"
    lawId := "annual_leave_regulation"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/annual_leave_regulation.md"
    lineNo := 45 }

def sec_10 : Sec :=
  { id := "annual_leave_regulation#art10"
    lawId := "annual_leave_regulation"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/annual_leave_regulation.md"
    lineNo := 47 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10]

def statute : Statute :=
  { id := "annual_leave_regulation"
    titleZh := "职工带薪年休假条例"
    titleEn := "Regulations on Paid Annual Leave for Employees"
    level := NormLevel.adminRegulation
    enactedDate := "2007-12-07"
    effectiveDate := "2008-01-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.AnnualLeaveRegulation
