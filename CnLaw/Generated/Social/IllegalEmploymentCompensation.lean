import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.IllegalEmploymentCompensation — 非法用工单位伤亡人员一次性赔偿办法（自动生成结构骨架）

来源：`corpus/illegal_employment_compensation.md`
共 9 条，13 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.IllegalEmploymentCompensation
open CnLaw

def sec_1 : Sec :=
  { id := "illegal_employment_compensation#art1"
    lawId := "illegal_employment_compensation"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/illegal_employment_compensation.md"
    lineNo := 9 }

def sec_2 : Sec :=
  { id := "illegal_employment_compensation#art2"
    lawId := "illegal_employment_compensation"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/illegal_employment_compensation.md"
    lineNo := 11 }

def sec_3 : Sec :=
  { id := "illegal_employment_compensation#art3"
    lawId := "illegal_employment_compensation"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/illegal_employment_compensation.md"
    lineNo := 15 }

def sec_4 : Sec :=
  { id := "illegal_employment_compensation#art4"
    lawId := "illegal_employment_compensation"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/illegal_employment_compensation.md"
    lineNo := 19 }

def sec_5 : Sec :=
  { id := "illegal_employment_compensation#art5"
    lawId := "illegal_employment_compensation"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/illegal_employment_compensation.md"
    lineNo := 21 }

def sec_6 : Sec :=
  { id := "illegal_employment_compensation#art6"
    lawId := "illegal_employment_compensation"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/illegal_employment_compensation.md"
    lineNo := 27 }

def sec_7 : Sec :=
  { id := "illegal_employment_compensation#art7"
    lawId := "illegal_employment_compensation"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/illegal_employment_compensation.md"
    lineNo := 29 }

def sec_8 : Sec :=
  { id := "illegal_employment_compensation#art8"
    lawId := "illegal_employment_compensation"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/illegal_employment_compensation.md"
    lineNo := 31 }

def sec_9 : Sec :=
  { id := "illegal_employment_compensation#art9"
    lawId := "illegal_employment_compensation"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/illegal_employment_compensation.md"
    lineNo := 33 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9]

def statute : Statute :=
  { id := "illegal_employment_compensation"
    titleZh := "非法用工单位伤亡人员一次性赔偿办法"
    titleEn := "Measures for Lump-Sum Compensation for Injuries and Deaths in Illegal Employment"
    level := NormLevel.departmentalRule
    enactedDate := "2010-12-31"
    effectiveDate := "2011-01-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.IllegalEmploymentCompensation
