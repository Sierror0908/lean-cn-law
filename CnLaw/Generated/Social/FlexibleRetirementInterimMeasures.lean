import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.FlexibleRetirementInterimMeasures — 实施弹性退休制度暂行办法（自动生成结构骨架）

来源：`corpus/flexible_retirement_interim_measures.md`
共 14 条，15 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.FlexibleRetirementInterimMeasures
open CnLaw

def sec_1 : Sec :=
  { id := "flexible_retirement_interim_measures#art1"
    lawId := "flexible_retirement_interim_measures"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/flexible_retirement_interim_measures.md"
    lineNo := 27 }

def sec_2 : Sec :=
  { id := "flexible_retirement_interim_measures#art2"
    lawId := "flexible_retirement_interim_measures"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/flexible_retirement_interim_measures.md"
    lineNo := 29 }

def sec_3 : Sec :=
  { id := "flexible_retirement_interim_measures#art3"
    lawId := "flexible_retirement_interim_measures"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/flexible_retirement_interim_measures.md"
    lineNo := 31 }

def sec_4 : Sec :=
  { id := "flexible_retirement_interim_measures#art4"
    lawId := "flexible_retirement_interim_measures"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay, OpenTextureTag.reasonableScope]
    sourceFile := "corpus/flexible_retirement_interim_measures.md"
    lineNo := 33 }

def sec_5 : Sec :=
  { id := "flexible_retirement_interim_measures#art5"
    lawId := "flexible_retirement_interim_measures"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/flexible_retirement_interim_measures.md"
    lineNo := 37 }

def sec_6 : Sec :=
  { id := "flexible_retirement_interim_measures#art6"
    lawId := "flexible_retirement_interim_measures"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/flexible_retirement_interim_measures.md"
    lineNo := 39 }

def sec_7 : Sec :=
  { id := "flexible_retirement_interim_measures#art7"
    lawId := "flexible_retirement_interim_measures"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/flexible_retirement_interim_measures.md"
    lineNo := 41 }

def sec_8 : Sec :=
  { id := "flexible_retirement_interim_measures#art8"
    lawId := "flexible_retirement_interim_measures"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/flexible_retirement_interim_measures.md"
    lineNo := 43 }

def sec_9 : Sec :=
  { id := "flexible_retirement_interim_measures#art9"
    lawId := "flexible_retirement_interim_measures"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/flexible_retirement_interim_measures.md"
    lineNo := 45 }

def sec_10 : Sec :=
  { id := "flexible_retirement_interim_measures#art10"
    lawId := "flexible_retirement_interim_measures"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/flexible_retirement_interim_measures.md"
    lineNo := 47 }

def sec_11 : Sec :=
  { id := "flexible_retirement_interim_measures#art11"
    lawId := "flexible_retirement_interim_measures"
    articleNo := 11
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/flexible_retirement_interim_measures.md"
    lineNo := 49 }

def sec_12 : Sec :=
  { id := "flexible_retirement_interim_measures#art12"
    lawId := "flexible_retirement_interim_measures"
    articleNo := 12
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/flexible_retirement_interim_measures.md"
    lineNo := 51 }

def sec_13 : Sec :=
  { id := "flexible_retirement_interim_measures#art13"
    lawId := "flexible_retirement_interim_measures"
    articleNo := 13
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/flexible_retirement_interim_measures.md"
    lineNo := 53 }

def sec_14 : Sec :=
  { id := "flexible_retirement_interim_measures#art14"
    lawId := "flexible_retirement_interim_measures"
    articleNo := 14
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/flexible_retirement_interim_measures.md"
    lineNo := 55 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10, sec_11, sec_12, sec_13, sec_14]

def statute : Statute :=
  { id := "flexible_retirement_interim_measures"
    titleZh := "实施弹性退休制度暂行办法"
    titleEn := "Interim Measures for Implementing Flexible Retirement"
    level := NormLevel.normativeDocument
    enactedDate := "2024-12-31"
    effectiveDate := "2025-01-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.FlexibleRetirementInterimMeasures
