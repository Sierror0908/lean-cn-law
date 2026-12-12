import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.PensionTransferMeasures — 城镇企业职工基本养老保险关系转移接续暂行办法（自动生成结构骨架）

来源：`corpus/pension_transfer_measures.md`
共 13 条，14 款，13 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.PensionTransferMeasures
open CnLaw

def sec_1 : Sec :=
  { id := "pension_transfer_measures#art1"
    lawId := "pension_transfer_measures"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/pension_transfer_measures.md"
    lineNo := 9 }

def sec_2 : Sec :=
  { id := "pension_transfer_measures#art2"
    lawId := "pension_transfer_measures"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_transfer_measures.md"
    lineNo := 11 }

def sec_3 : Sec :=
  { id := "pension_transfer_measures#art3"
    lawId := "pension_transfer_measures"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_transfer_measures.md"
    lineNo := 13 }

def sec_4 : Sec :=
  { id := "pension_transfer_measures#art4"
    lawId := "pension_transfer_measures"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce)]
    childPaths := [[1, 1], [1, 2]]
    openTexture := []
    sourceFile := "corpus/pension_transfer_measures.md"
    lineNo := 15 }

def sec_5 : Sec :=
  { id := "pension_transfer_measures#art5"
    lawId := "pension_transfer_measures"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3]]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/pension_transfer_measures.md"
    lineNo := 21 }

def sec_6 : Sec :=
  { id := "pension_transfer_measures#art6"
    lawId := "pension_transfer_measures"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3], [1, 4]]
    openTexture := []
    sourceFile := "corpus/pension_transfer_measures.md"
    lineNo := 29 }

def sec_7 : Sec :=
  { id := "pension_transfer_measures#art7"
    lawId := "pension_transfer_measures"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_transfer_measures.md"
    lineNo := 39 }

def sec_8 : Sec :=
  { id := "pension_transfer_measures#art8"
    lawId := "pension_transfer_measures"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3], [1, 4]]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/pension_transfer_measures.md"
    lineNo := 41 }

def sec_9 : Sec :=
  { id := "pension_transfer_measures#art9"
    lawId := "pension_transfer_measures"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_transfer_measures.md"
    lineNo := 51 }

def sec_10 : Sec :=
  { id := "pension_transfer_measures#art10"
    lawId := "pension_transfer_measures"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_transfer_measures.md"
    lineNo := 55 }

def sec_11 : Sec :=
  { id := "pension_transfer_measures#art11"
    lawId := "pension_transfer_measures"
    articleNo := 11
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_transfer_measures.md"
    lineNo := 57 }

def sec_12 : Sec :=
  { id := "pension_transfer_measures#art12"
    lawId := "pension_transfer_measures"
    articleNo := 12
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_transfer_measures.md"
    lineNo := 59 }

def sec_13 : Sec :=
  { id := "pension_transfer_measures#art13"
    lawId := "pension_transfer_measures"
    articleNo := 13
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_transfer_measures.md"
    lineNo := 61 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10, sec_11, sec_12, sec_13]

def statute : Statute :=
  { id := "pension_transfer_measures"
    titleZh := "城镇企业职工基本养老保险关系转移接续暂行办法"
    titleEn := "Interim Measures for the Transfer and Continuation of Basic Pension Insurance for Urban Enterprise Employees"
    level := NormLevel.normativeDocument
    enactedDate := "2009-12-28"
    effectiveDate := "2010-01-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.PensionTransferMeasures
