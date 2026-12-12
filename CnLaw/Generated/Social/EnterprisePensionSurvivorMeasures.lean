import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.EnterprisePensionSurvivorMeasures — 企业职工基本养老保险遗属待遇暂行办法（自动生成结构骨架）

来源：`corpus/enterprise_pension_survivor_measures.md`
共 10 条，11 款，2 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.EnterprisePensionSurvivorMeasures
open CnLaw

def sec_1 : Sec :=
  { id := "enterprise_pension_survivor_measures#art1"
    lawId := "enterprise_pension_survivor_measures"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/enterprise_pension_survivor_measures.md"
    lineNo := 9 }

def sec_2 : Sec :=
  { id := "enterprise_pension_survivor_measures#art2"
    lawId := "enterprise_pension_survivor_measures"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/enterprise_pension_survivor_measures.md"
    lineNo := 11 }

def sec_3 : Sec :=
  { id := "enterprise_pension_survivor_measures#art3"
    lawId := "enterprise_pension_survivor_measures"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/enterprise_pension_survivor_measures.md"
    lineNo := 13 }

def sec_4 : Sec :=
  { id := "enterprise_pension_survivor_measures#art4"
    lawId := "enterprise_pension_survivor_measures"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/enterprise_pension_survivor_measures.md"
    lineNo := 15 }

def sec_5 : Sec :=
  { id := "enterprise_pension_survivor_measures#art5"
    lawId := "enterprise_pension_survivor_measures"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[1, 1], [1, 2]]
    openTexture := []
    sourceFile := "corpus/enterprise_pension_survivor_measures.md"
    lineNo := 17 }

def sec_6 : Sec :=
  { id := "enterprise_pension_survivor_measures#art6"
    lawId := "enterprise_pension_survivor_measures"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/enterprise_pension_survivor_measures.md"
    lineNo := 33 }

def sec_7 : Sec :=
  { id := "enterprise_pension_survivor_measures#art7"
    lawId := "enterprise_pension_survivor_measures"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/enterprise_pension_survivor_measures.md"
    lineNo := 35 }

def sec_8 : Sec :=
  { id := "enterprise_pension_survivor_measures#art8"
    lawId := "enterprise_pension_survivor_measures"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/enterprise_pension_survivor_measures.md"
    lineNo := 37 }

def sec_9 : Sec :=
  { id := "enterprise_pension_survivor_measures#art9"
    lawId := "enterprise_pension_survivor_measures"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/enterprise_pension_survivor_measures.md"
    lineNo := 39 }

def sec_10 : Sec :=
  { id := "enterprise_pension_survivor_measures#art10"
    lawId := "enterprise_pension_survivor_measures"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/enterprise_pension_survivor_measures.md"
    lineNo := 41 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10]

def statute : Statute :=
  { id := "enterprise_pension_survivor_measures"
    titleZh := "企业职工基本养老保险遗属待遇暂行办法"
    titleEn := "Interim Measures on Survivor Benefits under Basic Pension Insurance for Enterprise Employees"
    level := NormLevel.normativeDocument
    enactedDate := "2021-02-26"
    effectiveDate := "2021-09-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.EnterprisePensionSurvivorMeasures
