import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.ChildLaborProhibition — 禁止使用童工规定（自动生成结构骨架）

来源：`corpus/child_labor_prohibition.md`
共 14 条，23 款，3 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.ChildLaborProhibition
open CnLaw

def sec_1 : Sec :=
  { id := "child_labor_prohibition#art1"
    lawId := "child_labor_prohibition"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/child_labor_prohibition.md"
    lineNo := 11 }

def sec_2 : Sec :=
  { id := "child_labor_prohibition#art2"
    lawId := "child_labor_prohibition"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/child_labor_prohibition.md"
    lineNo := 13 }

def sec_3 : Sec :=
  { id := "child_labor_prohibition#art3"
    lawId := "child_labor_prohibition"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/child_labor_prohibition.md"
    lineNo := 19 }

def sec_4 : Sec :=
  { id := "child_labor_prohibition#art4"
    lawId := "child_labor_prohibition"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/child_labor_prohibition.md"
    lineNo := 23 }

def sec_5 : Sec :=
  { id := "child_labor_prohibition#art5"
    lawId := "child_labor_prohibition"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce), ("4", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/child_labor_prohibition.md"
    lineNo := 25 }

def sec_6 : Sec :=
  { id := "child_labor_prohibition#art6"
    lawId := "child_labor_prohibition"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/child_labor_prohibition.md"
    lineNo := 33 }

def sec_7 : Sec :=
  { id := "child_labor_prohibition#art7"
    lawId := "child_labor_prohibition"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/child_labor_prohibition.md"
    lineNo := 37 }

def sec_8 : Sec :=
  { id := "child_labor_prohibition#art8"
    lawId := "child_labor_prohibition"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/child_labor_prohibition.md"
    lineNo := 39 }

def sec_9 : Sec :=
  { id := "child_labor_prohibition#art9"
    lawId := "child_labor_prohibition"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/child_labor_prohibition.md"
    lineNo := 41 }

def sec_10 : Sec :=
  { id := "child_labor_prohibition#art10"
    lawId := "child_labor_prohibition"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/child_labor_prohibition.md"
    lineNo := 43 }

def sec_11 : Sec :=
  { id := "child_labor_prohibition#art11"
    lawId := "child_labor_prohibition"
    articleNo := 11
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/child_labor_prohibition.md"
    lineNo := 47 }

def sec_12 : Sec :=
  { id := "child_labor_prohibition#art12"
    lawId := "child_labor_prohibition"
    articleNo := 12
    status := Status.inForce
    subs := [("1", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3]]
    openTexture := [OpenTextureTag.severityThreshold]
    sourceFile := "corpus/child_labor_prohibition.md"
    lineNo := 49 }

def sec_13 : Sec :=
  { id := "child_labor_prohibition#art13"
    lawId := "child_labor_prohibition"
    articleNo := 13
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/child_labor_prohibition.md"
    lineNo := 57 }

def sec_14 : Sec :=
  { id := "child_labor_prohibition#art14"
    lawId := "child_labor_prohibition"
    articleNo := 14
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/child_labor_prohibition.md"
    lineNo := 61 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10, sec_11, sec_12, sec_13, sec_14]

def statute : Statute :=
  { id := "child_labor_prohibition"
    titleZh := "禁止使用童工规定"
    titleEn := "Provisions on the Prohibition of Child Labor"
    level := NormLevel.adminRegulation
    enactedDate := "2002-09-18"
    effectiveDate := "2002-12-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.ChildLaborProhibition
