import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.PensionSystemTransition — 城乡养老保险制度衔接暂行办法（自动生成结构骨架）

来源：`corpus/pension_system_transition.md`
共 11 条，12 款，4 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.PensionSystemTransition
open CnLaw

def sec_1 : Sec :=
  { id := "pension_system_transition#art1"
    lawId := "pension_system_transition"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_system_transition.md"
    lineNo := 9 }

def sec_2 : Sec :=
  { id := "pension_system_transition#art2"
    lawId := "pension_system_transition"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_system_transition.md"
    lineNo := 11 }

def sec_3 : Sec :=
  { id := "pension_system_transition#art3"
    lawId := "pension_system_transition"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/pension_system_transition.md"
    lineNo := 13 }

def sec_4 : Sec :=
  { id := "pension_system_transition#art4"
    lawId := "pension_system_transition"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_system_transition.md"
    lineNo := 15 }

def sec_5 : Sec :=
  { id := "pension_system_transition#art5"
    lawId := "pension_system_transition"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_system_transition.md"
    lineNo := 19 }

def sec_6 : Sec :=
  { id := "pension_system_transition#art6"
    lawId := "pension_system_transition"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_system_transition.md"
    lineNo := 21 }

def sec_7 : Sec :=
  { id := "pension_system_transition#art7"
    lawId := "pension_system_transition"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_system_transition.md"
    lineNo := 23 }

def sec_8 : Sec :=
  { id := "pension_system_transition#art8"
    lawId := "pension_system_transition"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_system_transition.md"
    lineNo := 25 }

def sec_9 : Sec :=
  { id := "pension_system_transition#art9"
    lawId := "pension_system_transition"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3], [1, 4]]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/pension_system_transition.md"
    lineNo := 27 }

def sec_10 : Sec :=
  { id := "pension_system_transition#art10"
    lawId := "pension_system_transition"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_system_transition.md"
    lineNo := 37 }

def sec_11 : Sec :=
  { id := "pension_system_transition#art11"
    lawId := "pension_system_transition"
    articleNo := 11
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_system_transition.md"
    lineNo := 39 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10, sec_11]

def statute : Statute :=
  { id := "pension_system_transition"
    titleZh := "城乡养老保险制度衔接暂行办法"
    titleEn := "Interim Measures for Linking Urban and Rural Pension Insurance Systems"
    level := NormLevel.normativeDocument
    enactedDate := "2014-02-24"
    effectiveDate := "2014-07-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.PensionSystemTransition
