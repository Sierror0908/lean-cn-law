import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.BankruptcyPendingCases — 最高人民法院关于《中华人民共和国企业破产法》施行时尚未审结的企业破产案件适用法律若干问题的规定（自动生成结构骨架）

来源：`corpus/bankruptcy_pending_cases.md`
共 16 条，20 款，4 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.BankruptcyPendingCases
open CnLaw

def sec_1 : Sec :=
  { id := "bankruptcy_pending_cases#art1"
    lawId := "bankruptcy_pending_cases"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3], [1, 4]]
    openTexture := []
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 11 }

def sec_2 : Sec :=
  { id := "bankruptcy_pending_cases#art2"
    lawId := "bankruptcy_pending_cases"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 21 }

def sec_3 : Sec :=
  { id := "bankruptcy_pending_cases#art3"
    lawId := "bankruptcy_pending_cases"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay, OpenTextureTag.reasonableScope]
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 23 }

def sec_4 : Sec :=
  { id := "bankruptcy_pending_cases#art4"
    lawId := "bankruptcy_pending_cases"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 27 }

def sec_5 : Sec :=
  { id := "bankruptcy_pending_cases#art5"
    lawId := "bankruptcy_pending_cases"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 29 }

def sec_6 : Sec :=
  { id := "bankruptcy_pending_cases#art6"
    lawId := "bankruptcy_pending_cases"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 31 }

def sec_7 : Sec :=
  { id := "bankruptcy_pending_cases#art7"
    lawId := "bankruptcy_pending_cases"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 33 }

def sec_8 : Sec :=
  { id := "bankruptcy_pending_cases#art8"
    lawId := "bankruptcy_pending_cases"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 35 }

def sec_9 : Sec :=
  { id := "bankruptcy_pending_cases#art9"
    lawId := "bankruptcy_pending_cases"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 37 }

def sec_10 : Sec :=
  { id := "bankruptcy_pending_cases#art10"
    lawId := "bankruptcy_pending_cases"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 41 }

def sec_11 : Sec :=
  { id := "bankruptcy_pending_cases#art11"
    lawId := "bankruptcy_pending_cases"
    articleNo := 11
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 43 }

def sec_12 : Sec :=
  { id := "bankruptcy_pending_cases#art12"
    lawId := "bankruptcy_pending_cases"
    articleNo := 12
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 45 }

def sec_13 : Sec :=
  { id := "bankruptcy_pending_cases#art13"
    lawId := "bankruptcy_pending_cases"
    articleNo := 13
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 47 }

def sec_14 : Sec :=
  { id := "bankruptcy_pending_cases#art14"
    lawId := "bankruptcy_pending_cases"
    articleNo := 14
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 53 }

def sec_15 : Sec :=
  { id := "bankruptcy_pending_cases#art15"
    lawId := "bankruptcy_pending_cases"
    articleNo := 15
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 55 }

def sec_16 : Sec :=
  { id := "bankruptcy_pending_cases#art16"
    lawId := "bankruptcy_pending_cases"
    articleNo := 16
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bankruptcy_pending_cases.md"
    lineNo := 57 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10, sec_11, sec_12, sec_13, sec_14, sec_15, sec_16]

def statute : Statute :=
  { id := "bankruptcy_pending_cases"
    titleZh := "最高人民法院关于《中华人民共和国企业破产法》施行时尚未审结的企业破产案件适用法律若干问题的规定"
    titleEn := "SPC Provisions on Bankruptcy Cases Pending When the Enterprise Bankruptcy Law Took Effect"
    level := NormLevel.judicialInterpretation
    enactedDate := "2007-04-23"
    effectiveDate := "2007-06-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.BankruptcyPendingCases
