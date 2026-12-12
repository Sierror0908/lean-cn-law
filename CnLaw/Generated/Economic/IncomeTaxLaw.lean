import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.IncomeTaxLaw — 中华人民共和国个人所得税法（自动生成结构骨架）

来源：`corpus/income_tax_law.md`（对照 `lexifina/china-law`: `法律/个人所得税法`）
共 22 条，43 款，40 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.IncomeTaxLaw
open CnLaw

def sec_1 : Sec :=
  { id := "income_tax_law#art1"
    lawId := "income_tax_law"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 21 }

def sec_2 : Sec :=
  { id := "income_tax_law#art2"
    lawId := "income_tax_law"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [1, 9]]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 27 }

def sec_3 : Sec :=
  { id := "income_tax_law#art3"
    lawId := "income_tax_law"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3]]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 49 }

def sec_4 : Sec :=
  { id := "income_tax_law#art4"
    lawId := "income_tax_law"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [1, 9], [1, 10]]
    openTexture := [OpenTextureTag.indeterminateStandard]
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 57 }

def sec_5 : Sec :=
  { id := "income_tax_law#art5"
    lawId := "income_tax_law"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[1, 1], [1, 2]]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 81 }

def sec_6 : Sec :=
  { id := "income_tax_law#art6"
    lawId := "income_tax_law"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce), ("4", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6]]
    openTexture := [OpenTextureTag.discretionaryMay, OpenTextureTag.reasonableScope]
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 89 }

def sec_7 : Sec :=
  { id := "income_tax_law#art7"
    lawId := "income_tax_law"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 109 }

def sec_8 : Sec :=
  { id := "income_tax_law#art8"
    lawId := "income_tax_law"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3]]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 111 }

def sec_9 : Sec :=
  { id := "income_tax_law#art9"
    lawId := "income_tax_law"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 121 }

def sec_10 : Sec :=
  { id := "income_tax_law#art10"
    lawId := "income_tax_law"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7]]
    openTexture := [OpenTextureTag.indeterminateStandard]
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 125 }

def sec_11 : Sec :=
  { id := "income_tax_law#art11"
    lawId := "income_tax_law"
    articleNo := 11
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 143 }

def sec_12 : Sec :=
  { id := "income_tax_law#art12"
    lawId := "income_tax_law"
    articleNo := 12
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 149 }

def sec_13 : Sec :=
  { id := "income_tax_law#art13"
    lawId := "income_tax_law"
    articleNo := 13
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce), ("4", Status.inForce), ("5", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 153 }

def sec_14 : Sec :=
  { id := "income_tax_law#art14"
    lawId := "income_tax_law"
    articleNo := 14
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 163 }

def sec_15 : Sec :=
  { id := "income_tax_law#art15"
    lawId := "income_tax_law"
    articleNo := 15
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 167 }

def sec_16 : Sec :=
  { id := "income_tax_law#art16"
    lawId := "income_tax_law"
    articleNo := 16
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 173 }

def sec_17 : Sec :=
  { id := "income_tax_law#art17"
    lawId := "income_tax_law"
    articleNo := 17
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 175 }

def sec_18 : Sec :=
  { id := "income_tax_law#art18"
    lawId := "income_tax_law"
    articleNo := 18
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 177 }

def sec_19 : Sec :=
  { id := "income_tax_law#art19"
    lawId := "income_tax_law"
    articleNo := 19
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 179 }

def sec_20 : Sec :=
  { id := "income_tax_law#art20"
    lawId := "income_tax_law"
    articleNo := 20
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 181 }

def sec_21 : Sec :=
  { id := "income_tax_law#art21"
    lawId := "income_tax_law"
    articleNo := 21
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 183 }

def sec_22 : Sec :=
  { id := "income_tax_law#art22"
    lawId := "income_tax_law"
    articleNo := 22
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/income_tax_law.md"
    lineNo := 185 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10, sec_11, sec_12, sec_13, sec_14, sec_15, sec_16, sec_17, sec_18, sec_19, sec_20, sec_21, sec_22]

def statute : Statute :=
  { id := "income_tax_law"
    titleZh := "中华人民共和国个人所得税法"
    titleEn := "Individual Income Tax Law of the People's Republic of China"
    level := NormLevel.nationalLaw
    enactedDate := "1980-09-10"
    effectiveDate := "2019-01-01"
    chinaLawPath := "法律/个人所得税法"
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.IncomeTaxLaw
