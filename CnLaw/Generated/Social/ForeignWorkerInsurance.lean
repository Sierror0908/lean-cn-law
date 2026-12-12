import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.ForeignWorkerInsurance — 在中国境内就业的外国人参加社会保险暂行办法（自动生成结构骨架）

来源：`corpus/foreign_worker_insurance.md`
共 12 条，18 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.ForeignWorkerInsurance
open CnLaw

def sec_1 : Sec :=
  { id := "foreign_worker_insurance#art1"
    lawId := "foreign_worker_insurance"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/foreign_worker_insurance.md"
    lineNo := 9 }

def sec_2 : Sec :=
  { id := "foreign_worker_insurance#art2"
    lawId := "foreign_worker_insurance"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/foreign_worker_insurance.md"
    lineNo := 11 }

def sec_3 : Sec :=
  { id := "foreign_worker_insurance#art3"
    lawId := "foreign_worker_insurance"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/foreign_worker_insurance.md"
    lineNo := 13 }

def sec_4 : Sec :=
  { id := "foreign_worker_insurance#art4"
    lawId := "foreign_worker_insurance"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/foreign_worker_insurance.md"
    lineNo := 17 }

def sec_5 : Sec :=
  { id := "foreign_worker_insurance#art5"
    lawId := "foreign_worker_insurance"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/foreign_worker_insurance.md"
    lineNo := 23 }

def sec_6 : Sec :=
  { id := "foreign_worker_insurance#art6"
    lawId := "foreign_worker_insurance"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/foreign_worker_insurance.md"
    lineNo := 27 }

def sec_7 : Sec :=
  { id := "foreign_worker_insurance#art7"
    lawId := "foreign_worker_insurance"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/foreign_worker_insurance.md"
    lineNo := 29 }

def sec_8 : Sec :=
  { id := "foreign_worker_insurance#art8"
    lawId := "foreign_worker_insurance"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/foreign_worker_insurance.md"
    lineNo := 33 }

def sec_9 : Sec :=
  { id := "foreign_worker_insurance#art9"
    lawId := "foreign_worker_insurance"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/foreign_worker_insurance.md"
    lineNo := 35 }

def sec_10 : Sec :=
  { id := "foreign_worker_insurance#art10"
    lawId := "foreign_worker_insurance"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/foreign_worker_insurance.md"
    lineNo := 37 }

def sec_11 : Sec :=
  { id := "foreign_worker_insurance#art11"
    lawId := "foreign_worker_insurance"
    articleNo := 11
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/foreign_worker_insurance.md"
    lineNo := 39 }

def sec_12 : Sec :=
  { id := "foreign_worker_insurance#art12"
    lawId := "foreign_worker_insurance"
    articleNo := 12
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/foreign_worker_insurance.md"
    lineNo := 43 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10, sec_11, sec_12]

def statute : Statute :=
  { id := "foreign_worker_insurance"
    titleZh := "在中国境内就业的外国人参加社会保险暂行办法"
    titleEn := "Interim Measures for Participation in Social Insurance by Foreigners Employed in China"
    level := NormLevel.departmentalRule
    enactedDate := "2011-09-06"
    effectiveDate := "2024-12-23"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.ForeignWorkerInsurance
