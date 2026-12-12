import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.OlderUnemployedPensionNotice — 人力资源社会保障部 财政部 国家税务总局关于大龄领取失业保险金人员参加企业职工基本养老保险有关问题的通知（自动生成结构骨架）

来源：`corpus/older_unemployed_pension_notice.md`
共 6 个按原文序号索引的正文段，8 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.OlderUnemployedPensionNotice
open CnLaw

def sec_1 : Sec :=
  { id := "older_unemployed_pension_notice#art1"
    lawId := "older_unemployed_pension_notice"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/older_unemployed_pension_notice.md"
    lineNo := 15 }

def sec_2 : Sec :=
  { id := "older_unemployed_pension_notice#art2"
    lawId := "older_unemployed_pension_notice"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/older_unemployed_pension_notice.md"
    lineNo := 17 }

def sec_3 : Sec :=
  { id := "older_unemployed_pension_notice#art3"
    lawId := "older_unemployed_pension_notice"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/older_unemployed_pension_notice.md"
    lineNo := 19 }

def sec_4 : Sec :=
  { id := "older_unemployed_pension_notice#art4"
    lawId := "older_unemployed_pension_notice"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay, OpenTextureTag.reasonableScope]
    sourceFile := "corpus/older_unemployed_pension_notice.md"
    lineNo := 21 }

def sec_5 : Sec :=
  { id := "older_unemployed_pension_notice#art5"
    lawId := "older_unemployed_pension_notice"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/older_unemployed_pension_notice.md"
    lineNo := 23 }

def sec_6 : Sec :=
  { id := "older_unemployed_pension_notice#art6"
    lawId := "older_unemployed_pension_notice"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/older_unemployed_pension_notice.md"
    lineNo := 25 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6]

def statute : Statute :=
  { id := "older_unemployed_pension_notice"
    titleZh := "人力资源社会保障部 财政部 国家税务总局关于大龄领取失业保险金人员参加企业职工基本养老保险有关问题的通知"
    titleEn := "Notice on Enterprise Employee Basic Pension Insurance for Older Unemployment Benefit Recipients"
    level := NormLevel.normativeDocument
    enactedDate := "2024-10-26"
    effectiveDate := "2025-01-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.OlderUnemployedPensionNotice
