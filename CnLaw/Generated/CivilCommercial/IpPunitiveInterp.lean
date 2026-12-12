import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.IpPunitiveInterp — 最高人民法院关于审理侵害知识产权民事纠纷案件适用惩罚性赔偿的解释（自动生成结构骨架）

来源：`corpus/ip_punitive_interp.md`
共 14 条，20 款，15 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.IpPunitiveInterp
open CnLaw

def sec_1 : Sec :=
  { id := "ip_punitive_interp#art1"
    lawId := "ip_punitive_interp"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.severityThreshold]
    sourceFile := "corpus/ip_punitive_interp.md"
    lineNo := 11 }

def sec_2 : Sec :=
  { id := "ip_punitive_interp#art2"
    lawId := "ip_punitive_interp"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/ip_punitive_interp.md"
    lineNo := 13 }

def sec_3 : Sec :=
  { id := "ip_punitive_interp#art3"
    lawId := "ip_punitive_interp"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/ip_punitive_interp.md"
    lineNo := 15 }

def sec_4 : Sec :=
  { id := "ip_punitive_interp#art4"
    lawId := "ip_punitive_interp"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/ip_punitive_interp.md"
    lineNo := 17 }

def sec_5 : Sec :=
  { id := "ip_punitive_interp#art5"
    lawId := "ip_punitive_interp"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/ip_punitive_interp.md"
    lineNo := 19 }

def sec_6 : Sec :=
  { id := "ip_punitive_interp#art6"
    lawId := "ip_punitive_interp"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[2, 1], [2, 2], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [2, 8]]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/ip_punitive_interp.md"
    lineNo := 21 }

def sec_7 : Sec :=
  { id := "ip_punitive_interp#art7"
    lawId := "ip_punitive_interp"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[2, 1], [2, 2], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7]]
    openTexture := [OpenTextureTag.severityThreshold, OpenTextureTag.publicOrderGoodMorals]
    sourceFile := "corpus/ip_punitive_interp.md"
    lineNo := 41 }

def sec_8 : Sec :=
  { id := "ip_punitive_interp#art8"
    lawId := "ip_punitive_interp"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/ip_punitive_interp.md"
    lineNo := 59 }

def sec_9 : Sec :=
  { id := "ip_punitive_interp#art9"
    lawId := "ip_punitive_interp"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/ip_punitive_interp.md"
    lineNo := 65 }

def sec_10 : Sec :=
  { id := "ip_punitive_interp#art10"
    lawId := "ip_punitive_interp"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/ip_punitive_interp.md"
    lineNo := 67 }

def sec_11 : Sec :=
  { id := "ip_punitive_interp#art11"
    lawId := "ip_punitive_interp"
    articleNo := 11
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay, OpenTextureTag.severityThreshold]
    sourceFile := "corpus/ip_punitive_interp.md"
    lineNo := 69 }

def sec_12 : Sec :=
  { id := "ip_punitive_interp#art12"
    lawId := "ip_punitive_interp"
    articleNo := 12
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/ip_punitive_interp.md"
    lineNo := 71 }

def sec_13 : Sec :=
  { id := "ip_punitive_interp#art13"
    lawId := "ip_punitive_interp"
    articleNo := 13
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/ip_punitive_interp.md"
    lineNo := 73 }

def sec_14 : Sec :=
  { id := "ip_punitive_interp#art14"
    lawId := "ip_punitive_interp"
    articleNo := 14
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/ip_punitive_interp.md"
    lineNo := 75 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10, sec_11, sec_12, sec_13, sec_14]

def statute : Statute :=
  { id := "ip_punitive_interp"
    titleZh := "最高人民法院关于审理侵害知识产权民事纠纷案件适用惩罚性赔偿的解释"
    titleEn := "SPC Interpretation on Punitive Damages for Civil Intellectual Property Infringement"
    level := NormLevel.judicialInterpretation
    enactedDate := "2026-04-07"
    effectiveDate := "2026-05-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.IpPunitiveInterp
