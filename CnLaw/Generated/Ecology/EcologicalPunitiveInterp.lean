import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.EcologicalPunitiveInterp — 最高人民法院关于审理生态环境侵权纠纷案件适用惩罚性赔偿的解释（自动生成结构骨架）

来源：`corpus/ecological_punitive_interp.md`
共 13 条，18 款，3 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.EcologicalPunitiveInterp
open CnLaw

def sec_1 : Sec :=
  { id := "ecological_punitive_interp#art1"
    lawId := "ecological_punitive_interp"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.fairnessOrGoodFaith]
    sourceFile := "corpus/ecological_punitive_interp.md"
    lineNo := 11 }

def sec_2 : Sec :=
  { id := "ecological_punitive_interp#art2"
    lawId := "ecological_punitive_interp"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/ecological_punitive_interp.md"
    lineNo := 13 }

def sec_3 : Sec :=
  { id := "ecological_punitive_interp#art3"
    lawId := "ecological_punitive_interp"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/ecological_punitive_interp.md"
    lineNo := 15 }

def sec_4 : Sec :=
  { id := "ecological_punitive_interp#art4"
    lawId := "ecological_punitive_interp"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3]]
    openTexture := []
    sourceFile := "corpus/ecological_punitive_interp.md"
    lineNo := 19 }

def sec_5 : Sec :=
  { id := "ecological_punitive_interp#art5"
    lawId := "ecological_punitive_interp"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/ecological_punitive_interp.md"
    lineNo := 27 }

def sec_6 : Sec :=
  { id := "ecological_punitive_interp#art6"
    lawId := "ecological_punitive_interp"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/ecological_punitive_interp.md"
    lineNo := 29 }

def sec_7 : Sec :=
  { id := "ecological_punitive_interp#art7"
    lawId := "ecological_punitive_interp"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/ecological_punitive_interp.md"
    lineNo := 31 }

def sec_8 : Sec :=
  { id := "ecological_punitive_interp#art8"
    lawId := "ecological_punitive_interp"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/ecological_punitive_interp.md"
    lineNo := 35 }

def sec_9 : Sec :=
  { id := "ecological_punitive_interp#art9"
    lawId := "ecological_punitive_interp"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/ecological_punitive_interp.md"
    lineNo := 39 }

def sec_10 : Sec :=
  { id := "ecological_punitive_interp#art10"
    lawId := "ecological_punitive_interp"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/ecological_punitive_interp.md"
    lineNo := 43 }

def sec_11 : Sec :=
  { id := "ecological_punitive_interp#art11"
    lawId := "ecological_punitive_interp"
    articleNo := 11
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/ecological_punitive_interp.md"
    lineNo := 47 }

def sec_12 : Sec :=
  { id := "ecological_punitive_interp#art12"
    lawId := "ecological_punitive_interp"
    articleNo := 12
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/ecological_punitive_interp.md"
    lineNo := 49 }

def sec_13 : Sec :=
  { id := "ecological_punitive_interp#art13"
    lawId := "ecological_punitive_interp"
    articleNo := 13
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/ecological_punitive_interp.md"
    lineNo := 51 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10, sec_11, sec_12, sec_13]

def statute : Statute :=
  { id := "ecological_punitive_interp"
    titleZh := "最高人民法院关于审理生态环境侵权纠纷案件适用惩罚性赔偿的解释"
    titleEn := "SPC Interpretation on Punitive Damages in Ecological and Environmental Torts (2026 Revision)"
    level := NormLevel.judicialInterpretation
    enactedDate := "2021-12-27"
    effectiveDate := "2026-08-15"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.EcologicalPunitiveInterp
