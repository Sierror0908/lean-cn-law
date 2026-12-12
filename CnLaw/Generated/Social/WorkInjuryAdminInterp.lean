import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.WorkInjuryAdminInterp — 最高人民法院关于审理工伤保险行政案件若干问题的规定（自动生成结构骨架）

来源：`corpus/work_injury_admin_interp.md`（对照 `lexifina/china-law`: `司法解释/最高人民法院/最高人民法院关于审理工伤保险行政案件若干问题的规定`）
共 10 条，18 款，21 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.WorkInjuryAdminInterp
open CnLaw

def sec_1 : Sec :=
  { id := "work_injury_admin_interp#art1"
    lawId := "work_injury_admin_interp"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/work_injury_admin_interp.md"
    lineNo := 11 }

def sec_2 : Sec :=
  { id := "work_injury_admin_interp#art2"
    lawId := "work_injury_admin_interp"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/work_injury_admin_interp.md"
    lineNo := 17 }

def sec_3 : Sec :=
  { id := "work_injury_admin_interp#art3"
    lawId := "work_injury_admin_interp"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5]]
    openTexture := []
    sourceFile := "corpus/work_injury_admin_interp.md"
    lineNo := 19 }

def sec_4 : Sec :=
  { id := "work_injury_admin_interp#art4"
    lawId := "work_injury_admin_interp"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3], [1, 4]]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/work_injury_admin_interp.md"
    lineNo := 33 }

def sec_5 : Sec :=
  { id := "work_injury_admin_interp#art5"
    lawId := "work_injury_admin_interp"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3]]
    openTexture := []
    sourceFile := "corpus/work_injury_admin_interp.md"
    lineNo := 43 }

def sec_6 : Sec :=
  { id := "work_injury_admin_interp#art6"
    lawId := "work_injury_admin_interp"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3], [1, 4]]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/work_injury_admin_interp.md"
    lineNo := 53 }

def sec_7 : Sec :=
  { id := "work_injury_admin_interp#art7"
    lawId := "work_injury_admin_interp"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[2, 1], [2, 2], [2, 3], [2, 4], [2, 5]]
    openTexture := []
    sourceFile := "corpus/work_injury_admin_interp.md"
    lineNo := 63 }

def sec_8 : Sec :=
  { id := "work_injury_admin_interp#art8"
    lawId := "work_injury_admin_interp"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/work_injury_admin_interp.md"
    lineNo := 77 }

def sec_9 : Sec :=
  { id := "work_injury_admin_interp#art9"
    lawId := "work_injury_admin_interp"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/work_injury_admin_interp.md"
    lineNo := 83 }

def sec_10 : Sec :=
  { id := "work_injury_admin_interp#art10"
    lawId := "work_injury_admin_interp"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/work_injury_admin_interp.md"
    lineNo := 87 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10]

def statute : Statute :=
  { id := "work_injury_admin_interp"
    titleZh := "最高人民法院关于审理工伤保险行政案件若干问题的规定"
    titleEn := "SPC Provisions on Administrative Cases Concerning Work Injury Insurance"
    level := NormLevel.judicialInterpretation
    enactedDate := "2014-06-18"
    effectiveDate := "2014-09-01"
    chinaLawPath := "司法解释/最高人民法院/最高人民法院关于审理工伤保险行政案件若干问题的规定"
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.WorkInjuryAdminInterp
