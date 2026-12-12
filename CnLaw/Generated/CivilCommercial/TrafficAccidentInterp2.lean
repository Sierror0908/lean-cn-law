import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.TrafficAccidentInterp2 — 最高人民法院关于审理道路交通事故损害赔偿案件适用法律若干问题的解释（二）（自动生成结构骨架）

来源：`corpus/traffic_accident_interp2.md`
共 12 条，20 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.TrafficAccidentInterp2
open CnLaw

def sec_1 : Sec :=
  { id := "traffic_accident_interp2#art1"
    lawId := "traffic_accident_interp2"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/traffic_accident_interp2.md"
    lineNo := 11 }

def sec_2 : Sec :=
  { id := "traffic_accident_interp2#art2"
    lawId := "traffic_accident_interp2"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/traffic_accident_interp2.md"
    lineNo := 15 }

def sec_3 : Sec :=
  { id := "traffic_accident_interp2#art3"
    lawId := "traffic_accident_interp2"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/traffic_accident_interp2.md"
    lineNo := 19 }

def sec_4 : Sec :=
  { id := "traffic_accident_interp2#art4"
    lawId := "traffic_accident_interp2"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/traffic_accident_interp2.md"
    lineNo := 23 }

def sec_5 : Sec :=
  { id := "traffic_accident_interp2#art5"
    lawId := "traffic_accident_interp2"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/traffic_accident_interp2.md"
    lineNo := 25 }

def sec_6 : Sec :=
  { id := "traffic_accident_interp2#art6"
    lawId := "traffic_accident_interp2"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/traffic_accident_interp2.md"
    lineNo := 31 }

def sec_7 : Sec :=
  { id := "traffic_accident_interp2#art7"
    lawId := "traffic_accident_interp2"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.indeterminateStandard]
    sourceFile := "corpus/traffic_accident_interp2.md"
    lineNo := 33 }

def sec_8 : Sec :=
  { id := "traffic_accident_interp2#art8"
    lawId := "traffic_accident_interp2"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/traffic_accident_interp2.md"
    lineNo := 35 }

def sec_9 : Sec :=
  { id := "traffic_accident_interp2#art9"
    lawId := "traffic_accident_interp2"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/traffic_accident_interp2.md"
    lineNo := 37 }

def sec_10 : Sec :=
  { id := "traffic_accident_interp2#art10"
    lawId := "traffic_accident_interp2"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/traffic_accident_interp2.md"
    lineNo := 39 }

def sec_11 : Sec :=
  { id := "traffic_accident_interp2#art11"
    lawId := "traffic_accident_interp2"
    articleNo := 11
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/traffic_accident_interp2.md"
    lineNo := 43 }

def sec_12 : Sec :=
  { id := "traffic_accident_interp2#art12"
    lawId := "traffic_accident_interp2"
    articleNo := 12
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/traffic_accident_interp2.md"
    lineNo := 47 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10, sec_11, sec_12]

def statute : Statute :=
  { id := "traffic_accident_interp2"
    titleZh := "最高人民法院关于审理道路交通事故损害赔偿案件适用法律若干问题的解释（二）"
    titleEn := "SPC Interpretation II on Road Traffic Accident Damages"
    level := NormLevel.judicialInterpretation
    enactedDate := "2025-12-23"
    effectiveDate := "2026-06-30"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.TrafficAccidentInterp2
