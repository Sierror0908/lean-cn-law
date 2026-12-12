import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.PropertyServiceInterp — 最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释（自动生成结构骨架）

来源：`corpus/property_service_interp.md`
共 5 条，7 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.PropertyServiceInterp
open CnLaw

def sec_1 : Sec :=
  { id := "property_service_interp#art1"
    lawId := "property_service_interp"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/property_service_interp.md"
    lineNo := 11 }

def sec_2 : Sec :=
  { id := "property_service_interp#art2"
    lawId := "property_service_interp"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/property_service_interp.md"
    lineNo := 13 }

def sec_3 : Sec :=
  { id := "property_service_interp#art3"
    lawId := "property_service_interp"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/property_service_interp.md"
    lineNo := 17 }

def sec_4 : Sec :=
  { id := "property_service_interp#art4"
    lawId := "property_service_interp"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/property_service_interp.md"
    lineNo := 19 }

def sec_5 : Sec :=
  { id := "property_service_interp#art5"
    lawId := "property_service_interp"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/property_service_interp.md"
    lineNo := 21 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5]

def statute : Statute :=
  { id := "property_service_interp"
    titleZh := "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释"
    titleEn := "SPC Interpretation on Property Service Disputes (2020 Revision)"
    level := NormLevel.judicialInterpretation
    enactedDate := "2009-04-20"
    effectiveDate := "2021-01-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.PropertyServiceInterp
