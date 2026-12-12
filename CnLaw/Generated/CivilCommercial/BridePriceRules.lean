import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.BridePriceRules — 最高人民法院关于审理涉彩礼纠纷案件适用法律若干问题的规定（自动生成结构骨架）

来源：`corpus/bride_price_rules.md`
共 7 条，11 款，3 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.BridePriceRules
open CnLaw

def sec_1 : Sec :=
  { id := "bride_price_rules#art1"
    lawId := "bride_price_rules"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bride_price_rules.md"
    lineNo := 11 }

def sec_2 : Sec :=
  { id := "bride_price_rules#art2"
    lawId := "bride_price_rules"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bride_price_rules.md"
    lineNo := 13 }

def sec_3 : Sec :=
  { id := "bride_price_rules#art3"
    lawId := "bride_price_rules"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[2, 1], [2, 2], [2, 3]]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/bride_price_rules.md"
    lineNo := 15 }

def sec_4 : Sec :=
  { id := "bride_price_rules#art4"
    lawId := "bride_price_rules"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/bride_price_rules.md"
    lineNo := 25 }

def sec_5 : Sec :=
  { id := "bride_price_rules#art5"
    lawId := "bride_price_rules"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/bride_price_rules.md"
    lineNo := 29 }

def sec_6 : Sec :=
  { id := "bride_price_rules#art6"
    lawId := "bride_price_rules"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bride_price_rules.md"
    lineNo := 33 }

def sec_7 : Sec :=
  { id := "bride_price_rules#art7"
    lawId := "bride_price_rules"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/bride_price_rules.md"
    lineNo := 35 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7]

def statute : Statute :=
  { id := "bride_price_rules"
    titleZh := "最高人民法院关于审理涉彩礼纠纷案件适用法律若干问题的规定"
    titleEn := "SPC Rules on Bride Price Disputes"
    level := NormLevel.judicialInterpretation
    enactedDate := "2023-11-13"
    effectiveDate := "2024-02-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.BridePriceRules
