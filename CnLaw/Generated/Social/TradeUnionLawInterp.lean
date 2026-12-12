import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.TradeUnionLawInterp — 最高人民法院关于在民事审判工作中适用《中华人民共和国工会法》若干问题的解释（自动生成结构骨架）

来源：`corpus/trade_union_law_interp.md`（对照 `lexifina/china-law`: `司法解释/最高人民法院/最高人民法院关于在民事审判工作中适用《中华人民共和国工会法》若干问题的解释`）
共 8 条，10 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.TradeUnionLawInterp
open CnLaw

def sec_1 : Sec :=
  { id := "trade_union_law_interp#art1"
    lawId := "trade_union_law_interp"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/trade_union_law_interp.md"
    lineNo := 11 }

def sec_2 : Sec :=
  { id := "trade_union_law_interp#art2"
    lawId := "trade_union_law_interp"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/trade_union_law_interp.md"
    lineNo := 13 }

def sec_3 : Sec :=
  { id := "trade_union_law_interp#art3"
    lawId := "trade_union_law_interp"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/trade_union_law_interp.md"
    lineNo := 17 }

def sec_4 : Sec :=
  { id := "trade_union_law_interp#art4"
    lawId := "trade_union_law_interp"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/trade_union_law_interp.md"
    lineNo := 19 }

def sec_5 : Sec :=
  { id := "trade_union_law_interp#art5"
    lawId := "trade_union_law_interp"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/trade_union_law_interp.md"
    lineNo := 23 }

def sec_6 : Sec :=
  { id := "trade_union_law_interp#art6"
    lawId := "trade_union_law_interp"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/trade_union_law_interp.md"
    lineNo := 25 }

def sec_7 : Sec :=
  { id := "trade_union_law_interp#art7"
    lawId := "trade_union_law_interp"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/trade_union_law_interp.md"
    lineNo := 27 }

def sec_8 : Sec :=
  { id := "trade_union_law_interp#art8"
    lawId := "trade_union_law_interp"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/trade_union_law_interp.md"
    lineNo := 29 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8]

def statute : Statute :=
  { id := "trade_union_law_interp"
    titleZh := "最高人民法院关于在民事审判工作中适用《中华人民共和国工会法》若干问题的解释"
    titleEn := "SPC Interpretation on the Application of the Trade Union Law in Civil Trials (2020 Revision)"
    level := NormLevel.judicialInterpretation
    enactedDate := "2003-06-25"
    effectiveDate := "2021-01-01"
    chinaLawPath := "司法解释/最高人民法院/最高人民法院关于在民事审判工作中适用《中华人民共和国工会法》若干问题的解释"
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.TradeUnionLawInterp
