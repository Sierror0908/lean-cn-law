import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.CivilCodeSupplementary — 中华人民共和国民法典（附则）（自动生成结构骨架）

来源：`corpus/civil_code_supplementary.md`（对照 `lexifina/china-law`: `法律/民法典`）
共 2 条，2 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.CivilCodeSupplementary
open CnLaw

def sec_1259 : Sec :=
  { id := "civil_code_supplementary#art1259"
    lawId := "civil_code_supplementary"
    articleNo := 1259
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/civil_code_supplementary.md"
    lineNo := 11 }

def sec_1260 : Sec :=
  { id := "civil_code_supplementary#art1260"
    lawId := "civil_code_supplementary"
    articleNo := 1260
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/civil_code_supplementary.md"
    lineNo := 13 }

def sections : List Sec :=
  [sec_1259, sec_1260]

def statute : Statute :=
  { id := "civil_code_supplementary"
    titleZh := "中华人民共和国民法典（附则）"
    titleEn := "Civil Code of the PRC (Supplementary Provisions)"
    level := NormLevel.nationalLaw
    enactedDate := "2020-05-28"
    effectiveDate := "2021-01-01"
    chinaLawPath := "法律/民法典"
    expectedStartArticle := 1259
    sections := sections }

end CnLaw.Generated.CivilCodeSupplementary
