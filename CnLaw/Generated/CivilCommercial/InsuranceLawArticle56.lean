import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.InsuranceLawArticle56 — 中华人民共和国保险法（第五十六条节录）（自动生成结构骨架）

来源：`corpus/insurance_law_2015_article_56.md`（对照 `lexifina/china-law`: `法律/保险法`）
共 1 条，4 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.InsuranceLawArticle56
open CnLaw

def sec_56 : Sec :=
  { id := "insurance_law_2015_article_56#art56"
    lawId := "insurance_law_2015_article_56"
    articleNo := 56
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce), ("4", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/insurance_law_2015_article_56.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_56]

def statute : Statute :=
  { id := "insurance_law_2015_article_56"
    titleZh := "中华人民共和国保险法（第五十六条节录）"
    titleEn := "Insurance Law of the PRC (Article 56 excerpt)"
    level := NormLevel.nationalLaw
    enactedDate := "1995-06-30"
    effectiveDate := "2015-04-24"
    chinaLawPath := "法律/保险法"
    expectedStartArticle := 56
    sections := sections }

end CnLaw.Generated.InsuranceLawArticle56
