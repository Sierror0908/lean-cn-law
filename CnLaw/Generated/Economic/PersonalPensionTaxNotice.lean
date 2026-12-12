import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.PersonalPensionTaxNotice — 财政部 税务总局关于在全国范围实施个人养老金个人所得税优惠政策的公告（第一部分节录）（自动生成结构骨架）

来源：`corpus/personal_pension_tax_notice.md`
共 1 个按原文序号索引的正文段，1 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.PersonalPensionTaxNotice
open CnLaw

def sec_1 : Sec :=
  { id := "personal_pension_tax_notice#art1"
    lawId := "personal_pension_tax_notice"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/personal_pension_tax_notice.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_1]

def statute : Statute :=
  { id := "personal_pension_tax_notice"
    titleZh := "财政部 税务总局关于在全国范围实施个人养老金个人所得税优惠政策的公告（第一部分节录）"
    titleEn := "Announcement on Nationwide Individual Income Tax Preferences for Personal Pensions (Section I excerpt)"
    level := NormLevel.normativeDocument
    enactedDate := "2024-12-12"
    effectiveDate := "2024-01-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.PersonalPensionTaxNotice
