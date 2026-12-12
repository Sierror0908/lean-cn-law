import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.BeijingSocialInsuranceBases2026 — 北京市人力资源和社会保障局等单位发布关于2026年度各项社会保险缴费工资基数上下限的通告（自动生成结构骨架）

来源：`corpus/beijing_social_insurance_bases_2026.md`
共 1 个无条号正文节点，4 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.BeijingSocialInsuranceBases2026
open CnLaw

def sec_0 : Sec :=
  { id := "beijing_social_insurance_bases_2026#body"
    lawId := "beijing_social_insurance_bases_2026"
    articleNo := 0
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce), ("4", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/beijing_social_insurance_bases_2026.md"
    lineNo := 11 }

def sections : List Sec :=
  [sec_0]

def statute : Statute :=
  { id := "beijing_social_insurance_bases_2026"
    titleZh := "北京市人力资源和社会保障局等单位发布关于2026年度各项社会保险缴费工资基数上下限的通告"
    titleEn := "Beijing Notice on Social Insurance Contribution Base Limits for 2026"
    level := NormLevel.normativeDocument
    enactedDate := "2026-08-20"
    effectiveDate := "2026-07-01"
    chinaLawPath := ""
    expectedStartArticle := 0
    sections := sections }

end CnLaw.Generated.BeijingSocialInsuranceBases2026
