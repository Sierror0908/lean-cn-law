import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.ShanghaiResidentPensionSubsidy — 上海市人力资源和社会保障局 上海市财政局关于上海市城乡居民基本养老保险个人缴费和政府补贴标准有关事项的通知（自动生成结构骨架）

来源：`corpus/shanghai_resident_pension_subsidy.md`
共 1 个无条号正文节点，3 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.ShanghaiResidentPensionSubsidy
open CnLaw

def sec_0 : Sec :=
  { id := "shanghai_resident_pension_subsidy#body"
    lawId := "shanghai_resident_pension_subsidy"
    articleNo := 0
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/shanghai_resident_pension_subsidy.md"
    lineNo := 13 }

def sections : List Sec :=
  [sec_0]

def statute : Statute :=
  { id := "shanghai_resident_pension_subsidy"
    titleZh := "上海市人力资源和社会保障局 上海市财政局关于上海市城乡居民基本养老保险个人缴费和政府补贴标准有关事项的通知"
    titleEn := "Shanghai Notice on Individual Contribution and Government Subsidy Standards for Basic Pension Insurance for Urban and Rural Residents"
    level := NormLevel.normativeDocument
    enactedDate := "2024-03-20"
    effectiveDate := "2024-05-01"
    chinaLawPath := ""
    expectedStartArticle := 0
    sections := sections }

end CnLaw.Generated.ShanghaiResidentPensionSubsidy
