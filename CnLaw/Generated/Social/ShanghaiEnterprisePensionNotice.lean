import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.ShanghaiEnterprisePensionNotice — 上海市人力资源和社会保障局关于本市企业基本养老金计发办法的通知（自动生成结构骨架）

来源：`corpus/shanghai_enterprise_pension_notice.md`
共 1 个无条号正文节点，5 款，4 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.ShanghaiEnterprisePensionNotice
open CnLaw

def sec_0 : Sec :=
  { id := "shanghai_enterprise_pension_notice#body"
    lawId := "shanghai_enterprise_pension_notice"
    articleNo := 0
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce), ("4", Status.inForce), ("5", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [2, 1], [2, 2]]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/shanghai_enterprise_pension_notice.md"
    lineNo := 13 }

def sections : List Sec :=
  [sec_0]

def statute : Statute :=
  { id := "shanghai_enterprise_pension_notice"
    titleZh := "上海市人力资源和社会保障局关于本市企业基本养老金计发办法的通知"
    titleEn := "Shanghai Notice on Calculating Basic Pensions for Enterprise Employees"
    level := NormLevel.normativeDocument
    enactedDate := "2026-07-24"
    effectiveDate := "2026-08-16"
    chinaLawPath := ""
    expectedStartArticle := 0
    sections := sections }

end CnLaw.Generated.ShanghaiEnterprisePensionNotice
