import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.PensionTransferOpinions — 关于城镇企业职工基本养老保险关系转移接续若干具体问题的意见（自动生成结构骨架）

来源：`corpus/pension_transfer_opinions.md`
共 1 个无条号正文节点，12 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.PensionTransferOpinions
open CnLaw

def sec_0 : Sec :=
  { id := "pension_transfer_opinions#body"
    lawId := "pension_transfer_opinions"
    articleNo := 0
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce), ("4", Status.inForce), ("5", Status.inForce), ("6", Status.inForce), ("7", Status.inForce), ("8", Status.inForce), ("9", Status.inForce), ("10", Status.inForce), ("11", Status.inForce), ("12", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/pension_transfer_opinions.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_0]

def statute : Statute :=
  { id := "pension_transfer_opinions"
    titleZh := "关于城镇企业职工基本养老保险关系转移接续若干具体问题的意见"
    titleEn := "Opinions on Specific Issues in Transferring Basic Pension Insurance for Urban Enterprise Employees"
    level := NormLevel.normativeDocument
    enactedDate := "2010-09-26"
    effectiveDate := "2010-09-26"
    chinaLawPath := ""
    expectedStartArticle := 0
    sections := sections }

end CnLaw.Generated.PensionTransferOpinions
