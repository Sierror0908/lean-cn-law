import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.EmployeePensionDecision — 国务院关于完善企业职工基本养老保险制度的决定（自动生成结构骨架）

来源：`corpus/employee_pension_decision.md`
共 1 个无条号正文节点，20 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.EmployeePensionDecision
open CnLaw

def sec_0 : Sec :=
  { id := "employee_pension_decision#body"
    lawId := "employee_pension_decision"
    articleNo := 0
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce), ("4", Status.inForce), ("5", Status.inForce), ("6", Status.inForce), ("7", Status.inForce), ("8", Status.inForce), ("9", Status.inForce), ("10", Status.inForce), ("11", Status.inForce), ("12", Status.inForce), ("13", Status.inForce), ("14", Status.inForce), ("15", Status.inForce), ("16", Status.inForce), ("17", Status.inForce), ("18", Status.inForce), ("19", Status.inForce), ("20", Status.inForce)]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/employee_pension_decision.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_0]

def statute : Statute :=
  { id := "employee_pension_decision"
    titleZh := "国务院关于完善企业职工基本养老保险制度的决定"
    titleEn := "State Council Decision on Improving the Basic Pension Insurance System for Enterprise Employees"
    level := NormLevel.normativeDocument
    enactedDate := "2005-12-03"
    effectiveDate := "2005-12-03"
    chinaLawPath := ""
    expectedStartArticle := 0
    sections := sections }

/-- 附件《个人账户养老金计发月数表》，按 40 至 70 周岁排列。 -/
def paymentMonthsByAge : List Nat :=
  [233, 230, 226, 223, 220, 216, 212, 208, 204, 199, 195, 190, 185, 180, 175, 170, 164, 158, 152, 145, 139, 132, 125, 117, 109, 101, 93, 84, 75, 65, 56]

end CnLaw.Generated.EmployeePensionDecision
