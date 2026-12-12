import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.ShenzhenWagePayment — 深圳市员工工资支付条例（第九至十四条节录）（自动生成结构骨架）

来源：`corpus/shenzhen_wage_payment.md`
共 6 条，10 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.ShenzhenWagePayment
open CnLaw

def sec_9 : Sec :=
  { id := "shenzhen_wage_payment#art9"
    lawId := "shenzhen_wage_payment"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/shenzhen_wage_payment.md"
    lineNo := 9 }

def sec_10 : Sec :=
  { id := "shenzhen_wage_payment#art10"
    lawId := "shenzhen_wage_payment"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/shenzhen_wage_payment.md"
    lineNo := 11 }

def sec_11 : Sec :=
  { id := "shenzhen_wage_payment#art11"
    lawId := "shenzhen_wage_payment"
    articleNo := 11
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/shenzhen_wage_payment.md"
    lineNo := 15 }

def sec_12 : Sec :=
  { id := "shenzhen_wage_payment#art12"
    lawId := "shenzhen_wage_payment"
    articleNo := 12
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/shenzhen_wage_payment.md"
    lineNo := 21 }

def sec_13 : Sec :=
  { id := "shenzhen_wage_payment#art13"
    lawId := "shenzhen_wage_payment"
    articleNo := 13
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/shenzhen_wage_payment.md"
    lineNo := 23 }

def sec_14 : Sec :=
  { id := "shenzhen_wage_payment#art14"
    lawId := "shenzhen_wage_payment"
    articleNo := 14
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/shenzhen_wage_payment.md"
    lineNo := 25 }

def sections : List Sec :=
  [sec_9, sec_10, sec_11, sec_12, sec_13, sec_14]

def statute : Statute :=
  { id := "shenzhen_wage_payment"
    titleZh := "深圳市员工工资支付条例（第九至十四条节录）"
    titleEn := "Shenzhen Regulations on Payment of Employee Wages (Articles 9–14 excerpt)"
    level := NormLevel.localRegulation
    enactedDate := "2004-08-27"
    effectiveDate := "2025-12-05"
    chinaLawPath := ""
    expectedStartArticle := 9
    sections := sections }

end CnLaw.Generated.ShenzhenWagePayment
