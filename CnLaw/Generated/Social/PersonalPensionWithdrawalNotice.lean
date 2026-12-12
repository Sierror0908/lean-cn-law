import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.PersonalPensionWithdrawalNotice — 关于领取个人养老金有关问题的通知（自动生成结构骨架）

来源：`corpus/personal_pension_withdrawal_notice.md`
共 7 个按原文序号索引的正文段，10 款，6 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.PersonalPensionWithdrawalNotice
open CnLaw

def sec_1 : Sec :=
  { id := "personal_pension_withdrawal_notice#art1"
    lawId := "personal_pension_withdrawal_notice"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6]]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/personal_pension_withdrawal_notice.md"
    lineNo := 15 }

def sec_2 : Sec :=
  { id := "personal_pension_withdrawal_notice#art2"
    lawId := "personal_pension_withdrawal_notice"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/personal_pension_withdrawal_notice.md"
    lineNo := 31 }

def sec_3 : Sec :=
  { id := "personal_pension_withdrawal_notice#art3"
    lawId := "personal_pension_withdrawal_notice"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay, OpenTextureTag.reasonableScope]
    sourceFile := "corpus/personal_pension_withdrawal_notice.md"
    lineNo := 33 }

def sec_4 : Sec :=
  { id := "personal_pension_withdrawal_notice#art4"
    lawId := "personal_pension_withdrawal_notice"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.indeterminateStandard]
    sourceFile := "corpus/personal_pension_withdrawal_notice.md"
    lineNo := 37 }

def sec_5 : Sec :=
  { id := "personal_pension_withdrawal_notice#art5"
    lawId := "personal_pension_withdrawal_notice"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/personal_pension_withdrawal_notice.md"
    lineNo := 41 }

def sec_6 : Sec :=
  { id := "personal_pension_withdrawal_notice#art6"
    lawId := "personal_pension_withdrawal_notice"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/personal_pension_withdrawal_notice.md"
    lineNo := 43 }

def sec_7 : Sec :=
  { id := "personal_pension_withdrawal_notice#art7"
    lawId := "personal_pension_withdrawal_notice"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/personal_pension_withdrawal_notice.md"
    lineNo := 45 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7]

def statute : Statute :=
  { id := "personal_pension_withdrawal_notice"
    titleZh := "关于领取个人养老金有关问题的通知"
    titleEn := "Notice on Matters Concerning Withdrawals from Personal Pensions"
    level := NormLevel.normativeDocument
    enactedDate := "2025-07-13"
    effectiveDate := "2025-09-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.PersonalPensionWithdrawalNotice
