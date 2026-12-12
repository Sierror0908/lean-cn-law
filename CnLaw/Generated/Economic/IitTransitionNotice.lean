import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.IitTransitionNotice — 财政部 税务总局关于个人所得税法修改后有关优惠政策衔接问题的通知（第四部分节录）（自动生成结构骨架）

来源：`corpus/iit_transition_notice.md`
共 1 个无条号正文节点，1 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.IitTransitionNotice
open CnLaw

def sec_0 : Sec :=
  { id := "iit_transition_notice#body"
    lawId := "iit_transition_notice"
    articleNo := 0
    status := Status.inForce
    subs := [("4", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/iit_transition_notice.md"
    lineNo := 9 }

def sections : List Sec :=
  [sec_0]

def statute : Statute :=
  { id := "iit_transition_notice"
    titleZh := "财政部 税务总局关于个人所得税法修改后有关优惠政策衔接问题的通知（第四部分节录）"
    titleEn := "Notice on Transitional Preferences Following the Individual Income Tax Law Amendment (Part IV excerpt)"
    level := NormLevel.normativeDocument
    enactedDate := "2018-12-27"
    effectiveDate := "2019-01-01"
    chinaLawPath := ""
    expectedStartArticle := 0
    sections := sections }

end CnLaw.Generated.IitTransitionNotice
