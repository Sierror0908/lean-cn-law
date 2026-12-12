import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.PublicInstitutionServiceReply — 最高人民法院关于事业单位工作人员脱产参加全日制学历教育后违反服务期约定有关问题的批复（自动生成结构骨架）

来源：`corpus/public_institution_service_reply.md`（对照 `lexifina/china-law`: `司法解释/最高人民法院/最高人民法院关于事业单位工作人员脱产参加全日制学历教育后违反服务期约定有关问题的批复`）
共 1 个无条号正文节点，2 款，0 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.PublicInstitutionServiceReply
open CnLaw

def sec_0 : Sec :=
  { id := "public_institution_service_reply#body"
    lawId := "public_institution_service_reply"
    articleNo := 0
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay, OpenTextureTag.fairnessOrGoodFaith, OpenTextureTag.reasonableScope]
    sourceFile := "corpus/public_institution_service_reply.md"
    lineNo := 13 }

def sections : List Sec :=
  [sec_0]

def statute : Statute :=
  { id := "public_institution_service_reply"
    titleZh := "最高人民法院关于事业单位工作人员脱产参加全日制学历教育后违反服务期约定有关问题的批复"
    titleEn := "SPC Reply on Public Institution Staff Breaching Full-time Study Service Period Agreements"
    level := NormLevel.judicialInterpretation
    enactedDate := "2026-07-29"
    effectiveDate := "2026-07-30"
    chinaLawPath := "司法解释/最高人民法院/最高人民法院关于事业单位工作人员脱产参加全日制学历教育后违反服务期约定有关问题的批复"
    expectedStartArticle := 0
    sections := sections }

end CnLaw.Generated.PublicInstitutionServiceReply
