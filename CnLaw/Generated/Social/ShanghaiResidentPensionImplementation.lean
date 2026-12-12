import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.ShanghaiResidentPensionImplementation — 上海市人力资源和社会保障局 上海市财政局 国家税务总局上海市税务局关于实施《上海市城乡居民基本养老保险办法》若干问题处理意见的通知（自动生成结构骨架）

来源：`corpus/shanghai_resident_pension_implementation.md`
共 1 个无条号正文节点，13 款，41 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.ShanghaiResidentPensionImplementation
open CnLaw

def sec_0 : Sec :=
  { id := "shanghai_resident_pension_implementation#body"
    lawId := "shanghai_resident_pension_implementation"
    articleNo := 0
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce), ("4", Status.inForce), ("5", Status.inForce), ("6", Status.inForce), ("7", Status.inForce), ("8", Status.inForce), ("9", Status.inForce), ("10", Status.inForce), ("11", Status.inForce), ("12", Status.inForce), ("13", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [2, 1], [2, 2], [2, 3], [2, 4], [4, 1], [4, 2], [4, 3], [4, 4], [4, 5], [5, 1], [5, 2], [5, 3], [5, 4], [5, 5], [5, 6], [6, 1], [6, 2], [6, 3], [6, 4], [6, 5], [7, 1], [7, 2], [8, 1], [8, 2], [8, 3], [9, 1], [9, 2], [9, 3], [9, 4], [10, 1], [10, 2], [11, 1], [11, 2], [11, 3], [12, 1], [12, 2], [12, 3], [12, 4], [12, 5]]
    openTexture := [OpenTextureTag.discretionaryMay, OpenTextureTag.reasonableScope]
    sourceFile := "corpus/shanghai_resident_pension_implementation.md"
    lineNo := 13 }

def sections : List Sec :=
  [sec_0]

def statute : Statute :=
  { id := "shanghai_resident_pension_implementation"
    titleZh := "上海市人力资源和社会保障局 上海市财政局 国家税务总局上海市税务局关于实施《上海市城乡居民基本养老保险办法》若干问题处理意见的通知"
    titleEn := "Shanghai Notice on Implementing the Measures for Basic Pension Insurance for Urban and Rural Residents"
    level := NormLevel.normativeDocument
    enactedDate := "2024-03-20"
    effectiveDate := "2024-05-01"
    chinaLawPath := ""
    expectedStartArticle := 0
    sections := sections }

end CnLaw.Generated.ShanghaiResidentPensionImplementation
