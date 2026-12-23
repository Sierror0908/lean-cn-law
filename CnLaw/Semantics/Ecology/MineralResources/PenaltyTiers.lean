import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国矿产资源法》第62条、第63条、第65条至第75条 · 罚款档次与处罚触发

2024年11月8日修订通过，2025年7月1日起施行
（版本键2025-07-01），全法共80条。原文逐字核对
仓库固定镜像的逐条规范层
（CnLawNational.N.Ecology.S005）。

本专题只核十三条：第62条监督管理工作中的处分
触发；第63条未取得探矿权勘查（合读第28条免取探矿权
情形，依法免权者不入第1款处罚）与超出勘查区域的
罚款、停业整顿与吊销勘查许可证触发；第65条
建设项目未经批准压覆战略性矿产资源的罚款；
第66条探矿权人未取得勘查许可证作业拒不改正的
罚款；第67条采矿权人未取得采矿许可证作业拒不
改正的倍数罚款与固定罚款两档；第68条造成矿产
资源破坏与未按照保护性开采要求开采的罚款；
第69条勘查结束后未清理、未恢复地表植被的两档
罚款；第70条地质资料与储量报告的两款罚款；
第71条矿区生态修复费用倍数罚款两档；第72条
矿产资源应急状态下单位与个人罚款；第73条拒绝、
阻碍监督检查或者弄虚作假拒不改正的罚款；
第74条公益诉讼触发；第75条民事、治安管理与
刑事责任触发。

既有登记第17、22、24、25、26、28、29、33条与
第64条未取得采矿权开采的倒挂发现不重证，故
本专题不含第64条；第76条转致、第77条外商投资、
第78条境外组织和个人、第79条国际条约与第80条
施行日期不在本专题内，不另写本地日期比较。
第68条第1款冒号后三项情形镜像规范层在条件层
逐项给出，本专题逐项独立入参，引文止于冒号。

金额约定：罚款区间、矿产品市场价值与生态修复
所需费用以整数分计，档次含本数；「五万元以下」
「费用二倍以下」等裁量档下限为零，表示可以
不处或者处零至上限；市场价值或者费用为负属
非法输入，区间无结果，不编码为零罚款；没有
采出矿产品时市场价值入参不参与，不校验其
正负。责令停止、责令改正、没收不在本专题结论
内（责令改正只核触发）；停业整顿、吊销许可证、
收回矿业权、代为清理恢复、处分与转致只核触发
或者资格。并列行为、并列主体逐项独立入参；
情节严重、拒不改正等附加事实未定时，可能影响
的区间无结果、相应触发保留未定，且不污染不
依赖该事实的区间或者触发。
-/

namespace CnLaw.Semantics.Ecology.MineralResources.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  deriving DecidableEq, Repr

/-- 罚款区间与一项触发结论。 -/
@[legal_model] structure FineTriggerResult where
  fine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与两项触发结论。 -/
@[legal_model] structure FineTwoTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 三项触发结论。 -/
@[legal_model] structure ThreeTriggerResult where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取否定条件，供并列主体否定刻画证明"]
theorem factStatus_or_negated_iff (a b : FactStatus) :
    (a.or b) = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取否定条件，供合取要件否定刻画证明"]
theorem factStatus_and_negated_iff (a b : FactStatus) :
    (a.and b) = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_model] def article62 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 62 "1"
        "在矿产资源勘查、开采和矿区生态修复等活动的监督管理工作中滥用职权、玩忽职守、徇私舞弊的，依法给予处分"
     methods := [.literal]
     conclusion := "县级以上人民政府自然资源主管部门和其他有关部门的工作人员在矿产资源勘查、开采和矿区生态修复等活动的监督管理工作中滥用职权、玩忽职守或者徇私舞弊的，触发依法给予处分。"
     scopeNote := "只核第62条处分触发；监督管理工作场景与滥用职权、玩忽职守、徇私舞弊逐项独立入参，主体限于县级以上人民政府自然资源主管部门和其他有关部门的工作人员。"
     externalFacts := ["是否在矿产资源勘查、开采和矿区生态修复等活动的监督管理工作中",
       "是否滥用职权",
       "是否玩忽职守",
       "是否徇私舞弊"] },
   fun context abuse neglect favoritism => context.and ((abuse.or neglect).or favoritism)⟩
theorem article62_established :
    article62.expected .established .established .negated .negated = .established ∧
      article62.expected .established .negated .negated .established = .established := by
  decide
theorem article62_gates :
    article62.expected .negated .established .established .established = .negated ∧
      article62.expected .established .undetermined .negated .negated = .undetermined ∧
      article62.expected .undetermined .established .negated .negated = .undetermined := by
  decide
theorem article62_established_iff (context abuse neglect favoritism : FactStatus) :
    article62.expected context abuse neglect favoritism = .established ↔
      context = .established ∧
        (abuse = .established ∨ neglect = .established ∨ favoritism = .established) := by
  cases context <;> cases abuse <;> cases neglect <;> cases favoritism <;>
    simp [article62, FactStatus.or, FactStatus.and]
theorem article62_negated_iff (context abuse neglect favoritism : FactStatus) :
    article62.expected context abuse neglect favoritism = .negated ↔
      context = .negated ∨
        (abuse = .negated ∧ neglect = .negated ∧ favoritism = .negated) := by
  cases context <;> cases abuse <;> cases neglect <;> cases favoritism <;>
    simp [article62, FactStatus.or, FactStatus.and]

@[legal_model] def article63Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 63 "1"
        "违反本法规定，未取得探矿权勘查矿产资源的，由县级以上人民政府自然资源主管部门责令停止违法行为，没收违法所得以及直接用于违法勘查的工具、设备，并处十万元以上一百万元以下罚款；拒不停止违法行为的，可以责令停业整顿。"
     supporting := [
       ⟨.inEdition ⟨"cn_07_005", "2025-07-01"⟩ 28 "1"
         "有下列情形之一的，无需取得探矿权：", .relatedProvision,
         "第63条第1款须合读第28条：依法无需取得探矿权者不因未取得探矿权受本款处罚。"⟩,
       ⟨.inEdition ⟨"cn_07_005", "2025-07-01"⟩ 28 "1.1"
         "（一）国家出资勘查矿产资源；", .relatedProvision,
         "国家出资勘查为免取探矿权情形之一。"⟩,
       ⟨.inEdition ⟨"cn_07_005", "2025-07-01"⟩ 28 "1.2"
         "（二）采矿权人在登记的开采区域内为开采活动需要进行勘查；", .relatedProvision,
         "采矿权人在登记开采区域内为开采需要勘查为免取探矿权情形之一。"⟩,
       ⟨.inEdition ⟨"cn_07_005", "2025-07-01"⟩ 28 "1.3"
         "（三）国务院和国务院自然资源主管部门规定的其他情形。", .relatedProvision,
         "国务院和国务院自然资源主管部门规定的其他情形为免取探矿权情形之一。"⟩]
     methods := [.literal, .systematic]
     conclusion := "未取得探矿权勘查矿产资源，且不属于第28条无需取得探矿权情形的，并处十万元以上一百万元以下罚款；拒不停止违法行为的，触发可以责令停业整顿。属于第28条免取探矿权情形（如国家出资勘查）的，无本款罚款区间且不触发停业整顿；无权勘查成立而是否免权未定的，区间无结果；此时已明确未拒不停止的，停业整顿资格已被排除为否定，拒不停止成立或者未定的，资格才保留未定。"
     scopeNote := "只核第63条第1款罚款区间与停业整顿资格触发，并合读第28条免取探矿权例外：免权事实独立入参并门控罚款区间与停业整顿资格，依法免权者与普通无权勘查不得同罚；无权勘查成立而免权未定时区间无结果，停业整顿资格须看拒不停止：已明确未拒不停止的资格为否定，拒不停止成立或者未定的资格才保留未定，任一否定性条件已足以排除资格时优先判否。责令停止违法行为、没收违法所得以及直接用于违法勘查的工具、设备不在本结论内。"
     externalFacts := ["是否未取得探矿权勘查矿产资源",
       "是否属于第28条无需取得探矿权的情形（国家出资勘查、采矿权人在登记的开采区域内为开采活动需要进行勘查、国务院和国务院自然资源主管部门规定的其他情形）",
       "是否拒不停止违法行为"] },
   fun violation exempt refusal => ⟨match violation.and exempt.not with | .established => some ⟨10000000, 100000000⟩ | _ => none, (violation.and exempt.not).and refusal⟩⟩
theorem article63Paragraph1_established :
    (article63Paragraph1.expected .established .negated .negated).fine = some ⟨10000000, 100000000⟩ ∧
      (article63Paragraph1.expected .established .negated .established).trigger = .established ∧
      (article63Paragraph1.expected .established .established .established).fine = none ∧
      (article63Paragraph1.expected .established .established .established).trigger = .negated ∧
      (article63Paragraph1.expected .established .undetermined .established).fine = none ∧
      (article63Paragraph1.expected .established .undetermined .established).trigger = .undetermined := by
  decide
theorem article63Paragraph1_gates :
    (article63Paragraph1.expected .negated .negated .established).fine = none ∧
      (article63Paragraph1.expected .undetermined .negated .established).fine = none ∧
      (article63Paragraph1.expected .undetermined .negated .established).trigger = .undetermined ∧
      (article63Paragraph1.expected .established .negated .undetermined).fine = some ⟨10000000, 100000000⟩ ∧
      (article63Paragraph1.expected .established .negated .undetermined).trigger = .undetermined := by
  decide
theorem article63Paragraph1_fine_characterization (violation exempt refusal : FactStatus) (range : FineRange) :
    (article63Paragraph1.expected violation exempt refusal).fine = some range ↔
      violation = .established ∧ exempt = .negated ∧ range = ⟨10000000, 100000000⟩ := by
  cases violation <;> cases exempt <;> cases refusal <;> simp [article63Paragraph1, FactStatus.and, FactStatus.not, eq_comm]
theorem article63Paragraph1_trigger_iff (violation exempt refusal : FactStatus) :
    (article63Paragraph1.expected violation exempt refusal).trigger = .established ↔
      violation = .established ∧ exempt = .negated ∧ refusal = .established := by
  cases violation <;> cases exempt <;> cases refusal <;> simp [article63Paragraph1, FactStatus.and, FactStatus.not]
theorem article63Paragraph1_trigger_negated_iff (violation exempt refusal : FactStatus) :
    (article63Paragraph1.expected violation exempt refusal).trigger = .negated ↔
      violation = .negated ∨ exempt = .established ∨ refusal = .negated := by
  cases violation <;> cases exempt <;> cases refusal <;> simp [article63Paragraph1, FactStatus.and, FactStatus.not]

@[legal_model] def article63Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 63 "2"
        "超出探矿权登记的勘查区域勘查矿产资源的，依照前款规定处罚；拒不停止违法行为，情节严重的，原矿业权出让部门可以吊销其勘查许可证。"
     methods := [.literal]
     conclusion := "超出探矿权登记的勘查区域勘查矿产资源的，依照前款规定处十万元以上一百万元以下罚款；拒不停止违法行为，情节严重的，触发原矿业权出让部门可以吊销其勘查许可证。"
     scopeNote := "只核第63条第2款罚款区间与吊销勘查许可证资格触发；依照前款处罚中的责令停止、没收不在本结论内，罚款区间与第1款相同。"
     externalFacts := ["是否超出探矿权登记的勘查区域勘查矿产资源",
       "是否拒不停止违法行为",
       "是否情节严重"] },
   fun beyond refusal serious => ⟨match beyond with | .established => some ⟨10000000, 100000000⟩ | _ => none, (beyond.and refusal).and serious⟩⟩
theorem article63Paragraph2_established :
    (article63Paragraph2.expected .established .negated .negated).fine = some ⟨10000000, 100000000⟩ ∧
      (article63Paragraph2.expected .established .established .established).trigger = .established ∧
      (article63Paragraph2.expected .established .negated .negated).fine =
        (article63Paragraph1.expected .established .negated .negated).fine := by
  decide
theorem article63Paragraph2_gates :
    (article63Paragraph2.expected .negated .established .established).fine = none ∧
      (article63Paragraph2.expected .established .undetermined .established).fine = some ⟨10000000, 100000000⟩ ∧
      (article63Paragraph2.expected .established .established .undetermined).trigger = .undetermined ∧
      (article63Paragraph2.expected .established .negated .established).trigger = .negated ∧
      (article63Paragraph2.expected .established .undetermined .established).trigger = .undetermined := by
  decide
theorem article63Paragraph2_fine_characterization (beyond refusal serious : FactStatus) (range : FineRange) :
    (article63Paragraph2.expected beyond refusal serious).fine = some range ↔
      beyond = .established ∧ range = ⟨10000000, 100000000⟩ := by
  cases beyond <;> cases refusal <;> cases serious <;> simp [article63Paragraph2, FactStatus.and, eq_comm]
theorem article63Paragraph2_trigger_iff (beyond refusal serious : FactStatus) :
    (article63Paragraph2.expected beyond refusal serious).trigger = .established ↔
      beyond = .established ∧ refusal = .established ∧ serious = .established := by
  cases beyond <;> cases refusal <;> cases serious <;> simp [article63Paragraph2, FactStatus.and]
theorem article63Paragraph2_trigger_negated_iff (beyond refusal serious : FactStatus) :
    (article63Paragraph2.expected beyond refusal serious).trigger = .negated ↔
      beyond = .negated ∨ refusal = .negated ∨ serious = .negated := by
  cases beyond <;> cases refusal <;> cases serious <;> simp [article63Paragraph2, FactStatus.and]

@[legal_model] def article65 :
    LegalModel (FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 65 "1"
        "违反本法规定，建设项目未经批准压覆战略性矿产资源的，由县级以上人民政府自然资源主管部门责令改正，处十万元以上一百万元以下罚款。"
     methods := [.literal]
     conclusion := "建设项目未经批准压覆战略性矿产资源的，处十万元以上一百万元以下罚款，并触发责令改正。"
     scopeNote := "只核第65条罚款区间与责令改正触发；战略性矿产资源的认定不在本结论内。"
     externalFacts := ["建设项目是否未经批准压覆战略性矿产资源"] },
   fun violation => ⟨match violation with | .established => some ⟨10000000, 100000000⟩ | _ => none, violation⟩⟩
theorem article65_established :
    (article65.expected .established).fine = some ⟨10000000, 100000000⟩ ∧
      (article65.expected .established).trigger = .established := by
  decide
theorem article65_gates :
    (article65.expected .negated).fine = none ∧
      (article65.expected .undetermined).fine = none ∧
      (article65.expected .undetermined).trigger = .undetermined ∧
      (article65.expected .negated).trigger = .negated := by
  decide
theorem article65_fine_characterization (violation : FactStatus) (range : FineRange) :
    (article65.expected violation).fine = some range ↔
      violation = .established ∧ range = ⟨10000000, 100000000⟩ := by
  cases violation <;> simp [article65, eq_comm]
theorem article65_trigger_iff (violation : FactStatus) :
    (article65.expected violation).trigger = .established ↔ violation = .established := by
  cases violation <;> simp [article65]
theorem article65_trigger_negated_iff (violation : FactStatus) :
    (article65.expected violation).trigger = .negated ↔ violation = .negated := by
  cases violation <;> simp [article65]

@[legal_model] def article66 :
    LegalModel (FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 66 "1"
        "违反本法规定，探矿权人未取得勘查许可证进行矿产资源勘查作业的，由县级以上人民政府自然资源主管部门责令改正；拒不改正的，没收违法所得以及直接用于违法勘查的工具、设备，处十万元以上五十万元以下罚款，并可以责令停业整顿。"
     methods := [.literal]
     conclusion := "探矿权人未取得勘查许可证进行矿产资源勘查作业，拒不改正的，处十万元以上五十万元以下罚款，并触发可以责令停业整顿。"
     scopeNote := "只核第66条拒不改正时的罚款区间与停业整顿资格触发；责令改正、没收违法所得以及直接用于违法勘查的工具、设备不在本结论内，拒不改正未定时区间无结果。"
     externalFacts := ["探矿权人是否未取得勘查许可证进行矿产资源勘查作业",
       "是否拒不改正"] },
   fun violation refusal => ⟨match violation.and refusal with | .established => some ⟨10000000, 50000000⟩ | _ => none, violation.and refusal⟩⟩
theorem article66_established :
    (article66.expected .established .established).fine = some ⟨10000000, 50000000⟩ ∧
      (article66.expected .established .established).trigger = .established := by
  decide
theorem article66_gates :
    (article66.expected .established .negated).fine = none ∧
      (article66.expected .established .undetermined).fine = none ∧
      (article66.expected .negated .established).fine = none ∧
      (article66.expected .undetermined .established).trigger = .undetermined ∧
      (article66.expected .established .undetermined).trigger = .undetermined := by
  decide
theorem article66_fine_characterization (violation refusal : FactStatus) (range : FineRange) :
    (article66.expected violation refusal).fine = some range ↔
      violation = .established ∧ refusal = .established ∧ range = ⟨10000000, 50000000⟩ := by
  cases violation <;> cases refusal <;> simp [article66, FactStatus.and, eq_comm]
theorem article66_trigger_iff (violation refusal : FactStatus) :
    (article66.expected violation refusal).trigger = .established ↔
      violation = .established ∧ refusal = .established := by
  cases violation <;> cases refusal <;> simp [article66, FactStatus.and]
theorem article66_trigger_negated_iff (violation refusal : FactStatus) :
    (article66.expected violation refusal).trigger = .negated ↔
      violation = .negated ∨ refusal = .negated := by
  cases violation <;> cases refusal <;> simp [article66, FactStatus.and]

@[legal_model] def article67Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 67 "1"
        "违反本法规定，采矿权人未取得采矿许可证进行矿产资源开采作业的，由县级以上人民政府自然资源主管部门责令改正；拒不改正的，没收直接用于违法开采的工具、设备以及违法采出的矿产品，处违法采出的矿产品市场价值一倍以上三倍以下罚款，没有采出矿产品或者违法采出的矿产品市场价值不足十万元的，处十万元以上五十万元以下罚款，并可以责令停业整顿。"
     methods := [.literal]
     conclusion := "采矿权人未取得采矿许可证进行矿产资源开采作业，拒不改正的，处违法采出的矿产品市场价值一倍以上三倍以下罚款；没有采出矿产品或者违法采出的矿产品市场价值不足十万元的，处十万元以上五十万元以下罚款，并触发可以责令停业整顿。"
     scopeNote := "只核第67条第1款拒不改正时的罚款区间与停业整顿资格触发；责令改正、没收不在本结论内。市场价值以整数分计，为负属非法输入区间无结果；没有采出矿产品时市场价值入参不参与、不校验正负；是否采出矿产品未定时区间无结果。"
     externalFacts := ["采矿权人是否未取得采矿许可证进行矿产资源开采作业",
       "是否拒不改正",
       "是否采出矿产品",
       "违法采出的矿产品市场价值（整数分）"] },
   fun violation refusal hasProduct value => ⟨match violation.and refusal, hasProduct with | .established, .negated => some ⟨10000000, 50000000⟩ | .established, .established => if value < 0 then none else if value < 10000000 then some ⟨10000000, 50000000⟩ else some ⟨value, 3 * value⟩ | _, _ => none, violation.and refusal⟩⟩
theorem article67Paragraph1_established :
    (article67Paragraph1.expected .established .established .established 10000000).fine = some ⟨10000000, 30000000⟩ ∧
      (article67Paragraph1.expected .established .established .established 9999999).fine = some ⟨10000000, 50000000⟩ ∧
      (article67Paragraph1.expected .established .established .negated (-1)).fine = some ⟨10000000, 50000000⟩ ∧
      (article67Paragraph1.expected .established .established .established 10000000).trigger = .established := by
  decide
theorem article67Paragraph1_gates :
    (article67Paragraph1.expected .established .negated .established 10000000).fine = none ∧
      (article67Paragraph1.expected .established .undetermined .established 10000000).fine = none ∧
      (article67Paragraph1.expected .established .established .undetermined 10000000).fine = none ∧
      (article67Paragraph1.expected .established .established .established (-1)).fine = none ∧
      (article67Paragraph1.expected .established .established .established (-1)).trigger = .established ∧
      (article67Paragraph1.expected .established .undetermined .established 10000000).trigger = .undetermined := by
  decide
theorem article67Paragraph1_fine_characterization (violation refusal hasProduct : FactStatus) (value : Int) (range : FineRange) :
    (article67Paragraph1.expected violation refusal hasProduct value).fine = some range ↔
      violation = .established ∧ refusal = .established ∧
        ((hasProduct = .negated ∧ range = ⟨10000000, 50000000⟩) ∨
          (hasProduct = .established ∧ 0 ≤ value ∧ value < 10000000 ∧
            range = ⟨10000000, 50000000⟩) ∨
          (hasProduct = .established ∧ 10000000 ≤ value ∧
            range = ⟨value, 3 * value⟩)) := by
  have hNonneg : (0 ≤ value) ↔ ¬ value < 0 := by omega
  have hCap : (10000000 ≤ value) ↔ ¬ value < 10000000 := by omega
  cases violation <;> cases refusal <;> cases hasProduct <;>
    by_cases hNeg : value < 0 <;> by_cases hLow : value < 10000000 <;>
    simp [article67Paragraph1, FactStatus.and, hNeg, hLow, hNonneg, hCap, eq_comm] <;> omega
theorem article67Paragraph1_trigger_iff (violation refusal hasProduct : FactStatus) (value : Int) :
    (article67Paragraph1.expected violation refusal hasProduct value).trigger = .established ↔
      violation = .established ∧ refusal = .established := by
  cases violation <;> cases refusal <;> cases hasProduct <;> simp [article67Paragraph1, FactStatus.and]
theorem article67Paragraph1_trigger_negated_iff (violation refusal hasProduct : FactStatus) (value : Int) :
    (article67Paragraph1.expected violation refusal hasProduct value).trigger = .negated ↔
      violation = .negated ∨ refusal = .negated := by
  cases violation <;> cases refusal <;> cases hasProduct <;> simp [article67Paragraph1, FactStatus.and]

@[legal_model] def article67Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 67 "2"
        "违反本法规定，从事石油、天然气等矿产资源勘查活动，未在国务院自然资源主管部门规定的期限内依法取得采矿许可证进行开采的，依照前款规定处罚。"
     methods := [.literal]
     conclusion := "从事石油、天然气等矿产资源勘查活动，未在国务院自然资源主管部门规定的期限内依法取得采矿许可证进行开采，拒不改正的，依照前款规定处违法采出的矿产品市场价值一倍以上三倍以下罚款，没有采出矿产品或者市场价值不足十万元的处十万元以上五十万元以下罚款，并触发可以责令停业整顿。"
     scopeNote := "只核第67条第2款依照前款处罚的罚款区间与停业整顿资格触发，区间与第1款相同；市场价值以整数分计，为负属非法输入区间无结果；没有采出矿产品时市场价值入参不参与、不校验正负。"
     externalFacts := ["是否从事石油、天然气等矿产资源勘查活动，未在国务院自然资源主管部门规定的期限内依法取得采矿许可证进行开采",
       "是否拒不改正",
       "是否采出矿产品",
       "违法采出的矿产品市场价值（整数分）"] },
   fun violation refusal hasProduct value => ⟨match violation.and refusal, hasProduct with | .established, .negated => some ⟨10000000, 50000000⟩ | .established, .established => if value < 0 then none else if value < 10000000 then some ⟨10000000, 50000000⟩ else some ⟨value, 3 * value⟩ | _, _ => none, violation.and refusal⟩⟩
theorem article67Paragraph2_established :
    (article67Paragraph2.expected .established .established .established 10000000).fine = some ⟨10000000, 30000000⟩ ∧
      (article67Paragraph2.expected .established .established .established 9999999).fine = some ⟨10000000, 50000000⟩ ∧
      (article67Paragraph2.expected .established .established .negated (-1)).fine = some ⟨10000000, 50000000⟩ ∧
      (article67Paragraph2.expected .established .established .established 10000000).trigger = .established := by
  decide
theorem article67Paragraph2_gates :
    (article67Paragraph2.expected .established .negated .established 10000000).fine = none ∧
      (article67Paragraph2.expected .established .undetermined .established 10000000).fine = none ∧
      (article67Paragraph2.expected .established .established .undetermined 10000000).fine = none ∧
      (article67Paragraph2.expected .established .established .established (-1)).fine = none ∧
      (article67Paragraph2.expected .established .established .established (-1)).trigger = .established ∧
      (article67Paragraph2.expected .established .undetermined .established 10000000).trigger = .undetermined := by
  decide
theorem article67Paragraph2_fine_characterization (violation refusal hasProduct : FactStatus) (value : Int) (range : FineRange) :
    (article67Paragraph2.expected violation refusal hasProduct value).fine = some range ↔
      violation = .established ∧ refusal = .established ∧
        ((hasProduct = .negated ∧ range = ⟨10000000, 50000000⟩) ∨
          (hasProduct = .established ∧ 0 ≤ value ∧ value < 10000000 ∧
            range = ⟨10000000, 50000000⟩) ∨
          (hasProduct = .established ∧ 10000000 ≤ value ∧
            range = ⟨value, 3 * value⟩)) := by
  have hNonneg : (0 ≤ value) ↔ ¬ value < 0 := by omega
  have hCap : (10000000 ≤ value) ↔ ¬ value < 10000000 := by omega
  cases violation <;> cases refusal <;> cases hasProduct <;>
    by_cases hNeg : value < 0 <;> by_cases hLow : value < 10000000 <;>
    simp [article67Paragraph2, FactStatus.and, hNeg, hLow, hNonneg, hCap, eq_comm] <;> omega
theorem article67Paragraph2_trigger_iff (violation refusal hasProduct : FactStatus) (value : Int) :
    (article67Paragraph2.expected violation refusal hasProduct value).trigger = .established ↔
      violation = .established ∧ refusal = .established := by
  cases violation <;> cases refusal <;> cases hasProduct <;> simp [article67Paragraph2, FactStatus.and]
theorem article67Paragraph2_trigger_negated_iff (violation refusal hasProduct : FactStatus) (value : Int) :
    (article67Paragraph2.expected violation refusal hasProduct value).trigger = .negated ↔
      violation = .negated ∨ refusal = .negated := by
  cases violation <;> cases refusal <;> cases hasProduct <;> simp [article67Paragraph2, FactStatus.and]

@[legal_model] def article68Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 68 "1"
        "违反本法规定，有下列情形之一，造成矿产资源破坏的，由县级以上人民政府自然资源主管部门责令改正，处十万元以上五十万元以下罚款；拒不改正的，可以责令停业整顿；情节严重的，原矿业权出让部门可以吊销其勘查许可证、采矿许可证："
     methods := [.literal]
     conclusion := "有列举情形之一并造成矿产资源破坏的，处十万元以上五十万元以下罚款；拒不改正的触发可以责令停业整顿，情节严重的触发原矿业权出让部门可以吊销勘查许可证、采矿许可证。"
     scopeNote := "只核第68条第1款罚款区间与停业整顿、吊销许可证资格触发；责令改正不在本结论内。三项列举情形与造成矿产资源破坏逐项独立入参，拒不改正、情节严重未定不污染罚款区间。"
     externalFacts := ["是否未按照经批准的勘查方案、开采方案进行矿产资源勘查、开采作业",
       "是否采取不合理的开采顺序、开采方法开采矿产资源",
       "矿产资源开采回采率、选矿回收率和综合利用率是否未达到有关国家标准的要求",
       "是否造成矿产资源破坏",
       "是否拒不改正",
       "是否情节严重"] },
   fun act1 act2 act3 destruction refusal serious => ⟨match ((act1.or act2).or act3).and destruction with | .established => some ⟨10000000, 50000000⟩ | _ => none, (((act1.or act2).or act3).and destruction).and refusal, (((act1.or act2).or act3).and destruction).and serious⟩⟩
theorem article68Paragraph1_established :
    (article68Paragraph1.expected .established .negated .negated .established .negated .negated).fine = some ⟨10000000, 50000000⟩ ∧
      (article68Paragraph1.expected .negated .negated .established .established .established .negated).firstTrigger = .established ∧
      (article68Paragraph1.expected .negated .established .negated .established .negated .established).secondTrigger = .established ∧
      (article68Paragraph1.expected .established .negated .negated .established .established .negated).firstTrigger = .established ∧
      (article68Paragraph1.expected .established .negated .negated .established .established .negated).secondTrigger = .negated ∧
      (article68Paragraph1.expected .established .negated .negated .established .negated .established).firstTrigger = .negated ∧
      (article68Paragraph1.expected .established .negated .negated .established .negated .established).secondTrigger = .established := by
  decide
theorem article68Paragraph1_gates :
    (article68Paragraph1.expected .established .negated .negated .negated .established .established).fine = none ∧
      (article68Paragraph1.expected .undetermined .negated .negated .established .established .established).fine = none ∧
      (article68Paragraph1.expected .established .negated .negated .established .undetermined .undetermined).fine = some ⟨10000000, 50000000⟩ ∧
      (article68Paragraph1.expected .established .negated .negated .established .undetermined .negated).firstTrigger = .undetermined ∧
      (article68Paragraph1.expected .established .negated .negated .established .undetermined .negated).secondTrigger = .negated ∧
      (article68Paragraph1.expected .established .negated .negated .established .negated .undetermined).firstTrigger = .negated ∧
      (article68Paragraph1.expected .established .negated .negated .established .negated .undetermined).secondTrigger = .undetermined := by
  decide
theorem article68Paragraph1_fine_characterization (act1 act2 act3 destruction refusal serious : FactStatus) (range : FineRange) :
    (article68Paragraph1.expected act1 act2 act3 destruction refusal serious).fine = some range ↔
      (act1 = .established ∨ act2 = .established ∨ act3 = .established) ∧
        destruction = .established ∧ range = ⟨10000000, 50000000⟩ := by
  have hBaseIff : (((act1.or act2).or act3).and destruction = .established) ↔
      (act1 = .established ∨ act2 = .established ∨ act3 = .established) ∧
        destruction = .established := by
    rw [factStatus_and_established_iff, factStatus_or_established_iff,
      factStatus_or_established_iff]
    constructor
    · intro h
      refine ⟨?_, h.2⟩
      rcases h.1 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · intro h
      refine ⟨?_, h.2⟩
      rcases h.1 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  by_cases hBase : ((act1.or act2).or act3).and destruction = .established
  · have h := hBaseIff.mp hBase
    simp only [article68Paragraph1, hBase]
    simp [h.1, h.2, eq_comm]
  · have hNot : ¬ ((act1 = .established ∨ act2 = .established ∨
        act3 = .established) ∧ destruction = .established) :=
      fun h => hBase (hBaseIff.mpr h)
    cases hEq : ((act1.or act2).or act3).and destruction
    · exact absurd hEq hBase
    · simp only [article68Paragraph1, hEq]
      constructor
      · intro hr
        cases hr
      · intro h
        exact absurd ⟨h.1, h.2.1⟩ hNot
    · simp only [article68Paragraph1, hEq]
      constructor
      · intro hr
        cases hr
      · intro h
        exact absurd ⟨h.1, h.2.1⟩ hNot
theorem article68Paragraph1_firstTrigger_iff (act1 act2 act3 destruction refusal serious : FactStatus) :
    (article68Paragraph1.expected act1 act2 act3 destruction refusal serious).firstTrigger = .established ↔
      (act1 = .established ∨ act2 = .established ∨ act3 = .established) ∧
        destruction = .established ∧ refusal = .established := by
  simp only [article68Paragraph1, factStatus_and_established_iff,
    factStatus_or_established_iff]
  constructor
  · intro h
    refine ⟨?_, h.1.2, h.2⟩
    rcases h.1.1 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro h
    have hActs : (act1 = .established ∨ act2 = .established) ∨
        act3 = .established := by
      rcases h.1 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    exact ⟨⟨hActs, h.2.1⟩, h.2.2⟩
theorem article68Paragraph1_secondTrigger_iff (act1 act2 act3 destruction refusal serious : FactStatus) :
    (article68Paragraph1.expected act1 act2 act3 destruction refusal serious).secondTrigger = .established ↔
      (act1 = .established ∨ act2 = .established ∨ act3 = .established) ∧
        destruction = .established ∧ serious = .established := by
  simp only [article68Paragraph1, factStatus_and_established_iff,
    factStatus_or_established_iff]
  constructor
  · intro h
    refine ⟨?_, h.1.2, h.2⟩
    rcases h.1.1 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro h
    have hActs : (act1 = .established ∨ act2 = .established) ∨
        act3 = .established := by
      rcases h.1 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    exact ⟨⟨hActs, h.2.1⟩, h.2.2⟩
theorem article68Paragraph1_firstTrigger_negated_iff (act1 act2 act3 destruction refusal serious : FactStatus) :
    (article68Paragraph1.expected act1 act2 act3 destruction refusal serious).firstTrigger = .negated ↔
      (act1 = .negated ∧ act2 = .negated ∧ act3 = .negated) ∨
        destruction = .negated ∨ refusal = .negated := by
  simp only [article68Paragraph1, factStatus_and_negated_iff,
    factStatus_or_negated_iff]
  constructor
  · intro h
    rcases h with (h | h) | h
    · rcases h with ⟨⟨h1, h2⟩, h3⟩
      exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro h
    rcases h with ⟨h1, h2, h3⟩ | h | h
    · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
theorem article68Paragraph1_secondTrigger_negated_iff (act1 act2 act3 destruction refusal serious : FactStatus) :
    (article68Paragraph1.expected act1 act2 act3 destruction refusal serious).secondTrigger = .negated ↔
      (act1 = .negated ∧ act2 = .negated ∧ act3 = .negated) ∨
        destruction = .negated ∨ serious = .negated := by
  simp only [article68Paragraph1, factStatus_and_negated_iff,
    factStatus_or_negated_iff]
  constructor
  · intro h
    rcases h with (h | h) | h
    · rcases h with ⟨⟨h1, h2⟩, h3⟩
      exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro h
    rcases h with ⟨h1, h2, h3⟩ | h | h
    · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

@[legal_model] def article68Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 68 "2"
        "违反本法规定，未按照保护性开采要求开采特定战略性矿产资源的，依照前款规定处罚；法律、行政法规另有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "未按照保护性开采要求开采特定战略性矿产资源，且法律、行政法规没有另有规定的，依照前款规定处十万元以上五十万元以下罚款；拒不改正的触发可以责令停业整顿，情节严重的触发可以吊销勘查许可证、采矿许可证。"
     scopeNote := "只核第68条第2款依照前款处罚的罚款区间与停业整顿、吊销许可证资格触发；法律、行政法规另有规定成立时本款不适用、未定时区间无结果，不编码为零罚款。"
     externalFacts := ["是否未按照保护性开采要求开采特定战略性矿产资源",
       "法律、行政法规是否另有规定",
       "是否拒不改正",
       "是否情节严重"] },
   fun violation otherLaw refusal serious => ⟨match violation.and otherLaw.not with | .established => some ⟨10000000, 50000000⟩ | _ => none, (violation.and otherLaw.not).and refusal, (violation.and otherLaw.not).and serious⟩⟩
theorem article68Paragraph2_established :
    (article68Paragraph2.expected .established .negated .negated .negated).fine = some ⟨10000000, 50000000⟩ ∧
      (article68Paragraph2.expected .established .negated .established .established).firstTrigger = .established ∧
      (article68Paragraph2.expected .established .negated .established .established).secondTrigger = .established ∧
      (article68Paragraph2.expected .established .negated .negated .established).firstTrigger = .negated ∧
      (article68Paragraph2.expected .established .negated .negated .established).secondTrigger = .established ∧
      (article68Paragraph2.expected .established .negated .established .negated).firstTrigger = .established ∧
      (article68Paragraph2.expected .established .negated .established .negated).secondTrigger = .negated := by
  decide
theorem article68Paragraph2_gates :
    (article68Paragraph2.expected .established .established .established .established).fine = none ∧
      (article68Paragraph2.expected .established .undetermined .established .established).fine = none ∧
      (article68Paragraph2.expected .established .negated .undetermined .negated).fine = some ⟨10000000, 50000000⟩ ∧
      (article68Paragraph2.expected .negated .negated .established .established).firstTrigger = .negated ∧
      (article68Paragraph2.expected .established .negated .undetermined .negated).firstTrigger = .undetermined ∧
      (article68Paragraph2.expected .established .negated .undetermined .negated).secondTrigger = .negated ∧
      (article68Paragraph2.expected .established .negated .negated .undetermined).firstTrigger = .negated ∧
      (article68Paragraph2.expected .established .negated .negated .undetermined).secondTrigger = .undetermined ∧
      (article68Paragraph2.expected .established .undetermined .negated .established).firstTrigger = .negated ∧
      (article68Paragraph2.expected .established .undetermined .negated .established).secondTrigger = .undetermined := by
  decide
theorem article68Paragraph2_fine_characterization (violation otherLaw refusal serious : FactStatus) (range : FineRange) :
    (article68Paragraph2.expected violation otherLaw refusal serious).fine = some range ↔
      violation = .established ∧ otherLaw = .negated ∧ range = ⟨10000000, 50000000⟩ := by
  cases violation <;> cases otherLaw <;> cases refusal <;> cases serious <;> simp [article68Paragraph2, FactStatus.and, FactStatus.not, eq_comm]
theorem article68Paragraph2_firstTrigger_iff (violation otherLaw refusal serious : FactStatus) :
    (article68Paragraph2.expected violation otherLaw refusal serious).firstTrigger = .established ↔
      violation = .established ∧ otherLaw = .negated ∧ refusal = .established := by
  cases violation <;> cases otherLaw <;> cases refusal <;> cases serious <;> simp [article68Paragraph2, FactStatus.and, FactStatus.not]
theorem article68Paragraph2_secondTrigger_iff (violation otherLaw refusal serious : FactStatus) :
    (article68Paragraph2.expected violation otherLaw refusal serious).secondTrigger = .established ↔
      violation = .established ∧ otherLaw = .negated ∧ serious = .established := by
  cases violation <;> cases otherLaw <;> cases refusal <;> cases serious <;> simp [article68Paragraph2, FactStatus.and, FactStatus.not]
theorem article68Paragraph2_firstTrigger_negated_iff (violation otherLaw refusal serious : FactStatus) :
    (article68Paragraph2.expected violation otherLaw refusal serious).firstTrigger = .negated ↔
      violation = .negated ∨ otherLaw = .established ∨ refusal = .negated := by
  cases violation <;> cases otherLaw <;> cases refusal <;> cases serious <;> simp [article68Paragraph2, FactStatus.and, FactStatus.not]
theorem article68Paragraph2_secondTrigger_negated_iff (violation otherLaw refusal serious : FactStatus) :
    (article68Paragraph2.expected violation otherLaw refusal serious).secondTrigger = .negated ↔
      violation = .negated ∨ otherLaw = .established ∨ serious = .negated := by
  cases violation <;> cases otherLaw <;> cases refusal <;> cases serious <;> simp [article68Paragraph2, FactStatus.and, FactStatus.not]

@[legal_model] def article69 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 69 "1"
        "违反本法规定，勘查活动结束后探矿权人未及时对勘查区域进行清理或者未及时恢复受到破坏的地表植被的，由县级以上人民政府自然资源主管部门责令改正，可以处五万元以下罚款；拒不改正的，处五万元以上十万元以下罚款，由县级以上人民政府自然资源主管部门确定有关单位代为清理、恢复，所需费用由探矿权人承担。"
     methods := [.literal]
     conclusion := "勘查活动结束后探矿权人未及时对勘查区域进行清理或者未及时恢复受到破坏的地表植被的，可以处五万元以下罚款；拒不改正的，处五万元以上十万元以下罚款，并触发由有关单位代为清理、恢复且费用由探矿权人承担。"
     scopeNote := "只核第69条两档罚款区间与代为清理、恢复触发；责令改正不在本结论内。五万元以下裁量档下限为零；拒不改正未定时两档不能确定、区间无结果（两档仅在五万元一点相接）。"
     externalFacts := ["勘查活动结束后探矿权人是否未及时对勘查区域进行清理",
       "勘查活动结束后探矿权人是否未及时恢复受到破坏的地表植被",
       "是否拒不改正"] },
   fun notClean notRestore refusal => ⟨match notClean.or notRestore, refusal with | .established, .negated => some ⟨0, 5000000⟩ | .established, .established => some ⟨5000000, 10000000⟩ | _, _ => none, (notClean.or notRestore).and refusal⟩⟩
theorem article69_established :
    (article69.expected .established .negated .negated).fine = some ⟨0, 5000000⟩ ∧
      (article69.expected .negated .established .established).fine = some ⟨5000000, 10000000⟩ ∧
      (article69.expected .negated .established .established).trigger = .established := by
  decide
theorem article69_gates :
    (article69.expected .negated .negated .established).fine = none ∧
      (article69.expected .established .negated .undetermined).fine = none ∧
      (article69.expected .undetermined .negated .established).fine = none ∧
      (article69.expected .established .negated .undetermined).trigger = .undetermined ∧
      (article69.expected .negated .established .undetermined).trigger = .undetermined := by
  decide
theorem article69_fine_characterization (notClean notRestore refusal : FactStatus) (range : FineRange) :
    (article69.expected notClean notRestore refusal).fine = some range ↔
      (notClean = .established ∨ notRestore = .established) ∧
        ((refusal = .negated ∧ range = ⟨0, 5000000⟩) ∨
          (refusal = .established ∧ range = ⟨5000000, 10000000⟩)) := by
  cases notClean <;> cases notRestore <;> cases refusal <;> simp [article69, FactStatus.or, FactStatus.and, eq_comm]
theorem article69_trigger_iff (notClean notRestore refusal : FactStatus) :
    (article69.expected notClean notRestore refusal).trigger = .established ↔
      (notClean = .established ∨ notRestore = .established) ∧ refusal = .established := by
  cases notClean <;> cases notRestore <;> cases refusal <;> simp [article69, FactStatus.or, FactStatus.and]
theorem article69_trigger_negated_iff (notClean notRestore refusal : FactStatus) :
    (article69.expected notClean notRestore refusal).trigger = .negated ↔
      (notClean = .negated ∧ notRestore = .negated) ∨ refusal = .negated := by
  cases notClean <;> cases notRestore <;> cases refusal <;> simp [article69, FactStatus.or, FactStatus.and]

@[legal_model] def article70Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 70 "1"
        "未按照规定汇交地质资料，或者矿业权人未按照规定编制并报送矿产资源储量报告的，由县级以上人民政府自然资源主管部门责令改正，处二万元以上十万元以下罚款；情节严重的，处十万元以上五十万元以下罚款。"
     methods := [.literal]
     conclusion := "未按照规定汇交地质资料，或者矿业权人未按照规定编制并报送矿产资源储量报告的，处二万元以上十万元以下罚款；情节严重的，处十万元以上五十万元以下罚款，并触发责令改正。"
     scopeNote := "只核第70条第1款两档罚款区间与责令改正触发；两类行为逐项独立入参，情节严重未定时两档不能确定、区间无结果（两档仅在十万元一点相接）。"
     externalFacts := ["是否未按照规定汇交地质资料",
       "矿业权人是否未按照规定编制并报送矿产资源储量报告",
       "是否情节严重"] },
   fun act1 act2 serious => ⟨match act1.or act2, serious with | .established, .negated => some ⟨2000000, 10000000⟩ | .established, .established => some ⟨10000000, 50000000⟩ | _, _ => none, act1.or act2⟩⟩
theorem article70Paragraph1_established :
    (article70Paragraph1.expected .established .negated .negated).fine = some ⟨2000000, 10000000⟩ ∧
      (article70Paragraph1.expected .negated .established .established).fine = some ⟨10000000, 50000000⟩ ∧
      (article70Paragraph1.expected .negated .established .undetermined).trigger = .established := by
  decide
theorem article70Paragraph1_gates :
    (article70Paragraph1.expected .negated .negated .established).fine = none ∧
      (article70Paragraph1.expected .established .negated .undetermined).fine = none ∧
      (article70Paragraph1.expected .undetermined .negated .negated).fine = none ∧
      (article70Paragraph1.expected .undetermined .negated .negated).trigger = .undetermined ∧
      (article70Paragraph1.expected .negated .undetermined .established).trigger = .undetermined := by
  decide
theorem article70Paragraph1_fine_characterization (act1 act2 serious : FactStatus) (range : FineRange) :
    (article70Paragraph1.expected act1 act2 serious).fine = some range ↔
      (act1 = .established ∨ act2 = .established) ∧
        ((serious = .negated ∧ range = ⟨2000000, 10000000⟩) ∨
          (serious = .established ∧ range = ⟨10000000, 50000000⟩)) := by
  cases act1 <;> cases act2 <;> cases serious <;> simp [article70Paragraph1, FactStatus.or, eq_comm]
theorem article70Paragraph1_trigger_iff (act1 act2 serious : FactStatus) :
    (article70Paragraph1.expected act1 act2 serious).trigger = .established ↔
      act1 = .established ∨ act2 = .established := by
  cases act1 <;> cases act2 <;> cases serious <;> simp [article70Paragraph1, FactStatus.or]
theorem article70Paragraph1_trigger_negated_iff (act1 act2 serious : FactStatus) :
    (article70Paragraph1.expected act1 act2 serious).trigger = .negated ↔
      act1 = .negated ∧ act2 = .negated := by
  cases act1 <;> cases act2 <;> cases serious <;> simp [article70Paragraph1, FactStatus.or]

@[legal_model] def article70Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 70 "2"
        "矿业权人故意报送虚假的矿产资源储量报告的，由县级以上人民政府自然资源主管部门没收违法所得，并处二十万元以上一百万元以下罚款；情节严重的，由原矿业权出让部门收回矿业权。"
     methods := [.literal]
     conclusion := "矿业权人故意报送虚假的矿产资源储量报告（故意针对报告虚假，即故意虚报，非仅主动报送而不知有误）的，并处二十万元以上一百万元以下罚款；情节严重的，触发由原矿业权出让部门收回矿业权。"
     scopeNote := "只核第70条第2款罚款区间与收回矿业权资格触发；没收违法所得不在本结论内。故意须针对报告虚假（故意虚报），与报告虚假逐项独立入参，主动报送但不知有误不构成故意虚报；情节严重未定不污染罚款区间。"
     externalFacts := ["矿业权人是否故意虚报矿产资源储量报告（故意针对报告虚假）",
       "报送的矿产资源储量报告是否虚假",
       "是否情节严重"] },
   fun intentional falseReport serious => ⟨match intentional.and falseReport with | .established => some ⟨20000000, 100000000⟩ | _ => none, (intentional.and falseReport).and serious⟩⟩
theorem article70Paragraph2_established :
    (article70Paragraph2.expected .established .established .negated).fine = some ⟨20000000, 100000000⟩ ∧
      (article70Paragraph2.expected .established .established .established).trigger = .established := by
  decide
theorem article70Paragraph2_gates :
    (article70Paragraph2.expected .established .negated .established).fine = none ∧
      (article70Paragraph2.expected .undetermined .established .established).fine = none ∧
      (article70Paragraph2.expected .established .established .undetermined).fine = some ⟨20000000, 100000000⟩ ∧
      (article70Paragraph2.expected .established .established .undetermined).trigger = .undetermined ∧
      (article70Paragraph2.expected .undetermined .established .established).trigger = .undetermined := by
  decide
theorem article70Paragraph2_fine_characterization (intentional falseReport serious : FactStatus) (range : FineRange) :
    (article70Paragraph2.expected intentional falseReport serious).fine = some range ↔
      intentional = .established ∧ falseReport = .established ∧ range = ⟨20000000, 100000000⟩ := by
  cases intentional <;> cases falseReport <;> cases serious <;> simp [article70Paragraph2, FactStatus.and, eq_comm]
theorem article70Paragraph2_trigger_iff (intentional falseReport serious : FactStatus) :
    (article70Paragraph2.expected intentional falseReport serious).trigger = .established ↔
      intentional = .established ∧ falseReport = .established ∧ serious = .established := by
  cases intentional <;> cases falseReport <;> cases serious <;> simp [article70Paragraph2, FactStatus.and]
theorem article70Paragraph2_trigger_negated_iff (intentional falseReport serious : FactStatus) :
    (article70Paragraph2.expected intentional falseReport serious).trigger = .negated ↔
      intentional = .negated ∨ falseReport = .negated ∨ serious = .negated := by
  cases intentional <;> cases falseReport <;> cases serious <;> simp [article70Paragraph2, FactStatus.and]

@[legal_model] def article71 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 71 "1"
        "违反本法规定，采矿权人不履行矿区生态修复义务或者未按照经批准的矿区生态修复方案进行矿区生态修复的，由县级以上人民政府自然资源主管部门责令改正，可以处矿区生态修复所需费用二倍以下罚款；拒不改正的，处矿区生态修复所需费用二倍以上五倍以下罚款，由县级以上人民政府自然资源主管部门确定有关单位代为修复，所需费用由采矿权人承担。"
     methods := [.literal]
     conclusion := "采矿权人不履行矿区生态修复义务或者未按照经批准的矿区生态修复方案进行矿区生态修复的，可以处矿区生态修复所需费用二倍以下罚款；拒不改正的，处矿区生态修复所需费用二倍以上五倍以下罚款，并触发由有关单位代为修复且费用由采矿权人承担。"
     scopeNote := "只核第71条两档倍数罚款区间与代为修复触发；责令改正不在本结论内。所需费用以整数分计，为负属非法输入区间无结果；费用为零时两档同为零、拒不改正未定不影响区间；费用为正而拒不改正未定时区间无结果（两档仅在二倍一点相接）。"
     externalFacts := ["采矿权人是否不履行矿区生态修复义务",
       "采矿权人是否未按照经批准的矿区生态修复方案进行矿区生态修复",
       "是否拒不改正",
       "矿区生态修复所需费用（整数分）"] },
   fun notPerform notPerPlan refusal cost => ⟨match notPerform.or notPerPlan with | .established => (if cost < 0 then none else if cost = 0 then some ⟨0, 0⟩ else match refusal with | .negated => some ⟨0, 2 * cost⟩ | .established => some ⟨2 * cost, 5 * cost⟩ | .undetermined => none) | _ => none, (notPerform.or notPerPlan).and refusal⟩⟩
theorem article71_established :
    (article71.expected .established .negated .negated 100).fine = some ⟨0, 200⟩ ∧
      (article71.expected .negated .established .established 100).fine = some ⟨200, 500⟩ ∧
      (article71.expected .established .negated .undetermined 0).fine = some ⟨0, 0⟩ ∧
      (article71.expected .negated .established .established 100).trigger = .established := by
  decide
theorem article71_gates :
    (article71.expected .negated .negated .established 100).fine = none ∧
      (article71.expected .established .negated .undetermined 100).fine = none ∧
      (article71.expected .established .negated .established (-1)).fine = none ∧
      (article71.expected .established .negated .established (-1)).trigger = .established ∧
      (article71.expected .established .negated .undetermined 1).trigger = .undetermined := by
  decide
theorem article71_fine_characterization (notPerform notPerPlan refusal : FactStatus) (cost : Int) (range : FineRange) :
    (article71.expected notPerform notPerPlan refusal cost).fine = some range ↔
      (notPerform = .established ∨ notPerPlan = .established) ∧ 0 ≤ cost ∧
        ((cost = 0 ∧ range = ⟨0, 0⟩) ∨
          (0 < cost ∧ refusal = .negated ∧ range = ⟨0, 2 * cost⟩) ∨
          (0 < cost ∧ refusal = .established ∧ range = ⟨2 * cost, 5 * cost⟩)) := by
  have hNonneg : (0 ≤ cost) ↔ ¬ cost < 0 := by omega
  have hPos : (0 < cost) ↔ ¬ cost < 0 ∧ cost ≠ 0 := by omega
  cases notPerform <;> cases notPerPlan <;> cases refusal <;>
    by_cases hNeg : cost < 0 <;> by_cases hZero : cost = 0 <;>
    simp [article71, FactStatus.or, FactStatus.and, hNeg, hZero, hNonneg, hPos, eq_comm]
theorem article71_trigger_iff (notPerform notPerPlan refusal : FactStatus) (cost : Int) :
    (article71.expected notPerform notPerPlan refusal cost).trigger = .established ↔
      (notPerform = .established ∨ notPerPlan = .established) ∧ refusal = .established := by
  cases notPerform <;> cases notPerPlan <;> cases refusal <;> simp [article71, FactStatus.or, FactStatus.and]
theorem article71_trigger_negated_iff (notPerform notPerPlan refusal : FactStatus) (cost : Int) :
    (article71.expected notPerform notPerPlan refusal cost).trigger = .negated ↔
      (notPerform = .negated ∧ notPerPlan = .negated) ∨ refusal = .negated := by
  cases notPerform <;> cases notPerPlan <;> cases refusal <;> simp [article71, FactStatus.or, FactStatus.and]

@[legal_model] def article72 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 72 "1"
        "出现矿产资源应急状态时，有关单位和个人违反本法规定，不服从统一指挥和安排、不承担相应的应急义务或者不配合采取应急处置措施的，由省级以上人民政府自然资源主管部门或者其他有关部门责令改正，给予警告或者通报批评；拒不改正的，对单位处十万元以上五十万元以下罚款，根据情节轻重，可以责令停业整顿或者依法吊销相关许可证件，对个人处一万元以上五万元以下罚款。"
     methods := [.literal]
     conclusion := "出现矿产资源应急状态时，有关单位和个人不服从统一指挥和安排、不承担相应的应急义务或者不配合采取应急处置措施，拒不改正的，对单位处十万元以上五十万元以下罚款，对个人处一万元以上五万元以下罚款；对单位并触发根据情节轻重可以责令停业整顿或者依法吊销相关许可证件。"
     scopeNote := "只核第72条拒不改正时的单位与个人罚款区间及单位停业整顿、吊销许可证件资格触发；责令改正、警告或者通报批评不在本结论内。主体为单位成立、为个人否定、未定时区间无结果；三类不配合行为逐项独立入参。"
     externalFacts := ["是否出现矿产资源应急状态",
       "是否不服从统一指挥和安排",
       "是否不承担相应的应急义务",
       "是否不配合采取应急处置措施",
       "是否拒不改正",
       "主体是否为单位（个人为否定）"] },
   fun emergency disobey1 disobey2 disobey3 refusal isUnit => ⟨match (emergency.and ((disobey1.or disobey2).or disobey3)).and refusal, isUnit with | .established, .established => some ⟨10000000, 50000000⟩ | .established, .negated => some ⟨1000000, 5000000⟩ | _, _ => none, ((emergency.and ((disobey1.or disobey2).or disobey3)).and refusal).and isUnit⟩⟩
theorem article72_established :
    (article72.expected .established .established .negated .negated .established .established).fine = some ⟨10000000, 50000000⟩ ∧
      (article72.expected .established .negated .negated .established .established .negated).fine = some ⟨1000000, 5000000⟩ ∧
      (article72.expected .established .established .negated .negated .established .established).trigger = .established ∧
      (article72.expected .established .established .negated .negated .established .negated).trigger = .negated := by
  decide
theorem article72_gates :
    (article72.expected .negated .established .negated .negated .established .established).fine = none ∧
      (article72.expected .established .established .negated .negated .negated .established).fine = none ∧
      (article72.expected .established .established .negated .negated .established .undetermined).fine = none ∧
      (article72.expected .established .undetermined .negated .negated .established .established).fine = none ∧
      (article72.expected .established .negated .established .negated .established .undetermined).trigger = .undetermined := by
  decide
theorem article72_fine_characterization (emergency disobey1 disobey2 disobey3 refusal isUnit : FactStatus) (range : FineRange) :
    (article72.expected emergency disobey1 disobey2 disobey3 refusal isUnit).fine = some range ↔
      emergency = .established ∧
        (disobey1 = .established ∨ disobey2 = .established ∨ disobey3 = .established) ∧
        refusal = .established ∧
        ((isUnit = .established ∧ range = ⟨10000000, 50000000⟩) ∨
          (isUnit = .negated ∧ range = ⟨1000000, 5000000⟩)) := by
  have hBaseIff : ((emergency.and ((disobey1.or disobey2).or disobey3)).and
        refusal = .established) ↔
      emergency = .established ∧
        (disobey1 = .established ∨ disobey2 = .established ∨
          disobey3 = .established) ∧ refusal = .established := by
    rw [factStatus_and_established_iff, factStatus_and_established_iff,
      factStatus_or_established_iff, factStatus_or_established_iff]
    constructor
    · intro h
      refine ⟨h.1.1, ?_, h.2⟩
      rcases h.1.2 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · intro h
      refine ⟨⟨h.1, ?_⟩, h.2.2⟩
      rcases h.2.1 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  by_cases hBase : (emergency.and ((disobey1.or disobey2).or disobey3)).and
      refusal = .established
  · have h := hBaseIff.mp hBase
    cases isUnit <;> simp only [article72, hBase] <;>
      simp [h.1, h.2.1, h.2.2, eq_comm]
  · have hNot : ¬ (emergency = .established ∧
        (disobey1 = .established ∨ disobey2 = .established ∨
          disobey3 = .established) ∧ refusal = .established) :=
      fun h => hBase (hBaseIff.mpr h)
    cases hEq : (emergency.and ((disobey1.or disobey2).or disobey3)).and
        refusal
    · exact absurd hEq hBase
    · cases isUnit <;> simp only [article72, hEq] <;> constructor
      · intro hr
        cases hr
      · intro h
        exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hNot
      · intro hr
        cases hr
      · intro h
        exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hNot
      · intro hr
        cases hr
      · intro h
        exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hNot
    · cases isUnit <;> simp only [article72, hEq] <;> constructor
      · intro hr
        cases hr
      · intro h
        exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hNot
      · intro hr
        cases hr
      · intro h
        exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hNot
      · intro hr
        cases hr
      · intro h
        exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hNot
theorem article72_trigger_iff (emergency disobey1 disobey2 disobey3 refusal isUnit : FactStatus) :
    (article72.expected emergency disobey1 disobey2 disobey3 refusal isUnit).trigger = .established ↔
      emergency = .established ∧
        (disobey1 = .established ∨ disobey2 = .established ∨ disobey3 = .established) ∧
        refusal = .established ∧ isUnit = .established := by
  simp only [article72, factStatus_and_established_iff,
    factStatus_or_established_iff]
  constructor
  · intro h
    refine ⟨h.1.1.1, ?_, h.1.2, h.2⟩
    rcases h.1.1.2 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro h
    have hActs : (disobey1 = .established ∨ disobey2 = .established) ∨
        disobey3 = .established := by
      rcases h.2.1 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    exact ⟨⟨⟨h.1, hActs⟩, h.2.2.1⟩, h.2.2.2⟩

theorem article72_trigger_negated_iff (emergency disobey1 disobey2 disobey3 refusal isUnit : FactStatus) :
    (article72.expected emergency disobey1 disobey2 disobey3 refusal isUnit).trigger = .negated ↔
      emergency = .negated ∨
        (disobey1 = .negated ∧ disobey2 = .negated ∧ disobey3 = .negated) ∨
        refusal = .negated ∨ isUnit = .negated := by
  show (((emergency.and ((disobey1.or disobey2).or disobey3)).and refusal).and
      isUnit) = .negated ↔ _
  rw [factStatus_and_negated_iff, factStatus_and_negated_iff,
    factStatus_and_negated_iff, factStatus_or_negated_iff,
    factStatus_or_negated_iff]
  constructor
  · intro h
    rcases h with ((hE | ⟨⟨h1, h2⟩, h3⟩) | hR) | hU
    · exact Or.inl hE
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl hR))
    · exact Or.inr (Or.inr (Or.inr hU))
  · intro h
    rcases h with hE | ⟨h1, h2, h3⟩ | hR | hU
    · exact Or.inl (Or.inl (Or.inl hE))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))
    · exact Or.inl (Or.inr hR)
    · exact Or.inr hU

@[legal_model] def article73 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 73 "1"
        "违反本法规定，矿业权人拒绝、阻碍监督检查，或者在接受监督检查时弄虚作假的，由县级以上人民政府自然资源主管部门或者其他有关部门责令改正；拒不改正的，处二万元以上十万元以下罚款。"
     methods := [.literal]
     conclusion := "矿业权人拒绝、阻碍监督检查，或者在接受监督检查时弄虚作假，拒不改正的，处二万元以上十万元以下罚款，并触发责令改正。"
     scopeNote := "只核第73条拒不改正时的罚款区间与责令改正触发；拒绝、阻碍、弄虚作假逐项独立入参，拒不改正未定时区间无结果但责令改正触发成立。"
     externalFacts := ["矿业权人是否拒绝监督检查",
       "矿业权人是否阻碍监督检查",
       "矿业权人是否在接受监督检查时弄虚作假",
       "是否拒不改正"] },
   fun refuseInspect obstruct falsify refusal => ⟨match ((refuseInspect.or obstruct).or falsify).and refusal with | .established => some ⟨2000000, 10000000⟩ | _ => none, (refuseInspect.or obstruct).or falsify⟩⟩
theorem article73_established :
    (article73.expected .established .negated .negated .established).fine = some ⟨2000000, 10000000⟩ ∧
      (article73.expected .negated .negated .established .negated).trigger = .established := by
  decide
theorem article73_gates :
    (article73.expected .established .negated .negated .negated).fine = none ∧
      (article73.expected .established .negated .negated .undetermined).fine = none ∧
      (article73.expected .negated .negated .negated .established).fine = none ∧
      (article73.expected .established .negated .negated .undetermined).trigger = .established ∧
      (article73.expected .negated .undetermined .negated .negated).trigger = .undetermined := by
  decide
theorem article73_fine_characterization (refuseInspect obstruct falsify refusal : FactStatus) (range : FineRange) :
    (article73.expected refuseInspect obstruct falsify refusal).fine = some range ↔
      (refuseInspect = .established ∨ obstruct = .established ∨ falsify = .established) ∧
        refusal = .established ∧ range = ⟨2000000, 10000000⟩ := by
  cases refuseInspect <;> cases obstruct <;> cases falsify <;> cases refusal <;> simp [article73, FactStatus.or, FactStatus.and, eq_comm]
theorem article73_trigger_iff (refuseInspect obstruct falsify refusal : FactStatus) :
    (article73.expected refuseInspect obstruct falsify refusal).trigger = .established ↔
      refuseInspect = .established ∨ obstruct = .established ∨ falsify = .established := by
  cases refuseInspect <;> cases obstruct <;> cases falsify <;> cases refusal <;> simp [article73, FactStatus.or, FactStatus.and]
theorem article73_trigger_negated_iff (refuseInspect obstruct falsify refusal : FactStatus) :
    (article73.expected refuseInspect obstruct falsify refusal).trigger = .negated ↔
      refuseInspect = .negated ∧ obstruct = .negated ∧ falsify = .negated := by
  cases refuseInspect <;> cases obstruct <;> cases falsify <;> cases refusal <;> simp [article73, FactStatus.or, FactStatus.and]

@[legal_model] def article74 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 74 "1"
        "违反本法规定，破坏矿产资源或者污染环境、破坏生态，损害国家利益、社会公共利益的，人民检察院、法律规定的机关和有关组织可以依法向人民法院提起诉讼。"
     methods := [.literal]
     conclusion := "破坏矿产资源或者污染环境、破坏生态，损害国家利益、社会公共利益的，人民检察院、法律规定的机关和有关组织触发可以依法向人民法院提起诉讼。"
     scopeNote := "只核第74条提起诉讼资格触发；破坏矿产资源、污染环境、破坏生态与三类起诉主体逐项独立入参，损害国家利益、社会公共利益为合取要件。"
     externalFacts := ["是否破坏矿产资源",
       "是否污染环境",
       "是否破坏生态",
       "是否损害国家利益、社会公共利益",
       "起诉主体是否为人民检察院",
       "起诉主体是否为法律规定的机关",
       "起诉主体是否为有关组织"] },
   fun destroy pollute ecoDamage harm procuratorate organ organization => ((destroy.or (pollute.or ecoDamage)).and harm).and ((procuratorate.or organ).or organization)⟩
theorem article74_established :
    article74.expected .established .negated .negated .established .established .negated .negated = .established ∧
      article74.expected .negated .negated .established .established .negated .negated .established = .established := by
  decide
theorem article74_gates :
    article74.expected .established .negated .negated .negated .established .negated .negated = .negated ∧
      article74.expected .established .negated .negated .established .negated .negated .negated = .negated ∧
      article74.expected .undetermined .negated .negated .established .established .negated .negated = .undetermined := by
  decide
theorem article74_established_iff
    (destroy pollute ecoDamage harm procuratorate organ organization : FactStatus) :
    article74.expected destroy pollute ecoDamage harm procuratorate organ organization = .established ↔
      (destroy = .established ∨ pollute = .established ∨ ecoDamage = .established) ∧
        harm = .established ∧
        (procuratorate = .established ∨ organ = .established ∨ organization = .established) := by
  simp only [article74, factStatus_and_established_iff,
    factStatus_or_established_iff]
  constructor
  · intro h
    refine ⟨?_, h.1.2, ?_⟩
    · rcases h.1.1 with h | (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases h.2 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · intro h
    have hActs : destroy = .established ∨
        (pollute = .established ∨ ecoDamage = .established) := by
      rcases h.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hPlaintiffs : (procuratorate = .established ∨
        organ = .established) ∨ organization = .established := by
      rcases h.2.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    exact ⟨⟨hActs, h.2.1⟩, hPlaintiffs⟩
theorem article74_negated_iff
    (destroy pollute ecoDamage harm procuratorate organ organization : FactStatus) :
    article74.expected destroy pollute ecoDamage harm procuratorate organ organization = .negated ↔
      (destroy = .negated ∧ pollute = .negated ∧ ecoDamage = .negated) ∨
        harm = .negated ∨
        (procuratorate = .negated ∧ organ = .negated ∧ organization = .negated) := by
  simp only [article74, factStatus_and_negated_iff,
    factStatus_or_negated_iff]
  constructor
  · intro h
    rcases h with (h | h) | h
    · rcases h with ⟨h1, h2, h3⟩
      exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl h)
    · rcases h with ⟨⟨h1, h2⟩, h3⟩
      exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
  · intro h
    rcases h with ⟨h1, h2, h3⟩ | h | ⟨h1, h2, h3⟩
    · exact Or.inl (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨⟨h1, h2⟩, h3⟩

@[legal_model] def article75 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_005", "2025-07-01"⟩ 75 "1"
        "违反本法规定，造成他人人身财产损害或者生态环境损害的，依法承担民事责任；构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法规定，造成他人人身财产损害或者生态环境损害的，触发依法承担民事责任；构成违反治安管理行为的，触发依法给予治安管理处罚；构成犯罪的，触发依法追究刑事责任。"
     scopeNote := "只核第75条民事责任、治安管理处罚与刑事责任三项触发；人身财产损害与生态环境损害逐项独立入参。构成违反治安管理行为、构成犯罪两项触发不以损害为要件，其与前句损害要件的衔接范围待法学复核。"
     externalFacts := ["是否违反本法规定",
       "是否造成他人人身财产损害",
       "是否造成生态环境损害",
       "是否构成违反治安管理行为",
       "是否构成犯罪"] },
   fun violation personalProperty ecoDamage publicSecurity crime => ⟨violation.and (personalProperty.or ecoDamage), publicSecurity, crime⟩⟩
theorem article75_established :
    (article75.expected .established .established .negated .negated .negated).firstTrigger = .established ∧
      (article75.expected .established .negated .established .established .established).secondTrigger = .established ∧
      (article75.expected .established .negated .established .established .established).thirdTrigger = .established ∧
      (article75.expected .established .established .negated .established .negated).firstTrigger = .established ∧
      (article75.expected .established .established .negated .established .negated).secondTrigger = .established ∧
      (article75.expected .established .established .negated .established .negated).thirdTrigger = .negated ∧
      (article75.expected .established .established .negated .negated .established).firstTrigger = .established ∧
      (article75.expected .established .established .negated .negated .established).secondTrigger = .negated ∧
      (article75.expected .established .established .negated .negated .established).thirdTrigger = .established := by
  decide
theorem article75_gates :
    (article75.expected .negated .established .established .negated .negated).firstTrigger = .negated ∧
      (article75.expected .established .undetermined .negated .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article75.expected .established .established .negated .undetermined .negated).firstTrigger = .established ∧
      (article75.expected .established .established .negated .undetermined .negated).secondTrigger = .undetermined ∧
      (article75.expected .established .negated .undetermined .negated .negated).firstTrigger = .undetermined ∧
      (article75.expected .established .established .negated .negated .undetermined).secondTrigger = .negated ∧
      (article75.expected .established .established .negated .negated .undetermined).thirdTrigger = .undetermined := by
  decide
theorem article75_firstTrigger_iff
    (violation personalProperty ecoDamage publicSecurity crime : FactStatus) :
    (article75.expected violation personalProperty ecoDamage publicSecurity crime).firstTrigger = .established ↔
      violation = .established ∧
        (personalProperty = .established ∨ ecoDamage = .established) := by
  cases violation <;> cases personalProperty <;> cases ecoDamage <;>
    cases publicSecurity <;> cases crime <;> simp [article75, FactStatus.or, FactStatus.and]
theorem article75_firstTrigger_negated_iff
    (violation personalProperty ecoDamage publicSecurity crime : FactStatus) :
    (article75.expected violation personalProperty ecoDamage publicSecurity crime).firstTrigger = .negated ↔
      violation = .negated ∨
        (personalProperty = .negated ∧ ecoDamage = .negated) := by
  cases violation <;> cases personalProperty <;> cases ecoDamage <;>
    cases publicSecurity <;> cases crime <;> simp [article75, FactStatus.or, FactStatus.and]
theorem article75_secondTrigger_iff
    (violation personalProperty ecoDamage publicSecurity crime : FactStatus) :
    (article75.expected violation personalProperty ecoDamage publicSecurity crime).secondTrigger = .established ↔
      publicSecurity = .established := by
  cases violation <;> cases personalProperty <;> cases ecoDamage <;>
    cases publicSecurity <;> cases crime <;> simp [article75, FactStatus.or, FactStatus.and]
theorem article75_secondTrigger_negated_iff
    (violation personalProperty ecoDamage publicSecurity crime : FactStatus) :
    (article75.expected violation personalProperty ecoDamage publicSecurity crime).secondTrigger = .negated ↔
      publicSecurity = .negated := by
  cases violation <;> cases personalProperty <;> cases ecoDamage <;>
    cases publicSecurity <;> cases crime <;> simp [article75, FactStatus.or, FactStatus.and]
theorem article75_thirdTrigger_iff
    (violation personalProperty ecoDamage publicSecurity crime : FactStatus) :
    (article75.expected violation personalProperty ecoDamage publicSecurity crime).thirdTrigger = .established ↔
      crime = .established := by
  cases violation <;> cases personalProperty <;> cases ecoDamage <;>
    cases publicSecurity <;> cases crime <;> simp [article75, FactStatus.or, FactStatus.and]
theorem article75_thirdTrigger_negated_iff
    (violation personalProperty ecoDamage publicSecurity crime : FactStatus) :
    (article75.expected violation personalProperty ecoDamage publicSecurity crime).thirdTrigger = .negated ↔
      crime = .negated := by
  cases violation <;> cases personalProperty <;> cases ecoDamage <;>
    cases publicSecurity <;> cases crime <;> simp [article75, FactStatus.or, FactStatus.and]
