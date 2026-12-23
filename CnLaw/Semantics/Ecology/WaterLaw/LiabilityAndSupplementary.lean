import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.TimePeriod

/-!
# 中华人民共和国水法（2016-07-02 修正）——法律责任与附则（第64至66、68至70、72至82条）

法源与版本：采用 2016 年 7 月 2 日修正施行文本（全国法律目录 `cn_07_007`）。
注：第67条已由 `FixedFines.Ecology` / `FixedFines.WaterOutlet` 覆盖，第71条已由 `Water.Facilities` 覆盖，
本模块不重复其模型。本模块覆盖第七、八章其余全部 17 条，并依《AGENTS.md》第一条第3款反隐藏冲突铁律，
对条文中存在的五类实质结构张力与边界分歧作出纯内核形式化证成（候选解释均标记 `.unverified`，交由法学复核）：

1. **第65条第2款 vs 第3款「并处」作用域分歧与轻重倒挂**：第2款（未经同意擅自修建）将「并处一万元以上十万元以下罚款」置于两段「逾期不补办→逾期不拆除→强行拆除」之后，而第3款（虽经同意但未按要求修建）直接触发强制罚款；按第2款链式字面读法，未经同意但按期补办或拆除者免予罚款，反轻于获同意但施工偏差者；
2. **第69条第（一）项与吊销许可证作用域错配**：第（一）项系「未经批准擅自取水」（无证主体），而「情节严重的，吊销其取水许可证」对无证主体缺乏可吊销标的；
3. **第70条按日千分之二无封顶滞纳金 vs 《行政强制法》第45条第2款本金封顶，及部分滞纳时的罚款基数悬崖**：严格证明 `d = 500` 日恰好等于本金（100%）、`d = 501` 日起任何正欠费均必然超过本金；同时证明部分欠缴时以「应缴全额」与「滞纳部分」计罚的分歧；
4. **第72条地方机关管辖不对称、第73条非罪责任空白与第75条对第57(2)/58条私主体未设罚则**：与第64、72、74条显式保留「尚不够刑事处罚」分支对照，证明第73条字面仅列刑责、第72条限定「县级以上地方」而未列国务院水行政主管部门、第75条仅覆跨行政区域公职处分；
5. **第81条第2款援引已废止《水污染防治法》的跨法时效边界**：使用 `CnLaw.Kernel.TimePeriod.Ymd` 精确刻画 2026-08-15《生态环境法典》第1242条废止《水污染防治法》前后的规范适用分歧（对应账本 `a43cb5861e3d`）。

共同口径：所有金额统一以非负整数「分」（`1 元 = 100 分`）精确表示，滞纳金比例采用无误差整数交叉相乘。
-/

namespace CnLaw.Semantics.Ecology.WaterLaw.LiabilityAndSupplementary
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值逻辑析取成立的通用等价式，不承载法条判断"]
private theorem or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立的通用等价式，不承载法条判断"]
private theorem not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第64条：水行政部门及水工程管理单位工作人员职务违法与渎职责任 -/

/-- 第64条明列的六类职务违法或玩忽职守情形。 -/
@[legal_model, legal_non_action] inductive Art64OfficialMisconduct where
  | unlawfulPermitOrConsent
  | deviateAllocationPlan
  | improperWaterFeeCollection
  | failSupervisionDuty
  | failToInvestigateViolation
  | corruptOrNegligentAbuse
  deriving DecidableEq, Repr

@[legal_model] def art64Misconducts : LegalModel (List Art64OfficialMisconduct) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 64) "1"
        "水行政主管部门或者其他有关部门以及水工程管理单位及其工作人员，利用职务上的便利收取他人财物、其他好处或者玩忽职守，对不符合法定条件的单位或者个人核发许可证、签署审查同意意见，不按照水量分配方案分配水量，不按照国家有关规定收取水资源费，不履行监督职责，或者发现违法行为不予查处，造成严重后果，构成犯罪的，对负有责任的主管人员和其他直接责任人员依照刑法的有关规定追究刑事责任；尚不够刑事处罚的，依法给予行政处分。"
     methods := [.literal]
     conclusion := "法定公职或水工程管理单位人员实施受贿/玩忽职守及违规发证、违规分水、违规收费、不履监督、不查违法等行为造成严重后果，按是否构成犯罪分流刑责与行政处分。"
     scopeNote := "刑责与行政处分在「尚不够刑事处罚」处互补衔接。"
     externalFacts := ["主体身份、具体违法渎职行为、造成严重后果、犯罪构成认定。"] },
   [.unlawfulPermitOrConsent, .deviateAllocationPlan, .improperWaterFeeCollection,
    .failSupervisionDuty, .failToInvestigateViolation, .corruptOrNegligentAbuse]⟩

@[legal_model] def art64MisconductTerms : LegalModel.EnumerationMapping art64Misconducts :=
  { entries := [("对不符合法定条件的单位或者个人核发许可证、签署审查同意意见", [.unlawfulPermitOrConsent]),
                ("不按照水量分配方案分配水量", [.deviateAllocationPlan]),
                ("不按照国家有关规定收取水资源费", [.improperWaterFeeCollection]),
                ("不履行监督职责", [.failSupervisionDuty]),
                ("发现违法行为不予查处", [.failToInvestigateViolation]),
                ("利用职务上的便利收取他人财物、其他好处或者玩忽职守", [.corruptOrNegligentAbuse])] }

/-- 依次接收法定主体、违法渎职行为、造成严重后果、是否构成犯罪四项事实状态，
返回 `(刑事责任触发, 尚不够刑事处罚之行政处分触发)`。 -/
@[legal_model] def art64Liability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art64Misconducts.reading.source
     methods := [.literal]
     conclusion := "须具备法定主体、违法渎职行为及严重后果三项前提；构成犯罪追究刑责，尚不够刑事处罚给予行政处分。"
     scopeNote := "仅判定第64条两项责任通道触发条件，不替代具体刑法罪名构成核验；严重后果按条文字面作为共同门槛建模，无严重后果时可否直接依本条或外部规范给予行政处分留待法学复核。"
     externalFacts := ["法定主体身份、实施第64条行为、造成严重后果及是否构成犯罪。"] },
   fun qualifiedSubject misconduct seriousConsequence crimeEstablished =>
     let basis := (qualifiedSubject.and misconduct).and seriousConsequence
     (basis.and crimeEstablished, basis.and crimeEstablished.not)⟩

theorem art64_criminal_vs_disciplinary_iff (s m r c : FactStatus) :
    ((art64Liability.expected s m r c).1 = .established ↔
      s = .established ∧ m = .established ∧ r = .established ∧ c = .established) ∧
    ((art64Liability.expected s m r c).2 = .established ↔
      s = .established ∧ m = .established ∧ r = .established ∧ c = .negated) ∧
    (art64Liability.expected .established .established .negated .established = (.negated, .negated) ∧
     art64Liability.expected .established .established .established .undetermined =
       (.undetermined, .undetermined)) := by
  refine ⟨?_, ?_, by decide⟩ <;>
    simp [art64Liability, FactStatus.and_eq_established_iff, not_est, and_assoc]

/-! ## 第65条：河道违建与擅自修建水工程三款责任及第2款/第3款轻重倒挂证明 -/

@[legal_model] structure Art65Facts where
  /-- 县级以上水行政主管部门或流域管理机构依职权执法。 -/
  competentOrgan : FactStatus
  /-- 第1款：河道管理范围内妨碍行洪建设或危及河势堤防安全活动。 -/
  p1FloodwayViolation : FactStatus
  /-- 第1款：逾期不拆除、不恢复原状。 -/
  p1OverdueDemolition : FactStatus
  /-- 第2款：未经同意擅自修建水工程或涉河建构筑物/管线，且防洪法未作规定。 -/
  p2UnconsentedWorksNoFloodRule : FactStatus
  /-- 第2款第一阶段：逾期不补办或者补办未被批准。 -/
  p2OverdueOrDeniedRemedial : FactStatus
  /-- 第2款第二阶段：责令限期拆除后逾期不拆除。 -/
  p2OverdueDemolition : FactStatus
  /-- 第3款：虽经同意，但未按照要求修建第2款所列工程设施。 -/
  p3ConsentedButDeviated : FactStatus
  /-- 拟处罚款金额（单位：分；1万元=1000000分，10万元=10000000分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

/-- `chainedFineAfterOverdue = true` 按第1/2款「；逾期不拆除的，强行拆除……并处一万元以上十万元以下的罚款」
句法链式位置，仅在逾期强制拆除阶段触发罚款；`false` 按独立并处口径，违法即触发罚款。
返回 `(第1款罚款合法, 第2款罚款合法, 第3款罚款合法)`。 -/
@[legal_model] def art65FineAssessment :
    LegalModel (Bool → Art65Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 65) "2"
        "未经水行政主管部门或者流域管理机构同意，擅自修建水工程，或者建设桥梁、码头和其他拦河、跨河、临河建筑物、构筑物，铺设跨河管道、电缆，且防洪法未作规定的，由县级以上人民政府水行政主管部门或者流域管理机构依据职权，责令停止违法行为，限期补办有关手续；逾期不补办或者补办未被批准的，责令限期拆除违法建筑物、构筑物；逾期不拆除的，强行拆除，所需费用由违法单位或者个人负担，并处一万元以上十万元以下的罚款。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 65) "1"
                       "在河道管理范围内建设妨碍行洪的建筑物、构筑物，或者从事影响河势稳定、危害河岸堤防安全和其他妨碍河道行洪的活动的，由县级以上人民政府水行政主管部门或者流域管理机构依据职权，责令停止违法行为，限期拆除违法建筑物、构筑物，恢复原状；逾期不拆除、不恢复原状的，强行拆除，所需费用由违法单位或者个人负担，并处一万元以上十万元以下的罚款。",
                     .relatedProvision, "第65条第1款河道妨碍行洪违建及逾期强拆并处罚款。"⟩,
                    ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 65) "3"
                       "虽经水行政主管部门或者流域管理机构同意，但未按照要求修建前款所列工程设施的，由县级以上人民政府水行政主管部门或者流域管理机构依据职权，责令限期改正，按照情节轻重，处一万元以上十万元以下的罚款。",
                     .relatedProvision, "第65条第3款虽经同意但未按要求修建直接责令限期改正并处1万至10万元罚款。"⟩]
     conclusion := "三款罚款幅度均为 1 万至 10 万元（含两端）；第3款无逾期前置条件，第1款与第2款因分号后「并处」作用域存在链式逾期触发与即时并处两种解释分支。"
     scopeNote := "仅检验法定处罚触发与金额区间（单位分），不判断防洪法是否存在优先规定。"
     assumptions := ["1 万元 = 1000000 分，10 万元 = 10000000 分。"]
     externalFacts := ["主管机关职权、各款违法事实、限期补办/拆除逾期事实与拟罚金额。"] },
   fun chainedFine f =>
     let inRange := FactStatus.ofBool (decide (1000000 ≤ f.fineFen ∧ f.fineFen ≤ 10000000))
     let p1Trig := if chainedFine then
       (f.competentOrgan.and f.p1FloodwayViolation).and f.p1OverdueDemolition
     else f.competentOrgan.and f.p1FloodwayViolation
     let p2Trig := if chainedFine then
       FactStatus.all [f.competentOrgan, f.p2UnconsentedWorksNoFloodRule,
         f.p2OverdueOrDeniedRemedial, f.p2OverdueDemolition]
     else f.competentOrgan.and f.p2UnconsentedWorksNoFloodRule
     let p3Trig := f.competentOrgan.and f.p3ConsentedButDeviated
     (p1Trig.and inRange, p2Trig.and inRange, p3Trig.and inRange)⟩

@[legal_model] def art65P2FineCandidate :
    LegalModel (Bool → Interpretation.Candidate Art65Facts) :=
  ⟨{ source := art65FineAssessment.reading.source
     supporting := art65FineAssessment.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "对照第65条第2款「并处一万元以上十万元以下罚款」仅附随于逾期强拆（链式字面读法）与违法即得罚款（即时并处读法）两项候选解释。"
     scopeNote := "均标记 unverified，交由法学复核。" },
   fun chained => {
     id := if chained then "water-art65p2-chained-after-overdue" else "water-art65p2-immediate-fine"
     provisionId := "cn_07_007#art65.2"
     methods := if chained then [.literal] else [.systematic]
     basis := { kind := .statutoryText
                sourceTitle := "《中华人民共和国水法》第65条第2款、第3款（2016-07-02修正文本）"
                scopeNote := "分号后「并处」对前段限期补办/拆除程序的依附范围" }
     status := .unverified
     applies := fun f => f.competentOrgan = .established ∧ f.p2UnconsentedWorksNoFloodRule = .established ∧
       1000000 ≤ f.fineFen ∧ f.fineFen ≤ 10000000
     holds := fun f => (art65FineAssessment.expected chained f).2.1 = .established }⟩

/-- 核验第65条第2款 vs 第3款轻重倒挂：
在链式字面读法下，行为人未经同意擅自修建（第2款）但按期补办或按期拆除时，对任意金额均不触发罚款；
而行为人已获同意但未按要求修建（第3款）时，无论是否按期改正，1万元（1000000分）以上10万元以下罚款均直接触发。 -/
theorem art65_p2_vs_p3_penalty_inversion_under_chained_reading (n : Nat)
    (hn : 1000000 ≤ n ∧ n ≤ 10000000) :
    let unconsentedTimely : Art65Facts :=
      ⟨.established, .negated, .negated, .established, .negated, .negated, .negated, n⟩
    let consentedDeviated : Art65Facts :=
      ⟨.established, .negated, .negated, .negated, .negated, .negated, .established, n⟩
    (art65FineAssessment.expected true unconsentedTimely).2.1 = .negated ∧
    (art65FineAssessment.expected true consentedDeviated).2.2 = .established := by
  simp [art65FineAssessment, hn, FactStatus.all, FactStatus.and, FactStatus.ofBool]

/-- 第65条第2款两项候选解释在按期补办/未逾期强拆情形下产生确定分歧。 -/
theorem art65_p2_candidates_disagree :
    (art65P2FineCandidate.expected true).isCurrent = false ∧
    (art65P2FineCandidate.expected false).isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun f : Art65Facts => f.competentOrgan = .established ∧
        f.p2UnconsentedWorksNoFloodRule = .established ∧
        1000000 ≤ f.fineFen ∧ f.fineFen ≤ 10000000)
      (art65P2FineCandidate.expected true).holds
      (art65P2FineCandidate.expected false).holds := by
  let f : Art65Facts :=
    ⟨.established, .negated, .negated, .established, .negated, .negated, .negated, 5000000⟩
  refine ⟨rfl, rfl, ⟨f, ⟨rfl, rfl, by decide, by decide⟩, Or.inr ⟨?_, ?_⟩⟩⟩
  · simp [art65P2FineCandidate, art65FineAssessment, f, FactStatus.and, FactStatus.ofBool]
  · simp [art65P2FineCandidate, art65FineAssessment, f, FactStatus.all, FactStatus.and, FactStatus.ofBool]

/-- 第65条三款全称等式与全区间内外边界定理（含第1款触发、上下限精确±1分边界及补办未准但按期拆除对照）：
独立锁定第1、2、3款在两种读法及任意金额下的完整三态输出，排除放宽上限1分或将第1款恒置否等退化实现。 -/
theorem art65_fine_assessment_eq (chainedFine : Bool) (f : Art65Facts) :
    let inRange := FactStatus.ofBool (decide (1000000 ≤ f.fineFen ∧ f.fineFen ≤ 10000000))
    let p1Trig := if chainedFine then
      (f.competentOrgan.and f.p1FloodwayViolation).and f.p1OverdueDemolition
    else f.competentOrgan.and f.p1FloodwayViolation
    let p2Trig := if chainedFine then
      FactStatus.all [f.competentOrgan, f.p2UnconsentedWorksNoFloodRule,
        f.p2OverdueOrDeniedRemedial, f.p2OverdueDemolition]
    else f.competentOrgan.and f.p2UnconsentedWorksNoFloodRule
    let p3Trig := f.competentOrgan.and f.p3ConsentedButDeviated
    art65FineAssessment.expected chainedFine f =
      (p1Trig.and inRange, p2Trig.and inRange, p3Trig.and inRange) ∧
    ((art65FineAssessment.expected true
        ⟨.established, .established, .established, .negated, .negated, .negated, .negated, 1000000⟩).1 =
        .established ∧
     (art65FineAssessment.expected true
        ⟨.established, .negated, .negated, .negated, .negated, .negated, .established, 999999⟩).2.2 =
        .negated ∧
     (art65FineAssessment.expected true
        ⟨.established, .negated, .negated, .negated, .negated, .negated, .established, 10000000⟩).2.2 =
        .established ∧
     (art65FineAssessment.expected true
        ⟨.established, .negated, .negated, .negated, .negated, .negated, .established, 10000001⟩).2.2 =
        .negated ∧
     (art65FineAssessment.expected true
        ⟨.established, .negated, .negated, .established, .established, .negated, .negated, 1000000⟩).2.1 =
        .negated ∧
     (art65FineAssessment.expected false
        ⟨.established, .negated, .negated, .established, .established, .negated, .negated, 1000000⟩).2.1 =
        .established) := by
  exact ⟨rfl, by decide⟩

/-! ## 第66、68条：行洪障碍/围湖围河罚款与淘汰高耗水设备罚款 -/

/-- 第66条两项违法情形枚举。 -/
@[legal_model, legal_non_action] inductive Art66Offense where
  | floodwayObstacleOrPlanting
  | lakeOrUnapprovedRiverReclamation
  deriving DecidableEq, Repr

@[legal_model] def art66Offenses : LegalModel (List Art66Offense) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 66) "1"
        "有下列行为之一，且防洪法未作规定的，由县级以上人民政府水行政主管部门或者流域管理机构依据职权，责令停止违法行为，限期清除障碍或者采取其他补救措施，处一万元以上五万元以下的罚款："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 66) "1.1"
          "（一）在江河、湖泊、水库、运河、渠道内弃置、堆放阻碍行洪的物体和种植阻碍行洪的林木及高秆作物的；",
        .relatedProvision, "第66条第（一）项。"⟩,
       ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 66) "1.2"
          "（二）围湖造地或者未经批准围垦河道的。",
        .relatedProvision, "第66条第（二）项。"⟩]
     conclusion := "两项行为择一且防洪法未作规定的，责令停止、限期清除障碍或采取补救措施，并处1万至5万元罚款（含两端）。"
     scopeNote := "防洪法已作规定时须排除本条适用。"
     externalFacts := ["机关职权、两项行为事实、防洪法是否已有规定及拟罚金额。"] },
   [.floodwayObstacleOrPlanting, .lakeOrUnapprovedRiverReclamation]⟩

@[legal_model] def art66OffenseTerms : LegalModel.EnumerationMapping art66Offenses :=
  { entries := [("弃置、堆放阻碍行洪的物体", [.floodwayObstacleOrPlanting]),
                ("围湖造地或者未经批准围垦河道", [.lakeOrUnapprovedRiverReclamation])] }

@[legal_model] def art66Sanction :
    LegalModel (FactStatus → FactStatus → (Art66Offense → FactStatus) → Nat → FactStatus × FactStatus) :=
  ⟨{ source := art66Offenses.reading.source
     supporting := art66Offenses.reading.supporting
     methods := [.literal]
     conclusion := "返回 `(责令停止与限期清除/补救触发, 1万至5万元罚款合法)`；两端（1000000分与5000000分）均包含。"
     scopeNote := "金额单位为分。"
     externalFacts := ["机关职权、防洪法是否已有规定、各违法项事实与拟罚金额。"] },
   fun organ floodLawCovers offense fineFen =>
     let anyOff := (offense .floodwayObstacleOrPlanting).or (offense .lakeOrUnapprovedRiverReclamation)
     let trigger := (organ.and floodLawCovers.not).and anyOff
     let inRange := FactStatus.ofBool (decide (1000000 ≤ fineFen ∧ fineFen ≤ 5000000))
     (trigger, trigger.and inRange)⟩

theorem art66_fine_boundaries :
    let off : Art66Offense → FactStatus := fun _ => .established
    (art66Sanction.expected .established .negated off 999999).2 = .negated ∧
    (art66Sanction.expected .established .negated off 1000000).2 = .established ∧
    (art66Sanction.expected .established .negated off 5000000).2 = .established ∧
    (art66Sanction.expected .established .negated off 5000001).2 = .negated ∧
    (art66Sanction.expected .established .established off 2000000).2 = .negated := by
  decide

/-- 第66条双分量全称等式：对任意职权、防洪法覆盖、两项违法行为与罚款金额锁定责令停止/清除与1万至5万元罚款区间。 -/
theorem art66_sanction_eq (organ floodLawCovers : FactStatus)
    (offense : Art66Offense → FactStatus) (fineFen : Nat) :
    let anyOff := (offense .floodwayObstacleOrPlanting).or (offense .lakeOrUnapprovedRiverReclamation)
    let trigger := (organ.and floodLawCovers.not).and anyOff
    (art66Sanction.expected organ floodLawCovers offense fineFen).1 = trigger ∧
    (art66Sanction.expected organ floodLawCovers offense fineFen).2 =
      trigger.and (FactStatus.ofBool (decide (1000000 ≤ fineFen ∧ fineFen ≤ 5000000))) :=
  ⟨rfl, rfl⟩

@[legal_model] def art68EliminatedEquipmentSanction :
    LegalModel (FactStatus → FactStatus → Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 68) "1"
        "生产、销售或者在生产经营中使用国家明令淘汰的落后的、耗水量高的工艺、设备和产品的，由县级以上地方人民政府经济综合主管部门责令停止生产、销售或者使用，处二万元以上十万元以下的罚款。"
     methods := [.literal]
     conclusion := "生产、销售或在生产经营中使用国家明令淘汰高耗水工艺设备产品的，由县级以上地方经济综合主管部门责令停止并处2万至10万元罚款（含两端）。"
     scopeNote := "金额单位为分；2万元=2000000分，10万元=10000000分。"
     externalFacts := ["县级以上地方经济综合主管部门职权、生产销售或生产经营性使用淘汰名录对象事实及拟罚金额。"] },
   fun localEconDept prohibitedAct fineFen =>
     let trigger := localEconDept.and prohibitedAct
     let inRange := FactStatus.ofBool (decide (2000000 ≤ fineFen ∧ fineFen ≤ 10000000))
     (trigger, trigger.and inRange)⟩

theorem art68_fine_iff (d a : FactStatus) (n : Nat) :
    (art68EliminatedEquipmentSanction.expected d a n).2 = .established ↔
      d = .established ∧ a = .established ∧ 2000000 ≤ n ∧ n ≤ 10000000 := by
  by_cases h : 2000000 ≤ n ∧ n ≤ 10000000
  · simp [art68EliminatedEquipmentSanction, h, FactStatus.ofBool, FactStatus.and_eq_established_iff]
  · simp only [art68EliminatedEquipmentSanction, FactStatus.and_eq_established_iff]
    constructor
    · intro ⟨⟨_, _⟩, hEq⟩
      cases hb : decide (2000000 ≤ n ∧ n ≤ 10000000)
      · rw [hb] at hEq; cases hEq
      · exact False.elim (h (of_decide_eq_true hb))
    · intro ⟨_, _, h1, h2⟩
      exact False.elim (h ⟨h1, h2⟩)

/-- 第68条双分量全称等式：锁定责令停止与2万至10万元罚款区间的全部三态输出。 -/
theorem art68_eliminated_equipment_sanction_eq (d a : FactStatus) (n : Nat) :
    (art68EliminatedEquipmentSanction.expected d a n).1 = d.and a ∧
    (art68EliminatedEquipmentSanction.expected d a n).2 =
      (d.and a).and (FactStatus.ofBool (decide (2000000 ≤ n ∧ n ≤ 10000000))) :=
  ⟨rfl, rfl⟩

/-! ## 第69条：违法取水罚款及第（一）项无证主体吊销许可证作用域错配 -/

/-- 第69条明列的两项违法取水情形。 -/
@[legal_model, legal_non_action] inductive Art69Offense where
  | unapprovedWithdrawal
  | nonCompliantPermitWithdrawal
  deriving DecidableEq, Repr

@[legal_model] def art69Offenses : LegalModel (List Art69Offense) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 69) "1"
        "有下列行为之一的，由县级以上人民政府水行政主管部门或者流域管理机构依据职权，责令停止违法行为，限期采取补救措施，处二万元以上十万元以下的罚款；情节严重的，吊销其取水许可证："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 69) "1.1"
          "（一）未经批准擅自取水的；", .relatedProvision, "第69条第（一）项。"⟩,
       ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 69) "1.2"
          "（二）未依照批准的取水许可规定条件取水的。", .relatedProvision, "第69条第（二）项。"⟩]
     conclusion := "未经批准擅自取水或未按许可条件取水的，责令停止、限期补救并处2万至10万元罚款；情节严重的吊销其取水许可证。"
     scopeNote := "第（一）项主体本身无取水许可证，情节严重时「吊销其取水许可证」缺乏针对该项取水行为之可吊销标的。"
     externalFacts := ["机关职权、两项行为事实、情节严重认定、是否实际持有取水许可证及拟罚金额。"] },
   [.unapprovedWithdrawal, .nonCompliantPermitWithdrawal]⟩

@[legal_model] def art69OffenseTerms : LegalModel.EnumerationMapping art69Offenses :=
  { entries := [("未经批准擅自取水的", [.unapprovedWithdrawal]),
                ("未依照批准的取水许可规定条件取水的", [.nonCompliantPermitWithdrawal])] }

@[legal_model] structure Art69Facts where
  competentOrgan : FactStatus
  unapprovedWithdrawal : FactStatus
  nonCompliantWithdrawal : FactStatus
  seriousCircumstances : FactStatus
  holdsExistingPermit : FactStatus
  fineFen : Nat
  deriving DecidableEq, Repr

/-- 返回 `(2万至10万元罚款合法, 情节严重吊销取水许可证可执行)`。 -/
@[legal_model] def art69WithdrawalSanction :
    LegalModel (Art69Facts → FactStatus × FactStatus) :=
  ⟨{ source := art69Offenses.reading.source
     supporting := art69Offenses.reading.supporting
     methods := [.literal]
     conclusion := "两项违法取水均触发2万至10万元罚款；吊销取水许可证除须具备违法与情节严重外，现实执行以相对人持有取水许可证为前提。"
     scopeNote := "区分条文字面加重档次触发与无证主体无可吊销标的之现实执行落空；「未经批准擅自取水」本身并不在逻辑上推出主体未持有任何其他取水许可证，故持证状态作为独立输入核验。"
     externalFacts := ["机关职权、两项违法取水事实、情节严重认定、持证状态及拟罚金额。"] },
   fun f =>
     let trig := f.competentOrgan.and (f.unapprovedWithdrawal.or f.nonCompliantWithdrawal)
     let inRange := FactStatus.ofBool (decide (2000000 ≤ f.fineFen ∧ f.fineFen ≤ 10000000))
     let revokeExecutable := (trig.and f.seriousCircumstances).and f.holdsExistingPermit
     (trig.and inRange, revokeExecutable)⟩

/-- 第69条第（一）项作用域错配证明：无证擅自取水即便达到「情节严重」，因不持有取水许可证，
吊销取水许可证之加重罚则无可执行标的；而持证违规取水（第（二）项）情节严重时可实际吊销。 -/
theorem art69_unapproved_serious_revocation_mismatch :
    art69WithdrawalSanction.expected ⟨.established, .established, .negated, .established, .negated, 10000000⟩ =
      (.established, .negated) ∧
    art69WithdrawalSanction.expected ⟨.established, .negated, .established, .established, .established, 10000000⟩ =
      (.established, .established) := by
  decide

/-- 第69条双分量全称等式：对任意六字段事实锁定2万至10万元罚款合法性与情节严重吊销取水许可证可执行性。 -/
theorem art69_withdrawal_sanction_eq (f : Art69Facts) :
    let trig := f.competentOrgan.and (f.unapprovedWithdrawal.or f.nonCompliantWithdrawal)
    (art69WithdrawalSanction.expected f).1 =
      trig.and (FactStatus.ofBool (decide (2000000 ≤ f.fineFen ∧ f.fineFen ≤ 10000000))) ∧
    (art69WithdrawalSanction.expected f).2 =
      (trig.and f.seriousCircumstances).and f.holdsExistingPermit :=
  ⟨rfl, rfl⟩

/-! ## 第70条：水资源费按日千分之二滞纳金封顶冲突（d=500 vs 501）与部分滞纳计罚分歧 -/

@[legal_model] structure Art70FeeDefaultFacts where
  competentOrgan : FactStatus
  refusedDelayedOrArrears : FactStatus
  overdueAfterOrder : FactStatus
  /-- 应缴或者补缴水资源费总额（单位：分）。 -/
  payableOrBackpayFen : Nat
  /-- 实际滞纳未缴部分（单位：分，通常 ≤ payableOrBackpayFen）。 -/
  overduePartFen : Nat
  /-- 滞纳天数（按日计算）。 -/
  overdueDays : Nat
  /-- 拟处滞纳金（单位：分）。 -/
  proposedLateFeeFen : Nat
  /-- 拟处罚款（单位：分）。 -/
  proposedFineFen : Nat
  deriving DecidableEq, Repr

/-- `applyCompulsionCap = false` 按第70条字面无封顶按日千分之二计算（精确整数交叉相乘 `1000 * fee = 2 * overdue * days`）；
`applyCompulsionCap = true` 纳入《行政强制法》第45条第2款「滞纳金数额不得超出金钱给付义务数额」上限（`fee ≤ overdue`）。
`fineOnOverdueOnly = false` 按第70条字面以「应缴或者补缴水资源费」1倍至5倍计罚；
`fineOnOverdueOnly = true` 按比例限缩口径仅以「滞纳部分」1倍至5倍计罚。
返回 `(滞纳金精确相符且不越限, 1倍至5倍罚款合法)`。 -/
@[legal_model] def art70FeeDefaultSanction :
    LegalModel (Bool → Bool → Art70FeeDefaultFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 70) "1"
        "拒不缴纳、拖延缴纳或者拖欠水资源费的，由县级以上人民政府水行政主管部门或者流域管理机构依据职权，责令限期缴纳；逾期不缴纳的，从滞纳之日起按日加收滞纳部分千分之二的滞纳金，并处应缴或者补缴水资源费一倍以上五倍以下的罚款。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 45) "2"
                       "加处罚款或者滞纳金的数额不得超出金钱给付义务的数额。",
                     .companionNorm, "《中华人民共和国行政强制法》第45条第2款确立滞纳金不得超过本金上限。"⟩]
     conclusion := "逾期不缴水资源费时，按日加收滞纳部分千分之二滞纳金并处应缴/补缴水资源费1倍至5倍罚款；第70条字面未设滞纳金上限（第501日起超本金），与行政强制法第45条第2款封顶规则存在明确交叉；同时部分滞纳时全额计罚与按滞纳部分计罚存在口径分歧。"
     scopeNote := "所有金额以非负整数分计，滞纳金以无误差整数交叉相乘表达（如 m=1 分、d=501 日字面值 1.002 分无整分解，不引入舍入）。另须注意：《行政强制法》第45条第1款以行政决定及逾期不履行为前提，第2款上限对应金钱给付义务，而本条以滞纳部分为滞纳金基数，下述算术比较建立在假定二者基数相等前提下，不据此断言现实存在违法收费；且水资源费改税试点已自2024年12月1日起全面实施，旧水资源费与水资源税须分开适用。"
     externalFacts := ["机关职权、拖欠及责令限期后逾期事实、应缴总额、滞纳部分、滞纳天数及拟收金额。"] },
   fun applyCompulsionCap fineOnOverdueOnly f =>
     let trig := FactStatus.all [f.competentOrgan, f.refusedDelayedOrArrears, f.overdueAfterOrder]
     let rawLateFeeNumerator := 2 * f.overduePartFen * f.overdueDays
     let capNumerator := 1000 * f.overduePartFen
     let lateFeeOk := if applyCompulsionCap then
       FactStatus.ofBool (decide (1000 * f.proposedLateFeeFen =
         Nat.min rawLateFeeNumerator capNumerator))
     else
       FactStatus.ofBool (decide (1000 * f.proposedLateFeeFen = rawLateFeeNumerator))
     let fineBase := if fineOnOverdueOnly then f.overduePartFen else f.payableOrBackpayFen
     let fineOk := FactStatus.ofBool (decide (fineBase ≤ f.proposedFineFen ∧
       f.proposedFineFen ≤ 5 * fineBase))
     (trig.and lateFeeOk, trig.and fineOk)⟩

@[legal_model] def art70LateFeeCandidate :
    LegalModel (Bool → Interpretation.Candidate Art70FeeDefaultFacts) :=
  ⟨{ source := art70FeeDefaultSanction.reading.source
     supporting := art70FeeDefaultSanction.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "对照第70条按日千分之二无封顶滞纳金（字面）与并入《行政强制法》第45条第2款本金封顶两项候选解释。"
     scopeNote := "均标记 unverified，交由法学复核；以行政强制法第45条第1款程序前提具备且金钱给付义务基数与滞纳部分相等为外部假设，且须区分2024年12月1日全面费改税后的水资源税规则。" },
   fun applyCompulsionCap => {
     id := if applyCompulsionCap then "water-art70-late-fee-capped-by-acl45"
           else "water-art70-late-fee-uncapped-literal"
     provisionId := "cn_07_007#art70.late_fee"
     methods := if applyCompulsionCap then [.systematic] else [.literal]
     basis := {
       kind := .statutoryText
       sourceTitle := if applyCompulsionCap then "《行政强制法》第45条第2款与《水法》第70条体系并读"
                      else "《中华人民共和国水法》第70条字面按日千分之二无封顶读法（2016-07-02修正文本）"
       scopeNote := "滞纳天数达501日及以上且滞纳额为正时的本金封顶分歧"
     }
     status := .unverified
     applies := fun f =>
       f.competentOrgan = .established ∧ f.refusedDelayedOrArrears = .established ∧
       f.overdueAfterOrder = .established ∧ 0 < f.overduePartFen
     holds := fun f => (art70FeeDefaultSanction.expected applyCompulsionCap false f).1 = .established }⟩

@[legal_model] def art70FineBaseCandidate :
    LegalModel (Bool → Interpretation.Candidate Art70FeeDefaultFacts) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 70) "1"
        "并处应缴或者补缴水资源费一倍以上五倍以下的罚款。"
     methods := [.literal, .systematic]
     conclusion := "对照第70条罚款按「应缴或者补缴水资源费」全额1至5倍（字面）与仅按「滞纳部分」1至5倍（比例限缩）两项候选解释。"
     scopeNote := "均标记 unverified，交由法学复核；具体债务基数与部分补缴情形之适用口径待法学复核。" },
   fun fineOnOverdueOnly => {
     id := if fineOnOverdueOnly then "water-art70-fine-on-overdue-part"
           else "water-art70-fine-on-full-payable"
     provisionId := "cn_07_007#art70.fine_base"
     methods := if fineOnOverdueOnly then [.systematic] else [.literal]
     basis := {
       kind := if fineOnOverdueOnly then .doctrinalOpinion else .statutoryText
       sourceTitle := if fineOnOverdueOnly then "部分滞纳时按未缴滞纳部分计罚之比例限缩读法"
                      else "《中华人民共和国水法》第70条「应缴或者补缴水资源费一倍以上五倍以下」字面读法"
       scopeNote := "部分滞纳（0 < m ≤ T）时的罚款基数分歧"
     }
     status := .unverified
     applies := fun f =>
       f.competentOrgan = .established ∧ f.refusedDelayedOrArrears = .established ∧
       f.overdueAfterOrder = .established ∧ 0 < f.overduePartFen ∧
       f.overduePartFen ≤ f.payableOrBackpayFen
     holds := fun f => (art70FeeDefaultSanction.expected true fineOnOverdueOnly f).2 = .established }⟩

/-- 第70条双分量全称等式：对任意封顶开关、罚款基数开关及全部金额/天数输入锁定滞纳金与罚款两项三态结果。 -/
theorem art70_fee_default_sanction_eq (applyCompulsionCap fineOnOverdueOnly : Bool)
    (f : Art70FeeDefaultFacts) :
    let trig := FactStatus.all [f.competentOrgan, f.refusedDelayedOrArrears, f.overdueAfterOrder]
    let rawLateFeeNumerator := 2 * f.overduePartFen * f.overdueDays
    let capNumerator := 1000 * f.overduePartFen
    let lateFeeOk := if applyCompulsionCap then
      FactStatus.ofBool (decide (1000 * f.proposedLateFeeFen =
        Nat.min rawLateFeeNumerator capNumerator))
    else
      FactStatus.ofBool (decide (1000 * f.proposedLateFeeFen = rawLateFeeNumerator))
    let fineBase := if fineOnOverdueOnly then f.overduePartFen else f.payableOrBackpayFen
    let fineOk := FactStatus.ofBool (decide (fineBase ≤ f.proposedFineFen ∧
      f.proposedFineFen ≤ 5 * fineBase))
    art70FeeDefaultSanction.expected applyCompulsionCap fineOnOverdueOnly f =
      (trig.and lateFeeOk, trig.and fineOk) := rfl

/-- 第70条任意正欠费 `m > 0` 与任意滞纳天数 `d` 的分子交叉相乘临界定理：
1. `2 * m * d ≤ 1000 * m ↔ d ≤ 500`、`2 * m * d = 1000 * m ↔ d = 500`、`1000 * m < 2 * m * d ↔ 501 ≤ d`；
2. 封顶分子 `Nat.min (2 * m * d) (1000 * m)` 在 `d ≤ 500` 时等于 `2 * m * d`，在 `d ≥ 501` 时等于 `1000 * m`；
3. 对任意 `m > 0`、`d ≥ 501` 及精确整分字面滞纳金 `1000 * p = 2 * m * d`（如 `m = 500, d = 502, p = 502`），
   字面校验成立而封顶校验否定，且 `m < p`；同时 `m = 1, d = 501` 无整分解（不引入舍入）。 -/
theorem art70_general_late_fee_crossing (m d : Nat) (hm : 0 < m) :
    (2 * m * d ≤ 1000 * m ↔ d ≤ 500) ∧
    (2 * m * d = 1000 * m ↔ d = 500) ∧
    (1000 * m < 2 * m * d ↔ 501 ≤ d) ∧
    (Nat.min (2 * m * d) (1000 * m) = if d ≤ 500 then 2 * m * d else 1000 * m) ∧
    (∀ p : Nat, 501 ≤ d → 1000 * p = 2 * m * d →
      let f : Art70FeeDefaultFacts :=
        ⟨.established, .established, .established, m, m, d, p, m⟩
      (art70FeeDefaultSanction.expected false false f).1 = .established ∧
      (art70FeeDefaultSanction.expected true false f).1 = .negated ∧
      m < p) ∧
    ((art70FeeDefaultSanction.expected false false
        ⟨.established, .established, .established, 500, 500, 502, 502, 500⟩).1 = .established ∧
     (art70FeeDefaultSanction.expected true false
        ⟨.established, .established, .established, 500, 500, 502, 502, 500⟩).1 = .negated ∧
     (art70FeeDefaultSanction.expected true false
        ⟨.established, .established, .established, 500, 500, 502, 500, 500⟩).1 = .established ∧
     (¬ ∃ p : Nat, 1000 * p = 2 * 1 * 501)) := by
  have hmul_le : 2 * m * d ≤ 1000 * m ↔ d ≤ 500 := by
    have h1 : 2 * m * d = (2 * d) * m := by
      rw [Nat.mul_assoc, Nat.mul_comm m d, ← Nat.mul_assoc]
    rw [h1]
    constructor
    · intro h
      have : 2 * d ≤ 1000 := Nat.le_of_mul_le_mul_right h hm
      omega
    · intro h
      exact Nat.mul_le_mul_right m (by omega)
  have hmul_eq : 2 * m * d = 1000 * m ↔ d = 500 := by
    have h1 : 2 * m * d = (2 * d) * m := by
      rw [Nat.mul_assoc, Nat.mul_comm m d, ← Nat.mul_assoc]
    rw [h1]
    constructor
    · intro h
      have : 2 * d = 1000 := Nat.eq_of_mul_eq_mul_right hm h
      omega
    · intro h
      subst h; rfl
  have hmul_lt : 1000 * m < 2 * m * d ↔ 501 ≤ d := by
    constructor
    · intro h
      have hnot : ¬ (2 * m * d ≤ 1000 * m) := by omega
      have hnotd : ¬ (d ≤ 500) := fun hd => hnot (hmul_le.mpr hd)
      omega
    · intro h
      have hnotd : ¬ (d ≤ 500) := by omega
      have hnot : ¬ (2 * m * d ≤ 1000 * m) := fun hle => hnotd (hmul_le.mp hle)
      omega
  refine ⟨hmul_le, hmul_eq, hmul_lt, ?_, ?_, ?_⟩
  · by_cases hd : d ≤ 500
    · simp only [hd, ↓reduceIte]
      exact Nat.min_eq_left (hmul_le.mpr hd)
    · simp only [hd, ↓reduceIte]
      have hgt : 1000 * m < 2 * m * d := hmul_lt.mpr (by omega)
      exact Nat.min_eq_right (Nat.le_of_lt hgt)
  · intro p hd hexact
    have hgt : 1000 * m < 2 * m * d := hmul_lt.mpr hd
    have hmin : Nat.min (2 * m * d) (1000 * m) = 1000 * m := Nat.min_eq_right (Nat.le_of_lt hgt)
    have hneq : ¬ (1000 * p = 1000 * m) := by omega
    have hltp : m < p := by omega
    refine ⟨?_, ?_, hltp⟩
    · simp [art70FeeDefaultSanction, hexact, FactStatus.all, FactStatus.and, FactStatus.ofBool]
    · simp [art70FeeDefaultSanction, hmin, hneq, FactStatus.all, FactStatus.and, FactStatus.ofBool]
  · refine ⟨by decide, by decide, by decide, ?_⟩
    intro ⟨p, hp⟩
    omega

/-- 第70条一般部分滞纳罚款区间相交与分离充要定理及双候选分歧：
对任意 `0 < m ≤ T`，按滞纳部分 `[m, 5m]` 与按应缴全额 `[T, 5T]` 两罚款区间不相交当且仅当 `T > 5m`；
当 `T = 5m` 时两区间恰于端点 `5m = T` 相接（共端点）；并证成滞纳金与罚款基数两组候选均存在同事实分歧。 -/
theorem art70_fine_base_interval_and_candidates_spec (T m : Nat) (hm : 0 < m) (hle : m ≤ T) :
    ((∀ p : Nat, ¬ ((m ≤ p ∧ p ≤ 5 * m) ∧ (T ≤ p ∧ p ≤ 5 * T))) ↔ 5 * m < T) ∧
    (T = 5 * m →
      (m ≤ 5 * m ∧ 5 * m ≤ 5 * m) ∧ (T ≤ 5 * m ∧ 5 * m ≤ 5 * T)) ∧
    (art70LateFeeCandidate.expected false).isCurrent = false ∧
    (art70LateFeeCandidate.expected true).isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun f : Art70FeeDefaultFacts =>
        f.competentOrgan = .established ∧ f.refusedDelayedOrArrears = .established ∧
        f.overdueAfterOrder = .established ∧ 0 < f.overduePartFen)
      (art70LateFeeCandidate.expected false).holds
      (art70LateFeeCandidate.expected true).holds ∧
    (art70FineBaseCandidate.expected false).isCurrent = false ∧
    (art70FineBaseCandidate.expected true).isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun f : Art70FeeDefaultFacts =>
        f.competentOrgan = .established ∧ f.refusedDelayedOrArrears = .established ∧
        f.overdueAfterOrder = .established ∧ 0 < f.overduePartFen ∧
        f.overduePartFen ≤ f.payableOrBackpayFen)
      (art70FineBaseCandidate.expected false).holds
      (art70FineBaseCandidate.expected true).holds := by
  refine ⟨?_, ?_, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · constructor
    · intro hdisj
      by_cases hgt : 5 * m < T
      · exact hgt
      · exfalso
        exact hdisj T ⟨⟨hle, by omega⟩, ⟨Nat.le_refl T, by omega⟩⟩
    · intro hgt p ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
      omega
  · intro hEq
    omega
  · let w1 : Art70FeeDefaultFacts :=
      ⟨.established, .established, .established, 500, 500, 502, 502, 500⟩
    refine ⟨w1, ⟨rfl, rfl, rfl, by decide⟩, Or.inl ⟨?_, ?_⟩⟩
    · simp [art70LateFeeCandidate, art70FeeDefaultSanction, w1, FactStatus.all, FactStatus.and, FactStatus.ofBool]
    · simp [art70LateFeeCandidate, art70FeeDefaultSanction, w1, FactStatus.all, FactStatus.and, FactStatus.ofBool]
  · let w2 : Art70FeeDefaultFacts :=
      ⟨.established, .established, .established, 1000000, 10000, 10, 200, 1000000⟩
    refine ⟨w2, ⟨rfl, rfl, rfl, by decide, by decide⟩, Or.inl ⟨?_, ?_⟩⟩
    · simp [art70FineBaseCandidate, art70FeeDefaultSanction, w2, FactStatus.all, FactStatus.and, FactStatus.ofBool]
    · simp [art70FineBaseCandidate, art70FeeDefaultSanction, w2, FactStatus.all, FactStatus.and, FactStatus.ofBool]

/-- 第70条 500日临界点与 501日超越本金定理：
对任意正滞纳额 `m > 0`（以 1000 分的倍数计以避免分以下余数）：
- 在第 500 日，字面按日千分之二恰好等于本金 `m`，与行政强制法第45条第2款封顶值完全一致；
- 在第 501 日，字面滞纳金已严格大于本金（超过 `m`），而行政强制法封顶口径固定为本金 `m`，两口径必然分歧。 -/
theorem art70_day500_parity_and_day501_exceeds_principal (k : Nat) (hk : 0 < k) :
    let m := 1000 * k
    let f500 : Art70FeeDefaultFacts :=
      ⟨.established, .established, .established, m, m, 500, m, m⟩
    let f501Literal : Art70FeeDefaultFacts :=
      ⟨.established, .established, .established, m, m, 501, 1002 * k, m⟩
    (art70FeeDefaultSanction.expected false false f500).1 = .established ∧
    (art70FeeDefaultSanction.expected true false f500).1 = .established ∧
    (art70FeeDefaultSanction.expected false false f501Literal).1 = .established ∧
    (art70FeeDefaultSanction.expected true false f501Literal).1 = .negated ∧
    m < 1002 * k := by
  have h500 : 1000 * (1000 * k) = 2 * (1000 * k) * 500 := by omega
  have h501 : 1000 * (1002 * k) = 2 * (1000 * k) * 501 := by omega
  have hmin500 : Nat.min (2 * (1000 * k) * 500) (1000 * (1000 * k)) = 1000 * (1000 * k) :=
    Nat.min_eq_right (by omega)
  have hmin501 : Nat.min (2 * (1000 * k) * 501) (1000 * (1000 * k)) = 1000 * (1000 * k) :=
    Nat.min_eq_right (by omega)
  have hneq : ¬ (1000 * (1002 * k) = 1000 * (1000 * k)) := by omega
  refine ⟨?_, ?_, ?_, ?_, by omega⟩
  · simp [art70FeeDefaultSanction, h500, FactStatus.all, FactStatus.and, FactStatus.ofBool]
  · simp [art70FeeDefaultSanction, hmin500, FactStatus.all, FactStatus.and, FactStatus.ofBool]
  · simp [art70FeeDefaultSanction, h501, FactStatus.all, FactStatus.and, FactStatus.ofBool]
  · simp [art70FeeDefaultSanction, hmin501, hneq, FactStatus.all, FactStatus.and, FactStatus.ofBool]

/-- 第70条部分滞纳计罚悬崖：应缴 10000 元仅欠缴 100 元（1%）时，按字面「应缴总额」1倍下限须罚 10000 元，
而按「滞纳部分」5倍上限最高仅罚 500 元，两区间完全不相交。 -/
theorem art70_partial_payment_fine_base_disjoint :
    let fFullMin : Art70FeeDefaultFacts :=
      ⟨.established, .established, .established, 1000000, 10000, 10, 200, 1000000⟩
    let fPartMax : Art70FeeDefaultFacts :=
      ⟨.established, .established, .established, 1000000, 10000, 10, 200, 50000⟩
    (art70FeeDefaultSanction.expected true false fFullMin).2 = .established ∧
    (art70FeeDefaultSanction.expected true true fFullMin).2 = .negated ∧
    (art70FeeDefaultSanction.expected true false fPartMax).2 = .negated ∧
    (art70FeeDefaultSanction.expected true true fPartMax).2 = .established := by
  decide

/-! ## 第72至77条：水工程毁坏、防汛物资侵占非罪空白、纠纷暴力、跨区处分与民事/采砂转致 -/

/-- 第72条两项危害水工程违法行为枚举。 -/
@[legal_model, legal_non_action] inductive Art72Offense where
  | damageWaterFacility
  | hazardActivityInProtectionZone
  deriving DecidableEq, Repr

@[legal_model] def art72Offenses : LegalModel (List Art72Offense) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 72) "1"
        "有下列行为之一，构成犯罪的，依照刑法的有关规定追究刑事责任；尚不够刑事处罚，且防洪法未作规定的，由县级以上地方人民政府水行政主管部门或者流域管理机构依据职权，责令停止违法行为，采取补救措施，处一万元以上五万元以下的罚款；违反治安管理处罚法的，由公安机关依法给予治安管理处罚；给他人造成损失的，依法承担赔偿责任："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 72) "1.1"
          "（一）侵占、毁坏水工程及堤防、护岸等有关设施，毁坏防汛、水文监测、水文地质监测设施的；",
        .relatedProvision, "第72条第（一）项。"⟩,
       ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 72) "1.2"
          "（二）在水工程保护范围内，从事影响水工程运行和危害水工程安全的爆破、打井、采石、取土等活动的。",
        .relatedProvision, "第72条第（二）项。"⟩]
     conclusion := "毁坏水工程设施或在保护范围内从事危害活动，按是否构成犯罪分流刑责与非罪1万至5万元罚款（且防洪法未规定），并可并行治安处罚与民事赔偿。"
     scopeNote := "注意本条执法机关写为「县级以上地方人民政府水行政主管部门或者流域管理机构」，不含国务院水行政主管部门，与第65、66、69、70条口径不对称。"
     externalFacts := ["两项违法行为事实、犯罪构成、防洪法有无规定、县级以上地方水行政或流域机构职权、治安违法、他人损失及拟罚金额。"] },
   [.damageWaterFacility, .hazardActivityInProtectionZone]⟩

@[legal_model] def art72OffenseTerms : LegalModel.EnumerationMapping art72Offenses :=
  { entries := [("侵占、毁坏水工程及堤防、护岸等有关设施", [.damageWaterFacility]),
                ("爆破、打井、采石、取土等活动", [.hazardActivityInProtectionZone])] }

@[legal_model] structure Art72Facts where
  offense : Art72Offense → FactStatus
  crimeEstablished : FactStatus
  floodLawCovers : FactStatus
  localWaterOrBasinOrgan : FactStatus
  violatesPublicSecurityLaw : FactStatus
  causesLossToOthers : FactStatus
  fineFen : Nat

/-- 返回 `(刑责, 行政罚款合法, 治安处罚, 民事赔偿)`。 -/
@[legal_model] def art72Liability :
    LegalModel (Art72Facts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art72Offenses.reading.source
     supporting := art72Offenses.reading.supporting
     methods := [.literal]
     conclusion := "构成犯罪追究刑责；尚不够刑事处罚且防洪法未作规定时，由县级以上地方水行政部门或流域机构处1万至5万元罚款；并独立核定治安管理处罚与民事赔偿。"
     scopeNote := "金额单位为分（1000000 至 5000000 分含两端）。"
     externalFacts := ["行为、犯罪构成、防洪法规定、地方水行政或流域职权、治安违法与民事损失。"] },
   fun f =>
     let anyOff := (f.offense .damageWaterFacility).or (f.offense .hazardActivityInProtectionZone)
     let crim := anyOff.and f.crimeEstablished
     let inRange := FactStatus.ofBool (decide (1000000 ≤ f.fineFen ∧ f.fineFen ≤ 5000000))
     let adminFine := (FactStatus.all
       [anyOff, f.crimeEstablished.not, f.floodLawCovers.not, f.localWaterOrBasinOrgan]).and inRange
     let pspl := anyOff.and f.violatesPublicSecurityLaw
     let civil := anyOff.and f.causesLossToOthers
     (crim, adminFine, pspl, civil)⟩

theorem art72_admin_fine_boundaries (n : Nat) :
    let f : Art72Facts :=
      ⟨fun _ => .established, .negated, .negated, .established, .negated, .negated, n⟩
    (art72Liability.expected f).2.1 = .established ↔ 1000000 ≤ n ∧ n ≤ 5000000 := by
  by_cases h : 1000000 ≤ n ∧ n ≤ 5000000
  · simp [art72Liability, FactStatus.and_eq_established_iff, FactStatus.all, FactStatus.or,
      FactStatus.not, FactStatus.ofBool, h]
  · simp only [art72Liability, FactStatus.and_eq_established_iff, FactStatus.all,
      FactStatus.or, FactStatus.not]
    constructor
    · intro ⟨_, hEq⟩
      cases hb : decide (1000000 ≤ n ∧ n ≤ 5000000)
      · rw [hb] at hEq; cases hEq
      · exact False.elim (h (of_decide_eq_true hb))
    · intro h12
      exact False.elim (h h12)

/-- 第72条四分量全称等式：对任意输入独立锁定刑责、非罪1万至5万元行政罚款、治安处罚与民事赔偿。 -/
theorem art72_liability_eq (f : Art72Facts) :
    let anyOff := (f.offense .damageWaterFacility).or (f.offense .hazardActivityInProtectionZone)
    (art72Liability.expected f).1 = anyOff.and f.crimeEstablished ∧
    (art72Liability.expected f).2.1 =
      (FactStatus.all
        [anyOff, f.crimeEstablished.not, f.floodLawCovers.not, f.localWaterOrBasinOrgan]).and
        (FactStatus.ofBool (decide (1000000 ≤ f.fineFen ∧ f.fineFen ≤ 5000000))) ∧
    (art72Liability.expected f).2.2.1 = anyOff.and f.violatesPublicSecurityLaw ∧
    (art72Liability.expected f).2.2.2 = anyOff.and f.causesLossToOthers :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] structure Art73ExpressRemedies where
  criminalLiability : FactStatus
  /-- 第73条字面未规定的非罪行政罚款通道，negated 仅表示本条未列明，非否定其他法律适用。 -/
  expressAdminPenalty : FactStatus
  /-- 第73条字面未规定的非罪行政处分通道。 -/
  expressDisciplinarySanction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art73EmbezzlementOrTheft :
    LegalModel (FactStatus → FactStatus → Art73ExpressRemedies) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 73) "1"
        "侵占、盗窃或者抢夺防汛物资，防洪排涝、农田水利、水文监测和测量以及其他水工程设备和器材，贪污或者挪用国家救灾、抢险、防汛、移民安置和补偿及其他水利建设款物，构成犯罪的，依照刑法的有关规定追究刑事责任。"
     methods := [.literal, .systematic]
     conclusion := "侵占盗窃抢夺防汛水工物资器材或贪污挪用救灾抢险移民水利款物构成犯罪的，依法追究刑责；本条字面未设「尚不够刑事处罚」的行政处罚或行政处分分支。"
     scopeNote := "本模型仅刻画第73条字面沉默，不主张内置第二种候选解释；对照第64、72、74条显式保留非罪分支，实务中非罪情形须另循治安管理处罚法、刑法以外公职处分规范等外部法律核定，不以本条字面沉默推论外法免责，亦不认定为当然立法缺陷。"
     externalFacts := ["侵占盗窃抢夺或贪污挪用事实、犯罪构成认定。"] },
   fun unlawfulAct crimeEstablished =>
     ⟨unlawfulAct.and crimeEstablished, .negated, .negated⟩⟩

/-- 第73条非罪字面沉默证明：存在法定违法行为但未构成犯罪时，第73条字面全部三项救济通道均未触发。 -/
theorem art73_non_criminal_literal_silence :
    art73EmbezzlementOrTheft.expected .established .negated =
      ⟨.negated, .negated, .negated⟩ := by
  decide

/-- 第73条全称等式：对任意违法与犯罪状态锁定刑责合取与本条字面未列明的两项非罪通道。 -/
theorem art73_embezzlement_eq (u c : FactStatus) :
    art73EmbezzlementOrTheft.expected u c = ⟨u.and c, .negated, .negated⟩ := rfl

@[legal_model] def art74DisputeViolence :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 74) "1"
        "在水事纠纷发生及其处理过程中煽动闹事、结伙斗殴、抢夺或者损坏公私财物、非法限制他人人身自由，构成犯罪的，依照刑法的有关规定追究刑事责任；尚不够刑事处罚的，由公安机关依法给予治安管理处罚。"
     methods := [.literal]
     conclusion := "水事纠纷中实施煽动闹事、斗殴、抢损财物或非法限制人身自由，构成犯罪追究刑责，尚不够刑事处罚由公安机关给予治安管理处罚。"
     scopeNote := "刑责与治安管理处罚按是否构成犯罪精确分流。"
     externalFacts := ["是否处于水事纠纷发生或处理过程、是否实施所列暴力违法行为、是否构成犯罪。"] },
   fun duringDispute violentAct crimeEstablished =>
     let base := duringDispute.and violentAct
     (base.and crimeEstablished, base.and crimeEstablished.not)⟩

theorem art74_violence_iff (d v c : FactStatus) :
    ((art74DisputeViolence.expected d v c).1 = .established ↔
      d = .established ∧ v = .established ∧ c = .established) ∧
    ((art74DisputeViolence.expected d v c).2 = .established ↔
      d = .established ∧ v = .established ∧ c = .negated) := by
  simp [art74DisputeViolence, FactStatus.and_eq_established_iff, not_est, and_assoc]

/-- 第75条明列跨行政区域水事纠纷的四项行政处分情形。 -/
@[legal_model, legal_non_action] inductive Art75InterRegionalViolation where
  | refuseAllocationOrDispatchPlan
  | disobeyUnifiedDispatch
  | refuseSuperiorRuling
  | unilateralStatusQuoChange
  deriving DecidableEq, Repr

@[legal_model] def art75Violations : LegalModel (List Art75InterRegionalViolation) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 75) "1"
        "不同行政区域之间发生水事纠纷，有下列行为之一的，对负有责任的主管人员和其他直接责任人员依法给予行政处分："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 75) "1.1"
          "（一）拒不执行水量分配方案和水量调度预案的；", .relatedProvision, "第75条第（一）项。"⟩,
       ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 75) "1.2"
          "（二）拒不服从水量统一调度的；", .relatedProvision, "第75条第（二）项。"⟩,
       ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 75) "1.3"
          "（三）拒不执行上一级人民政府的裁决的；", .relatedProvision, "第75条第（三）项。"⟩,
       ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 75) "1.4"
          "（四）在水事纠纷解决前，未经各方达成协议或者上一级人民政府批准，单方面违反本法规定改变水的现状的。",
        .relatedProvision, "第75条第（四）项。"⟩]
     conclusion := "不同行政区域间发生水事纠纷且实施四项行为之一，对负有责任的主管人员和其他直接责任人员依法给予行政处分。"
     scopeNote := "本条仅覆盖不同行政区域间纠纷；单位或个人违反第57条第2款单方改变现状或违反第58条拒不服从临时处置措施不落入本条。"
     externalFacts := ["是否属不同行政区域间水事纠纷、四项行为状态及责任人员身份。"] },
   [.refuseAllocationOrDispatchPlan, .disobeyUnifiedDispatch,
    .refuseSuperiorRuling, .unilateralStatusQuoChange]⟩

@[legal_model] def art75ViolationTerms : LegalModel.EnumerationMapping art75Violations :=
  { entries := [("拒不执行水量分配方案和水量调度预案", [.refuseAllocationOrDispatchPlan]),
                ("拒不服从水量统一调度", [.disobeyUnifiedDispatch]),
                ("拒不执行上一级人民政府的裁决", [.refuseSuperiorRuling]),
                ("单方面违反本法规定改变水的现状", [.unilateralStatusQuoChange])] }

@[legal_model] def art75Sanction :
    LegalModel (FactStatus → (Art75InterRegionalViolation → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art75Violations.reading.source
     supporting := art75Violations.reading.supporting
     methods := [.literal]
     conclusion := "跨行政区域纠纷存在四项行为之一且对象为责任主管人员或直接责任人员的，触发行政处分。"
     scopeNote := "非跨行政区域纠纷（例如私主体违反第57条第2款）本条直接返回否定。"
     externalFacts := ["跨行政区域纠纷前提、四项行为状态、责任人员身份。"] },
   fun interRegional violation isResponsibleOfficer =>
     let anyV := (art75Violations.expected.map violation).foldr FactStatus.or .negated
     (interRegional.and anyV).and isResponsibleOfficer⟩

theorem art75_non_interregional_excluded (v : Art75InterRegionalViolation → FactStatus)
    (r : FactStatus) :
    art75Sanction.expected .negated v r = .negated := by
  simp [art75Sanction, FactStatus.and]

/-- 第75条全称等式与域内四类违法行为触发充要定理：
不仅排除非跨行政区域纠纷，同时锁定域内全部四类违法行为对责任主管人员和直接责任人员触发行政处分的充要条件与完整三态输出。 -/
theorem art75_sanction_eq (interRegional : FactStatus)
    (v : Art75InterRegionalViolation → FactStatus) (r : FactStatus) :
    art75Sanction.expected interRegional v r =
      (interRegional.and ((art75Violations.expected.map v).foldr FactStatus.or .negated)).and r ∧
    (art75Sanction.expected interRegional v r = .established ↔
      interRegional = .established ∧
      (v .refuseAllocationOrDispatchPlan = .established ∨
       v .disobeyUnifiedDispatch = .established ∨
       v .refuseSuperiorRuling = .established ∨
       v .unilateralStatusQuoChange = .established) ∧
      r = .established) := by
  refine ⟨rfl, ?_⟩
  simp only [art75Sanction, art75Violations, List.map, List.foldr,
    FactStatus.and_eq_established_iff, or_est, and_assoc]
  constructor
  · intro ⟨hi, hv, hr⟩
    rcases hv with h1 | h2 | h3 | h4 | h5
    · exact ⟨hi, Or.inl h1, hr⟩
    · exact ⟨hi, Or.inr (Or.inl h2), hr⟩
    · exact ⟨hi, Or.inr (Or.inr (Or.inl h3)), hr⟩
    · exact ⟨hi, Or.inr (Or.inr (Or.inr h4)), hr⟩
    · cases h5
  · intro ⟨hi, hv, hr⟩
    rcases hv with h1 | h2 | h3 | h4
    · exact ⟨hi, Or.inl h1, hr⟩
    · exact ⟨hi, Or.inr (Or.inl h2), hr⟩
    · exact ⟨hi, Or.inr (Or.inr (Or.inl h3)), hr⟩
    · exact ⟨hi, Or.inr (Or.inr (Or.inr (Or.inl h4))), hr⟩

@[legal_model] def art76CivilLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 76) "1"
        "引水、截（蓄）水、排水，损害公共利益或者他人合法权益的，依法承担民事责任。"
     methods := [.literal]
     conclusion := "引水、截（蓄）水、排水损害公共利益或他人合法权益任一项的，触发依法承担民事责任。"
     scopeNote := "与第28条实体禁止对应，具体民事救济形式依民法典核定。"
     externalFacts := ["引水截蓄水排水行为、损害公共利益或他人合法权益事实。"] },
   fun waterAction harmsPublic harmsOthers => waterAction.and (harmsPublic.or harmsOthers)⟩

theorem art76_civil_liability_iff (a p o : FactStatus) :
    art76CivilLiability.expected a p o = .established ↔
      a = .established ∧ (p = .established ∨ o = .established) := by
  simp only [art76CivilLiability, FactStatus.and_eq_established_iff, or_est]

@[legal_model] def art77SandMiningPenaltyDelegation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 77) "1"
        "对违反本法第三十九条有关河道采砂许可制度规定的行政处罚，由国务院规定。"
     methods := [.literal]
     conclusion := "违反第39条河道采砂许可制度的行政处罚依据由国务院行政法规规定，本法不直接设定罚款幅度。"
     scopeNote := "仅核定转致触发要件，具体处罚幅度见河道采砂管理条例等国务院规定。"
     externalFacts := ["是否违反第39条河道采砂许可制度、是否适用国务院规定。"] },
   fun violatedArt39 stateCouncilRuleApplies => violatedArt39.and stateCouncilRuleApplies⟩

theorem art77_delegation_iff (v s : FactStatus) :
    art77SandMiningPenaltyDelegation.expected v s = .established ↔
      v = .established ∧ s = .established :=
  FactStatus.and_eq_established_iff v s

/-! ## 第78至82条：国际条约优先、水工程定义、海水/防洪/水污染转致（含2026-08-15废止分歧）与施行日 -/

/-- 第78条国际条约适用结果。 -/
@[legal_model, legal_non_action] inductive Art78GoverningLaw where
  | internationalTreaty
  | prcDomesticLaw
  deriving DecidableEq, Repr

@[legal_model] def art78GoverningLaws : LegalModel (List Art78GoverningLaw) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 78) "1"
        "中华人民共和国缔结或者参加的与国际或者国境边界河流、湖泊有关的国际条约、协定与中华人民共和国法律有不同规定的，适用国际条约、协定的规定。但是，中华人民共和国声明保留的条款除外。"
     methods := [.literal]
     conclusion := "国际或国境边界河湖条约协定与中国法律不同规定时优先适用国际条约协定，但中国声明保留的条款仍适用中华人民共和国法律。"
     scopeNote := "仅比较国际条约协定与中华人民共和国法律之冲突选择规则。"
     externalFacts := ["是否涉国际/国境边界河湖、是否存在条约与国内法不同规定、是否属中国声明保留条款。"] },
   [.internationalTreaty, .prcDomesticLaw]⟩

@[legal_model] def art78GoverningLawTerms : LegalModel.EnumerationMapping art78GoverningLaws :=
  { entries := [("国际条约、协定", [.internationalTreaty]),
                ("中华人民共和国法律", [.prcDomesticLaw])] }

/-- 依次接收 `intlBorderTreaty`（涉国际或国境边界河湖之我国缔结/参加条约）、
`differsFromPrcLaw`（与中华人民共和国法律有不同规定）、`prcReserved`（属我国声明保留条款）三项事实状态，
返回适用国际条约或中国国内法，关键事实未查明时返回 `none`。 -/
@[legal_model] def art78TreatyPrimacy :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Art78GoverningLaw) :=
  ⟨{ source := art78GoverningLaws.reading.source
     methods := [.literal]
     conclusion := "具备涉国际/边界河湖且条约与中国法律有不同规定且非保留条款时适用国际条约；不涉该类条约、不存在不同规定或属中国声明保留条款时适用中国国内法；关键事实未查明时返回 none。"
     scopeNote := "未决事实不强行选法。"
     externalFacts := ["涉国际边界河湖条约、与国内法不同规定、中国声明保留状态。"] },
   fun intlBorderTreaty differsFromPrcLaw prcReserved =>
     match (intlBorderTreaty.and differsFromPrcLaw).and prcReserved.not with
     | .established => some .internationalTreaty
     | .negated => some .prcDomesticLaw
     | .undetermined => none⟩

theorem art78_treaty_reservation_spec (t d r : FactStatus) :
    (art78TreatyPrimacy.expected t d r = some .internationalTreaty ↔
      t = .established ∧ d = .established ∧ r = .negated) ∧
    (art78TreatyPrimacy.expected t d r = some .prcDomesticLaw ↔
      t = .negated ∨ d = .negated ∨ r = .established) ∧
    (art78TreatyPrimacy.expected .established .established .undetermined = none ∧
     art78TreatyPrimacy.expected .established .undetermined .negated = none ∧
     art78TreatyPrimacy.expected .undetermined .established .negated = none) := by
  cases t <;> cases d <;> cases r <;> decide

/-- 第79条明列的水工程三类依托水源。 -/
@[legal_model, legal_non_action] inductive Art79ProjectWaterBody where
  | river
  | lake
  | groundwaterSource
  deriving DecidableEq, Repr

@[legal_model] def art79WaterBodies : LegalModel (List Art79ProjectWaterBody) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 79) "1"
        "本法所称水工程，是指在江河、湖泊和地下水源上开发、利用、控制、调配和保护水资源的各类工程。"
     methods := [.literal]
     conclusion := "水工程须位于江河、湖泊或地下水源上，并以开发、利用、控制、调配或保护水资源为功能。"
     scopeNote := "本法定定义适用于本法语境下水工程概念。"
     externalFacts := ["工程所在水体类别与工程功能。"] },
   [.river, .lake, .groundwaterSource]⟩

@[legal_model] def art79WaterBodyTerms : LegalModel.EnumerationMapping art79WaterBodies :=
  { entries := [("江河", [.river]), ("湖泊", [.lake]), ("地下水源", [.groundwaterSource])] }

@[legal_model] def art79IsWaterProject :
    LegalModel ((Art79ProjectWaterBody → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art79WaterBodies.reading.source
     methods := [.literal]
     conclusion := "位于江河、湖泊或地下水源之一且用于开发利用控制调配保护水资源的工程，构成本法所称水工程。"
     scopeNote := "不直接覆盖第80条转致之纯粹海洋工程。"
     externalFacts := ["工程依托水源及工程功能属性。"] },
   fun onBody waterResourcePurpose =>
     (((onBody .river).or (onBody .lake)).or (onBody .groundwaterSource)).and waterResourcePurpose⟩

theorem art79_water_project_iff (b : Art79ProjectWaterBody → FactStatus) (p : FactStatus) :
    art79IsWaterProject.expected b p = .established ↔
      (b .river = .established ∨ b .lake = .established ∨ b .groundwaterSource = .established) ∧
      p = .established := by
  simp only [art79IsWaterProject, FactStatus.and_eq_established_iff, or_est, or_assoc]

@[legal_model] def art80SeawaterReferral : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 80) "1"
        "海水的开发、利用、保护和管理，依照有关法律的规定执行。"
     methods := [.literal]
     conclusion := "海水的开发、利用、保护和管理转致有关法律执行，不直接适用本法陆域地表水/地下水常规条文。"
     scopeNote := "与第24条缺水地区鼓励海水利用淡化原则协调理解。"
     externalFacts := ["活动客体是否为海水的开发利用保护管理。"] },
   fun isSeawaterActivity => isSeawaterActivity⟩

theorem art80_seawater_referral_eq (s : FactStatus) :
    art80SeawaterReferral.expected s = s := rfl

/-- 第81条两款转致法律及 2026-08-15 废止后生态环境法典承继对照。
使用 `CnLaw.Kernel.TimePeriod.Ymd` 精确表达 `2026-08-15` 废止生效日，杜绝固定天数近似。 -/
@[legal_model] structure Art81ReferralFacts where
  isFloodControlActivity : FactStatus
  isWaterPollutionControlActivity : FactStatus
  queryDate : Ymd
  deriving DecidableEq, Repr

/-- 《中华人民共和国生态环境法典》第1242条废止《水污染防治法》的生效日期：`2026-08-15`。 -/
@[legal_auxiliary "生态环境法典第1242条废止水污染防治法的公历日期常量"]
def waterPollutionRepealDate : Ymd := ⟨2026, 8, 15⟩

/-- 返回 `(第1款转致防洪法, 第2款所指水污染防治法尚处于现行有效期内)`（类型为 `FactStatus × FactStatus`，第二分量由 `p2Active` 计算）。
当 `f.queryDate` 为非法日期时第二分量 `p2Active` 保持 `.undetermined`；自 `2026-08-15` 起《水污染防治法》已被废止，
第二分量 `p2Active` 返回 `.negated`，显性暴露跨法过时引用（账本 `a43cb5861e3d`）。 -/
@[legal_model] def art81Referrals :
    LegalModel (Art81ReferralFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 81) "2"
        "水污染防治，依照水污染防治法的规定执行。"
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 81) "1"
                       "从事防洪活动，依照防洪法的规定执行。",
                     .relatedProvision, "第81条第1款防洪活动转致防洪法。"⟩]
     methods := [.literal, .systematic]
     conclusion := "防洪活动转致防洪法；水污染防治字面转致水污染防治法，但自2026-08-15生态环境法典第1242条施行废止水污染防治法之日起，该字面援引指向已废止法。"
     scopeNote := "日期校验基于公历 Ymd 精确比较；非法日期返回未定，不作推定。仅核查2026-08-15《生态环境法典》第1242条废止《水污染防治法》这一次临界切换，不据此确定任意历史日期的有效性或新法典具体承接结果。"
     externalFacts := ["活动属性与待核查的公历日期。"] },
   fun f =>
     let p2Active := if !f.queryDate.valid then .undetermined
       else f.isWaterPollutionControlActivity.and
         (FactStatus.ofBool (f.queryDate.lt waterPollutionRepealDate))
     (f.isFloodControlActivity, p2Active)⟩

/-- 第81条第2款跨法过时引用临界日期定理：
2026-08-14 当日《水污染防治法》仍在效；自 2026-08-15 起该法已废止，第81条第2款字面援引失灵。 -/
theorem art81_water_pollution_repeal_boundary :
    (art81Referrals.expected ⟨.negated, .established, ⟨2026, 8, 14⟩⟩).2 = .established ∧
    (art81Referrals.expected ⟨.negated, .established, ⟨2026, 8, 15⟩⟩).2 = .negated ∧
    (art81Referrals.expected ⟨.negated, .established, ⟨2026, 2, 30⟩⟩).2 = .undetermined := by
  decide

/-- 第81条双分量全称等式：同时锁定第1款防洪活动转致与第2款水污染防治法 2026-08-15 废止切换。 -/
theorem art81_referrals_eq (f : Art81ReferralFacts) :
    art81Referrals.expected f =
      (f.isFloodControlActivity,
       if !f.queryDate.valid then .undetermined
       else f.isWaterPollutionControlActivity.and
         (FactStatus.ofBool (f.queryDate.lt waterPollutionRepealDate))) := rfl

/-- 第82条历史留存施行日说明模型：2016-07-02 修正文本保留原 2002-10-01 施行句，
区别 2002 年原法施行日与 2016 年修正施行日，避免以原施行日误判 2016 年修正条款生效时间。 -/
@[legal_model] def art82EffectiveDateBoundary : LegalModel (Ymd → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 82) "1"
        "本法自2002年10月1日起施行。"
     methods := [.literal, .historical]
     conclusion := "分别检验查询日期是否不早于原法施行日（2002-10-01）与2016年修正施行日（2016-07-02）；非法日期保持未定。"
     scopeNote := "2016年修正文本正文仍留存原2002-10-01施行句，属于历史留存原施行日情形，不以此推定2016年修正内容溯及2002年。"
     externalFacts := ["待核查的公历日期及所涉条款是否经2016年修正变动。"] },
   fun d =>
     if !d.valid then (.undetermined, .undetermined)
     else
       (FactStatus.ofBool (Ymd.le ⟨2002, 10, 1⟩ d),
        FactStatus.ofBool (Ymd.le ⟨2016, 7, 2⟩ d))⟩

theorem art82_retained_effective_date_split :
    art82EffectiveDateBoundary.expected ⟨2002, 9, 30⟩ = (.negated, .negated) ∧
    art82EffectiveDateBoundary.expected ⟨2002, 10, 1⟩ = (.established, .negated) ∧
    art82EffectiveDateBoundary.expected ⟨2016, 7, 1⟩ = (.established, .negated) ∧
    art82EffectiveDateBoundary.expected ⟨2016, 7, 2⟩ = (.established, .established) := by
  decide

/-- 第82条全称等式：对任意公历日期锁定非法日期未定以及原施行日（2002-10-01）与修正施行日（2016-07-02）双比较。 -/
theorem art82_effective_date_boundary_eq (d : Ymd) :
    art82EffectiveDateBoundary.expected d =
      if !d.valid then (.undetermined, .undetermined)
      else (FactStatus.ofBool (Ymd.le ⟨2002, 10, 1⟩ d),
            FactStatus.ofBool (Ymd.le ⟨2016, 7, 2⟩ d)) := rfl

/-! ## 匿名回归核验 -/

example :
    art68EliminatedEquipmentSanction.expected .established .established 1999999 = (.established, .negated) ∧
    art68EliminatedEquipmentSanction.expected .established .established 2000000 = (.established, .established) ∧
    art68EliminatedEquipmentSanction.expected .established .established 10000000 = (.established, .established) ∧
    art68EliminatedEquipmentSanction.expected .established .established 10000001 = (.established, .negated) := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art64_criminal_vs_disciplinary_negated_iff (s m r c : FactStatus) :
    ((art64Liability.expected s m r c).1 = .negated ↔
      s = .negated ∨ m = .negated ∨ r = .negated ∨ c = .negated) ∧
    ((art64Liability.expected s m r c).2 = .negated ↔
      s = .negated ∨ m = .negated ∨ r = .negated ∨ c = .established) := by
  simp [art64Liability, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, or_assoc]

theorem art74_violence_negated_iff (d v c : FactStatus) :
    ((art74DisputeViolence.expected d v c).1 = .negated ↔
      d = .negated ∨ v = .negated ∨ c = .negated) ∧
    ((art74DisputeViolence.expected d v c).2 = .negated ↔
      d = .negated ∨ v = .negated ∨ c = .established) := by
  simp [art74DisputeViolence, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    or_assoc]

theorem art76_civil_liability_negated_iff (a p o : FactStatus) :
    art76CivilLiability.expected a p o = .negated ↔
      a = .negated ∨ (p = .negated ∧ o = .negated) := by
  simp [art76CivilLiability, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art77_delegation_negated_iff (v s : FactStatus) :
    art77SandMiningPenaltyDelegation.expected v s = .negated ↔ v = .negated ∨ s = .negated := by
  simp [art77SandMiningPenaltyDelegation, FactStatus.and_eq_negated_iff]

theorem art78_treaty_reservation_none_iff (t d r : FactStatus) :
    art78TreatyPrimacy.expected t d r = none ↔
      (t ≠ .negated ∧ d ≠ .negated ∧ r ≠ .established) ∧
      (t = .undetermined ∨ d = .undetermined ∨ r = .undetermined) := by
  cases t <;> cases d <;> cases r <;> decide

theorem art79_water_project_negated_iff (b : Art79ProjectWaterBody → FactStatus) (p : FactStatus) :
    art79IsWaterProject.expected b p = .negated ↔
      (b .river = .negated ∧ b .lake = .negated ∧ b .groundwaterSource = .negated) ∨
      p = .negated := by
  simp [art79IsWaterProject, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, and_assoc]

end CnLaw.Semantics.Ecology.WaterLaw.LiabilityAndSupplementary
