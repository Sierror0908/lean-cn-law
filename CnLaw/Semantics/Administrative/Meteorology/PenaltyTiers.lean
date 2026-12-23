import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国气象法》第35、36、39、40条 · 罚款档次与处罚触发

2016年11月7日第三次修正并施行（版本键2016-11-07，
与既有 Meteorology 模块一致），全法共45条。
原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Administrative.S037）。

本专题只核四条：第35条第1款侵占、损毁或者未经批准
擅自移动气象设施与在气象探测环境保护范围内从事
危害气象探测环境活动的罚款、赔偿与刑事责任触发，
第2款违法批准占用土地或者非法占用土地新建建筑物
或者其他设施的转致处罚触发；第36条使用不符合
技术要求的气象专用技术装备造成危害的罚款；
第39条不具备规定条件实施人工影响天气作业或者
使用不符合要求技术标准的作业设备的罚款、赔偿与
刑事责任触发；第40条工作人员玩忽职守导致事故的
行政处分触发与重大损失构成犯罪的刑事责任触发。

既有登记第12、20、21、22、24、25、30、31、34、37、38条
不重证，故本专题不含该十一条；第41条用语定义、
第45条施行日期不在本专题内（第42条为有偿服务管理）。

金额约定：罚款区间界限以整数分计，档次含本数；
「五万元以下」「十万元以下」下限为零，区间无结果
只表示罚款触发未成立或者尚不能确定，不编码为
零罚款。责令停止违法行为、限期恢复原状或者采取
其他补救措施、责令改正、给予警告不在本专题结论内；
赔偿责任、刑事责任、转致处罚、行政处分只核触发
结论。并列行为逐项独立入参，已确立分支不被其他
分支未定污染（如第35条第2款一行为确立、另一行为
未定时转致触发仍成立）。造成损失、构成犯罪等附加
事实未定时，只有在基础行为已确立、该未定可能影响
结果时相应触发才保留未定；基础行为均被否定或者
附加事实被否定时，相应触发为否定，不把可能影响
结果的未定当作未造成损失或者不构成犯罪。
-/

namespace CnLaw.Semantics.Meteorology.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Nat
  ceiling : Nat
  deriving DecidableEq, Repr

/-- 罚款区间与赔偿、刑事责任两项触发结论。 -/
@[legal_model] structure FineLiabilityResult where
  fine : Option FineRange
  compensationTrigger : FactStatus
  criminalTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_model] def article35Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FineLiabilityResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_037", "2016-11-07"⟩ 35 "1"
        "违反本法规定，有下列行为之一的，由有关气象主管机构按照权限责令停止违法行为，限期恢复原状或者采取其他补救措施，可以并处五万元以下的罚款；造成损失的，依法承担赔偿责任；构成犯罪的，依法追究刑事责任："
     methods := [.literal]
     conclusion := "侵占、损毁或者未经批准擅自移动气象设施，或者在气象探测环境保护范围内从事危害气象探测环境活动的，可以并处五万元以下罚款；造成损失的触发赔偿责任，构成犯罪的触发刑事责任。"
     scopeNote := "只核第35条第1款罚款区间与赔偿、刑事责任两项触发；责令停止违法行为、限期恢复原状或者采取其他补救措施不在本结论内；两类行为逐项独立入参，列举项以外部事实逐项给出。"
     externalFacts := ["是否侵占、损毁或者未经批准擅自移动气象设施",
       "是否在气象探测环境保护范围内从事危害气象探测环境活动",
       "是否造成损失",
       "是否构成犯罪"] },
   fun facility environment loss crime => ⟨match facility.or environment with | .established => some ⟨0, 5000000⟩ | _ => none, (facility.or environment).and loss, (facility.or environment).and crime⟩⟩
theorem article35Paragraph1_established :
    (article35Paragraph1.expected .established .established .established .established).fine = some ⟨0, 5000000⟩ ∧
      (0 : Nat) ≤ 5000000 := by
  decide
theorem article35Paragraph1_gates :
    (article35Paragraph1.expected .negated .negated .established .established).fine = none ∧
      (article35Paragraph1.expected .undetermined .negated .established .established).fine = none ∧
      (article35Paragraph1.expected .established .negated .undetermined .undetermined).compensationTrigger = .undetermined ∧
      (article35Paragraph1.expected .established .negated .undetermined .undetermined).criminalTrigger = .undetermined ∧
      (article35Paragraph1.expected .negated .negated .undetermined .undetermined).compensationTrigger = .negated ∧
      (article35Paragraph1.expected .negated .negated .undetermined .undetermined).criminalTrigger = .negated := by
  decide
theorem article35Paragraph1_fine_characterization (facility : FactStatus) (environment : FactStatus) (loss : FactStatus) (crime : FactStatus) (range : FineRange) :
    (article35Paragraph1.expected facility environment loss crime).fine = some range ↔
      (facility = .established ∨ environment = .established) ∧ range = ⟨0, 5000000⟩ := by
  cases facility <;> cases environment <;> cases loss <;> cases crime <;> simp [article35Paragraph1, FactStatus.or, FactStatus.and, eq_comm]
theorem article35Paragraph1_compensationTrigger_iff (facility : FactStatus) (environment : FactStatus) (loss : FactStatus) (crime : FactStatus) :
    ((article35Paragraph1.expected facility environment loss crime).compensationTrigger = .established ↔
      (facility = .established ∨ environment = .established) ∧ loss = .established) ∧
    ((article35Paragraph1.expected facility environment loss crime).compensationTrigger = .negated ↔
      (facility = .negated ∧ environment = .negated) ∨ loss = .negated) := by
  cases facility <;> cases environment <;> cases loss <;> cases crime <;> simp [article35Paragraph1, FactStatus.or, FactStatus.and, eq_comm]
theorem article35Paragraph1_criminalTrigger_iff (facility : FactStatus) (environment : FactStatus) (loss : FactStatus) (crime : FactStatus) :
    ((article35Paragraph1.expected facility environment loss crime).criminalTrigger = .established ↔
      (facility = .established ∨ environment = .established) ∧ crime = .established) ∧
    ((article35Paragraph1.expected facility environment loss crime).criminalTrigger = .negated ↔
      (facility = .negated ∧ environment = .negated) ∨ crime = .negated) := by
  cases facility <;> cases environment <;> cases loss <;> cases crime <;> simp [article35Paragraph1, FactStatus.or, FactStatus.and, eq_comm]

@[legal_model] def article35Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_037", "2016-11-07"⟩ 35 "2"
        "在气象探测环境保护范围内，违法批准占用土地的，或者非法占用土地新建建筑物或者其他设施的，依照《中华人民共和国城乡规划法》或者《中华人民共和国土地管理法》的有关规定处罚。"
     methods := [.literal]
     conclusion := "在气象探测环境保护范围内违法批准占用土地，或者非法占用土地新建建筑物或者其他设施的，触发依照城乡规划法或者土地管理法有关规定处罚。"
     scopeNote := "只核第35条第2款转致处罚触发；两类行为逐项独立入参，转致处罚的具体内容不在本结论内。"
     externalFacts := ["是否在气象探测环境保护范围内违法批准占用土地",
       "是否在气象探测环境保护范围内非法占用土地新建建筑物或者其他设施"] },
   fun approval occupation => approval.or occupation⟩
theorem article35Paragraph2_established :
    article35Paragraph2.expected .established .negated = .established ∧
      article35Paragraph2.expected .negated .established = .established := by
  decide
theorem article35Paragraph2_gates :
    article35Paragraph2.expected .negated .negated = .negated ∧
      article35Paragraph2.expected .undetermined .negated = .undetermined := by
  decide
theorem article35Paragraph2_established_iff (approval occupation : FactStatus) :
    article35Paragraph2.expected approval occupation = .established ↔
      approval = .established ∨ occupation = .established := by
  cases approval <;> cases occupation <;> simp [article35Paragraph2, FactStatus.or]
theorem article35Paragraph2_negated_iff (approval occupation : FactStatus) :
    article35Paragraph2.expected approval occupation = .negated ↔
      approval = .negated ∧ occupation = .negated := by
  cases approval <;> cases occupation <;> simp [article35Paragraph2, FactStatus.or]

@[legal_model] def article36 :
    LegalModel (FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_04_037", "2016-11-07"⟩ 36 "1"
        "违反本法规定，使用不符合技术要求的气象专用技术装备，造成危害的，由有关气象主管机构按照权限责令改正，给予警告，可以并处五万元以下的罚款。"
     methods := [.literal]
     conclusion := "使用不符合技术要求的气象专用技术装备并造成危害的，可以并处五万元以下罚款。"
     scopeNote := "只核第36条罚款区间；责令改正、给予警告不在本结论内；使用不符合技术要求装备与造成危害为合取要件，任一未确立时区间无结果。"
     externalFacts := ["是否使用不符合技术要求的气象专用技术装备",
       "是否造成危害"] },
   fun equipment harm => match equipment.and harm with | .established => some ⟨0, 5000000⟩ | _ => none⟩
theorem article36_established :
    article36.expected .established .established = some ⟨0, 5000000⟩ ∧
      (0 : Nat) ≤ 5000000 := by
  decide
theorem article36_gates :
    article36.expected .negated .established = none ∧
      article36.expected .established .undetermined = none := by
  decide
theorem article36_fine_characterization (equipment harm : FactStatus) (range : FineRange) :
    article36.expected equipment harm = some range ↔
      (equipment = .established ∧ harm = .established) ∧ range = ⟨0, 5000000⟩ := by
  cases equipment <;> cases harm <;> simp [article36, FactStatus.and, eq_comm]
theorem article36_fine_bounds (equipment harm : FactStatus) (range : FineRange) :
    article36.expected equipment harm = some range →
      range.floor = 0 ∧ range.ceiling = 5000000 ∧ range.floor ≤ range.ceiling := by
  intro h
  rw [article36_fine_characterization] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl, by decide⟩

@[legal_model] def article39 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FineLiabilityResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_037", "2016-11-07"⟩ 39 "1"
        "违反本法规定，不具备省、自治区、直辖市气象主管机构规定的条件实施人工影响天气作业的，或者实施人工影响天气作业使用不符合国务院气象主管机构要求的技术标准的作业设备的，由有关气象主管机构按照权限责令改正，给予警告，可以并处十万元以下的罚款；给他人造成损失的，依法承担赔偿责任；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "不具备省、自治区、直辖市气象主管机构规定的条件实施人工影响天气作业，或者实施人工影响天气作业使用不符合国务院气象主管机构要求的技术标准的作业设备的，可以并处十万元以下罚款；给他人造成损失的触发赔偿责任，构成犯罪的触发刑事责任。"
     scopeNote := "只核第39条罚款区间与赔偿、刑事责任两项触发；责令改正、给予警告不在本结论内；两类行为逐项独立入参。"
     externalFacts := ["是否不具备省、自治区、直辖市气象主管机构规定的条件实施人工影响天气作业",
       "是否实施人工影响天气作业使用不符合国务院气象主管机构要求的技术标准的作业设备",
       "是否给他人造成损失",
       "是否构成犯罪"] },
   fun unqualified equipment loss crime => ⟨match unqualified.or equipment with | .established => some ⟨0, 10000000⟩ | _ => none, (unqualified.or equipment).and loss, (unqualified.or equipment).and crime⟩⟩
theorem article39_established :
    (article39.expected .established .established .established .established).fine = some ⟨0, 10000000⟩ ∧
      (0 : Nat) ≤ 10000000 := by
  decide
theorem article39_gates :
    (article39.expected .negated .negated .established .established).fine = none ∧
      (article39.expected .undetermined .negated .established .established).fine = none ∧
      (article39.expected .established .negated .undetermined .undetermined).compensationTrigger = .undetermined ∧
      (article39.expected .established .negated .undetermined .undetermined).criminalTrigger = .undetermined ∧
      (article39.expected .negated .negated .undetermined .undetermined).compensationTrigger = .negated ∧
      (article39.expected .negated .negated .undetermined .undetermined).criminalTrigger = .negated := by
  decide
theorem article39_fine_characterization (unqualified : FactStatus) (equipment : FactStatus) (loss : FactStatus) (crime : FactStatus) (range : FineRange) :
    (article39.expected unqualified equipment loss crime).fine = some range ↔
      (unqualified = .established ∨ equipment = .established) ∧ range = ⟨0, 10000000⟩ := by
  cases unqualified <;> cases equipment <;> cases loss <;> cases crime <;> simp [article39, FactStatus.or, FactStatus.and, eq_comm]
theorem article39_compensationTrigger_iff (unqualified : FactStatus) (equipment : FactStatus) (loss : FactStatus) (crime : FactStatus) :
    ((article39.expected unqualified equipment loss crime).compensationTrigger = .established ↔
      (unqualified = .established ∨ equipment = .established) ∧ loss = .established) ∧
    ((article39.expected unqualified equipment loss crime).compensationTrigger = .negated ↔
      (unqualified = .negated ∧ equipment = .negated) ∨ loss = .negated) := by
  cases unqualified <;> cases equipment <;> cases loss <;> cases crime <;> simp [article39, FactStatus.or, FactStatus.and, eq_comm]
theorem article39_criminalTrigger_iff (unqualified : FactStatus) (equipment : FactStatus) (loss : FactStatus) (crime : FactStatus) :
    ((article39.expected unqualified equipment loss crime).criminalTrigger = .established ↔
      (unqualified = .established ∨ equipment = .established) ∧ crime = .established) ∧
    ((article39.expected unqualified equipment loss crime).criminalTrigger = .negated ↔
      (unqualified = .negated ∧ equipment = .negated) ∨ crime = .negated) := by
  cases unqualified <;> cases equipment <;> cases loss <;> cases crime <;> simp [article39, FactStatus.or, FactStatus.and, eq_comm]

/-- 行政处分与刑事责任两项触发结论。 -/
@[legal_model] structure Article40Result where
  sanctionTrigger : FactStatus
  criminalTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def article40 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Article40Result) :=
  ⟨{ source := .inEdition ⟨"cn_04_037", "2016-11-07"⟩ 40 "1"
        "各级气象主管机构及其所属气象台站的工作人员由于玩忽职守，导致重大漏报、错报公众气象预报、灾害性天气警报，以及丢失或者毁坏原始气象探测资料、伪造气象资料等事故的，依法给予行政处分；致使国家利益和人民生命财产遭受重大损失，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "各级气象主管机构及其所属气象台站的工作人员由于玩忽职守导致重大漏报、错报公众气象预报、灾害性天气警报，以及丢失或者毁坏原始气象探测资料、伪造气象资料等事故的，触发依法给予行政处分；致使国家利益和人民生命财产遭受重大损失，构成犯罪的，触发依法追究刑事责任。"
     scopeNote := "只核第40条行政处分与刑事责任两项触发；工作人员身份、玩忽职守事故、重大损失与构成犯罪逐项独立入参，处分与刑罚的具体内容不在本结论内。"
     externalFacts := ["是否为各级气象主管机构及其所属气象台站的工作人员",
       "是否由于玩忽职守导致重大漏报、错报公众气象预报、灾害性天气警报，以及丢失或者毁坏原始气象探测资料、伪造气象资料等事故",
       "是否致使国家利益和人民生命财产遭受重大损失",
       "是否构成犯罪"] },
   fun staff accident loss crime => ⟨(staff).and accident, (staff.and accident).and (loss.and crime)⟩⟩
theorem article40_established :
    (article40.expected .established .established .established .established).sanctionTrigger = .established ∧
      (article40.expected .established .established .established .established).criminalTrigger = .established := by
  decide
theorem article40_gates :
    (article40.expected .negated .established .established .established).sanctionTrigger = .negated ∧
      (article40.expected .established .established .undetermined .established).criminalTrigger = .undetermined ∧
      (article40.expected .established .established .established .undetermined).criminalTrigger = .undetermined ∧
      (article40.expected .undetermined .negated .established .established).sanctionTrigger = .negated ∧
      (article40.expected .established .established .negated .undetermined).criminalTrigger = .negated := by
  decide
theorem article40_sanctionTrigger_iff (staff : FactStatus) (accident : FactStatus) (loss : FactStatus) (crime : FactStatus) :
    ((article40.expected staff accident loss crime).sanctionTrigger = .established ↔
      staff = .established ∧ accident = .established) ∧
    ((article40.expected staff accident loss crime).sanctionTrigger = .negated ↔
      staff = .negated ∨ accident = .negated) := by
  cases staff <;> cases accident <;> cases loss <;> cases crime <;> simp [article40, FactStatus.and, eq_comm]
theorem article40_criminalTrigger_iff (staff : FactStatus) (accident : FactStatus) (loss : FactStatus) (crime : FactStatus) :
    ((article40.expected staff accident loss crime).criminalTrigger = .established ↔
      staff = .established ∧ accident = .established ∧ loss = .established ∧ crime = .established) ∧
    ((article40.expected staff accident loss crime).criminalTrigger = .negated ↔
      staff = .negated ∨ accident = .negated ∨ loss = .negated ∨ crime = .negated) := by
  cases staff <;> cases accident <;> cases loss <;> cases crime <;> simp [article40, FactStatus.and, eq_comm]
