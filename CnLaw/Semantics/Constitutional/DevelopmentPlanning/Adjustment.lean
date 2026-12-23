import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国国家发展规划法 · 公布后的调整
2026-03-12 通过、公布并施行（主席令第七十二号、第38条）。
教育部全国青少年普法网 https://qspfw.moe.gov.cn/html/sublaws/20260313/23924.html

第2条第2款限定对象。先查第21条第1款的调整程序，再查第20条第2款
禁令中的程序缺失，最后独立核对第21条第2款的公布与报告。
-/

namespace CnLaw.Semantics.DevelopmentPlanning
open CnLaw CnLaw.Organization

@[legal_source] def art2p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_056", "2026-03-12", 2, "1"⟩
  quotation := "国家发展规划的编制、审查和批准、实施及其监督等工作，适用本法。"

@[legal_source] def art2p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_056", "2026-03-12", 2, "2"⟩
  quotation := "本法所称国家发展规划，是指中华人民共和国国民经济和社会发展五年规划纲要，包括根据需要提出的远景目标。"

@[legal_source] def art21p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_056", "2026-03-12", 21, "1"⟩
  quotation := "国家发展规划在实施过程中经评估需要进行调整的，由国务院提出调整方案，报党中央同意后，提请全国人民代表大会常务委员会审查和批准。"

/-- 同一国家发展规划、同一调整方案的已核实事件。 -/
@[legal_model, legal_action] inductive Step where
  | need       -- 实施中经评估需要调整
  | proposal   -- 国务院提出方案
  | consent    -- 报党中央同意
  | submission -- 提请全国人大常委会审查和批准
  | approval   -- 全国人大常委会审查和批准
  deriving DecidableEq

open Step

@[legal_model] def steps : LegalModel (List Step) :=
  ⟨{ source := art21p1
     methods := [.literal, .systematic]
     conclusion := "评估确定调整需要后，由国务院提出方案，取得党中央同意后提请全国人大常委会审查和批准。提请本身不等于获批。"
     scopeNote := "只查同一有效方案有无一条完整顺序，不判断其他手续或先前行为的效力。"
     supporting := [⟨art2p2, .relatedProvision, "同版国家发展规划的范围，含按需提出的远景目标。"⟩]
     assumptions := ["事件按实际先后排列，允许夹有其他步骤或重复办理，不跨方案拼接。"]
     externalFacts := ["事件主体、同一性、先后与记录完整性，评估结论和各项行为是否有效。"] },
   [need, proposal, consent, submission, approval]⟩

@[legal_model] def stepMapping : LegalModel.EnumerationMapping steps where
  entries := [("经评估需要进行调整", [need]), ("国务院提出调整方案", [proposal]),
              ("报党中央同意", [consent]), ("提请", [submission]),
              ("全国人民代表大会常务委员会审查和批准", [approval])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 仅提取动作成分。评估须得出需要调整的结论，报请须已取得同意；
党中央同意与常委会审查批准仍由不同事件表示。 -/
@[legal_model] def stepActions : LegalModel (Step → List Shared.ActionVocabulary.Action) :=
  LegalModel.mk steps.reading (fun
    | .need => [.assess]
    | .proposal => [.submit]
    | .consent => [.report, .approve]
    | .submission => [.request]
    | .approval => [.examine, .approve])

/-- 完整性指相关事件是否已穷尽核实。缺证时仍可凭已核实的完整顺序作肯定判断。 -/
@[legal_model] def procedure (events : List Step) (complete : Bool) : FactStatus :=
  if steps.expected.Sublist events then .established
  else if complete then .negated else .undetermined

@[legal_model] def route : LegalModel (List Step → Bool → FactStatus) :=
  LegalModel.mk steps.reading procedure

theorem shortest_route (xs : List Step) (c : Bool) (h : xs.length ≤ 5) :
    route.expected xs c = .established ↔
      xs = [need, proposal, consent, submission, approval] := by
  change procedure xs c = _ ↔ _
  unfold procedure
  split
  next hs => exact iff_of_true rfl (hs.eq_of_length_le h).symm
  next hs =>
    constructor
    · cases c <;> simp
    · intro e
      subst xs
      exact False.elim (hs (List.Sublist.refl _))

/-- 即使记录中另有多次办理，已证成的顺序仍是新记录的子序列。 -/
theorem route_preserved {xs ys : List Step} (c d : Bool) (h : xs.Sublist ys)
    (ok : route.expected xs c = .established) :
    route.expected ys d = .established := by
  change procedure xs c = _ at ok
  change procedure ys d = _
  unfold procedure at *
  split at ok
  next hs => exact ite_eq_left (hs.trans h)
  next => cases c <;> contradiction

example :
    route.expected [need, proposal, consent, submission, approval] true = .established ∧
    route.expected [need, proposal, submission, consent, approval] true = .negated ∧
    route.expected [need, proposal, submission, approval] false = .undetermined := by decide

@[legal_source] def art20p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_056", "2026-03-12", 20, "2"⟩
  quotation := "国家发展规划公布后，未经法定程序，不得调整。"

/-- 已公布规划的调整时点。只识别欠缺第21条第1款步骤的情形。 -/
@[legal_model] def missingProcedure (adjusted : FactStatus) (prior : List Step)
    (complete : Bool) : FactStatus :=
  adjusted.and (procedure prior complete).not

@[legal_model] def prohibition : LegalModel (FactStatus → List Step → Bool → FactStatus) :=
  ⟨{ source := art20p2
     methods := [.literal, .systematic]
     conclusion := "对公布后实际发生的调整，核对调整前是否缺少第21条规定的程序。"
     scopeNote := "限实施中依第21条调整的路径。未检出缺失不能推出调整全面合法或其他责任。"
     supporting := [⟨art21p1, .relatedProvision, "同版调整方案的提出、同意、提请及审查批准。"⟩]
     externalFacts := ["已公布规划是否实际调整，截取至调整前的事件及其完整性。"] }, missingProcedure⟩

theorem missing_iff (a : FactStatus) (xs : List Step) (c : Bool) :
    prohibition.expected a xs c = .established ↔
      a = .established ∧ c = true ∧
      ¬ [need, proposal, consent, submission, approval].Sublist xs := by
  change missingProcedure a xs c = _ ↔ _
  unfold missingProcedure procedure steps
  split <;> rename_i h <;> cases a <;> cases c <;> simp [h, FactStatus.and, FactStatus.not]

theorem without_approval (xs : List Step) (h : approval ∉ xs) :
    prohibition.expected .established xs true = .established ∧
    prohibition.expected .established xs false = .undetermined ∧
    prohibition.expected .negated xs true = .negated := by
  have absent : ¬ [need, proposal, consent, submission, approval].Sublist xs :=
    fun s => h (s.subset (by simp))
  simp [prohibition, missingProcedure, procedure, steps, absent, FactStatus.and, FactStatus.not]

@[legal_source] def art21p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_056", "2026-03-12", 21, "2"⟩
  quotation := "经全国人民代表大会常务委员会审查和批准的国家发展规划调整方案应当及时公布，并向全国人民代表大会下次会议报告。"

/-- 获批方案的两项后续要求。报告记录以批准后首次全国人大会议为1，
0表示批准所在会次（如有），2起为更晚会次。 -/
@[legal_model] def followUp (timely : FactStatus) (reports : List Nat)
    (nextChecked : Bool) : FactStatus :=
  timely.and (if 1 ∈ reports then .established
              else if nextChecked then .negated else .undetermined)

@[legal_model] def duties : LegalModel (FactStatus → List Nat → Bool → FactStatus) :=
  ⟨{ source := art21p2
     methods := [.literal]
     conclusion := "常委会审查批准后，及时公布和向下次全国人大会议报告两项均须履行。"
     scopeNote := "对已获审查批准的方案独立检查，不以此前记录齐备为条件。不设公布天数或两项间的先后。"
     assumptions := ["会次相对批准时点编号，仅记向全国人大会议报告该调整方案的记录。"]
     externalFacts := ["公布是否及时，下次会议是哪一次、报告记录及是否已穷尽核实该次会议的报告情况。"] }, followUp⟩

theorem duties_iff (t : FactStatus) (rs : List Nat) (c : Bool) :
    duties.expected t rs c = .established ↔ t = .established ∧ 1 ∈ rs := by
  change followUp t rs c = _ ↔ _
  unfold followUp
  split <;> rename_i h <;> cases t <;> cases c <;> simp [h, FactStatus.and]

theorem failure_iff (t : FactStatus) (rs : List Nat) (c : Bool) :
    duties.expected t rs c = .negated ↔
      t = .negated ∨ (c = true ∧ 1 ∉ rs) := by
  change followUp t rs c = _ ↔ _
  unfold followUp
  split <;> rename_i h <;> cases t <;> cases c <;> simp [h, FactStatus.and]

example :
    duties.expected .established [0, 2] true = .negated ∧
    duties.expected .established [1] true = .established ∧
    duties.expected .undetermined [1] true = .undetermined ∧
    duties.expected .established [] false = .undetermined := by decide

/-! ## 逐条原文—规则机器核验对照 -/

@[legal_source] def art20p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_056", "2026-03-12", 20, "1"⟩
  quotation := "国家发展规划经全国人民代表大会审查和批准后公布实施。"

/-- 第2条、第20条、第21条各款在本模块中对照的规则单元。 -/
@[legal_model, legal_non_action] inductive PlanningRule where
  | applicability
  | definition
  | approvalThenPublication
  | noAdjustmentWithoutProcedure
  | adjustmentProcedure
  | publishAndReportAdjustment
  deriving DecidableEq, Repr

@[legal_model] def art2p1Scope : LegalModel (List PlanningRule) :=
  art2p1.literalModel
    "国家发展规划的编制、审查和批准、实施及其监督等工作适用本法。"
    "对应第2条第1款适用范围，只界定本法调整的工作环节。"
    [.applicability]

@[legal_model] def art2p1Mapping : LegalModel.EnumerationMapping art2p1Scope :=
  art2p1Scope.mapSingle "国家发展规划的编制、审查和批准、实施及其监督等工作，适用本法"

@[norm_projection] def art2p1Projection : LegalModel.EnumerationProjection art2p1Scope :=
  art2p1Mapping.statement .purpose "国家发展规划的编制、审查和批准、实施及其监督等工作"
    (decode := art2p1Mapping.decodeWrapped "国家发展规划的编制、审查和批准、实施及其监督等工作，")
    (territorialScope := some "国家发展规划的编制、审查和批准、实施及其监督等工作")

@[legal_model] def art2p2Scope : LegalModel (List PlanningRule) :=
  art2p2.literalModel
    "本法所称国家发展规划指国民经济和社会发展五年规划纲要，包括根据需要提出的远景目标。"
    "对应第2条第2款定义，供第20条、第21条限定对象。"
    [.definition]

@[legal_model] def art2p2Mapping : LegalModel.EnumerationMapping art2p2Scope :=
  art2p2Scope.mapSingle "本法所称国家发展规划，是指中华人民共和国国民经济和社会发展五年规划纲要，包括根据需要提出的远景目标"

@[norm_projection] def art2p2Projection : LegalModel.EnumerationProjection art2p2Scope :=
  art2p2Mapping.statement .composition "国家发展规划"
    (decode := art2p2Mapping.decodeWrapped "本法所称国家发展规划，")

@[legal_model] def art20p1Scope : LegalModel (List PlanningRule) :=
  art20p1.literalModel
    "国家发展规划经全国人民代表大会审查和批准后公布实施。"
    "对应第20条第1款，只记录审批后公布实施的先后关系。"
    [.approvalThenPublication]
    (supporting := [⟨art20p2, .relatedProvision, "同条第2款对公布后的调整设程序限制。"⟩])

@[legal_model] def art20p1Mapping : LegalModel.EnumerationMapping art20p1Scope :=
  art20p1Scope.mapSingle "国家发展规划经全国人民代表大会审查和批准后公布实施"

@[norm_projection] def art20p1Projection : LegalModel.EnumerationProjection art20p1Scope :=
  art20p1Mapping.statement .effect "国家发展规划"
    (decode := art20p1Mapping.decodeWrapped "国家发展规划")
    (prerequisites := ["国家发展规划经全国人民代表大会审查和批准"])

@[legal_model] def art20p2Scope : LegalModel (List PlanningRule) :=
  ⟨prohibition.reading, [.noAdjustmentWithoutProcedure]⟩

@[legal_model] def art20p2Mapping : LegalModel.EnumerationMapping art20p2Scope :=
  art20p2Scope.mapSingle "国家发展规划公布后，未经法定程序，不得调整"

@[norm_projection] def art20p2Projection : LegalModel.EnumerationProjection art20p2Scope :=
  art20p2Mapping.statement .prohibition "任何机关、单位"
    (decode := art20p2Mapping.decodeExact
      "未经法定程序调整国家发展规划"
      "国家发展规划公布后，未经法定程序，不得调整")
    (prerequisites := ["国家发展规划公布后"])

@[legal_model] def art21p1Scope : LegalModel (List PlanningRule) :=
  ⟨steps.reading, [.adjustmentProcedure]⟩

@[legal_model] def art21p1Mapping : LegalModel.EnumerationMapping art21p1Scope :=
  art21p1Scope.mapSingle "国家发展规划在实施过程中经评估需要进行调整的，由国务院提出调整方案，报党中央同意后，提请全国人民代表大会常务委员会审查和批准"

@[norm_projection] def art21p1Projection : LegalModel.EnumerationProjection art21p1Scope :=
  art21p1Mapping.statement .procedure "国务院"
    (decode := art21p1Mapping.decodeWrapped "国家发展规划在实施过程中经评估需要进行调整的，由国务院")
    (prerequisites := ["国家发展规划在实施过程中经评估需要进行调整"])

@[legal_model] def art21p2Scope : LegalModel (List PlanningRule) :=
  ⟨duties.reading, [.publishAndReportAdjustment]⟩

@[legal_model] def art21p2Mapping : LegalModel.EnumerationMapping art21p2Scope :=
  art21p2Scope.mapSingle "经全国人民代表大会常务委员会审查和批准的国家发展规划调整方案应当及时公布，并向全国人民代表大会下次会议报告"

/-- 对应第21条第2款抽取投影；本款原文未明写公布与报告主体，此处“国务院”系沿用上游规范抽取的体系推定，不缩小法定适用范围。 -/
@[norm_projection] def art21p2Projection : LegalModel.EnumerationProjection art21p2Scope :=
  art21p2Mapping.statement .duty "国务院"
    (decode := art21p2Mapping.decodeExact
      "及时公布经全国人民代表大会常务委员会审查和批准的国家发展规划调整方案，并向全国人民代表大会下次会议报告"
      "经全国人民代表大会常务委员会审查和批准的国家发展规划调整方案应当及时公布，并向全国人民代表大会下次会议报告")
    (prerequisites := ["国家发展规划调整方案经全国人民代表大会常务委员会审查和批准"])
    (proceduralTiming := some "及时")

end CnLaw.Semantics.DevelopmentPlanning
