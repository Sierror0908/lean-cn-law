import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《民法典》第68至73条 · 法人解散、清算义务与终止时点

依据 2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》（corpus/civil_code_general.md）。
分别核对解散原因、清算组组建、迟延致损、剩余财产和终止条件。清算中的法人仍存续，注销与依法免登记分两条路径处理。
第68条只核通常登记路径，第72条另核免登记例外。合并分立后的权利承受、破产程序细节和特别法对清算义务人的规定另核。
每个输出只回答对应条款中的一个问题。事实尚待查明时用 .undetermined，不能以 .negated 代替。
-/

namespace CnLaw.Semantics.CivilCommercial.LegalPersonLiquidation

open CnLaw CnLaw.Organization

/-- 第68条。通常登记路径要求有终止原因、完成相应清算和注销并满足适用的批准要求。只适用于需要登记且须清算的情形，第72条免登记路径另核。 -/
@[legal_model] structure RegisteredTerminationFacts where
  /-- 法人解散。 -/
  dissolved : FactStatus
  /-- 法人已被宣告破产。 -/
  bankrupt : FactStatus
  /-- 存在法律规定的其他终止原因。 -/
  otherGround : FactStatus
  /-- 已依法完成相应清算。 -/
  liquidated : FactStatus
  /-- 已完成法人注销登记。 -/
  deregistered : FactStatus
  /-- 法律或行政法规要求批准。 -/
  approvalRequired : FactStatus
  /-- 已取得该项批准。 -/
  terminationApproved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art68RegisteredTermination :
    LegalModel (RegisteredTerminationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 68 "1"
       "有下列原因之一并依法完成清算、注销登记的，法人终止：（一）法人解散；（二）法人被宣告破产；（三）法律规定的其他原因。"
     methods := [.literal]
     conclusion := "通常登记路径要求有终止原因、完成相应清算和注销并满足适用的批准要求。"
     scopeNote := "只适用于需要登记且须清算的情形，第72条免登记路径另核。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 68 "2"
       "法人终止，法律、行政法规规定须经有关机关批准的，依照其规定。",
        .relatedProvision, "只适用于需要登记且须清算的情形，第72条免登记路径另核。"⟩,
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 72 "3"
       "清算结束并完成法人注销登记时，法人终止；依法不需要办理法人登记的，清算结束时，法人终止。",
        .relatedProvision, "只适用于需要登记且须清算的情形，第72条免登记路径另核。"⟩]
     externalFacts := ["法人解散", "法人已被宣告破产", "存在法律规定的其他终止原因", "已依法完成相应清算", "已完成法人注销登记", "法律或行政法规要求批准", "已取得该项批准"] },
   fun f =>
     ((((f.dissolved.or f.bankrupt).or f.otherGround).and f.liquidated).and
       f.deregistered).and (f.approvalRequired.not.or f.terminationApproved)⟩

theorem art68_registered_termination_established_iff (f : RegisteredTerminationFacts) :
    art68RegisteredTermination.expected f = .established ↔
      ((((f.dissolved = .established ∨ f.bankrupt = .established) ∨ f.otherGround =
      .established) ∧ f.liquidated = .established) ∧ f.deregistered = .established) ∧
      (f.approvalRequired = .negated ∨ f.terminationApproved = .established) := by
  unfold art68RegisteredTermination
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
      FactStatus.not_eq_established_iff]

theorem art68_registered_termination_negated_iff (f : RegisteredTerminationFacts) :
    art68RegisteredTermination.expected f = .negated ↔
      ((((f.dissolved = .negated ∧ f.bankrupt = .negated) ∧ f.otherGround = .negated) ∨
      f.liquidated = .negated) ∨ f.deregistered = .negated) ∨ (f.approvalRequired =
      .established ∧ f.terminationApproved = .negated) := by
  unfold art68RegisteredTermination
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
      FactStatus.not_eq_negated_iff]

example :
    art68RegisteredTermination.expected ⟨.established, .negated, .negated, .established, .established, .negated, .negated⟩ = .established ∧
    art68RegisteredTermination.expected ⟨.negated, .established, .negated, .established, .established, .established, .negated⟩ = .negated ∧
    art68RegisteredTermination.expected ⟨.negated, .negated, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art68RegisteredTermination.expected ⟨.negated, .negated, .negated, .established, .established, .undetermined, .undetermined⟩ = .negated ∧
    art68RegisteredTermination.expected ⟨.established, .negated, .negated, .established, .established, .undetermined, .negated⟩ = .undetermined ∧
    art68RegisteredTermination.expected ⟨.established, .negated, .negated, .established, .established, .undetermined, .established⟩ = .established := by
  decide

/-- 第69条。法定五类事由中至少一类成立即发生解散。仅有合并意向不足以认定因合并需要解散，决议效力和行政处分效力另核。 -/
@[legal_model] structure DissolutionGroundFacts where
  /-- 章程存续期届满或章程规定的其他事由出现。 -/
  charterEnd : FactStatus
  /-- 法人权力机构决议解散。 -/
  resolution : FactStatus
  /-- 因合并或分立需要解散。 -/
  reorganisation : FactStatus
  /-- 依法吊销营业执照或登记证书、责令关闭或撤销。 -/
  publicOrder : FactStatus
  /-- 有其他法定解散情形。 -/
  otherStatute : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art69DissolutionGround :
    LegalModel (DissolutionGroundFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 69 "1"
       "有下列情形之一的，法人解散：（一）法人章程规定的存续期间届满或者法人章程规定的其他解散事由出现；（二）法人的权力机构决议解散；（三）因法人合并或者分立需要解散；（四）法人依法被吊销营业执照、登记证书，被责令关闭或者被撤销；（五）法律规定的其他情形。"
     methods := [.literal]
     conclusion := "法定五类事由中至少一类成立即发生解散。"
     scopeNote := "仅有合并意向不足以认定因合并需要解散，决议效力和行政处分效力另核。"
     externalFacts := ["章程存续期届满或章程规定的其他事由出现", "法人权力机构决议解散", "因合并或分立需要解散", "依法吊销营业执照或登记证书、责令关闭或撤销", "有其他法定解散情形"] },
   fun f =>
     (((f.charterEnd.or f.resolution).or f.reorganisation).or f.publicOrder).or
       f.otherStatute⟩

theorem art69_dissolution_ground_established_iff (f : DissolutionGroundFacts) :
    art69DissolutionGround.expected f = .established ↔
      (((f.charterEnd = .established ∨ f.resolution = .established) ∨ f.reorganisation =
      .established) ∨ f.publicOrder = .established) ∨ f.otherStatute = .established := by
  unfold art69DissolutionGround
  simp only [FactStatus.or_eq_established_iff]

theorem art69_dissolution_ground_negated_iff (f : DissolutionGroundFacts) :
    art69DissolutionGround.expected f = .negated ↔
      (((f.charterEnd = .negated ∧ f.resolution = .negated) ∧ f.reorganisation = .negated) ∧
      f.publicOrder = .negated) ∧ f.otherStatute = .negated := by
  unfold art69DissolutionGround
  simp only [FactStatus.or_eq_negated_iff]

example :
    art69DissolutionGround.expected ⟨.negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art69DissolutionGround.expected ⟨.established, .negated, .negated, .negated, .negated⟩ = .established ∧
    art69DissolutionGround.expected ⟨.negated, .undetermined, .established, .negated, .negated⟩ = .established ∧
    art69DissolutionGround.expected ⟨.negated, .negated, .negated, .negated, .undetermined⟩ = .undetermined ∧
    art69DissolutionGround.expected ⟨.negated, .negated, .negated, .established, .negated⟩ = .established := by
  decide

/-- 第70条。解散且不属合并或分立时清算义务人应及时组建清算组清算。核对义务触发，不以已经组建作为条件。 -/
@[legal_model] structure LiquidationGroupDutyFacts where
  /-- 法人已解散。 -/
  dissolved : FactStatus
  /-- 属于合并情形。 -/
  merger : FactStatus
  /-- 属于分立情形。 -/
  division : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art70LiquidationGroupDuty :
    LegalModel (LiquidationGroupDutyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 70 "1"
       "法人解散的，除合并或者分立的情形外，清算义务人应当及时组成清算组进行清算。"
     methods := [.literal]
     conclusion := "解散且不属合并或分立时清算义务人应及时组建清算组清算。"
     scopeNote := "核对义务触发，不以已经组建作为条件。"
     externalFacts := ["法人已解散", "属于合并情形", "属于分立情形"] },
   fun f =>
     f.dissolved.and (f.merger.or f.division).not⟩

theorem art70_liquidation_group_duty_established_iff (f : LiquidationGroupDutyFacts) :
    art70LiquidationGroupDuty.expected f = .established ↔
      f.dissolved = .established ∧ (f.merger = .negated ∧ f.division = .negated) := by
  unfold art70LiquidationGroupDuty
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
      FactStatus.or_eq_negated_iff]

theorem art70_liquidation_group_duty_negated_iff (f : LiquidationGroupDutyFacts) :
    art70LiquidationGroupDuty.expected f = .negated ↔
      f.dissolved = .negated ∨ (f.merger = .established ∨ f.division = .established) := by
  unfold art70LiquidationGroupDuty
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
      FactStatus.or_eq_established_iff]

example :
    art70LiquidationGroupDuty.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art70LiquidationGroupDuty.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art70LiquidationGroupDuty.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art70LiquidationGroupDuty.expected ⟨.established, .undetermined, .established⟩ = .negated ∧
    art70LiquidationGroupDuty.expected ⟨.negated, .undetermined, .undetermined⟩ = .negated := by
  decide

/-- 第70条第2款。无特别规定时执行机构或决策机构成员属于默认清算义务人。适用特别规定时只排除本条默认认定路径，实际人选另查。 -/
@[legal_model] structure DefaultLiquidatorFacts where
  /-- 系执行机构成员。 -/
  executive : FactStatus
  /-- 系决策机构成员。 -/
  decisionMaker : FactStatus
  /-- 法律或行政法规另有清算义务人规定。 -/
  specialRule : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art70DefaultLiquidator :
    LegalModel (DefaultLiquidatorFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 70 "2"
       "法人的董事、理事等执行机构或者决策机构的成员为清算义务人。法律、行政法规另有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "无特别规定时执行机构或决策机构成员属于默认清算义务人。"
     scopeNote := "适用特别规定时只排除本条默认认定路径，实际人选另查。"
     externalFacts := ["系执行机构成员", "系决策机构成员", "法律或行政法规另有清算义务人规定"] },
   fun f =>
     (f.executive.or f.decisionMaker).and f.specialRule.not⟩

theorem art70_default_liquidator_established_iff (f : DefaultLiquidatorFacts) :
    art70DefaultLiquidator.expected f = .established ↔
      (f.executive = .established ∨ f.decisionMaker = .established) ∧ f.specialRule =
      .negated := by
  unfold art70DefaultLiquidator
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
      FactStatus.not_eq_established_iff]

theorem art70_default_liquidator_negated_iff (f : DefaultLiquidatorFacts) :
    art70DefaultLiquidator.expected f = .negated ↔
      (f.executive = .negated ∧ f.decisionMaker = .negated) ∨ f.specialRule = .established := by
  unfold art70DefaultLiquidator
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
      FactStatus.not_eq_negated_iff]

example :
    art70DefaultLiquidator.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art70DefaultLiquidator.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art70DefaultLiquidator.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art70DefaultLiquidator.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art70DefaultLiquidator.expected ⟨.negated, .negated, .negated⟩ = .negated := by
  decide

/-- 第70条第3款。清算义务人未及时履职并因此造成损害时承担民事责任。应先确定义务主体，损害与迟延须有因果关系。 -/
@[legal_model] structure LiquidatorLiabilityFacts where
  /-- 该人负有本案清算义务。 -/
  dutyHolder : FactStatus
  /-- 未及时履行义务。 -/
  delayed : FactStatus
  /-- 有损害。 -/
  damage : FactStatus
  /-- 该损害由上述迟延造成。 -/
  causedByDelay : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art70LiquidatorLiability :
    LegalModel (LiquidatorLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 70 "3"
       "清算义务人未及时履行清算义务，造成损害的，应当承担民事责任；主管机关或者利害关系人可以申请人民法院指定有关人员组成清算组进行清算。"
     methods := [.literal]
     conclusion := "清算义务人未及时履职并因此造成损害时承担民事责任。"
     scopeNote := "应先确定义务主体，损害与迟延须有因果关系。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 70 "1"
       "法人解散的，除合并或者分立的情形外，清算义务人应当及时组成清算组进行清算。",
        .relatedProvision, "应先确定义务主体，损害与迟延须有因果关系。"⟩]
     externalFacts := ["该人负有本案清算义务", "未及时履行义务", "有损害", "该损害由上述迟延造成"] },
   fun f =>
     ((f.dutyHolder.and f.delayed).and f.damage).and f.causedByDelay⟩

theorem art70_liquidator_liability_established_iff (f : LiquidatorLiabilityFacts) :
    art70LiquidatorLiability.expected f = .established ↔
      ((f.dutyHolder = .established ∧ f.delayed = .established) ∧ f.damage = .established) ∧
      f.causedByDelay = .established := by
  unfold art70LiquidatorLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art70_liquidator_liability_negated_iff (f : LiquidatorLiabilityFacts) :
    art70LiquidatorLiability.expected f = .negated ↔
      ((f.dutyHolder = .negated ∨ f.delayed = .negated) ∨ f.damage = .negated) ∨
      f.causedByDelay = .negated := by
  unfold art70LiquidatorLiability
  simp only [FactStatus.and_eq_negated_iff]

example :
    art70LiquidatorLiability.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art70LiquidatorLiability.expected ⟨.established, .established, .established, .undetermined⟩ = .undetermined ∧
    art70LiquidatorLiability.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art70LiquidatorLiability.expected ⟨.established, .established, .negated, .undetermined⟩ = .negated ∧
    art70LiquidatorLiability.expected ⟨.negated, .established, .established, .undetermined⟩ = .negated := by
  decide

/-- 第70条第3款。主管机关或利害关系人在清算义务人迟延履职时可以申请法院指定人员组建清算组。按本款分句单独核对申请，不另要求证明损害，未判断法院准许结果。 -/
@[legal_model] structure SeekJudicialAppointmentFacts where
  /-- 申请人是主管机关。 -/
  authority : FactStatus
  /-- 申请人是利害关系人。 -/
  interested : FactStatus
  /-- 清算义务人未及时履行义务。 -/
  overdue : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art70SeekJudicialAppointment :
    LegalModel (SeekJudicialAppointmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 70 "3"
       "清算义务人未及时履行清算义务，造成损害的，应当承担民事责任；主管机关或者利害关系人可以申请人民法院指定有关人员组成清算组进行清算。"
     methods := [.literal]
     conclusion := "主管机关或利害关系人在清算义务人迟延履职时可以申请法院指定人员组建清算组。"
     scopeNote := "按本款分句单独核对申请，不另要求证明损害，未判断法院准许结果。"
     externalFacts := ["申请人是主管机关", "申请人是利害关系人", "清算义务人未及时履行义务"] },
   fun f =>
     (f.authority.or f.interested).and f.overdue⟩

theorem art70_seek_judicial_appointment_established_iff (f : SeekJudicialAppointmentFacts) :
    art70SeekJudicialAppointment.expected f = .established ↔
      (f.authority = .established ∨ f.interested = .established) ∧ f.overdue = .established := by
  unfold art70SeekJudicialAppointment
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art70_seek_judicial_appointment_negated_iff (f : SeekJudicialAppointmentFacts) :
    art70SeekJudicialAppointment.expected f = .negated ↔
      (f.authority = .negated ∧ f.interested = .negated) ∨ f.overdue = .negated := by
  unfold art70SeekJudicialAppointment
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art70SeekJudicialAppointment.expected ⟨.established, .negated, .established⟩ = .established ∧
    art70SeekJudicialAppointment.expected ⟨.negated, .established, .established⟩ = .established ∧
    art70SeekJudicialAppointment.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art70SeekJudicialAppointment.expected ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art70SeekJudicialAppointment.expected ⟨.established, .established, .negated⟩ = .negated := by
  decide

/-- 第71条。清算程序或清算组职权没有相应法律规定时参照公司法律。仅就指定事项判断参照入口，不直接适用具体公司规则。 -/
@[legal_model] structure CompanyLawReferenceFacts where
  /-- 待决事项属于清算程序或清算组职权。 -/
  inScope : FactStatus
  /-- 有关法律已规定该事项。 -/
  statutoryRule : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art71CompanyLawReference :
    LegalModel (CompanyLawReferenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 71 "1"
       "法人的清算程序和清算组职权，依照有关法律的规定；没有规定的，参照适用公司法律的有关规定。"
     methods := [.literal]
     conclusion := "清算程序或清算组职权没有相应法律规定时参照公司法律。"
     scopeNote := "仅就指定事项判断参照入口，不直接适用具体公司规则。"
     externalFacts := ["待决事项属于清算程序或清算组职权", "有关法律已规定该事项"] },
   fun f =>
     f.inScope.and f.statutoryRule.not⟩

theorem art71_company_law_reference_established_iff (f : CompanyLawReferenceFacts) :
    art71CompanyLawReference.expected f = .established ↔
      f.inScope = .established ∧ f.statutoryRule = .negated := by
  unfold art71CompanyLawReference
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art71_company_law_reference_negated_iff (f : CompanyLawReferenceFacts) :
    art71CompanyLawReference.expected f = .negated ↔
      f.inScope = .negated ∨ f.statutoryRule = .established := by
  unfold art71CompanyLawReference
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

example :
    art71CompanyLawReference.expected ⟨.established, .negated⟩ = .established ∧
    art71CompanyLawReference.expected ⟨.established, .established⟩ = .negated ∧
    art71CompanyLawReference.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art71CompanyLawReference.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-- 第72条。法人在清算期间存续，但不得从事与清算无关的活动。输出判断本款禁止是否适用于所核活动，不判断交易效力。 -/
@[legal_model] structure UnrelatedActivityFacts where
  /-- 处于清算期间。 -/
  duringLiquidation : FactStatus
  /-- 所核活动与清算有关。 -/
  related : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72UnrelatedActivity :
    LegalModel (UnrelatedActivityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 72 "1"
       "清算期间法人存续，但是不得从事与清算无关的活动。"
     methods := [.literal]
     conclusion := "法人在清算期间存续，但不得从事与清算无关的活动。"
     scopeNote := "输出判断本款禁止是否适用于所核活动，不判断交易效力。"
     externalFacts := ["处于清算期间", "所核活动与清算有关"] },
   fun f =>
     f.duringLiquidation.and f.related.not⟩

theorem art72_unrelated_activity_established_iff (f : UnrelatedActivityFacts) :
    art72UnrelatedActivity.expected f = .established ↔
      f.duringLiquidation = .established ∧ f.related = .negated := by
  unfold art72UnrelatedActivity
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art72_unrelated_activity_negated_iff (f : UnrelatedActivityFacts) :
    art72UnrelatedActivity.expected f = .negated ↔
      f.duringLiquidation = .negated ∨ f.related = .established := by
  unfold art72UnrelatedActivity
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

example :
    art72UnrelatedActivity.expected ⟨.established, .negated⟩ = .established ∧
    art72UnrelatedActivity.expected ⟨.established, .established⟩ = .negated ∧
    art72UnrelatedActivity.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art72UnrelatedActivity.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-- 第72条第2款。清算后有剩余财产且法律无特别规定时，依章程或权力机构决议处理。仅核一般依据，公益目的非营利法人等特别规则仍须适用。 -/
@[legal_model] structure ResidualDefaultFacts where
  /-- 已经清算。 -/
  afterLiquidation : FactStatus
  /-- 有剩余财产。 -/
  residual : FactStatus
  /-- 按章程处理。 -/
  charter : FactStatus
  /-- 按权力机构决议处理。 -/
  resolution : FactStatus
  /-- 法律另有处理规定。 -/
  specialLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72ResidualDefault :
    LegalModel (ResidualDefaultFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 72 "2"
       "法人清算后的剩余财产，按照法人章程的规定或者法人权力机构的决议处理。法律另有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "清算后有剩余财产且法律无特别规定时，依章程或权力机构决议处理。"
     scopeNote := "仅核一般依据，公益目的非营利法人等特别规则仍须适用。"
     externalFacts := ["已经清算", "有剩余财产", "按章程处理", "按权力机构决议处理", "法律另有处理规定"] },
   fun f =>
     ((f.afterLiquidation.and f.residual).and (f.charter.or f.resolution)).and
       f.specialLaw.not⟩

theorem art72_residual_default_established_iff (f : ResidualDefaultFacts) :
    art72ResidualDefault.expected f = .established ↔
      ((f.afterLiquidation = .established ∧ f.residual = .established) ∧ (f.charter =
      .established ∨ f.resolution = .established)) ∧ f.specialLaw = .negated := by
  unfold art72ResidualDefault
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
      FactStatus.not_eq_established_iff]

theorem art72_residual_default_negated_iff (f : ResidualDefaultFacts) :
    art72ResidualDefault.expected f = .negated ↔
      ((f.afterLiquidation = .negated ∨ f.residual = .negated) ∨ (f.charter = .negated ∧
      f.resolution = .negated)) ∨ f.specialLaw = .established := by
  unfold art72ResidualDefault
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
      FactStatus.not_eq_negated_iff]

example :
    art72ResidualDefault.expected ⟨.established, .established, .established, .negated, .negated⟩ = .established ∧
    art72ResidualDefault.expected ⟨.established, .established, .negated, .established, .negated⟩ = .established ∧
    art72ResidualDefault.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art72ResidualDefault.expected ⟨.established, .established, .negated, .undetermined, .negated⟩ = .undetermined ∧
    art72ResidualDefault.expected ⟨.established, .negated, .negated, .undetermined, .undetermined⟩ = .negated := by
  decide

/-- 第72条第3款。清算结束且已注销或依法免登记时满足本款终止时点条件。以成立的终止事由和适用的批准要件均已具备为前提，免登记时不要求注销。 -/
@[legal_model] structure CompletionRouteFacts where
  /-- 清算已经结束。 -/
  finished : FactStatus
  /-- 依法不需要办理法人登记。 -/
  registrationExempt : FactStatus
  /-- 已完成法人注销登记。 -/
  cancelled : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72CompletionRoute :
    LegalModel (CompletionRouteFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 72 "3"
       "清算结束并完成法人注销登记时，法人终止；依法不需要办理法人登记的，清算结束时，法人终止。"
     methods := [.literal]
     conclusion := "清算结束且已注销或依法免登记时满足本款终止时点条件。"
     scopeNote := "以成立的终止事由和适用的批准要件均已具备为前提，免登记时不要求注销。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 68 "2"
       "法人终止，法律、行政法规规定须经有关机关批准的，依照其规定。",
        .relatedProvision, "以成立的终止事由和适用的批准要件均已具备为前提，免登记时不要求注销。"⟩]
     externalFacts := ["清算已经结束", "依法不需要办理法人登记", "已完成法人注销登记"] },
   fun f =>
     f.finished.and (f.registrationExempt.or f.cancelled)⟩

theorem art72_completion_route_established_iff (f : CompletionRouteFacts) :
    art72CompletionRoute.expected f = .established ↔
      f.finished = .established ∧ (f.registrationExempt = .established ∨ f.cancelled =
      .established) := by
  unfold art72CompletionRoute
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art72_completion_route_negated_iff (f : CompletionRouteFacts) :
    art72CompletionRoute.expected f = .negated ↔
      f.finished = .negated ∨ (f.registrationExempt = .negated ∧ f.cancelled = .negated) := by
  unfold art72CompletionRoute
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art72CompletionRoute.expected ⟨.established, .established, .negated⟩ = .established ∧
    art72CompletionRoute.expected ⟨.established, .negated, .established⟩ = .established ∧
    art72CompletionRoute.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art72CompletionRoute.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art72CompletionRoute.expected ⟨.negated, .established, .established⟩ = .negated := by
  decide

/-- 第73条。破产终止路径须有破产宣告、依法完成破产清算及注销登记。假定适用的批准要件已具备，受理破产申请不能替代破产宣告。 -/
@[legal_model] structure BankruptcyEndFacts where
  /-- 已被宣告破产。 -/
  declared : FactStatus
  /-- 已依法完成破产清算。 -/
  bankruptcyLiquidated : FactStatus
  /-- 已完成法人注销登记。 -/
  cancelled : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art73BankruptcyEnd :
    LegalModel (BankruptcyEndFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 73 "1"
       "法人被宣告破产的，依法进行破产清算并完成法人注销登记时，法人终止。"
     methods := [.literal]
     conclusion := "破产终止路径须有破产宣告、依法完成破产清算及注销登记。"
     scopeNote := "假定适用的批准要件已具备，受理破产申请不能替代破产宣告。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 68 "2"
       "法人终止，法律、行政法规规定须经有关机关批准的，依照其规定。",
        .relatedProvision, "假定适用的批准要件已具备，受理破产申请不能替代破产宣告。"⟩]
     externalFacts := ["已被宣告破产", "已依法完成破产清算", "已完成法人注销登记"] },
   fun f =>
     (f.declared.and f.bankruptcyLiquidated).and f.cancelled⟩

theorem art73_bankruptcy_end_established_iff (f : BankruptcyEndFacts) :
    art73BankruptcyEnd.expected f = .established ↔
      (f.declared = .established ∧ f.bankruptcyLiquidated = .established) ∧ f.cancelled =
      .established := by
  unfold art73BankruptcyEnd
  simp only [FactStatus.and_eq_established_iff]

theorem art73_bankruptcy_end_negated_iff (f : BankruptcyEndFacts) :
    art73BankruptcyEnd.expected f = .negated ↔
      (f.declared = .negated ∨ f.bankruptcyLiquidated = .negated) ∨ f.cancelled = .negated := by
  unfold art73BankruptcyEnd
  simp only [FactStatus.and_eq_negated_iff]

example :
    art73BankruptcyEnd.expected ⟨.established, .established, .established⟩ = .established ∧
    art73BankruptcyEnd.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art73BankruptcyEnd.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art73BankruptcyEnd.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art73BankruptcyEnd.expected ⟨.negated, .established, .established⟩ = .negated := by
  decide

-- 分开检查各模型的主引条款和辅助条款，避免数值逻辑正确但引文错位。
example :
    [art68RegisteredTermination.reading,
     art69DissolutionGround.reading,
     art70LiquidationGroupDuty.reading,
     art70DefaultLiquidator.reading,
     art70LiquidatorLiability.reading,
     art70SeekJudicialAppointment.reading,
     art71CompanyLawReference.reading,
     art72UnrelatedActivity.reading,
     art72ResidualDefault.reading,
     art72CompletionRoute.reading,
     art73BankruptcyEnd.reading].map
      (fun r => ((r.source.provision.article.base, r.source.provision.paragraph),
        r.supporting.map (fun s => (s.source.provision.article.base, s.source.provision.paragraph)))) =
      [((68, "1"), [(68, "2"), (72, "3")]),
       ((69, "1"), []),
       ((70, "1"), []),
       ((70, "2"), []),
       ((70, "3"), [(70, "1")]),
       ((70, "3"), []),
       ((71, "1"), []),
       ((72, "1"), []),
       ((72, "2"), []),
       ((72, "3"), [(68, "2")]),
       ((73, "1"), [(68, "2")])] := rfl

/-! ## 原文词项与法律概念

词表与判断函数共享同一版次、条款和辅助引文。词项仅表示列出的概念，
次序不表示法律优先级，未列举的情形不能据此推定为排除。每一词表单独检验原文与解码。 -/

/-- 第68条，终止事由。 -/
@[legal_model, legal_non_action] inductive EndGround where
  | dissolution | bankruptcy | other
  deriving DecidableEq, Repr

@[legal_model] def art68EndGroundTerms : LegalModel (List EndGround) :=
  ⟨{ art68RegisteredTermination.reading with
     conclusion := "区分终止事由。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.dissolution, .bankruptcy, .other]⟩

@[legal_model] def art68EndGroundTermsMap :
    LegalModel.EnumerationMapping art68EndGroundTerms :=
  { entries :=
      [("法人解散", [.dissolution]),
       ("法人被宣告破产", [.bankruptcy]),
       ("法律规定的其他原因", [.other])] }

example :
    art68EndGroundTermsMap.decode "法人解散" = some [.dissolution] ∧
    art68EndGroundTermsMap.decode "法人被宣告破产" = some [.bankruptcy] ∧
    art68EndGroundTermsMap.decode "法律规定的其他原因" = some [.other] := by
  decide

/-- 第69条，解散情形。 -/
@[legal_model, legal_non_action] inductive DissolutionEvent where
  | charter | resolution | reorganization | publicOrder | other
  deriving DecidableEq, Repr

@[legal_model] def art69DissolutionEventTerms : LegalModel (List DissolutionEvent) :=
  ⟨{ art69DissolutionGround.reading with
     conclusion := "区分解散情形。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.charter, .resolution, .reorganization, .publicOrder, .other]⟩

@[legal_model] def art69DissolutionEventTermsMap :
    LegalModel.EnumerationMapping art69DissolutionEventTerms :=
  { entries :=
      [("法人章程规定的存续期间届满或者法人章程规定的其他解散事由出现", [.charter]),
       ("法人的权力机构决议解散", [.resolution]),
       ("因法人合并或者分立需要解散", [.reorganization]),
       ("法人依法被吊销营业执照、登记证书，被责令关闭或者被撤销", [.publicOrder]),
       ("法律规定的其他情形", [.other])] }

example :
    art69DissolutionEventTermsMap.decode "法人章程规定的存续期间届满或者法人章程规定的其他解散事由出现" = some [.charter] ∧
    art69DissolutionEventTermsMap.decode "法人的权力机构决议解散" = some [.resolution] ∧
    art69DissolutionEventTermsMap.decode "因法人合并或者分立需要解散" = some [.reorganization] ∧
    art69DissolutionEventTermsMap.decode "法人依法被吊销营业执照、登记证书，被责令关闭或者被撤销" = some [.publicOrder] ∧
    art69DissolutionEventTermsMap.decode "法律规定的其他情形" = some [.other] := by
  decide

/-- 第70条，解散后组建清算组义务的例外。 -/
@[legal_model, legal_non_action] inductive LiquidationExclusion where
  | merger | division
  deriving DecidableEq, Repr

@[legal_model] def art70LiquidationExclusionTerms : LegalModel (List LiquidationExclusion) :=
  ⟨{ art70LiquidationGroupDuty.reading with
     conclusion := "区分解散后组建清算组义务的例外。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.merger, .division]⟩

@[legal_model] def art70LiquidationExclusionTermsMap :
    LegalModel.EnumerationMapping art70LiquidationExclusionTerms :=
  { entries :=
      [("合并", [.merger]),
       ("分立", [.division])] }

example :
    art70LiquidationExclusionTermsMap.decode "合并" = some [.merger] ∧
    art70LiquidationExclusionTermsMap.decode "分立" = some [.division] := by
  decide

/-- 第70条第2款，默认清算义务人所属的机构。 -/
@[legal_model, legal_non_action] inductive OrganKind where
  | executive | decision
  deriving DecidableEq, Repr

@[legal_model] def art70OrganKindTerms : LegalModel (List OrganKind) :=
  ⟨{ art70DefaultLiquidator.reading with
     conclusion := "区分默认清算义务人所属的机构。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.executive, .decision]⟩

@[legal_model] def art70OrganKindTermsMap :
    LegalModel.EnumerationMapping art70OrganKindTerms :=
  { entries :=
      [("执行机构", [.executive]),
       ("决策机构", [.decision])] }

example :
    art70OrganKindTermsMap.decode "执行机构" = some [.executive] ∧
    art70OrganKindTermsMap.decode "决策机构" = some [.decision] := by
  decide

/-- 第70条第3款，申请法院指定清算组人员的主体。 -/
@[legal_model, legal_non_action] inductive JudicialApplicant where
  | authority | interested
  deriving DecidableEq, Repr

@[legal_model] def art70JudicialApplicantTerms : LegalModel (List JudicialApplicant) :=
  ⟨{ art70LiquidatorLiability.reading with
     conclusion := "区分申请法院指定清算组人员的主体。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.authority, .interested]⟩

@[legal_model] def art70JudicialApplicantTermsMap :
    LegalModel.EnumerationMapping art70JudicialApplicantTerms :=
  { entries :=
      [("主管机关", [.authority]),
       ("利害关系人", [.interested])] }

example :
    art70JudicialApplicantTermsMap.decode "主管机关" = some [.authority] ∧
    art70JudicialApplicantTermsMap.decode "利害关系人" = some [.interested] := by
  decide

/-- 第71条，参照公司法律的事项。 -/
@[legal_model, legal_non_action] inductive ReferenceIssue where
  | procedure | powers
  deriving DecidableEq, Repr

@[legal_model] def art71ReferenceIssueTerms : LegalModel (List ReferenceIssue) :=
  ⟨{ art71CompanyLawReference.reading with
     conclusion := "区分参照公司法律的事项。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.procedure, .powers]⟩

@[legal_model] def art71ReferenceIssueTermsMap :
    LegalModel.EnumerationMapping art71ReferenceIssueTerms :=
  { entries :=
      [("清算程序", [.procedure]),
       ("清算组职权", [.powers])] }

example :
    art71ReferenceIssueTermsMap.decode "清算程序" = some [.procedure] ∧
    art71ReferenceIssueTermsMap.decode "清算组职权" = some [.powers] := by
  decide

/-- 第72条，清算期间的存续状态与行为限制。 -/
@[legal_model, legal_non_action] inductive WindingConstraint where
  | survival | ban
  deriving DecidableEq, Repr

@[legal_model] def art72WindingConstraintTerms : LegalModel (List WindingConstraint) :=
  ⟨{ art72UnrelatedActivity.reading with
     conclusion := "区分清算期间的存续状态与行为限制。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.survival, .ban]⟩

@[legal_model] def art72WindingConstraintTermsMap :
    LegalModel.EnumerationMapping art72WindingConstraintTerms :=
  { entries :=
      [("清算期间法人存续", [.survival]),
       ("不得从事与清算无关的活动", [.ban])] }

example :
    art72WindingConstraintTermsMap.decode "清算期间法人存续" = some [.survival] ∧
    art72WindingConstraintTermsMap.decode "不得从事与清算无关的活动" = some [.ban] := by
  decide

/-- 第72条第2款，处理剩余财产的依据。 -/
@[legal_model, legal_non_action] inductive ResidualBasis where
  | charter | resolution | statute
  deriving DecidableEq, Repr

@[legal_model] def art72ResidualBasisTerms : LegalModel (List ResidualBasis) :=
  ⟨{ art72ResidualDefault.reading with
     conclusion := "区分处理剩余财产的依据。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.charter, .resolution, .statute]⟩

@[legal_model] def art72ResidualBasisTermsMap :
    LegalModel.EnumerationMapping art72ResidualBasisTerms :=
  { entries :=
      [("法人章程的规定", [.charter]),
       ("法人权力机构的决议", [.resolution]),
       ("法律另有规定", [.statute])] }

example :
    art72ResidualBasisTermsMap.decode "法人章程的规定" = some [.charter] ∧
    art72ResidualBasisTermsMap.decode "法人权力机构的决议" = some [.resolution] ∧
    art72ResidualBasisTermsMap.decode "法律另有规定" = some [.statute] := by
  decide

/-- 第72条第3款，区分登记与免登记的终止时点。 -/
@[legal_model, legal_non_action] inductive CompletionEvent where
  | registered | exempt
  deriving DecidableEq, Repr

@[legal_model] def art72CompletionEventTerms : LegalModel (List CompletionEvent) :=
  ⟨{ art72CompletionRoute.reading with
     conclusion := "区分区分登记与免登记的终止时点。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.registered, .exempt]⟩

@[legal_model] def art72CompletionEventTermsMap :
    LegalModel.EnumerationMapping art72CompletionEventTerms :=
  { entries :=
      [("清算结束并完成法人注销登记时", [.registered]),
       ("依法不需要办理法人登记的，清算结束时", [.exempt])] }

example :
    art72CompletionEventTermsMap.decode "清算结束并完成法人注销登记时" = some [.registered] ∧
    art72CompletionEventTermsMap.decode "依法不需要办理法人登记的，清算结束时" = some [.exempt] := by
  decide

/-- 第73条，破产终止的环节。 -/
@[legal_model, legal_non_action] inductive InsolvencyStep where
  | declaration | liquidation | cancellation
  deriving DecidableEq, Repr

@[legal_model] def art73InsolvencyStepTerms : LegalModel (List InsolvencyStep) :=
  ⟨{ art73BankruptcyEnd.reading with
     conclusion := "区分破产终止的环节。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.declaration, .liquidation, .cancellation]⟩

@[legal_model] def art73InsolvencyStepTermsMap :
    LegalModel.EnumerationMapping art73InsolvencyStepTerms :=
  { entries :=
      [("法人被宣告破产", [.declaration]),
       ("依法进行破产清算", [.liquidation]),
       ("完成法人注销登记", [.cancellation])] }

example :
    art73InsolvencyStepTermsMap.decode "法人被宣告破产" = some [.declaration] ∧
    art73InsolvencyStepTermsMap.decode "依法进行破产清算" = some [.liquidation] ∧
    art73InsolvencyStepTermsMap.decode "完成法人注销登记" = some [.cancellation] := by
  decide

end CnLaw.Semantics.CivilCommercial.LegalPersonLiquidation
