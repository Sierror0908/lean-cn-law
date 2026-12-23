import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领海及毗连区法》外国船舶通过领海
1992-02-25 通过、公布并施行。依次核验第六条、第八条、第十条。
以下均针对同一艘外国船舶。进入、通过均指中华人民共和国领海。
三值分别表示本条要件成立、被否定、尚未核定；否定不排除其他法源。
法源 https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019569.shtml
-/

namespace CnLaw.Semantics.TerritorialSea.Passage
open CnLaw CnLaw.Organization

/-! ## 第六条：权利主体和进入审批分别判断 -/

/-- 是否属于第一款权利主体。无害性及依法通过的具体条件仍需另核。 -/
@[legal_model] def rightHolder (military : FactStatus) : FactStatus :=
  military.not

@[legal_model] def rightReading : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := {
       provision := ⟨.registered "cn_02_022", "1992-02-25", .ordinary 6, "1"⟩
       quotation := "外国非军用船舶，享有依法无害通过中华人民共和国领海的权利。" }
     methods := [.literal]
     conclusion := "非军用限定权利主体，政府所有本身不排除非军用身份。"
     scopeNote := "仅判断依法无害通过权的主体范围，不许可具体航次。"
     externalFacts := ["外国船舶的军用属性。"] }, rightHolder⟩

/-- 拟进入或已进入时是否须经中国政府批准，不表示已获批准。 -/
@[legal_model] def approvalRequired (military entering : FactStatus) : FactStatus :=
  military.and entering

@[legal_model] def approvalReading : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := {
       provision := ⟨.registered "cn_02_022", "1992-02-25", .ordinary 6, "2"⟩
       quotation := "外国军用船舶进入中华人民共和国领海，须经中华人民共和国政府批准。" }
     methods := [.literal]
     conclusion := "军用属性与进入行为共同触发政府批准要求，无须先认定通过是否无害。"
     scopeNote := "仅核本款审批要求。"
     externalFacts := ["外国船舶军用属性及进入事实或计划。"] }, approvalRequired⟩

/-- 未核定军用属性时不能默认享有该权利，也不能推定须经批准。 -/
theorem entry_partition (m e : FactStatus) :
    (rightHolder m = .established ↔ m = .negated) ∧
    (approvalRequired m e = .established ↔ m = .established ∧ e = .established) ∧
    (m = .undetermined → rightHolder m = .undetermined ∧
      (e ≠ .negated → approvalRequired m e = .undetermined)) := by
  cases m <;> cases e <;> decide

/-! ## 第八条第二款：两项特别义务 -/

/-- 动力与三类载运事实可重叠。任一成立即满足船舶类别条件。 -/
@[legal_model] def specialDuty (passing nuclearPower nuclearCargo toxicCargo otherDanger : FactStatus) :
    FactStatus :=
  passing.and (nuclearPower.or (nuclearCargo.or (toxicCargo.or otherDanger)))

/-- 特别义务适用且至少一项未履行。无本款违反不能推出整体合法。 -/
@[legal_model] def specialBreach (duty certificates precautions : FactStatus) : FactStatus :=
  duty.and (certificates.and precautions).not

@[legal_model] def specialReading :=
  LegalModel.mk {
    source := {
      provision := ⟨.registered "cn_02_022", "1992-02-25", .ordinary 8, "2"⟩
      quotation := "外国核动力船舶和载运核物质、有毒物质或者其他危险物质的船舶通过中华人民共和国领海，必须持有有关证书，并采取特别预防措施。" }
    methods := [.literal]
    conclusion := "并列船类各自适用；持证与特别预防须同时履行，缺一即违反本款。"
    scopeNote := "限外国船舶通过领海，不从本款直接推定非无害通过。"
    assumptions := ["违反判断的首参取同一航次的特别义务适用结果。"]
    externalFacts := ["通过、核动力、三类载运情况、有关证书持有及特别预防措施采取情况。"]
  } (specialDuty, specialBreach)

@[legal_auxiliary "三值逻辑辅助引理，不涉及具体法律判断"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 无须同时具有核动力和危险载运；单独的其他危险物质也在范围内。 -/
theorem specialDuty_iff (p n c t o : FactStatus) :
    specialDuty p n c t o = .established ↔ p = .established ∧
      (n = .established ∨ c = .established ∨ t = .established ∨ o = .established) := by
  simp only [specialDuty, FactStatus.and_eq_established_iff, or_established]

/-- 仅在已确认适用时，一项未履行即足够；另一项未核不会抹去已知违反。 -/
theorem specialBreach_iff (d c s : FactStatus) :
    (specialBreach d c s = .established ↔
      d = .established ∧ (c = .negated ∨ s = .negated)) ∧
    (specialBreach d c s = .negated ↔
      d = .negated ∨ (c = .established ∧ s = .established)) := by
  cases d <;> cases c <;> cases s <;> decide

/-! ## 第十条：责令立即离开领海的权限与船旗国国际责任 -/

/-- 政府船舶的用途限定只作用于第二类主体。违法指通过时违反中国法律、法规。 -/
@[legal_model] def mayOrderExit (military government noncommercial passing violation : FactStatus) :
    FactStatus :=
  (military.or (government.and noncommercial)).and (passing.and violation)

/-- 首参为同一事件的责令离开权成立状态，不要求已下令；次参含因果关系。 -/
@[legal_model] def flagResponsibility (exitPower causedLossOrDamage : FactStatus) : FactStatus :=
  exitPower.and causedLossOrDamage

@[legal_model] def consequencesReading :=
  LegalModel.mk {
    source := {
      provision := ⟨.registered "cn_02_022", "1992-02-25", .ordinary 10, "1"⟩
      quotation := "外国军用船舶或者用于非商业目的的外国政府船舶在通过中华人民共和国领海时，违反中华人民共和国法律、法规的，中华人民共和国有关主管机关有权令其立即离开领海，对所造成的损失或者损害，船旗国应当负国际责任。" }
    methods := [.literal]
    conclusion := "两类船舶通过时违法即生有关主管机关的责令权；所造成的损失或损害另为船旗国国际责任要件。"
    scopeNote := "有权不推出必须下令；不计算责任数额或推定主管机关身份。"
    assumptions := ["以责令权的共同要件复用主体、通过及违法事实。"]
    externalFacts := ["军用、政府船舶及非商业用途、通过时违法、所致损失或损害。"]
  } (mayOrderExit, flagResponsibility)

theorem mayOrderExit_iff (m g n p v : FactStatus) :
    mayOrderExit m g n p v = .established ↔
      (m = .established ∨ (g = .established ∧ n = .established)) ∧
      p = .established ∧ v = .established := by
  simp only [mayOrderExit, FactStatus.and_eq_established_iff, or_established]

/-- 同一违法航次，即使未核定损害也可区分两项效果。 -/
theorem flagResponsibility_iff (m g n p v h : FactStatus) :
    flagResponsibility (mayOrderExit m g n p v) h = .established ↔
      ((m = .established ∨ (g = .established ∧ n = .established)) ∧
       p = .established ∧ v = .established) ∧ h = .established := by
  rw [flagResponsibility, FactStatus.and_eq_established_iff, mayOrderExit_iff]

/-- 第八条第二款已证违反即为一项违法依据，未证违反时仍须考虑其他违法。 -/
theorem specialBreach_exit (m g n p power c t o cert prec other : FactStatus) :
    mayOrderExit m g n p
      ((specialBreach (specialDuty p power c t o) cert prec).or other) = .established ↔
    (m = .established ∨ (g = .established ∧ n = .established)) ∧
    p = .established ∧
    (((p = .established ∧ (power = .established ∨ c = .established ∨ t = .established ∨ o = .established)) ∧
      (cert = .negated ∨ prec = .negated)) ∨ other = .established) := by
  simp only [mayOrderExit_iff, or_established, (specialBreach_iff _ _ _).1, specialDuty_iff]

/-- 船类、违法和通过均已核定时，损害事实的三种状态原样保留。 -/
theorem harm_status (g n h : FactStatus) :
    flagResponsibility (mayOrderExit .established g n .established .established) h = h := by
  cases g <;> cases n <;> cases h <;> decide

/-- 合成对照：只载有毒物质、持证但缺预防；切换用途、损害或证据状态。 -/
example :
    specialBreach (specialDuty .established .negated .negated .established .negated)
      .established .negated = .established ∧
    specialBreach .established .established .established = .negated ∧
    specialBreach .established .established .undetermined = .undetermined ∧
    mayOrderExit .negated .established .negated .established .established = .negated ∧
    mayOrderExit .negated .established .established .established .established = .established ∧
    flagResponsibility .established .negated = .negated ∧
    flagResponsibility .established .undetermined = .undetermined ∧
    flagResponsibility .established .established = .established := by decide

/-! ## 逐条原文—规则机器核验对照 -/

@[legal_source] def art8p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_022", "1992-02-25", .ordinary 8, "1"⟩
  quotation := "外国船舶通过中华人民共和国领海，必须遵守中华人民共和国法律、法规，不得损害中华人民共和国的和平、安全和良好秩序。"

@[legal_source] def art8p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_022", "1992-02-25", .ordinary 8, "3"⟩
  quotation := "中华人民共和国政府有权采取一切必要措施，以防止和制止对领海的非无害通过。"

@[legal_source] def art8p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_022", "1992-02-25", .ordinary 8, "4"⟩
  quotation := "外国船舶违反中华人民共和国法律、法规的，由中华人民共和国有关机关依法处理。"

/-- 第六条、第八条、第十条各规范单元。 -/
@[legal_model, legal_non_action] inductive PassageRule where
  | nonMilitaryInnocentPassage
  | militaryEntryApproval
  | complyWithChineseLaw
  | specialCertificatesAndPrecautions
  | preventNonInnocentPassage
  | handleViolationsByLaw
  | orderImmediateExit
  | flagStateResponsibility
  deriving DecidableEq, Repr

@[legal_model] def art6p1Scope : LegalModel (List PassageRule) :=
  ⟨rightReading.reading, [.nonMilitaryInnocentPassage]⟩

@[legal_model] def art6p1Mapping : LegalModel.EnumerationMapping art6p1Scope :=
  art6p1Scope.mapSingle "外国非军用船舶，享有依法无害通过中华人民共和国领海的权利"

@[norm_projection] def art6p1Projection : LegalModel.EnumerationProjection art6p1Scope :=
  art6p1Mapping.statement .right "外国非军用船舶"
    (decode := art6p1Mapping.decodeWrapped "外国非军用船舶，")

@[legal_model] def art6p2Scope : LegalModel (List PassageRule) :=
  ⟨approvalReading.reading, [.militaryEntryApproval]⟩

@[legal_model] def art6p2Mapping : LegalModel.EnumerationMapping art6p2Scope :=
  art6p2Scope.mapSingle "外国军用船舶进入中华人民共和国领海，须经中华人民共和国政府批准"

@[norm_projection] def art6p2Projection : LegalModel.EnumerationProjection art6p2Scope :=
  art6p2Mapping.statement .duty "外国军用船舶"
    (decode := art6p2Mapping.decodeExact
      "进入中华人民共和国领海须经中华人民共和国政府批准"
      "外国军用船舶进入中华人民共和国领海，须经中华人民共和国政府批准")
    (prerequisites := ["进入中华人民共和国领海"])

@[legal_model] def art8p1Scope : LegalModel (List PassageRule) :=
  art8p1.literalModel
    "外国船舶通过领海须遵守中国法律、法规，并不得损害中国的和平、安全和良好秩序。"
    "对应第八条第一款一般义务，不单独判断具体航次是否无害。"
    [.complyWithChineseLaw]
    (externalFacts := ["外国船舶是否通过领海及其行为是否符合中国法律、法规。"])

@[legal_model] def art8p1Mapping : LegalModel.EnumerationMapping art8p1Scope :=
  art8p1Scope.mapSingle "外国船舶通过中华人民共和国领海，必须遵守中华人民共和国法律、法规，不得损害中华人民共和国的和平、安全和良好秩序"

@[norm_projection] def art8p1Projection : LegalModel.EnumerationProjection art8p1Scope :=
  art8p1Mapping.statement .duty "外国船舶"
    (decode := art8p1Mapping.decodeWrapped "外国船舶")
    (prerequisites := ["通过中华人民共和国领海"])

@[legal_model] def art8p2Scope : LegalModel (List PassageRule) :=
  ⟨specialReading.reading, [.specialCertificatesAndPrecautions]⟩

@[legal_model] def art8p2Mapping : LegalModel.EnumerationMapping art8p2Scope :=
  art8p2Scope.mapSingle "外国核动力船舶和载运核物质、有毒物质或者其他危险物质的船舶通过中华人民共和国领海，必须持有有关证书，并采取特别预防措施"

@[norm_projection] def art8p2Projection : LegalModel.EnumerationProjection art8p2Scope :=
  art8p2Mapping.statement .duty "外国核动力船舶和载运核物质、有毒物质或者其他危险物质的船舶"
    (decode := art8p2Mapping.decodeWrapped "外国核动力船舶和载运核物质、有毒物质或者其他危险物质的船舶")
    (prerequisites := ["通过中华人民共和国领海"])

@[legal_model] def art8p3Scope : LegalModel (List PassageRule) :=
  art8p3.literalModel
    "中国政府有权采取一切必要措施防止和制止对领海的非无害通过。"
    "对应第八条第三款权限，有权不推出必须采取某项具体措施。"
    [.preventNonInnocentPassage]

@[legal_model] def art8p3Mapping : LegalModel.EnumerationMapping art8p3Scope :=
  art8p3Scope.mapSingle "中华人民共和国政府有权采取一切必要措施，以防止和制止对领海的非无害通过"

@[norm_projection] def art8p3Projection : LegalModel.EnumerationProjection art8p3Scope :=
  art8p3Mapping.statement .authority "中华人民共和国政府"
    (decode := art8p3Mapping.decodeWrapped "中华人民共和国政府")

@[legal_model] def art8p4Scope : LegalModel (List PassageRule) :=
  art8p4.literalModel
    "外国船舶违反中国法律、法规的，由中国有关机关依法处理。"
    "对应第八条第四款，不指定具体机关或处理方式。"
    [.handleViolationsByLaw]

@[legal_model] def art8p4Mapping : LegalModel.EnumerationMapping art8p4Scope :=
  art8p4Scope.mapSingle "外国船舶违反中华人民共和国法律、法规的，由中华人民共和国有关机关依法处理"

@[norm_projection] def art8p4Projection : LegalModel.EnumerationProjection art8p4Scope :=
  art8p4Mapping.statement .procedure "中华人民共和国有关机关"
    (decode := art8p4Mapping.decodeExact
      "对外国船舶违反中华人民共和国法律、法规的，依法处理"
      "外国船舶违反中华人民共和国法律、法规的，由中华人民共和国有关机关依法处理")
    (prerequisites := ["外国船舶违反中华人民共和国法律、法规"])

/-- 第十条前半句：有关主管机关的责令立即离开权。 -/
@[legal_model] def art10ExitScope : LegalModel (List PassageRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_022", "1992-02-25"⟩ (.ordinary 10) "1"
    "外国军用船舶或者用于非商业目的的外国政府船舶在通过中华人民共和国领海时，违反中华人民共和国法律、法规的，中华人民共和国有关主管机关有权令其立即离开领海").literalModel
    "两类船舶通过领海时违法，有关主管机关有权令其立即离开领海。"
    "对应第十条前半句，有权不推出必须下令。"
    [.orderImmediateExit]
    (supporting := [⟨consequencesReading.reading.source, .relatedProvision, "同条全句的责令权与船旗国责任。"⟩])

@[legal_model] def art10ExitMapping : LegalModel.EnumerationMapping art10ExitScope :=
  art10ExitScope.mapSingle "外国军用船舶或者用于非商业目的的外国政府船舶在通过中华人民共和国领海时，违反中华人民共和国法律、法规的，中华人民共和国有关主管机关有权令其立即离开领海"

@[norm_projection] def art10ExitProjection : LegalModel.EnumerationProjection art10ExitScope :=
  art10ExitMapping.statement .authority "中华人民共和国有关主管机关"
    (decode := art10ExitMapping.decodeExact
      "有权令外国军用船舶或者用于非商业目的的外国政府船舶立即离开领海"
      "外国军用船舶或者用于非商业目的的外国政府船舶在通过中华人民共和国领海时，违反中华人民共和国法律、法规的，中华人民共和国有关主管机关有权令其立即离开领海")
    (prerequisites := ["外国军用船舶或者用于非商业目的的外国政府船舶在通过中华人民共和国领海时，违反中华人民共和国法律、法规"])

/-- 第十条后半句：船旗国对所造成的损失或者损害负国际责任。 -/
@[legal_model] def art10ResponsibilityScope : LegalModel (List PassageRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_022", "1992-02-25"⟩ (.ordinary 10) "1"
    "对所造成的损失或者损害，船旗国应当负国际责任。").literalModel
    "两类船舶通过领海时违法所造成的损失或损害，由船旗国负国际责任。"
    "对应第十条后半句，不计算责任数额。"
    [.flagStateResponsibility]
    (supporting := [⟨consequencesReading.reading.source, .relatedProvision, "同条全句的责令权与船旗国责任。"⟩])

@[legal_model] def art10ResponsibilityMapping : LegalModel.EnumerationMapping art10ResponsibilityScope :=
  art10ResponsibilityScope.mapSingle "对所造成的损失或者损害，船旗国应当负国际责任"

@[norm_projection] def art10ResponsibilityProjection :
    LegalModel.EnumerationProjection art10ResponsibilityScope :=
  art10ResponsibilityMapping.statement .duty "船旗国"
    (decode := art10ResponsibilityMapping.decodeExact
      "对所造成的损失或者损害，应当负国际责任"
      "对所造成的损失或者损害，船旗国应当负国际责任")
    (prerequisites := ["外国军用船舶或者用于非商业目的的外国政府船舶在通过中华人民共和国领海时，违反中华人民共和国法律、法规"])

end CnLaw.Semantics.TerritorialSea.Passage
