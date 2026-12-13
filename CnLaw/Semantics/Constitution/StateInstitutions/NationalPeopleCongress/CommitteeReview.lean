import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.ListedPowers
import CnLaw.Semantics.Constitutional.Legislation.Conflict

/-!
# 形式化范围：宪法第67条第5、7、8项（2018年文本及2004年正文核对），计划预算调整与规范性文件撤销的各自条件。

## 审查批准与撤销的条件差异
第5项是闭会期间对计划、预算执行中必须进行的部分调整进行审查、批准，四项事实是不同条件而非任选。
第7项监督国务院的行政法规、决定和命令，抵触对象是宪法或法律；第8项监督省级国家权力机关的地方性法规和决议，
额外包括与行政法规相抵触。两个制定机关的文件类别与抵触事由不相同。
模型采用任一适用上位法抵触成立即可满足撤销事由的解释；没有抵触证据不能自动视为抵触或无抵触。
局部回归验证必要性未知、抵触未知均保留待定；真实 Norm 对照区分错误对象、上位法与条件作用域。
-/
namespace CnLaw.Semantics.Constitution.CommitteeReview

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.ListedPowers CnLaw.Semantics.Legislation

/-! ## 第5项：执行中必要的调整方案 -/


/-- 各项事实须对应同一份计划或预算调整方案。实际审查、批准及其法律效果另行核验。
recess、duringExecution、necessary、partialChange 是四个独立前提，分别对应闭会、执行期间、必要性和部分调整。仅当这些共同满足且机关、行为和对象相符，得到成立。 -/
@[legal_model] def adjustment (actor : OrgId) (action : Action) (subject : Subject)
    (recess duringExecution necessary partialChange : FactStatus) : FactStatus :=
  FactStatus.all [.ofBool (actor == npcscOrgId && (action == .examine || action == .approve) &&
    (subject == .developmentPlan || subject == .stateBudget)), recess, duringExecution, necessary, partialChange]

@[legal_source] def adjustmentSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（五）在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案；"

@[legal_model] def adjustmentBinding : LegalModel (OrgId → Action → Subject → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := adjustmentSource, methods := [.literal]
     conclusion := "闭会期间，审查和批准执行中必须进行的部分计划或预算调整。"
     scopeNote := "仅明列计划及预算，四项事实不可省略。"
     externalFacts := ["闭会、执行中、必要性与部分调整。"] }, adjustment⟩

-- 计划预算调整的必要性是独立前提；其它事实成立不能补足必要性证据缺失。
example : adjustment npcscOrgId .approve .stateBudget .established .established .undetermined .established = .undetermined := by decide

/-! ## 第7、8项：撤销权（共用模型、分别限定制定机关和上位法） -/


@[legal_model, legal_non_action] inductive Issuer where
  | stateCouncil | provincialLevelStatePowerOrgan | other
  deriving DecidableEq, Repr

/-- 第67条第7、8项不同制定机关的规范性文件类型；是否抵触上位法另有事实依据。 -/
@[legal_model, legal_non_action] inductive Instrument where
  | regulation (kind : Kind) | decision | order | resolution
  deriving DecidableEq, Repr

/-- 第67条第7、8项分别限定制定机关与文件类型。省级国家权力机关包括省、自治区、直辖市的国家权力机关。
列出每类文件的法定抵触依据，仅省级地方性法规和决议增加行政法规；其他不匹配文种返回空列表而非扩大撤销权。 -/
@[legal_model] def grounds : Issuer → Instrument → List Kind
  | .stateCouncil, .regulation .administrativeRegulation
  | .stateCouncil, .decision | .stateCouncil, .order => [.constitution,.law]
  | .provincialLevelStatePowerOrgan, .regulation .localRegulation
  | .provincialLevelStatePowerOrgan, .resolution => [.constitution,.law,.administrativeRegulation]
  | _, _ => []

/-- 抵触证据须关联同一文件与相应类别的适用上位法；任一项抵触成立即可满足该项事由。
conflict 逐项表示同一文件与适用上位法的抵触事实。由 foldl 计算析取，任一已成立抵触即可，均未查明则不能认定成立。 -/
@[legal_model] def revocation (actor : OrgId) (issuer : Issuer) (instrument : Instrument)
    (conflict : Kind → FactStatus) : FactStatus :=
  (FactStatus.ofBool (actor == npcscOrgId)).and
    ((grounds issuer instrument).foldl (fun found k => found.or (conflict k)) .negated)

@[legal_source] def councilRevocationSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（七）撤销国务院制定的同宪法、法律相抵触的行政法规、决定和命令；"

@[legal_model] def councilRevocationBinding : LegalModel (OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus) :=
  ⟨{ source := councilRevocationSource, methods := [.literal]
     conclusion := "国务院的行政法规、决定、命令同宪法或法律抵触时，属于本项撤销事由。"
     scopeNote := "仅国务院文种；不混入第八项地方性法规或决议。"
     externalFacts := ["同一文件及适用宪法、法律的抵触认定。"] }, revocation⟩

@[legal_source] def provincialRevocationSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（八）撤销省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议；"

@[legal_model] def provincialRevocationBinding : LegalModel (OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus) :=
  ⟨{ source := provincialRevocationSource, methods := [.literal]
     conclusion := "省级国家权力机关地方性法规、决议同宪法、法律或行政法规抵触时，属于本项撤销事由。"
     scopeNote := "仅省、自治区、直辖市国家权力机关及所列文种，任一抵触成立。"
     externalFacts := ["制定机关、文件性质及适用上位法抵触认定。"] }, revocation⟩

@[legal_model] def revocationGroundsBinding : LegalModel (Issuer → Instrument → List Kind) :=
  ⟨{ source := councilRevocationSource, methods := [.literal]
     conclusion := "两项具有不同制定机关、文种及可比较的上位法集合。"
     scopeNote := "类型表达两项文种的共同建模范围，不宣称每类文件在两项均适用。"
     supporting := [⟨provincialRevocationSource,.relatedProvision,"省级国家权力机关文种及上位法。"⟩] }, grounds⟩

/- other 表示已核实不属于第7或第8项的制定机关，不是明列主体。 -/
attribute [legal_auxiliary "两项法定制定机关范围外的分类"] Issuer.other

/-- 两项不同制定机关及各自明列文种分别保留原文依据。 -/
@[legal_model] def councilIssuerBinding : CnLaw.LegalModel (List Issuer) :=
  CnLaw.LegalModel.mk councilRevocationBinding.reading [.stateCouncil]

@[legal_model] def councilIssuerMapping : CnLaw.LegalModel.EnumerationMapping councilIssuerBinding :=
  { entries := [("国务院",[.stateCouncil])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def provincialIssuerBinding : CnLaw.LegalModel (List Issuer) :=
  CnLaw.LegalModel.mk provincialRevocationBinding.reading [.provincialLevelStatePowerOrgan]

@[legal_model] def provincialIssuerMapping : CnLaw.LegalModel.EnumerationMapping provincialIssuerBinding :=
  { entries := [("省、自治区、直辖市国家权力机关",[.provincialLevelStatePowerOrgan])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def councilInstrumentBinding : CnLaw.LegalModel (List Instrument) :=
  CnLaw.LegalModel.mk councilRevocationBinding.reading [.regulation .administrativeRegulation,.decision,.order]

@[legal_model] def councilInstrumentMapping : CnLaw.LegalModel.EnumerationMapping councilInstrumentBinding :=
  { entries := [("行政法规",[.regulation .administrativeRegulation]), ("决定",[.decision]), ("命令",[.order])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def provincialInstrumentBinding : CnLaw.LegalModel (List Instrument) :=
  CnLaw.LegalModel.mk provincialRevocationBinding.reading [.regulation .localRegulation,.resolution]

@[legal_model] def provincialInstrumentMapping : CnLaw.LegalModel.EnumerationMapping provincialInstrumentBinding :=
  { entries := [("地方性法规",[.regulation .localRegulation]), ("决议",[.resolution])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

-- 撤销国务院命令须有与适用上位法抵触的事由，未知抵触不等于无抵触。
example : revocation npcscOrgId .stateCouncil .order (fun _ => .undetermined) = .undetermined := by decide

end CnLaw.Semantics.Constitution.CommitteeReview
