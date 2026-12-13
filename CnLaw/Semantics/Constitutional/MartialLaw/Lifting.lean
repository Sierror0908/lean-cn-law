import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国戒严法》第3、12、17条：解除程序和临时征用的后续义务

1996年3月1日通过、公布并施行。原文 https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3512088.html
先按范围核对决定程序，再核对解除程序及其义务触发，最后区分实际解除、使用完毕与征用致损。
各结论仅就相应条款的要件而言，不认定具体行为的整体效力。
-/

namespace CnLaw.Semantics.Constitutional.MartialLaw
open CnLaw CnLaw.Organization

/-! ## 第3条：按地域选择须核对的机关行为 -/

@[legal_source] def nationalSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_028", "1996-03-01", ⟨3, 0⟩, "1"⟩
  quotation := "全国或者个别省、自治区、直辖市的戒严，由国务院提请全国人民代表大会常务委员会决定；中华人民共和国主席根据全国人民代表大会常务委员会的决定，发布戒严令。"

@[legal_source] def partialSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_028", "1996-03-01", ⟨3, 0⟩, "2"⟩
  quotation := "省、自治区、直辖市的范围内部分地区的戒严，由国务院决定，国务院总理发布戒严令。"

/-- 个别省、自治区、直辖市全域与其内部部分地区分列。 -/
@[legal_model] inductive Area where
  | nationwide | wholeProvincial | withinProvincial | unverified
  deriving DecidableEq, Repr

/-- 每次只核对同一事项的行为。发布事实包含与相应决定的关联。 -/
@[legal_model] structure Steps where
  councilReferral : FactStatus
  standingCommitteeDecision : FactStatus
  presidentialIssueOnDecision : FactStatus
  councilDecision : FactStatus
  premierIssue : FactStatus

@[legal_model] def procedure (area : Area) (s : Steps) : FactStatus :=
  match area with
  | .nationwide | .wholeProvincial =>
    FactStatus.all [s.councilReferral, s.standingCommitteeDecision, s.presidentialIssueOnDecision]
  | .withinProvincial => s.councilDecision.and s.premierIssue
  | .unverified => .undetermined

@[legal_model] def procedureBinding : LegalModel (Area → Steps → FactStatus) :=
  ⟨{ source := nationalSource, methods := [.literal]
     supporting := [⟨partialSource, .relatedProvision, "省级行政区域内部分地区适用第二款。"⟩]
     conclusion := "全国或个别省级行政区域全域须国务院提请、全国人大常委会决定、主席据此发布；省内部分地区须国务院决定、总理发布。"
     assumptions := ["未核定范围时不选择程序。各字段只记录本事项相应阶段的行为。"]
     externalFacts := ["地域归类、提请与决定的衔接、发布主体及所依据的决定。"]
     scopeNote := "仅核对本法列明的程序，不判断第2条实体条件或其他紧急状态制度。" }, procedure⟩

theorem procedure_iff (a : Area) (s : Steps) :
    procedure a s = .established ↔
      ((a = .nationwide ∨ a = .wholeProvincial) ∧ s.councilReferral = .established ∧
       s.standingCommitteeDecision = .established ∧ s.presidentialIssueOnDecision = .established) ∨
      (a = .withinProvincial ∧ s.councilDecision = .established ∧ s.premierIssue = .established) := by
  cases a <;> simp [procedure, FactStatus.all_eq_established_iff, FactStatus.and_eq_established_iff]

/-! ## 第12条：及时解除义务和解除程序相互独立 -/

@[legal_source] def liftingSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_028", "1996-03-01", ⟨12, 0⟩, "1"⟩
  quotation := "根据本法第二条规定实行戒严的紧急状态消除后，应当及时解除戒严。"

@[legal_source] def sameProcedureSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_028", "1996-03-01", ⟨12, 0⟩, "2"⟩
  quotation := "解除戒严的程序与决定戒严的程序相同。"

@[legal_model] def mustLift (imposedUnderArt2 emergencyEnded : FactStatus) : FactStatus :=
  imposedUnderArt2.and emergencyEnded

@[legal_model] def liftingProcedure (area : Area) (liftingSteps : Steps) : FactStatus :=
  procedure area liftingSteps

@[legal_model] def dutyBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := liftingSource, methods := [.literal]
     conclusion := "依第2条实行戒严且相应紧急状态消除，触发及时解除义务。"
     externalFacts := ["依第2条实行戒严及相应紧急状态消除的事实。"]
     scopeNote := "不量化及时，不从应当解除推出已经解除。" }, mustLift⟩

@[legal_model] def liftingBinding : LegalModel (Area → Steps → FactStatus) :=
  ⟨{ source := sameProcedureSource, methods := [.literal, .systematic]
     supporting := [⟨nationalSource, .relatedProvision, "全域程序。"⟩,
                    ⟨partialSource, .relatedProvision, "部分地区程序。"⟩]
     conclusion := "按第3条相应地域程序核对解除阶段的机关行为。"
     assumptions := ["程序相同按包括发布环节理解，解除阶段单独取证。"]
     externalFacts := ["所涉地域和解除阶段的提请、决定及发布事实。"]
     scopeNote := "不推定原决定的程序已经履行，也不以原决定材料替代解除材料。" }, liftingProcedure⟩

theorem mustLift_iff (i e : FactStatus) :
    mustLift i e = .established ↔ i = .established ∧ e = .established :=
  FactStatus.and_eq_established_iff i e

/-- 即使另一套机关行为齐备，也不能替代相应地域所需的解除程序。 -/
theorem lifting_routes (s : Steps) :
    (liftingProcedure .withinProvincial s = .established ↔
      s.councilDecision = .established ∧ s.premierIssue = .established) ∧
    (liftingProcedure .wholeProvincial s = .established ↔
      s.councilReferral = .established ∧ s.standingCommitteeDecision = .established ∧
      s.presidentialIssueOnDecision = .established) ∧
    liftingProcedure .unverified s = .undetermined := by
  simp [liftingProcedure, procedure, FactStatus.all_eq_established_iff, FactStatus.and_eq_established_iff]

example : liftingProcedure .wholeProvincial
    ⟨.established, .established, .established, .negated, .negated⟩ = .established := by decide

example :
    let s : Steps := ⟨.negated, .negated, .negated, .established, .established⟩
    liftingProcedure .withinProvincial s = .established ∧
    liftingProcedure .wholeProvincial s = .negated ∧
    liftingProcedure .unverified s = .undetermined := by decide

example : liftingProcedure .nationwide
    ⟨.established, .established, .undetermined, .negated, .negated⟩ = .undetermined := by decide

/-! ## 第17条：实施即须开单，归还与补偿分别判断 -/

@[legal_source] def receiptSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_028", "1996-03-01", ⟨17, 0⟩, "1"⟩
  quotation := "实施征用应当开具征用单据。"

@[legal_source] def returnSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_028", "1996-03-01", ⟨17, 0⟩, "2"⟩
  quotation := "前款规定的临时征用物，在使用完毕或者戒严解除后应当及时归还；因征用造成损坏的，由县级以上人民政府按照国家有关规定给予相应补偿。"

/-- 同一物的第17条临时征用事实。损坏须有征用因果关系。 -/
@[legal_model] structure Requisition where
  implemented : FactStatus
  useFinished : FactStatus
  lifted : FactStatus
  damageCaused : FactStatus

@[legal_model] def receiptDue (r : Requisition) := r.implemented

@[legal_model] def returnDue (r : Requisition) :=
  r.implemented.and (r.useFinished.or r.lifted)

@[legal_model] def compensationDue (r : Requisition) (countyOrHigherGov : FactStatus) :=
  FactStatus.all [r.implemented, r.damageCaused, countyOrHigherGov]

@[legal_model] def receiptBinding : LegalModel (Requisition → FactStatus) :=
  ⟨{ source := receiptSource, methods := [.literal]
     conclusion := "实施征用即应开具单据，不以归还条件成就为前提。"
     externalFacts := ["本款临时征用是否已实际实施。"]
     scopeNote := "仅取第一款末句，不判断征用权限或是否已经开单。" }, receiptDue⟩

@[legal_model] def propertyBinding :=
  LegalModel.mk
    { source := returnSource, methods := [.literal, .systematic]
      supporting := [⟨receiptSource, .relatedProvision, "区分实施征用与履行开单义务。"⟩,
                     ⟨liftingSource, .relatedProvision, "解除义务的触发与实际解除分别核定。"⟩]
      conclusion := "使用完毕或戒严解除任一成立即须及时归还；因征用致损时县级以上人民政府须按国家有关规定相应补偿。"
      assumptions := ["按同一物分别判断义务触发，不用开单作为征用成立的必要条件。"]
      externalFacts := ["第一款临时征用事实、使用完毕、实际解除、损坏及因果关系、候选政府层级。"]
      scopeNote := "仅判断本款触发条件及补偿主体层级，不指定具体政府、数额、期限或其他请求权。" }
    (returnDue, compensationDue)

theorem returnDue_iff (r : Requisition) :
    returnDue r = .established ↔ r.implemented = .established ∧
      (r.useFinished = .established ∨ r.lifted = .established) := by
  rw [returnDue, FactStatus.and_eq_established_iff]
  cases r.useFinished <;> cases r.lifted <;> simp [FactStatus.or]

theorem compensationDue_iff (r : Requisition) (g : FactStatus) :
    compensationDue r g = .established ↔ r.implemented = .established ∧
      r.damageCaused = .established ∧ g = .established := by
  simp [compensationDue, FactStatus.all_eq_established_iff]

/-- 任一事件已经发生，即使另一事件未查明，也不延后归还。 -/
theorem either_event (other damage : FactStatus) :
    returnDue ⟨.established, .established, other, damage⟩ = .established ∧
    returnDue ⟨.established, other, .established, damage⟩ = .established := by
  cases other <;> exact ⟨rfl, rfl⟩

/-- 两个事件均未获证实，且至少一个未知时，已征用物的归还触发仍未定。 -/
theorem return_pending (u l d : FactStatus) :
    returnDue ⟨.established, u, l, d⟩ = .undetermined ↔
    u ≠ .established ∧ l ≠ .established ∧ (u = .undetermined ∨ l = .undetermined) := by
  cases u <;> cases l <;> simp [returnDue, FactStatus.and, FactStatus.or]

/-- 合成场景：紧急状态已消除，尚未解除且仍在使用。开单和致损补偿均不等待归还。 -/
theorem lifting_duty_before_return :
    let r : Requisition := ⟨.established, .negated, .negated, .established⟩
    mustLift .established .established = .established ∧ receiptDue r = .established ∧
    returnDue r = .negated ∧ compensationDue r .established = .established ∧
    compensationDue r .negated = .negated := by decide

example : returnDue ⟨.established, .negated, .undetermined, .negated⟩ = .undetermined := by decide

end CnLaw.Semantics.Constitutional.MartialLaw
