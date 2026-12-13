import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm

/-!
# 国家主席与副主席（第79—84条）

第79条选举资格与各版届期；第80、81条行权及适用决定；第82条协助与委托；第83条履职终点；第84条缺位处理。
现行2018年来源与1982、2004年任职限制分别保留，缺少具体决定或事实不能推定成立。

## 职权来源、任期与缺位的解释
第79条第2款资格为中国公民、选举权、被选举权和年满四十五周岁四项合取；年龄缺失不归零。
1982及2004年第79条第3款明列连续任职不超过两届；2018删除这部分文字但保留每届任期同全国人大相同。
第80条所列国家主席行为须对应全国人大或常委会的适用决定；不由条文名单推定主席自行决定事项。
第81条部分对外行为附常委会决定条件，并区分全权代表、缔约方及重要协定等外部认定。
第82—84条区分副主席协助、受委托部分代行、履职终点与三种缺位场景；不自动产生普遍代理授权。
回归验证年龄四十五岁边界、缺少选举权以及2018明示上限删除；具体选举、就职、授权与补选事实由调用方核定。
-/

namespace CnLaw.Semantics.Constitution.Presidency

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.ComparisonConditions

/-! ## 第79条第2款：选举资格与年龄条件 -/

/-- 法定下限为已满45周岁，以整数计量，比较符为包含等号。出生日期及周岁计算须另有经核实的事实。 -/
@[legal_model] def minimumAge : Bound := ⟨.ge,45,.count,⟨"candidate","completed years of age"⟩⟩

/-- 第79条第2款的四项资格取合取；年龄为已满周岁，缺少年龄或其他资格不能默认为满足。 -/
@[legal_model] def candidate (prcCitizen voteRight standRight : FactStatus) (age : Option Nat) :=
  FactStatus.all [prcCitizen,voteRight,standRight,
    (age.map (fun a => FactStatus.ofBool (minimumAge.holds a))).getD .undetermined]

@[legal_source] def eligibilityBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨79,0⟩,"2"⟩
  quotation := "有选举权和被选举权的年满四十五周岁的中华人民共和国公民可以被选为中华人民共和国主席、副主席。"

@[legal_model] def eligibilityBinding : CnLaw.LegalModel (Bound) :=
  ⟨{ source := eligibilityBindingSource, methods := [.literal]
     conclusion := "年满四十五周岁，包含四十五周岁。"
     scopeNote := "仅年龄门槛，其他资格须独立判断。" },
   minimumAge⟩

@[legal_model] def presidentEligibilityModelBinding : CnLaw.LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := eligibilityBindingSource, methods := [.literal]
     conclusion := "中国公民、有选举权和被选举权、年满四十五周岁四项合取。"
     scopeNote := "实际公民身份、选举权、被选举权和年龄均须认定。" },
   candidate⟩

/-! ## 第79条第3款：各版届期及连任限制 -/

/-- 这里只核对所引版本第79条第三款明定的连续任职届数；某版未列上限，仍须另查个案资格。 -/
@[legal_auxiliary "复用统一宪法版别身份；不另定义版本或扩大本专题已核对范围"]
abbrev Edition := CnLaw.Semantics.Constitution.ScopedEdition [.enacted1982, .amended2004, .amended2018]

/-- 第79条第3款按版本查明示届数上限；2018年无此明示上限不代表个案无条件可以连任。 -/
@[legal_model] def consecutiveCeiling : Edition → Option Nat
  | ⟨.enacted1982, _⟩ | ⟨.amended2004, _⟩ => some 2
  | ⟨.amended2018, _⟩ => none

/-- 仅在所引版本明确上限时比较连续任职届数，缺少明示上限返回 none。 -/
@[legal_model] def satisfiesExpressCeiling (e : Edition) (terms : Nat) :=
  (consecutiveCeiling e).map (fun n => decide (terms ≤ n))

/-- 复用届期相等的一般判断，由本条的解释关联确定适用机关。 -/
@[legal_model] abbrev sameTerm := StandingCommitteeTerm.sameTerm

@[legal_source] def termCeilingBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨79,0⟩,"3"⟩
  quotation := "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同。"

@[legal_model] def termCeilingBinding : CnLaw.LegalModel (Option Nat) :=
  ⟨{ source := termCeilingBindingSource, methods := [.literal]
     conclusion := "2018年本款未明列连续任职届数上限。"
     scopeNote := "不等于无条件可以连任，也不删除每届任期。" },
   consecutiveCeiling .amended2018⟩

@[legal_source] def source1982Art79p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","1982-12-04",⟨79,0⟩,"3"⟩
  quotation := "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"

@[legal_source] def source2004Art79p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨79,0⟩,"3"⟩
  quotation := "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"

@[legal_model] def presidentTermLimitModelBinding : CnLaw.LegalModel (Edition → Nat → Option Bool) :=
  ⟨{ source := termCeilingBindingSource, methods := [.literal]
     conclusion := "各版明示连续任职限制分别适用；2018年本款未明列上限。"
     scopeNote := "仅所列版本与条文，不判断实际任职资格。"
     supporting := [⟨source1982Art79p3,.relatedProvision,"1982年明定两届。"⟩,⟨source2004Art79p3,.relatedProvision,"2004年保留两届。"⟩] },
   satisfiesExpressCeiling⟩

@[legal_model] def presidentialTermCorrespondenceModelBinding : CnLaw.LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := termCeilingBindingSource, methods := [.literal]
     conclusion := "主席和副主席的每届任期同全国人大每届任期相同。"
     scopeNote := "任期相等，不推定实际起止。" },
   sameTerm⟩

@[legal_model] def originalPresidentTermBinding : CnLaw.LegalModel (Option Nat) :=
  ⟨{ source := source1982Art79p3, methods := [.literal]
     conclusion := "1982年连续任职不得超过两届。"
     scopeNote := "仅1982年正文上限。" },
   consecutiveCeiling .enacted1982⟩

@[legal_model] def historicPresidentTermBinding : CnLaw.LegalModel (Option Nat) :=
  ⟨{ source := source2004Art79p3, methods := [.literal]
     conclusion := "2004年连续任职不得超过两届。"
     scopeNote := "仅2004年正文上限。" },
   consecutiveCeiling .amended2004⟩

/-! ## 第80条：根据有权机关决定实施明列行为 -/

/-- 第80条列举主席按有权机关决定实施的行为；人事任免带有职位参数，不能扩张为任意人员。 -/
@[legal_model, legal_action] inductive Act where
  | promulgate | appointOrRemove (office : Personnel.Office) | awardHonor | issuePardon
  | announceEmergency | announceWarState | issueMobilization
  deriving DecidableEq, Repr

/-- 证据须针对该行为及其对象，并证明有权机关作出了适用的决定。第80条列出决定机关，具体事项上的权限须另查依据。
applicableDecision 是针对实际决定机关、行为和对象的适用证据。机关虽在明列范围内，仍不能凭机关名称代替实际决定。 -/
@[legal_model] def exercise (office : Personnel.Office) (act : Act) (issuer : OrgId)
    (applicableDecision : OrgId → Act → FactStatus) : FactStatus :=
  let listed := match act with
    | .appointOrRemove o => [Personnel.Office.premier,.vicePremier,.stateCouncillor,
        .minister,.commissionDirector,.auditorGeneral,.secretaryGeneral].contains o
    | _ => true
  (FactStatus.ofBool (office == .president && listed && (issuer == npcOrgId || issuer == npcscOrgId))).and
    (applicableDecision issuer act)

@[legal_source] def source2018Art80p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨80,0⟩,"1"⟩
  quotation := "中华人民共和国主席根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定，公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，宣布进入紧急状态，宣布战争状态，发布动员令。"

@[legal_model] def presidentialActionsModelBinding : CnLaw.LegalModel (Personnel.Office → Act → OrgId → (OrgId → Act → FactStatus) → FactStatus) :=
  ⟨{ source := source2018Art80p1, methods := [.literal]
     conclusion := "主席根据全国人大或常委会的适用决定实施明列行为。"
     scopeNote := "列出决定机关不等于两机关均有各项决定权；须核对具体事项。"
     externalFacts := ["针对行为及对象的适用决定。"] },
   exercise⟩

/-- 直接列举行为及任免参数，依现有行权模型过滤无对应决定权限的值。 -/
@[legal_model] def presidentialActs : CnLaw.LegalModel (List Act) :=
  CnLaw.LegalModel.mk presidentialActionsModelBinding.reading (([Act.promulgate,.awardHonor,.issuePardon,.announceEmergency,.announceWarState,.issueMobilization] ++
    Personnel.officeUniverse.map Act.appointOrRemove).filter
      (fun act => exercise .president act npcOrgId (fun _ _ => .established) == .established))

@[legal_model] def presidentialActMapping : CnLaw.LegalModel.EnumerationMapping presidentialActs :=
  { entries := [("公布法律",[.promulgate]), ("任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长",[.appointOrRemove .premier,.appointOrRemove .vicePremier,.appointOrRemove .stateCouncillor,.appointOrRemove .minister,.appointOrRemove .commissionDirector,.appointOrRemove .auditorGeneral,.appointOrRemove .secretaryGeneral]),
      ("授予国家的勋章和荣誉称号",[.awardHonor]), ("发布特赦令",[.issuePardon]), ("宣布进入紧急状态",[.announceEmergency]), ("宣布战争状态",[.announceWarState]), ("发布动员令",[.issueMobilization])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ## 第81条：对外职权及相应决定 -/

/-- 区分代表国家、国事活动、接受使节和须常委会决定的代表、条约与重要协定事项。 -/
@[legal_model, legal_action] inductive ForeignAct where
  | representState | conductStateAffairs | receiveEnvoy | dispatchEnvoy | recallEnvoy
  | ratifyTreaty | abrogateTreaty | ratifyAgreement | abrogateAgreement
  deriving DecidableEq, Repr

/-- 第81条的代表身份、外国相对方及协定重要性均须针对具体对象核定，决定也须适用于该行为。
committeeDecision、plenipotentiary、concludedWithForeignState、important 分别核验常委会决定、代表资格、外国缔约和协定重要性，各条件只用于相应动作。 -/
@[legal_model] def foreignPower (office : Personnel.Office) (act : ForeignAct)
    (committeeDecision plenipotentiary concludedWithForeignState important : FactStatus) :=
  (FactStatus.ofBool (office == .president)).and <| match act with
    | .representState | .conductStateAffairs | .receiveEnvoy => .established
    | .dispatchEnvoy | .recallEnvoy => committeeDecision.and plenipotentiary
    | .ratifyTreaty | .abrogateTreaty => committeeDecision.and concludedWithForeignState
    | .ratifyAgreement | .abrogateAgreement => FactStatus.all [committeeDecision,concludedWithForeignState,important]

@[legal_source] def source2018Art81p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨81,0⟩,"1"⟩
  quotation := "中华人民共和国主席代表中华人民共和国，进行国事活动，接受外国使节；根据全国人民代表大会常务委员会的决定，派遣和召回驻外全权代表，批准和废除同外国缔结的条约和重要协定。"

@[legal_model] def foreignPresidentialActionsModelBinding : CnLaw.LegalModel (Personnel.Office → ForeignAct → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art81p1, methods := [.literal]
     conclusion := "代表、国事活动和接受使节与须常委会决定的派遣召回、条约协定事项分列。"
     scopeNote := "全权代表、外国缔约方、协定重要性和决定须针对具体对象认定。" },
   foreignPower⟩

@[legal_model] def foreignActs : CnLaw.LegalModel (List ForeignAct) :=
  CnLaw.LegalModel.mk foreignPresidentialActionsModelBinding.reading [.representState,.conductStateAffairs,.receiveEnvoy,.dispatchEnvoy,.recallEnvoy,.ratifyTreaty,.abrogateTreaty,.ratifyAgreement,.abrogateAgreement]

@[legal_model] def foreignActMapping : CnLaw.LegalModel.EnumerationMapping foreignActs :=
  { entries := [("代表中华人民共和国",[.representState]), ("进行国事活动",[.conductStateAffairs]), ("接受外国使节",[.receiveEnvoy]), ("派遣和召回驻外全权代表",[.dispatchEnvoy,.recallEnvoy]), ("批准和废除同外国缔结的条约和重要协定",[.ratifyTreaty,.abrogateTreaty,.ratifyAgreement,.abrogateAgreement])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ## 第82条第1款：副主席协助 -/

/-- 第82条区分协助主席工作与受委托代行主席的部分职权。 -/
@[legal_model] def assistsPresident (helper recipient : Personnel.Office) := helper == .vicePresident && recipient == .president

@[legal_source] def source2018Art82p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨82,0⟩,"1"⟩
  quotation := "中华人民共和国副主席协助主席工作。"

@[legal_model] def viceAssistanceModelBinding : CnLaw.LegalModel (Personnel.Office → Personnel.Office → Bool) :=
  ⟨{ source := source2018Art82p1, methods := [.literal]
     conclusion := "副主席协助主席工作。"
     scopeNote := "协助并非自动代行职权。" },
   assistsPresident⟩

/-! ## 第82条第2款：受委托代行部分职权 -/

/-- 要求副主席受主席委托且在部分授权范围内；缺委托或范围事实不自动转为一般代行权。 -/
@[legal_model] def entrustedExercise (office entrustingOffice : Personnel.Office) (entrusted withinPartialScope : FactStatus) :=
  FactStatus.all [.ofBool (office == .vicePresident && entrustingOffice == .president), entrusted, withinPartialScope]

@[legal_source] def source2018Art82p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨82,0⟩,"2"⟩
  quotation := "中华人民共和国副主席受主席的委托，可以代行主席的部分职权。"

@[legal_model] def delegatedPresidentPowerModelBinding : CnLaw.LegalModel (Personnel.Office → Personnel.Office → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art82p2, methods := [.literal]
     conclusion := "副主席受主席委托可代行部分职权。"
     scopeNote := "委托及范围须另有证据。" },
   entrustedExercise⟩

/-! ## 第83条：履职延续终点 -/

/-- 第83条以新一届全国人大选出的主席、副主席就职作为上一届继续行使职权的终点。
successorElectedByNextNpcAndInOffice 表示继任者由下届人大选出并已就职两个事实的共同认定，否定时才得到延续判断。 -/
@[legal_model] def continuesUntilInauguration (successorElectedByNextNpcAndInOffice : FactStatus) :=
  successorElectedByNextNpcAndInOffice.not

@[legal_source] def source2018Art83p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨83,0⟩,"1"⟩
  quotation := "中华人民共和国主席、副主席行使职权到下届全国人民代表大会选出的主席、副主席就职为止。"

@[legal_model] def presidentContinuanceModelBinding : CnLaw.LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := source2018Art83p1, methods := [.literal]
     conclusion := "下届人大选出的主席、副主席就职为继续行权终点。"
     scopeNote := "继任者选出且就职须核定。" },
   continuesUntilInauguration⟩

/-! ## 第84条：缺位、继任、补选及代理 -/

/-- 区分副主席继任、补选副主席、同时补选两者及常委会委员长暂时代理。类别不能以单纯主席缺位代替两个职位均缺位。 -/
@[legal_model, legal_action] inductive VacancyStep where | viceSucceeds | electVice | electBoth | chairActsTemporarily
  deriving DecidableEq, Repr

/-- 第84条临时代行主席职位者为全国人大常委会委员长；末项输入指主席、副主席均缺位时的补选。
presidentVacant、viceVacant 分别描述两个职务是否缺位，electionPending 仅限制两者缺位时的临时代理；未知具体缺位事实保留未定。 -/
@[legal_model] def vacancyStep (step : VacancyStep) (presidentVacant viceVacant electionPending : FactStatus) :=
  match step with
  | .viceSucceeds => presidentVacant.and viceVacant.not
  | .electVice => viceVacant.and presidentVacant.not
  | .electBoth => presidentVacant.and viceVacant
  | .chairActsTemporarily => FactStatus.all [presidentVacant,viceVacant,electionPending]

@[legal_source] def source2018Art84p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨84,0⟩,"1"⟩
  quotation := "中华人民共和国主席缺位的时候，由副主席继任主席的职位。"

@[legal_source] def source2018Art84p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨84,0⟩,"2"⟩
  quotation := "中华人民共和国副主席缺位的时候，由全国人民代表大会补选。"

@[legal_source] def source2018Art84p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨84,0⟩,"3"⟩
  quotation := "中华人民共和国主席、副主席都缺位的时候，由全国人民代表大会补选；在补选以前，由全国人民代表大会常务委员会委员长暂时代理主席职位。"

@[legal_model] def presidentialVacancyModelBinding : CnLaw.LegalModel (VacancyStep → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art84p1, methods := [.literal]
     conclusion := "区分主席缺位、副主席缺位与两者缺位时的继任、补选、暂时代理。"
     scopeNote := "具体缺位与补选是否已完成为外部事实。"
     supporting := [⟨source2018Art84p2,.relatedProvision,"副主席缺位。"⟩,⟨source2018Art84p3,.relatedProvision,"两者均缺位及暂时代理。"⟩] },
   vacancyStep⟩

@[legal_model] def vacancySteps : CnLaw.LegalModel (List VacancyStep) :=
  CnLaw.LegalModel.mk presidentialVacancyModelBinding.reading [.viceSucceeds,.electVice,.electBoth,.chairActsTemporarily]

@[legal_model] def vacancyStepMapping : CnLaw.LegalModel.EnumerationMapping vacancySteps :=
  { entries := [("由副主席继任主席的职位",[.viceSucceeds]), ("由全国人民代表大会补选",[.electVice,.electBoth]), ("由全国人民代表大会常务委员会委员长暂时代理主席职位",[.chairActsTemporarily])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ## 模型回归 -/

-- 四项资格皆已成立且年龄45足岁，包含法定边界。
example : candidate .established .established .established (some 45) = .established := by decide

-- 年龄达到门槛但选举权已被否定，不满足合取资格。
example : candidate .established .negated .established (some 45) = .negated := by decide

-- 2018版删除明示连续上限，不表示所有任职事实与程序已合法。
example : consecutiveCeiling .amended2018 = none := by decide

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def presidentialActionConcepts : CnLaw.LegalModel (Act → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk presidentialActionsModelBinding.reading
    (fun
      | .promulgate => [.publish]
      | .appointOrRemove _ => [.appoint,.remove]
      | .awardHonor => [.award]
      | .issuePardon => [.issue,.pardon]
      | .announceEmergency => [.announce]
      | .announceWarState => [.announce]
      | .issueMobilization => [.issue,.mobilize])

@[legal_model] def foreignActionConcepts : CnLaw.LegalModel (ForeignAct → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk foreignPresidentialActionsModelBinding.reading
    (fun
      | .representState => [.represent]
      | .conductStateAffairs => [.conduct]
      | .receiveEnvoy => [.receive]
      | .dispatchEnvoy => [.dispatch]
      | .recallEnvoy => [.recall]
      | .ratifyTreaty => [.approve]
      | .abrogateTreaty => [.abrogate]
      | .ratifyAgreement => [.approve]
      | .abrogateAgreement => [.abrogate])

@[legal_model] def vacancyActionConcepts : CnLaw.LegalModel (VacancyStep → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk presidentialVacancyModelBinding.reading
    (fun
      | .viceSucceeds => [.succeed]
      | .electVice => [.elect]
      | .electBoth => [.elect]
      | .chairActsTemporarily => [.actTemporarily])


end CnLaw.Semantics.Constitution.Presidency
