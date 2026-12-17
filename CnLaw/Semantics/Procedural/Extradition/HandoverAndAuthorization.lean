import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国引渡法》第 36、38、40、42、43、52 条：决定授权、移交期限与暂缓/临时引渡衔接

法源：《中华人民共和国引渡法》，2000 年 12 月 28 日公布施行（`cn_09_006`，
2000-12-28 版）。公开官方来源：https://zfgb.fujian.gov.cn/7261 。
对应全国骨架 `CnLawNational.S.Procedural.S006` 的 `s_36`、`s_38`、`s_40`、
`s_42`、`s_43`、`s_52`。

本文件处理统一缺陷账本两条待复核线索：
- `5923cc3cbf2a`：第 52 条授权部门决定与第 36、38、42、43 条中“国务院作出/
  决定准予引渡”触发条件的衔接。模型并列两种候选解释（授权后视为延续 vs
  仅国务院本体决定触发），均为待法学复核的开放候选，不声称现行法结论。
- `ea7527f40293`：第 38 条只要求外交部通知请求国与公安部约定移交事宜，未定
  约定完成期限；第 40 条的十五日释放/自动放弃期间自“约定的移交之日”起算。
  模型显式接收外部核定的 `agreedHandoverDate : Option Nat`，证明无约定日期时
  释放、自动放弃、延长与重新约定规则均不触发。

未建模：引渡逮捕的实体条件与监视居住（第 35 条）、引渡请求撤销后的解除
（第 37 条）、财物移交（第 39 条）、再次引渡（第 41 条）、过境（第 44 条）、
附条件承诺（第 50 条）及接收转交（第 51 条）。本文件不认定立法瑕疵，仅
证成模型层面的授权路径触发分歧与期限起算缺位，最终定性待法学复核。
-/

namespace CnLaw.Semantics.ExtraditionHandover

open CnLaw
open CnLaw.Organization

/-! ## 法源原文 -/

@[legal_source] def art36Source : LawSource.SourceText where
  provision := ⟨.registered "cn_09_006", "2000-12-28", 36, "1"⟩
  quotation := "国务院作出准予引渡决定后，应当及时通知最高人民法院。如果被请求引渡人尚未被引渡逮捕的，人民法院应当立即决定引渡逮捕。"

@[legal_source] def art38Source : LawSource.SourceText where
  provision := ⟨.registered "cn_09_006", "2000-12-28", 38, "1"⟩
  quotation := "引渡由公安机关执行。对于国务院决定准予引渡的，外交部应当及时通知公安部，并通知请求国与公安部约定移交被请求引渡人的时间、地点、方式以及执行引渡有关的其他事宜。"

@[legal_source] def art40Source1 : LawSource.SourceText where
  provision := ⟨.registered "cn_09_006", "2000-12-28", 40, "1"⟩
  quotation := "请求国自约定的移交之日起十五日内不接收被请求引渡人的，应当视为自动放弃引渡请求。公安机关应当立即释放被请求引渡人，外交部可以不再受理该国对同一犯罪再次提出的引渡该人的请求。"

@[legal_source] def art40Source2 : LawSource.SourceText where
  provision := ⟨.registered "cn_09_006", "2000-12-28", 40, "2"⟩
  quotation := "请求国在上述期限内因无法控制的原因不能接收被请求引渡人的，可以申请延长期限，但最长不得超过三十日，也可以根据本法第三十八条的规定重新约定移交事宜。"

@[legal_source] def art42Source : LawSource.SourceText where
  provision := ⟨.registered "cn_09_006", "2000-12-28", 42, "1"⟩
  quotation := "国务院决定准予引渡时，对于中华人民共和国司法机关正在对被请求引渡人由于其他犯罪进行刑事诉讼或者执行刑罚的，可以同时决定暂缓引渡。"

@[legal_source] def art43Source1 : LawSource.SourceText where
  provision := ⟨.registered "cn_09_006", "2000-12-28", 43, "1"⟩
  quotation := "如果暂缓引渡可能给请求国的刑事诉讼造成严重障碍，在不妨碍中华人民共和国领域内正在进行的刑事诉讼，并且请求国保证在完成有关诉讼程序后立即无条件送回被请求引渡人的情况下，可以根据请求国的请求，临时引渡该人。"

@[legal_source] def art43Source2 : LawSource.SourceText where
  provision := ⟨.registered "cn_09_006", "2000-12-28", 43, "2"⟩
  quotation := "临时引渡的决定，由国务院征得最高人民法院或者最高人民检察院的同意后作出。"

@[legal_source] def art52Source : LawSource.SourceText where
  provision := ⟨.registered "cn_09_006", "2000-12-28", 52, "1"⟩
  quotation := "根据本法规定是否引渡由国务院决定的，国务院在必要时，得授权国务院有关部门决定。"

/-! ## 第 52 条：决定路径与并列候选解释 -/

/-- 准予引渡决定的作出路径。三个布尔事实均由外部核定：
国务院本体是否作出决定、授权部门是否作出决定、第 52 条授权是否有效存在。 -/
@[legal_model] structure GrantDecision where
  stateCouncilItself : Bool
  authorizedDepartment : Bool
  authorizationInEffect : Bool
  deriving DecidableEq, Repr

/-- 对授权部门决定法律效果的候选读法。`authorizedDepartmentCounts = true`
表示第 52 条授权部门决定延续国务院决定路径；`false` 表示仅国务院本体决定触发。 -/
@[legal_model] structure DelegationReading where
  authorizedDepartmentCounts : Bool
  deriving DecidableEq, Repr

@[legal_model] def continuationReading : DelegationReading := ⟨true⟩

@[legal_model] def stateCouncilOnlyReading : DelegationReading := ⟨false⟩

/-- 某一候选读法下，该决定是否满足后续条款所称“国务院作出/决定准予引渡”。
授权部门路径只有在授权有效存在时才被延续读法承认。 -/
@[legal_model] def stateCouncilGrantRecognized (r : DelegationReading)
    (d : GrantDecision) : Bool :=
  d.stateCouncilItself ||
    (r.authorizedDepartmentCounts && d.authorizedDepartment && d.authorizationInEffect)

/-- 第 52 条授权决定权的候选解释。两项均为待法学复核的开放候选，
状态记为 `unverified`，不进入现行可接受规则集。 -/
@[legal_model] def art52Candidate (r : DelegationReading) :
    Interpretation.Candidate GrantDecision where
  id := if r.authorizedDepartmentCounts then "extradition.art52.continuation"
    else "extradition.art52.stateCouncilOnly"
  provisionId := "cn_09_006:2000-12-28:52.1"
  methods := if r.authorizedDepartmentCounts then [.literal, .systematic] else [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国引渡法》第52条"
    effectiveDate := some 20001228
    scopeNote := if r.authorizedDepartmentCounts then
      "候选解释：第52条授权部门决定延续国务院决定路径；尚未经法学复核，不作为现行法结论。"
    else
      "候选解释：仅国务院本体决定触发后续条款；尚未经法学复核，不作为现行法结论。" }
  status := .unverified
  applies := fun d =>
    d.stateCouncilItself = true ||
      (d.authorizedDepartment = true && d.authorizationInEffect = true)
  holds := fun d => stateCouncilGrantRecognized r d = true

@[legal_model] structure Art52Review where
  candidates : List (Interpretation.Candidate GrantDecision)

@[legal_model] def art52Candidates : Art52Review :=
  ⟨[art52Candidate continuationReading, art52Candidate stateCouncilOnlyReading]⟩

/-- 第 52 条授权权限：是否引渡依法本由国务院决定，且国务院认为必要。
“得授权”是授权可能性，不等于必须授权或现实授权已经作出。 -/
@[legal_model] def mayAuthorizeDepartment (stateCouncilDecides necessary : Bool) : Bool :=
  stateCouncilDecides && necessary

@[legal_model] def art52Model : LegalModel ((Bool → Bool → Bool) × Art52Review) :=
  ⟨{ source := art52Source
     methods := [.literal, .systematic]
     conclusion := "第52条仅在是否引渡依法本由国务院决定且必要时允许国务院授权有关部门决定；授权部门决定是否延续国务院决定路径存在两种待复核候选解释。"
     scopeNote := "仅检验授权权限条件及两种候选解释对第36、38、42、43条触发前提的分歧；不判断授权部门具体范围、授权形式或现行法结论。"
     supporting := [
       ⟨art36Source, .relatedProvision, "第36条以国务院作出准予引渡决定为通知最高法及决定引渡逮捕的前提。"⟩,
       ⟨art38Source, .relatedProvision, "第38条以国务院决定准予引渡为通知公安部及请求国约定的前提。"⟩,
       ⟨art42Source, .relatedProvision, "第42条以国务院决定准予引渡为同时决定暂缓引渡的前提。"⟩,
       ⟨art43Source1, .relatedProvision, "第43条临时引渡衔接暂缓引渡及国务院征得两高同意的程序。"⟩]
     assumptions := ["授权必要性、决定主体与授权有效性作为外部事实输入；候选解释不视为已采纳现行规则。"]
     externalFacts := ["是否属于依法由国务院决定的事项、必要性及授权是否有效存在。"] },
   (mayAuthorizeDepartment, art52Candidates)⟩

theorem article52_may_authorize_iff (stateCouncilDecides necessary : Bool) :
    mayAuthorizeDepartment stateCouncilDecides necessary = true ↔
      stateCouncilDecides = true ∧ necessary = true := by
  simp [mayAuthorizeDepartment, Bool.and_eq_true]

theorem article52_candidates_not_current :
    (art52Candidate continuationReading).isCurrent = false ∧
    (art52Candidate stateCouncilOnlyReading).isCurrent = false := by
  decide

/-- 同一授权部门有效决定的案件上，两种候选解释给出相反结论。 -/
theorem article52_disagree_on_department_grant :
    Interpretation.DisagreeOn
      (fun d : GrantDecision => d.stateCouncilItself = false ∧
        d.authorizedDepartment = true ∧ d.authorizationInEffect = true)
      (art52Candidate continuationReading).holds
      (art52Candidate stateCouncilOnlyReading).holds := by
  refine ⟨⟨false, true, true⟩, by simp, Or.inl ⟨?_, ?_⟩⟩
  · simp [art52Candidate, stateCouncilGrantRecognized, continuationReading]
  · simp [art52Candidate, stateCouncilGrantRecognized, stateCouncilOnlyReading]

/-! ## 第 36 条：通知最高人民法院与引渡逮捕 -/

@[legal_model] structure Art36Duties where
  notifySupremePeopleCourt : Bool
  decideExtraditionArrest : Bool
  deriving DecidableEq, Repr

/-- `alreadyArrested` 为真表示已被引渡逮捕，不触发第 2 句的立即决定逮捕；
通知最高法的义务仍取决于存在被承认的国务院准予引渡决定。 -/
@[legal_model] def art36Duties (r : DelegationReading) (d : GrantDecision)
    (alreadyArrested : Bool) : Art36Duties :=
  let granted := stateCouncilGrantRecognized r d
  { notifySupremePeopleCourt := granted
    decideExtraditionArrest := granted && !alreadyArrested }

@[legal_model] def art36Model : LegalModel (DelegationReading → GrantDecision → Bool → Art36Duties) :=
  ⟨{ source := art36Source
     methods := [.literal, .systematic]
     conclusion := "国务院作出准予引渡决定后应通知最高人民法院；尚未被引渡逮捕时人民法院应立即决定引渡逮捕。"
     scopeNote := "仅检验通知与立即决定逮捕义务的触发条件；不判断引渡逮捕的实体条件、期限或实际执行。"
     supporting := [⟨art52Source, .relatedProvision, "第52条授权部门决定是否满足“国务院作出准予引渡决定”存在候选解释分歧。"⟩]
     externalFacts := ["准予引渡决定主体及授权有效性、被请求引渡人是否尚未被引渡逮捕。"] },
   art36Duties⟩

theorem article36_iff (r : DelegationReading) (d : GrantDecision)
    (alreadyArrested : Bool) :
    ((art36Duties r d alreadyArrested).notifySupremePeopleCourt = true ↔
      stateCouncilGrantRecognized r d = true) ∧
    ((art36Duties r d alreadyArrested).decideExtraditionArrest = true ↔
      stateCouncilGrantRecognized r d = true ∧ alreadyArrested = false) := by
  simp [art36Duties, Bool.and_eq_true]

/-- 未获有效授权的准予决定既不触发通知最高人民法院，也不触发立即决定引渡逮捕；
两条义务即使同时为假也分别与授权前提对应。 -/
theorem article36_no_valid_grant_no_duties (r : DelegationReading) (d : GrantDecision)
    (alreadyArrested : Bool) (h : stateCouncilGrantRecognized r d = false) :
    (art36Duties r d alreadyArrested).notifySupremePeopleCourt = false ∧
    (art36Duties r d alreadyArrested).decideExtraditionArrest = false := by
  simp [art36Duties, h]

/-! ## 第 38 条：公安机关执行与外交部通知约定 -/

@[legal_model] structure Art38Duties where
  publicSecurityExecutes : Bool
  notifyMinistryOfPublicSecurity : Bool
  notifyRequestingStateToAgree : Bool
  deriving DecidableEq, Repr

@[legal_model] def art38Duties (r : DelegationReading) (d : GrantDecision) : Art38Duties :=
  let granted := stateCouncilGrantRecognized r d
  { publicSecurityExecutes := true
    notifyMinistryOfPublicSecurity := granted
    notifyRequestingStateToAgree := granted }

@[legal_model] def art38Model : LegalModel (DelegationReading → GrantDecision → Art38Duties) :=
  ⟨{ source := art38Source
     methods := [.literal, .systematic]
     conclusion := "引渡由公安机关执行；对于被承认的国务院准予引渡决定，外交部应及时通知公安部并通知请求国与公安部约定移交时间、地点、方式等事宜。"
     scopeNote := "第38条只规定通知与约定事项，未规定必须完成约定的固定期限；不把“及时”折算为确定天数。"
     supporting := [⟨art52Source, .relatedProvision, "第52条授权部门决定是否触发第38条通知义务存在候选解释分歧。"⟩]
     externalFacts := ["准予引渡决定主体及授权有效性。"] },
   art38Duties⟩

theorem article38_iff (r : DelegationReading) (d : GrantDecision) :
    let out := art38Duties r d
    out.publicSecurityExecutes = true ∧
    (out.notifyMinistryOfPublicSecurity = true ↔ stateCouncilGrantRecognized r d = true) ∧
    (out.notifyRequestingStateToAgree = true ↔ stateCouncilGrantRecognized r d = true) := by
  simp [art38Duties]

/-! ## 第 42 条：暂缓引渡 -/

/-- 存在被承认的国务院准予引渡决定，且境内司法机关正因其他犯罪对同一人
进行刑事诉讼或执行刑罚时，才进入第 42 条“可以同时决定暂缓引渡”的裁量范围。 -/
@[legal_model] def suspensionPermitted (r : DelegationReading) (d : GrantDecision)
    (pendingDomesticProsecution : Bool) : Bool :=
  stateCouncilGrantRecognized r d && pendingDomesticProsecution

@[legal_model] def art42Model : LegalModel (DelegationReading → GrantDecision → Bool → Bool) :=
  ⟨{ source := art42Source
     methods := [.literal, .systematic]
     conclusion := "国务院决定准予引渡时，对境内司法机关因其他犯罪正在刑事诉讼或执行刑罚的，可以同时决定暂缓引渡；模型只判断裁量入口。"
     scopeNote := "“可以”不表示必须暂缓；不判断何为其他犯罪或境内诉讼、刑罚的具体状态。"
     supporting := [⟨art52Source, .relatedProvision, "第52条授权部门决定是否满足“国务院决定准予引渡”存在候选解释分歧。"⟩]
     externalFacts := ["准予引渡决定主体及授权有效性、境内其他犯罪刑事诉讼或刑罚执行状态。"] },
   suspensionPermitted⟩

theorem article42_iff (r : DelegationReading) (d : GrantDecision)
    (pendingDomesticProsecution : Bool) :
    suspensionPermitted r d pendingDomesticProsecution = true ↔
      stateCouncilGrantRecognized r d = true ∧ pendingDomesticProsecution = true := by
  simp [suspensionPermitted, Bool.and_eq_true]

/-! ## 第 43 条：临时引渡的条件与决定 -/

/-- 临时引渡审查事实。`seriousObstacle` 表示暂缓引渡“可能”给请求国刑事诉讼
造成严重障碍这一法定可能性判断；`stateCouncilDecision` 与两高同意分别核定，
不从授权部门决定本身推定国务院已作出临时引渡决定。 -/
@[legal_model] structure TemporaryExtraditionFacts where
  grant : GrantDecision
  pendingDomesticProsecution : Bool
  seriousObstacle : Bool
  domesticProceedingNotHindered : Bool
  returnAssurance : Bool
  requestMade : Bool
  consentBySupremeCourtOrProcuratorate : Bool
  stateCouncilDecision : Bool
  deriving DecidableEq, Repr

/-- 第 43 条第 1 款的临时引渡条件。以第 42 条暂缓引渡入口成立为前提；
严重障碍、不妨碍境内刑事诉讼、立即无条件送回保证与请求国请求均须具备。 -/
@[legal_model] def art43Triggered (r : DelegationReading)
    (f : TemporaryExtraditionFacts) : Bool :=
  suspensionPermitted r f.grant f.pendingDomesticProsecution &&
    f.seriousObstacle && f.domesticProceedingNotHindered &&
    f.returnAssurance && f.requestMade

/-- 第 43 条第 2 款：临时引渡决定须由国务院征得最高人民法院或者最高人民检察院同意后作出。
无论候选读法如何，均不把该决定权直接移转给授权部门。 -/
@[legal_model] def art43DecisionValid (r : DelegationReading)
    (f : TemporaryExtraditionFacts) : Bool :=
  art43Triggered r f && f.consentBySupremeCourtOrProcuratorate && f.stateCouncilDecision

@[legal_model] def art43Model : LegalModel
    (DelegationReading → TemporaryExtraditionFacts → Bool × Bool) :=
  ⟨{ source := art43Source1
     methods := [.literal, .systematic]
     conclusion := "暂缓引渡可能给请求国的刑事诉讼造成严重障碍，在不妨碍境内正在进行的刑事诉讼并获请求国立即无条件送回保证时，可依请求临时引渡；决定由国务院征得最高人民法院或者最高人民检察院同意后作出。"
     scopeNote := "仅检验条件与决定主体要件；授权读法只影响第42条暂缓引渡入口是否成立，不扩张第43条第2款的决定主体。"
     supporting := [
       ⟨art43Source2, .relatedProvision, "第43条第2款规定临时引渡决定由国务院征得最高人民法院或者最高人民检察院同意后作出。"⟩,
       ⟨art42Source, .relatedProvision, "第43条以第42条暂缓引渡情形为衔接背景。"⟩]
     externalFacts := ["严重障碍、不妨碍境内诉讼、请求国保证、请求国请求、两高同意及国务院实际决定。"] },
   fun r f => (art43Triggered r f, art43DecisionValid r f)⟩

theorem article43_trigger_iff (r : DelegationReading) (f : TemporaryExtraditionFacts) :
    art43Triggered r f = true ↔
      suspensionPermitted r f.grant f.pendingDomesticProsecution = true ∧
      f.seriousObstacle = true ∧ f.domesticProceedingNotHindered = true ∧
      f.returnAssurance = true ∧ f.requestMade = true := by
  simp [art43Triggered, Bool.and_eq_true, and_assoc]

theorem article43_decision_iff (r : DelegationReading) (f : TemporaryExtraditionFacts) :
    art43DecisionValid r f = true ↔
      art43Triggered r f = true ∧
      f.consentBySupremeCourtOrProcuratorate = true ∧
      f.stateCouncilDecision = true := by
  simp [art43DecisionValid, Bool.and_eq_true, and_assoc]

/-- 同一授权部门有效决定且其余事实全部满足时，两种候选读法对第 36、38、42、43 条
触发效果分别给出肯定与否定结论。 -/
theorem article52_downstream_divergence :
    let d : GrantDecision :=
      { stateCouncilItself := false, authorizedDepartment := true, authorizationInEffect := true }
    let f : TemporaryExtraditionFacts :=
      { grant := d, pendingDomesticProsecution := true, seriousObstacle := true,
        domesticProceedingNotHindered := true, returnAssurance := true,
        requestMade := true, consentBySupremeCourtOrProcuratorate := true,
        stateCouncilDecision := true }
    (art36Duties continuationReading d false).notifySupremePeopleCourt = true ∧
    (art36Duties stateCouncilOnlyReading d false).notifySupremePeopleCourt = false ∧
    (art38Duties continuationReading d).notifyMinistryOfPublicSecurity = true ∧
    (art38Duties stateCouncilOnlyReading d).notifyMinistryOfPublicSecurity = false ∧
    suspensionPermitted continuationReading d true = true ∧
    suspensionPermitted stateCouncilOnlyReading d true = false ∧
    art43DecisionValid continuationReading f = true ∧
    art43DecisionValid stateCouncilOnlyReading f = false := by
  decide

/-! ## 第 38、40 条：移交期限、自动放弃与延长/重新约定 -/

/-- 第 40 条外部事实。`agreedHandoverDate` 与 `receivedOn` 采用同一外部日序，
`currentDay` 为判断时点。`countFirst` 仅选择十五日期间首日是否计入：
`true` 时末日为起算日加 14，`false` 时加 15；实际起止日期由外部核定。 -/
@[legal_model] structure HandoverFacts where
  agreedHandoverDate : Option Nat
  currentDay : Nat
  countFirst : Bool
  receivedOn : Option Nat
  uncontrollableCause : Bool
  extensionRequestedOn : Option Nat
  extensionDays : Nat
  extensionApproved : Bool
  /-- 批准作出日；`extensionApproved = true` 时须有已发生且不早于申请日的批准日。 -/
  extensionApprovedOn : Option Nat := none
  deriving DecidableEq, Repr

/-- 十五日期间的末日；没有约定移交日期时返回 `none`，不存在起算点。 -/
@[legal_model] def initialDeadline? (agreedHandoverDate : Option Nat)
    (countFirst : Bool) : Option Nat :=
  agreedHandoverDate.map fun start => start + (if countFirst then 14 else 15)

@[legal_model] def withinInitial (f : HandoverFacts) : Bool :=
  match f.agreedHandoverDate with
  | none => false
  | some start =>
    match initialDeadline? f.agreedHandoverDate f.countFirst with
    | none => false
    | some deadline =>
      decide (start ≤ f.currentDay) && decide (f.currentDay ≤ deadline)

/-- 请求国是否在指定起止区间内实际接收被请求引渡人。 -/
@[legal_model] def receivedBy (start deadline : Nat) (receivedOn : Option Nat) : Bool :=
  match receivedOn with
  | none => false
  | some day => decide (start ≤ day) && decide (day ≤ deadline)

@[legal_model] def receivedWithinInitial (f : HandoverFacts) : Bool :=
  match f.agreedHandoverDate with
  | none => false
  | some start =>
    match initialDeadline? f.agreedHandoverDate f.countFirst with
    | none => false
    | some deadline => receivedBy start deadline f.receivedOn

/-- 延长申请日是否落在原十五日期间内；无约定日期或无申请日均不成立。 -/
@[legal_model] def extensionRequestWithinInitial (f : HandoverFacts) : Bool :=
  match f.agreedHandoverDate with
  | none => false
  | some start =>
    match initialDeadline? f.agreedHandoverDate f.countFirst with
    | none => false
    | some deadline =>
      match f.extensionRequestedOn with
      | none => false
      | some day => decide (start ≤ day) && decide (day ≤ deadline)

/-- 第 40 条第 2 款延长申请条件：在上述期限内提出申请、尚未实际接收、因无法
控制原因不能接收，且延长期限为正且不超过三十日。 -/
@[legal_model] def canExtend (f : HandoverFacts) : Bool :=
  extensionRequestWithinInitial f && !receivedWithinInitial f && f.uncontrollableCause &&
    decide (0 < f.extensionDays) && decide (f.extensionDays ≤ 30)

/-- 延长是否实际生效并以外部批准事实为前提；超限或不符合条件的申请不延长末日。 -/
@[legal_model] def extensionActive (f : HandoverFacts) : Bool :=
  canExtend f && f.extensionApproved

/-- 第 40 条有效期间末日：无约定日期则无起算点；有效延长在原末日后加延长天数。 -/
@[legal_model] def effectiveDeadline? (f : HandoverFacts) : Option Nat :=
  match f.agreedHandoverDate with
  | none => none
  | some _ =>
    match initialDeadline? f.agreedHandoverDate f.countFirst with
    | none => none
    | some initial =>
      some (initial + if extensionActive f then f.extensionDays else 0)

/-- 第 40 条第 1 款自动放弃：有约定起算点、期间已经届满、请求国在有效期间内
未接收被请求引渡人。 -/
@[legal_model] def isAbandoned (f : HandoverFacts) : Bool :=
  match f.agreedHandoverDate with
  | none => false
  | some start =>
    match effectiveDeadline? f with
    | none => false
    | some deadline =>
      !receivedBy start deadline f.receivedOn && decide (deadline < f.currentDay)

/-- 第 40 条第 2 款重新约定条件：在上述期限内因无法控制原因不能接收。 -/
@[legal_model] def canReagree (f : HandoverFacts) : Bool :=
  withinInitial f && !receivedWithinInitial f && f.uncontrollableCause

/-- 时间一致性校验：接收、延长申请与批准均须已相对于 `currentDay` 发生；
与约定日期之关系亦须一致。仅用于当前时点权限判断，避免未来事实倒推当前结论。 -/
@[legal_auxiliary "第40条当前时点输入的时间一致性校验，供一致输入与待核输入分流复用"]
def timeConsistent (f : HandoverFacts) : Bool :=
  (match f.receivedOn with
    | none => true
    | some day => decide (day ≤ f.currentDay)) &&
  (match f.extensionRequestedOn with
    | none => true
    | some day => decide (day ≤ f.currentDay)) &&
  (match f.extensionApprovedOn with
    | none => true
    | some day => decide (day ≤ f.currentDay)) &&
  (match f.agreedHandoverDate with
    | none => true
    | some start =>
        (match f.receivedOn with
          | none => true
          | some day => decide (start ≤ day)) &&
        (match f.extensionRequestedOn with
          | none => true
          | some day => decide (start ≤ day))) &&
  (!f.extensionApproved ||
    match f.extensionApprovedOn with
    | none => false
    | some approvedDay =>
        (match f.extensionRequestedOn with
          | none => false
          | some requestedDay => decide (requestedDay ≤ approvedDay)))

/-- 第 40 条回顾结果：仅在输入均为已经核定的历史记录时用于记录评估；
当前时点权限另由 `art40CurrentAuthority` 校验时间一致性并分流为待核。 -/
@[legal_model] structure Art40Outcome where
  initialDeadline : Option Nat
  extensionPermitted : Bool
  extensionEffective : Bool
  effectiveDeadline : Option Nat
  automaticAbandonment : Bool
  releaseRequired : Bool
  /-- 原案自动放弃后外交部“可以不再受理”的权限；仅指同一请求国就同一人同一犯罪的
  再次请求，不是必须拒绝，也不覆盖同一被请求人的其他犯罪或另一请求国。 -/
  mayRefuseReaccept : Bool
  reagreementPermitted : Bool
  deriving DecidableEq, Repr

@[legal_model] def art40Outcome (f : HandoverFacts) : Art40Outcome :=
  { initialDeadline := initialDeadline? f.agreedHandoverDate f.countFirst
    extensionPermitted := canExtend f
    extensionEffective := extensionActive f
    effectiveDeadline := effectiveDeadline? f
    automaticAbandonment := isAbandoned f
    releaseRequired := isAbandoned f
    mayRefuseReaccept := isAbandoned f
    reagreementPermitted := canReagree f }

@[legal_model] def art40Model : LegalModel (HandoverFacts → Art40Outcome) :=
  ⟨{ source := art40Source1
     methods := [.literal, .systematic]
     conclusion := "请求国自约定移交之日起十五日内不接收的视为自动放弃，应触发公安机关立即释放与外交部可对同一请求国就同一人同一犯罪的再次请求不再受理；因无法控制原因不能接收时可在期限内申请延长至多三十日或依第38条重新约定。本结果仅作事后记录评估。"
     scopeNote := "仅建模约定日期起算、有效延长上限、自动放弃、释放、原案再次请求的不受理权限与重新约定入口；不决定延长申请由何机关批准、外交裁量及个案日期核定。当前时点权限须先经 `timeConsistent` 校验并由 `art40CurrentAuthority` 分流，不一致输入保持待核。`mayRefuseReaccept` 只表示原案已形成第40条所述权限，不是必须拒绝，也不覆盖同一被请求人的其他犯罪或另一请求国。"
     supporting := [
       ⟨art40Source2, .relatedProvision, "第二款规定无法控制原因时申请延长最长三十日或依第三十八条重新约定。"⟩,
       ⟨art38Source, .relatedProvision, "第三十八条是重新约定移交事宜的援引依据。"⟩]
     assumptions := [
       "期间末日按相对日计算：countFirst=true 时起算日+14，否则起算日+15；具体首日口径留待外部核定。",
       "延长天数指申请增加的期限长度，仅允许正数且不超过三十日；批准仅在批准日为已发生且不早于申请日时视为已经发生。",
       "重新约定后以新日期起算，调用方将更新后的约定日期传入 agreedHandoverDate。",
       "`art40Outcome` 评估的是已经核定的历史记录；判断当前时点是否可延长、已放弃或可重新约定时，使用 `art40CurrentAuthority` 对接收日、申请日与批准日作时间一致性校验，未来事实或不一致输入不分流为当前权限结论。"]
     externalFacts := ["约定移交日期、当前日期、请求国实际接收日期、无法控制原因、延长申请日期与批准及重新约定事实。"] },
   art40Outcome⟩

@[legal_auxiliary "把回顾结论转成当前时点FactStatus；时间不一致输入分流为undetermined"]
def currentStatus (f : HandoverFacts) (b : Bool) : FactStatus :=
  if timeConsistent f then FactStatus.ofBool b else .undetermined

@[legal_model] structure Art40CurrentOutcome where
  inputTimeConsistent : FactStatus
  extensionEffective : FactStatus
  automaticAbandonment : FactStatus
  releaseRequired : FactStatus
  mayRefuseReaccept : FactStatus
  reagreementPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第 40 条当前时点权限：先校验输入事件均已发生且时间顺序合理；
时间不一致时各当前权限输出 `undetermined`，不得以未来接收、未来申请或未来批准
倒推当前权限。 -/
@[legal_model] def art40CurrentAuthority (f : HandoverFacts) : Art40CurrentOutcome :=
  { inputTimeConsistent := if timeConsistent f then .established else .undetermined
    extensionEffective := currentStatus f (extensionActive f)
    automaticAbandonment := currentStatus f (isAbandoned f)
    releaseRequired := currentStatus f (isAbandoned f)
    mayRefuseReaccept := currentStatus f (isAbandoned f)
    reagreementPermitted := currentStatus f (canReagree f) }

@[legal_model] def art40CurrentModel : LegalModel (HandoverFacts → Art40CurrentOutcome) :=
  ⟨{ source := art40Source1
     methods := [.literal, .systematic]
     conclusion := "判断第40条当前时点的延长生效、自动放弃、释放、不再受理与重新约定权限前，须确认接收、申请、批准均已在当前时点前发生且时序一致；不一致输入保持待核。"
     scopeNote := "仅核当前时点权限与输入时间一致性，不决定未来事件的实际发生、延长批准机关或外交裁量；回顾记录评估见 `art40Outcome`。"
     supporting := [
       ⟨art40Source2, .relatedProvision, "第二款规定期限内因无法控制原因申请延长及重新约定。"⟩,
       ⟨art38Source, .relatedProvision, "第三十八条是重新约定移交事宜的援引依据。"⟩]
     assumptions := [
       "`timeConsistent=f` 表示接收、延长申请与批准均未发生在未来，且申请、批准、接收不早于约定日，批准不早于申请。",
       "时间不一致的输入对当前时点权限统一返回 `undetermined`，不把未来事实当作已经发生。"]
     externalFacts := ["约定移交日期、当前日期、接收日期、申请日期、批准日期、批准事实及无法控制原因。"] },
   art40CurrentAuthority⟩

/-- 时间不一致输入的当前权限分流为待核：未来接收、未来申请或未来批准都不改变
当前时点是否已经取得权限的结论。 -/
theorem article40_inconsistent_input_pending (f : HandoverFacts)
    (h : timeConsistent f = false) :
    (art40CurrentAuthority f).inputTimeConsistent = .undetermined ∧
    (art40CurrentAuthority f).extensionEffective = .undetermined ∧
    (art40CurrentAuthority f).automaticAbandonment = .undetermined ∧
    (art40CurrentAuthority f).releaseRequired = .undetermined ∧
    (art40CurrentAuthority f).mayRefuseReaccept = .undetermined ∧
    (art40CurrentAuthority f).reagreementPermitted = .undetermined := by
  simp [art40CurrentAuthority, currentStatus, h]

/-- 时间一致时，当前时点结论与已核定历史记录的回顾结论一致。 -/
theorem article40_consistent_current_matches_record (f : HandoverFacts)
    (h : timeConsistent f = true) :
    (art40CurrentAuthority f).inputTimeConsistent = .established ∧
    (art40CurrentAuthority f).extensionEffective =
      FactStatus.ofBool (art40Outcome f).extensionEffective ∧
    (art40CurrentAuthority f).automaticAbandonment =
      FactStatus.ofBool (art40Outcome f).automaticAbandonment ∧
    (art40CurrentAuthority f).reagreementPermitted =
      FactStatus.ofBool (art40Outcome f).reagreementPermitted := by
  simp [art40CurrentAuthority, currentStatus, art40Outcome, h]

/-- 未来接收事实不改变当前时点的重新约定权限，而是保持待核：
约定日 200、今日 205、因无法控制原因不能接收，即使接收日被填为未来的 210，
当前时点也不能据此把重新约定入口否定为不允许。 -/
theorem article40_future_receipt_pending :
    let f : HandoverFacts :=
      { agreedHandoverDate := some 200, currentDay := 205, countFirst := false,
        receivedOn := some 210, uncontrollableCause := true,
        extensionRequestedOn := none, extensionDays := 0, extensionApproved := false }
    timeConsistent f = false ∧
    (art40CurrentAuthority f).reagreementPermitted = .undetermined := by
  decide

/-- 未来申请与未来批准不得在当前时点产生已生效延长：
约定日 200、今日 199、申请日 210、首日计入并标注获批延长 30 日，当前延长仍为待核。 -/
theorem article40_future_application_pending :
    let f : HandoverFacts :=
      { agreedHandoverDate := some 200, currentDay := 199, countFirst := true,
        receivedOn := none, uncontrollableCause := true,
        extensionRequestedOn := some 210, extensionDays := 30, extensionApproved := true,
        extensionApprovedOn := some 211 }
    timeConsistent f = false ∧
    (art40CurrentAuthority f).extensionEffective = .undetermined := by
  decide

/-- 任意起算日的十五日末日的统一公式，不依赖特定算例起始日。 -/
theorem article40_initialDeadline_any_start (start : Nat) (countFirst : Bool) :
    initialDeadline? (some start) countFirst =
      some (start + (if countFirst then 14 else 15)) := by
  rfl

/-- 任意起算日与首日口径下，有效期间末日公式同时覆盖延长生效与未生效。 -/
theorem article40_effective_deadline_formula (f : HandoverFacts) (start : Nat)
    (h : f.agreedHandoverDate = some start) :
    (art40Outcome f).effectiveDeadline =
      some (start + (if f.countFirst then 14 else 15) +
        (if extensionActive f then f.extensionDays else 0)) := by
  simp [art40Outcome, effectiveDeadline?, initialDeadline?, h]

/-- 任意起算日下，约定期间末日当日仍未放弃、次日未接收才放弃。 -/
theorem article40_deadline_day_boundary (start : Nat) :
    let onDeadline : HandoverFacts :=
      { agreedHandoverDate := some start, currentDay := start + 15, countFirst := false,
        receivedOn := none, uncontrollableCause := false,
        extensionRequestedOn := none, extensionDays := 0, extensionApproved := false }
    let nextDay : HandoverFacts := { onDeadline with currentDay := start + 16 }
    (art40Outcome onDeadline).automaticAbandonment = false ∧
    (art40Outcome nextDay).automaticAbandonment = true := by
  simp [art40Outcome, isAbandoned, effectiveDeadline?, initialDeadline?, canExtend,
    extensionActive, receivedBy, receivedWithinInitial, extensionRequestWithinInitial]

/-- 延长生效与未生效的精确界点：有效延长后在延长末日仍未放弃、次日才放弃；
未获批准时不延长末日，原末日次日即放弃。任意起算日同样成立。 -/
theorem article40_extension_expiry_boundary (start : Nat) :
    let active : HandoverFacts :=
      { agreedHandoverDate := some start, currentDay := start + 45, countFirst := false,
        receivedOn := none, uncontrollableCause := true,
        extensionRequestedOn := some (start + 5), extensionDays := 30,
        extensionApproved := true, extensionApprovedOn := some (start + 6) }
    let activeNext : HandoverFacts := { active with currentDay := start + 46 }
    let inactive : HandoverFacts :=
      { agreedHandoverDate := some start, currentDay := start + 15, countFirst := false,
        receivedOn := none, uncontrollableCause := true,
        extensionRequestedOn := some (start + 5), extensionDays := 30,
        extensionApproved := false, extensionApprovedOn := none }
    let inactiveNext : HandoverFacts := { inactive with currentDay := start + 16 }
    (art40Outcome active).effectiveDeadline = some (start + 45) ∧
    (art40Outcome active).automaticAbandonment = false ∧
    (art40Outcome activeNext).automaticAbandonment = true ∧
    (art40Outcome inactive).effectiveDeadline = some (start + 15) ∧
    (art40Outcome inactive).automaticAbandonment = false ∧
    (art40Outcome inactiveNext).automaticAbandonment = true := by
  simp [art40Outcome, isAbandoned, effectiveDeadline?, initialDeadline?, canExtend,
    extensionActive, receivedBy, receivedWithinInitial, extensionRequestWithinInitial]

/-- 没有约定移交日期时，十五日期间没有起算点，释放、自动放弃、延长和重新约定
规则均不触发；这正是“拖延约定”场景的模型边界。 -/
theorem article40_no_date_no_trigger (f : HandoverFacts)
    (h : f.agreedHandoverDate = none) :
    (art40Outcome f).initialDeadline = none ∧
    (art40Outcome f).effectiveDeadline = none ∧
    (art40Outcome f).extensionPermitted = false ∧
    (art40Outcome f).extensionEffective = false ∧
    (art40Outcome f).automaticAbandonment = false ∧
    (art40Outcome f).releaseRequired = false ∧
    (art40Outcome f).mayRefuseReaccept = false ∧
    (art40Outcome f).reagreementPermitted = false := by
  simp [art40Outcome, initialDeadline?, effectiveDeadline?, canExtend, extensionActive,
    isAbandoned, canReagree, withinInitial, receivedWithinInitial,
    extensionRequestWithinInitial, h]

/-- 第 40 条第 1 款自动放弃的充分必要刻画：存在约定起算点与有效期间末日，
期间已届满且请求国未在有效期间内接收。 -/
theorem article40_abandonment_iff (f : HandoverFacts) :
    (art40Outcome f).automaticAbandonment = true ↔
      ∃ start deadline,
        f.agreedHandoverDate = some start ∧
        (art40Outcome f).effectiveDeadline = some deadline ∧
        receivedBy start deadline f.receivedOn = false ∧
        deadline < f.currentDay := by
  unfold art40Outcome isAbandoned
  dsimp only
  cases f.agreedHandoverDate with
  | none => simp
  | some start =>
    cases effectiveDeadline? f with
    | none => simp
    | some deadline =>
      simp [Bool.and_eq_true, decide_eq_true_eq]

/-- 延长申请条件与三十日上限的充分必要条件。 -/
theorem article40_extension_cap_iff (f : HandoverFacts) :
    (art40Outcome f).extensionPermitted = true ↔
      extensionRequestWithinInitial f = true ∧ receivedWithinInitial f = false ∧
      f.uncontrollableCause = true ∧
      0 < f.extensionDays ∧ f.extensionDays ≤ 30 := by
  simp [art40Outcome, canExtend, Bool.and_eq_true, and_assoc]

/-- 延长生效以申请合法且获批准为前提。 -/
theorem article40_extension_effective_iff (f : HandoverFacts) :
    (art40Outcome f).extensionEffective = true ↔
      (art40Outcome f).extensionPermitted = true ∧ f.extensionApproved = true := by
  simp [art40Outcome, extensionActive, Bool.and_eq_true]

/-- 重新约定入口的充分必要条件。 -/
theorem article40_reagreement_iff (f : HandoverFacts) :
    (art40Outcome f).reagreementPermitted = true ↔
      withinInitial f = true ∧ receivedWithinInitial f = false ∧
      f.uncontrollableCause = true := by
  simp [art40Outcome, canReagree, Bool.and_eq_true, and_assoc]

/-- 自动放弃触发时，公安机关立即释放义务与外交部可不再受理的权限同步成立；
二者以同一自动放弃条件为前提，但“可以不再受理”是权限而非必须拒绝。 -/
theorem article40_release_and_refusal_iff (f : HandoverFacts) :
    (art40Outcome f).releaseRequired = (art40Outcome f).automaticAbandonment ∧
    (art40Outcome f).mayRefuseReaccept = (art40Outcome f).automaticAbandonment := by
  simp [art40Outcome]

/-- 合成边界回归：无日期不触发；期间内接收不触发；逾期或逾期后接收触发；
延长三十日有效、三十一日越界；未获批准不延长；重新约定受原期限约束。 -/
example :
    let base : HandoverFacts :=
      { agreedHandoverDate := none, currentDay := 200, countFirst := false,
        receivedOn := none, uncontrollableCause := true,
        extensionRequestedOn := some 105, extensionDays := 30, extensionApproved := true,
        extensionApprovedOn := some 106 }
    let at115 : HandoverFacts :=
      { agreedHandoverDate := some 100, currentDay := 115, countFirst := false,
        receivedOn := some 115, uncontrollableCause := false,
        extensionRequestedOn := none, extensionDays := 0, extensionApproved := false }
    let at115None : HandoverFacts :=
      { at115 with receivedOn := none }
    let at116None : HandoverFacts :=
      { at115None with currentDay := 116 }
    let at116Late : HandoverFacts :=
      { at116None with receivedOn := some 116 }
    (art40Outcome base).automaticAbandonment = false ∧
    (art40Outcome base).releaseRequired = false ∧
    (art40Outcome base).reagreementPermitted = false ∧
    (art40Outcome at115).automaticAbandonment = false ∧
    (art40Outcome at115None).automaticAbandonment = false ∧
    (art40Outcome at116None).automaticAbandonment = true ∧
    (art40Outcome at116Late).automaticAbandonment = true := by
  decide

example :
    let base : HandoverFacts :=
      { agreedHandoverDate := some 100, currentDay := 130, countFirst := false,
        receivedOn := none, uncontrollableCause := true,
        extensionRequestedOn := some 105, extensionDays := 30, extensionApproved := true,
        extensionApprovedOn := some 106 }
    let day146 : HandoverFacts := { base with currentDay := 146 }
    let days31 : HandoverFacts := { base with extensionDays := 31 }
    let longLate : HandoverFacts := { days31 with currentDay := 200 }
    let unapproved : HandoverFacts :=
      { base with extensionApproved := false, extensionApprovedOn := none }
    let noCause : HandoverFacts := { base with uncontrollableCause := false }
    let noRequest : HandoverFacts := { base with extensionRequestedOn := none }
    let lateRequest : HandoverFacts := { base with extensionRequestedOn := some 116 }
    let at105 : HandoverFacts := { base with currentDay := 105 }
    let at116 : HandoverFacts := { base with currentDay := 116 }
    (art40Outcome base).extensionPermitted = true ∧
    (art40Outcome base).extensionEffective = true ∧
    (art40Outcome base).effectiveDeadline = some 145 ∧
    (art40Outcome base).automaticAbandonment = false ∧
    (art40Outcome day146).automaticAbandonment = true ∧
    (art40Outcome days31).extensionPermitted = false ∧
    (art40Outcome longLate).automaticAbandonment = true ∧
    (art40Outcome unapproved).automaticAbandonment = true ∧
    (art40Outcome noCause).extensionPermitted = false ∧
    (art40Outcome noRequest).extensionPermitted = false ∧
    (art40Outcome lateRequest).extensionPermitted = false ∧
    (art40Outcome at105).reagreementPermitted = true ∧
    (art40Outcome at116).reagreementPermitted = false := by
  decide

/-- 只改变首日计入口径时，末日相应移动一日，其余自动放弃规则保持同一结构。 -/
example :
    let base : HandoverFacts :=
      { agreedHandoverDate := some 100, currentDay := 115, countFirst := true,
        receivedOn := none, uncontrollableCause := false,
        extensionRequestedOn := none, extensionDays := 0, extensionApproved := false }
    let included : HandoverFacts := { base with countFirst := false }
    (art40Outcome base).effectiveDeadline = some 114 ∧
    (art40Outcome base).automaticAbandonment = true ∧
    (art40Outcome included).effectiveDeadline = some 115 ∧
    (art40Outcome included).automaticAbandonment = false := by
  decide

end CnLaw.Semantics.ExtraditionHandover
