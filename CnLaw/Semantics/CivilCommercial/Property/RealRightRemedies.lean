import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《民法典》第233至239条 · 物权保护请求与救济并用

依据 2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》（corpus/civil_code_property.md）。
区分程序途径、利害关系人请求确认、权利人请求返还或消除危险、实物修复与损害赔偿。单项请求逐一判断后再核两项并用的依据。
只判断本章明示的请求入口。具体途径的程序前提、无权占有的认定、责任归属、时效与重复受偿另核。第239条对并用保留个案判断。
每个输出只回答对应条款中的一个问题。事实尚待查明时用 .undetermined，不能以 .negated 代替。
-/

namespace CnLaw.Semantics.CivilCommercial.RealRightRemedies

open CnLaw CnLaw.Organization

/-- 第233条。物权受侵害时权利人可以通过和解、调解、仲裁、诉讼等途径解决。只核一般途径入口，具体仲裁协议、受案与诉讼条件另查。 -/
@[legal_model] structure ResolutionRouteFacts where
  /-- 申请人系所涉物权的权利人。 -/
  holder : FactStatus
  /-- 该项物权受到侵害。 -/
  infringed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art233ResolutionRoute :
    LegalModel (ResolutionRouteFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 233 "1"
       "物权受到侵害的，权利人可以通过和解、调解、仲裁、诉讼等途径解决。"
     methods := [.literal]
     conclusion := "物权受侵害时权利人可以通过和解、调解、仲裁、诉讼等途径解决。"
     scopeNote := "只核一般途径入口，具体仲裁协议、受案与诉讼条件另查。"
     externalFacts := ["申请人系所涉物权的权利人", "该项物权受到侵害"] },
   fun f =>
     f.holder.and f.infringed⟩

theorem art233_resolution_route_established_iff (f : ResolutionRouteFacts) :
    art233ResolutionRoute.expected f = .established ↔
      f.holder = .established ∧ f.infringed = .established := by
  unfold art233ResolutionRoute
  simp only [FactStatus.and_eq_established_iff]

theorem art233_resolution_route_negated_iff (f : ResolutionRouteFacts) :
    art233ResolutionRoute.expected f = .negated ↔
      f.holder = .negated ∨ f.infringed = .negated := by
  unfold art233ResolutionRoute
  simp only [FactStatus.and_eq_negated_iff]

example :
    art233ResolutionRoute.expected ⟨.established, .established⟩ = .established ∧
    art233ResolutionRoute.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art233ResolutionRoute.expected ⟨.negated, .established⟩ = .negated := by
  decide

/-- 第234条。利害关系人遇有物权归属或内容争议可以请求确认权利。请求人不必先取得确认结论，本条也未要求先有财产损害。 -/
@[legal_model] structure ConfirmationFacts where
  /-- 请求人对争议物权有利害关系。 -/
  interested : FactStatus
  /-- 物权归属有争议。 -/
  titleDisputed : FactStatus
  /-- 物权内容有争议。 -/
  contentDisputed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art234Confirmation :
    LegalModel (ConfirmationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 234 "1"
       "因物权的归属、内容发生争议的，利害关系人可以请求确认权利。"
     methods := [.literal]
     conclusion := "利害关系人遇有物权归属或内容争议可以请求确认权利。"
     scopeNote := "请求人不必先取得确认结论，本条也未要求先有财产损害。"
     externalFacts := ["请求人对争议物权有利害关系", "物权归属有争议", "物权内容有争议"] },
   fun f =>
     f.interested.and (f.titleDisputed.or f.contentDisputed)⟩

theorem art234_confirmation_established_iff (f : ConfirmationFacts) :
    art234Confirmation.expected f = .established ↔
      f.interested = .established ∧ (f.titleDisputed = .established ∨ f.contentDisputed =
      .established) := by
  unfold art234Confirmation
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art234_confirmation_negated_iff (f : ConfirmationFacts) :
    art234Confirmation.expected f = .negated ↔
      f.interested = .negated ∨ (f.titleDisputed = .negated ∧ f.contentDisputed = .negated) := by
  unfold art234Confirmation
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art234Confirmation.expected ⟨.established, .established, .negated⟩ = .established ∧
    art234Confirmation.expected ⟨.established, .negated, .established⟩ = .established ∧
    art234Confirmation.expected ⟨.established, .undetermined, .established⟩ = .established ∧
    art234Confirmation.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art234Confirmation.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art234Confirmation.expected ⟨.negated, .established, .established⟩ = .negated := by
  decide

/-- 第235条。仅初筛返还原物请求所涉的物权人身份、占有及占有依据。具体请求权能和受领人另核。 -/
@[legal_model] structure RecoveryFacts where
  /-- 请求人对该物享有物权。此项只核一般物权人身份，不预设其有权请求交付给本人。 -/
  holder : FactStatus
  /-- 对方实际占有所涉动产或不动产。 -/
  possession : FactStatus
  /-- 占有人有可对抗该请求人的占有依据。未查明时填待核。 -/
  basis : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art235Recovery :
    LegalModel (RecoveryFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 235 "1"
       "无权占有不动产或者动产的，权利人可以请求返还原物。"
     methods := [.literal]
     conclusion := "请求人享有物权、对方实际占有且无可对抗请求人的占有依据时，返还原物请求通过三项事实的初筛。"
     scopeNote := "肯定结果仅说明三项事实齐备。谁能请求返还、原物应交给谁，均须另核。不能仅凭抵押权推定应将原物交给抵押权人。占有依据尚未查明时保留待核。"
     externalFacts := ["请求人对所涉物享有物权", "对方实际占有所涉动产或不动产", "占有人有可对抗该请求人的占有依据"] },
   fun f =>
     (f.holder.and f.possession).and f.basis.not⟩

theorem art235_recovery_established_iff (f : RecoveryFacts) :
    art235Recovery.expected f = .established ↔
      (f.holder = .established ∧ f.possession = .established) ∧ f.basis = .negated := by
  unfold art235Recovery
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art235_recovery_negated_iff (f : RecoveryFacts) :
    art235Recovery.expected f = .negated ↔
      (f.holder = .negated ∨ f.possession = .negated) ∨ f.basis = .established := by
  unfold art235Recovery
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

example :
    -- 所有人和仅享抵押权者均可能满足这三项。受领依据待核时，初筛结果也不决定交给谁。
    art235Recovery.expected ⟨.established, .established, .negated⟩ = .established ∧
    art235Recovery.expected ⟨.established, .established, .established⟩ = .negated ∧
    -- 占有依据是初筛的输入，待核时不能按无依据处理。
    art235Recovery.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art235Recovery.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art235Recovery.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

/-- 第236条。已经妨害或者可能妨害物权时，权利人可请求排除妨害或消除危险。本项只判断请求入口，具体应采用何种措施仍取决于事实。 -/
@[legal_model] structure InterferenceReliefFacts where
  /-- 请求人为所涉权利人。 -/
  holder : FactStatus
  /-- 已经妨害物权。 -/
  interference : FactStatus
  /-- 存在妨害物权的可能。 -/
  threat : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art236InterferenceRelief :
    LegalModel (InterferenceReliefFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 236 "1"
       "妨害物权或者可能妨害物权的，权利人可以请求排除妨害或者消除危险。"
     methods := [.literal]
     conclusion := "已经妨害或者可能妨害物权时，权利人可请求排除妨害或消除危险。"
     scopeNote := "本项只判断请求入口，具体应采用何种措施仍取决于事实。"
     externalFacts := ["请求人为所涉权利人", "已经妨害物权", "存在妨害物权的可能"] },
   fun f =>
     f.holder.and (f.interference.or f.threat)⟩

theorem art236_interference_relief_established_iff (f : InterferenceReliefFacts) :
    art236InterferenceRelief.expected f = .established ↔
      f.holder = .established ∧ (f.interference = .established ∨ f.threat = .established) := by
  unfold art236InterferenceRelief
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art236_interference_relief_negated_iff (f : InterferenceReliefFacts) :
    art236InterferenceRelief.expected f = .negated ↔
      f.holder = .negated ∨ (f.interference = .negated ∧ f.threat = .negated) := by
  unfold art236InterferenceRelief
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art236InterferenceRelief.expected ⟨.established, .negated, .established⟩ = .established ∧
    art236InterferenceRelief.expected ⟨.established, .established, .negated⟩ = .established ∧
    art236InterferenceRelief.expected ⟨.established, .negated, .undetermined⟩ = .undetermined ∧
    art236InterferenceRelief.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art236InterferenceRelief.expected ⟨.negated, .established, .established⟩ = .negated := by
  decide

/-- 第237条。造成动产或不动产毁损时，权利人可以依法请求修理、重作、更换或恢复原状。只核同一物的毁损与因果关联，不判断每种措施是否可行。 -/
@[legal_model] structure PhysicalRestorationFacts where
  /-- 请求人为受损物的权利人。 -/
  holder : FactStatus
  /-- 动产或不动产已经毁损。 -/
  damaged : FactStatus
  /-- 所核行为造成该毁损。 -/
  caused : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art237PhysicalRestoration :
    LegalModel (PhysicalRestorationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 237 "1"
       "造成不动产或者动产毁损的，权利人可以依法请求修理、重作、更换或者恢复原状。"
     methods := [.literal]
     conclusion := "造成动产或不动产毁损时，权利人可以依法请求修理、重作、更换或恢复原状。"
     scopeNote := "只核同一物的毁损与因果关联，不判断每种措施是否可行。"
     externalFacts := ["请求人为受损物的权利人", "动产或不动产已经毁损", "所核行为造成该毁损"] },
   fun f =>
     (f.holder.and f.damaged).and f.caused⟩

theorem art237_physical_restoration_established_iff (f : PhysicalRestorationFacts) :
    art237PhysicalRestoration.expected f = .established ↔
      (f.holder = .established ∧ f.damaged = .established) ∧ f.caused = .established := by
  unfold art237PhysicalRestoration
  simp only [FactStatus.and_eq_established_iff]

theorem art237_physical_restoration_negated_iff (f : PhysicalRestorationFacts) :
    art237PhysicalRestoration.expected f = .negated ↔
      (f.holder = .negated ∨ f.damaged = .negated) ∨ f.caused = .negated := by
  unfold art237PhysicalRestoration
  simp only [FactStatus.and_eq_negated_iff]

example :
    art237PhysicalRestoration.expected ⟨.established, .established, .established⟩ = .established ∧
    art237PhysicalRestoration.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art237PhysicalRestoration.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art237PhysicalRestoration.expected ⟨.established, .negated, .undetermined⟩ = .negated := by
  decide

/-- 第238条。侵害物权并因此造成权利人损害时，可以依法请求损害赔偿或其他民事责任。仅核本条明列的损害与因果条件，归责原则和金额另核。 -/
@[legal_model] structure PropertyDamagesFacts where
  /-- 请求人是受侵害物权的权利人。 -/
  holder : FactStatus
  /-- 发生物权侵害。 -/
  infringement : FactStatus
  /-- 权利人受到损害。 -/
  harm : FactStatus
  /-- 损害由该物权侵害造成。 -/
  caused : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art238PropertyDamages :
    LegalModel (PropertyDamagesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 238 "1"
       "侵害物权，造成权利人损害的，权利人可以依法请求损害赔偿，也可以依法请求承担其他民事责任。"
     methods := [.literal]
     conclusion := "侵害物权并因此造成权利人损害时，可以依法请求损害赔偿或其他民事责任。"
     scopeNote := "仅核本条明列的损害与因果条件，归责原则和金额另核。"
     externalFacts := ["请求人是受侵害物权的权利人", "发生物权侵害", "权利人受到损害", "损害由该物权侵害造成"] },
   fun f =>
     ((f.holder.and f.infringement).and f.harm).and f.caused⟩

theorem art238_property_damages_established_iff (f : PropertyDamagesFacts) :
    art238PropertyDamages.expected f = .established ↔
      ((f.holder = .established ∧ f.infringement = .established) ∧ f.harm = .established) ∧
      f.caused = .established := by
  unfold art238PropertyDamages
  simp only [FactStatus.and_eq_established_iff]

theorem art238_property_damages_negated_iff (f : PropertyDamagesFacts) :
    art238PropertyDamages.expected f = .negated ↔
      ((f.holder = .negated ∨ f.infringement = .negated) ∨ f.harm = .negated) ∨ f.caused =
      .negated := by
  unfold art238PropertyDamages
  simp only [FactStatus.and_eq_negated_iff]

example :
    art238PropertyDamages.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art238PropertyDamages.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art238PropertyDamages.expected ⟨.established, .established, .established, .undetermined⟩ = .undetermined ∧
    art238PropertyDamages.expected ⟨.established, .established, .negated, .undetermined⟩ = .negated ∧
    art238PropertyDamages.expected ⟨.established, .negated, .established, .established⟩ = .negated := by
  decide

/-- 第239条。排除妨害或消除危险与赔偿各有依据且侵害情形支持并用时，两项可合并适用。复用第236、238条模型核对同一权利人的单项请求，并用受阻不消灭单项救济。 -/
@[legal_model] structure ConcurrentReliefFacts where
  /-- 请求人为同一物权的权利人。 -/
  holder : FactStatus
  /-- 已经妨害该物权。 -/
  interference : FactStatus
  /-- 存在妨害该物权的可能。 -/
  threat : FactStatus
  /-- 发生物权侵害。 -/
  infringement : FactStatus
  /-- 权利人受到损害。 -/
  harm : FactStatus
  /-- 损害由该物权侵害造成。 -/
  caused : FactStatus
  /-- 本案侵害情形支持排妨或防险与赔偿并用。 -/
  factsSupportPair : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art239ConcurrentRelief :
    LegalModel (ConcurrentReliefFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 239 "1"
       "本章规定的物权保护方式，可以单独适用，也可以根据权利被侵害的情形合并适用。"
     methods := [.literal]
     conclusion := "排除妨害或消除危险与赔偿各有依据且侵害情形支持并用时，两项可合并适用。"
     scopeNote := "复用第236、238条模型核对同一权利人的单项请求，并用受阻不消灭单项救济。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 236 "1"
       "妨害物权或者可能妨害物权的，权利人可以请求排除妨害或者消除危险。",
        .relatedProvision, "复用第236、238条模型核对同一权利人的单项请求，并用受阻不消灭单项救济。"⟩,
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 238 "1"
       "侵害物权，造成权利人损害的，权利人可以依法请求损害赔偿，也可以依法请求承担其他民事责任。",
        .relatedProvision, "复用第236、238条模型核对同一权利人的单项请求，并用受阻不消灭单项救济。"⟩]
     externalFacts := ["请求人为同一物权的权利人", "已经妨害该物权", "存在妨害该物权的可能", "发生物权侵害", "权利人受到损害", "损害由该物权侵害造成", "本案侵害情形支持排妨或防险与赔偿并用"] },
   fun f =>
     let protective := art236InterferenceRelief.expected ⟨f.holder, f.interference, f.threat⟩
     let damages := art238PropertyDamages.expected ⟨f.holder, f.infringement, f.harm, f.caused⟩
     (protective.and damages).and f.factsSupportPair⟩

theorem art239_concurrent_relief_established_iff (f : ConcurrentReliefFacts) :
    art239ConcurrentRelief.expected f = .established ↔
      ((f.holder = .established ∧ (f.interference = .established ∨ f.threat = .established))
      ∧ (((f.holder = .established ∧ f.infringement = .established) ∧ f.harm =
      .established) ∧ f.caused = .established)) ∧ f.factsSupportPair = .established := by
  unfold art239ConcurrentRelief art236InterferenceRelief art238PropertyDamages
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art239_concurrent_relief_negated_iff (f : ConcurrentReliefFacts) :
    art239ConcurrentRelief.expected f = .negated ↔
      ((f.holder = .negated ∨ (f.interference = .negated ∧ f.threat = .negated)) ∨
      (((f.holder = .negated ∨ f.infringement = .negated) ∨ f.harm = .negated) ∨
      f.caused = .negated)) ∨ f.factsSupportPair = .negated := by
  unfold art239ConcurrentRelief art236InterferenceRelief art238PropertyDamages
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art239ConcurrentRelief.expected ⟨.established, .established, .negated, .established, .established, .established, .established⟩ = .established ∧
    art239ConcurrentRelief.expected ⟨.established, .negated, .established, .established, .established, .established, .established⟩ = .established ∧
    art239ConcurrentRelief.expected ⟨.established, .negated, .established, .established, .negated, .undetermined, .established⟩ = .negated ∧
    art239ConcurrentRelief.expected ⟨.established, .established, .negated, .established, .established, .undetermined, .negated⟩ = .negated ∧
    art239ConcurrentRelief.expected ⟨.established, .undetermined, .negated, .established, .established, .established, .established⟩ = .undetermined ∧
    art239ConcurrentRelief.expected ⟨.established, .established, .established, .established, .undetermined, .established, .established⟩ = .undetermined ∧
    art239ConcurrentRelief.expected ⟨.established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art239ConcurrentRelief.expected ⟨.established, .established, .established, .established, .established, .established, .undetermined⟩ = .undetermined := by
  decide

-- 分开检查各模型的主引条款和辅助条款，避免数值逻辑正确但引文错位。
example :
    [art233ResolutionRoute.reading,
     art234Confirmation.reading,
     art235Recovery.reading,
     art236InterferenceRelief.reading,
     art237PhysicalRestoration.reading,
     art238PropertyDamages.reading,
     art239ConcurrentRelief.reading].map
      (fun r => ((r.source.provision.article.base, r.source.provision.paragraph),
        r.supporting.map (fun s => (s.source.provision.article.base, s.source.provision.paragraph)))) =
      [((233, "1"), []),
       ((234, "1"), []),
       ((235, "1"), []),
       ((236, "1"), []),
       ((237, "1"), []),
       ((238, "1"), []),
       ((239, "1"), [(236, "1"), (238, "1")])] := rfl

/-! ## 原文词项与法律概念

词表与判断函数共享同一版次、条款和辅助引文。词项仅表示列出的概念，
次序不表示法律优先级，未列举的情形不能据此推定为排除。每一词表单独检验原文与解码。 -/

/-- 第233条，解决途径的明示例举。 -/
@[legal_model, legal_non_action] inductive DisputeRoute where
  | negotiation | mediation | arbitration | litigation
  deriving DecidableEq, Repr

@[legal_model] def art233DisputeRouteTerms : LegalModel (List DisputeRoute) :=
  ⟨{ art233ResolutionRoute.reading with
     conclusion := "区分解决途径的明示例举。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.negotiation, .mediation, .arbitration, .litigation]⟩

@[legal_model] def art233DisputeRouteTermsMap :
    LegalModel.EnumerationMapping art233DisputeRouteTerms :=
  { entries :=
      [("和解", [.negotiation]),
       ("调解", [.mediation]),
       ("仲裁", [.arbitration]),
       ("诉讼", [.litigation])] }

example :
    art233DisputeRouteTermsMap.decode "和解" = some [.negotiation] ∧
    art233DisputeRouteTermsMap.decode "调解" = some [.mediation] ∧
    art233DisputeRouteTermsMap.decode "仲裁" = some [.arbitration] ∧
    art233DisputeRouteTermsMap.decode "诉讼" = some [.litigation] := by
  decide

/-- 第234条，请求确认权利时的争议对象。 -/
@[legal_model, legal_non_action] inductive DisputeObject where
  | title | content
  deriving DecidableEq, Repr

@[legal_model] def art234DisputeObjectTerms : LegalModel (List DisputeObject) :=
  ⟨{ art234Confirmation.reading with
     conclusion := "区分请求确认权利时的争议对象。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.title, .content]⟩

@[legal_model] def art234DisputeObjectTermsMap :
    LegalModel.EnumerationMapping art234DisputeObjectTerms :=
  { entries :=
      [("归属", [.title]),
       ("内容", [.content])] }

example :
    art234DisputeObjectTermsMap.decode "归属" = some [.title] ∧
    art234DisputeObjectTermsMap.decode "内容" = some [.content] := by
  decide

/-- 第235条，请求返还原物的客体。 -/
@[legal_model, legal_non_action] inductive PossessionObject where
  | immovable | movable
  deriving DecidableEq, Repr

@[legal_model] def art235PossessionObjectTerms : LegalModel (List PossessionObject) :=
  ⟨{ art235Recovery.reading with
     conclusion := "区分请求返还原物的客体。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.immovable, .movable]⟩

@[legal_model] def art235PossessionObjectTermsMap :
    LegalModel.EnumerationMapping art235PossessionObjectTerms :=
  { entries :=
      [("不动产", [.immovable]),
       ("动产", [.movable])] }

example :
    art235PossessionObjectTermsMap.decode "不动产" = some [.immovable] ∧
    art235PossessionObjectTermsMap.decode "动产" = some [.movable] := by
  decide

/-- 第236条，物权妨害及其风险所对应的请求。 -/
@[legal_model, legal_non_action] inductive PreventiveClaim where
  | removal | prevention
  deriving DecidableEq, Repr

@[legal_model] def art236PreventiveClaimTerms : LegalModel (List PreventiveClaim) :=
  ⟨{ art236InterferenceRelief.reading with
     conclusion := "区分物权妨害及其风险所对应的请求。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.removal, .prevention]⟩

@[legal_model] def art236PreventiveClaimTermsMap :
    LegalModel.EnumerationMapping art236PreventiveClaimTerms :=
  { entries :=
      [("排除妨害", [.removal]),
       ("消除危险", [.prevention])] }

example :
    art236PreventiveClaimTermsMap.decode "排除妨害" = some [.removal] ∧
    art236PreventiveClaimTermsMap.decode "消除危险" = some [.prevention] := by
  decide

/-- 第237条，毁损后的实物救济。 -/
@[legal_model, legal_non_action] inductive RepairForm where
  | repair | redo | replacement | restoration
  deriving DecidableEq, Repr

@[legal_model] def art237RepairFormTerms : LegalModel (List RepairForm) :=
  ⟨{ art237PhysicalRestoration.reading with
     conclusion := "区分毁损后的实物救济。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.repair, .redo, .replacement, .restoration]⟩

@[legal_model] def art237RepairFormTermsMap :
    LegalModel.EnumerationMapping art237RepairFormTerms :=
  { entries :=
      [("修理", [.repair]),
       ("重作", [.redo]),
       ("更换", [.replacement]),
       ("恢复原状", [.restoration])] }

example :
    art237RepairFormTermsMap.decode "修理" = some [.repair] ∧
    art237RepairFormTermsMap.decode "重作" = some [.redo] ∧
    art237RepairFormTermsMap.decode "更换" = some [.replacement] ∧
    art237RepairFormTermsMap.decode "恢复原状" = some [.restoration] := by
  decide

/-- 第238条，物权侵害致损后的责任形式。 -/
@[legal_model, legal_non_action] inductive DamagesClaim where
  | compensation | other
  deriving DecidableEq, Repr

@[legal_model] def art238DamagesClaimTerms : LegalModel (List DamagesClaim) :=
  ⟨{ art238PropertyDamages.reading with
     conclusion := "区分物权侵害致损后的责任形式。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.compensation, .other]⟩

@[legal_model] def art238DamagesClaimTermsMap :
    LegalModel.EnumerationMapping art238DamagesClaimTerms :=
  { entries :=
      [("损害赔偿", [.compensation]),
       ("承担其他民事责任", [.other])] }

example :
    art238DamagesClaimTermsMap.decode "损害赔偿" = some [.compensation] ∧
    art238DamagesClaimTermsMap.decode "承担其他民事责任" = some [.other] := by
  decide

/-- 第239条，本章保护方式的适用形式。 -/
@[legal_model, legal_non_action] inductive ApplicationMode where
  | individual | combined
  deriving DecidableEq, Repr

@[legal_model] def art239ApplicationModeTerms : LegalModel (List ApplicationMode) :=
  ⟨{ art239ConcurrentRelief.reading with
     conclusion := "区分本章保护方式的适用形式。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.individual, .combined]⟩

@[legal_model] def art239ApplicationModeTermsMap :
    LegalModel.EnumerationMapping art239ApplicationModeTerms :=
  { entries :=
      [("单独适用", [.individual]),
       ("合并适用", [.combined])] }

example :
    art239ApplicationModeTermsMap.decode "单独适用" = some [.individual] ∧
    art239ApplicationModeTermsMap.decode "合并适用" = some [.combined] := by
  decide

end CnLaw.Semantics.CivilCommercial.RealRightRemedies
