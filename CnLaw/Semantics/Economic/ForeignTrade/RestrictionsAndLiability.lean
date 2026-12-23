import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 中华人民共和国对外贸易法（2025-12-27 修订，主席令第六十七号，2026-03-01 施行）
全国人大官网原文：http://www.npc.gov.cn/npc/c2/c30834/202512/t20251227_450709.html

本模块覆盖《对外贸易法》适用边界与核心禁限、反制、法律责任链条：
- 第82条：单独关税区不适用本法的地域排除前提；
- 第13条第1、3款与第71条：国营贸易管理货物（含国家允许部分数量由非授权企业经营的但书例外）、海关不予放行、主管部门可处50万元以下罚款及情节严重时的3年内不受理申请或撤销其他授权；
- 第40条第1、2款：对境外个人、组织采取禁止或限制措施的三项法定情形，以及任何个人、组织不得为规避措施提供六类明列服务等支持、协助、便利的禁令；
- 第73、74、75、76条：货物/技术/服务贸易禁限与反规避违法的转致位阶差异（第73条第1款全归海关依法处理处罚；第73条第2款、第74条第1款仅“法律、行政法规”优先；第76条第1款扩大至“法律、行政法规、部门规章”优先）、共同兜底罚款50万元临界阶梯，以及1至3年与1至5年禁业期限分档；
- 第77条：依第40条第1款、第73至76条被“禁止”从事有关对外贸易活动且在禁止期限内的海关与金融联合阻断。

## 共用计量口径与模型边界
- 金额统一以整数分（`Nat`）计量，50万元 = `50000000` 分，“以上”“以下”均含本数。
- 拟定禁业期限以整数月（`Nat`）计量（1年计12个月，3年计36个月，5年计60个月），不替代公历按日折算或起算日顺延。
- 外部事实与法律适用状态采用三值 `FactStatus`（`established` / `negated` / `undetermined`），未查明的输入保持未定，合取中已知否定优先。
- 第72条（自由进出口技术合同备案登记罚款）已有既成模型 `CnLaw.Semantics.FixedFine.TradeFiling`（PR #1771），本模块不重复建模，仅在覆盖登记分片中补登记并在双语映射中交叉说明。
- 不判断刑事犯罪构成、具体行政裁量基准、单笔业务管辖分工或第80条军事/两用物项及文化产品特别法具体内容。
-/

namespace CnLaw.Semantics.Economic.ForeignTrade
open CnLaw CnLaw.Organization

/-! ## 第一节：第82条 — 单独关税区不适用本法 -/

@[legal_source] def art82 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 82, "1"⟩
  quotation := "中华人民共和国的单独关税区不适用本法。"

/-- 仅在已核定不属于中华人民共和国单独关税区时排除第82条阻却；单独关税区归属未查明时保持未定。 -/
@[legal_model] def lawApplicable (separateCustomsTerritory : FactStatus) : FactStatus :=
  separateCustomsTerritory.not

@[legal_model] def art82Applicability : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art82
     methods := [.literal]
     conclusion := "属于中华人民共和国单独关税区的，不适用本法；非单独关税区则不受本条排除。"
     scopeNote := "仅判断第82条地域适用排除，不判断第80条特别法优先或第81条边境贸易优惠。"
     externalFacts := ["涉案行为或主体是否属于中华人民共和国的单独关税区。"] },
   lawApplicable⟩

/-- 第82条地域适用成立的充要条件：已核定不属于单独关税区。 -/
theorem art82_applicable_iff (s : FactStatus) :
    art82Applicability.expected s = .established ↔ s = .negated := by
  cases s <;> decide

/-- 单独关税区直接排除适用，归属未定则保持未定。 -/
theorem art82_separate_customs_boundary :
    art82Applicability.expected .established = .negated ∧
    art82Applicability.expected .undetermined = .undetermined := by
  decide

/-! ## 第二节：第13条第1、3款与第71条 — 国营贸易管理货物与擅自进出口责任 -/

@[legal_source] def art13p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 13, "1"⟩
  quotation := "国家可以对部分货物的进出口实行国营贸易管理。实行国营贸易管理货物的进出口业务只能由经授权的企业经营；但是，国家允许部分数量的国营贸易管理货物的进出口业务由非授权企业经营的除外。"

@[legal_source] def art13p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 13, "3"⟩
  quotation := "违反本条第一款规定，擅自进出口实行国营贸易管理的货物的，海关不予放行。"

@[legal_source] def art71 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 71, "1"⟩
  quotation := "违反本法第十三条规定，未经授权擅自进出口实行国营贸易管理的货物的，国务院对外贸易主管部门或者国务院其他有关部门可以处五十万元以下罚款；情节严重的，可以自行政处罚决定生效之日起三年内，不受理违法行为人从事国营贸易管理货物进出口业务的申请，或者撤销已给予其从事其他国营贸易管理货物进出口的授权。"

/-- 核定是否违反第13条第1款：须同时核定本法适用、货物属国营贸易管理、实施进出口、未经授权，且不属于国家允许非授权企业经营部分数量的但书例外。 -/
@[legal_model] def stateTradingBreach
    (applicable stateTradingGoods traded authorized nonAuthQuotaAllowed : FactStatus) : FactStatus :=
  FactStatus.all [applicable, stateTradingGoods, traded, authorized.not, nonAuthQuotaAllowed.not]

@[legal_model] def stateTradingBreachModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art13p1
     methods := [.literal, .systematic]
     conclusion := "未经授权且不在国家允许非授权企业经营部分数量例外范围内，进出口实行国营贸易管理货物的，构成违反第13条第1款。"
     scopeNote := "不替代国营贸易目录或非国营贸易配额数量的行政核定。"
     supporting := [⟨art82, .relatedProvision, "单独关税区不适用本法。"⟩]
     externalFacts := ["本法地域适用、货物是否列入国营贸易管理目录、是否实施进出口、是否经授权、是否在国家允许非授权企业经营的部分数量范围内。"] },
   stateTradingBreach⟩

/-- 第13条第1款违法成立的充要条件，显式保留“国家允许非授权企业经营部分数量”但书。 -/
theorem art13_stateTradingBreach_iff (a g t auth q : FactStatus) :
    stateTradingBreachModel.expected a g t auth q = .established ↔
      a = .established ∧ g = .established ∧ t = .established ∧
      auth = .negated ∧ q = .negated := by
  have hnot : ∀ x : FactStatus, x.not = .established ↔ x = .negated := by
    intro x; cases x <;> decide
  change FactStatus.all [a, g, t, auth.not, q.not] = .established ↔ _
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hnot]

/-- 其余要件成立且未经授权时，第13条第1款但书例外直接决定是否构成违法。 -/
theorem art13_quota_exception_changes_outcome :
    stateTradingBreachModel.expected .established .established .established .negated .negated = .established ∧
    stateTradingBreachModel.expected .established .established .established .negated .established = .negated ∧
    stateTradingBreachModel.expected .established .established .established .negated .undetermined = .undetermined := by
  decide

/-- 第13条第3款：违反第13条第1款擅自进出口实行国营贸易管理货物的，海关应当不予放行。 -/
@[legal_model] def customsRefusalRequired (breach : FactStatus) : FactStatus := breach

@[legal_model] def art13p3CustomsModel : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art13p3
     methods := [.literal, .systematic]
     conclusion := "第13条第1款违法成立即触发海关不予放行；是否构成违法未定时海关不予放行结论亦保持未定。"
     scopeNote := "仅反映海关放行环节的法定后果，不替代海关查验与扣留程序。"
     supporting := [⟨art13p1, .relatedProvision, "第13条第1款的授权原则与非授权企业部分数量但书。"⟩]
     externalFacts := ["是否违反第13条第1款。"] },
   customsRefusalRequired⟩

theorem art13p3_customsRefusal_iff (b : FactStatus) :
    art13p3CustomsModel.expected b = .established ↔ b = .established :=
  Iff.rfl

/-- 第71条罚款上限（分）：条文用语为“可以处五十万元以下罚款”，0分表示依法不处以罚款，正额罚款不得超过50000000分（50万元）。 -/
@[legal_model] def art71FineWithinCap (fineFen : Nat) : Bool :=
  decide (fineFen ≤ 50000000)

@[legal_model] def art71FineCapModel : LegalModel (Nat → Bool) :=
  ⟨{ source := art71
     methods := [.literal]
     conclusion := "“可以处五十万元以下罚款”属于裁量性罚款，不处罚款（0分）或处不超过50000000分的罚款均在法定幅度内。"
     scopeNote := "仅检验拟处罚款额是否超出第71条法定上限，不判断违法前提成立或行政裁量合理性。"
     assumptions := ["金额以整数分计，50万元为50000000分；“以下”含本数；“可以处”允许不并处罚款（0分）。"]
     externalFacts := ["拟处罚款数额（分）。"] },
   art71FineWithinCap⟩

theorem art71_fineCap_iff (fineFen : Nat) :
    art71FineCapModel.expected fineFen = true ↔ fineFen ≤ 50000000 :=
  decide_eq_true_iff

theorem art71_fineCap_edges :
    art71FineCapModel.expected 0 = true ∧
    art71FineCapModel.expected 50000000 = true ∧
    art71FineCapModel.expected 50000001 = false := by
  decide

/-- 第71条情节严重时，明列的两项资格类措施，能否并处待复核。 -/
@[legal_model, legal_action] inductive StateTradingSeriousMeasure where
  | refuseApplicationThreeYears
  | revokeOtherAuthorization
  deriving DecidableEq, Repr

@[legal_model] def art71SeriousMeasures : LegalModel (List StateTradingSeriousMeasure) :=
  ⟨{ source := art71
     methods := [.literal]
     conclusion := "情节严重时明列两项后续措施：三年内不受理国营贸易申请，或者撤销已给予的其他国营贸易授权。"
     scopeNote := "仅限本条明列的两项措施；是否可同时适用由行政执法与法学复核结合条文“或者”确定。" },
   [.refuseApplicationThreeYears, .revokeOtherAuthorization]⟩

@[legal_model] def art71SeriousMeasureMapping :
    LegalModel.EnumerationMapping art71SeriousMeasures :=
  { entries :=
      [("不受理违法行为人从事国营贸易管理货物进出口业务的申请", [.refuseApplicationThreeYears]),
       ("撤销已给予其从事其他国营贸易管理货物进出口的授权", [.revokeOtherAuthorization])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def stateTradingSeriousActionConcepts :
    LegalModel (StateTradingSeriousMeasure → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := art71
     methods := [.literal]
     conclusion := "不受理申请对应采取行政限制措施，撤销既有授权对应撤销行为。"
     scopeNote := "仅提供跨专题抽象动作成分，具体适用仍受第71条违法前提、情节严重及生效行政处罚决定约束。" },
   fun
     | .refuseApplicationThreeYears => [.takeMeasure]
     | .revokeOtherAuthorization => [.revoke]⟩

/-- 审查日减去外部核定的三年届满日（天）。生效前提另验，届满当日计入，未核定时保留未定。 -/
@[legal_auxiliary "把可选整数日差与零的比较转为三值事实，届满日由外部核定"] private def nonpositiveDayOffset : Option Int → FactStatus
  | none => .undetermined
  | some d => FactStatus.ofBool (decide (d ≤ 0))

/-- 第71条仅以行政处罚决定生效为起点。两读法均限制不受理，另以 limitRevocation 指明是否也限制撤销。 -/
@[legal_model] def art71SeriousMeasureAllowed
    (breach serious adminPenaltyEffective : FactStatus)
    (daysFromExpiry : Option Int) (limitRevocation : Bool) (measure : StateTradingSeriousMeasure) : FactStatus :=
  match measure, limitRevocation with
  | .revokeOtherAuthorization, false => FactStatus.all [breach, serious, adminPenaltyEffective]
  | _, _ => FactStatus.all [breach, serious, adminPenaltyEffective, nonpositiveDayOffset daysFromExpiry]

@[legal_model] def art71SeriousMeasureModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Int → Bool → StateTradingSeriousMeasure → FactStatus) :=
  ⟨{ source := art71
     methods := [.literal, .systematic]
     conclusion := "情节严重且行政处罚决定已生效时，可在三年内不受理申请，或撤销其他国营贸易授权。"
     scopeNote := "条文未规定刑事判决作为本条起算点；“三年内”是否同时约束撤销其他授权保留待法学复核。"
     supporting := [⟨art13p1, .relatedProvision, "第13条第1款国营贸易违法构成与但书例外。"⟩]
     assumptions := ["含核定届满当日。limitRevocation 为假时仅限制不受理，为真时也限制撤销。"]
     externalFacts := ["违法事实、情节严重认定、截至审查日行政处罚决定是否生效及审查日与相应三年届满日的日差。"] },
   art71SeriousMeasureAllowed⟩

@[legal_auxiliary "可选整数日差非正的三值比较成立条件"] private theorem nonpositiveDayOffset_iff (d : Option Int) :
    nonpositiveDayOffset d = .established ↔ ∃ n : Int, d = some n ∧ n ≤ 0 := by
  cases d with
  | none => simp [nonpositiveDayOffset]
  | some n => by_cases h : n ≤ 0 <;> simp [nonpositiveDayOffset, FactStatus.ofBool, h]

theorem art71_seriousMeasure_iff (b s e : FactStatus) (d : Option Int) (limit : Bool) :
    (art71SeriousMeasureModel.expected b s e d limit .refuseApplicationThreeYears = .established ↔
      b = .established ∧ s = .established ∧ e = .established ∧ (∃ n : Int, d = some n ∧ n ≤ 0)) ∧
    (art71SeriousMeasureModel.expected b s e d limit .revokeOtherAuthorization = .established ↔
      b = .established ∧ s = .established ∧ e = .established ∧
        (limit = false ∨ ∃ n : Int, d = some n ∧ n ≤ 0)) := by
  cases limit <;> simp [art71SeriousMeasureModel, art71SeriousMeasureAllowed,
    FactStatus.all_eq_established_iff, nonpositiveDayOffset_iff]

theorem art71_seriousMeasure_day_boundary (limit : Bool) :
    art71SeriousMeasureModel.expected .established .established .established (some 0) limit .refuseApplicationThreeYears = .established ∧
    art71SeriousMeasureModel.expected .established .established .established (some 1) limit .refuseApplicationThreeYears = .negated := by
  cases limit <;> decide

/-! ## 第三节：第40条第1、2款 — 涉外反制/管控措施与反规避协助禁令 -/

@[legal_source] def art40p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 40, "1"⟩
  quotation := "国务院对外贸易主管部门可以对有下列情形之一的境外个人、组织，采取禁止或者限制其与中华人民共和国有关的货物、技术进出口以及国际服务贸易等措施：\n（一）危害中华人民共和国主权、安全、发展利益；\n（二）违反正常的市场交易原则，中断与中华人民共和国个人、组织的正常交易，严重损害中华人民共和国个人、组织合法权益；\n（三）对中华人民共和国个人、组织采取歧视性措施，严重损害中华人民共和国个人、组织合法权益。"

@[legal_source] def art40p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 40, "2"⟩
  quotation := "任何个人、组织不得为规避前款规定措施的行为，提供代理、货运、寄递、报关、仓储、第三方交易平台服务等支持、协助、便利。"

/-- 第40条第1款明列的三项触发情形。 -/
@[legal_model, legal_non_action] inductive CountermeasureGround where
  | harmSovereigntySecurityDevelopment
  | disruptNormalTransaction
  | discriminatoryMeasures
  deriving DecidableEq, Repr

@[legal_model] def art40Grounds : LegalModel (List CountermeasureGround) :=
  ⟨{ source := art40p1
     methods := [.literal]
     conclusion := "第40条第1款明列三项并列情形，满足其一即可成为采取反制/管控措施的实体事由。"
     scopeNote := "各项中“危害”“正常市场交易原则”“严重损害”等规范性要件均需外部认定。" },
   [.harmSovereigntySecurityDevelopment, .disruptNormalTransaction, .discriminatoryMeasures]⟩

@[legal_model] def art40GroundsMapping : LegalModel.EnumerationMapping art40Grounds :=
  { entries :=
      [("危害中华人民共和国主权、安全、发展利益", [.harmSovereigntySecurityDevelopment]),
       ("中断与中华人民共和国个人、组织的正常交易", [.disruptNormalTransaction]),
       ("对中华人民共和国个人、组织采取歧视性措施", [.discriminatoryMeasures])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第40条第1款明列的措施强度区分：禁止 vs 限制（该区分直接影响第77条联合阻断是否触发）。 -/
@[legal_model, legal_non_action] inductive MeasureKind where
  | prohibit
  | restrict
  deriving DecidableEq, Repr

@[legal_model] def art40MeasureKinds : LegalModel (List MeasureKind) :=
  ⟨{ source := art40p1
     methods := [.literal]
     conclusion := "第40条第1款明示措施包括“禁止”与“限制”（条文另含“等措施”开放表述，不在此穷尽）。"
     scopeNote := "仅刻画本款明列的禁止与限制两种强度，不穷尽“等措施”。" },
   [.prohibit, .restrict]⟩

@[legal_model] def art40MeasureKindsMapping : LegalModel.EnumerationMapping art40MeasureKinds :=
  { entries := [("禁止", [.prohibit]), ("限制", [.restrict])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第40条第1款措施采取前提：本法适用、对象为境外个人或组织、且具备三项法定情形之一。 -/
@[legal_model] def art40CountermeasureTrigger
    (applicable foreignSubject : FactStatus)
    (groundMet : CountermeasureGround → FactStatus) : FactStatus :=
  let anyGround :=
    (groundMet .harmSovereigntySecurityDevelopment).or
      ((groundMet .disruptNormalTransaction).or (groundMet .discriminatoryMeasures))
  FactStatus.all [applicable, foreignSubject, anyGround]

@[legal_model] def art40CountermeasureModel :
    LegalModel (FactStatus → FactStatus → (CountermeasureGround → FactStatus) → FactStatus) :=
  ⟨{ source := art40p1
     methods := [.literal, .systematic]
     conclusion := "对象须为境外个人或组织，且三项法定情形至少成立一项时，国务院对外贸易主管部门方有权依本款采取措施。"
     scopeNote := "条文为授权性“可以采取”，模型仅判断权限前提是否具备，不替代行政决定或公告程序。"
     supporting := [⟨art82, .relatedProvision, "单独关税区不适用本法。"⟩]
     externalFacts := ["本法地域适用、主体是否属于境外个人或组织、三项情形各自的事实与规范认定。"] },
   art40CountermeasureTrigger⟩

theorem art40p1_trigger_iff (a f : FactStatus) (g : CountermeasureGround → FactStatus) :
    art40CountermeasureModel.expected a f g = .established ↔
      a = .established ∧ f = .established ∧
      (g .harmSovereigntySecurityDevelopment = .established ∨
       g .disruptNormalTransaction = .established ∨
       g .discriminatoryMeasures = .established) := by
  have hor : ∀ x y : FactStatus, x.or y = .established ↔ x = .established ∨ y = .established := by
    intro x y; cases x <;> cases y <;> decide
  change FactStatus.all [a, f, (g .harmSovereigntySecurityDevelopment).or
    ((g .disruptNormalTransaction).or (g .discriminatoryMeasures))] = .established ↔ _
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hor]

/-- 非境外主体（境内个人或组织）不落入第40条第1款直接反制对象范围。 -/
theorem art40p1_domestic_subject_excluded (a : FactStatus) (g : CountermeasureGround → FactStatus) :
    art40CountermeasureModel.expected a .negated g = .negated := by
  change FactStatus.all [a, .negated, _] = .negated
  cases a <;> simp [FactStatus.all, FactStatus.and]

/-- 第40条第2款明列的六类规避协助服务。 -/
@[legal_model, legal_non_action] inductive EvasionSupportKind where
  | agency
  | freight
  | courier
  | customsDeclaration
  | warehousing
  | thirdPartyPlatform
  deriving DecidableEq, Repr

@[legal_model] def art40EvasionSupports : LegalModel (List EvasionSupportKind) :=
  ⟨{ source := art40p2
     methods := [.literal]
     conclusion := "第40条第2款明列代理、货运、寄递、报关、仓储、第三方交易平台服务六类行为，并以“等支持、协助、便利”保留兜底。"
     scopeNote := "其他未明列的支持、协助、便利在规则函数中以独立事实输入表达，不纳入明列枚举。" },
   [.agency, .freight, .courier, .customsDeclaration, .warehousing, .thirdPartyPlatform]⟩

@[legal_model] def art40EvasionSupportsMapping :
    LegalModel.EnumerationMapping art40EvasionSupports :=
  { entries :=
      [("代理", [.agency]),
       ("货运", [.freight]),
       ("寄递", [.courier]),
       ("报关", [.customsDeclaration]),
       ("仓储", [.warehousing]),
       ("第三方交易平台服务", [.thirdPartyPlatform])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第40条第2款反规避禁令：适用于“任何个人、组织”（不限于境外主体），须存在生效的第40条第1款措施、规避关联及明列六类或其他支持、协助、便利之一。 -/
@[legal_model] def art40EvasionBreach
    (applicable measureInEffect forEvasion : FactStatus)
    (listedSupport : EvasionSupportKind → FactStatus)
    (otherSupport : FactStatus) : FactStatus :=
  let anySupport :=
    (listedSupport .agency).or <|
    (listedSupport .freight).or <|
    (listedSupport .courier).or <|
    (listedSupport .customsDeclaration).or <|
    (listedSupport .warehousing).or <|
    (listedSupport .thirdPartyPlatform).or otherSupport
  FactStatus.all [applicable, measureInEffect, forEvasion, anySupport]

@[legal_model] def art40EvasionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → (EvasionSupportKind → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art40p2
     methods := [.literal, .systematic]
     conclusion := "任何个人、组织为规避第40条第1款措施提供六类明列服务或其他支持、协助、便利的，均违反本款。"
     scopeNote := "第2款主体无“境外”限制；是否明知或构成“为规避前款规定措施的行为”作为外部事实 `forEvasion` 核定。"
     supporting := [⟨art40p1, .relatedProvision, "前款规定措施的来源条款。"⟩,
                    ⟨art82, .relatedProvision, "单独关税区不适用本法。"⟩]
     externalFacts := ["本法适用、第40条第1款措施有效存在、行为系为规避该措施、是否提供明列服务或其他支持协助便利。"] },
   art40EvasionBreach⟩

/-- 第40条第2款违法成立的充要条件。 -/
theorem art40p2_evasion_iff (a m ev : FactStatus)
    (ls : EvasionSupportKind → FactStatus) (other : FactStatus) :
    art40EvasionModel.expected a m ev ls other = .established ↔
      a = .established ∧ m = .established ∧ ev = .established ∧
      (ls .agency = .established ∨ ls .freight = .established ∨
       ls .courier = .established ∨ ls .customsDeclaration = .established ∨
       ls .warehousing = .established ∨ ls .thirdPartyPlatform = .established ∨
       other = .established) := by
  have hor : ∀ x y : FactStatus, x.or y = .established ↔ x = .established ∨ y = .established := by
    intro x y; cases x <;> cases y <;> decide
  change FactStatus.all [a, m, ev, _] = .established ↔ _
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hor]

/-- 无生效第40条第1款措施或非为规避该措施的，不触发第40条第2款禁令。 -/
theorem art40p2_requires_measure_and_evasion
    (a : FactStatus) (ls : EvasionSupportKind → FactStatus) (other : FactStatus) :
    art40EvasionModel.expected a .negated .established ls other = .negated ∧
    art40EvasionModel.expected a .established .negated ls other = .negated := by
  constructor
  · change FactStatus.all [a, .negated, .established, _] = .negated
    cases a <;> simp [FactStatus.all, FactStatus.and]
  · change FactStatus.all [a, .established, .negated, _] = .negated
    cases a <;> simp [FactStatus.all, FactStatus.and]

/-! ## 第四节：第73、74、75、76条 — 转致位阶差异、共同兜底罚款档次与禁业期限分档 -/

@[legal_source] def art73p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 73, "1"⟩
  quotation := "进出口属于禁止进出口的货物的，或者未经许可擅自进出口属于限制进出口的货物的，由海关依照有关法律、行政法规的规定处理、处罚；构成犯罪的，依法追究刑事责任。"

@[legal_source] def art73p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 73, "2"⟩
  quotation := "进出口属于禁止进出口的技术的，或者未经许可擅自进出口属于限制进出口的技术的，或者未执行本法第十八条、第十九条规定的必要措施的，依照有关法律、行政法规的规定处理、处罚；法律、行政法规没有规定的，由国务院对外贸易主管部门责令改正，没收违法所得，违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款，没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款；构成犯罪的，依法追究刑事责任。"

@[legal_source] def art73p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 73, "3"⟩
  quotation := "自前两款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起，国务院对外贸易主管部门或者国务院其他有关部门可以在三年内不受理违法行为人提出的进出口配额或者许可证的申请，或者禁止违法行为人在一年以上三年以下的期限内从事有关货物或者技术进出口活动。"

@[legal_source] def art74p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 74, "1"⟩
  quotation := "从事属于禁止的国际服务贸易的，或者未经许可擅自从事属于限制的国际服务贸易的，或者未执行本法第二十九条、第三十条规定的必要措施的，依照有关法律、行政法规的规定处理、处罚；法律、行政法规没有规定的，由国务院对外贸易主管部门责令改正，没收违法所得，违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款，没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款；构成犯罪的，依法追究刑事责任。"

@[legal_source] def art74p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 74, "2"⟩
  quotation := "国务院对外贸易主管部门可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上三年以下的期限内从事有关国际服务贸易活动。"

@[legal_source] def art75p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 75, "1"⟩
  quotation := "违反本法第三十七条规定，依照有关法律、行政法规的规定处罚；构成犯罪的，依法追究刑事责任。"

@[legal_source] def art75p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 75, "2"⟩
  quotation := "国务院对外贸易主管部门可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上三年以下的期限内从事有关对外贸易活动。"

@[legal_source] def art76p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 76, "1"⟩
  quotation := "违反本法第四十条规定，与相关境外个人、组织进行对外贸易活动或者提供代理、货运、寄递、报关、仓储、第三方交易平台服务等支持、协助、便利的，依照有关法律、行政法规、部门规章的规定处理、处罚；法律、行政法规、部门规章没有规定的，由国务院对外贸易主管部门责令改正，没收违法所得，违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款，没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款；构成犯罪的，依法追究刑事责任。"

@[legal_source] def art76p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 76, "2"⟩
  quotation := "国务院对外贸易主管部门可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上五年以下的期限内从事有关对外贸易活动。"

/-- 第73条第1款、第73条第2款、第74条第1款、第76条第1款所涉四类违法通道，用于对比转致位阶与本法兜底罚款触发边界。 -/
@[legal_model, legal_non_action] inductive ViolationChannel where
  | goodsImportExport
  | techOrMeasures
  | serviceTradeOrMeasures
  | countermeasureViolation
  deriving DecidableEq, Repr

@[legal_model] def violationChannels : LegalModel (List ViolationChannel) :=
  ⟨{ source := art73p1
     methods := [.literal, .systematic]
     conclusion := "四条分别针对禁限货物进出口、禁限技术及第18/19条必要措施、禁限国际服务贸易及第29/30条必要措施、违反第40条反制及反规避义务设立不同转致层级。"
     scopeNote := "不包含第71条国营贸易、第72条自由技术备案及第75条（全由有关法律、行政法规处罚且无本法兜底罚款）。"
     supporting :=
       [⟨art73p2, .relatedProvision, "第73条第2款技术进出口与必要措施通道。"⟩,
        ⟨art74p1, .relatedProvision, "第74条第1款国际服务贸易与必要措施通道。"⟩,
        ⟨art76p1, .relatedProvision, "第76条第1款违反第40条通道。"⟩] },
   [.goodsImportExport, .techOrMeasures, .serviceTradeOrMeasures, .countermeasureViolation]⟩

@[legal_model] def violationChannelsMapping : LegalModel.EnumerationMapping violationChannels :=
  { entries :=
      [("进出口属于禁止进出口的货物", [.goodsImportExport]),
       ("进出口属于禁止进出口的技术", [.techOrMeasures]),
       ("从事属于禁止的国际服务贸易", [.serviceTradeOrMeasures]),
       ("违反本法第四十条规定", [.countermeasureViolation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 判定是否触发国务院对外贸易主管部门的兜底罚款档（责令改正、没收违法所得、50万元门槛/1至5倍罚款）：
- 第73条第1款（货物）：不设本法兜底罚款，一律由海关依照有关法律、行政法规处理处罚；
- 第73条第2款（技术/第18、19条必要措施）与第74条第1款（国际服务贸易/第29、30条必要措施）：仅在“法律、行政法规没有规定的”情形触发，部门规章不排除本法兜底罚款；
- 第76条第1款（违反第40条）：在“法律、行政法规、部门规章没有规定的”情形触发，部门规章（如《不可靠实体清单规定》）已作规定的优先适用该规章。 -/
@[legal_model] def fallbackFineTrigger
    (ch : ViolationChannel)
    (applicable violation coveredByLawOrAdminReg coveredByDeptRule : FactStatus) : FactStatus :=
  match ch with
  | .goodsImportExport => .negated
  | .techOrMeasures | .serviceTradeOrMeasures =>
      FactStatus.all [applicable, violation, coveredByLawOrAdminReg.not]
  | .countermeasureViolation =>
      FactStatus.all [applicable, violation, coveredByLawOrAdminReg.not, coveredByDeptRule.not]

@[legal_model] def fallbackFineTriggerModel :
    LegalModel (ViolationChannel → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art73p2
     methods := [.literal, .systematic]
     conclusion := "四类通道的兜底触发条件存在两重制度边界：第73条第1款货物完全不进入本法兜底罚款；第76条第1款相比第73条第2款、第74条第1款增加了“部门规章”优先转致层。"
     scopeNote := "不替代《海关法》《技术进出口管理条例》《不可靠实体清单规定》等具体外部规范的适用判断。"
     supporting :=
       [⟨art73p1, .relatedProvision, "第73条第1款货物违法由海关依法处理处罚，无本法兜底罚款。"⟩,
        ⟨art74p1, .relatedProvision, "第74条第1款仅以法律、行政法规没有规定为兜底前提。"⟩,
        ⟨art76p1, .relatedProvision, "第76条第1款以法律、行政法规、部门规章没有规定为兜底前提。"⟩,
        ⟨art82, .relatedProvision, "单独关税区不适用本法。"⟩]
     externalFacts := ["本法地域适用、对应违法行为成立、有关法律/行政法规是否已作规定、有关部门规章是否已作规定。"] },
   fallbackFineTrigger⟩

/-- 第73条第1款货物违法恒不触发国务院对外贸易主管部门的兜底罚款档。 -/
theorem fallback_goods_never_applies (a v lr dr : FactStatus) :
    fallbackFineTriggerModel.expected .goodsImportExport a v lr dr = .negated := rfl

/-- 第73条第2款与第74条第1款兜底罚款触发充要条件（部门规章不阻断本法兜底）。 -/
theorem fallback_tech_service_iff (a v lr dr : FactStatus) :
    (fallbackFineTriggerModel.expected .techOrMeasures a v lr dr = .established ↔
      a = .established ∧ v = .established ∧ lr = .negated) ∧
    (fallbackFineTriggerModel.expected .serviceTradeOrMeasures a v lr dr = .established ↔
      a = .established ∧ v = .established ∧ lr = .negated) := by
  have hnot : ∀ x : FactStatus, x.not = .established ↔ x = .negated := by
    intro x; cases x <;> decide
  have h : FactStatus.all [a, v, lr.not] = .established ↔
      a = .established ∧ v = .established ∧ lr = .negated := by
    rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hnot]
  exact ⟨h, h⟩

/-- 第76条第1款兜底罚款触发充要条件（法律、行政法规、部门规章均无规定方触发）。 -/
theorem fallback_art76_iff (a v lr dr : FactStatus) :
    fallbackFineTriggerModel.expected .countermeasureViolation a v lr dr = .established ↔
      a = .established ∧ v = .established ∧ lr = .negated ∧ dr = .negated := by
  have hnot : ∀ x : FactStatus, x.not = .established ↔ x = .negated := by
    intro x; cases x <;> decide
  change FactStatus.all [a, v, lr.not, dr.not] = .established ↔ _
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hnot]

/-- 跨条位阶不对称性：仅有部门规章作出处罚规定、而法律和行政法规未作规定时，第73条第2款与第74条第1款仍触发本法兜底罚款，而第76条第1款转致优先该部门规章。 -/
theorem fallback_dept_rule_asymmetry :
    fallbackFineTriggerModel.expected .techOrMeasures .established .established .negated .established = .established ∧
    fallbackFineTriggerModel.expected .serviceTradeOrMeasures .established .established .negated .established = .established ∧
    fallbackFineTriggerModel.expected .countermeasureViolation .established .established .negated .established = .negated := by
  decide

/-- 上位法或配套规章是否已作规定尚未查明时，兜底罚款保持未定，不静默假设“没有规定”。 -/
theorem fallback_unverified_preemption_pending :
    fallbackFineTriggerModel.expected .techOrMeasures .established .established .undetermined .negated = .undetermined ∧
    fallbackFineTriggerModel.expected .countermeasureViolation .established .established .negated .undetermined = .undetermined := by
  decide

/-- 第73条第2款、第74条第1款、第76条第1款共用的法定兜底罚款上下限（整数分）。
- 违法所得 `< 50000000` 分（含 `0` 分，即没有违法所得）：`(1, 50000000)`；
- 违法所得 `≥ 50000000` 分（50万元以上含本数）：`(proceedsFen, 5 * proceedsFen)`。 -/
@[legal_model] def fallbackFineBoundsFen (proceedsFen : Nat) : Nat × Nat :=
  if 50000000 ≤ proceedsFen then
    (proceedsFen, 5 * proceedsFen)
  else
    (1, 50000000)

@[legal_model] def fallbackFineBoundsModel : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := art73p2
     methods := [.literal, .systematic]
     conclusion := "三条共用同一50万元分档结构：不足50万元或无违法所得处50万元以下罚款，50万元以上处1至5倍罚款。"
     scopeNote := "仅计算已进入兜底罚款档时的法定区间，不含没收违法所得数额本身及《行政处罚法》从轻减轻规则。"
     supporting :=
       [⟨art74p1, .relatedProvision, "第74条第1款采用完全一致的50万元/1至5倍兜底罚款公式。"⟩,
        ⟨art76p1, .relatedProvision, "第76条第1款采用完全一致的50万元/1至5倍兜底罚款公式。"⟩]
     assumptions := ["金额以整数分计；“处五十万元以下罚款”为必处正额罚款，下限取最小正整数1分；“以上”“以下”均含本数。"]
     externalFacts := ["经核定的违法所得金额（分）。"] },
   fallbackFineBoundsFen⟩

/-- 检验拟处罚款额（分）是否落入第73条第2款、第74条第1款、第76条第1款共同兜底罚款区间。 -/
@[legal_model] def fallbackFineAdmissible (proceedsFen fineFen : Nat) : Bool :=
  let (lo, hi) := fallbackFineBoundsFen proceedsFen
  decide (lo ≤ fineFen ∧ fineFen ≤ hi)

@[legal_model] def fallbackFineAdmissibleModel : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := art73p2
     methods := [.literal, .systematic]
     conclusion := "拟处罚款额须同时满足对应档次的法定下限与上限（含两端点）。"
     scopeNote := "仅在兜底罚款已触发时适用；未触发兜底罚款时应先依 `fallbackFineTrigger` 排除。"
     supporting :=
       [⟨art74p1, .relatedProvision, "第74条第1款共同兜底罚款区间。"⟩,
        ⟨art76p1, .relatedProvision, "第76条第1款共同兜底罚款区间。"⟩]
     assumptions := ["0分不落入必处正额罚款区间（漏罚）；具体裁量基准需另查。"]
     externalFacts := ["经核定的违法所得金额（分）与拟处罚款金额（分）。"] },
   fallbackFineAdmissible⟩

theorem fallbackFine_below_iff (p f : Nat) (hp : p < 50000000) :
    fallbackFineAdmissibleModel.expected p f = true ↔ 1 ≤ f ∧ f ≤ 50000000 := by
  change decide ((fallbackFineBoundsFen p).1 ≤ f ∧ f ≤ (fallbackFineBoundsFen p).2) = true ↔ _
  have hnot : ¬ (50000000 ≤ p) := by omega
  simp [fallbackFineBoundsFen, hnot]

theorem fallbackFine_atOrAbove_iff (p f : Nat) (hp : 50000000 ≤ p) :
    fallbackFineAdmissibleModel.expected p f = true ↔ p ≤ f ∧ f ≤ 5 * p := by
  change decide ((fallbackFineBoundsFen p).1 ≤ f ∧ f ≤ (fallbackFineBoundsFen p).2) = true ↔ _
  simp [fallbackFineBoundsFen, hp]

/-- 50万元（50000000分）临界点精确跃迁性质：
1. 违法所得 49,999,999 分时，罚款区间为 `[1, 50,000,000]`；
2. 违法所得恰好 50,000,000 分时，罚款区间跃升为 `[50,000,000, 250,000,000]`；
3. 下档上限与上档下限恰在 50,000,000 分相接（无边界真空、无下限倒挂），但法定罚款上限在 1 分增量处形成 +200,000,000 分（+200万元）政策性阶梯。 -/
theorem fallbackFine_threshold_step :
    fallbackFineBoundsModel.expected 49999999 = (1, 50000000) ∧
    fallbackFineBoundsModel.expected 50000000 = (50000000, 250000000) ∧
    (fallbackFineBoundsModel.expected 49999999).2 = (fallbackFineBoundsModel.expected 50000000).1 ∧
    (fallbackFineBoundsModel.expected 50000000).2 - (fallbackFineBoundsModel.expected 49999999).2 = 200000000 := by
  decide

/-- 共同兜底罚款上下限关于违法所得全称单调不减（不存在下限或上限倒挂）。 -/
theorem fallbackFine_bounds_monotone (p₁ p₂ : Nat) (h : p₁ ≤ p₂) :
    (fallbackFineBoundsModel.expected p₁).1 ≤ (fallbackFineBoundsModel.expected p₂).1 ∧
    (fallbackFineBoundsModel.expected p₁).2 ≤ (fallbackFineBoundsModel.expected p₂).2 := by
  change (fallbackFineBoundsFen p₁).1 ≤ (fallbackFineBoundsFen p₂).1 ∧
    (fallbackFineBoundsFen p₁).2 ≤ (fallbackFineBoundsFen p₂).2
  unfold fallbackFineBoundsFen
  split <;> split <;> simp <;> omega

/-- 禁止从事有关对外贸易活动的法定依据条款（第77条明列范围，外加第71条用于对比排除）。 -/
@[legal_model, legal_non_action] inductive ProhibitionBasis where
  | art40p1
  | art73
  | art74
  | art75
  | art76
  | art71
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于对比第71条国营贸易不受理申请或撤销授权不在第77条明列禁止依据范围内，不是第77条明列项"] ProhibitionBasis.art71

/-- 按条款检验禁业期限（整月数 `months`）是否在法定区间内：
- 第73条第3款、第74条第2款、第75条第2款：“一年以上三年以下” → `some (12 ≤ m ∧ m ≤ 36)`；
- 第76条第2款：“一年以上五年以下” → `some (12 ≤ m ∧ m ≤ 60)`；
- 第40条第1款：条文未明定固定年限区间 → `none`（由主管部门决定确定，待法学复核其与第77条“在禁止期限内”的衔接）；
- 第71条：本条不设一般对外贸易禁业期限 → `none`。 -/
@[legal_model] def prohibitionMonthsAllowed (basis : ProhibitionBasis) (months : Nat) : Option Bool :=
  match basis with
  | .art73 | .art74 | .art75 => some (decide (12 ≤ months ∧ months ≤ 36))
  | .art76 => some (decide (12 ≤ months ∧ months ≤ 60))
  | .art40p1 | .art71 => none

@[legal_model] def prohibitionMonthsModel : LegalModel (ProhibitionBasis → Nat → Option Bool) :=
  ⟨{ source := art73p3
     methods := [.literal, .systematic]
     conclusion := "第73、74、75条的从业禁止期限均为1至3年（12至36个月），第76条加重为1至5年（12至60个月）；第40条第1款未规定固定年限区间。"
     scopeNote := "仅校验明示禁业年限区间，不替代第73条第3款另列的“三年内不受理配额/许可证申请”或第40条第1款个案决定的期限审查。"
     supporting :=
       [⟨art74p2, .relatedProvision, "第74条第2款1至3年国际服务贸易禁业。"⟩,
        ⟨art75p2, .relatedProvision, "第75条第2款1至3年对外贸易禁业。"⟩,
        ⟨art76p2, .relatedProvision, "第76条第2款1至5年对外贸易禁业。"⟩,
        ⟨art40p1, .relatedProvision, "第40条第1款采取禁止或者限制措施，未在条文中明定上下限年数。"⟩]
     assumptions := ["期限以整月计量，1年=12个月，3年=36个月，5年=60个月，“以上”“以下”均含本数。"]
     externalFacts := ["决定设定的禁业月数。"] },
   prohibitionMonthsAllowed⟩

theorem prohibition_months_art73_74_75_iff (m : Nat) :
    (prohibitionMonthsModel.expected .art73 m = some true ↔ 12 ≤ m ∧ m ≤ 36) ∧
    (prohibitionMonthsModel.expected .art74 m = some true ↔ 12 ≤ m ∧ m ≤ 36) ∧
    (prohibitionMonthsModel.expected .art75 m = some true ↔ 12 ≤ m ∧ m ≤ 36) := by
  have h : (some (decide (12 ≤ m ∧ m ≤ 36)) = some true) ↔ 12 ≤ m ∧ m ≤ 36 := by
    simp
  exact ⟨h, h, h⟩

theorem prohibition_months_art76_iff (m : Nat) :
    prohibitionMonthsModel.expected .art76 m = some true ↔ 12 ≤ m ∧ m ≤ 60 := by
  change (some (decide (12 ≤ m ∧ m ≤ 60)) = some true) ↔ _
  simp

/-- 第76条第2款禁业上限严格宽于第73、74、75条：37至60个月仅在第76条第2款下合法。 -/
theorem prohibition_months_art76_strictly_wider (m : Nat) (hlo : 37 ≤ m) (hhi : m ≤ 60) :
    prohibitionMonthsModel.expected .art76 m = some true ∧
    prohibitionMonthsModel.expected .art73 m = some false ∧
    prohibitionMonthsModel.expected .art74 m = some false ∧
    prohibitionMonthsModel.expected .art75 m = some false := by
  change (some (decide (12 ≤ m ∧ m ≤ 60)) = some true) ∧
    (some (decide (12 ≤ m ∧ m ≤ 36)) = some false) ∧
    (some (decide (12 ≤ m ∧ m ≤ 36)) = some false) ∧
    (some (decide (12 ≤ m ∧ m ≤ 36)) = some false)
  have h1 : 12 ≤ m ∧ m ≤ 60 := ⟨by omega, hhi⟩
  simp [h1]
  omega

/-- 第40条第1款正文未规定固定禁业年限上下限（返回 `none`）。 -/
theorem prohibition_months_art40p1_unspecified (m : Nat) :
    prohibitionMonthsModel.expected .art40p1 m = none := rfl

/-- 第73条第3款、第74条第2款、第75条第2款、第76条第2款禁业决定的前提校验：
本法适用、前款行政处罚决定生效或刑事处罚判决生效（二选一），且禁业月数落入对应法定区间。 -/
@[legal_model] def statutoryProhibitionAllowed
    (basis : ProhibitionBasis)
    (applicable adminPenaltyEffective criminalJudgmentEffective : FactStatus)
    (months : Nat) : FactStatus :=
  let predicateEffective := adminPenaltyEffective.or criminalJudgmentEffective
  match prohibitionMonthsAllowed basis months with
  | some ok => FactStatus.all [applicable, predicateEffective, FactStatus.ofBool ok]
  | none => .negated

@[legal_model] def statutoryProhibitionModel :
    LegalModel (ProhibitionBasis → FactStatus → FactStatus → FactStatus → Nat → FactStatus) :=
  ⟨{ source := art75p2
     methods := [.literal, .systematic]
     conclusion := "第73至76条的从业禁止均以对应前款行政处罚决定生效或刑事处罚判决生效为起算前提，并受各自法定年限区间约束。"
     scopeNote := "第40条第1款采取禁止措施不以前置行政/刑事处罚为前提，因此不由本函数判定；第71条无一般对外贸易从业禁止授权。"
     supporting :=
       [⟨art73p3, .relatedProvision, "第73条第3款1至3年货物或技术进出口禁业。"⟩,
        ⟨art74p2, .relatedProvision, "第74条第2款1至3年国际服务贸易禁业。"⟩,
        ⟨art75p1, .relatedProvision, "第75条第1款违反第37条的行政或刑事责任前提。"⟩,
        ⟨art76p2, .relatedProvision, "第76条第2款1至5年对外贸易禁业。"⟩]
     externalFacts := ["本法适用、前款行政处罚决定或刑事处罚判决是否生效、拟定禁业月数。"] },
   statutoryProhibitionAllowed⟩

theorem art74_prohibition_iff (a adm crim : FactStatus) (m : Nat) :
    statutoryProhibitionModel.expected .art74 a adm crim m = .established ↔
      a = .established ∧ (adm = .established ∨ crim = .established) ∧ 12 ≤ m ∧ m ≤ 36 := by
  change FactStatus.all [a, adm.or crim, FactStatus.ofBool (decide (12 ≤ m ∧ m ≤ 36))] = .established ↔ _
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  have hor : adm.or crim = .established ↔ adm = .established ∨ crim = .established := by
    cases adm <;> cases crim <;> decide
  rw [hor]
  by_cases hm : 12 ≤ m ∧ m ≤ 36
  · simp [hm, FactStatus.ofBool]
  · simp [hm, FactStatus.ofBool]

theorem art75_prohibition_iff (a adm crim : FactStatus) (m : Nat) :
    statutoryProhibitionModel.expected .art75 a adm crim m = .established ↔
      a = .established ∧ (adm = .established ∨ crim = .established) ∧ 12 ≤ m ∧ m ≤ 36 := by
  change FactStatus.all [a, adm.or crim, FactStatus.ofBool (decide (12 ≤ m ∧ m ≤ 36))] = .established ↔ _
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  have hor : adm.or crim = .established ↔ adm = .established ∨ crim = .established := by
    cases adm <;> cases crim <;> decide
  rw [hor]
  by_cases hm : 12 ≤ m ∧ m ≤ 36
  · simp [hm, FactStatus.ofBool]
  · simp [hm, FactStatus.ofBool]

theorem art76_prohibition_iff (a adm crim : FactStatus) (m : Nat) :
    statutoryProhibitionModel.expected .art76 a adm crim m = .established ↔
      a = .established ∧ (adm = .established ∨ crim = .established) ∧ 12 ≤ m ∧ m ≤ 60 := by
  change FactStatus.all [a, adm.or crim, FactStatus.ofBool (decide (12 ≤ m ∧ m ≤ 60))] = .established ↔ _
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  have hor : adm.or crim = .established ↔ adm = .established ∨ crim = .established := by
    cases adm <;> cases crim <;> decide
  rw [hor]
  by_cases hm : 12 ≤ m ∧ m ≤ 60
  · simp [hm, FactStatus.ofBool]
  · simp [hm, FactStatus.ofBool]

/-- 第73条第3款前段：自第73条第1、2款行政处罚决定生效或刑事处罚判决生效之日起，可在三年内不受理进出口配额或许可证申请。 -/
@[legal_model] def art73QuotaRefusalAllowed
    (applicable adminPenaltyEffective criminalJudgmentEffective : FactStatus)
    (daysFromExpiry : Option Int) : FactStatus :=
  FactStatus.all
    [applicable, adminPenaltyEffective.or criminalJudgmentEffective,
     nonpositiveDayOffset daysFromExpiry]

@[legal_model] def art73QuotaRefusalModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Int → FactStatus) :=
  ⟨{ source := art73p3
     methods := [.literal]
     conclusion := "自第73条前两款行政处罚决定生效之日或刑事处罚判决生效之日起三年内，可不受理违法行为人提出的进出口配额或许可证申请。"
     scopeNote := "此项措施为“不受理申请”，不同于后段的“禁止从事有关货物或者技术进出口活动”，本身不直接触发第77条金融结售汇阻断。"
     assumptions := ["含核定的三年届满当日。"]
     externalFacts := ["本法适用、第73条前两款行政处罚决定或刑事判决是否生效、审查日与相应三年届满日的日差。"] },
   art73QuotaRefusalAllowed⟩

theorem art73_quota_refusal_iff (a adm crim : FactStatus) (d : Option Int) :
    art73QuotaRefusalModel.expected a adm crim d = .established ↔
      a = .established ∧ (adm = .established ∨ crim = .established) ∧ ∃ n : Int, d = some n ∧ n ≤ 0 := by
  change FactStatus.all [a, adm.or crim, nonpositiveDayOffset d] = .established ↔ _
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, nonpositiveDayOffset_iff]
  have hor : adm.or crim = .established ↔ adm = .established ∨ crim = .established := by
    cases adm <;> cases crim <;> decide
  rw [hor]

theorem art73_quota_refusal_day_boundary :
    art73QuotaRefusalModel.expected .established .established .negated (some 0) = .established ∧
    art73QuotaRefusalModel.expected .established .established .negated (some 1) = .negated ∧
    art73QuotaRefusalModel.expected .established .negated .established (some 0) = .established ∧
    art73QuotaRefusalModel.expected .established .negated .established (some 1) = .negated := by
  decide

/-! ## 第五节：第77条 — 海关与金融联合执行阻断 -/

@[legal_source] def art77 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_020", "2025-12-27", 77, "1"⟩
  quotation := "依照本法第四十条第一款、第七十三条至第七十六条规定被禁止从事有关对外贸易活动的，在禁止期限内，海关根据有关禁止决定不予办理有关进出口货物报关验放手续，中国人民银行、外汇管理部门、金融机构根据有关禁止决定不予办理有关结汇、售汇手续和收汇、付汇、跨境人民币结算等资金收付手续。"

/-- 第77条明列的五项禁止依据条款（第40条第1款及第73至76条），不包含第71条。 -/
@[legal_model] def art77ListedBases : List ProhibitionBasis :=
  [.art40p1, .art73, .art74, .art75, .art76]

@[legal_model] def art77ListedBasesModel : LegalModel (List ProhibitionBasis) :=
  ⟨{ source := art77
     methods := [.literal]
     conclusion := "第77条仅适用于依第40条第1款及第73至76条被禁止从事有关对外贸易活动的情形。"
     scopeNote := "第71条国营贸易不受理申请/撤销授权与第72条备案罚款均不在本条列举依据内。" },
   art77ListedBases⟩

@[legal_model] def art77ListedBasesMapping :
    LegalModel.EnumerationMapping art77ListedBasesModel :=
  { entries :=
      [("第四十条第一款", [.art40p1]),
       ("第七十三条至第七十六条", [.art73, .art74, .art75, .art76])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第77条明列的四类协同阻断执行主体。 -/
@[legal_model, legal_non_action] inductive JointEnforcementAgency where
  | customs
  | pboc
  | fxAuthority
  | financialInstitution
  deriving DecidableEq, Repr

@[legal_model] def art77AgenciesModel : LegalModel (List JointEnforcementAgency) :=
  ⟨{ source := art77
     methods := [.literal]
     conclusion := "第77条明列海关、中国人民银行、外汇管理部门、金融机构四类协同执行主体。"
     scopeNote := "海关负责不予办理进出口货物报关验放手续；人民银行、外汇管理部门、金融机构负责不予办理结售汇与收付汇、跨境人民币结算等资金收付手续。" },
   [.customs, .pboc, .fxAuthority, .financialInstitution]⟩

@[legal_model] def art77AgenciesMapping :
    LegalModel.EnumerationMapping art77AgenciesModel :=
  { entries :=
      [("海关", [.customs]),
       ("中国人民银行", [.pboc]),
       ("外汇管理部门", [.fxAuthority]),
       ("金融机构", [.financialInstitution])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第77条海关与金融联合阻断的触发判定：
1. 本法地域适用；
2. 禁止依据属于第40条第1款、第73至76条之一；
3. 措施强度为“禁止”（单纯依第40条第1款采取“限制”措施或依第73条第3款仅“不受理申请”不满足“被禁止”文义）；
4. 有关禁止决定已依法作出且当前处于禁止期限内。 -/
@[legal_model] def jointEnforcementBlock
    (applicable : FactStatus)
    (basis : ProhibitionBasis)
    (measure : MeasureKind)
    (prohibitionDecisionIssued withinProhibitionTerm : FactStatus) : FactStatus :=
  FactStatus.all
    [applicable,
     FactStatus.ofBool (art77ListedBases.contains basis),
     FactStatus.ofBool (measure == .prohibit),
     prohibitionDecisionIssued,
     withinProhibitionTerm]

@[legal_model] def art77JointEnforcementModel :
    LegalModel (FactStatus → ProhibitionBasis → MeasureKind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art77
     methods := [.literal, .systematic]
     conclusion := "须同时满足法定五项依据之一、措施性质为“禁止”、存在有关禁止决定且在禁止期限内，海关与金融联合阻断方生效。"
     scopeNote := "第40条第1款未在条文中限定禁止期限，若个案禁止决定未载明截止期，其在“在禁止期限内”要件上的认定留待法学复核。"
     supporting :=
       [⟨art40p1, .relatedProvision, "第40条第1款同时包含禁止与限制两类措施。"⟩,
        ⟨art73p3, .relatedProvision, "第73条第3款禁止从事货物或技术进出口活动。"⟩,
        ⟨art74p2, .relatedProvision, "第74条第2款禁止从事国际服务贸易活动。"⟩,
        ⟨art75p2, .relatedProvision, "第75条第2款禁止从事有关对外贸易活动。"⟩,
        ⟨art76p2, .relatedProvision, "第76条第2款禁止从事有关对外贸易活动。"⟩,
        ⟨art82, .relatedProvision, "单独关税区不适用本法。"⟩]
     externalFacts := ["本法适用、有关禁止决定是否已依法作出、当前时间是否处于禁止期限内。"] },
   jointEnforcementBlock⟩

theorem art77_block_iff
    (a : FactStatus) (b : ProhibitionBasis) (mk : MeasureKind) (issued inTerm : FactStatus) :
    art77JointEnforcementModel.expected a b mk issued inTerm = .established ↔
      a = .established ∧
      (b = .art40p1 ∨ b = .art73 ∨ b = .art74 ∨ b = .art75 ∨ b = .art76) ∧
      mk = .prohibit ∧ issued = .established ∧ inTerm = .established := by
  have hmk : ∀ x : MeasureKind, FactStatus.ofBool (x == .prohibit) = .established ↔ x = .prohibit := by
    intro x; cases x <;> decide
  have hb : ∀ x : ProhibitionBasis, FactStatus.ofBool (art77ListedBases.contains x) = .established ↔
      (x = .art40p1 ∨ x = .art73 ∨ x = .art74 ∨ x = .art75 ∨ x = .art76) := by
    intro x; cases x <;> decide
  change FactStatus.all
    [a, FactStatus.ofBool (art77ListedBases.contains b),
     FactStatus.ofBool (mk == .prohibit), issued, inTerm] = .established ↔ _
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hmk, hb]

/-- 第71条国营贸易不受理申请或撤销授权不在第77条联合阻断依据清单内。 -/
theorem art77_excludes_art71 (a : FactStatus) (mk : MeasureKind) (issued inTerm : FactStatus) :
    art77JointEnforcementModel.expected a .art71 mk issued inTerm = .negated := by
  change FactStatus.all [a, .negated, _, issued, inTerm] = .negated
  cases a <;> cases mk <;> cases issued <;> cases inTerm <;> decide

/-- 仅采取“限制”措施（而非“禁止”从事有关对外贸易活动）不满足第77条“被禁止”触发要件。 -/
theorem art77_excludes_restriction_only
    (a : FactStatus) (b : ProhibitionBasis) (issued inTerm : FactStatus) :
    art77JointEnforcementModel.expected a b .restrict issued inTerm = .negated := by
  change FactStatus.all [a, FactStatus.ofBool (art77ListedBases.contains b), .negated, issued, inTerm] = .negated
  cases a <;> cases b <;> cases issued <;> cases inTerm <;> decide

/-- 禁止期限边界：期限内生效、期限届满排除、期限未核定保持未定。 -/
theorem art77_term_boundary (b : ProhibitionBasis)
    (hb : b = .art40p1 ∨ b = .art73 ∨ b = .art74 ∨ b = .art75 ∨ b = .art76) :
    art77JointEnforcementModel.expected .established b .prohibit .established .established = .established ∧
    art77JointEnforcementModel.expected .established b .prohibit .established .negated = .negated ∧
    art77JointEnforcementModel.expected .established b .prohibit .established .undetermined = .undetermined := by
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## 匿名回归算例（关键临界值与边界对照） -/

-- 1. 兜底罚款0分（无违法所得）、49999999分与50000000分临界边界
example :
    fallbackFineAdmissible 0 0 = false ∧
    fallbackFineAdmissible 0 1 = true ∧
    fallbackFineAdmissible 0 50000000 = true ∧
    fallbackFineAdmissible 0 50000001 = false ∧
    fallbackFineAdmissible 49999999 50000000 = true ∧
    fallbackFineAdmissible 49999999 50000001 = false ∧
    fallbackFineAdmissible 50000000 49999999 = false ∧
    fallbackFineAdmissible 50000000 50000000 = true ∧
    fallbackFineAdmissible 50000000 250000000 = true ∧
    fallbackFineAdmissible 50000000 250000001 = false := by
  decide

-- 2. 禁业期限整月边界（11/12/36/37/60/61个月）
example :
    prohibitionMonthsAllowed .art73 11 = some false ∧
    prohibitionMonthsAllowed .art73 12 = some true ∧
    prohibitionMonthsAllowed .art73 36 = some true ∧
    prohibitionMonthsAllowed .art73 37 = some false ∧
    prohibitionMonthsAllowed .art76 11 = some false ∧
    prohibitionMonthsAllowed .art76 12 = some true ∧
    prohibitionMonthsAllowed .art76 37 = some true ∧
    prohibitionMonthsAllowed .art76 60 = some true ∧
    prohibitionMonthsAllowed .art76 61 = some false := by
  decide

-- 3. 第40条第2款明列单一服务（第三方交易平台服务）即触及禁令
example :
    art40EvasionBreach .established .established .established
      (fun k => if k == .thirdPartyPlatform then .established else .negated) .negated = .established := by
  decide

-- 4. 第77条对第40条第1款禁止 vs 限制、以及对第71条排除的边界对照
example :
    jointEnforcementBlock .established .art40p1 .prohibit .established .established = .established ∧
    jointEnforcementBlock .established .art40p1 .restrict .established .established = .negated ∧
    jointEnforcementBlock .established .art71 .prohibit .established .established = .negated := by
  decide

-- 5. 同一逾期事实下，撤销授权的两种读法结论相反。
theorem art71_revocation_divergence (n : Int) (h : 0 < n) :
    art71SeriousMeasureModel.expected .established .established .established (some n) false .revokeOtherAuthorization = .established ∧
    art71SeriousMeasureModel.expected .established .established .established (some n) true .revokeOtherAuthorization = .negated := by
  constructor
  · rfl
  · change FactStatus.all [.established, .established, .established, nonpositiveDayOffset (some n)] = .negated
    rw [nonpositiveDayOffset, decide_eq_false (Int.not_le.mpr h)]
    rfl

-- 6. 三年又十天、届满日未核定与合取中已知否定优先。
example :
    art71SeriousMeasureAllowed .established .established .established (some 10) false .refuseApplicationThreeYears = .negated ∧
    art73QuotaRefusalAllowed .established .negated .established (some 10) = .negated ∧
    art71SeriousMeasureAllowed .established .established .established none true .revokeOtherAuthorization = .undetermined ∧
    art71SeriousMeasureAllowed .established .established .established none false .refuseApplicationThreeYears = .undetermined ∧
    art73QuotaRefusalAllowed .established .established .negated none = .undetermined ∧
    art73QuotaRefusalAllowed .negated .undetermined .undetermined none = .negated := by
  decide


/-! ## NormVerify 逐条结构化对照投影 -/

/-- 本模块已建模条款的逐条结构化规范分句索引（供 NormVerify 机器对照核验）。 -/
@[legal_model, legal_non_action] inductive ForeignTradeRestrictionsNormClause where
  | art13_r0
  | art13_r1
  | art13_r2
  | art13_r3
  | art40_u0
  | art40_u1
  | art40_u2
  | art40_r0
  | art40_r1
  | art71_r0
  | art73_u0
  | art73_r0
  | art73_r1
  | art73_r2
  | art74_u0
  | art74_r0
  | art74_r1
  | art75_r0
  | art75_r1
  | art76_u0
  | art76_r0
  | art76_r1
  | art77_u0
  | art77_r0
  | art82_r0
  deriving DecidableEq

@[legal_model] def ftrArt13R0Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 13 "1"
    "国家可以对部分货物的进出口实行国营贸易管理。").literalModel
    "第13条第1款规定：国家——对部分货物的进出口实行国营贸易管理。"
    "仅核对第13条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art13_r0]

@[legal_model] def ftrArt13R0Mapping : LegalModel.EnumerationMapping ftrArt13R0Model :=
  ftrArt13R0Model.mapSingleExplicit "国家可以对部分货物的进出口实行国营贸易管理" [.art13_r0]

@[norm_projection] def ftrArt13R0Projection : LegalModel.EnumerationProjection ftrArt13R0Model :=
  ftrArt13R0Mapping.statement .permission "国家"
    (decode := ftrArt13R0Mapping.decodeExact "对部分货物的进出口实行国营贸易管理"
      "国家可以对部分货物的进出口实行国营贸易管理")

@[legal_model] def ftrArt13R1Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 13 "1"
    "实行国营贸易管理货物的进出口业务只能由经授权的企业经营；但是，国家允许部分数量的国营贸易管理货物的进出口业务由非授权企业经营的除外。").literalModel
    "第13条第1款规定：未经授权的企业——经营实行国营贸易管理货物的进出口业务。"
    "仅核对第13条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art13_r1]

@[legal_model] def ftrArt13R1Mapping : LegalModel.EnumerationMapping ftrArt13R1Model :=
  ftrArt13R1Model.mapSingleExplicit "实行国营贸易管理货物的进出口业务只能由经授权的企业经营；但是，国家允许部分数量的国营贸易管理货物的进出口业务由非授权企业经营的除外" [.art13_r1]

@[norm_projection] def ftrArt13R1Projection : LegalModel.EnumerationProjection ftrArt13R1Model :=
  ftrArt13R1Mapping.statement .prohibition "未经授权的企业"
    (decode := ftrArt13R1Mapping.decodeExact "经营实行国营贸易管理货物的进出口业务"
      "实行国营贸易管理货物的进出口业务只能由经授权的企业经营；但是，国家允许部分数量的国营贸易管理货物的进出口业务由非授权企业经营的除外")
    (prerequisites := ["货物属于实行国营贸易管理的范围"])
    (exceptions := ["国家允许部分数量的国营贸易管理货物的进出口业务由非授权企业经营"])

@[legal_model] def ftrArt13R2Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 13 "2"
    "实行国营贸易管理的货物和经授权经营企业的目录，由国务院对外贸易主管部门会同国务院其他有关部门制定、调整并发布。").literalModel
    "第13条第2款规定：国务院对外贸易主管部门会同国务院其他有关部门——制定、调整并发布实行国营贸易管理的货物和经授权经营企业的目录。"
    "仅核对第13条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art13_r2]

@[legal_model] def ftrArt13R2Mapping : LegalModel.EnumerationMapping ftrArt13R2Model :=
  ftrArt13R2Model.mapSingleExplicit "实行国营贸易管理的货物和经授权经营企业的目录，由国务院对外贸易主管部门会同国务院其他有关部门制定、调整并发布" [.art13_r2]

@[norm_projection] def ftrArt13R2Projection : LegalModel.EnumerationProjection ftrArt13R2Model :=
  ftrArt13R2Mapping.statement .procedure "国务院对外贸易主管部门会同国务院其他有关部门"
    (decode := ftrArt13R2Mapping.decodeExact "制定、调整并发布实行国营贸易管理的货物和经授权经营企业的目录"
      "实行国营贸易管理的货物和经授权经营企业的目录，由国务院对外贸易主管部门会同国务院其他有关部门制定、调整并发布")

@[legal_model] def ftrArt13R3Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 13 "3"
    "违反本条第一款规定，擅自进出口实行国营贸易管理的货物的，海关不予放行。").literalModel
    "第13条第3款规定：海关——对擅自进出口实行国营贸易管理货物的，不予放行。"
    "仅核对第13条第3款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art13_r3]

@[legal_model] def ftrArt13R3Mapping : LegalModel.EnumerationMapping ftrArt13R3Model :=
  ftrArt13R3Model.mapSingleExplicit "违反本条第一款规定，擅自进出口实行国营贸易管理的货物的，海关不予放行" [.art13_r3]

@[norm_projection] def ftrArt13R3Projection : LegalModel.EnumerationProjection ftrArt13R3Model :=
  ftrArt13R3Mapping.statement .penalty "海关"
    (decode := ftrArt13R3Mapping.decodeExact "对擅自进出口实行国营贸易管理货物的，不予放行"
      "违反本条第一款规定，擅自进出口实行国营贸易管理的货物的，海关不予放行")
    (prerequisites := ["违反本条第一款规定，擅自进出口实行国营贸易管理的货物"])

@[legal_model] def ftrArt40U0Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 40 "1.1"
    "（一）危害中华人民共和国主权、安全、发展利益；").literalModel
    "第40条第1.1款（项）原文规范内容：危害中华人民共和国主权、安全、发展利益。"
    "补齐第40条第1.1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art40_u0]

@[legal_model] def ftrArt40U0Mapping : LegalModel.EnumerationMapping ftrArt40U0Model :=
  ftrArt40U0Model.mapSingleExplicit "危害中华人民共和国主权、安全、发展利益" [.art40_u0]

@[legal_model] def ftrArt40U1Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 40 "1.2"
    "（二）违反正常的市场交易原则，中断与中华人民共和国个人、组织的正常交易，严重损害中华人民共和国个人、组织合法权益；").literalModel
    "第40条第1.2款（项）原文规范内容：违反正常的市场交易原则，中断与中华人民共和国个人、组织的正常交易，严重损害中华人民共和国个人、组织合法权益。"
    "补齐第40条第1.2款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art40_u1]

@[legal_model] def ftrArt40U1Mapping : LegalModel.EnumerationMapping ftrArt40U1Model :=
  ftrArt40U1Model.mapSingleExplicit "违反正常的市场交易原则，中断与中华人民共和国个人、组织的正常交易，严重损害中华人民共和国个人、组织合法权益" [.art40_u1]

@[legal_model] def ftrArt40U2Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 40 "1.3"
    "（三）对中华人民共和国个人、组织采取歧视性措施，严重损害中华人民共和国个人、组织合法权益。").literalModel
    "第40条第1.3款（项）原文规范内容：对中华人民共和国个人、组织采取歧视性措施，严重损害中华人民共和国个人、组织合法权益。"
    "补齐第40条第1.3款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art40_u2]

@[legal_model] def ftrArt40U2Mapping : LegalModel.EnumerationMapping ftrArt40U2Model :=
  ftrArt40U2Model.mapSingleExplicit "对中华人民共和国个人、组织采取歧视性措施，严重损害中华人民共和国个人、组织合法权益" [.art40_u2]

@[legal_model] def ftrArt40R0Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 40 "1"
    "国务院对外贸易主管部门可以对有下列情形之一的境外个人、组织，采取禁止或者限制其与中华人民共和国有关的货物、技术进出口以及国际服务贸易等措施：").literalModel
    "第40条第1款规定：国务院对外贸易主管部门——对境外个人、组织采取禁止或者限制其与中华人民共和国有关的货物、技术进出口以及国际服务贸易等措施。"
    "仅核对第40条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art40_r0]

@[legal_model] def ftrArt40R0Mapping : LegalModel.EnumerationMapping ftrArt40R0Model :=
  ftrArt40R0Model.mapSingleExplicit "国务院对外贸易主管部门可以对有下列情形之一的境外个人、组织，采取禁止或者限制其与中华人民共和国有关的货物、技术进出口以及国际服务贸易等措施"
  [.art40_r0]

@[norm_projection] def ftrArt40R0Projection : LegalModel.EnumerationProjection ftrArt40R0Model :=
  ftrArt40R0Mapping.statement .authority "国务院对外贸易主管部门"
    (decode := ftrArt40R0Mapping.decodeExact "对境外个人、组织采取禁止或者限制其与中华人民共和国有关的货物、技术进出口以及国际服务贸易等措施"
      "国务院对外贸易主管部门可以对有下列情形之一的境外个人、组织，采取禁止或者限制其与中华人民共和国有关的货物、技术进出口以及国际服务贸易等措施")
    (prerequisites := ["境外个人、组织有下列情形之一：危害中华人民共和国主权、安全、发展利益；违反正常的市场交易原则，中断与中华人民共和国个人、组织的正常交易，严重损害中华人民共和国个人、组织合法权益；对中华人民共和国个人、组织采取歧视性措施，严重损害中华人民共和国个人、组织合法权益"])

@[legal_model] def ftrArt40R1Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 40 "2"
    "任何个人、组织不得为规避前款规定措施的行为，提供代理、货运、寄递、报关、仓储、第三方交易平台服务等支持、协助、便利。").literalModel
    "第40条第2款规定：任何个人、组织——为规避前款规定措施的行为，提供代理、货运、寄递、报关、仓储、第三方交易平台服务等支持、协助、便利。"
    "仅核对第40条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art40_r1]

@[legal_model] def ftrArt40R1Mapping : LegalModel.EnumerationMapping ftrArt40R1Model :=
  ftrArt40R1Model.mapSingleExplicit "任何个人、组织不得为规避前款规定措施的行为，提供代理、货运、寄递、报关、仓储、第三方交易平台服务等支持、协助、便利" [.art40_r1]

@[norm_projection] def ftrArt40R1Projection : LegalModel.EnumerationProjection ftrArt40R1Model :=
  ftrArt40R1Mapping.statement .prohibition "任何个人、组织"
    (decode := ftrArt40R1Mapping.decodeExact "为规避前款规定措施的行为，提供代理、货运、寄递、报关、仓储、第三方交易平台服务等支持、协助、便利"
      "任何个人、组织不得为规避前款规定措施的行为，提供代理、货运、寄递、报关、仓储、第三方交易平台服务等支持、协助、便利")
    (prerequisites := ["为规避前款规定措施的行为"])

@[legal_model] def ftrArt71R0Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 71 "1"
    "违反本法第十三条规定，未经授权擅自进出口实行国营贸易管理的货物的，国务院对外贸易主管部门或者国务院其他有关部门可以处五十万元以下罚款；情节严重的，可以自行政处罚决定生效之日起三年内，不受理违法行为人从事国营贸易管理货物进出口业务的申请，或者撤销已给予其从事其他国营贸易管理货物进出口的授权。").literalModel
    "第71条第1款规定：国务院对外贸易主管部门或者国务院其他有关部门——对未经授权擅自进出口实行国营贸易管理的货物的违法行为人处五十万元以下罚款；情节严重的，可以自行政处罚决定生效之日起三年内，不受理违法行为人从事国营贸易管理货物进出口业务的申请，或者撤销已给予其从事其他国营贸易管理货物进出口的授权。"
    "仅核对第71条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art71_r0]

@[legal_model] def ftrArt71R0Mapping : LegalModel.EnumerationMapping ftrArt71R0Model :=
  ftrArt71R0Model.mapSingleExplicit "违反本法第十三条规定，未经授权擅自进出口实行国营贸易管理的货物的，国务院对外贸易主管部门或者国务院其他有关部门可以处五十万元以下罚款；情节严重的，可以自行政处罚决定生效之日起三年内，不受理违法行为人从事国营贸易管理货物进出口业务的申请，或者撤销已给予其从事其他国营贸易管理货物进出口的授权"
  [.art71_r0]

@[norm_projection] def ftrArt71R0Projection : LegalModel.EnumerationProjection ftrArt71R0Model :=
  ftrArt71R0Mapping.statement .penalty "国务院对外贸易主管部门或者国务院其他有关部门"
    (decode := ftrArt71R0Mapping.decodeExact "对未经授权擅自进出口实行国营贸易管理的货物的违法行为人处五十万元以下罚款；情节严重的，可以自行政处罚决定生效之日起三年内，不受理违法行为人从事国营贸易管理货物进出口业务的申请，或者撤销已给予其从事其他国营贸易管理货物进出口的授权"
      "违反本法第十三条规定，未经授权擅自进出口实行国营贸易管理的货物的，国务院对外贸易主管部门或者国务院其他有关部门可以处五十万元以下罚款；情节严重的，可以自行政处罚决定生效之日起三年内，不受理违法行为人从事国营贸易管理货物进出口业务的申请，或者撤销已给予其从事其他国营贸易管理货物进出口的授权")
    (prerequisites := ["违反本法第十三条规定，未经授权擅自进出口实行国营贸易管理的货物"])
    (proceduralTiming := some "自行政处罚决定生效之日起三年内")
    (quantityConstraint := some "五十万元以下罚款")

@[legal_model] def ftrArt73U0Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 73 "2"
    "进出口属于禁止进出口的技术的，或者未经许可擅自进出口属于限制进出口的技术的，或者未执行本法第十八条、第十九条规定的必要措施的，依照有关法律、行政法规的规定处理、处罚；法律、行政法规没有规定的，").literalModel
    "第73条第2款（项）原文规范内容：进出口属于禁止进出口的技术的，或者未经许可擅自进出口属于限制进出口的技术的，或者未执行本法第十八条、第十九条规定的必要措施的，依照有关法律、行政法规的规定处理、处罚；法律、行政法规没有规定的。"
    "补齐第73条第2款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art73_u0]

@[legal_model] def ftrArt73U0Mapping : LegalModel.EnumerationMapping ftrArt73U0Model :=
  ftrArt73U0Model.mapSingleExplicit "进出口属于禁止进出口的技术的，或者未经许可擅自进出口属于限制进出口的技术的，或者未执行本法第十八条、第十九条规定的必要措施的，依照有关法律、行政法规的规定处理、处罚；法律、行政法规没有规定的"
  [.art73_u0]

@[legal_model] def ftrArt73R0Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 73 "1"
    "进出口属于禁止进出口的货物的，或者未经许可擅自进出口属于限制进出口的货物的，由海关依照有关法律、行政法规的规定处理、处罚；构成犯罪的，依法追究刑事责任。").literalModel
    "第73条第1款规定：海关——对进出口属于禁止进出口的货物，或者未经许可擅自进出口属于限制进出口的货物的行为，依照有关法律、行政法规的规定处理、处罚。"
    "仅核对第73条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art73_r0]

@[legal_model] def ftrArt73R0Mapping : LegalModel.EnumerationMapping ftrArt73R0Model :=
  ftrArt73R0Model.mapSingleExplicit "进出口属于禁止进出口的货物的，或者未经许可擅自进出口属于限制进出口的货物的，由海关依照有关法律、行政法规的规定处理、处罚；构成犯罪的，依法追究刑事责任"
  [.art73_r0]

@[norm_projection] def ftrArt73R0Projection : LegalModel.EnumerationProjection ftrArt73R0Model :=
  ftrArt73R0Mapping.statement .penalty "海关"
    (decode := ftrArt73R0Mapping.decodeExact "对进出口属于禁止进出口的货物，或者未经许可擅自进出口属于限制进出口的货物的行为，依照有关法律、行政法规的规定处理、处罚"
      "进出口属于禁止进出口的货物的，或者未经许可擅自进出口属于限制进出口的货物的，由海关依照有关法律、行政法规的规定处理、处罚；构成犯罪的，依法追究刑事责任")
    (prerequisites := ["进出口属于禁止进出口的货物", "未经许可擅自进出口属于限制进出口的货物"])

@[legal_model] def ftrArt73R1Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 73 "2"
    "由国务院对外贸易主管部门责令改正，没收违法所得，违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款，没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款；构成犯罪的，依法追究刑事责任。").literalModel
    "第73条第2款规定：国务院对外贸易主管部门——对进出口属于禁止进出口的技术，或者未经许可擅自进出口属于限制进出口的技术，或者未执行本法第十八条、第十九条规定的必要措施的行为，责令改正，没收违法所得，并处罚款。"
    "仅核对第73条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art73_r1]

@[legal_model] def ftrArt73R1Mapping : LegalModel.EnumerationMapping ftrArt73R1Model :=
  ftrArt73R1Model.mapSingleExplicit "由国务院对外贸易主管部门责令改正，没收违法所得，违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款，没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款；构成犯罪的，依法追究刑事责任"
  [.art73_r1]

@[norm_projection] def ftrArt73R1Projection : LegalModel.EnumerationProjection ftrArt73R1Model :=
  ftrArt73R1Mapping.statement .penalty "国务院对外贸易主管部门"
    (decode := ftrArt73R1Mapping.decodeExact "对进出口属于禁止进出口的技术，或者未经许可擅自进出口属于限制进出口的技术，或者未执行本法第十八条、第十九条规定的必要措施的行为，责令改正，没收违法所得，并处罚款"
      "由国务院对外贸易主管部门责令改正，没收违法所得，违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款，没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款；构成犯罪的，依法追究刑事责任")
    (prerequisites := ["进出口属于禁止进出口的技术", "未经许可擅自进出口属于限制进出口的技术", "未执行本法第十八条、第十九条规定的必要措施"])
    (exceptions := ["法律、行政法规没有规定的"])
    (quantityConstraint := some "违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款")

@[legal_model] def ftrArt73R2Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 73 "3"
    "自前两款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起，国务院对外贸易主管部门或者国务院其他有关部门可以在三年内不受理违法行为人提出的进出口配额或者许可证的申请，或者禁止违法行为人在一年以上三年以下的期限内从事有关货物或者技术进出口活动。").literalModel
    "第73条第3款规定：国务院对外贸易主管部门或者国务院其他有关部门——可以在三年内不受理违法行为人提出的进出口配额或者许可证的申请，或者禁止违法行为人在一年以上三年以下的期限内从事有关货物或者技术进出口活动。"
    "仅核对第73条第3款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art73_r2]

@[legal_model] def ftrArt73R2Mapping : LegalModel.EnumerationMapping ftrArt73R2Model :=
  ftrArt73R2Model.mapSingleExplicit "自前两款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起，国务院对外贸易主管部门或者国务院其他有关部门可以在三年内不受理违法行为人提出的进出口配额或者许可证的申请，或者禁止违法行为人在一年以上三年以下的期限内从事有关货物或者技术进出口活动"
  [.art73_r2]

@[norm_projection] def ftrArt73R2Projection : LegalModel.EnumerationProjection ftrArt73R2Model :=
  ftrArt73R2Mapping.statement .authority "国务院对外贸易主管部门或者国务院其他有关部门"
    (decode := ftrArt73R2Mapping.decodeExact "可以在三年内不受理违法行为人提出的进出口配额或者许可证的申请，或者禁止违法行为人在一年以上三年以下的期限内从事有关货物或者技术进出口活动"
      "自前两款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起，国务院对外贸易主管部门或者国务院其他有关部门可以在三年内不受理违法行为人提出的进出口配额或者许可证的申请，或者禁止违法行为人在一年以上三年以下的期限内从事有关货物或者技术进出口活动")
    (prerequisites := ["自前两款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起"])
    (proceduralTiming := some "三年内；一年以上三年以下")

@[legal_model] def ftrArt74U0Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 74 "1"
    "从事属于禁止的国际服务贸易的，或者未经许可擅自从事属于限制的国际服务贸易的，或者未执行本法第二十九条、第三十条规定的必要措施的，依照有关法律、行政法规的规定处理、处罚；法律、行政法规没有规定的，").literalModel
    "第74条第1款（项）原文规范内容：从事属于禁止的国际服务贸易的，或者未经许可擅自从事属于限制的国际服务贸易的，或者未执行本法第二十九条、第三十条规定的必要措施的，依照有关法律、行政法规的规定处理、处罚；法律、行政法规没有规定的。"
    "补齐第74条第1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art74_u0]

@[legal_model] def ftrArt74U0Mapping : LegalModel.EnumerationMapping ftrArt74U0Model :=
  ftrArt74U0Model.mapSingleExplicit "从事属于禁止的国际服务贸易的，或者未经许可擅自从事属于限制的国际服务贸易的，或者未执行本法第二十九条、第三十条规定的必要措施的，依照有关法律、行政法规的规定处理、处罚；法律、行政法规没有规定的"
  [.art74_u0]

@[legal_model] def ftrArt74R0Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 74 "1"
    "由国务院对外贸易主管部门责令改正，没收违法所得，违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款，没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款；构成犯罪的，依法追究刑事责任。").literalModel
    "第74条第1款规定：国务院对外贸易主管部门——对从事属于禁止的国际服务贸易，或者未经许可擅自从事属于限制的国际服务贸易，或者未执行本法第二十九条、第三十条规定的必要措施的行为，责令改正，没收违法所得，并处罚款。"
    "仅核对第74条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art74_r0]

@[legal_model] def ftrArt74R0Mapping : LegalModel.EnumerationMapping ftrArt74R0Model :=
  ftrArt74R0Model.mapSingleExplicit "由国务院对外贸易主管部门责令改正，没收违法所得，违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款，没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款；构成犯罪的，依法追究刑事责任"
  [.art74_r0]

@[norm_projection] def ftrArt74R0Projection : LegalModel.EnumerationProjection ftrArt74R0Model :=
  ftrArt74R0Mapping.statement .penalty "国务院对外贸易主管部门"
    (decode := ftrArt74R0Mapping.decodeExact "对从事属于禁止的国际服务贸易，或者未经许可擅自从事属于限制的国际服务贸易，或者未执行本法第二十九条、第三十条规定的必要措施的行为，责令改正，没收违法所得，并处罚款"
      "由国务院对外贸易主管部门责令改正，没收违法所得，违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款，没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款；构成犯罪的，依法追究刑事责任")
    (prerequisites := ["从事属于禁止的国际服务贸易", "未经许可擅自从事属于限制的国际服务贸易", "未执行本法第二十九条、第三十条规定的必要措施"])
    (exceptions := ["法律、行政法规没有规定的"])
    (quantityConstraint := some "违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款")

@[legal_model] def ftrArt74R1Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 74 "2"
    "国务院对外贸易主管部门可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上三年以下的期限内从事有关国际服务贸易活动。").literalModel
    "第74条第2款规定：国务院对外贸易主管部门——可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上三年以下的期限内从事有关国际服务贸易活动。"
    "仅核对第74条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art74_r1]

@[legal_model] def ftrArt74R1Mapping : LegalModel.EnumerationMapping ftrArt74R1Model :=
  ftrArt74R1Model.mapSingleExplicit "国务院对外贸易主管部门可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上三年以下的期限内从事有关国际服务贸易活动"
  [.art74_r1]

@[norm_projection] def ftrArt74R1Projection : LegalModel.EnumerationProjection ftrArt74R1Model :=
  ftrArt74R1Mapping.statement .authority "国务院对外贸易主管部门"
    (decode := ftrArt74R1Mapping.decodeExact "可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上三年以下的期限内从事有关国际服务贸易活动"
      "国务院对外贸易主管部门可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上三年以下的期限内从事有关国际服务贸易活动")
    (prerequisites := ["自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起"])
    (proceduralTiming := some "一年以上三年以下")

@[legal_model] def ftrArt75R0Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 75 "1"
    "违反本法第三十七条规定，依照有关法律、行政法规的规定处罚；构成犯罪的，依法追究刑事责任。").literalModel
    "第75条第1款规定：有关机关——对违反本法第三十七条规定的行为，依照有关法律、行政法规的规定处罚；构成犯罪的，依法追究刑事责任。"
    "仅核对第75条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art75_r0]

@[legal_model] def ftrArt75R0Mapping : LegalModel.EnumerationMapping ftrArt75R0Model :=
  ftrArt75R0Model.mapSingleExplicit "违反本法第三十七条规定，依照有关法律、行政法规的规定处罚；构成犯罪的，依法追究刑事责任" [.art75_r0]

@[norm_projection] def ftrArt75R0Projection : LegalModel.EnumerationProjection ftrArt75R0Model :=
  ftrArt75R0Mapping.statement .penalty "有关机关"
    (decode := ftrArt75R0Mapping.decodeExact "对违反本法第三十七条规定的行为，依照有关法律、行政法规的规定处罚；构成犯罪的，依法追究刑事责任"
      "违反本法第三十七条规定，依照有关法律、行政法规的规定处罚；构成犯罪的，依法追究刑事责任")
    (prerequisites := ["违反本法第三十七条规定"])

@[legal_model] def ftrArt75R1Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 75 "2"
    "国务院对外贸易主管部门可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上三年以下的期限内从事有关对外贸易活动。").literalModel
    "第75条第2款规定：国务院对外贸易主管部门——可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上三年以下的期限内从事有关对外贸易活动。"
    "仅核对第75条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art75_r1]

@[legal_model] def ftrArt75R1Mapping : LegalModel.EnumerationMapping ftrArt75R1Model :=
  ftrArt75R1Model.mapSingleExplicit "国务院对外贸易主管部门可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上三年以下的期限内从事有关对外贸易活动"
  [.art75_r1]

@[norm_projection] def ftrArt75R1Projection : LegalModel.EnumerationProjection ftrArt75R1Model :=
  ftrArt75R1Mapping.statement .authority "国务院对外贸易主管部门"
    (decode := ftrArt75R1Mapping.decodeExact "可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上三年以下的期限内从事有关对外贸易活动"
      "国务院对外贸易主管部门可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上三年以下的期限内从事有关对外贸易活动")
    (prerequisites := ["自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起"])
    (proceduralTiming := some "一年以上三年以下")

@[legal_model] def ftrArt76U0Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 76 "1"
    "违反本法第四十条规定，与相关境外个人、组织进行对外贸易活动或者提供代理、货运、寄递、报关、仓储、第三方交易平台服务等支持、协助、便利的，依照有关法律、行政法规、部门规章的规定处理、处罚；法律、行政法规、部门规章没有规定的，").literalModel
    "第76条第1款（项）原文规范内容：违反本法第四十条规定，与相关境外个人、组织进行对外贸易活动或者提供代理、货运、寄递、报关、仓储、第三方交易平台服务等支持、协助、便利的，依照有关法律、行政法规、部门规章的规定处理、处罚；法律、行政法规、部门规章没有规定的。"
    "补齐第76条第1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art76_u0]

@[legal_model] def ftrArt76U0Mapping : LegalModel.EnumerationMapping ftrArt76U0Model :=
  ftrArt76U0Model.mapSingleExplicit "违反本法第四十条规定，与相关境外个人、组织进行对外贸易活动或者提供代理、货运、寄递、报关、仓储、第三方交易平台服务等支持、协助、便利的，依照有关法律、行政法规、部门规章的规定处理、处罚；法律、行政法规、部门规章没有规定的"
  [.art76_u0]

@[legal_model] def ftrArt76R0Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 76 "1"
    "由国务院对外贸易主管部门责令改正，没收违法所得，违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款，没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款；构成犯罪的，依法追究刑事责任。").literalModel
    "第76条第1款规定：国务院对外贸易主管部门——对违反本法第四十条规定，与相关境外个人、组织进行对外贸易活动或者提供代理、货运、寄递、报关、仓储、第三方交易平台服务等支持、协助、便利的行为，责令改正，没收违法所得，并处罚款。"
    "仅核对第76条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art76_r0]

@[legal_model] def ftrArt76R0Mapping : LegalModel.EnumerationMapping ftrArt76R0Model :=
  ftrArt76R0Model.mapSingleExplicit "由国务院对外贸易主管部门责令改正，没收违法所得，违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款，没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款；构成犯罪的，依法追究刑事责任"
  [.art76_r0]

@[norm_projection] def ftrArt76R0Projection : LegalModel.EnumerationProjection ftrArt76R0Model :=
  ftrArt76R0Mapping.statement .penalty "国务院对外贸易主管部门"
    (decode := ftrArt76R0Mapping.decodeExact "对违反本法第四十条规定，与相关境外个人、组织进行对外贸易活动或者提供代理、货运、寄递、报关、仓储、第三方交易平台服务等支持、协助、便利的行为，责令改正，没收违法所得，并处罚款"
      "由国务院对外贸易主管部门责令改正，没收违法所得，违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款，没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款；构成犯罪的，依法追究刑事责任")
    (prerequisites := ["违反本法第四十条规定", "与相关境外个人、组织进行对外贸易活动或者提供代理、货运、寄递、报关、仓储、第三方交易平台服务等支持、协助、便利"])
    (exceptions := ["法律、行政法规、部门规章没有规定的"])
    (quantityConstraint := some "违法所得五十万元以上的，处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足五十万元的，处五十万元以下罚款")

@[legal_model] def ftrArt76R1Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 76 "2"
    "国务院对外贸易主管部门可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上五年以下的期限内从事有关对外贸易活动。").literalModel
    "第76条第2款规定：国务院对外贸易主管部门——可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上五年以下的期限内从事有关对外贸易活动。"
    "仅核对第76条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art76_r1]

@[legal_model] def ftrArt76R1Mapping : LegalModel.EnumerationMapping ftrArt76R1Model :=
  ftrArt76R1Model.mapSingleExplicit "国务院对外贸易主管部门可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上五年以下的期限内从事有关对外贸易活动"
  [.art76_r1]

@[norm_projection] def ftrArt76R1Projection : LegalModel.EnumerationProjection ftrArt76R1Model :=
  ftrArt76R1Mapping.statement .authority "国务院对外贸易主管部门"
    (decode := ftrArt76R1Mapping.decodeExact "可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上五年以下的期限内从事有关对外贸易活动"
      "国务院对外贸易主管部门可以禁止违法行为人自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起一年以上五年以下的期限内从事有关对外贸易活动")
    (prerequisites := ["自前款规定的行政处罚决定生效之日或者刑事处罚判决生效之日起"])
    (proceduralTiming := some "一年以上五年以下")

@[legal_model] def ftrArt77U0Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 77 "1"
    "依照本法第四十条第一款、第七十三条至第七十六条规定被禁止从事有关对外贸易活动的，").literalModel
    "第77条第1款（项）原文规范内容：依照本法第四十条第一款、第七十三条至第七十六条规定被禁止从事有关对外贸易活动的。"
    "补齐第77条第1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art77_u0]

@[legal_model] def ftrArt77U0Mapping : LegalModel.EnumerationMapping ftrArt77U0Model :=
  ftrArt77U0Model.mapSingleExplicit "依照本法第四十条第一款、第七十三条至第七十六条规定被禁止从事有关对外贸易活动的" [.art77_u0]

@[legal_model] def ftrArt77R0Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 77 "1"
    "在禁止期限内，海关根据有关禁止决定不予办理有关进出口货物报关验放手续，中国人民银行、外汇管理部门、金融机构根据有关禁止决定不予办理有关结汇、售汇手续和收汇、付汇、跨境人民币结算等资金收付手续。").literalModel
    "第77条第1款规定：海关、中国人民银行、外汇管理部门、金融机构——在禁止期限内，根据有关禁止决定不予办理有关进出口货物报关验放手续，以及不予办理有关结汇、售汇手续和收汇、付汇、跨境人民币结算等资金收付手续。"
    "仅核对第77条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art77_r0]

@[legal_model] def ftrArt77R0Mapping : LegalModel.EnumerationMapping ftrArt77R0Model :=
  ftrArt77R0Model.mapSingleExplicit "在禁止期限内，海关根据有关禁止决定不予办理有关进出口货物报关验放手续，中国人民银行、外汇管理部门、金融机构根据有关禁止决定不予办理有关结汇、售汇手续和收汇、付汇、跨境人民币结算等资金收付手续"
  [.art77_r0]

@[norm_projection] def ftrArt77R0Projection : LegalModel.EnumerationProjection ftrArt77R0Model :=
  ftrArt77R0Mapping.statement .duty "海关、中国人民银行、外汇管理部门、金融机构"
    (decode := ftrArt77R0Mapping.decodeExact "在禁止期限内，根据有关禁止决定不予办理有关进出口货物报关验放手续，以及不予办理有关结汇、售汇手续和收汇、付汇、跨境人民币结算等资金收付手续"
      "在禁止期限内，海关根据有关禁止决定不予办理有关进出口货物报关验放手续，中国人民银行、外汇管理部门、金融机构根据有关禁止决定不予办理有关结汇、售汇手续和收汇、付汇、跨境人民币结算等资金收付手续")
    (prerequisites := ["依照本法第四十条第一款、第七十三条至第七十六条规定被禁止从事有关对外贸易活动", "在禁止期限内"])
    (proceduralTiming := some "禁止期限内")

@[legal_model] def ftrArt82R0Model : LegalModel (List ForeignTradeRestrictionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 82 "1"
    "中华人民共和国的单独关税区不适用本法。").literalModel
    "第82条第1款规定：中华人民共和国的单独关税区——不适用本法。"
    "仅核对第82条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art82_r0]

@[legal_model] def ftrArt82R0Mapping : LegalModel.EnumerationMapping ftrArt82R0Model :=
  ftrArt82R0Model.mapSingleExplicit "中华人民共和国的单独关税区不适用本法" [.art82_r0]

@[norm_projection] def ftrArt82R0Projection : LegalModel.EnumerationProjection ftrArt82R0Model :=
  ftrArt82R0Mapping.statement .exemption "中华人民共和国的单独关税区"
    (decode := ftrArt82R0Mapping.decodeExact "不适用本法"
      "中华人民共和国的单独关税区不适用本法")

end CnLaw.Semantics.Economic.ForeignTrade
