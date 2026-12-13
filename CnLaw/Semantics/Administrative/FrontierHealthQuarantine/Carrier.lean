import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国国境卫生检疫法》交通运输工具负责人在口岸的责任
2024 年 6 月 28 日修订，按全国目录施行日 2025-01-01 定位。
https://wsjk.ln.gov.cn/wsjk/zfxxgk/fdzdgknr/lzyj/fl/2025102214401822065/index.shtml

第14条第2款的单次行为、第17条的报告事件，分别接入第45条第1款第（四）（五）项。
各项独立认定。只核验本法规定的基础处置，不计算多行为合并处罚。
-/
namespace CnLaw.Semantics.FrontierHealthQuarantine
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

private theorem not_established (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 以行为发生时为准。出境查验后仅含尚未出境的时间。 -/
@[legal_model] inductive Phase where
  | inboundBeforeEnd | outboundAfterEndBeforeExit | outsideWindow | unknown
  deriving DecidableEq

/-- 每次评价一个已发生行为。人员逐人判断，引航员身份可待核。 -/
@[legal_model] inductive Act where
  | leaveDesignatedSite | handleGoodsOrArticles | embarkOrDisembark (pilot : FactStatus)
  deriving DecidableEq

@[legal_model] def movement (phase : Phase) (act : Act) (emergency permission : FactStatus) :
    FactStatus :=
  let window : FactStatus := match phase with
    | .inboundBeforeEnd | .outboundAfterEndBeforeExit => .established
    | .outsideWindow => .negated
    | .unknown => .undetermined
  let covered : FactStatus := match act with
    | .embarkOrDisembark pilot => pilot.not
    | _ => .established
  window.and (covered.and (emergency.not.and permission.not))

@[legal_source] def art14 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_009", "2025-01-01", ⟨14, 0⟩, "2"⟩
  quotation := "除避险等紧急情况外，进境的交通运输工具在检疫查验结束前、出境的交通运输工具在检疫查验结束后至出境前，未经海关准许，不得驶离指定的检疫查验地点，不得装卸货物、物品，不得上下引航员以外的人员。"

@[legal_model] def movementRule : LegalModel (Phase → Act → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art14, methods := [.literal]
     conclusion := "两个方向各有禁限时段，紧急情况与海关准许分别排除三类禁止，引航员例外只修饰人员上下。"
     scopeNote := "仅判本款禁止是否被违反，不能据此取得其他许可。"
     assumptions := ["一次选取一个行为，混合上下人员逐人核验。"]
     externalFacts := ["进出境方向及查验时点、行为、引航员身份、紧急情况、海关准许。"] }, movement⟩

theorem movement_iff (p : Phase) (a : Act) (e h : FactStatus) :
    movement p a e h = .established ↔
      (p = .inboundBeforeEnd ∨ p = .outboundAfterEndBeforeExit) ∧
      (a = .leaveDesignatedSite ∨ a = .handleGoodsOrArticles ∨ a = .embarkOrDisembark .negated) ∧
      e = .negated ∧ h = .negated := by
  cases p <;> cases a <;> simp [movement, FactStatus.and_eq_established_iff, not_established]

/-- 各字段均为在相应时点发现的事实。死亡原因不明须经认定，缺材料仍为待定。 -/
@[legal_model] structure Discovery where
  inspected : FactStatus
  stayingAtPort : FactStatus
  infected : FactStatus
  suspected : FactStatus
  deathNotFromAccidentalInjury : FactStatus
  causeUnknown : FactStatus

/-- 本条仅取负责人立即向海关报告的义务。 -/
@[legal_model] def reportDue (d : Discovery) : FactStatus :=
  d.inspected.and (d.stayingAtPort.and (d.infected.or (d.suspected.or
    (d.deathNotFromAccidentalInjury.and d.causeUnknown))))

@[legal_source] def art17 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_009", "2025-01-01", ⟨17, 0⟩, "1"⟩
  quotation := "已经实施检疫查验的交通运输工具在口岸停留期间，发现检疫传染病染疫人、疑似染疫人或者有人非因意外伤害死亡且死因不明的，交通运输工具负责人应当立即向海关报告，海关应当依照本法规定采取相应的措施。"

@[legal_model] def reportRule : LegalModel (Discovery → FactStatus) :=
  ⟨{ source := art17, methods := [.literal]
     conclusion := "染疫、疑似各自足够，只有死亡分支须同时符合非因意外伤害死亡和死因不明。"
     scopeNote := "限已经实施检疫查验且在口岸停留的交通运输工具，不推断海关措施。"
     assumptions := ["两个死亡条件指向同一人。"]
     externalFacts := ["查验及停留状态、发现检疫传染病染疫人或疑似染疫人、死亡及原因认定。"] }, reportDue⟩

theorem reportDue_iff (d : Discovery) :
    reportDue d = .established ↔ d.inspected = .established ∧ d.stayingAtPort = .established ∧
      (d.infected = .established ∨ d.suspected = .established ∨
        d.deathNotFromAccidentalInjury = .established ∧ d.causeUnknown = .established) := by
  simp only [reportDue, FactStatus.and_eq_established_iff, or_established]

/-- 同一负责人按项核验。第（五）项的报告须立即向海关作出。 -/
@[legal_model] inductive Incident where
  | fourth (phase : Phase) (act : Act) (emergency permission : FactStatus)
  | fifth (discovery : Discovery) (immediateReportToCustoms : FactStatus)

@[legal_model] def breach : Incident → FactStatus
  | .fourth p a e h => movement p a e h
  | .fifth d r => (reportDue d).and r.not

/-- 区分不适用、要件待核、已须责令改正并警告。后者的罚款档次可单独待核。 -/
@[legal_model] inductive Response where
  | outside | pending
  | correctAndWarn (fine : Option Route)
  deriving DecidableEq

@[legal_model] def response (i : Incident) (responsible serious : FactStatus) : Response :=
  match responsible.and (breach i) with
  | .negated => .outside
  | .undetermined => .pending
  | .established => .correctAndWarn (match serious with
    | .established => some (.band false 50000 300000)
    | .negated => some (.band true 0 50000)
    | .undetermined => none)

@[legal_source] def art45 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_009", "2025-01-01", ⟨45, 0⟩, "1"⟩
  quotation := "违反本法规定，有下列情形之一的，对交通运输工具负责人，由海关责令改正，给予警告，可以并处五万元以下的罚款；情节严重的，并处五万元以上三十万元以下的罚款："

@[legal_source] def fourthItem : LawSource.SourceText where
  provision := ⟨.registered "cn_04_009", "2025-01-01", ⟨45, 0⟩, "1"⟩
  quotation := "（四）未经海关准许，交通运输工具驶离指定的检疫查验地点，装卸货物、物品或者上下人员；"

@[legal_source] def fifthItem : LawSource.SourceText where
  provision := ⟨.registered "cn_04_009", "2025-01-01", ⟨45, 0⟩, "1"⟩
  quotation := "（五）已经实施检疫查验的交通运输工具在口岸停留期间，发现检疫传染病染疫人、疑似染疫人或者有人非因意外伤害死亡且死因不明的，未立即向海关报告；"

@[legal_model] def responseRule : LegalModel (Incident → FactStatus → FactStatus → Response) :=
  ⟨{ source := art45, methods := [.literal, .systematic]
     supporting := [⟨fourthItem, .relatedProvision, "本款第四项列明行为。"⟩,
       ⟨art14, .relatedProvision, "同版第十四条第二款限定违反本法规定的范围。"⟩,
       ⟨fifthItem, .relatedProvision, "本款第五项要求未立即报告。"⟩,
       ⟨art17, .relatedProvision, "同版第十七条确定报告义务。"⟩]
     conclusion := "按违反本法规定回接行为规范。海关责令改正并警告，普通档可不并罚，严重档必须并罚，两档均含五万元。"
     scopeNote := "仅第一款第四、五项的交通运输工具负责人，不处理其他处罚依据、减免或竞合。"
     assumptions := ["FixedFine 档端点用元，提案用分，零表示未并处罚款。"]
     externalFacts := ["负责人身份、行为与发现事实、是否立即向海关报告、情节严重与否。"] }, response⟩

theorem failure_iff (d : Discovery) (r : FactStatus) :
    breach (.fifth d r) = .established ↔ reportDue d = .established ∧ r = .negated := by
  simp only [breach, FactStatus.and_eq_established_iff, not_established]

theorem penalty_iff (i : Incident) (who s : FactStatus) (f : Option Route) :
    response i who s = .correctAndWarn f ↔ who = .established ∧ breach i = .established ∧
      ((s = .negated ∧ f = some (.band true 0 50000)) ∨
       (s = .established ∧ f = some (.band false 50000 300000)) ∨
       (s = .undetermined ∧ f = none)) := by
  rw [← and_assoc, ← FactStatus.and_eq_established_iff]
  unfold response
  cases who.and (breach i) <;> cases s <;> simp [eq_comm]

theorem pending_iff (i : Incident) (who s : FactStatus) :
    response i who s = .pending ↔ who ≠ .negated ∧ breach i ≠ .negated ∧
      (who = .undetermined ∨ breach i = .undetermined) := by
  unfold response
  cases who <;> cases breach i <;> cases s <;> decide

/-- 提案按分，零只代表不并罚。情节未定时没有已选定的档次。 -/
theorem fine_iff (i : Incident) (who s : FactStatus) (n : Nat) :
    (∃ f, response i who s = .correctAndWarn (some f) ∧ accepts f n) ↔
      who = .established ∧ breach i = .established ∧
      ((s = .negated ∧ n ≤ 5000000) ∨
       (s = .established ∧ 5000000 ≤ n ∧ n ≤ 30000000)) := by
  rw [← and_assoc, ← FactStatus.and_eq_established_iff]
  unfold response
  cases who.and (breach i) <;> cases s <;> simp [accepts_band] <;> omega

/-- 仅按第四项的人员字面匹配会误报。紧急情况也排除驶离禁令。 -/
theorem exceptions (s : FactStatus) :
    response (.fourth .inboundBeforeEnd (.embarkOrDisembark .established) .negated .negated)
      .established s = .outside ∧
    response (.fourth .outboundAfterEndBeforeExit .leaveDesignatedSite .established .negated)
      .established s = .outside := by constructor <;> rfl

example :
    response (.fourth .inboundBeforeEnd (.embarkOrDisembark .negated) .negated .negated)
      .established .negated = .correctAndWarn (some (.band true 0 50000)) ∧
    movement .outsideWindow .handleGoodsOrArticles .negated .negated = .negated ∧
    movement .outboundAfterEndBeforeExit .handleGoodsOrArticles .negated .established = .negated ∧
    movement .inboundBeforeEnd .leaveDesignatedSite .undetermined .negated = .undetermined := by decide

example :
    let d : Discovery := ⟨.established, .established, .negated, .negated, .established, .established⟩
    response (.fifth d .negated) .established .established =
      .correctAndWarn (some (.band false 50000 300000)) ∧
    response (.fifth d .established) .established .established = .outside ∧
    reportDue { d with causeUnknown := .negated } = .negated ∧
    reportDue { d with causeUnknown := .undetermined } = .undetermined ∧
    reportDue { d with suspected := .established, causeUnknown := .negated } = .established := by decide

/-- 同一违规，仅改变严重程度。五万元同时落入两档，不能倒推严重程度。 -/
theorem fine_edges :
    let i := Incident.fourth .outboundAfterEndBeforeExit .handleGoodsOrArticles .negated .negated
    let check := fun s n => match response i .established s with
      | .correctAndWarn (some f) => inspect f n
      | _ => Result.outside
    check .negated 0 = .discretionaryOmission ∧ check .negated 1 = .within ∧
    check .negated 5000000 = .within ∧ check .negated 5000001 = .above ∧
    check .established 0 = .requiredButOmitted ∧ check .established 4999999 = .below ∧
    check .established 5000000 = .within ∧ check .established 30000000 = .within ∧
    check .established 30000001 = .above := by decide

end CnLaw.Semantics.FrontierHealthQuarantine
