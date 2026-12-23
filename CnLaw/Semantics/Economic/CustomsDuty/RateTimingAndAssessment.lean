import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国关税法》第19条、第20条、第21条、第22条、第23条 ·
措施货物较高税率、税率适用日锚点、补退追征锚点与计征方式

2024-04-26 通过，2024-12-01 施行。全国目录按施行日定位 cn_05_066。
原文逐字核对仓库固定镜像的逐条规范层（CnLawNational.N.Economic.S066）。

本专题只核五件事：涉及反倾销、反补贴、保障措施及对等、报复性措施
（第16至18条）的进口货物在证明材料缺失或无法排除原产地时适用两项
税率中较高者（第19条）；税率以完成申报之日为一般锚点、经核准先行
申报时以运输工具申报进境之日为锚点（第20条）；四类特殊情形以办理
纳税手续之日为锚点（第21条）；补征退还沿用第20条或第21条锚点、
追征以违反规定行为发生之日为锚点且该日不能确定时以海关发现之日为
锚点（第22条）；从价、从量、复合三种计征公式（第23条）。第11至
14条原产地与税率选择、第44、50、51、66条已有既有模块登记，本专题
不重证。税率、计税价格、货物数量均为外部核定事实输入，用精确有理数；
比例税率与定额税率量纲不同、分别命名，参与所选计征公式的输入为负属非法输入不产生结论、不参与公式的无关输入不影响结果，
未定只在可能影响结果时传播。
-/

namespace CnLaw.Semantics.Economic.CustomsDuty.RateTimingAndAssessment
open CnLaw CnLaw.Organization

/-- 税率适用日锚点：第20条完成申报之日与运输工具申报进境之日、
第21条办理纳税手续之日、第22条第2款违反规定行为发生之日与海关
发现该行为之日。锚点只是日期类别，具体日期由外部核定。 -/
@[legal_model, legal_non_action] inductive RateAnchor where
  | declarationDay
  | transportEntryDay
  | handlingDay
  | violationDay
  | discoveryDay
  deriving DecidableEq, Repr


@[legal_model] def rateAnchors : LegalModel (List RateAnchor) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 20, "1"⟩,
        "进出口货物、进境物品，应当适用纳税人、扣缴义务人完成申报之日实施的税率。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_066", "2024-12-01", 20, "2"⟩,
          "进口货物到达前，经海关核准先行申报的，应当适用装载该货物的运输工具申报进境之日实施的税率。"⟩,
         .relatedProvision, "运输工具申报进境之日为先行申报锚点。"⟩,
        ⟨⟨⟨.registered "cn_05_066", "2024-12-01", 21, "1"⟩,
          "有下列情形之一的，应当适用纳税人、扣缴义务人办理纳税手续之日实施的税率："⟩,
         .relatedProvision, "办理纳税手续之日为特殊情形锚点。"⟩,
        ⟨⟨⟨.registered "cn_05_066", "2024-12-01", 22, "2"⟩,
          "因纳税人、扣缴义务人违反规定需要追征税款的，应当适用违反规定行为发生之日实施的税率"⟩,
         .relatedProvision, "违反规定行为发生之日为追征锚点。"⟩,
        ⟨⟨⟨.registered "cn_05_066", "2024-12-01", 22, "2"⟩,
          "行为发生之日不能确定的，适用海关发现该行为之日实施的税率。"⟩,
         .relatedProvision, "海关发现该行为之日为追征备选锚点。"⟩]
     methods := [.literal]
     conclusion := "税率适用日锚点共五类，分别见第20条、第21条与第22条第2款。"
     scopeNote := "锚点只是日期类别，具体日期与各锚点的触发条件由外部核定并在各模型中分别门控。" },
   [.declarationDay, .transportEntryDay, .handlingDay, .violationDay,
    .discoveryDay]⟩

@[legal_model] def rateAnchorMapping :
    LegalModel.EnumerationMapping rateAnchors where
  entries := [("完成申报之日", [.declarationDay]),
    ("运输工具申报进境之日", [.transportEntryDay]),
    ("办理纳税手续之日", [.handlingDay]),
    ("违反规定行为发生之日", [.violationDay]),
    ("海关发现该行为之日", [.discoveryDay])]

/-- 措施货物较高税率（第19条）：涉及第16条、17条、18条规定措施的
进口货物，纳税人未提供证明材料，或者提供了证明材料但经海关审核仍
无法排除该货物原产于被采取规定措施的国家或者地区的，适用两项税率
中较高者——因采取规定措施所实施的最高税率与按第12至14条适用的
税率相加后的税率，与普通税率。三项输入均为比例税率（同量纲）；
任一为负属非法输入，不产生税率结论。 -/
@[legal_model] def measureHigherRate :
    LegalModel (FactStatus → FactStatus → Rat → Rat → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 19, "1"⟩,
        "涉及本法第十六条、第十七条、第十八条规定措施的进口货物，纳税人未提供证明材料，或者提供了证明材料但经海关审核仍无法排除该货物原产于被采取规定措施的国家或者地区的，对该货物适用下列两项税率中较高者："⟩
     methods := [.literal]
     conclusion := "措施货物在证明缺失或无法排除原产地时，适用措施最高税率与第12至14条适用税率之和、普通税率两项中较高者。"
     scopeNote := "是否涉及第16至18条规定措施、证明材料是否缺失或无法排除原产地由外部核定；三项税率均为比例税率的规范化有理数值，定额税率的相加口径待法学复核，不在本模型内。任一门控未定或被否定时本条不产生税率结论，不推定适用普通税率。"
     externalFacts := ["货物是否涉及本法第十六条、第十七条、第十八条规定措施",
       "纳税人是否未提供证明材料，或者提供了证明材料但经海关审核仍无法排除该货物原产于被采取规定措施的国家或者地区",
       "因采取规定措施对相关货物所实施的最高比例税率",
       "按照本法第十二条、第十三条、第十四条规定适用的比例税率",
       "普通比例税率"] },
   fun involved proofFailure measureMax applicable ordinary =>
     if involved = .established ∧ proofFailure = .established ∧
         0 ≤ measureMax ∧ 0 ≤ applicable ∧ 0 ≤ ordinary
     then some (max (measureMax + applicable) ordinary) else none⟩

theorem measureHigherRate_established (m a o : Rat)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (ho : 0 ≤ o) :
    measureHigherRate.expected .established .established m a o =
      some (max (m + a) o) := by
  simp [measureHigherRate, hm, ha, ho]

theorem measureHigherRate_ge_both (m a o : Rat)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (ho : 0 ≤ o) :
    ∃ r, measureHigherRate.expected .established .established m a o =
        some r ∧ m + a ≤ r ∧ o ≤ r := by
  refine ⟨max (m + a) o, measureHigherRate_established m a o hm ha ho,
    ?_, ?_⟩ <;> grind

theorem measureHigherRate_sum_branch (m a o : Rat)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (ho : 0 ≤ o) (h : o ≤ m + a) :
    measureHigherRate.expected .established .established m a o =
      some (m + a) := by
  rw [measureHigherRate_established m a o hm ha ho]
  congr 1
  grind

theorem measureHigherRate_ordinary_branch (m a o : Rat)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (ho : 0 ≤ o) (h : m + a ≤ o) :
    measureHigherRate.expected .established .established m a o =
      some o := by
  rw [measureHigherRate_established m a o hm ha ho]
  congr 1
  grind

theorem measureHigherRate_monotone_measure (m₁ m₂ a o : Rat)
    (hm₁ : 0 ≤ m₁) (ha : 0 ≤ a) (ho : 0 ≤ o) (h : m₁ ≤ m₂) :
    ∃ r₁ r₂,
      measureHigherRate.expected .established .established m₁ a o =
          some r₁ ∧
        measureHigherRate.expected .established .established m₂ a o =
          some r₂ ∧ r₁ ≤ r₂ := by
  refine ⟨max (m₁ + a) o, max (m₂ + a) o,
    measureHigherRate_established m₁ a o hm₁ ha ho,
    measureHigherRate_established m₂ a o (by grind) ha ho, ?_⟩
  grind

theorem measureHigherRate_unestablished_none (involved proofFailure : FactStatus)
    (m a o : Rat)
    (h : involved ≠ .established ∨ proofFailure ≠ .established) :
    measureHigherRate.expected involved proofFailure m a o = none := by
  simp only [measureHigherRate]
  split
  · rename_i hc
    rcases h with h | h
    · exact absurd hc.1 h
    · exact absurd hc.2.1 h
  · rfl

theorem measureHigherRate_negative_none (m a o : Rat)
    (h : m < 0 ∨ a < 0 ∨ o < 0) :
    measureHigherRate.expected .established .established m a o = none := by
  simp only [measureHigherRate]
  split
  · rename_i hc
    rcases h with h | h | h
    · grind
    · grind
    · grind
  · rfl

/-- 税率适用日一般锚点（第20条）：进出口货物、进境物品适用完成申报
之日实施的税率；进口货物到达前经海关核准先行申报的，适用装载该
货物的运输工具申报进境之日实施的税率。先行申报核准未定时锚点
未定，不推定为完成申报之日。 -/
@[legal_model] def generalRateAnchor :
    LegalModel (FactStatus → Option RateAnchor) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 20, "1"⟩,
        "进出口货物、进境物品，应当适用纳税人、扣缴义务人完成申报之日实施的税率。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_066", "2024-12-01", 20, "2"⟩,
          "进口货物到达前，经海关核准先行申报的，应当适用装载该货物的运输工具申报进境之日实施的税率。"⟩,
         .relatedProvision,
         "经核准先行申报的进口货物适用运输工具申报进境之日实施的税率。"⟩]
     methods := [.literal]
     conclusion := "一般情形以完成申报之日为税率锚点，经核准先行申报时以运输工具申报进境之日为锚点。"
     scopeNote := "是否进口货物到达前经海关核准先行申报由外部核定；核准未定时锚点未定。"
     externalFacts := ["是否进口货物到达前经海关核准先行申报"] },
   fun preApproved =>
     match preApproved with
     | .established => some .transportEntryDay
     | .negated => some .declarationDay
     | .undetermined => none⟩

theorem generalRateAnchor_preApproved :
    generalRateAnchor.expected .established = some .transportEntryDay := rfl

theorem generalRateAnchor_not_preApproved :
    generalRateAnchor.expected .negated = some .declarationDay := rfl

theorem generalRateAnchor_undetermined_none :
    generalRateAnchor.expected .undetermined = none := rfl

/-- 特殊情形锚点结果（第21条）：本条是否适用（三态）与锚点。
四类情形均被否定时本条不适用、锚点缺失，不编码为完成申报之日；
任一情形未定且无一成立时适用与否未定、锚点缺失。 -/
@[legal_model] structure SpecialAnchorResult where
  applies : FactStatus
  anchor : Option RateAnchor

/-- 税率适用日特殊锚点（第21条）：保税货物不复运出境转为内销、减免税
货物经批准转让移作他用或者进行其他处置、暂时进境货物不复运出境
或者暂时出境货物不复运进境、租赁进口货物留购或者分期缴纳税款，
有下列情形之一的，适用办理纳税手续之日实施的税率。 -/
@[legal_model] def specialRateAnchor :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      SpecialAnchorResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 21, "1"⟩,
        "有下列情形之一的，应当适用纳税人、扣缴义务人办理纳税手续之日实施的税率："⟩
     methods := [.literal]
     conclusion := "四类特殊情形之一成立时，以办理纳税手续之日为税率锚点。"
     scopeNote := "四类情形分别为保税货物不复运出境转为内销、减免税货物经批准转让移作他用或者进行其他处置、暂时进境货物不复运出境或者暂时出境货物不复运进境、租赁进口货物留购或者分期缴纳税款，均由外部核定；均不成立时本条不适用，锚点回到第20条另核。"
     externalFacts := ["是否保税货物不复运出境，转为内销",
       "是否减免税货物经批准转让、移作他用或者进行其他处置",
       "是否暂时进境货物不复运出境或者暂时出境货物不复运进境",
       "是否租赁进口货物留购或者分期缴纳税款"] },
   fun bonded relief temporary lease =>
     let applies := ((bonded.or relief).or temporary).or lease
     ⟨applies, if applies = .established then some .handlingDay else none⟩⟩

theorem specialRateAnchor_any_established
    (bonded relief temporary lease : FactStatus)
    (h : bonded = .established ∨ relief = .established ∨
      temporary = .established ∨ lease = .established) :
    specialRateAnchor.expected bonded relief temporary lease =
      ⟨.established, some .handlingDay⟩ := by
  cases bonded <;> cases relief <;> cases temporary <;> cases lease <;>
    simp_all [specialRateAnchor, FactStatus.or]

theorem specialRateAnchor_all_negated :
    specialRateAnchor.expected .negated .negated .negated .negated =
      ⟨.negated, none⟩ := rfl

theorem specialRateAnchor_undetermined_propagates
    (bonded relief temporary lease : FactStatus)
    (h : (bonded = .undetermined ∨ relief = .undetermined ∨
        temporary = .undetermined ∨ lease = .undetermined) ∧
      bonded ≠ .established ∧ relief ≠ .established ∧
      temporary ≠ .established ∧ lease ≠ .established) :
    specialRateAnchor.expected bonded relief temporary lease =
      ⟨.undetermined, none⟩ := by
  cases bonded <;> cases relief <;> cases temporary <;> cases lease <;>
    simp_all [specialRateAnchor, FactStatus.or]

/-- 补征退还锚点（第22条第1款）：补征或者退还关税税款，应当按照
第20条或者第21条的规定确定适用的税率。第21条情形之一成立时以
办理纳税手续之日为锚点；第21条均不成立时回到第20条一般锚点；
补征退还本身或第21条适用与否未定时锚点未定。 -/
@[legal_model] def supplementaryRateAnchor :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → Option RateAnchor) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 22, "1"⟩,
        "补征或者退还关税税款，应当按照本法第二十条或者第二十一条的规定确定适用的税率。"⟩
     methods := [.literal]
     conclusion := "补征退还沿用第20条或第21条锚点，不以补征退还之日另定税率。"
     scopeNote := "是否补征或者退还、第21条四类情形与先行申报核准均由外部核定；任一可能影响锚点的事实未定时锚点未定。"
     externalFacts := ["是否补征或者退还关税税款",
       "是否保税货物不复运出境，转为内销",
       "是否减免税货物经批准转让、移作他用或者进行其他处置",
       "是否暂时进境货物不复运出境或者暂时出境货物不复运进境",
       "是否租赁进口货物留购或者分期缴纳税款",
       "是否进口货物到达前经海关核准先行申报"] },
   fun supplementary bonded relief temporary lease preApproved =>
     if supplementary = .established then
       match (specialRateAnchor.expected bonded relief temporary lease).applies with
       | .established => some .handlingDay
       | .negated => generalRateAnchor.expected preApproved
       | .undetermined => none
     else none⟩

theorem supplementaryRateAnchor_special
    (bonded relief temporary lease preApproved : FactStatus)
    (h : bonded = .established ∨ relief = .established ∨
      temporary = .established ∨ lease = .established) :
    supplementaryRateAnchor.expected .established bonded relief temporary
        lease preApproved = some .handlingDay := by
  simp [supplementaryRateAnchor, specialRateAnchor_any_established _ _ _ _ h]

theorem supplementaryRateAnchor_general (preApproved : FactStatus) :
    supplementaryRateAnchor.expected .established .negated .negated
        .negated .negated preApproved =
      generalRateAnchor.expected preApproved := rfl

theorem supplementaryRateAnchor_unestablished_none
    (supplementary bonded relief temporary lease preApproved : FactStatus)
    (h : supplementary ≠ .established) :
    supplementaryRateAnchor.expected supplementary bonded relief temporary
        lease preApproved = none := by
  simp [supplementaryRateAnchor, h]

/-- 补退入口的未定阻断（第22条第1款）：补征退还成立时，第21条四类
情形均未确立且至少一项待核，则无论先行申报核准状态如何，锚点恒
缺失，不沿用第20条一般锚点；只有四类均被否定时才回落一般锚点
（supplementaryRateAnchor_general），任一成立时取办理纳税手续之日
（supplementaryRateAnchor_special）。 -/
theorem supplementaryRateAnchor_special_undetermined_none
    (bonded relief temporary lease preApproved : FactStatus)
    (h : (bonded = .undetermined ∨ relief = .undetermined ∨
        temporary = .undetermined ∨ lease = .undetermined) ∧
      bonded ≠ .established ∧ relief ≠ .established ∧
      temporary ≠ .established ∧ lease ≠ .established) :
    supplementaryRateAnchor.expected .established bonded relief temporary
        lease preApproved = none := by
  simp [supplementaryRateAnchor,
    specialRateAnchor_undetermined_propagates bonded relief temporary
      lease h]

/-- 追征锚点（第22条第2款）：因纳税人、扣缴义务人违反规定需要追征
税款的，适用违反规定行为发生之日实施的税率；行为发生之日不能
确定的，适用海关发现该行为之日实施的税率。行为发生之日能否确定
本身未定时锚点未定，不推定为发现之日。 -/
@[legal_model] def recoveryRateAnchor :
    LegalModel (FactStatus → FactStatus → Option RateAnchor) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 22, "2"⟩,
        "因纳税人、扣缴义务人违反规定需要追征税款的，应当适用违反规定行为发生之日实施的税率"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_066", "2024-12-01", 22, "2"⟩,
          "行为发生之日不能确定的，适用海关发现该行为之日实施的税率。"⟩,
         .relatedProvision,
         "行为发生之日不能确定时适用海关发现该行为之日实施的税率。"⟩]
     methods := [.literal]
     conclusion := "追征以违反规定行为发生之日为锚点，该日不能确定时以海关发现之日为锚点。"
     scopeNote := "是否因违反规定需要追征、行为发生之日能否确定由外部核定；能否确定未定时锚点未定。"
     externalFacts := ["是否因纳税人、扣缴义务人违反规定需要追征税款",
       "违反规定行为发生之日能否确定"] },
   fun recoveryNeeded violationDayDeterminable =>
     if recoveryNeeded = .established then
       match violationDayDeterminable with
       | .established => some .violationDay
       | .negated => some .discoveryDay
       | .undetermined => none
     else none⟩

theorem recoveryRateAnchor_violationDay :
    recoveryRateAnchor.expected .established .established =
      some .violationDay := rfl

theorem recoveryRateAnchor_discoveryDay :
    recoveryRateAnchor.expected .established .negated =
      some .discoveryDay := rfl

theorem recoveryRateAnchor_undetermined_none
    (recoveryNeeded violationDayDeterminable : FactStatus)
    (h : recoveryNeeded ≠ .established ∨
      violationDayDeterminable = .undetermined) :
    recoveryRateAnchor.expected recoveryNeeded violationDayDeterminable =
      none := by
  cases recoveryNeeded <;> cases violationDayDeterminable <;>
    simp_all [recoveryRateAnchor]

/-- 计征方式（第23条）：从价计征、从量计征、复合计征。 -/
@[legal_model, legal_non_action] inductive AssessmentMethod where
  | adValorem
  | specific
  | compound
  deriving DecidableEq, Repr


@[legal_model] def assessmentMethods : LegalModel (List AssessmentMethod) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 23, "1"⟩,
        "关税实行从价计征、从量计征、复合计征的方式征收。"⟩
     methods := [.literal]
     conclusion := "关税计征方式共三类：从价计征、从量计征、复合计征。"
     scopeNote := "具体货物适用哪种计征方式由税则与外部核定确定。" },
   [.adValorem, .specific, .compound]⟩

@[legal_model] def assessmentMethodMapping :
    LegalModel.EnumerationMapping assessmentMethods where
  entries := [("从价计征", [.adValorem]),
    ("从量计征", [.specific]),
    ("复合计征", [.compound])]

/-- 应纳税额计征公式（第23条）：从价计征为计税价格乘以比例税率，
从量计征为货物数量乘以定额税率，复合计征为两者之和。计税价格、
货物数量、比例税率、定额税率量纲不同、分别输入。只校验参与
所选公式的输入：从价仅校验计税价格与比例税率，从量仅校验货物
数量与定额税率，复合校验四项；参与输入为负属非法输入不产生
应纳税额，不参与公式的无关输入（含负数）不影响结果。 -/
@[legal_model] def taxAssessment :
    LegalModel (AssessmentMethod → Rat → Rat → Rat → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 23, "1"⟩,
        "关税实行从价计征、从量计征、复合计征的方式征收。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_066", "2024-12-01", 23, "2"⟩,
          "实行从价计征的，应纳税额按照计税价格乘以比例税率计算。"⟩,
         .relatedProvision, "从价计征应纳税额为计税价格乘以比例税率。"⟩,
        ⟨⟨⟨.registered "cn_05_066", "2024-12-01", 23, "3"⟩,
          "实行从量计征的，应纳税额按照货物数量乘以定额税率计算。"⟩,
         .relatedProvision, "从量计征应纳税额为货物数量乘以定额税率。"⟩,
        ⟨⟨⟨.registered "cn_05_066", "2024-12-01", 23, "4"⟩,
          "实行复合计征的，应纳税额按照计税价格乘以比例税率与货物数量乘以定额税率之和计算。"⟩,
         .relatedProvision, "复合计征应纳税额为从价部分与从量部分之和。"⟩]
     methods := [.literal]
     conclusion := "从价、从量、复合三种计征方式的应纳税额公式分别为计税价格乘比例税率、货物数量乘定额税率、两者之和。"
     scopeNote := "计税价格按第24至30条另核，税率按第10至19条另核，货物数量的计量单位与定额税率单位须一致并由外部核定；本模型只核公式与参与输入的非负性，从价不校验货物数量与定额税率、从量不校验计税价格与比例税率，无关输入不影响结果。"
     externalFacts := ["计征方式（从价计征、从量计征或者复合计征）",
       "计税价格（人民币元，精确有理数）",
       "比例税率（规范化有理数）",
       "货物数量（与定额税率单位一致，精确有理数）",
       "定额税率（每单位货物税额，人民币元）"] },
   fun method taxablePrice adValoremRate quantity specificRate =>
     match method with
     | .adValorem =>
         if 0 ≤ taxablePrice ∧ 0 ≤ adValoremRate then
           some (taxablePrice * adValoremRate) else none
     | .specific =>
         if 0 ≤ quantity ∧ 0 ≤ specificRate then
           some (quantity * specificRate) else none
     | .compound =>
         if 0 ≤ taxablePrice ∧ 0 ≤ adValoremRate ∧ 0 ≤ quantity ∧
             0 ≤ specificRate then
           some (taxablePrice * adValoremRate +
             quantity * specificRate)
         else none⟩

theorem taxAssessment_adValorem (price rate qty srate : Rat)
    (hp : 0 ≤ price) (hr : 0 ≤ rate) :
    taxAssessment.expected .adValorem price rate qty srate =
      some (price * rate) := by
  simp [taxAssessment, hp, hr]

theorem taxAssessment_adValorem_irrelevant_inputs
    (price rate qty₁ srate₁ qty₂ srate₂ : Rat)
    (hp : 0 ≤ price) (hr : 0 ≤ rate) :
    taxAssessment.expected .adValorem price rate qty₁ srate₁ =
      taxAssessment.expected .adValorem price rate qty₂ srate₂ := by
  rw [taxAssessment_adValorem price rate qty₁ srate₁ hp hr,
    taxAssessment_adValorem price rate qty₂ srate₂ hp hr]

theorem taxAssessment_specific (price rate qty srate : Rat)
    (hq : 0 ≤ qty) (hs : 0 ≤ srate) :
    taxAssessment.expected .specific price rate qty srate =
      some (qty * srate) := by
  simp [taxAssessment, hq, hs]

theorem taxAssessment_specific_irrelevant_inputs
    (price₁ rate₁ price₂ rate₂ qty srate : Rat)
    (hq : 0 ≤ qty) (hs : 0 ≤ srate) :
    taxAssessment.expected .specific price₁ rate₁ qty srate =
      taxAssessment.expected .specific price₂ rate₂ qty srate := by
  rw [taxAssessment_specific price₁ rate₁ qty srate hq hs,
    taxAssessment_specific price₂ rate₂ qty srate hq hs]

theorem taxAssessment_compound (price rate qty srate : Rat)
    (hp : 0 ≤ price) (hr : 0 ≤ rate) (hq : 0 ≤ qty) (hs : 0 ≤ srate) :
    taxAssessment.expected .compound price rate qty srate =
      some (price * rate + qty * srate) := by
  simp [taxAssessment, hp, hr, hq, hs]

theorem taxAssessment_compound_eq_sum (price rate qty srate : Rat)
    (hp : 0 ≤ price) (hr : 0 ≤ rate) (hq : 0 ≤ qty) (hs : 0 ≤ srate) :
    ∃ x y z,
      taxAssessment.expected .adValorem price rate qty srate = some x ∧
        taxAssessment.expected .specific price rate qty srate = some y ∧
        taxAssessment.expected .compound price rate qty srate = some z ∧
        z = x + y := by
  exact ⟨price * rate, qty * srate, price * rate + qty * srate,
    taxAssessment_adValorem price rate qty srate hp hr,
    taxAssessment_specific price rate qty srate hq hs,
    taxAssessment_compound price rate qty srate hp hr hq hs, rfl⟩

theorem taxAssessment_compound_ge_components (price rate qty srate : Rat)
    (hp : 0 ≤ price) (hr : 0 ≤ rate) (hq : 0 ≤ qty) (hs : 0 ≤ srate) :
    ∃ z, taxAssessment.expected .compound price rate qty srate = some z ∧
      price * rate ≤ z ∧ qty * srate ≤ z := by
  refine ⟨price * rate + qty * srate,
    taxAssessment_compound price rate qty srate hp hr hq hs, ?_, ?_⟩
  · have h : 0 ≤ qty * srate := Rat.mul_nonneg hq hs
    grind
  · have h : 0 ≤ price * rate := Rat.mul_nonneg hp hr
    grind

theorem taxAssessment_zero_price_quantity (rate srate : Rat)
    (hr : 0 ≤ rate) (hs : 0 ≤ srate) (method : AssessmentMethod) :
    taxAssessment.expected method 0 rate 0 srate = some 0 := by
  cases method <;> simp [taxAssessment, hr, hs] <;> grind

theorem taxAssessment_monotone_price (p₁ p₂ rate qty srate : Rat)
    (hp₁ : 0 ≤ p₁) (hr : 0 ≤ rate) (hq : 0 ≤ qty) (hs : 0 ≤ srate)
    (h : p₁ ≤ p₂) :
    ∃ x y,
      taxAssessment.expected .compound p₁ rate qty srate = some x ∧
        taxAssessment.expected .compound p₂ rate qty srate = some y ∧
        x ≤ y := by
  refine ⟨p₁ * rate + qty * srate, p₂ * rate + qty * srate,
    taxAssessment_compound p₁ rate qty srate hp₁ hr hq hs,
    taxAssessment_compound p₂ rate qty srate (by grind) hr hq hs, ?_⟩
  have h1 : p₁ * rate ≤ p₂ * rate :=
    Rat.mul_le_mul_of_nonneg_right h hr
  grind

theorem taxAssessment_negative_none (method : AssessmentMethod)
    (price rate qty srate : Rat)
    (h : match method with
      | .adValorem => price < 0 ∨ rate < 0
      | .specific => qty < 0 ∨ srate < 0
      | .compound => price < 0 ∨ rate < 0 ∨ qty < 0 ∨ srate < 0) :
    taxAssessment.expected method price rate qty srate = none := by
  cases method
  · simp only [taxAssessment]
    split
    · rename_i hc
      rcases h with h | h <;> grind
    · rfl
  · simp only [taxAssessment]
    split
    · rename_i hc
      rcases h with h | h <;> grind
    · rfl
  · simp only [taxAssessment]
    split
    · rename_i hc
      rcases h with h | h | h | h <;> grind
    · rfl

end CnLaw.Semantics.Economic.CustomsDuty.RateTimingAndAssessment
