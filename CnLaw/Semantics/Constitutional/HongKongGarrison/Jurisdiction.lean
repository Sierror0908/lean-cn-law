import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国香港特别行政区驻军法：执法豁免与司法管辖（第 7、20–27 条）

- 官方法源：《中华人民共和国香港特别行政区驻军法》（1996 年 12 月 30 日第八届全国人民代表大会常务委员会第二十三次会议通过，
  中华人民共和国主席令第八十号公布，自 1997 年 7 月 1 日起施行；全国目录 `cn_02_030`）。
- 覆盖条款：第 7 条第 1 款（及第 2 款保留边界）、第 20 条第 1–3 款、第 21 条、第 22 条、第 23 条、第 24 条、第 25 条、第 26 条、第 27 条。
- 阅读导航：
  1. 第 7 条：装备物资与持证执行职务人员、车辆免受香港特区执法人员检查、搜查和扣押；
  2. 第 20–22 条：刑事管辖划分、双方协商移交、共同被告分案、拘捕后羁押移交及刑罚执行地点；
  3. 第 23–26 条：民事侵权管辖与损害赔偿准据法、合同纠纷协商/书面仲裁/诉讼顺序、驻军证明文件反证规则、国防等国家行为管辖豁免；
  4. 第 27 条：判决履行义务与禁止对驻军财产强制执行的分离。
- 共用计算口径与边界：所有事实前提均采用 `CnLaw.Organization.FactStatus`（`established` / `negated` / `undetermined`），
  严格 fail-closed，未查明事实绝不静默塌缩为否定值。模型仅刻画法条明文规定的管辖、豁免与程序要件，
  不替代具体案件中的事实认定、罪名构成、仲裁协议效力审查或香港特别行政区本地法例的另行适用。
-/

namespace CnLaw.Semantics.HongKongGarrison.Jurisdiction

open CnLaw CnLaw.Organization

/-! ## 第 7 条：装备物资与持证执行职务人员、车辆免受检查、搜查和扣押 -/

@[legal_source] def art7p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_030", "1997-07-01", 7, "1"⟩
  quotation := "香港驻军的飞行器、舰船等武器装备和物资以及持有香港驻军制发的证件或者证明文件的执行职务的人员和车辆，不受香港特别行政区执法人员检查、搜查和扣押。"

@[legal_source] def art7p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_030", "1997-07-01", 7, "2"⟩
  quotation := "香港驻军和香港驻军人员并享有在香港特别行政区实施的法律规定的其他权利和豁免。"

/-- 第 7 条第 1 款所列三类免受检查、搜查和扣押的对象类别。 -/
@[legal_model, legal_non_action] inductive EnforcementTarget where
  | weaponsAndSupplies
  | personnel
  | vehicle
  deriving DecidableEq

/-- 第 7 条第 1 款明列的三类受保护对象清单。 -/
@[legal_model] def art7Targets : List EnforcementTarget :=
  [.weaponsAndSupplies, .personnel, .vehicle]

@[legal_model] def art7TargetsBinding : LegalModel (List EnforcementTarget) :=
  ⟨{ source := art7p1
     methods := [.literal]
     conclusion := "第 7 条第 1 款区分香港驻军的武器装备和物资、执行职务的人员、执行职务的车辆三类对象。"
     scopeNote := "仅列举第 7 条第 1 款明文对象类别，不含第 7 条第 2 款保留的其他权利和豁免。"
     assumptions := ["“飞行器、舰船等武器装备和物资”归入武器装备和物资类别。"]
     externalFacts := ["查明对象归属香港驻军及其实际类别。"] },
   art7Targets⟩

@[legal_model] def art7TargetsMapping : LegalModel.EnumerationMapping art7TargetsBinding :=
  { entries := [("武器装备和物资", [.weaponsAndSupplies]), ("人员", [.personnel]), ("车辆", [.vehicle])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 7 条第 1 款免受香港特别行政区执法人员检查、搜查和扣押的判定。
武器装备和物资直接受保护；人员和车辆须同时满足“执行职务”与“持有香港驻军制发的证件或者证明文件”。 -/
@[legal_model] def exemptFromHksarInspection (target : Option EnforcementTarget)
    (onDuty holdsGarrisonCertificate : FactStatus) : FactStatus :=
  match target with
  | some .weaponsAndSupplies => .established
  | some .personnel | some .vehicle => onDuty.and holdsGarrisonCertificate
  | none => .undetermined

@[legal_model] def art7ExemptionBinding :
    LegalModel (Option EnforcementTarget → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art7p1
     methods := [.literal, .systematic]
     supporting := [⟨art7p2, .relatedProvision, "第 7 条第 1 款豁免不成立时不排除第 2 款规定的其他权利和豁免。"⟩]
     conclusion := "武器装备和物资直接免受检查、搜查和扣押；人员和车辆须同时具备执行职务与持有驻军制发证件或证明文件两项要件。"
     scopeNote := "仅判定第 7 条第 1 款直接豁免；不成立不等于否定第 7 条第 2 款或其他法律下的权利豁免。"
     assumptions := ["输入目标已核定归属香港驻军；未核定类别用 none 表示。"]
     externalFacts := ["对象归属、是否执行职务、是否持有香港驻军制发的证件或证明文件。"] },
   exemptFromHksarInspection⟩

/-- 第 7 条第 1 款：香港驻军的武器装备和物资不以人员持证或执行职务状态为前提，直接免受检查、搜查和扣押。 -/
theorem art7_weapons_unconditionally_exempt (onDuty holdsCert : FactStatus) :
    exemptFromHksarInspection (some .weaponsAndSupplies) onDuty holdsCert = .established := rfl

/-- 第 7 条第 1 款：香港驻军人员免受检查、搜查和扣押，当且仅当同时查明执行职务且持有驻军制发证件或证明文件。 -/
theorem art7_personnel_exempt_iff (onDuty holdsCert : FactStatus) :
    exemptFromHksarInspection (some .personnel) onDuty holdsCert = .established ↔
    onDuty = .established ∧ holdsCert = .established := by
  cases onDuty <;> cases holdsCert <;> decide

/-- 第 7 条第 1 款：香港驻军车辆免受检查、搜查和扣押，当且仅当同时查明执行职务且持有驻军制发证件或证明文件。 -/
theorem art7_vehicle_exempt_iff (onDuty holdsCert : FactStatus) :
    exemptFromHksarInspection (some .vehicle) onDuty holdsCert = .established ↔
    onDuty = .established ∧ holdsCert = .established := by
  cases onDuty <;> cases holdsCert <;> decide

/-- 第 7 条第 1 款：对象类别未核定时 fail-closed 保持未定。 -/
theorem art7_unknown_target_undetermined (onDuty holdsCert : FactStatus) :
    exemptFromHksarInspection none onDuty holdsCert = .undetermined := rfl

-- 边界反例：执行职务但未持有驻军制发证件或证明文件的人员，第 7 条第 1 款直接豁免不成立。
example : exemptFromHksarInspection (some .personnel) .established .negated = .negated := by decide
-- 边界反例：持有驻军证件但非执行职务的车辆，第 7 条第 1 款直接豁免不成立。
example : exemptFromHksarInspection (some .vehicle) .negated .established = .negated := by decide

/-! ## 第 20 条：刑事管辖划分、双方协商移交与共同被告分案 -/

@[legal_source] def art20p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_030", "1997-07-01", 20, "1"⟩
  quotation := "香港驻军人员犯罪的案件由军事司法机关管辖；但是，香港驻军人员非执行职务的行为，侵犯香港居民、香港驻军以外的其他人的人身权、财产权以及其他违反香港特别行政区法律构成犯罪的案件，由香港特别行政区法院以及有关的执法机关管辖。"

@[legal_source] def art20p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_030", "1997-07-01", 20, "2"⟩
  quotation := "军事司法机关和香港特别行政区法院以及有关的执法机关对各自管辖的香港驻军人员犯罪的案件，如果认为由对方管辖更为适宜，经双方协商一致后，可以移交对方管辖。"

@[legal_source] def art20p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_030", "1997-07-01", 20, "3"⟩
  quotation := "军事司法机关管辖的香港驻军人员犯罪的案件中，涉及的被告人中的香港居民、香港驻军人员以外的其他人，由香港特别行政区法院审判。"

/-- 第 20 条第 1 款明列的两类刑事管辖机关。 -/
@[legal_model, legal_non_action] inductive CriminalForum where
  | militaryJudicialOrgans
  | hksarCourtsAndEnforcement
  deriving DecidableEq

/-- 第 20 条第 1 款明列的刑事管辖机关清单。 -/
@[legal_model] def art20Forums : List CriminalForum :=
  [.militaryJudicialOrgans, .hksarCourtsAndEnforcement]

@[legal_model] def art20ForumsBinding : LegalModel (List CriminalForum) :=
  ⟨{ source := art20p1
     methods := [.literal]
     conclusion := "香港驻军人员犯罪案件在军事司法机关与香港特别行政区法院以及有关的执法机关之间划分管辖。"
     scopeNote := "仅标识第 20 条第 1 款的两类管辖归属，不细化具体审级或侦查机关分工。"
     assumptions := ["两类管辖主体互斥作为初始管辖归属。"]
     externalFacts := ["案件是否涉及香港驻军人员涉嫌犯罪。"] },
   art20Forums⟩

@[legal_model] def art20ForumsMapping : LegalModel.EnumerationMapping art20ForumsBinding :=
  { entries := [("军事司法机关", [.militaryJudicialOrgans]),
                ("香港特别行政区法院以及有关的执法机关", [.hksarCourtsAndEnforcement])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 20 条第 1 款初始刑事管辖判定。
`garrisonCrime` 表示香港驻军人员犯罪案件前提成立；
`onDuty` 表示是否系执行职务的行为；
`externalOrHksarCrime` 表示是否侵犯香港居民、香港驻军以外的其他人的人身权、财产权或者其他违反香港特别行政区法律构成犯罪。
仅在满足但书两项合取条件时归香港特别行政区管辖；任一要件否定则归军事司法机关管辖；无法确定时返回 `none`。 -/
@[legal_model] def initialCriminalForum (garrisonCrime onDuty externalOrHksarCrime : FactStatus) :
    Option CriminalForum :=
  match garrisonCrime with
  | .established =>
    match onDuty.not.and externalOrHksarCrime with
    | .established => some .hksarCourtsAndEnforcement
    | .negated => some .militaryJudicialOrgans
    | .undetermined => none
  | .negated | .undetermined => none

@[legal_model] def art20p1Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → Option CriminalForum) :=
  ⟨{ source := art20p1
     methods := [.literal]
     conclusion := "香港驻军人员犯罪原则上由军事司法机关管辖；仅在非执行职务且侵犯外部人员人身/财产权或其他违反香港特区法律构成犯罪时，由香港特区法院及有关执法机关管辖。"
     scopeNote := "仅判定第 20 条第 1 款初始管辖，尚未计入第 2 款协商移交；不判定犯罪是否成立。"
     assumptions := ["将但书两项要件以强 Kleene 合取建模：执行职务已证成或外部/香港法犯罪已否定时，即便另一要件未决亦足以排除但书。"]
     externalFacts := ["行为人驻军人员身份、犯罪前提、是否执行职务、受害对象及是否违反香港特区法律构成犯罪。"] },
   initialCriminalForum⟩

/-- 第 20 条第 2 款：将刑事管辖切换到对方机关。 -/
@[legal_model] def otherCriminalForum : CriminalForum → CriminalForum
  | .militaryJudicialOrgans => .hksarCourtsAndEnforcement
  | .hksarCourtsAndEnforcement => .militaryJudicialOrgans

/-- 第 20 条第 2 款：协商移交后的刑事管辖。
须同时满足原管辖已确定、认为由对方管辖更为适宜、且经双方协商一致，方可移交对方管辖。 -/
@[legal_model] def transferredCriminalForum (initial : Option CriminalForum)
    (deemedMoreAppropriate mutualConsent : FactStatus) : Option CriminalForum :=
  match initial with
  | none => none
  | some f =>
    match deemedMoreAppropriate.and mutualConsent with
    | .established => some (otherCriminalForum f)
    | .negated => some f
    | .undetermined => none

@[legal_model] def art20p2Binding :
    LegalModel ((CriminalForum → CriminalForum) ×
      (Option CriminalForum → FactStatus → FactStatus → Option CriminalForum)) :=
  ⟨{ source := art20p2
     methods := [.literal]
     supporting := [⟨art20p1, .relatedProvision, "移交前提是先依第 1 款确定各自管辖。"⟩]
     conclusion := "任一方认为由对方管辖更为适宜的，必须经双方协商一致后，方可移交对方管辖；单方认为适宜不足以移交。"
     scopeNote := "仅刻画移交条件成就后的管辖结果；“可以移交”属于赋权而非强制，此处假设协商一致即发生移交。"
     assumptions := ["移交对象限于军事司法机关与香港特区法院及有关执法机关二者互转。"]
     externalFacts := ["是否认为对方管辖更为适宜、双方是否协商一致。"] },
   (otherCriminalForum, transferredCriminalForum)⟩

/-- 第 20 条第 3 款：军事司法机关管辖案件中，涉案香港居民或驻军以外其他被告人由香港特别行政区法院审判。 -/
@[legal_model] def coDefendantTriedByHksarCourt
    (militaryJurisdictionCase nonGarrisonDefendant : FactStatus) : FactStatus :=
  militaryJurisdictionCase.and nonGarrisonDefendant

@[legal_model] def art20p3Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art20p3
     methods := [.literal]
     supporting := [⟨art20p1, .relatedProvision, "前提为案件属军事司法机关管辖的香港驻军人员犯罪案件。"⟩]
     conclusion := "即便主案属军事司法机关管辖，涉案被告人中的香港居民及驻军人员以外的其他人，仍由香港特区法院审判。"
     scopeNote := "仅判定非驻军共同被告人的审判法院归属，不改变军事司法机关对驻军人员本人的管辖。"
     assumptions := ["香港居民与驻军人员以外的其他人合并为非驻军被告人事实输入。"]
     externalFacts := ["案件是否属军事司法机关管辖、具体被告人是否属香港居民或驻军人员以外的其他人。"] },
   coDefendantTriedByHksarCourt⟩

/-- 第 20 条第 1 款：香港特区取得初始刑事管辖权，当且仅当驻军人员犯罪前提成立、非执行职务且满足外部法益/香港法犯罪要件。 -/
theorem art20_hksar_criminal_jurisdiction_iff (c d e : FactStatus) :
    initialCriminalForum c d e = some .hksarCourtsAndEnforcement ↔
    c = .established ∧ d = .negated ∧ e = .established := by
  cases c <;> cases d <;> cases e <;> decide

/-- 第 20 条第 1 款：香港驻军人员执行职务的行为犯罪，不论是否触犯香港特区法律，初始管辖均归军事司法机关。 -/
theorem art20_on_duty_always_military (e : FactStatus) :
    initialCriminalForum .established .established e = some .militaryJudicialOrgans := by
  cases e <;> rfl

/-- 第 20 条第 1 款：香港驻军人员非执行职务行为若未侵犯外部人员人身/财产权且未违反香港特区法律构成犯罪，仍由军事司法机关管辖。 -/
theorem art20_off_duty_internal_only_military :
    initialCriminalForum .established .negated .negated = some .militaryJudicialOrgans := rfl

/-- 第 20 条第 2 款：缺乏双方协商一致时，单方认为由对方管辖更为适宜不得改变原管辖归属。 -/
theorem art20_transfer_blocked_without_consent (f : CriminalForum) (app : FactStatus) :
    transferredCriminalForum (some f) app .negated = some f := by
  cases app <;> rfl

/-- 第 20 条第 2 款：管辖移交对方发生，当且仅当认为对方更适宜与双方协商一致同时成立。 -/
theorem art20_transfer_flips_iff (f : CriminalForum) (app consent : FactStatus) :
    transferredCriminalForum (some f) app consent = some (otherCriminalForum f) ↔
    app = .established ∧ consent = .established := by
  cases f <;> cases app <;> cases consent <;> decide

/-- 第 20 条第 3 款：军事司法机关管辖案件中涉及非驻军被告人时，必由香港特区法院审判。 -/
theorem art20_codefendant_hksar_court_iff (m ng : FactStatus) :
    coDefendantTriedByHksarCourt m ng = .established ↔
    m = .established ∧ ng = .established := by
  cases m <;> cases ng <;> decide

-- 边界回归：是否执行职务未查明而外部犯罪已证成时，初始管辖 fail-closed 为 none。
example : initialCriminalForum .established .undetermined .established = none := by decide
-- 边界回归：协商一致状态未定时，移交结果 fail-closed 为 none。
example : transferredCriminalForum (some .militaryJudicialOrgans) .established .undetermined = none := by decide

/-! ## 第 21 条：拘捕后移交香港驻军羁押与第 20 条管辖衔接 -/

@[legal_source] def art21p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_030", "1997-07-01", 21, "1"⟩
  quotation := "香港特别行政区执法人员依法拘捕的涉嫌犯罪的人员，查明是香港驻军人员的，应当移交香港驻军羁押。被羁押的人员所涉及的案件，依照本法第二十条的规定确定管辖。"

/-- 第 21 条：香港特区执法人员依法拘捕的涉嫌犯罪人员，查明系香港驻军人员时应当移交香港驻军羁押。 -/
@[legal_model] def mustHandOverToGarrisonCustody
    (lawfulArrestByHksar verifiedGarrisonMember : FactStatus) : FactStatus :=
  lawfulArrestByHksar.and verifiedGarrisonMember

@[legal_model] def art21Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art21p1
     methods := [.literal, .systematic]
     supporting := [⟨art20p1, .relatedProvision, "移交羁押后的案件管辖仍依照第 20 条确定，二者分离。"⟩]
     conclusion := "依法拘捕并查明为香港驻军人员的，即应当移交香港驻军羁押；该移交义务不以军事司法机关最终享有管辖权为前提。"
     scopeNote := "仅判定羁押移交义务，不替代第 20 条的案件管辖判定，也不涉及移交后的提讯配合程序。"
     assumptions := ["拘捕合法性与驻军人员身份查明作为外部核定事实输入。"]
     externalFacts := ["是否由香港特区执法人员依法拘捕涉嫌犯罪人员、是否查明系香港驻军人员。"] },
   mustHandOverToGarrisonCustody⟩

/-- 第 21 条：查明系香港驻军人员即触发移交驻军羁押义务，即便该非执行职务案件依第 20 条第 1 款归香港特区管辖。 -/
theorem art21_custody_handover_independent_of_hksar_forum :
    mustHandOverToGarrisonCustody .established .established = .established ∧
    initialCriminalForum .established .negated .established = some .hksarCourtsAndEnforcement := by
  decide

/-- 第 21 条：移交驻军羁押义务成立，当且仅当依法拘捕与查明驻军人员身份同时成立。 -/
theorem art21_custody_handover_iff (arrested verified : FactStatus) :
    mustHandOverToGarrisonCustody arrested verified = .established ↔
    arrested = .established ∧ verified = .established := by
  cases arrested <;> cases verified <;> decide

-- 边界回归：尚未查明是否系香港驻军人员时，羁押移交义务保持未定。
example : mustHandOverToGarrisonCustody .established .undetermined = .undetermined := by decide

/-! ## 第 22 条：香港特区法院判处自由刑的执行地点与协商例外 -/

@[legal_source] def art22p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_030", "1997-07-01", 22, "1"⟩
  quotation := "香港驻军人员被香港特别行政区法院判处剥夺或者限制人身自由的刑罚的，依照香港特别行政区的法律规定送交执行；但是，香港特别行政区有关执法机关与军事司法机关对执行的地点另行协商确定的除外。"

/-- 第 22 条明列的两种刑罚执行地点路径。 -/
@[legal_model, legal_non_action] inductive ExecutionVenue where
  | hksarLawVenue
  | consultedAlternativeVenue
  deriving DecidableEq

/-- 第 22 条明列的刑罚执行地点路径清单。 -/
@[legal_model] def art22Venues : List ExecutionVenue :=
  [.hksarLawVenue, .consultedAlternativeVenue]

@[legal_model] def art22VenuesBinding : LegalModel (List ExecutionVenue) :=
  ⟨{ source := art22p1
     methods := [.literal]
     conclusion := "第 22 条区分为依香港特区法律送交执行与经有关执法机关同军事司法机关另行协商确定执行地点两种路径。"
     scopeNote := "仅适用于剥夺或者限制人身自由的刑罚，不涵盖罚金等非自由刑。"
     assumptions := ["另行协商确定的执行地点作为一个独立路径类别建模。"]
     externalFacts := ["判决刑罚种类及双方是否另行协商确定执行地点。"] },
   art22Venues⟩

@[legal_model] def art22VenuesMapping : LegalModel.EnumerationMapping art22VenuesBinding :=
  { entries := [("依照香港特别行政区的法律规定送交执行", [.hksarLawVenue]),
                ("对执行的地点另行协商确定", [.consultedAlternativeVenue])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 22 条：剥夺或限制人身自由刑罚的执行地点判定。 -/
@[legal_model] def penaltyExecutionVenue
    (sentencedToLibertyPenalty agreedAlternativeVenue : FactStatus) : Option ExecutionVenue :=
  match sentencedToLibertyPenalty with
  | .established =>
    match agreedAlternativeVenue with
    | .established => some .consultedAlternativeVenue
    | .negated => some .hksarLawVenue
    | .undetermined => none
  | .negated | .undetermined => none

@[legal_model] def art22Binding :
    LegalModel (FactStatus → FactStatus → Option ExecutionVenue) :=
  ⟨{ source := art22p1
     methods := [.literal]
     conclusion := "判处剥夺或限制人身自由刑罚的，原则上依香港特区法律送交执行；经双方另行协商确定执行地点的，依协商地点执行。"
     scopeNote := "非自由刑或协商结果未明时返回 none，不推定默认适用。"
     assumptions := ["判决已经发生法律效力且属于香港特区法院对驻军人员的判刑。"]
     externalFacts := ["是否被判处剥夺或限制人身自由的刑罚、香港特区有关执法机关与军事司法机关是否另行协商确定地点。"] },
   penaltyExecutionVenue⟩

/-- 第 22 条：依香港特区法律送交执行，当且仅当判处自由刑成立且未另行协商确定执行地点。 -/
theorem art22_hksar_execution_iff (liberty agreed : FactStatus) :
    penaltyExecutionVenue liberty agreed = some .hksarLawVenue ↔
    liberty = .established ∧ agreed = .negated := by
  cases liberty <;> cases agreed <;> decide

/-- 第 22 条：按另行协商地点执行，当且仅当判处自由刑成立且双方已另行协商确定地点。 -/
theorem art22_alternative_venue_iff (liberty agreed : FactStatus) :
    penaltyExecutionVenue liberty agreed = some .consultedAlternativeVenue ↔
    liberty = .established ∧ agreed = .established := by
  cases liberty <;> cases agreed <;> decide

-- 边界回归：非剥夺或限制人身自由的刑罚不落入第 22 条。
example : penaltyExecutionVenue .negated .negated = none := by decide

/-! ## 第 23 条与第 26 条：民事侵权管辖二分、损害赔偿准据法与国家行为豁免 -/

@[legal_source] def art23p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_030", "1997-07-01", 23, "1"⟩
  quotation := "香港驻军人员违反香港特别行政区的法律，侵害香港居民、香港驻军以外的其他人的民事权利的，当事人可以通过协商、调解解决；不愿通过协商、调解解决或者协商、调解不成的，被侵权人可以向法院提起诉讼。香港驻军人员非执行职务的行为引起的民事侵权案件，由香港特别行政区法院管辖；执行职务的行为引起的民事侵权案件，由中华人民共和国最高人民法院管辖，侵权行为的损害赔偿适用香港特别行政区法律。"

@[legal_source] def art26p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_030", "1997-07-01", 26, "1"⟩
  quotation := "香港驻军的国防等国家行为不受香港特别行政区法院管辖。"

/-- 第 23 条明列的民事侵权诉讼两类管辖法院。 -/
@[legal_model, legal_non_action] inductive TortForum where
  | hksarCourt
  | supremePeoplesCourt
  deriving DecidableEq

/-- 第 23 条明列的民事侵权管辖法院清单。 -/
@[legal_model] def art23Forums : List TortForum :=
  [.hksarCourt, .supremePeoplesCourt]

@[legal_model] def art23ForumsBinding : LegalModel (List TortForum) :=
  ⟨{ source := art23p1
     methods := [.literal]
     conclusion := "第 23 条按是否执行职务，将民事侵权案件管辖划分为香港特别行政区法院与中华人民共和国最高人民法院。"
     scopeNote := "仅刻画第 23 条民事侵权诉讼的管辖法院，不含合同纠纷或刑事附带民事。"
     assumptions := ["两类管辖法院按职务行为与非职务行为严格二分。"]
     externalFacts := ["侵权行为是否系驻军人员执行职务的行为。"] },
   art23Forums⟩

@[legal_model] def art23ForumsMapping : LegalModel.EnumerationMapping art23ForumsBinding :=
  { entries := [("由香港特别行政区法院管辖", [.hksarCourt]),
                ("由中华人民共和国最高人民法院管辖", [.supremePeoplesCourt])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 23 条：民事侵权诉讼的管辖法院判定。
须具备侵权前提且不愿协商/调解或协商/调解不成；非执行职务归香港特区法院，执行职务归最高人民法院。 -/
@[legal_model] def tortJurisdiction
    (qualifyingTort unwillingOrFailedMediation onDuty : FactStatus) : Option TortForum :=
  match qualifyingTort.and unwillingOrFailedMediation with
  | .established =>
    match onDuty with
    | .negated => some .hksarCourt
    | .established => some .supremePeoplesCourt
    | .undetermined => none
  | .negated | .undetermined => none

/-- 第 23 条后句：执行职务的行为引起的民事侵权案件由最高人民法院管辖时，侵权行为的损害赔偿适用香港特别行政区法律。 -/
@[legal_model] def onDutyTortDamagesApplyHksarLaw
    (qualifyingTort unwillingOrFailedMediation onDuty : FactStatus) : FactStatus :=
  (qualifyingTort.and unwillingOrFailedMediation).and onDuty

@[legal_model] def art23Binding :
    LegalModel ((FactStatus → FactStatus → FactStatus → Option TortForum) ×
      (FactStatus → FactStatus → FactStatus → FactStatus)) :=
  ⟨{ source := art23p1
     methods := [.literal, .systematic]
     supporting := [⟨art26p1, .relatedProvision, "国防等国家行为另受第 26 条香港特区法院管辖豁免约束。"⟩]
     conclusion := "被侵权人在不愿或未能协商调解时可起诉：非执行职务归香港特区法院，执行职务归最高人民法院，且明确规定损害赔偿适用香港特区法律。"
     scopeNote := "不替代侵权构成要件与损害数额认定；若执行职务行为同时涉及第 26 条国防等国家行为，最高人民法院是否受案及审查边界留待法学复核。"
     assumptions := ["将“违反香港特区法律且侵害香港居民、驻军以外其他人的民事权利”合并为 qualifyingTort 输入。"]
     externalFacts := ["是否构成侵害外部民事权利的违反香港法行为、协商调解意愿与结果、是否执行职务。"] },
   (tortJurisdiction, onDutyTortDamagesApplyHksarLaw)⟩

/-- 第 26 条：香港驻军的国防等国家行为不受香港特别行政区法院管辖。 -/
@[legal_model] def hksarCourtBarredByActOfState (garrisonActOfState : FactStatus) : FactStatus :=
  garrisonActOfState

@[legal_model] def art26Binding : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art26p1
     methods := [.literal]
     conclusion := "凡属香港驻军的国防等国家行为，香港特别行政区法院均无管辖权。"
     scopeNote := "仅判定香港特区法院管辖排除；何种行为构成“国防等国家行为”须结合基本法第 19 条等另行核定。"
     assumptions := ["国家行为定性作为外部事实/法律前提输入，不静默推断。"]
     externalFacts := ["涉案行为是否属于香港驻军的国防等国家行为。"] },
   hksarCourtBarredByActOfState⟩

/-- 第 23 条：民事侵权归最高人民法院管辖且损害赔偿适用香港特区法律，当且仅当侵权前提、诉讼触发与执行职务均成立。 -/
theorem art23_on_duty_spc_with_hksar_law_iff (q m d : FactStatus) :
    (tortJurisdiction q m d = some .supremePeoplesCourt ∧
      onDutyTortDamagesApplyHksarLaw q m d = .established) ↔
    q = .established ∧ m = .established ∧ d = .established := by
  cases q <;> cases m <;> cases d <;> decide

/-- 第 23 条：民事侵权归香港特区法院管辖，当且仅当侵权前提、诉讼触发成立且非执行职务。 -/
theorem art23_off_duty_hksar_court_iff (q m d : FactStatus) :
    tortJurisdiction q m d = some .hksarCourt ↔
    q = .established ∧ m = .established ∧ d = .negated := by
  cases q <;> cases m <;> cases d <;> decide

/-- 第 26 条：国防等国家行为已证成时，香港特区法院管辖权必然被排除。 -/
theorem art26_act_of_state_bars_hksar_court_iff (s : FactStatus) :
    hksarCourtBarredByActOfState s = .established ↔ s = .established := by
  cases s <;> decide

-- 边界回归：职务性未核定时，第 23 条管辖法院 fail-closed 为 none。
example : tortJurisdiction .established .established .undetermined = none := by decide

/-! ## 第 24 条：合同纠纷的协商调解、书面仲裁与法院诉讼顺序 -/

@[legal_source] def art24p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_030", "1997-07-01", 24, "1"⟩
  quotation := "香港驻军的机关或者单位在香港特别行政区与香港居民、香港驻军以外的其他人发生合同纠纷时，当事人可以通过协商、调解解决。当事人不愿通过协商、调解解决或者协商、调解不成的，可以依据合同中的仲裁条款或者事后达成的书面仲裁协议，向仲裁机构申请仲裁。当事人没有在合同中订立仲裁条款，事后又没有达成书面仲裁协议的，可以向香港特别行政区法院提起诉讼；但是，当事人对提起诉讼的法院另有约定的除外。"

/-- 第 24 条在协商、调解以外明列的三类正式争议解决路径。 -/
@[legal_model, legal_non_action] inductive ContractDisputeRoute where
  | arbitration
  | hksarCourt
  | agreedOtherCourt
  deriving DecidableEq

/-- 第 24 条明列的合同纠纷正式解决路径清单。 -/
@[legal_model] def art24Routes : List ContractDisputeRoute :=
  [.arbitration, .hksarCourt, .agreedOtherCourt]

@[legal_model] def art24RoutesBinding : LegalModel (List ContractDisputeRoute) :=
  ⟨{ source := art24p1
     methods := [.literal]
     conclusion := "第 24 条在协商调解之后按顺序区分仲裁机构仲裁、香港特区法院诉讼及当事人另有约定的法院诉讼三条路径。"
     scopeNote := "仅涵盖驻军机关或单位在香港特区与香港居民或驻军以外其他人的合同纠纷。"
     assumptions := ["三条路径作为协商调解未果后的正式救济分流结果。"]
     externalFacts := ["合同主体、纠纷发生地、仲裁条款或书面仲裁协议及协议管辖约定。"] },
   art24Routes⟩

@[legal_model] def art24RoutesMapping : LegalModel.EnumerationMapping art24RoutesBinding :=
  { entries := [("向仲裁机构申请仲裁", [.arbitration]),
                ("向香港特别行政区法院提起诉讼", [.hksarCourt]),
                ("对提起诉讼的法院另有约定", [.agreedOtherCourt])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 24 条：合同纠纷正式解决路径判定。
有合同仲裁条款或事后书面仲裁协议的，进入仲裁路径；二者均无时，有协议管辖法院的依约定，否则由香港特区法院管辖。 -/
@[legal_model] def contractDisputeRoute
    (qualifyingContractDispute unwillingOrFailedMediation
      contractArbClause writtenPostArbAgreement agreedOtherCourt : FactStatus) :
    Option ContractDisputeRoute :=
  match qualifyingContractDispute.and unwillingOrFailedMediation with
  | .established =>
    match contractArbClause.or writtenPostArbAgreement with
    | .established => some .arbitration
    | .undetermined => none
    | .negated =>
      match agreedOtherCourt with
      | .established => some .agreedOtherCourt
      | .negated => some .hksarCourt
      | .undetermined => none
  | .negated | .undetermined => none

@[legal_model] def art24Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      Option ContractDisputeRoute) :=
  ⟨{ source := art24p1
     methods := [.literal]
     conclusion := "合同仲裁条款或事后书面仲裁协议优先阻却法院诉讼；二者均不存在时，默认由香港特区法院管辖，但当事人对法院另有约定的从其约定。"
     scopeNote := "事后仲裁协议须为书面形式；口头仲裁合意不满足第 24 条书面要件。不审查仲裁协议或管辖协议本身的效力瑕疵。"
     assumptions := ["合同中仲裁条款与事后书面仲裁协议均视为有效存在与否的已核定事实。"]
     externalFacts := ["是否属合格合同纠纷、协商调解状态、合同仲裁条款、事后书面仲裁协议、法院管辖另行约定。"] },
   contractDisputeRoute⟩

/-- 第 24 条：存在合同仲裁条款或事后书面仲裁协议时，进入仲裁路径并排除法院诉讼（不论是否另有法院约定）。 -/
theorem art24_arbitration_priority (q m clause post agreed : FactStatus)
    (hq : q = .established) (hm : m = .established)
    (harb : clause = .established ∨ post = .established) :
    contractDisputeRoute q m clause post agreed = some .arbitration := by
  subst hq; subst hm
  rcases harb with h | h
  · subst h; cases post <;> rfl
  · subst h; cases clause <;> rfl

/-- 第 24 条：向香港特区法院起诉成立，当且仅当纠纷与触发条件成立、无合同仲裁条款、无事后书面仲裁协议且无另行法院约定。 -/
theorem art24_hksar_court_iff (q m clause post agreed : FactStatus) :
    contractDisputeRoute q m clause post agreed = some .hksarCourt ↔
    q = .established ∧ m = .established ∧ clause = .negated ∧ post = .negated ∧ agreed = .negated := by
  cases q <;> cases m <;> cases clause <;> cases post <;> cases agreed <;> decide

/-- 第 24 条：无仲裁条款且无事后书面仲裁协议时，当事人对起诉法院的另行约定优先于香港特区法院默认管辖。 -/
theorem art24_agreed_court_overrides_hksar :
    contractDisputeRoute .established .established .negated .negated .established =
      some .agreedOtherCourt := rfl

-- 边界回归：缺少合同仲裁条款且仅有口头仲裁合意（writtenPostArbAgreement = .negated）、无另行法院约定时，仍可向香港特区法院起诉。
example : contractDisputeRoute .established .established .negated .negated .negated =
    some .hksarCourt := by decide
-- 边界回归：事后书面仲裁协议存在与否未查明时，fail-closed 为 none。
example : contractDisputeRoute .established .established .negated .undetermined .negated = none := by decide

/-! ## 第 25 条：驻军证明文件的证据效力与反证推翻 -/

@[legal_source] def art25p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_030", "1997-07-01", 25, "1"⟩
  quotation := "在香港特别行政区法院的诉讼活动中，香港驻军对香港驻军人员身份、执行职务的行为等事实发出的证明文件为有效证据。但是，相反证据成立的除外。"

/-- 第 25 条：香港驻军在特区法院诉讼中就驻军人员身份、执行职务行为等事实发出的证明文件，在相反证据未成立时为有效证据。 -/
@[legal_model] def garrisonCertificateValid
    (inHksarCourtProceedings issuedForIdentityOrDuty contraryEvidenceEstablished : FactStatus) :
    FactStatus :=
  (inHksarCourtProceedings.and issuedForIdentityOrDuty).and contraryEvidenceEstablished.not

@[legal_model] def art25Binding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art25p1
     methods := [.literal]
     conclusion := "在香港特区法院诉讼中，驻军就身份或执行职务等事实出具的证明文件为有效证据，但相反证据成立的除外。"
     scopeNote := "仅判定证明文件是否保持法定有效证据地位；相反证据的举证责任与证明标准须依香港特区证据法另核。"
     assumptions := ["相反证据成立与否未决时保留未定，不静默推定证明文件未被推翻。"]
     externalFacts := ["是否处于香港特区法院诉讼活动、证明文件是否由香港驻军就身份/执行职务等事实发出、相反证据是否成立。"] },
   garrisonCertificateValid⟩

/-- 第 25 条：证明文件保持有效证据地位，当且仅当诉讼场景与证明文件要件成立且相反证据被否定。 -/
theorem art25_certificate_valid_iff (p cert contrary : FactStatus) :
    garrisonCertificateValid p cert contrary = .established ↔
    p = .established ∧ cert = .established ∧ contrary = .negated := by
  cases p <;> cases cert <;> cases contrary <;> decide

/-- 第 25 条：相反证据成立时，证明文件的有效证据地位必然被推翻。 -/
theorem art25_contrary_evidence_rebuts (p cert : FactStatus) :
    garrisonCertificateValid p cert .established = .negated := by
  unfold garrisonCertificateValid
  cases p <;> cases cert <;> rfl

-- 边界回归：相反证据是否成立尚在审理（未定）时，证明文件效力保持未定。
example : garrisonCertificateValid .established .established .undetermined = .undetermined := by decide

/-! ## 第 27 条：判决履行义务与禁止对驻军财产强制执行的非对称结构 -/

@[legal_source] def art27p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_030", "1997-07-01", 27, "1"⟩
  quotation := "香港特别行政区法院作出的判决、裁定涉及香港驻军的机关或者单位的财产执行的，香港驻军的机关或者单位必须履行；但是，香港特别行政区法院不得对香港驻军的武器装备、物资和其他财产实施强制执行。"

/-- 第 27 条前段：香港特区法院裁判涉及驻军机关或单位财产执行的，该机关或单位负有履行义务。 -/
@[legal_model] def garrisonUnitMustComply (judgmentInvolvesUnitProperty : FactStatus) : FactStatus :=
  judgmentInvolvesUnitProperty

/-- 第 27 条但书：香港特区法院不得对香港驻军的武器装备、物资和其他财产实施强制执行。 -/
@[legal_model] def hksarCompulsoryExecutionBarredByArt27 (targetIsGarrisonProperty : FactStatus) :
    FactStatus :=
  targetIsGarrisonProperty

@[legal_model] def art27Binding :
    LegalModel ((FactStatus → FactStatus) × (FactStatus → FactStatus)) :=
  ⟨{ source := art27p1
     methods := [.literal]
     conclusion := "涉及驻军机关或单位财产执行的特区法院裁判，驻军机关或单位必须履行；但特区法院不得对驻军武器装备、物资和其他财产实施强制执行。"
     scopeNote := "但书仅判断本条禁令是否适用。标的非驻军财产时，不能据此推定执行获准。条文未明示不履行时的替代强制执行机制，留待法学复核定性。"
     assumptions := ["武器装备、物资及其他驻军财产统一以 targetIsGarrisonProperty 表达。"]
     externalFacts := ["裁判是否涉及驻军机关或单位财产执行、拟执行标的物是否属于香港驻军财产。"] },
   (garrisonUnitMustComply, hksarCompulsoryExecutionBarredByArt27)⟩

/-- 第 27 条非对称性质定理：当特区法院裁判涉及驻军机关或单位财产执行且标的为驻军财产时，
驻军机关或单位必须履行，同时香港特区法院不得对该财产实施强制执行。 -/
theorem art27_comply_without_compulsory_execution :
    garrisonUnitMustComply .established = .established ∧
    hksarCompulsoryExecutionBarredByArt27 .established = .established := by
  decide

/-- 第 27 条：本条强制执行禁令成立，当且仅当标的确属香港驻军财产。 -/
theorem art27_compulsory_execution_barred_iff (isGarrisonProp : FactStatus) :
    hksarCompulsoryExecutionBarredByArt27 isGarrisonProp = .established ↔
    isGarrisonProp = .established := by
  cases isGarrisonProp <;> decide

-- 边界回归：标的物是否属驻军财产未查明时，本条禁令是否适用保持未定。
example : hksarCompulsoryExecutionBarredByArt27 .undetermined = .undetermined := by decide

/-- 第 27 条：仅在确认标的非驻军财产时排除本条禁令，执行依据和其他限制仍须另核。 -/
theorem art27_compulsory_execution_not_barred_iff (isGarrisonProp : FactStatus) :
    hksarCompulsoryExecutionBarredByArt27 isGarrisonProp = .negated ↔
    isGarrisonProp = .negated := by
  cases isGarrisonProp <;> decide

example : hksarCompulsoryExecutionBarredByArt27 .negated = .negated := by decide

end CnLaw.Semantics.HongKongGarrison.Jurisdiction
