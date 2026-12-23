import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国国防交通法》资源管控、储备调用报废、运输定价与法律责任

法源范围：《中华人民共和国国防交通法》（2016年9月3日第十二届全国人民代表大会常务委员会
第二十二次会议通过，中华人民共和国主席令第五十号公布，自2017年1月1日起施行；全国目录编号 `cn_04_061`）。

已建模条款与阅读导航：
1. 第23条第2款：国防交通工程设施改变用途或报废的逐级上报与批准主体（`facilityDisposalAuthorized`）。
2. 第39条：公民和组织完成国防运输任务费用的“不低于市场价格”支付下限（`transportFeeCompliant`）。
3. 第45条第2款：国防交通控制范围土地占用的三部门联合批准条件（`controlZoneOccupationAuthorized`）。
4. 第53条：国防交通储备物资中央/地方分级调用批准、储存管理单位执行义务与禁止擅自动用
   （`reserveMobilizationAuthorized`、`reserveExecutionDutyBreached`）。
5. 第54条：国防交通储备物资改变用途或报废的实质前提、分级技术鉴定审核与财政审批两步程序
   （`reserveDisposalSubstantiveMet`、`reserveDisposalApproved`）。
6. 第55条：七类行政违法行为、县级以上双执法主体、责令改正/处分、有违法所得时没收并处
   一倍以上五倍以下罚款及财产损失赔偿（`art55EnforcementCompetent`、`art55Sanction`、`fineWithinArt55Band`）。
7. 第58条第2款：国防运输定义及军队运用自身资源运输转致中央军委规定的适用排除（`defenseTransportRegime`）。
8. 第59条：与国防交通密切相关的信息设施、设备与专业保障队伍适用及信息动员特别规定优先（`infoFacilityRegime`）。

共用计算口径与模型边界：
- 金额统一以整数“分”（`Nat`）计量，杜绝浮点误差。
- 需外部核定的事实条件与批准状态复用 `CnLaw.Organization.FactStatus`，未知事实保持 `.undetermined`，
  不以否定值冒充未知。
- 忠实记录三条可证的规范张力与空白，不通过附加法定原文之外的前提予以隐藏：
  (1) 第55条仅规定“有违法所得的，予以没收，并处违法所得一倍以上五倍以下罚款”，当违法所得为 0 时
      （如拒绝或故意拖延执行国防运输、抢修抢建或物资调用任务而无直接违法所得），本条无替代性定额罚款幅度；
  (2) 第53条第3款禁止储存管理单位“拒绝或者拖延”，而第55条第4项仅处罚“拒绝或者故意拖延”，
      非故意拖延构成第53条第3款义务违反但不落入第55条第4项行政处罚要件；
  (3) 违反第45条第2款擅自占用国防交通控制范围土地的行为未列入第55条七项违法行为清单，
      其行政责任衔接（如《土地管理法》《城乡规划法》）留待法学复核。
- 具体市场价格认定、2018年机构改革后“国土资源主管部门”与“城乡规划主管部门”职能整合至自然资源主管部门的
  职权承继、以及第57条治安管理处罚与刑事责任衔接均由个案另行核定。
-/

namespace CnLaw.Semantics.Administrative.DefenseTransport

open CnLaw CnLaw.Organization

/-! ## 第23条第2款：国防交通工程设施改变用途或报废审批 -/

/-- 第23条第2款明列的国防交通工程设施改变用途或报废批准机关类别。 -/
@[legal_model, legal_non_action] inductive FacilityDisposalApprover where
  | nationalAgency
  | authorizedAgency
  | otherAgency
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非本款明列的无权批准机关，仅用于表示范围外主体"] FacilityDisposalApprover.otherAgency

/-- 第23条第2款：须由国防交通工程设施管理单位逐级上报，并由国家国防交通主管机构
或其授权的国防交通主管机构批准。逐级上报与批准事实均由外部核定。 -/
@[legal_model] def facilityDisposalAuthorized (approver : FacilityDisposalApprover)
    (reportedLevelByLevel approved : FactStatus) : FactStatus :=
  let competent := match approver with
    | .nationalAgency | .authorizedAgency => FactStatus.established
    | .otherAgency => FactStatus.negated
  FactStatus.all [competent, reportedLevelByLevel, approved]

@[legal_source] def sourceArt23p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 23, "2"⟩
  quotation := "国防交通工程设施需要改变用途或者作报废处理的，由国防交通工程设施管理单位逐级上报国家国防交通主管机构或者其授权的国防交通主管机构批准。"

@[legal_model] def facilityDisposalBinding :
    LegalModel (FacilityDisposalApprover → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt23p2
     methods := [.literal]
     conclusion := "国防交通工程设施改变用途或报废须经管理单位逐级上报，并由国家国防交通主管机构或其授权的国防交通主管机构批准。"
     scopeNote := "仅判断本款规定的上报与批准主体要件；具体授权文件效力及设施是否属于国防交通工程设施（第58条第1款）须另行核定。"
     externalFacts := ["管理单位是否逐级上报。", "批准机关是否实际作出批准及是否具有合法授权。"] },
   facilityDisposalAuthorized⟩

@[legal_model] def facilityDisposalApprovers : LegalModel (List FacilityDisposalApprover) :=
  LegalModel.mk facilityDisposalBinding.reading [.nationalAgency, .authorizedAgency]

@[legal_model] def facilityDisposalApproverMapping :
    LegalModel.EnumerationMapping facilityDisposalApprovers :=
  { entries := [
      ("国家国防交通主管机构", [.nationalAgency]),
      ("其授权的国防交通主管机构", [.authorizedAgency])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第23条第2款授权成立当且仅当批准主体为国家机构或其授权机构，且逐级上报与批准均已成立。 -/
theorem facility_disposal_authorized_iff (approver : FacilityDisposalApprover)
    (reported approved : FactStatus) :
    facilityDisposalAuthorized approver reported approved = .established ↔
      (approver = .nationalAgency ∨ approver = .authorizedAgency) ∧
      reported = .established ∧ approved = .established := by
  cases approver <;> cases reported <;> cases approved <;> decide

/-- 未获授权的其他机关批准国防交通工程设施改变用途或报废，不满足第23条第2款要件。 -/
theorem facility_disposal_other_agency_negated (reported approved : FactStatus) :
    facilityDisposalAuthorized .otherAgency reported approved = .negated := by
  cases reported <;> cases approved <;> decide

/-! ## 第39条：国防运输任务费用不低于市场价格支付 -/

/-- 第39条：公民和组织完成国防运输任务所发生的费用，由使用单位按照不低于市场价格的原则支付。
金额以整数分（`Nat`）计量，包含恰好等于市场价格的临界点。 -/
@[legal_model] def transportFeeCompliant (marketPriceCents paidCents : Nat) : Bool :=
  decide (marketPriceCents ≤ paidCents)

@[legal_source] def sourceArt39p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 39, "1"⟩
  quotation := "公民和组织完成国防运输任务所发生的费用，由使用单位按照不低于市场价格的原则支付。具体办法由国务院财政部门、交通主管部门和中央军事委员会后勤保障部规定。"

@[legal_model] def transportFeeBinding : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := sourceArt39p1
     methods := [.literal]
     conclusion := "使用单位支付的国防运输费用须满足 paidCents ≥ marketPriceCents（含等于市场价格）。"
     scopeNote := "仅核验价格下限比较关系；具体市场价格核算口径及三部门具体办法另行核定。"
     assumptions := ["费用与市场价格均以人民币分（整数 Nat）精确计量。"]
     externalFacts := ["任务已完成且经核定的市场价格与实际支付金额。"] },
   transportFeeCompliant⟩

/-- 支付金额符合第39条当且仅当不低于市场价格（`marketPriceCents ≤ paidCents`）。 -/
theorem transport_fee_compliant_iff (marketPriceCents paidCents : Nat) :
    transportFeeCompliant marketPriceCents paidCents = true ↔ marketPriceCents ≤ paidCents := by
  simp [transportFeeCompliant]

/-- 恰好等于市场价格满足第39条“不低于市场价格”下限。 -/
theorem transport_fee_exact_market_compliant (marketPriceCents : Nat) :
    transportFeeCompliant marketPriceCents marketPriceCents = true := by
  simp [transportFeeCompliant]

/-- 市场价格为正时，少付 1 分即不满足第39条支付下限。 -/
theorem transport_fee_below_market_noncompliant (marketPriceCents : Nat) (h : 0 < marketPriceCents) :
    transportFeeCompliant marketPriceCents (marketPriceCents - 1) = false := by
  simp only [transportFeeCompliant, decide_eq_false_iff_not]
  omega

/-! ## 第45条第2款：国防交通控制范围土地占用三部门联合审批 -/

/-- 第45条第2款：占用作为国防交通控制范围的土地，须同时取得县级以上人民政府
国土资源主管部门、城乡规划主管部门和国防交通主管机构三方批准。 -/
@[legal_model] def controlZoneOccupationAuthorized
    (landAuthorityApproved planningAuthorityApproved defenseTransportApproved : FactStatus) :
    FactStatus :=
  FactStatus.all [landAuthorityApproved, planningAuthorityApproved, defenseTransportApproved]

@[legal_source] def sourceArt45p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 45, "2"⟩
  quotation := "未经县级以上人民政府国土资源主管部门、城乡规划主管部门和国防交通主管机构批准，任何组织和个人不得占用作为国防交通控制范围的土地。"

@[legal_model] def controlZoneOccupationBinding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt45p2
     methods := [.literal]
     conclusion := "占用国防交通控制范围土地须同时满足国土资源、城乡规划与国防交通三部门（县级以上）的合取批准。"
     scopeNote := "按条文原口径保留三项独立批准输入；2018年机构改革后国土资源与城乡规划职能整合至自然资源主管部门的实务承继由外部认定，不改变缺项即不成立的合取结构。"
     externalFacts := ["土地是否已依法纳入国防交通控制范围。", "三部门（及其职能承继机关）是否分别作出县级以上批准。"] },
   controlZoneOccupationAuthorized⟩

/-- 第45条第2款批准成立当且仅当三部门批准全部成立。 -/
theorem control_zone_occupation_authorized_iff (land planning defense : FactStatus) :
    controlZoneOccupationAuthorized land planning defense = .established ↔
      land = .established ∧ planning = .established ∧ defense = .established := by
  cases land <;> cases planning <;> cases defense <;> decide

/-- 三部门中任一批准被否定，占用国防交通控制范围土地即不合法（结果为 `.negated`）。 -/
theorem control_zone_any_negated_bars_occupation (land planning defense : FactStatus)
    (h : land = .negated ∨ planning = .negated ∨ defense = .negated) :
    controlZoneOccupationAuthorized land planning defense = .negated := by
  cases land <;> cases planning <;> cases defense <;> simp_all [controlZoneOccupationAuthorized, FactStatus.all, FactStatus.and]

/-! ## 第53条：国防交通储备物资分级调用批准与执行义务 -/

/-- 第53条第2款区分的国防交通储备物资层级：中央储备与地方储备。 -/
@[legal_model, legal_non_action] inductive ReserveTier where
  | central
  | local
  deriving DecidableEq, Repr

/-- 第53条第2款明列的国防交通储备物资调用批准机关类别。 -/
@[legal_model, legal_non_action] inductive ReserveMobilizationApprover where
  | nationalAgency
  | provincialAgency
  | otherAgency
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非本款明列的无权批准机关（如设区的市、县级机构或其他机关），仅用于表示范围外主体"] ReserveMobilizationApprover.otherAgency

/-- 第53条第2款：调用中央储备由国家国防交通主管机构批准；
调用地方储备由省、自治区、直辖市人民政府国防交通主管机构批准。 -/
@[legal_model] def reserveMobilizationAuthorized (tier : ReserveTier)
    (approver : ReserveMobilizationApprover) : Bool :=
  match tier, approver with
  | .central, .nationalAgency => true
  | .local, .provincialAgency => true
  | _, _ => false

@[legal_source] def sourceArt53p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 53, "1"⟩
  quotation := "战时和平时特殊情况下执行交通防护和抢修、抢建任务，或者组织重大军事演习，抢险救灾以及国防交通专业保障队伍训练、演练等需要的，可以调用国防交通储备物资。"

@[legal_source] def sourceArt53p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 53, "2"⟩
  quotation := "调用中央储备的国防交通物资，由国家国防交通主管机构批准；调用地方储备的国防交通物资，由省、自治区、直辖市人民政府国防交通主管机构批准。"

@[legal_source] def sourceArt53p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 53, "3"⟩
  quotation := "国防交通储备物资储存管理单位，应当严格执行储备物资调用指令，不得拒绝或者拖延。"

@[legal_source] def sourceArt53p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 53, "4"⟩
  quotation := "未经批准，任何组织和个人不得动用国防交通储备物资。"

@[legal_model] def reserveMobilizationBinding :
    LegalModel (ReserveTier → ReserveMobilizationApprover → Bool) :=
  ⟨{ source := sourceArt53p2
     methods := [.literal]
     conclusion := "中央储备与地方储备的调用批准权严格对应国家国防交通主管机构与省级人民政府国防交通主管机构。"
     scopeNote := "仅判断批准机关与储备层级的法定对应；是否满足第53条第1款调用情形（开放列举）由外部事实核定。"
     supporting := [
       ⟨sourceArt53p1, .relatedProvision, "规定可以调用储备物资的法定事由范围。"⟩,
       ⟨sourceArt53p4, .relatedProvision, "未经批准不得动用国防交通储备物资。"⟩
     ] },
   reserveMobilizationAuthorized⟩

@[legal_model] def reserveTiers : LegalModel (List ReserveTier) :=
  LegalModel.mk reserveMobilizationBinding.reading [.central, .local]

@[legal_model] def reserveTierMapping : LegalModel.EnumerationMapping reserveTiers :=
  { entries := [
      ("中央储备的国防交通物资", [.central]),
      ("地方储备的国防交通物资", [.local])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reserveMobilizationApprovers : LegalModel (List ReserveMobilizationApprover) :=
  LegalModel.mk reserveMobilizationBinding.reading [.nationalAgency, .provincialAgency]

@[legal_model] def reserveMobilizationApproverMapping :
    LegalModel.EnumerationMapping reserveMobilizationApprovers :=
  { entries := [
      ("国家国防交通主管机构", [.nationalAgency]),
      ("省、自治区、直辖市人民政府国防交通主管机构", [.provincialAgency])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 储存管理单位执行调用指令的行为事实记录，用于如实对照第53条第3款与第55条第4项的主观要件差异。 -/
@[legal_model] structure ReserveOrderConduct where
  refused : Bool := false
  delayed : Bool := false
  intentional : Bool := false
  deriving DecidableEq, Repr

/-- 第53条第3款：储存管理单位不得拒绝或者拖延执行调用指令（条文未限定“拖延”须为故意）。 -/
@[legal_model] def reserveExecutionDutyBreached (c : ReserveOrderConduct) : Bool :=
  c.refused || c.delayed

@[legal_model] def reserveExecutionDutyBinding : LegalModel (ReserveOrderConduct → Bool) :=
  ⟨{ source := sourceArt53p3
     methods := [.literal]
     conclusion := "储存管理单位拒绝或拖延执行调用指令即违反第53条第3款义务，条文对“拖延”未附加“故意”限定。"
     scopeNote := "仅判断是否构成第53条第3款行为规范违反；是否触发第55条第4项行政处罚另按该项构成要件判断。" },
   reserveExecutionDutyBreached⟩

/-- 调用批准权限成立当且仅当储备层级与法定批准机关严格匹配。 -/
theorem reserve_mobilization_tier_matched_iff (tier : ReserveTier)
    (approver : ReserveMobilizationApprover) :
    reserveMobilizationAuthorized tier approver = true ↔
      (tier = .central ∧ approver = .nationalAgency) ∨
      (tier = .local ∧ approver = .provincialAgency) := by
  cases tier <;> cases approver <;> decide

/-- 中央与省级批准权限不得跨级互代，省级以下机构无权批准调用任何层级储备物资。 -/
theorem reserve_mobilization_cross_tier_and_lower_barred :
    reserveMobilizationAuthorized .central .provincialAgency = false ∧
    reserveMobilizationAuthorized .local .nationalAgency = false ∧
    (∀ t, reserveMobilizationAuthorized t .otherAgency = false) := by
  refine ⟨by decide, by decide, ?_⟩
  intro t
  cases t <;> decide

/-! ## 第54条：国防交通储备物资改变用途或报废的实质条件与两步分级审批 -/

/-- 第54条第1款明列的导致储备物资丧失储备价值的三类法定事由。 -/
@[legal_model, legal_non_action] inductive ReserveDisposalCause where
  | techUpgrade
  | generationalRenewal
  | performanceBelowStandard
  deriving DecidableEq, Repr

/-- 第54条第1款：须同时具备法定三类事由之一且“丧失储备价值”，方可改变用途或作报废处理。 -/
@[legal_model] def reserveDisposalSubstantiveMet
    (cause : Option ReserveDisposalCause) (lostReserveValue : FactStatus) : FactStatus :=
  let hasCause := match cause with
    | some _ => FactStatus.established
    | none => FactStatus.negated
  FactStatus.and hasCause lostReserveValue

@[legal_source] def sourceArt54p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 54, "1"⟩
  quotation := "国防交通储备物资因产品技术升级、更新换代或者主要技术性能低于使用维护要求，丧失储备价值的，可以改变用途或者作报废处理。"

@[legal_source] def sourceArt54p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 54, "2"⟩
  quotation := "中央储备的国防交通物资需要改变用途或者作报废处理的，由国家国防交通主管机构组织技术鉴定并审核后，报国务院财政部门审批。"

@[legal_source] def sourceArt54p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 54, "3"⟩
  quotation := "地方储备的国防交通物资需要改变用途或者作报废处理的，由省、自治区、直辖市人民政府国防交通主管机构组织技术鉴定并审核后，报本级人民政府财政部门审批。"

@[legal_source] def sourceArt54p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 54, "4"⟩
  quotation := "中央和地方储备的国防交通物资改变用途或者报废获得的收益，应当上缴本级国库，纳入财政预算管理。"

@[legal_model] def reserveDisposalSubstantiveBinding :
    LegalModel (Option ReserveDisposalCause → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt54p1
     methods := [.literal]
     conclusion := "具备三类法定原因之一且确已丧失储备价值，两项合取才满足储备物资改变用途或报废的实质前提。"
     scopeNote := "仅有技术升级或更新换代但未丧失储备价值时，不满足本款实质前提。"
     externalFacts := ["物资是否属于三类原因之一，以及技术上是否已丧失储备价值。"] },
   reserveDisposalSubstantiveMet⟩

@[legal_model] def reserveDisposalCauses : LegalModel (List ReserveDisposalCause) :=
  LegalModel.mk reserveDisposalSubstantiveBinding.reading
    [.techUpgrade, .generationalRenewal, .performanceBelowStandard]

@[legal_model] def reserveDisposalCauseMapping :
    LegalModel.EnumerationMapping reserveDisposalCauses :=
  { entries := [
      ("产品技术升级", [.techUpgrade]),
      ("更新换代", [.generationalRenewal]),
      ("主要技术性能低于使用维护要求", [.performanceBelowStandard])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第54条第2、3款：储备物资改变用途或报废须经同级国防交通主管机构（中央为国家机构，
地方为省级机构）组织技术鉴定并审核，再报同级财政部门（国务院财政部门或省级财政部门）审批。 -/
@[legal_model] def reserveDisposalApproved (reserveTier agencyTier financeTier : ReserveTier)
    (techAppraised agencyReviewed financeApproved : FactStatus) : FactStatus :=
  let tierMatched := FactStatus.ofBool (agencyTier == reserveTier && financeTier == reserveTier)
  FactStatus.all [tierMatched, techAppraised, agencyReviewed, financeApproved]

@[legal_model] def reserveDisposalProcedureBinding :
    LegalModel (ReserveTier → ReserveTier → ReserveTier → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt54p2
     methods := [.literal, .systematic]
     conclusion := "储备物资改变用途或报废须经同层级国防交通主管机构技术鉴定与审核，并报同层级财政部门审批，与第53条单部门批准调用不同。"
     scopeNote := "地方储备所指“本级”结合第54条第3款主语限定为省、自治区、直辖市本级；处置收益须依第54条第4款上缴本级国库。"
     supporting := [
       ⟨sourceArt54p3, .relatedProvision, "规定地方储备由省级国防交通主管机构鉴定审核后报本级财政部门审批。"⟩,
       ⟨sourceArt54p4, .relatedProvision, "规定中央和地方储备处置收益上缴本级国库、纳入财政预算管理。"⟩
     ]
     externalFacts := ["技术鉴定、主管机构审核与财政部门审批是否实际完成。"] },
   reserveDisposalApproved⟩

/-- 第54条第1款实质前提成立当且仅当存在法定事由且已核定丧失储备价值。 -/
theorem reserve_disposal_substantive_iff (cause : Option ReserveDisposalCause)
    (lostReserveValue : FactStatus) :
    reserveDisposalSubstantiveMet cause lostReserveValue = .established ↔
      cause.isSome = true ∧ lostReserveValue = .established := by
  cases cause <;> cases lostReserveValue <;> simp [reserveDisposalSubstantiveMet, FactStatus.and]

/-- 第54条第2、3款程序审批成立当且仅当鉴定审核机构与财政审批部门均与储备层级匹配，且三步均已成立。 -/
theorem reserve_disposal_approved_iff (reserveTier agencyTier financeTier : ReserveTier)
    (appraised reviewed financeApproved : FactStatus) :
    reserveDisposalApproved reserveTier agencyTier financeTier appraised reviewed financeApproved = .established ↔
      agencyTier = reserveTier ∧ financeTier = reserveTier ∧
      appraised = .established ∧ reviewed = .established ∧ financeApproved = .established := by
  cases reserveTier <;> cases agencyTier <;> cases financeTier <;>
    cases appraised <;> cases reviewed <;> cases financeApproved <;> decide

/-- 财政审批层级与储备层级不匹配时，储备物资处置审批不成立（`.negated`）。 -/
theorem reserve_disposal_cross_tier_finance_rejected (reserveTier agencyTier financeTier : ReserveTier)
    (h : financeTier ≠ reserveTier) (appraised reviewed financeApproved : FactStatus) :
    reserveDisposalApproved reserveTier agencyTier financeTier appraised reviewed financeApproved = .negated := by
  cases reserveTier <;> cases agencyTier <;> cases financeTier <;>
    first | exact absurd rfl h | (cases appraised <;> cases reviewed <;> cases financeApproved <;> decide)

/-! ## 第55条：七类行政违法行为、双执法主体与 1—5 倍违法所得罚款边界 -/

/-- 第55条第1款明列的七类行政违法行为。 -/
@[legal_model, legal_action] inductive ViolationKind where
  | unauthorizedFacilityDisposal
  | refuseOrDelayDefenseTransport
  | refuseOrDelayKeyTargetRepair
  | refuseOrDelayReserveMobilization
  | unauthorizedReserveDisposal
  | unauthorizedReserveUse
  | improperReserveCustodyCausingLoss
  deriving DecidableEq, Repr

/-- 第55条第1款明列的执法主体类别（须同时满足“县级以上人民政府”层级）。 -/
@[legal_model, legal_non_action] inductive EnforcementAgency where
  | transportDepartment
  | defenseTransportAgency
  | otherAuthority
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非本条明列的执法主体，仅用于表示无权机关"] EnforcementAgency.otherAuthority

/-- 第55条第1款罚款幅度结构（单位：人民币分 `Nat`）。 -/
@[legal_model] structure FineBand where
  minCents : Nat
  maxCents : Nat
  deriving DecidableEq, Repr

/-- 第55条综合法律责任结果：责令限期改正、对直接责任人员依法给予处分、
有违法所得时没收并处 1—5 倍罚款、造成财产损失时依法承担赔偿责任。 -/
@[legal_model] structure Art55Sanction where
  orderRectification : Bool
  disciplinarySanctionOnResponsible : Bool
  confiscateIllegalGain : Bool
  fineBand : Option FineBand
  civilCompensation : Bool
  deriving DecidableEq, Repr

/-- 第55条第1款执法主体权限判断：县级以上人民政府交通主管部门或者国防交通主管机构。 -/
@[legal_model] def art55EnforcementCompetent (agency : EnforcementAgency)
    (countyOrAbove : Bool) : Bool :=
  match agency with
  | .transportDepartment | .defenseTransportAgency => countyOrAbove
  | .otherAuthority => false

/-- 第55条第4项主观要件判定：仅“拒绝”或“故意拖延”执行调用命令落入第55条第4项处罚范围。 -/
@[legal_model] def reserveOrderSanctionableArt55 (c : ReserveOrderConduct) : Bool :=
  c.refused || (c.delayed && c.intentional)

/-- 按第55条计算法律责任后果。当 `illegalGainCents = 0`（无违法所得）时，
如实返回 `confiscateIllegalGain = false` 与 `fineBand = none`，不擅自增设定额罚款。 -/
@[legal_model] def art55Sanction (_violation : ViolationKind)
    (illegalGainCents : Nat) (propertyDamaged : Bool) : Art55Sanction :=
  if illegalGainCents == 0 then
    { orderRectification := true
      disciplinarySanctionOnResponsible := true
      confiscateIllegalGain := false
      fineBand := none
      civilCompensation := propertyDamaged }
  else
    { orderRectification := true
      disciplinarySanctionOnResponsible := true
      confiscateIllegalGain := true
      fineBand := some ⟨illegalGainCents, 5 * illegalGainCents⟩
      civilCompensation := propertyDamaged }

/-- 判定拟处罚款金额（人民币分 `Nat`）是否落入第55条第1款法定幅度内。
无违法所得（`illegalGainCents = 0`）时不存在本条罚款依据，恒为 `false`。 -/
@[legal_model] def fineWithinArt55Band (illegalGainCents fineCents : Nat) : Bool :=
  if illegalGainCents == 0 then false
  else decide (illegalGainCents ≤ fineCents ∧ fineCents ≤ 5 * illegalGainCents)

@[legal_source] def sourceArt55p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 55, "1"⟩
  quotation := "违反本法规定，有下列行为之一的，由县级以上人民政府交通主管部门或者国防交通主管机构责令限期改正，对负有直接责任的主管人员和其他直接责任人员依法给予处分；有违法所得的，予以没收，并处违法所得一倍以上五倍以下罚款：\n（一）擅自改变国防交通工程设施用途或者作报废处理的；\n（二）拒绝或者故意拖延执行国防运输任务的；\n（三）拒绝或者故意拖延执行重点交通目标抢修、抢建任务的；\n（四）拒绝或者故意拖延执行国防交通储备物资调用命令的；\n（五）擅自改变国防交通储备物资用途或者作报废处理的；\n（六）擅自动用国防交通储备物资的；\n（七）未按照规定保管、维护国防交通储备物资，造成损坏、丢失的。"

@[legal_source] def sourceArt55p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 55, "2"⟩
  quotation := "上述违法行为造成财产损失的，依法承担赔偿责任。"

@[legal_model] def art55EnforcementBinding : LegalModel (EnforcementAgency → Bool → Bool) :=
  ⟨{ source := sourceArt55p1
     methods := [.literal]
     conclusion := "县级以上人民政府交通主管部门或国防交通主管机构均享有第55条执法权，二者为析取关系。"
     scopeNote := "乡镇级或非本条明列机关不具备本条执法主体资格；两部门之间具体管辖分工由实务与行政处罚法衔接确定。" },
   art55EnforcementCompetent⟩

@[legal_model] def art55SanctionBinding : LegalModel (ViolationKind → Nat → Bool → Art55Sanction) :=
  ⟨{ source := sourceArt55p1
     methods := [.literal, .systematic]
     conclusion := "七类违法行为均触发责令限期改正与对直接责任人员依法给予处分；仅在存在正违法所得时触发没收与一倍至五倍罚款；造成财产损失时并处民事赔偿责任。"
     scopeNote := "处分字段仅表示法定处分要求，具体人员是否适用须另行核定。条文未对无违法所得情形规定替代性定额罚款，亦未将违反第45条第2款擅自占用国防交通控制范围土地列入七项清单；第57条治安管理处罚与刑事责任另行核定。"
     supporting := [
       ⟨sourceArt55p2, .relatedProvision, "规定造成财产损失时依法承担赔偿责任。"⟩,
       ⟨sourceArt45p2, .relatedProvision, "对照可见擅自占用国防交通控制范围土地未列入第55条七项违法行为。"⟩
     ]
     assumptions := ["违法所得与罚款金额统一以整数人民币分（Nat）计量。"] },
   art55Sanction⟩

@[legal_model] def art55FineBandBinding : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := sourceArt55p1
     methods := [.literal]
     conclusion := "有违法所得（>0）时，合法罚款幅度为闭区间 [违法所得, 5 × 违法所得]；违法所得为 0 时本条无罚款依据。"
     scopeNote := "闭区间包含恰好一倍与恰好五倍两个端点。"
     assumptions := ["金额以人民币分（Nat）精确表达。"] },
   fineWithinArt55Band⟩

@[legal_model] def art55ReserveOrderBinding : LegalModel (ReserveOrderConduct → Bool) :=
  ⟨{ source := sourceArt55p1
     methods := [.literal, .systematic]
     conclusion := "第55条第4项仅对“拒绝”或“故意拖延”执行储备物资调用命令科处行政责任，与第53条第3款“不得拒绝或者拖延”存在主观要件不对称。"
     scopeNote := "不凭体系推断将非故意拖延扩充入第55条第4项行政处罚范围，留待法学复核。"
     supporting := [⟨sourceArt53p3, .relatedProvision, "第53条第3款规定不得拒绝或者拖延，未限定故意。"⟩] },
   reserveOrderSanctionableArt55⟩

@[legal_model] def art55Violations : LegalModel (List ViolationKind) :=
  LegalModel.mk art55SanctionBinding.reading
    [.unauthorizedFacilityDisposal, .refuseOrDelayDefenseTransport, .refuseOrDelayKeyTargetRepair,
     .refuseOrDelayReserveMobilization, .unauthorizedReserveDisposal, .unauthorizedReserveUse,
     .improperReserveCustodyCausingLoss]

@[legal_model] def art55ViolationMapping : LegalModel.EnumerationMapping art55Violations :=
  { entries := [
      ("擅自改变国防交通工程设施用途或者作报废处理的", [.unauthorizedFacilityDisposal]),
      ("拒绝或者故意拖延执行国防运输任务的", [.refuseOrDelayDefenseTransport]),
      ("拒绝或者故意拖延执行重点交通目标抢修、抢建任务的", [.refuseOrDelayKeyTargetRepair]),
      ("拒绝或者故意拖延执行国防交通储备物资调用命令的", [.refuseOrDelayReserveMobilization]),
      ("擅自改变国防交通储备物资用途或者作报废处理的", [.unauthorizedReserveDisposal]),
      ("擅自动用国防交通储备物资的", [.unauthorizedReserveUse]),
      ("未按照规定保管、维护国防交通储备物资，造成损坏、丢失的", [.improperReserveCustodyCausingLoss])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art55EnforcementAgencies : LegalModel (List EnforcementAgency) :=
  LegalModel.mk art55EnforcementBinding.reading [.transportDepartment, .defenseTransportAgency]

@[legal_model] def art55EnforcementAgencyMapping :
    LegalModel.EnumerationMapping art55EnforcementAgencies :=
  { entries := [
      ("交通主管部门", [.transportDepartment]),
      ("国防交通主管机构", [.defenseTransportAgency])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 共享动作概念的本条解释适配：将七类违法行为映射为抽象动作成分，不扩大法定违法范围。 -/
@[legal_model] def violationActionConcepts :
    LegalModel (ViolationKind → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  LegalModel.mk art55SanctionBinding.reading
    (fun
      | .unauthorizedFacilityDisposal => [.change]
      | .refuseOrDelayDefenseTransport => [.execute]
      | .refuseOrDelayKeyTargetRepair => [.execute]
      | .refuseOrDelayReserveMobilization => [.execute]
      | .unauthorizedReserveDisposal => [.change]
      | .unauthorizedReserveUse => [.takeMeasure]
      | .improperReserveCustodyCausingLoss => [.manage])

/-- 第55条执法主体资格成立当且仅当为交通主管部门或国防交通主管机构且属于县级以上。 -/
theorem art55_authority_competent_iff (agency : EnforcementAgency) (countyOrAbove : Bool) :
    art55EnforcementCompetent agency countyOrAbove = true ↔
      (agency = .transportDepartment ∨ agency = .defenseTransportAgency) ∧ countyOrAbove = true := by
  cases agency <;> cases countyOrAbove <;> decide

/-- 有违法所得时，罚款合规当且仅当落入闭区间 `[illegalGainCents, 5 * illegalGainCents]`。 -/
theorem art55_fine_band_positive_gain_iff (gain fine : Nat) (h : 0 < gain) :
    fineWithinArt55Band gain fine = true ↔ gain ≤ fine ∧ fine ≤ 5 * gain := by
  have hne : (gain == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  simp [fineWithinArt55Band, hne]

/-- 临界值定理：任意正违法所得在 1 倍与 5 倍两端点均合规，低于 1 倍（减 1 分）或高于 5 倍（加 1 分）均不合规。 -/
theorem art55_positive_gain_boundary_cliff (gain : Nat) (h : 0 < gain) :
    fineWithinArt55Band gain (gain - 1) = false ∧
    fineWithinArt55Band gain gain = true ∧
    fineWithinArt55Band gain (5 * gain) = true ∧
    fineWithinArt55Band gain (5 * gain + 1) = false := by
  have hne : (gain == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  simp only [fineWithinArt55Band, hne, Bool.false_eq_true, ↓reduceIte,
    decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- 反隐藏规范空白定理：当违法所得为 0 时，第55条不触发没收与任何罚款幅度（无替代性定额罚款）。 -/
theorem art55_zero_illegal_gain_no_fine (v : ViolationKind) (damaged : Bool) (fine : Nat) :
    (art55Sanction v 0 damaged).confiscateIllegalGain = false ∧
    (art55Sanction v 0 damaged).fineBand = none ∧
    fineWithinArt55Band 0 fine = false := by
  simp [art55Sanction, fineWithinArt55Band]

/-- 第55条第2款：民事赔偿责任当且仅当违法行为造成财产损失时触发。 -/
theorem art55_property_damage_compensation_iff (v : ViolationKind) (gain : Nat) (damaged : Bool) :
    (art55Sanction v gain damaged).civilCompensation = damaged := by
  by_cases h : gain = 0
  · subst h; simp [art55Sanction]
  · have hne : (gain == 0) = false := by simp [h]
    simp [art55Sanction, hne]

/-- 反隐藏规范张力定理（第53条第3款 vs 第55条第4项）：储存管理单位非故意拖延执行储备物资调用指令时，
违反第53条第3款义务，但不满足第55条第4项“拒绝或者故意拖延”的行政处罚要件。 -/
theorem reserve_negligent_delay_duty_sanction_gap (c : ReserveOrderConduct)
    (hNoRefuse : c.refused = false) (hDelay : c.delayed = true) (hNotIntentional : c.intentional = false) :
    reserveExecutionDutyBreached c = true ∧ reserveOrderSanctionableArt55 c = false := by
  simp [reserveExecutionDutyBreached, reserveOrderSanctionableArt55, hNoRefuse, hDelay, hNotIntentional]

/-! ## 第58条第2款：国防运输适用范围与军队自身资源运输排除 -/

/-- 第58条第2款区分的运输活动法律适用体制。 -/
@[legal_model, legal_non_action] inductive TransportRegime where
  | defenseTransportLaw
  | cmcRegulations
  | outsideLaw
  | undetermined
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第58条第2款首句至少一项要件已否定"] TransportRegime.outsideLaw
attribute [legal_auxiliary "尚缺决定适用体制的事实"] TransportRegime.undetermined

/-- 第58条第2款：核定政府或军队组织运输、国防目的、运用军民交通运输资源及运送人员、
装备或物资。首句要件已知否定优先，否则有未核定项即未决。全部成立后另核军队仅用自身资源运输。 -/
@[legal_model] def defenseTransportRegime
    (governmentOrMilitary forDefensePurpose usesTransportResources carriesListedObjects
      militaryOwnResourcesOnly : FactStatus) : TransportRegime :=
  match FactStatus.all [governmentOrMilitary, forDefensePurpose, usesTransportResources, carriesListedObjects] with
  | .negated => .outsideLaw
  | .undetermined => .undetermined
  | .established =>
    match militaryOwnResourcesOnly with
    | .established => .cmcRegulations
    | .negated => .defenseTransportLaw
    | .undetermined => .undetermined

@[legal_source] def sourceArt58p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 58, "2"⟩
  quotation := "本法所称国防运输，是指政府和军队为国防目的运用军民交通运输资源，运送人员、装备、物资的活动。军队运用自身资源进行的运输活动，按照中央军事委员会有关规定执行。"

@[legal_model] def defenseTransportRegimeBinding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TransportRegime) :=
  ⟨{ source := sourceArt58p2
     methods := [.literal]
     conclusion := "政府或军队为国防目的运用军民交通运输资源运送人员、装备或物资，适用本法国防运输规则；军队仅运用自身资源进行的运输按中央军委有关规定执行。"
     scopeNote := "主体按活动归属核定，不以实际承运人身份代替。首句四要件任一已否定则不属该定义，否则要件或军队自运例外未核定时保留未决。" },
   defenseTransportRegime⟩

@[legal_model] def transportRegimes : LegalModel (List TransportRegime) :=
  LegalModel.mk defenseTransportRegimeBinding.reading [.defenseTransportLaw, .cmcRegulations]

@[legal_model] def transportRegimeMapping : LegalModel.EnumerationMapping transportRegimes :=
  { entries := [
      ("本法所称国防运输", [.defenseTransportLaw]),
      ("按照中央军事委员会有关规定执行", [.cmcRegulations])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 首句四要件全部成立且已排除军队仅用自身资源运输，才适用本法国防运输规则。 -/
theorem defense_transport_regime_law_iff (actor purpose resources objects own : FactStatus) :
    defenseTransportRegime actor purpose resources objects own = .defenseTransportLaw ↔
      actor = .established ∧ purpose = .established ∧ resources = .established ∧
      objects = .established ∧ own = .negated := by
  cases actor <;> cases purpose <;> cases resources <;> cases objects <;> cases own <;> decide

/-- 首句四要件成立且军队仅用自身资源运输时转致中央军委有关规定。 -/
theorem defense_transport_regime_cmc_carveout (actor purpose resources objects own : FactStatus) :
    defenseTransportRegime actor purpose resources objects own = .cmcRegulations ↔
      actor = .established ∧ purpose = .established ∧ resources = .established ∧
      objects = .established ∧ own = .established := by
  cases actor <;> cases purpose <;> cases resources <;> cases objects <;> cases own <;> decide

/-- 首句任一要件已否定即可排除该定义，即使其他事实未核定。 -/
theorem defense_transport_regime_outside_iff (actor purpose resources objects own : FactStatus) :
    defenseTransportRegime actor purpose resources objects own = .outsideLaw ↔
      actor = .negated ∨ purpose = .negated ∨ resources = .negated ∨ objects = .negated := by
  cases actor <;> cases purpose <;> cases resources <;> cases objects <;> cases own <;> decide

/-- 首句无已否定要件且至少一项事实未核定时，适用体制未决。 -/
theorem defense_transport_regime_undetermined_iff (actor purpose resources objects own : FactStatus) :
    defenseTransportRegime actor purpose resources objects own = .undetermined ↔
      actor ≠ .negated ∧ purpose ≠ .negated ∧ resources ≠ .negated ∧ objects ≠ .negated ∧
      (actor = .undetermined ∨ purpose = .undetermined ∨ resources = .undetermined ∨
       objects = .undetermined ∨ own = .undetermined) := by
  cases actor <;> cases purpose <;> cases resources <;> cases objects <;> cases own <;> decide

/-! ## 第59条：密切相关信息设施、设备与专业保障队伍适用及信息动员特别规定优先 -/

/-- 第59条区分的信息设施、设备与专业保障队伍法律适用体制。 -/
@[legal_model, legal_non_action] inductive InfoFacilityRegime where
  | defenseTransportLaw
  | infoMobilizationSpecialRule
  | outsideLaw
  deriving DecidableEq, Repr

attribute [legal_auxiliary "与国防交通无密切关联的信息设施、设备或队伍，不适用本条"] InfoFacilityRegime.outsideLaw

/-- 第59条：与国防交通密切相关的信息设施、设备和专业保障队伍的建设、管理、使用活动适用本法；
但国家对信息动员另有规定的，从其规定（特别规定优先）。 -/
@[legal_model] def infoFacilityRegime (closelyRelatedToDefenseTransport hasInfoMobilizationSpecialRule : Bool) :
    InfoFacilityRegime :=
  if !closelyRelatedToDefenseTransport then .outsideLaw
  else if hasInfoMobilizationSpecialRule then .infoMobilizationSpecialRule
  else .defenseTransportLaw

@[legal_source] def sourceArt59p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 59, "1"⟩
  quotation := "与国防交通密切相关的信息设施、设备和专业保障队伍的建设、管理、使用活动，适用本法。"

@[legal_source] def sourceArt59p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_061", "2016-09-03", 59, "2"⟩
  quotation := "国家对信息动员另有规定的，从其规定。"

@[legal_model] def infoFacilityRegimeBinding :
    LegalModel (Bool → Bool → InfoFacilityRegime) :=
  ⟨{ source := sourceArt59p1
     methods := [.literal, .systematic]
     conclusion := "与国防交通密切相关的信息设施、设备和专业保障队伍适用本法，但国家对信息动员另有规定时优先适用特别规定。"
     scopeNote := "是否构成“密切相关”及国家是否已出台针对性信息动员特别规定由外部事实与规范检索核定。"
     supporting := [⟨sourceArt59p2, .relatedProvision, "确立国家信息动员特别规定优先条款。"⟩] },
   infoFacilityRegime⟩

@[legal_model] def infoFacilityRegimes : LegalModel (List InfoFacilityRegime) :=
  LegalModel.mk infoFacilityRegimeBinding.reading [.defenseTransportLaw, .infoMobilizationSpecialRule]

@[legal_model] def infoFacilityRegimeMapping : LegalModel.EnumerationMapping infoFacilityRegimes :=
  { entries := [
      ("适用本法", [.defenseTransportLaw]),
      ("从其规定", [.infoMobilizationSpecialRule])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 仅当密切相关且无国家信息动员特别规定时，直接适用本法。 -/
theorem info_facility_law_applies_iff (closelyRelated hasSpecialRule : Bool) :
    infoFacilityRegime closelyRelated hasSpecialRule = .defenseTransportLaw ↔
      closelyRelated = true ∧ hasSpecialRule = false := by
  cases closelyRelated <;> cases hasSpecialRule <;> decide

/-- 存在国家信息动员特别规定时，优先从其规定。 -/
theorem info_facility_special_rule_prevails :
    infoFacilityRegime true true = .infoMobilizationSpecialRule := by
  decide

/-! ## 模型回归样例（匿名 example） -/

-- 第23条第2款：未知上报状态保持 undetermined，不降级为通过或否定。
example : facilityDisposalAuthorized .nationalAgency .undetermined .established = .undetermined := by
  decide

-- 第39条：市场价 100.00 元（10000 分），支付 10000 分合规，支付 9999 分不合规。
example : transportFeeCompliant 10000 10000 = true ∧
    transportFeeCompliant 10000 9999 = false := by decide

-- 第45条第2款：两部门已批但城乡规划部门未定，结果为 undetermined；任一否定为 negated。
example : controlZoneOccupationAuthorized .established .undetermined .established = .undetermined ∧
    controlZoneOccupationAuthorized .established .negated .established = .negated := by decide

-- 第53条与第55条第4项张力：非故意拖延违反第53条第3款，但不触发第55条第4项。
example : let c : ReserveOrderConduct := { delayed := true, intentional := false }
    reserveExecutionDutyBreached c = true ∧ reserveOrderSanctionableArt55 c = false := by decide

-- 第54条：仅有技术升级但未丧失储备价值，实质前提不成立；中央储备由省级财政审批不成立。
example : reserveDisposalSubstantiveMet (some .techUpgrade) .negated = .negated ∧
    reserveDisposalApproved .central .central .local .established .established .established = .negated := by
  decide

-- 第55条：违法所得 1 分时，罚款 1 分与 5 分合规，0 分与 6 分不合规；违法所得 0 分时无罚款幅度。
example : fineWithinArt55Band 1 0 = false ∧ fineWithinArt55Band 1 1 = true ∧
    fineWithinArt55Band 1 5 = true ∧ fineWithinArt55Band 1 6 = false ∧
    (art55Sanction .refuseOrDelayDefenseTransport 0 false).fineBand = none := by decide

-- 第58条第2款：同为国防目的运送捐赠物资，民间组织自行运送与政府组织运输的区别。
example :
    defenseTransportRegime .negated .established .established .established .negated = .outsideLaw ∧
    defenseTransportRegime .established .established .established .established .negated =
      .defenseTransportLaw := by decide

-- 主体、对象或军队自运例外未核定时保留未决。对象已否定时，即使主体未知也可排除。
example :
    defenseTransportRegime .undetermined .established .established .established .negated = .undetermined ∧
    defenseTransportRegime .established .established .established .undetermined .negated = .undetermined ∧
    defenseTransportRegime .established .established .established .established .undetermined = .undetermined ∧
    defenseTransportRegime .undetermined .established .established .negated .negated = .outsideLaw := by decide

/-! ## NormVerify 逐条原文—规则机器对照投影（第23、39、45、53、54、55、58、59条） -/

/-- 第23条第1款国防交通工程设施维护管理与保持国防功能义务。 -/
@[legal_model, legal_non_action] inductive Art23p1MaintainDuty where
  | maintainAndKeepDefenseFunction
  deriving DecidableEq, Repr

@[legal_model] def art23p1Scope : LegalModel (List Art23p1MaintainDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 23) "1"
    "国防交通工程设施管理单位负责国防交通工程设施的维护和管理，保持其国防功能。").literalModel
    "国防交通工程设施管理单位负责国防交通工程设施的维护管理并保持国防功能。"
    "对应第23条第1款。"
    [.maintainAndKeepDefenseFunction]

@[legal_model] def art23p1Mapping : LegalModel.EnumerationMapping art23p1Scope :=
  art23p1Scope.mapSingle "国防交通工程设施管理单位负责国防交通工程设施的维护和管理，保持其国防功能"

@[norm_projection] def art23p1Projection : LegalModel.EnumerationProjection art23p1Scope :=
  art23p1Mapping.statement .duty "国防交通工程设施管理单位"
    (decode := art23p1Mapping.decodeWrapped "国防交通工程设施管理单位")

/-- 第23条第2款改变用途或作报废处理逐级上报批准程序。 -/
@[legal_model, legal_non_action] inductive Art23p2DisposalProc where
  | reportLevelByLevelForApproval
  deriving DecidableEq, Repr

@[legal_model] def art23p2Scope : LegalModel (List Art23p2DisposalProc) :=
  ⟨facilityDisposalBinding.reading, [.reportLevelByLevelForApproval]⟩

@[legal_model] def art23p2Mapping : LegalModel.EnumerationMapping art23p2Scope :=
  art23p2Scope.mapSingle
    "国防交通工程设施需要改变用途或者作报废处理的，由国防交通工程设施管理单位逐级上报国家国防交通主管机构或者其授权的国防交通主管机构批准"

@[norm_projection] def art23p2Projection : LegalModel.EnumerationProjection art23p2Scope :=
  art23p2Mapping.statement .procedure "国防交通工程设施管理单位"
    (decode := art23p2Mapping.decodeWrapped
      "国防交通工程设施需要改变用途或者作报废处理的，由国防交通工程设施管理单位")
    (prerequisites := ["国防交通工程设施需要改变用途或者作报废处理"])

/-- 第23条第3款县级以上人民政府加强维护管理监督检查义务。 -/
@[legal_model, legal_non_action] inductive Art23p3SuperviseDuty where
  | superviseFacilityMaintenance
  deriving DecidableEq, Repr

@[legal_model] def art23p3Scope : LegalModel (List Art23p3SuperviseDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 23) "3"
    "县级以上人民政府应当加强对国防交通工程设施维护管理工作的监督检查。").literalModel
    "县级以上人民政府应当加强对国防交通工程设施维护管理工作的监督检查。"
    "对应第23条第3款。"
    [.superviseFacilityMaintenance]

@[legal_model] def art23p3Mapping : LegalModel.EnumerationMapping art23p3Scope :=
  art23p3Scope.mapSingle "县级以上人民政府应当加强对国防交通工程设施维护管理工作的监督检查"

@[norm_projection] def art23p3Projection : LegalModel.EnumerationProjection art23p3Scope :=
  art23p3Mapping.statement .duty "县级以上人民政府"
    (decode := art23p3Mapping.decodeWrapped "县级以上人民政府应当")

/-- 第39条前句：使用单位按不低于市场价格支付国防运输任务费用义务。 -/
@[legal_model, legal_non_action] inductive Art39PayDuty where
  | payNotBelowMarketPrice
  deriving DecidableEq, Repr

@[legal_model] def art39PayScope : LegalModel (List Art39PayDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 39) "1"
    "公民和组织完成国防运输任务所发生的费用，由使用单位按照不低于市场价格的原则支付。").literalModel
    "公民和组织完成国防运输任务所发生的费用由使用单位按照不低于市场价格原则支付。"
    "对应第39条第1句。"
    [.payNotBelowMarketPrice]

@[legal_model] def art39PayMapping : LegalModel.EnumerationMapping art39PayScope :=
  art39PayScope.mapSingle "公民和组织完成国防运输任务所发生的费用，由使用单位按照不低于市场价格的原则支付"

@[norm_projection] def art39PayProjection : LegalModel.EnumerationProjection art39PayScope :=
  art39PayMapping.statement .duty "使用单位"
    (decode := art39PayMapping.decodeExact
      "按照不低于市场价格的原则支付公民和组织完成国防运输任务所发生的费用"
      "公民和组织完成国防运输任务所发生的费用，由使用单位按照不低于市场价格的原则支付")
    (prerequisites := ["公民和组织完成国防运输任务"])
    (quantityConstraint := some "不低于市场价格")

/-- 第39条后句：三部门规定具体办法权限。 -/
@[legal_model, legal_non_action] inductive Art39RulesPower where
  | formulatePaymentRules
  deriving DecidableEq, Repr

@[legal_model] def art39RulesScope : LegalModel (List Art39RulesPower) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 39) "1"
    "具体办法由国务院财政部门、交通主管部门和中央军事委员会后勤保障部规定。").literalModel
    "国防运输费用支付具体办法由三部门规定。"
    "对应第39条第2句。"
    [.formulatePaymentRules]

@[legal_model] def art39RulesMapping : LegalModel.EnumerationMapping art39RulesScope :=
  art39RulesScope.mapSingle "具体办法由国务院财政部门、交通主管部门和中央军事委员会后勤保障部规定"

@[norm_projection] def art39RulesProjection : LegalModel.EnumerationProjection art39RulesScope :=
  art39RulesMapping.statement .authority "国务院财政部门、交通主管部门和中央军事委员会后勤保障部"
    (decode := art39RulesMapping.decodeExact
      "规定具体办法"
      "具体办法由国务院财政部门、交通主管部门和中央军事委员会后勤保障部规定")

/-- 第45条第1款确定国防交通控制范围并纳入规划义务。 -/
@[legal_model, legal_non_action] inductive Art45p1ControlZoneDuty where
  | designateControlZoneInPlans
  deriving DecidableEq, Repr

@[legal_model] def art45p1Scope : LegalModel (List Art45p1ControlZoneDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 45) "1"
    "县级以上人民政府国防交通主管机构会同本级人民政府国土资源、城乡规划等主管部门确定预定抢建重要国防交通工程设施的土地，作为国防交通控制范围，纳入土地利用总体规划和城乡规划。").literalModel
    "县级以上国防交通主管机构会同国土资源、城乡规划等主管部门确定国防交通控制范围并纳入规划。"
    "对应第45条第1款。"
    [.designateControlZoneInPlans]

@[legal_model] def art45p1Mapping : LegalModel.EnumerationMapping art45p1Scope :=
  art45p1Scope.mapSingle
    "县级以上人民政府国防交通主管机构会同本级人民政府国土资源、城乡规划等主管部门确定预定抢建重要国防交通工程设施的土地，作为国防交通控制范围，纳入土地利用总体规划和城乡规划"

@[norm_projection] def art45p1Projection : LegalModel.EnumerationProjection art45p1Scope :=
  art45p1Mapping.statement .duty "县级以上人民政府国防交通主管机构"
    (decode := art45p1Mapping.decodeWrapped "县级以上人民政府国防交通主管机构")

/-- 第45条第2款未经三部门批准不得占用国防交通控制范围土地禁令。 -/
@[legal_model, legal_non_action] inductive Art45p2NoOccupyBar where
  | noUnauthorizedControlZoneOccupation
  deriving DecidableEq, Repr

@[legal_model] def art45p2Scope : LegalModel (List Art45p2NoOccupyBar) :=
  ⟨controlZoneOccupationBinding.reading, [.noUnauthorizedControlZoneOccupation]⟩

@[legal_model] def art45p2Mapping : LegalModel.EnumerationMapping art45p2Scope :=
  art45p2Scope.mapSingle
    "未经县级以上人民政府国土资源主管部门、城乡规划主管部门和国防交通主管机构批准，任何组织和个人不得占用作为国防交通控制范围的土地"

@[norm_projection] def art45p2Projection : LegalModel.EnumerationProjection art45p2Scope :=
  art45p2Mapping.statement .prohibition "任何组织和个人"
    (decode := art45p2Mapping.decodeWrapped
      "未经县级以上人民政府国土资源主管部门、城乡规划主管部门和国防交通主管机构批准，任何组织和个人不得")
    (prerequisites := ["未经县级以上人民政府国土资源主管部门、城乡规划主管部门和国防交通主管机构批准"])

/-- 第53条第1款法定情形下调用国防交通储备物资许可。 -/
@[legal_model, legal_non_action] inductive Art53p1CallPerm where
  | mobilizeReserveMaterials
  deriving DecidableEq, Repr

@[legal_model] def art53p1Scope : LegalModel (List Art53p1CallPerm) :=
  sourceArt53p1.literalModel
    "战时和平时特殊情况下法定任务需要时可以调用国防交通储备物资。"
    "对应第53条第1款。"
    [.mobilizeReserveMaterials]

@[legal_model] def art53p1Mapping : LegalModel.EnumerationMapping art53p1Scope :=
  art53p1Scope.mapSingle
    "战时和平时特殊情况下执行交通防护和抢修、抢建任务，或者组织重大军事演习，抢险救灾以及国防交通专业保障队伍训练、演练等需要的，可以调用国防交通储备物资"

@[norm_projection] def art53p1Projection : LegalModel.EnumerationProjection art53p1Scope :=
  art53p1Mapping.statement .permission "有关单位"
    (decode := art53p1Mapping.decodeWrapped
      "战时和平时特殊情况下执行交通防护和抢修、抢建任务，或者组织重大军事演习，抢险救灾以及国防交通专业保障队伍训练、演练等需要的，")
    (prerequisites := ["战时和平时特殊情况下执行交通防护和抢修、抢建任务，或者组织重大军事演习，抢险救灾以及国防交通专业保障队伍训练、演练等需要"])
    (proceduralTiming := some "战时和平时特殊情况下")

/-- 第53条第2款中央与地方储备国防交通物资分级调用审批程序。 -/
@[legal_model, legal_non_action] inductive Art53p2ApproveProc where
  | tieredReserveCallApproval
  deriving DecidableEq, Repr

@[legal_model] def art53p2Scope : LegalModel (List Art53p2ApproveProc) :=
  ⟨reserveMobilizationBinding.reading, [.tieredReserveCallApproval]⟩

@[legal_model] def art53p2Mapping : LegalModel.EnumerationMapping art53p2Scope :=
  art53p2Scope.mapSingle
    "调用中央储备的国防交通物资，由国家国防交通主管机构批准；调用地方储备的国防交通物资，由省、自治区、直辖市人民政府国防交通主管机构批准"

@[norm_projection] def art53p2Projection : LegalModel.EnumerationProjection art53p2Scope :=
  art53p2Mapping.statement .procedure "国家国防交通主管机构或省、自治区、直辖市人民政府国防交通主管机构"
    (decode := art53p2Mapping.decodeExact
      "批准调用中央储备或地方储备的国防交通物资"
      "调用中央储备的国防交通物资，由国家国防交通主管机构批准；调用地方储备的国防交通物资，由省、自治区、直辖市人民政府国防交通主管机构批准")
    (prerequisites := ["调用中央储备的国防交通物资，由国家国防交通主管机构批准；调用地方储备的国防交通物资，由省、自治区、直辖市人民政府国防交通主管机构批准"])

/-- 第53条第3款储存管理单位严格执行调用指令不得拒绝或拖延义务。 -/
@[legal_model, legal_non_action] inductive Art53p3ExecuteDuty where
  | strictlyExecuteReserveCallOrder
  deriving DecidableEq, Repr

@[legal_model] def art53p3Scope : LegalModel (List Art53p3ExecuteDuty) :=
  ⟨reserveExecutionDutyBinding.reading, [.strictlyExecuteReserveCallOrder]⟩

@[legal_model] def art53p3Mapping : LegalModel.EnumerationMapping art53p3Scope :=
  art53p3Scope.mapSingle "国防交通储备物资储存管理单位，应当严格执行储备物资调用指令，不得拒绝或者拖延"

@[norm_projection] def art53p3Projection : LegalModel.EnumerationProjection art53p3Scope :=
  art53p3Mapping.statement .duty "国防交通储备物资储存管理单位"
    (decode := art53p3Mapping.decodeWrapped "国防交通储备物资储存管理单位，")

/-- 第53条第4款未经批准不得动用国防交通储备物资禁令。 -/
@[legal_model, legal_non_action] inductive Art53p4NoUseBar where
  | noUnauthorizedReserveUse
  deriving DecidableEq, Repr

@[legal_model] def art53p4Scope : LegalModel (List Art53p4NoUseBar) :=
  sourceArt53p4.literalModel
    "未经批准任何组织和个人不得动用国防交通储备物资。"
    "对应第53条第4款。"
    [.noUnauthorizedReserveUse]

@[legal_model] def art53p4Mapping : LegalModel.EnumerationMapping art53p4Scope :=
  art53p4Scope.mapSingle "未经批准，任何组织和个人不得动用国防交通储备物资"

@[norm_projection] def art53p4Projection : LegalModel.EnumerationProjection art53p4Scope :=
  art53p4Mapping.statement .prohibition "任何组织和个人"
    (decode := art53p4Mapping.decodeWrapped "未经批准，任何组织和个人")
    (prerequisites := ["未经批准"])

/-- 第54条第1款丧失储备价值时改变用途或作报废处理许可。 -/
@[legal_model, legal_non_action] inductive Art54p1DisposePerm where
  | repurposeOrScrapLostValueReserve
  deriving DecidableEq, Repr

@[legal_model] def art54p1Scope : LegalModel (List Art54p1DisposePerm) :=
  ⟨reserveDisposalSubstantiveBinding.reading, [.repurposeOrScrapLostValueReserve]⟩

@[legal_model] def art54p1Mapping : LegalModel.EnumerationMapping art54p1Scope :=
  art54p1Scope.mapSingle
    "国防交通储备物资因产品技术升级、更新换代或者主要技术性能低于使用维护要求，丧失储备价值的，可以改变用途或者作报废处理"

@[norm_projection] def art54p1Projection : LegalModel.EnumerationProjection art54p1Scope :=
  art54p1Mapping.statement .permission "国防交通储备物资管理单位"
    (decode := art54p1Mapping.decodeWrapped
      "国防交通储备物资因产品技术升级、更新换代或者主要技术性能低于使用维护要求，丧失储备价值的，")
    (prerequisites := ["国防交通储备物资因产品技术升级、更新换代或者主要技术性能低于使用维护要求，丧失储备价值"])

/-- 第54条第2款中央储备物资改变用途或报废鉴定审核及报国务院财政部门审批程序。 -/
@[legal_model, legal_non_action] inductive Art54p2CentralProc where
  | centralReserveDisposalApproval
  deriving DecidableEq, Repr

@[legal_model] def art54p2Scope : LegalModel (List Art54p2CentralProc) :=
  sourceArt54p2.literalModel
    "中央储备的国防交通物资改变用途或报废须经国家国防交通主管机构鉴定审核后报国务院财政部门审批。"
    "对应第54条第2款。"
    [.centralReserveDisposalApproval]

@[legal_model] def art54p2Mapping : LegalModel.EnumerationMapping art54p2Scope :=
  art54p2Scope.mapSingle
    "中央储备的国防交通物资需要改变用途或者作报废处理的，由国家国防交通主管机构组织技术鉴定并审核后，报国务院财政部门审批"

@[norm_projection] def art54p2Projection : LegalModel.EnumerationProjection art54p2Scope :=
  art54p2Mapping.statement .procedure "国家国防交通主管机构、国务院财政部门"
    (decode := art54p2Mapping.decodeExact
      "中央储备的国防交通物资改变用途或报废，需经技术鉴定、审核后报国务院财政部门审批"
      "中央储备的国防交通物资需要改变用途或者作报废处理的，由国家国防交通主管机构组织技术鉴定并审核后，报国务院财政部门审批")
    (prerequisites := ["中央储备的国防交通物资需要改变用途或者作报废处理"])

/-- 第54条第3款地方储备物资改变用途或报废鉴定审核及报本级财政部门审批程序。 -/
@[legal_model, legal_non_action] inductive Art54p3LocalProc where
  | localReserveDisposalApproval
  deriving DecidableEq, Repr

@[legal_model] def art54p3Scope : LegalModel (List Art54p3LocalProc) :=
  sourceArt54p3.literalModel
    "地方储备的国防交通物资改变用途或报废须经省级国防交通主管机构鉴定审核后报本级财政部门审批。"
    "对应第54条第3款。"
    [.localReserveDisposalApproval]

@[legal_model] def art54p3Mapping : LegalModel.EnumerationMapping art54p3Scope :=
  art54p3Scope.mapSingle
    "地方储备的国防交通物资需要改变用途或者作报废处理的，由省、自治区、直辖市人民政府国防交通主管机构组织技术鉴定并审核后，报本级人民政府财政部门审批"

@[norm_projection] def art54p3Projection : LegalModel.EnumerationProjection art54p3Scope :=
  art54p3Mapping.statement .procedure "省、自治区、直辖市人民政府国防交通主管机构、本级人民政府财政部门"
    (decode := art54p3Mapping.decodeExact
      "地方储备的国防交通物资改变用途或报废，需经技术鉴定、审核后报本级人民政府财政部门审批"
      "地方储备的国防交通物资需要改变用途或者作报废处理的，由省、自治区、直辖市人民政府国防交通主管机构组织技术鉴定并审核后，报本级人民政府财政部门审批")
    (prerequisites := ["地方储备的国防交通物资需要改变用途或者作报废处理"])

/-- 第54条第4款改变用途或报废收益上缴国库纳入预算管理义务。 -/
@[legal_model, legal_non_action] inductive Art54p4TreasuryDuty where
  | remitDisposalProceedsToTreasury
  deriving DecidableEq, Repr

@[legal_model] def art54p4Scope : LegalModel (List Art54p4TreasuryDuty) :=
  sourceArt54p4.literalModel
    "中央和地方储备的国防交通物资改变用途或者报废获得的收益应当上缴本级国库并纳入财政预算管理。"
    "对应第54条第4款。"
    [.remitDisposalProceedsToTreasury]

@[legal_model] def art54p4Mapping : LegalModel.EnumerationMapping art54p4Scope :=
  art54p4Scope.mapSingle
    "中央和地方储备的国防交通物资改变用途或者报废获得的收益，应当上缴本级国库，纳入财政预算管理"

@[norm_projection] def art54p4Projection : LegalModel.EnumerationProjection art54p4Scope :=
  art54p4Mapping.statement .duty "中央和地方储备的国防交通物资管理单位"
    (decode := art54p4Mapping.decodeExact
      "改变用途或者报废获得的收益应当上缴本级国库，纳入财政预算管理"
      "中央和地方储备的国防交通物资改变用途或者报废获得的收益，应当上缴本级国库，纳入财政预算管理")
    (prerequisites := ["中央和地方储备的国防交通物资改变用途或者报废获得收益"])

/-- 第55条第1款行政处罚与处分责任（既有 `art55ViolationMapping` 已覆盖全部七项子目原文）。 -/
@[legal_model, legal_non_action] inductive Art55p1Penalty where
  | orderRectifyDisciplineConfiscateAndFine
  deriving DecidableEq, Repr

@[legal_model] def art55p1Scope : LegalModel (List Art55p1Penalty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 55) "1"
    "违反本法规定，有下列行为之一的，由县级以上人民政府交通主管部门或者国防交通主管机构责令限期改正，对负有直接责任的主管人员和其他直接责任人员依法给予处分；有违法所得的，予以没收，并处违法所得一倍以上五倍以下罚款：").literalModel
    "违反本法规定七项行为的行政责令改正、处分、没收与罚款责任。"
    "对应第55条第1款主干抽取记录；七项具体行为由 `art55ViolationMapping` 覆盖，因上游抽取省略七项子目引文保留部分覆盖边界。"
    [.orderRectifyDisciplineConfiscateAndFine]

@[legal_model] def art55p1Mapping : LegalModel.EnumerationMapping art55p1Scope :=
  art55p1Scope.mapSingle
    "违反本法规定，有下列行为之一的，由县级以上人民政府交通主管部门或者国防交通主管机构责令限期改正，对负有直接责任的主管人员和其他直接责任人员依法给予处分；有违法所得的，予以没收，并处违法所得一倍以上五倍以下罚款"

@[norm_projection] def art55p1Projection : LegalModel.EnumerationProjection art55p1Scope :=
  art55p1Mapping.statement .penalty "县级以上人民政府交通主管部门或者国防交通主管机构"
    (decode := art55p1Mapping.decodeExact
      "责令限期改正，对直接负责的主管人员和其他直接责任人员依法给予处分；有违法所得的，予以没收，并处违法所得一倍以上五倍以下罚款"
      "违反本法规定，有下列行为之一的，由县级以上人民政府交通主管部门或者国防交通主管机构责令限期改正，对负有直接责任的主管人员和其他直接责任人员依法给予处分；有违法所得的，予以没收，并处违法所得一倍以上五倍以下罚款")
    (prerequisites := ["违反本法规定，有列举的七种行为之一"])
    (quantityConstraint := some "违法所得一倍以上五倍以下罚款")

/-- 第55条第2款造成财产损失依法承担赔偿责任。 -/
@[legal_model, legal_non_action] inductive Art55p2Liability where
  | compensatePropertyLoss
  deriving DecidableEq, Repr

@[legal_model] def art55p2Scope : LegalModel (List Art55p2Liability) :=
  sourceArt55p2.literalModel
    "上述违法行为造成财产损失的依法承担赔偿责任。"
    "对应第55条第2款。"
    [.compensatePropertyLoss]

@[legal_model] def art55p2Mapping : LegalModel.EnumerationMapping art55p2Scope :=
  art55p2Scope.mapSingle "上述违法行为造成财产损失的，依法承担赔偿责任"

@[norm_projection] def art55p2Projection : LegalModel.EnumerationProjection art55p2Scope :=
  art55p2Mapping.statement .penalty "违法行为人"
    (decode := art55p2Mapping.decodeWrapped "上述违法行为造成财产损失的，")
    (prerequisites := ["上述违法行为造成财产损失"])

/-- 第58条第1款国防交通工程设施定义。 -/
@[legal_model, legal_non_action] inductive Art58p1Definition where
  | defenseTransportFacilityDef
  deriving DecidableEq, Repr

@[legal_model] def art58p1Scope : LegalModel (List Art58p1Definition) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 58) "1"
    "本法所称国防交通工程设施，是指国家为国防目的修建的交通基础设施以及国防交通专用的指挥、检修、装卸、仓储等工程设施。").literalModel
    "界定本法所称国防交通工程设施的范围。"
    "对应第58条第1款。"
    [.defenseTransportFacilityDef]

@[legal_model] def art58p1Mapping : LegalModel.EnumerationMapping art58p1Scope :=
  art58p1Scope.mapSingle
    "本法所称国防交通工程设施，是指国家为国防目的修建的交通基础设施以及国防交通专用的指挥、检修、装卸、仓储等工程设施"

@[norm_projection] def art58p1Projection : LegalModel.EnumerationProjection art58p1Scope :=
  art58p1Mapping.statement .composition "国家"
    (decode := art58p1Mapping.decodeExact
      "国防交通工程设施是指国家为国防目的修建的交通基础设施以及国防交通专用的指挥、检修、装卸、仓储等工程设施"
      "本法所称国防交通工程设施，是指国家为国防目的修建的交通基础设施以及国防交通专用的指挥、检修、装卸、仓储等工程设施")

/-- 第58条第2款前句：国防运输定义。 -/
@[legal_model, legal_non_action] inductive Art58p2Def where
  | defenseTransportDef
  deriving DecidableEq, Repr

@[legal_model] def art58p2DefScope : LegalModel (List Art58p2Def) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 58) "2"
    "本法所称国防运输，是指政府和军队为国防目的运用军民交通运输资源，运送人员、装备、物资的活动。").literalModel
    "界定本法所称国防运输的范围。"
    "对应第58条第2款第1句。"
    [.defenseTransportDef]

@[legal_model] def art58p2DefMapping : LegalModel.EnumerationMapping art58p2DefScope :=
  art58p2DefScope.mapSingle
    "本法所称国防运输，是指政府和军队为国防目的运用军民交通运输资源，运送人员、装备、物资的活动"

@[norm_projection] def art58p2DefProjection : LegalModel.EnumerationProjection art58p2DefScope :=
  art58p2DefMapping.statement .composition "政府和军队"
    (decode := art58p2DefMapping.decodeExact
      "国防运输是指政府和军队为国防目的运用军民交通运输资源，运送人员、装备、物资的活动"
      "本法所称国防运输，是指政府和军队为国防目的运用军民交通运输资源，运送人员、装备、物资的活动")

/-- 第58条第2款后句：军队运用自身资源运输按中央军委规定执行。 -/
@[legal_model, legal_non_action] inductive Art58p2CmcExempt where
  | militaryOwnResourceTransportRule
  deriving DecidableEq, Repr

@[legal_model] def art58p2CmcScope : LegalModel (List Art58p2CmcExempt) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 58) "2"
    "军队运用自身资源进行的运输活动，按照中央军事委员会有关规定执行。").literalModel
    "军队运用自身资源进行的运输活动按照中央军事委员会有关规定执行。"
    "对应第58条第2款第2句。"
    [.militaryOwnResourceTransportRule]

@[legal_model] def art58p2CmcMapping : LegalModel.EnumerationMapping art58p2CmcScope :=
  art58p2CmcScope.mapSingle "军队运用自身资源进行的运输活动，按照中央军事委员会有关规定执行"

@[norm_projection] def art58p2CmcProjection : LegalModel.EnumerationProjection art58p2CmcScope :=
  art58p2CmcMapping.statement .exemption "军队"
    (prerequisites := ["军队运用自身资源进行的运输活动"])

/-- 第59条第1款与国防交通密切相关的信息设施设备和专业保障队伍适用本法。 -/
@[legal_model, legal_non_action] inductive Art59p1ScopeRule where
  | closelyRelatedInfoFacilitiesApply
  deriving DecidableEq, Repr

@[legal_model] def art59p1Scope : LegalModel (List Art59p1ScopeRule) :=
  sourceArt59p1.literalModel
    "与国防交通密切相关的信息设施、设备和专业保障队伍的建设、管理、使用活动适用本法。"
    "对应第59条第1款。"
    [.closelyRelatedInfoFacilitiesApply]

@[legal_model] def art59p1Mapping : LegalModel.EnumerationMapping art59p1Scope :=
  art59p1Scope.mapSingle "与国防交通密切相关的信息设施、设备和专业保障队伍的建设、管理、使用活动，适用本法"

@[norm_projection] def art59p1Projection : LegalModel.EnumerationProjection art59p1Scope :=
  art59p1Mapping.statement .purpose "本法"
    (decode := art59p1Mapping.decodeExact
      "与国防交通密切相关的信息设施、设备和专业保障队伍的建设、管理、使用活动适用本法"
      "与国防交通密切相关的信息设施、设备和专业保障队伍的建设、管理、使用活动，适用本法")
    (territorialScope := some "与国防交通密切相关的信息设施、设备和专业保障队伍的建设、管理、使用活动")

/-- 第59条第2款国家对信息动员另有规定的从其规定。 -/
@[legal_model, legal_non_action] inductive Art59p2SpecialRule where
  | infoMobilizationSpecialRulePrevails
  deriving DecidableEq, Repr

@[legal_model] def art59p2Scope : LegalModel (List Art59p2SpecialRule) :=
  sourceArt59p2.literalModel
    "国家对信息动员另有规定的从其规定。"
    "对应第59条第2款。"
    [.infoMobilizationSpecialRulePrevails]

@[legal_model] def art59p2Mapping : LegalModel.EnumerationMapping art59p2Scope :=
  art59p2Scope.mapSingle "国家对信息动员另有规定的，从其规定"

@[norm_projection] def art59p2Projection : LegalModel.EnumerationProjection art59p2Scope :=
  art59p2Mapping.statement .exemption "国家"
    (prerequisites := ["国家对信息动员另有规定"])

end CnLaw.Semantics.Administrative.DefenseTransport
