import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国陆地国界法》边境违规行为与行政处罚档次
2021-10-23 通过、公布，2022-01-01 施行。核验第34条第2款、第39条第2款、第40条、第41条、第57条第2款、第58条第2-3款。
同一次行为分别核定进入/操控/建设/有害活动事实、拾物地点及行为、批准或备案、报告与查验、情节严重、主体类型及工具收缴事实。
三值分别表示成立、被否定、尚未核定；否定不排除其他法源或其他条款的处罚。
法源 http://www.npc.gov.cn/npc/c2/c30834/202110/t20211023_314278.html
-/

namespace CnLaw.Semantics.LandBorders.BorderViolations
open CnLaw CnLaw.Organization

/-! ## 第34条第2款：进入界河（江、湖）活动 -/

@[legal_source] def boundaryRiverSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_050", "2022-01-01", 34, "2"⟩
  quotation := "船舶和人员需要进入界河（江、湖）活动的，应当由有关主管部门批准或者备案，向公安机关报告，并接受查验。"

/-- 批准或者备案满足任一即可；报告公安机关与接受查验为并列义务。 -/
@[legal_model] def boundaryRiverEntryCompliant
    (entering approvedOrFiled reportedToPolice acceptedInspection : FactStatus) : FactStatus :=
  entering.and (approvedOrFiled.and (reportedToPolice.and acceptedInspection))

/-- 进入活动成立且任一必经步骤被否定时，构成本款违规。步骤未核定时不推出合规。 -/
@[legal_model] def boundaryRiverEntryViolation
    (entering approvedOrFiled reportedToPolice acceptedInspection : FactStatus) : FactStatus :=
  entering.and ((approvedOrFiled.and (reportedToPolice.and acceptedInspection)).not)

@[legal_model] def boundaryRiverRule := LegalModel.mk
  { source := boundaryRiverSource
    methods := [.literal]
    conclusion := "进入界河（江、湖）活动同时触发批准或备案、向公安机关报告、接受查验三项要求；批准与备案择一满足许可前置。"
    scopeNote := "仅判断本款程序义务的合规与违规触发，不判断其他主管部门实质许可条件。"
    assumptions := ["四项事实指向同一次进入界河（江、湖）活动。"]
    externalFacts := ["是否需要进入界河（江、湖）活动", "是否经有关主管部门批准或者备案", "是否向公安机关报告", "是否接受查验"] }
  (boundaryRiverEntryCompliant, boundaryRiverEntryViolation)

theorem boundaryRiverEntryCompliant_iff (e a r i : FactStatus) :
    boundaryRiverEntryCompliant e a r i = .established ↔
      e = .established ∧ a = .established ∧ r = .established ∧ i = .established := by
  simp only [boundaryRiverEntryCompliant, FactStatus.and_eq_established_iff]

theorem boundaryRiverEntryViolation_iff (e a r i : FactStatus) :
    boundaryRiverEntryViolation e a r i = .established ↔
      e = .established ∧ (a = .negated ∨ r = .negated ∨ i = .negated) := by
  cases e <;> cases a <;> cases r <;> cases i <;> decide

 /-- 未进入活动不构成本款违规；进入且前两项已满足、查验未核定时，合规与违规均未定。 -/
theorem boundaryRiverEntry_boundary (a r i : FactStatus) :
    boundaryRiverEntryViolation .negated a r i = .negated ∧
    boundaryRiverEntryCompliant .established .established .established .undetermined = .undetermined ∧
    boundaryRiverEntryViolation .established .established .established .undetermined = .undetermined := by
  cases a <;> cases r <;> cases i <;> decide

/-! ## 第39条第2款：陆地国界附近无人驾驶航空器 -/

@[legal_source] def uavSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_050", "2022-01-01", 39, "2"⟩
  quotation := "任何组织或者个人未经有关主管机关批准不得在陆地国界附近操控无人驾驶航空器飞行。模型航空器、三角翼、无人驾驶自由气球等的飞行活动，参照无人驾驶航空器管理。"

/-- 模型航空器、三角翼、无人驾驶自由气球等参照管理，纳入受管飞行器事实。 -/
@[legal_model] def uavOperationViolation
    (nearBorder operating coveredCraft approved : FactStatus) : FactStatus :=
  (nearBorder.and (operating.and coveredCraft)).and approved.not

@[legal_model] def uavRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := uavSource
     methods := [.literal]
     conclusion := "陆地国界附近操控受管飞行器须经有关主管机关批准；无批准操控构成本款违规。模型航空器、三角翼、无人驾驶自由气球等参照无人驾驶航空器管理。"
     scopeNote := "仅判断第2款操控飞行违规触发，不判断第1款航空器飞越国界的批准与处置。"
     assumptions := ["coveredCraft 已包含无人驾驶航空器及参照管理的模型航空器、三角翼、无人驾驶自由气球等。"]
     externalFacts := ["是否在陆地国界附近", "是否操控飞行", "飞行器是否属于无人驾驶航空器或参照管理对象", "是否经有关主管机关批准"] },
    uavOperationViolation⟩

theorem uavOperationViolation_iff (n o c a : FactStatus) :
    uavOperationViolation n o c a = .established ↔
      n = .established ∧ o = .established ∧ c = .established ∧ a = .negated := by
  cases n <;> cases o <;> cases c <;> cases a <;> decide

theorem uav_approved_or_outside_not_violation (n o c : FactStatus) :
    uavOperationViolation n o c .established = .negated ∧
    uavOperationViolation .negated o c .negated = .negated := by
  cases n <;> cases o <;> cases c <;> decide

/-! ## 第40条：陆地国界附近永久性建筑物 -/

@[legal_source] def constructionSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_050", "2022-01-01", 40, "1"⟩
  quotation := "任何组织或者个人未经有关主管部门批准不得在陆地国界附近修建永久性建筑物。"

/-- 未经批准在陆地国界附近修建永久性建筑物即构成本条违规。 -/
@[legal_model] def unauthorizedConstruction
    (nearBorder buildingPermanent approved : FactStatus) : FactStatus :=
  (nearBorder.and buildingPermanent).and approved.not

@[legal_model] def constructionRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := constructionSource
     methods := [.literal]
     conclusion := "任何组织或者个人在陆地国界附近修建永久性建筑物须经有关主管部门批准；无批准修建构成本条违规。"
     scopeNote := "仅判断本条禁止与批准前置，不判断临时设施、选址规划或其他审批。"
     externalFacts := ["是否在陆地国界附近", "是否修建永久性建筑物", "是否经有关主管部门批准"] },
    unauthorizedConstruction⟩

theorem unauthorizedConstruction_iff (n b a : FactStatus) :
    unauthorizedConstruction n b a = .established ↔
      n = .established ∧ b = .established ∧ a = .negated := by
  cases n <;> cases b <;> cases a <;> decide

theorem construction_approved_not_violation (n b : FactStatus) :
    unauthorizedConstruction n b .established = .negated := by
  cases n <;> cases b <;> decide

/-! ## 第41条：陆地国界附近有害活动与可疑物品 -/

@[legal_source] def harmfulActivitySource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_050", "2022-01-01", 41, "1"⟩
  quotation := "任何组织或者个人不得在陆地国界附近通过声音、光照、展示标示物、投掷或者传递物品、放置漂流物或者空飘物等方式从事危害国家安全或者影响我国与邻国友好关系的活动。"

@[legal_source] def suspiciousItemSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_050", "2022-01-01", 41, "2"⟩
  quotation := "个人在陆地国界及其附近打捞或者捡拾的漂流物、空飘物等可疑物品，应当及时交当地人民政府或者有关军事机关，不得擅自处理。"

/-- 第1款禁止的有害活动：在陆地国界附近以列举方式从事危害国家安全或影响我国与邻国友好关系的活动。 -/
@[legal_model] def harmfulBorderActivity
    (nearBorder usedListedMeans harmsSecurityOrFriendship : FactStatus) : FactStatus :=
  nearBorder.and (usedListedMeans.and harmsSecurityOrFriendship)

/-- 第2款违规：个人在陆地国界及其附近打捞/捡拾可疑物品后未及时上交或擅自处理。 -/
@[legal_model] def suspiciousItemViolation
    (personal atOrNearLandBorder pickedSuspiciousItem timelyHandedOver disposedWithoutAuthority : FactStatus) : FactStatus :=
  atOrNearLandBorder.and (personal.and (pickedSuspiciousItem.and (timelyHandedOver.not.or disposedWithoutAuthority)))

@[legal_model] def harmfulActivityRule := LegalModel.mk
  { source := harmfulActivitySource
    methods := [.literal]
    conclusion := "陆地国界附近以声音、光照、展示标示物、投掷或者传递物品、放置漂流物或者空飘物等方式，从事危害国家安全或者影响我国与邻国友好关系的活动，构成本款禁止行为。"
    scopeNote := "列举方式为开放列举（“等”）；危害国家安全与影响我国与邻国友好关系为择一触发。"
    externalFacts := ["是否在陆地国界附近", "是否采用列举或类似方式", "是否危害国家安全或者影响我国与邻国友好关系"] }
  harmfulBorderActivity

@[legal_model] def suspiciousItemRule := LegalModel.mk
  { source := suspiciousItemSource
    methods := [.literal]
    conclusion := "个人在陆地国界及其附近打捞或者捡拾可疑漂流物、空飘物等应及时交当地人民政府或者有关军事机关，不得擅自处理；未及时上交或擅自处理构成本款违规。"
    scopeNote := "仅判断本款上交/禁止擅自处理义务，不判断物品性质的最终认定程序。"
    assumptions := ["及时上交与擅自处理针对同一可疑物品。"]
    externalFacts := ["是否为个人", "打捞或者捡拾地点是否在陆地国界及其附近", "是否打捞或者捡拾可疑漂流物、空飘物等", "是否及时上交当地人民政府或者有关军事机关", "是否擅自处理"] }
  suspiciousItemViolation

theorem harmfulBorderActivity_iff (n m h : FactStatus) :
    harmfulBorderActivity n m h = .established ↔
      n = .established ∧ m = .established ∧ h = .established := by
  simp only [harmfulBorderActivity, FactStatus.and_eq_established_iff]

theorem suspiciousItemViolation_iff (p loc s t d : FactStatus) :
    suspiciousItemViolation p loc s t d = .established ↔
      loc = .established ∧ p = .established ∧ s = .established ∧ (t = .negated ∨ d = .established) := by
  simp only [suspiciousItemViolation, FactStatus.and_eq_established_iff]
  cases t <;> cases d <;> simp [FactStatus.not, FactStatus.or]

/-- 及时上交且未擅自处理排除违规。个人在法定地域拾取可疑物品后，未及时上交或擅自处理均足以违规。 -/
theorem suspiciousItem_boundary (p loc s : FactStatus) :
    suspiciousItemViolation p loc s .established .negated = .negated ∧
    suspiciousItemViolation .established .established .established .negated .negated = .established ∧
    suspiciousItemViolation .established .established .established .established .established = .established := by
  cases p <;> cases loc <;> cases s <;> decide

/-! ## 第57条第2款：第34条第2款或第41条违规的行政处罚 -/

@[legal_source] def art57_2_Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_050", "2022-01-01", 57, "2"⟩
  quotation := "有违反本法第三十四条第二款或者第四十一条规定行为之一的，由公安机关处警告或者两千元以下罚款；情节严重的，处五日以下拘留或者两千元以上一万元以下罚款。"

@[legal_model] def art41Violation (harmfulActivity suspiciousItem : FactStatus) : FactStatus :=
  harmfulActivity.or suspiciousItem

/-- 本款适用于第34条第2款或第41条任一违规。 -/
@[legal_model] def art57_2_trigger (violation34_2 violation41 : FactStatus) : FactStatus :=
  violation34_2.or violation41

/-- 一般情形适用：违规成立且情节严重被否定。 -/
@[legal_model] def art57_2_normalApplies (trigger serious : FactStatus) : FactStatus :=
  trigger.and serious.not

/-- 情节严重情形适用：违规成立且情节严重成立。 -/
@[legal_model] def art57_2_seriousApplies (trigger serious : FactStatus) : FactStatus :=
  trigger.and serious

/-- 一般情形罚款额上限（元）：两千元以下。 -/
@[legal_model] def art57_2_normalFineMaxYuan : Nat := 2000

/-- 情节严重拘留上限（日）：五日以下。 -/
@[legal_model] def art57_2_seriousDetentionMaxDays : Nat := 5

/-- 情节严重罚款额区间（元）：二千元以上一万元以下。 -/
@[legal_model] def art57_2_seriousFineMinYuan : Nat := 2000
@[legal_model] def art57_2_seriousFineMaxYuan : Nat := 10000

@[legal_model] def art57_2_normalFineInRange (yuan : Nat) : Bool :=
  decide (yuan <= art57_2_normalFineMaxYuan)

@[legal_model] def art57_2_seriousDetentionInRange (days : Nat) : Bool :=
  decide (days <= art57_2_seriousDetentionMaxDays)

@[legal_model] def art57_2_seriousFineInRange (yuan : Nat) : Bool :=
  decide (art57_2_seriousFineMinYuan <= yuan && yuan <= art57_2_seriousFineMaxYuan)

@[legal_model] def art57_2_Rule := LegalModel.mk
  { source := art57_2_Source
    methods := [.literal, .systematic]
    supporting := [⟨boundaryRiverSource, .relatedProvision, "第34条第2款是本款处罚触发事由之一。"⟩,
                   ⟨harmfulActivitySource, .relatedProvision, "第41条第1款禁止有害活动。"⟩,
                   ⟨suspiciousItemSource, .relatedProvision, "第41条第2款规定上交及禁止擅自处理义务。"⟩]
    conclusion := "违反第34条第2款或第41条规定之一的，由公安机关处警告或者二千元以下罚款；情节严重的，处五日以下拘留或者二千元以上一万元以下罚款。"
    scopeNote := "仅刻画本款法定档次与触发条件；警告为非金额处分选项，不以金额范围表达。一般档在警告与罚款之间择一，严重档在拘留与罚款之间择一，本款未授权同档并处。"
    assumptions := ["违规与情节严重指向同一行为。"]
    externalFacts := ["第34条第2款或第41条违规是否成立", "情节是否严重"] }
  (art41Violation, art57_2_trigger, art57_2_normalApplies, art57_2_seriousApplies,
   art57_2_normalFineInRange, art57_2_seriousDetentionInRange, art57_2_seriousFineInRange)

@[legal_model] def art57_2_thresholds := LegalModel.mk art57_2_Rule.reading
  (art57_2_normalFineMaxYuan, art57_2_seriousDetentionMaxDays,
   art57_2_seriousFineMinYuan, art57_2_seriousFineMaxYuan)

theorem art57_2_trigger_iff (v34 v41 : FactStatus) :
    art57_2_trigger v34 v41 = .established ↔ v34 = .established ∨ v41 = .established := by
  cases v34 <;> cases v41 <;> decide

theorem art57_2_tier_exclusive (trigger serious : FactStatus) :
    ¬ (art57_2_normalApplies trigger serious = .established ∧
       art57_2_seriousApplies trigger serious = .established) := by
  cases trigger <;> cases serious <;> decide

theorem art57_2_tier_iff (trigger serious : FactStatus) :
    (art57_2_normalApplies trigger serious = .established ↔
      trigger = .established ∧ serious = .negated) ∧
    (art57_2_seriousApplies trigger serious = .established ↔
      trigger = .established ∧ serious = .established) := by
  cases trigger <;> cases serious <;> decide

/-- 档次边界：2000元在一般情形罚款上限内，也在严重情形罚款下限内；数额重叠不消除情节分档。 -/
theorem art57_2_amount_boundaries (yuan days : Nat) :
    (art57_2_normalFineInRange yuan = true ↔ yuan ≤ 2000) ∧
    (art57_2_seriousFineInRange yuan = true ↔ 2000 ≤ yuan ∧ yuan ≤ 10000) ∧
    (art57_2_seriousDetentionInRange days = true ↔ days ≤ 5) := by
  simp [art57_2_normalFineInRange, art57_2_seriousFineInRange, art57_2_seriousDetentionInRange]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

example :
    art57_2_normalFineInRange 2000 = true ∧
    art57_2_normalFineInRange 2001 = false ∧
    art57_2_seriousFineInRange 1999 = false ∧
    art57_2_seriousFineInRange 2000 = true ∧
    art57_2_seriousFineInRange 10000 = true ∧
    art57_2_seriousFineInRange 10001 = false ∧
    art57_2_seriousDetentionInRange 5 = true ∧
    art57_2_seriousDetentionInRange 6 = false := by
  decide

/-- 严重情节未核定时，两档均不可确定适用。 -/
theorem art57_2_serious_undetermined (t : FactStatus) :
    t = .established →
      art57_2_normalApplies t .undetermined = .undetermined ∧
      art57_2_seriousApplies t .undetermined = .undetermined := by
  intro h; subst h; decide

/-! ## 第58条第2款：违反第40条的行政处罚 -/

@[legal_source] def art58_2_Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_050", "2022-01-01", 58, "2"⟩
  quotation := "有违反本法第四十条规定行为的，由有关主管部门责令停止违法行为、恢复原状，处五千元以上两万元以下罚款；情节严重的，处两万元以上五万元以下罚款。单位有违反该条规定行为的，处五万元以上二十万元以下罚款。"

/-- 第1句对违规行为规定责令停止违法行为、恢复原状；该义务以违规成立为触发。 -/
@[legal_model] def art58_2_stopRestoreApplies (violation40 : FactStatus) : FactStatus :=
  violation40

/-- 个人/非单位情形一般罚款：五千元以上两万元以下。 -/
@[legal_model] def art58_2_individualNormalApplies (violation40 isUnit serious : FactStatus) : FactStatus :=
  violation40.and (isUnit.not.and serious.not)

/-- 个人/非单位情形严重罚款：两万元以上五万元以下。 -/
@[legal_model] def art58_2_individualSeriousApplies (violation40 isUnit serious : FactStatus) : FactStatus :=
  violation40.and (isUnit.not.and serious)

/-- 单位罚款：五万元以上二十万元以下。条文未对单位单列“情节严重”分档。 -/
@[legal_model] def art58_2_unitApplies (violation40 isUnit : FactStatus) : FactStatus :=
  violation40.and isUnit

@[legal_model] def art58_2_individualNormalFineMinYuan : Nat := 5000
@[legal_model] def art58_2_individualNormalFineMaxYuan : Nat := 20000
@[legal_model] def art58_2_individualSeriousFineMinYuan : Nat := 20000
@[legal_model] def art58_2_individualSeriousFineMaxYuan : Nat := 50000
@[legal_model] def art58_2_unitFineMinYuan : Nat := 50000
@[legal_model] def art58_2_unitFineMaxYuan : Nat := 200000

@[legal_model] def art58_2_individualNormalFineInRange (yuan : Nat) : Bool :=
  decide (art58_2_individualNormalFineMinYuan <= yuan && yuan <= art58_2_individualNormalFineMaxYuan)

@[legal_model] def art58_2_individualSeriousFineInRange (yuan : Nat) : Bool :=
  decide (art58_2_individualSeriousFineMinYuan <= yuan && yuan <= art58_2_individualSeriousFineMaxYuan)

@[legal_model] def art58_2_unitFineInRange (yuan : Nat) : Bool :=
  decide (art58_2_unitFineMinYuan <= yuan && yuan <= art58_2_unitFineMaxYuan)

@[legal_model] def art58_2_Rule := LegalModel.mk
  { source := art58_2_Source
    methods := [.literal, .systematic]
    supporting := [⟨constructionSource, .relatedProvision, "第40条规定永久性建筑物禁止与批准前置。"⟩]
    conclusion := "违反第40条的，由有关主管部门责令停止违法行为、恢复原状并处罚款；个人/非单位分一般与严重两档，单位单列五万元以上二十万元以下罚款。"
    scopeNote := "仅刻画本款明文罚款档次与责令停止/恢复原状触发。条文未对单位单列情节严重分档，也未在单位句重复责令停止/恢复原状，建模按字面分列并保留该解释空间。"
    assumptions := ["isUnit 否定表示个人/非单位责任主体；单位情形适用单位罚款档。"]
    externalFacts := ["第40条违规是否成立", "责任主体是否为单位", "情节是否严重"] }
  (art58_2_stopRestoreApplies, art58_2_individualNormalApplies, art58_2_individualSeriousApplies, art58_2_unitApplies,
   art58_2_individualNormalFineInRange, art58_2_individualSeriousFineInRange, art58_2_unitFineInRange)

@[legal_model] def art58_2_thresholds := LegalModel.mk art58_2_Rule.reading
  (art58_2_individualNormalFineMinYuan, art58_2_individualNormalFineMaxYuan,
   art58_2_individualSeriousFineMinYuan, art58_2_individualSeriousFineMaxYuan,
   art58_2_unitFineMinYuan, art58_2_unitFineMaxYuan)

theorem art58_2_tier_iff (v u s : FactStatus) :
    (art58_2_individualNormalApplies v u s = .established ↔
      v = .established ∧ u = .negated ∧ s = .negated) ∧
    (art58_2_individualSeriousApplies v u s = .established ↔
      v = .established ∧ u = .negated ∧ s = .established) ∧
    (art58_2_unitApplies v u = .established ↔
      v = .established ∧ u = .established) := by
  cases v <;> cases u <;> cases s <;> decide

/-- 个人严重/一般档互斥；单位档与个人档互斥。 -/
theorem art58_2_tiers_exclusive (v u s : FactStatus) :
    ¬ (art58_2_individualNormalApplies v u s = .established ∧
       art58_2_individualSeriousApplies v u s = .established) ∧
    ¬ (art58_2_individualNormalApplies v u s = .established ∧
       art58_2_unitApplies v u = .established) ∧
    ¬ (art58_2_individualSeriousApplies v u s = .established ∧
       art58_2_unitApplies v u = .established) := by
  cases v <;> cases u <;> cases s <;> decide

/-- 金额边界：个人一般与严重档在20000元重叠，单位档下限50000元与个人严重档上限相接。 -/
theorem art58_2_amount_boundaries (yuan : Nat) :
    (art58_2_individualNormalFineInRange yuan = true ↔ 5000 ≤ yuan ∧ yuan ≤ 20000) ∧
    (art58_2_individualSeriousFineInRange yuan = true ↔ 20000 ≤ yuan ∧ yuan ≤ 50000) ∧
    (art58_2_unitFineInRange yuan = true ↔ 50000 ≤ yuan ∧ yuan ≤ 200000) := by
  simp [art58_2_individualNormalFineInRange, art58_2_individualSeriousFineInRange,
    art58_2_unitFineInRange]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

example :
    art58_2_individualNormalFineInRange 4999 = false ∧
    art58_2_individualNormalFineInRange 5000 = true ∧
    art58_2_individualNormalFineInRange 20000 = true ∧
    art58_2_individualNormalFineInRange 20001 = false ∧
    art58_2_individualSeriousFineInRange 19999 = false ∧
    art58_2_individualSeriousFineInRange 20000 = true ∧
    art58_2_individualSeriousFineInRange 50000 = true ∧
    art58_2_individualSeriousFineInRange 50001 = false ∧
    art58_2_unitFineInRange 49999 = false ∧
    art58_2_unitFineInRange 50000 = true ∧
    art58_2_unitFineInRange 200000 = true ∧
    art58_2_unitFineInRange 200001 = false := by
  decide

/-- 责令停止/恢复原状随违规成立而触发，不以罚款档已确定为前提。 -/
theorem art58_2_stopRestore_iff (v : FactStatus) :
    art58_2_stopRestoreApplies v = .established ↔ v = .established := by
  cases v <;> decide

/-! ## 第58条第3款：工具收缴 -/

@[legal_source] def art58_3_Source : LawSource.SourceText where
  provision := ⟨.registered "cn_02_050", "2022-01-01", 58, "3"⟩
  quotation := "有违反本法第三十四条第二款、第三十九条第二款或者第四十一条规定行为之一的，还可以收缴用于实施违反陆地国界及边境管理行为的工具。"

/-- 本款适用于第34条第2款、第39条第2款或第41条任一违规。 -/
@[legal_model] def art58_3_trigger
    (violation34_2 violation39_2 violation41 : FactStatus) : FactStatus :=
  violation34_2.or (violation39_2.or violation41)

/-- “还可以收缴”表示裁量权限：违规成立且工具被用于实施该违规行为时，收缴权限成立；是否实际收缴不由本款强制确定。 -/
@[legal_model] def toolConfiscationMayApply
    (trigger toolUsedForViolation : FactStatus) : FactStatus :=
  trigger.and toolUsedForViolation

@[legal_model] def art58_3_Rule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.mk
    { source := art58_3_Source
      methods := [.literal]
      conclusion := "第34条第2款、第39条第2款或第41条任一违规成立，且工具用于实施违反陆地国界及边境管理行为的，可以收缴该工具。"
      scopeNote := "“还可以”是裁量权限而非义务；本模型只判断收缴权限触发条件，不判断收缴决定。"
      assumptions := ["toolUsedForViolation 指向同一次违规行为所使用的工具。"]
      externalFacts := ["相关违规是否成立", "工具是否用于实施违反陆地国界及边境管理行为"] }
    (fun v34 v39 v41 tool => toolConfiscationMayApply (art58_3_trigger v34 v39 v41) tool)

theorem art58_3_trigger_iff (v34 v39 v41 : FactStatus) :
    art58_3_trigger v34 v39 v41 = .established ↔
      v34 = .established ∨ v39 = .established ∨ v41 = .established := by
  cases v34 <;> cases v39 <;> cases v41 <;> decide

theorem toolConfiscationMayApply_iff (trigger tool : FactStatus) :
    toolConfiscationMayApply trigger tool = .established ↔
      trigger = .established ∧ tool = .established := by
  simp only [toolConfiscationMayApply, FactStatus.and_eq_established_iff]

/-- 无违规则无收缴权限触发；有违规但工具用途未核定时，权限待定。 -/
theorem toolConfiscation_boundary (tool : FactStatus) :
    toolConfiscationMayApply .negated tool = .negated ∧
    toolConfiscationMayApply .established .undetermined = .undetermined := by
  cases tool <;> decide

/-- 界河违规成立时，其他违规事实不影响两款触发，权限状态随工具事实变化。 -/
theorem riverEntry_synthesis (e a r i v39 v41 tool : FactStatus)
    (h : boundaryRiverEntryViolation e a r i = .established) :
    let v34 := boundaryRiverEntryViolation e a r i
    art57_2_trigger v34 v41 = .established ∧
    art58_3_trigger v34 v39 v41 = .established ∧
    toolConfiscationMayApply (art58_3_trigger v34 v39 v41) tool = tool := by
  dsimp only
  rw [h]
  cases tool <;> exact ⟨rfl, rfl, rfl⟩

-- 合成对照：同一未经批准的界河进入行为可同时触发第57条第2款与第58条第3款；收缴仍取决于工具事实。
example :
    let v34 := boundaryRiverEntryViolation .established .negated .established .established
    let v41 := (FactStatus.negated)
    art57_2_trigger v34 v41 = .established ∧
    art58_3_trigger v34 .negated v41 = .established ∧
    toolConfiscationMayApply (art58_3_trigger v34 .negated v41) .established = .established ∧
    toolConfiscationMayApply (art58_3_trigger v34 .negated v41) .negated = .negated := by
  decide

/-- 第40条违规触发停止与恢复，罚款档取决于主体与情节；第57条第2款另查其触发事实。 -/
theorem construction_synthesis (n b a u s v34 v41 : FactStatus)
    (h : unauthorizedConstruction n b a = .established) :
    let v40 := unauthorizedConstruction n b a
    art58_2_stopRestoreApplies v40 = .established ∧
    art58_2_individualNormalApplies v40 u s = u.not.and s.not ∧
    art58_2_individualSeriousApplies v40 u s = u.not.and s ∧
    art58_2_unitApplies v40 u = u ∧
    art57_2_trigger v34 v41 = v34.or v41 := by
  dsimp only
  rw [h]
  cases u <;> cases s <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- 合成对照：近边无批永久性建筑（个人、非严重）触发责令停止/恢复原状与一般罚款档，第34条第2款与第41条违规均否定时不触发第57条第2款。
example :
    let v40 := unauthorizedConstruction .established .established .negated
    art58_2_stopRestoreApplies v40 = .established ∧
    art58_2_individualNormalApplies v40 .negated .negated = .established ∧
    art58_2_individualSeriousApplies v40 .negated .negated = .negated ∧
    art58_2_unitApplies v40 .negated = .negated ∧
    art57_2_trigger .negated .negated = .negated := by
  decide

/-- 地点在法定地域外即排除本款违规。地点未定时，其他必要条件已否定则排除，否则待定。 -/
theorem suspiciousItem_location_boundary (p s t d : FactStatus) :
    suspiciousItemViolation p .negated s t d = .negated ∧
    suspiciousItemViolation p .undetermined s t d =
      (if p = .negated ∨ s = .negated ∨ (t = .established ∧ d = .negated)
       then .negated else .undetermined) := by
  cases p <;> cases s <;> cases t <;> cases d <;> decide

/-- 其他违规事由均否定时，两款触发状态均与拾物违规一致，收缴权限还取决于工具用途。 -/
theorem suspiciousItem_synthesis (p loc s t d tool : FactStatus) :
    let item := suspiciousItemViolation p loc s t d
    let v41 := art41Violation .negated item
    art57_2_trigger .negated v41 = item ∧
    art58_3_trigger .negated .negated v41 = item ∧
    toolConfiscationMayApply (art58_3_trigger .negated .negated v41) tool = item.and tool := by
  dsimp only
  cases suspiciousItemViolation p loc s t d <;> exact ⟨rfl, rfl, rfl⟩

-- 远离陆地国界的内陆湖泊拾物，未及时上交且未擅自处理。对照仅将地点改为未核定。
example :
    let outside := suspiciousItemViolation .established .negated .established .negated .negated
    let unknown := suspiciousItemViolation .established .undetermined .established .negated .negated
    outside = .negated ∧ unknown = .undetermined ∧
    art57_2_trigger .negated (art41Violation .negated outside) = .negated ∧
    art57_2_trigger .negated (art41Violation .negated unknown) = .undetermined ∧
    toolConfiscationMayApply (art58_3_trigger .negated .negated (art41Violation .negated outside))
      .established = .negated ∧
    toolConfiscationMayApply (art58_3_trigger .negated .negated (art41Violation .negated unknown))
      .established = .undetermined := by decide

end CnLaw.Semantics.LandBorders.BorderViolations
