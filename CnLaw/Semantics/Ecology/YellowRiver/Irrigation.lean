import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国黄河保护法（2022-10-30 通过，2023-04-01 施行）
生态环境部 https://www.mee.gov.cn/ywgz/fgbz/fl/202210/t20221030_998324.shtml

第55条第1款末句的禁令 → 第116条执法主体、限期整改、罚款与吊证。
同一次取用行为，金额以分计。仅核对条文规定的后果，不作个案处罚决定。
-/

namespace CnLaw.Semantics.YellowRiver.Irrigation
open CnLaw CnLaw.Organization

@[legal_source] def art55p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_022", "2022-10-30", 55, "1"⟩
  quotation := "黄河流域县级以上地方人民政府应当组织发展高效节水农业，加强农业节水设施和农业用水计量设施建设，选育推广低耗水、高耐旱农作物，降低农业耗水量。禁止取用深层地下水用于农业灌溉。"

/-- 三个事实分别为黄河流域内、实际取用深层地下水、该水用于农业灌溉。 -/
@[legal_model] def ban : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art55p1
     methods := [.literal]
     conclusion := "末句按水源和用途共同限定禁令，首句政府组织职责不限制取用主体。"
     scopeNote := "只判断黄河流域内该项取用，不推论其他取水合法。"
     externalFacts := ["流域归属按本法第2条核定，水层、实际取用和用途须查明。"] },
   fun basin deep irrigation => (basin.and deep).and irrigation⟩

/-- 任一要件被否定即排除该禁令，缺证本身不排除。 -/
theorem ban_iff (b d i : FactStatus) :
    (ban.expected b d i = .established ↔
      b = .established ∧ d = .established ∧ i = .established) ∧
    (ban.expected b d i = .negated ↔
      b = .negated ∨ d = .negated ∨ i = .negated) := by
  cases b <;> cases d <;> cases i <;> decide

@[legal_source] def art116 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_022", "2022-10-30", 116, "1"⟩
  quotation := "违反本法规定，黄河流域农业灌溉取用深层地下水的，由县级以上地方人民政府水行政主管部门或者黄河流域管理机构及其所属管理机构责令限期整改，可以处十万元以下罚款；情节严重的，处十万元以上五十万元以下罚款，吊销取水许可证。"

/-- 本条列举的执法机关类别。 -/
@[legal_model, legal_non_action] inductive Authority where
  | localWater -- 县级以上地方人民政府水行政主管部门
  | basin -- 黄河流域管理机构
  | subordinate -- 该流域管理机构所属管理机构
  deriving DecidableEq

@[legal_model] def authorities : LegalModel (List Authority) :=
  ⟨{ source := art116
     methods := [.literal]
     conclusion := "或者连接地方与流域两侧，流域一侧包括所属管理机构。"
     scopeNote := "仅列机关类型，不分配具体案件管辖。" },
   [.localWater, .basin, .subordinate]⟩

@[legal_model] def authorityMapping : LegalModel.EnumerationMapping authorities :=
  { entries := [("县级以上地方人民政府水行政主管部门", [.localWater]),
                ("黄河流域管理机构及其所属管理机构", [.basin, .subordinate])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 只检验候选罚款。none 表示不处罚款，some 0 表示提出零金额。
严重性未定时，仅两档共同接受或共同排除的方案能确定。 -/
@[legal_model] def fine : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := art116
     methods := [.literal]
     conclusion := "可以处保留不罚款选项，严重档必须罚款。以上、以下均含本数。"
     scopeNote := "已触及本条时的金额检验，不从罚款推定是否吊证。"
     assumptions := ["实际罚款为正整数分，未设额外法定最低额。"]
     externalFacts := ["情节严重须另行认定。"] },
   fun serious proposed =>
     let ordinary := match proposed with
       | none => true
       | some n => decide (0 < n ∧ n ≤ 10000000)
     let aggravated := match proposed with
       | none => false
       | some n => decide (10000000 ≤ n ∧ n ≤ 50000000)
     match serious with
     | .negated => .ofBool ordinary
     | .established => .ofBool aggravated
     | .undetermined =>
       if ordinary == aggravated then .ofBool ordinary else .undetermined⟩

/-- 两档的全部正金额边界，包括对零金额的排除。 -/
theorem bands_iff (n : Nat) :
    (fine.expected .negated (some n) = .established ↔ 0 < n ∧ n ≤ 10000000) ∧
    (fine.expected .established (some n) = .established ↔
      10000000 ≤ n ∧ n ≤ 50000000) := by
  by_cases lo : 0 < n ∧ n ≤ 10000000 <;>
    by_cases hi : 10000000 ≤ n ∧ n ≤ 50000000 <;>
    simp [fine, -Bool.decide_and, lo, hi, FactStatus.ofBool] <;> omega

/-- 十万元是唯一共用金额。严重性未核时，超出两档或零金额均可排除。 -/
theorem pending_iff (n : Nat) :
    (fine.expected .undetermined (some n) = .established ↔ n = 10000000) ∧
    (fine.expected .undetermined (some n) = .negated ↔ n = 0 ∨ 50000000 < n) := by
  by_cases lo : 0 < n ∧ n ≤ 10000000 <;>
    by_cases hi : 10000000 ≤ n ∧ n ≤ 50000000 <;>
    simp [fine, -Bool.decide_and, lo, hi, FactStatus.ofBool] <;> omega

/-- 三项分别检验本条是否要求限期整改、是否接受候选罚款、是否要求吊证。
否定表示本条不支持该项。 -/
@[legal_model] structure Effects where
  rectify : FactStatus
  fineAccepted : FactStatus
  revoke : FactStatus
  deriving DecidableEq

@[legal_model] def response :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat → Effects) :=
  ⟨{ source := art116
     supporting := [⟨art55p1, .relatedProvision, "同版第55条第1款末句规定取用禁令。"⟩]
     methods := [.literal]
     conclusion := "限期整改针对违法取用，严重时改用必罚档并吊证，未以逾期未整改为前提。"
     scopeNote := "按本条所列机关的规范后果核对，不判断有无可吊销的证件或一般减免事由。"
     externalFacts := ["前三项同禁令，第四项为情节严重，第五项为拟处罚款。"] },
   fun b d i serious proposed =>
     let violation := ban.expected b d i
     ⟨violation, violation.and (fine.expected serious proposed), violation.and serious⟩⟩

/-- 吊证比整改多一个严重性条件。 -/
theorem orders_iff (b d i s : FactStatus) (p : Option Nat) :
    let r := response.expected b d i s p
    (r.rectify = .established ↔ b = .established ∧ d = .established ∧ i = .established) ∧
    (r.revoke = .established ↔ r.rectify = .established ∧ s = .established) :=
  ⟨(ban_iff b d i).1, FactStatus.and_eq_established_iff _ _⟩

/-- 不罚款仅在已确认违法且已排除严重时，才是本条确定可选的方案。 -/
theorem omission_iff (b d i s : FactStatus) :
    (response.expected b d i s none).fineAccepted = .established ↔
      (b = .established ∧ d = .established ∧ i = .established) ∧ s = .negated := by
  change (FactStatus.and (ban.expected b d i) (fine.expected s none)) = _ ↔ _
  rw [FactStatus.and_eq_established_iff, (ban_iff b d i).1]
  cases s <;> simp [fine, FactStatus.ofBool]

/-- 金额落在相应区间仍须核实全部取用要件。 -/
theorem proposed_iff (b d i s : FactStatus) (n : Nat) :
    (response.expected b d i s (some n)).fineAccepted = .established ↔
      (b = .established ∧ d = .established ∧ i = .established) ∧
      match s with
      | .negated => 0 < n ∧ n ≤ 10000000
      | .established => 10000000 ≤ n ∧ n ≤ 50000000
      | .undetermined => n = 10000000 := by
  change (FactStatus.and (ban.expected b d i) (fine.expected s (some n))) = _ ↔ _
  rw [FactStatus.and_eq_established_iff, (ban_iff b d i).1]
  cases s <;> simp only [(bands_iff n).1, (bands_iff n).2, (pending_iff n).1]

/-- 对任意严重性，十万元均满足金额条件，吊证要求仍随严重性变化。 -/
theorem shared_endpoint (s : FactStatus) :
    response.expected .established .established .established s (some 10000000) =
      ⟨.established, .established, s⟩ := by
  cases s <;> decide

example : ban.expected .established .undetermined .established = .undetermined ∧
    ban.expected .established .established .negated = .negated := by decide

example : fine.expected .negated (some 0) = .negated ∧
    fine.expected .negated (some 1) = .established ∧
    fine.expected .established (some 9999999) = .negated ∧
    fine.expected .negated (some 10000001) = .negated ∧
    fine.expected .established (some 50000000) = .established ∧
    fine.expected .established (some 50000001) = .negated := by decide

example : response.expected .established .established .established .undetermined none =
    ⟨.established, .undetermined, .undetermined⟩ := by decide


/-! ## NormVerify 逐条原文—规则机器对照投影（第55、116条） -/

/-- 第55条第1款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt55p1aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt55p1aScope : LegalModel (List NvArt55p1aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 55) "1"
    "黄河流域县级以上地方人民政府应当组织发展高效节水农业，加强农业节水设施和农业用水计量设施建设，选育推广低耗水、高耐旱农作物，降低农业耗水量。").literalModel
    "对应第55条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt55p1aMapping : LegalModel.EnumerationMapping nvArt55p1aScope :=
  nvArt55p1aScope.mapSingle "黄河流域县级以上地方人民政府应当组织发展高效节水农业，加强农业节水设施和农业用水计量设施建设，选育推广低耗水、高耐旱农作物，降低农业耗水量。"

@[norm_projection] def nvArt55p1aProjection :
    LegalModel.EnumerationProjection nvArt55p1aScope :=
  nvArt55p1aMapping.statement .duty "黄河流域县级以上地方人民政府"
    (decode := nvArt55p1aMapping.decodeExact
      "组织发展高效节水农业，加强农业节水设施和农业用水计量设施建设，选育推广低耗水、高耐旱农作物，降低农业耗水量"
      "黄河流域县级以上地方人民政府应当组织发展高效节水农业，加强农业节水设施和农业用水计量设施建设，选育推广低耗水、高耐旱农作物，降低农业耗水量。")
    (territorialScope := some "黄河流域县级以上行政区域")

/-- 第55条第1款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt55p1bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt55p1bScope : LegalModel (List NvArt55p1bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 55) "1"
    "禁止取用深层地下水用于农业灌溉。").literalModel
    "对应第55条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt55p1bMapping : LegalModel.EnumerationMapping nvArt55p1bScope :=
  nvArt55p1bScope.mapSingle "禁止取用深层地下水用于农业灌溉。"

@[norm_projection] def nvArt55p1bProjection :
    LegalModel.EnumerationProjection nvArt55p1bScope :=
  nvArt55p1bMapping.statement .prohibition "任何单位或个人"
    (decode := nvArt55p1bMapping.decodeExact
      "禁止取用深层地下水用于农业灌溉"
      "禁止取用深层地下水用于农业灌溉。")
    (territorialScope := some "黄河流域")

/-- 第55条第2款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt55p2aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt55p2aScope : LegalModel (List NvArt55p2aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 55) "2"
    "黄河流域工业企业应当优先使用国家鼓励的节水工艺、技术和装备。").literalModel
    "对应第55条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt55p2aMapping : LegalModel.EnumerationMapping nvArt55p2aScope :=
  nvArt55p2aScope.mapSingle "黄河流域工业企业应当优先使用国家鼓励的节水工艺、技术和装备。"

@[norm_projection] def nvArt55p2aProjection :
    LegalModel.EnumerationProjection nvArt55p2aScope :=
  nvArt55p2aMapping.statement .duty "黄河流域工业企业"
    (decode := nvArt55p2aMapping.decodeExact
      "优先使用国家鼓励的节水工艺、技术和装备"
      "黄河流域工业企业应当优先使用国家鼓励的节水工艺、技术和装备。")
    (territorialScope := some "黄河流域")

/-- 第55条第2款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt55p2bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt55p2bScope : LegalModel (List NvArt55p2bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 55) "2"
    "国家鼓励的工业节水工艺、技术和装备目录由国务院工业和信息化主管部门会同国务院有关部门制定并发布。").literalModel
    "对应第55条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt55p2bMapping : LegalModel.EnumerationMapping nvArt55p2bScope :=
  nvArt55p2bScope.mapSingle "国家鼓励的工业节水工艺、技术和装备目录由国务院工业和信息化主管部门会同国务院有关部门制定并发布。"

@[norm_projection] def nvArt55p2bProjection :
    LegalModel.EnumerationProjection nvArt55p2bScope :=
  nvArt55p2bMapping.statement .authority "国务院工业和信息化主管部门会同国务院有关部门"
    (decode := nvArt55p2bMapping.decodeExact
      "制定并发布国家鼓励的工业节水工艺、技术和装备目录"
      "国家鼓励的工业节水工艺、技术和装备目录由国务院工业和信息化主管部门会同国务院有关部门制定并发布。")
    (territorialScope := some "全国")

/-- 第55条第3款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt55p3aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt55p3aScope : LegalModel (List NvArt55p3aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 55) "3"
    "黄河流域县级以上地方人民政府应当组织推广应用先进适用的节水工艺、技术、装备、产品和材料，推进工业废水资源化利用，支持企业用水计量和节水技术改造，支持工业园区企业发展串联用水系统和循环用水系统，促进能源、化工、建材等高耗水产业节水。").literalModel
    "对应第55条第3款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt55p3aMapping : LegalModel.EnumerationMapping nvArt55p3aScope :=
  nvArt55p3aScope.mapSingle "黄河流域县级以上地方人民政府应当组织推广应用先进适用的节水工艺、技术、装备、产品和材料，推进工业废水资源化利用，支持企业用水计量和节水技术改造，支持工业园区企业发展串联用水系统和循环用水系统，促进能源、化工、建材等高耗水产业节水。"

@[norm_projection] def nvArt55p3aProjection :
    LegalModel.EnumerationProjection nvArt55p3aScope :=
  nvArt55p3aMapping.statement .duty "黄河流域县级以上地方人民政府"
    (decode := nvArt55p3aMapping.decodeExact
      "组织推广应用先进适用的节水工艺、技术、装备、产品和材料，推进工业废水资源化利用，支持企业用水计量和节水技术改造，支持工业园区企业发展串联用水系统和循环用水系统，促进能源、化工、建材等高耗水产业节水"
      "黄河流域县级以上地方人民政府应当组织推广应用先进适用的节水工艺、技术、装备、产品和材料，推进工业废水资源化利用，支持企业用水计量和节水技术改造，支持工业园区企业发展串联用水系统和循环用水系统，促进能源、化工、建材等高耗水产业节水。")
    (territorialScope := some "黄河流域县级以上行政区域")

/-- 第55条第3款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt55p3bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt55p3bScope : LegalModel (List NvArt55p3bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 55) "3"
    "高耗水工业企业应当实施用水计量和节水技术改造。").literalModel
    "对应第55条第3款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt55p3bMapping : LegalModel.EnumerationMapping nvArt55p3bScope :=
  nvArt55p3bScope.mapSingle "高耗水工业企业应当实施用水计量和节水技术改造。"

@[norm_projection] def nvArt55p3bProjection :
    LegalModel.EnumerationProjection nvArt55p3bScope :=
  nvArt55p3bMapping.statement .duty "高耗水工业企业"
    (decode := nvArt55p3bMapping.decodeExact
      "实施用水计量和节水技术改造"
      "高耗水工业企业应当实施用水计量和节水技术改造。")
    (territorialScope := some "黄河流域")

/-- 第55条第4款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt55p4Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt55p4Scope : LegalModel (List NvArt55p4Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 55) "4"
    "黄河流域县级以上地方人民政府应当组织实施城乡老旧供水设施和管网改造，推广普及节水型器具，开展公共机构节水技术改造，控制高耗水服务业用水，完善农村集中供水和节水配套设施。").literalModel
    "对应第55条第4款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt55p4Mapping : LegalModel.EnumerationMapping nvArt55p4Scope :=
  nvArt55p4Scope.mapSingle "黄河流域县级以上地方人民政府应当组织实施城乡老旧供水设施和管网改造，推广普及节水型器具，开展公共机构节水技术改造，控制高耗水服务业用水，完善农村集中供水和节水配套设施。"

@[norm_projection] def nvArt55p4Projection :
    LegalModel.EnumerationProjection nvArt55p4Scope :=
  nvArt55p4Mapping.statement .duty "黄河流域县级以上地方人民政府"
    (decode := nvArt55p4Mapping.decodeExact
      "组织实施城乡老旧供水设施和管网改造，推广普及节水型器具，开展公共机构节水技术改造，控制高耗水服务业用水，完善农村集中供水和节水配套设施"
      "黄河流域县级以上地方人民政府应当组织实施城乡老旧供水设施和管网改造，推广普及节水型器具，开展公共机构节水技术改造，控制高耗水服务业用水，完善农村集中供水和节水配套设施。")
    (territorialScope := some "黄河流域县级以上行政区域")

/-- 第55条第5款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt55p5Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt55p5Scope : LegalModel (List NvArt55p5Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 55) "5"
    "黄河流域县级以上地方人民政府及其有关部门应当加强节水宣传教育和科学普及，提高公众节水意识，营造良好节水氛围。").literalModel
    "对应第55条第5款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt55p5Mapping : LegalModel.EnumerationMapping nvArt55p5Scope :=
  nvArt55p5Scope.mapSingle "黄河流域县级以上地方人民政府及其有关部门应当加强节水宣传教育和科学普及，提高公众节水意识，营造良好节水氛围。"

@[norm_projection] def nvArt55p5Projection :
    LegalModel.EnumerationProjection nvArt55p5Scope :=
  nvArt55p5Mapping.statement .duty "黄河流域县级以上地方人民政府及其有关部门"
    (decode := nvArt55p5Mapping.decodeExact
      "加强节水宣传教育和科学普及，提高公众节水意识，营造良好节水氛围"
      "黄河流域县级以上地方人民政府及其有关部门应当加强节水宣传教育和科学普及，提高公众节水意识，营造良好节水氛围。")
    (territorialScope := some "黄河流域县级以上行政区域")

/-- 第116条第1款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt116p1Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt116p1Scope : LegalModel (List NvArt116p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 116) "1"
    "违反本法规定，黄河流域农业灌溉取用深层地下水的，由县级以上地方人民政府水行政主管部门或者黄河流域管理机构及其所属管理机构责令限期整改，可以处十万元以下罚款；情节严重的，处十万元以上五十万元以下罚款，吊销取水许可证。").literalModel
    "对应第116条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt116p1Mapping : LegalModel.EnumerationMapping nvArt116p1Scope :=
  nvArt116p1Scope.mapSingle "违反本法规定，黄河流域农业灌溉取用深层地下水的，由县级以上地方人民政府水行政主管部门或者黄河流域管理机构及其所属管理机构责令限期整改，可以处十万元以下罚款；情节严重的，处十万元以上五十万元以下罚款，吊销取水许可证。"

@[norm_projection] def nvArt116p1Projection :
    LegalModel.EnumerationProjection nvArt116p1Scope :=
  nvArt116p1Mapping.statement .penalty "县级以上地方人民政府水行政主管部门或者黄河流域管理机构及其所属管理机构"
    (decode := nvArt116p1Mapping.decodeExact
      "责令限期整改，可以处十万元以下罚款；情节严重的，处十万元以上五十万元以下罚款，吊销取水许可证"
      "违反本法规定，黄河流域农业灌溉取用深层地下水的，由县级以上地方人民政府水行政主管部门或者黄河流域管理机构及其所属管理机构责令限期整改，可以处十万元以下罚款；情节严重的，处十万元以上五十万元以下罚款，吊销取水许可证。")
    (prerequisites := ["违反本法规定，黄河流域农业灌溉取用深层地下水"])
    (quantityConstraint := some "可以处十万元以下罚款；情节严重的，处十万元以上五十万元以下罚款")

end CnLaw.Semantics.YellowRiver.Irrigation
