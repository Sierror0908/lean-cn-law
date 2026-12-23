import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国基本医疗卫生与健康促进法（2019-12-28 通过，2020-06-01 施行）
市场监管总局 https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_284ca04787a946ecbb4161718dfd04f2.html

第39条第4款、第40条第3款的禁令 → 第100条列举范围 → 机构罚款（整数分）。
按已核定为医疗卫生机构的同一主体、同一待评价事项录入事实，不跨事项拼接。
仅核验单次罚款的法定区间，不判断数行为并罚、一般减免或人员处分。
-/

namespace CnLaw.Semantics.BasicHealthcare
open CnLaw CnLaw.Organization

@[legal_source] def art39p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_071", "2019-12-28", 39, "4"⟩
  quotation := "医疗卫生机构不得对外出租、承包医疗科室。非营利性医疗卫生机构不得向出资人、举办者分配或者变相分配收益。"

/-- 两类科室行为各自足够，不要求主体非营利。 -/
@[legal_model] def departmentBan : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art39p4
     methods := [.literal]
     conclusion := "第一句以医疗卫生机构为主体，对外出租和承包任一成立即触及禁令。"
     scopeNote := "只看医疗科室，不推及普通房屋租赁。"
     externalFacts := ["对外出租、承包医疗科室分别认定。"] }, FactStatus.or⟩

@[legal_auxiliary "三值析取的通用逻辑等价，供各项独立使用"]
private theorem or_established (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

theorem department_iff (lease contract : FactStatus) :
    departmentBan.expected lease contract = .established ↔
      lease = .established ∨ contract = .established := or_established lease contract

/-- 第39条第4款所列收益接收者的两种身份，同一人可以兼具。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | investor  -- 出资人
  | organizer  -- 举办者
  deriving DecidableEq

@[legal_model] def recipients : LegalModel (List Recipient) :=
  ⟨{ source := art39p4
     methods := [.literal]
     conclusion := "列举两类受益人，无须兼具两种身份。"
     scopeNote := "仅就非营利性医疗卫生机构的收益分配核对身份。" },
   [.investor, .organizer]⟩

@[legal_model] def recipientMapping : LegalModel.EnumerationMapping recipients where
  entries := [("出资人", [.investor]), ("举办者", [.organizer])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 受益人身份与收益分配方式均针对同一笔给付。 -/
@[legal_model] def distributionBan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art39p4
     methods := [.literal]
     conclusion := "第二句限非营利主体，受益人两类择一，直接与变相分配任选其一即足。"
     scopeNote := "不以付款本身推定属于收益分配。"
     externalFacts := ["非营利属性、收款人是否为出资人或举办者、直接或变相分配收益。"] },
   fun nonprofit investor organizer direct disguised =>
     nonprofit.and ((investor.or organizer).and (direct.or disguised))⟩

theorem distribution_iff (n i o d v : FactStatus) :
    distributionBan.expected n i o d v = .established ↔
      n = .established ∧ (i = .established ∨ o = .established) ∧
        (d = .established ∨ v = .established) := by
  change (n.and ((i.or o).and (d.or v))) = _ ↔ _
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  exact and_congr_right fun _ => and_congr (or_established i o) (or_established d v)

@[legal_source] def art40p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_071", "2019-12-28", 40, "3"⟩
  quotation := "政府举办的医疗卫生机构不得与其他组织投资设立非独立法人资格的医疗卫生机构，不得与社会资本合作举办营利性医疗卫生机构。"

/-- 保留两项禁令各自的成立状态，以便逐项对照罚则。 -/
@[legal_model] def cooperationBan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art40p3
     methods := [.literal]
     conclusion := "两项共用政府举办的主体限制，前项看新机构法人资格，后项看合作方与营利性质。"
     scopeNote := "前项的独立性指新设机构，不指举办方。"
     externalFacts := ["政府举办、与其他组织投资设立医疗卫生机构、新机构有独立法人资格、与社会资本合作举办营利性医疗卫生机构。"] },
   fun government joint independent forProfit =>
     (government.and (joint.and independent.not), government.and forProfit)⟩

theorem cooperation_iff (g j i p : FactStatus) :
    ((cooperationBan.expected g j i p).1 = .established ↔
      g = .established ∧ j = .established ∧ i = .negated) ∧
    ((cooperationBan.expected g j i p).2 = .established ↔
      g = .established ∧ p = .established) := by
  cases g <;> cases j <;> cases i <;> cases p <;> decide

@[legal_source] def art100 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_071", "2019-12-28", 100, "1"⟩
  quotation := "违反本法规定，有下列行为之一的，由县级以上人民政府卫生健康主管部门责令改正，没收违法所得，并处违法所得二倍以上十倍以下的罚款，违法所得不足一万元的，按一万元计算；对直接负责的主管人员和其他直接责任人员依法给予处分：\n（一）政府举办的医疗卫生机构与其他组织投资设立非独立法人资格的医疗卫生机构；\n（二）医疗卫生机构对外出租、承包医疗科室；\n（三）非营利性医疗卫生机构向出资人、举办者分配或者变相分配收益。"

/-- 第100条三项中的行为，主体和对象条件在下方分别核定。 -/
@[legal_model, legal_action] inductive Act where
  | jointInvestment  -- 与其他组织投资设立医疗卫生机构
  | leaseDepartment  -- 对外出租医疗科室
  | contractDepartment  -- 对外承包医疗科室
  | distribute  -- 分配收益
  | disguisedDistribution  -- 变相分配收益
  deriving DecidableEq

@[legal_model] def acts : LegalModel (List Act) :=
  ⟨{ source := art100
     methods := [.literal]
     conclusion := "第一项一种行为，第二、三项各含两种可分别成立的方式。"
     scopeNote := "动作分类不代替各项的主体和对象条件。" },
   [.jointInvestment, .leaseDepartment, .contractDepartment, .distribute, .disguisedDistribution]⟩

@[legal_model] def actMapping : LegalModel.EnumerationMapping acts where
  entries := [("投资设立", [.jointInvestment]), ("对外出租", [.leaseDepartment]),
    ("承包医疗科室", [.contractDepartment]), ("分配", [.distribute]), ("变相分配", [.disguisedDistribution])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def concepts : LegalModel (Act → List Shared.ActionVocabulary.Action) :=
  ⟨acts.reading, fun
    | .jointInvestment => [.invest, .establish]
    | .leaseDepartment => [.leaseOut]
    | .contractDepartment => [.contractOut]
    | .distribute | .disguisedDistribution => [.distribute]⟩

/-- 出资人、举办者均指本次收益接收者相对于分配机构的身份。 -/
@[legal_model] structure Facts where
  occurred : Act → FactStatus
  government : FactStatus
  independent : FactStatus
  forProfitCooperation : FactStatus
  nonprofit : FactStatus
  recipient : Recipient → FactStatus

@[legal_model] def trigger : LegalModel (Facts → FactStatus) :=
  ⟨{ source := art100
     methods := [.literal]
     supporting := [⟨art39p4, .relatedProvision, "第二项和第三项的禁止规范。"⟩,
       ⟨art40p3, .relatedProvision, "第一项仅对应前一禁令。"⟩]
     conclusion := "有一项成立即进入本条；仅与社会资本合作营利不能替代第一项。"
     scopeNote := "否定仅排除本条三项，不推断行为合法。"
     externalFacts := ["同一事项的主体、行为、受益人身份及新设机构独立法人资格。"] },
   fun f =>
     let a := f.occurred
     let first := (cooperationBan.expected f.government (a .jointInvestment)
       f.independent f.forProfitCooperation).1
     let second := departmentBan.expected (a .leaseDepartment) (a .contractDepartment)
     let third := distributionBan.expected f.nonprofit (f.recipient .investor) (f.recipient .organizer)
       (a .distribute) (a .disguisedDistribution)
     first.or (second.or third)⟩

/-- 任一完整构成即可触发，不要求其余各项均已查明。 -/
theorem trigger_iff (f : Facts) :
    trigger.expected f = .established ↔
      (f.government = .established ∧ f.occurred .jointInvestment = .established ∧
        f.independent = .negated) ∨
      (f.occurred .leaseDepartment = .established ∨ f.occurred .contractDepartment = .established) ∨
      (f.nonprofit = .established ∧
        (f.recipient .investor = .established ∨ f.recipient .organizer = .established) ∧
        (f.occurred .distribute = .established ∨ f.occurred .disguisedDistribution = .established)) := by
  simp only [trigger, or_established, (cooperation_iff _ _ _ _).1, department_iff, distribution_iff]

/-- 三项逐一排除才排除本条。证据不足不能充作否定。 -/
theorem excluded_iff (f : Facts) :
    trigger.expected f = .negated ↔
      (cooperationBan.expected f.government (f.occurred .jointInvestment)
        f.independent f.forProfitCooperation).1 = .negated ∧
      departmentBan.expected (f.occurred .leaseDepartment) (f.occurred .contractDepartment) = .negated ∧
      distributionBan.expected f.nonprofit (f.recipient .investor) (f.recipient .organizer) (f.occurred .distribute)
        (f.occurred .disguisedDistribution) = .negated := by
  simp only [trigger, FactStatus.or_eq_negated_iff]

/-- 单改第40条后项事实不会改变第100条入口。 -/
theorem cooperation_invariant (f : Facts) (p : FactStatus) :
    trigger.expected { f with forProfitCooperation := p } = trigger.expected f := by rfl

/-- 无法核定所得或尚不能确认适用时不报金额。适用状态由 trigger 单独保留。 -/
@[legal_model] def fine : LegalModel (Facts → Option Nat → Option (Nat × Nat)) :=
  ⟨{ source := art100
     methods := [.literal]
     supporting := trigger.reading.supporting
     conclusion := "不足一万元只抬高罚款基数，二倍、十倍均含端点。"
     scopeNote := "仅计算并处罚款上下限，不改变没收所得额。已核定零分与未知区分。"
     externalFacts := ["第100条构成事实及违法所得（分）。"] },
   fun f income => if trigger.expected f = .established then
     income.map fun n => (2 * max 1000000 n, 10 * max 1000000 n)
   else none⟩

theorem withheld_iff (f : Facts) (income : Option Nat) :
    fine.expected f income = none ↔ trigger.expected f ≠ .established ∨ income = none := by
  simp only [fine]
  split <;> simp_all

theorem floor_band (f : Facts) (h : trigger.expected f = .established)
    (n : Nat) (hn : n ≤ 1000000) :
    fine.expected f (some n) = some (2000000, 10000000) := by
  simp [fine, h, Nat.max_eq_left hn]

theorem proportional_band (f : Facts) (h : trigger.expected f = .established)
    (n : Nat) (hn : 1000000 ≤ n) :
    fine.expected f (some n) = some (2 * n, 10 * n) := by
  simp [fine, h, Nat.max_eq_right hn]

/-- 所得增加不会降低任一端点，且每个已核定数额均有可取的正额罚款。 -/
theorem ordered_bands (f : Facts) (h : trigger.expected f = .established)
    (n m : Nat) (hn : n ≤ m) :
    ∃ l u l' u', fine.expected f (some n) = some (l, u) ∧
      fine.expected f (some m) = some (l', u') ∧
      0 < l ∧ l ≤ u ∧ l ≤ l' ∧ u ≤ u' := by
  simp only [fine, h, ite_true, Option.map_some, Option.some.injEq, Prod.mk.injEq]
  exact ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by omega⟩

-- 即使新机构独立，社会资本合作营利仍触及第40条后项，但未必进入第100条。
example :
    let f : Facts := ⟨fun | .jointInvestment => .established | _ => .negated,
      .established, .established, .established, .negated, fun _ => .negated⟩
    (cooperationBan.expected f.government .established f.independent f.forProfitCooperation).2 =
      .established ∧ trigger.expected f = .negated ∧
    trigger.expected { f with independent := .undetermined } = .undetermined ∧
    trigger.expected { f with independent := .negated } = .established := by decide

example :
    let f : Facts := ⟨fun | .disguisedDistribution => .established | _ => .negated,
      .negated, .undetermined, .negated, .established, fun | .investor => .negated | .organizer => .established⟩
    trigger.expected f = .established ∧
    trigger.expected { f with nonprofit := .negated } = .negated ∧
    trigger.expected { f with recipient := fun _ => .undetermined } = .undetermined := by decide

example :
    let f : Facts := ⟨fun | .contractDepartment => .established | _ => .undetermined,
      .undetermined, .undetermined, .undetermined, .negated, fun _ => .undetermined⟩
    fine.expected f none = none ∧
    fine.expected f (some 0) = some (2000000, 10000000) ∧
    fine.expected f (some 1) = some (2000000, 10000000) ∧
    fine.expected f (some 999999) = some (2000000, 10000000) ∧
    fine.expected f (some 1000000) = some (2000000, 10000000) ∧
    fine.expected f (some 1000001) = some (2000002, 10000010) := by decide


/-! ## NormVerify 逐条原文—规则机器对照投影（第39、40、100条） -/

/-- 第100条第1.1款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt100p1_1Item1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt100p1_1Item1Scope : LegalModel (List NvArt100p1_1Item1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_071", "2019-12-28"⟩ (.ordinary 100) "1.1"
    "（一）政府举办的医疗卫生机构与其他组织投资设立非独立法人资格的医疗卫生机构；").literalModel
    "对应第100条第1.1款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt100p1_1Item1Mapping : LegalModel.EnumerationMapping nvArt100p1_1Item1Scope :=
  nvArt100p1_1Item1Scope.mapSingle "（一）政府举办的医疗卫生机构与其他组织投资设立非独立法人资格的医疗卫生机构；"

/-- 第100条第1.2款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt100p1_2Item2Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt100p1_2Item2Scope : LegalModel (List NvArt100p1_2Item2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_071", "2019-12-28"⟩ (.ordinary 100) "1.2"
    "（二）医疗卫生机构对外出租、承包医疗科室；").literalModel
    "对应第100条第1.2款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt100p1_2Item2Mapping : LegalModel.EnumerationMapping nvArt100p1_2Item2Scope :=
  nvArt100p1_2Item2Scope.mapSingle "（二）医疗卫生机构对外出租、承包医疗科室；"

/-- 第100条第1.3款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt100p1_3Item3Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt100p1_3Item3Scope : LegalModel (List NvArt100p1_3Item3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_071", "2019-12-28"⟩ (.ordinary 100) "1.3"
    "（三）非营利性医疗卫生机构向出资人、举办者分配或者变相分配收益。").literalModel
    "对应第100条第1.3款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt100p1_3Item3Mapping : LegalModel.EnumerationMapping nvArt100p1_3Item3Scope :=
  nvArt100p1_3Item3Scope.mapSingle "（三）非营利性医疗卫生机构向出资人、举办者分配或者变相分配收益。"

/-- 第39条第1款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt39p1Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt39p1Scope : LegalModel (List NvArt39p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_071", "2019-12-28"⟩ (.ordinary 39) "1"
    "国家对医疗卫生机构实行分类管理。").literalModel
    "对应第39条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt39p1Mapping : LegalModel.EnumerationMapping nvArt39p1Scope :=
  nvArt39p1Scope.mapSingle "国家对医疗卫生机构实行分类管理。"

@[norm_projection] def nvArt39p1Projection :
    LegalModel.EnumerationProjection nvArt39p1Scope :=
  nvArt39p1Mapping.statement .other "国家"
    (decode := nvArt39p1Mapping.decodeExact
      "对医疗卫生机构实行分类管理"
      "国家对医疗卫生机构实行分类管理。")

/-- 第39条第2款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt39p2Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt39p2Scope : LegalModel (List NvArt39p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_071", "2019-12-28"⟩ (.ordinary 39) "2"
    "医疗卫生服务体系坚持以非营利性医疗卫生机构为主体、营利性医疗卫生机构为补充。政府举办非营利性医疗卫生机构，在基本医疗卫生事业中发挥主导作用，保障基本医疗卫生服务公平可及。").literalModel
    "对应第39条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt39p2Mapping : LegalModel.EnumerationMapping nvArt39p2Scope :=
  nvArt39p2Scope.mapSingle "医疗卫生服务体系坚持以非营利性医疗卫生机构为主体、营利性医疗卫生机构为补充。政府举办非营利性医疗卫生机构，在基本医疗卫生事业中发挥主导作用，保障基本医疗卫生服务公平可及。"

@[norm_projection] def nvArt39p2Projection :
    LegalModel.EnumerationProjection nvArt39p2Scope :=
  nvArt39p2Mapping.statement .purpose "医疗卫生服务体系"
    (decode := nvArt39p2Mapping.decodeExact
      "坚持以非营利性医疗卫生机构为主体、营利性医疗卫生机构为补充；政府举办非营利性医疗卫生机构，在基本医疗卫生事业中发挥主导作用，保障基本医疗卫生服务公平可及"
      "医疗卫生服务体系坚持以非营利性医疗卫生机构为主体、营利性医疗卫生机构为补充。政府举办非营利性医疗卫生机构，在基本医疗卫生事业中发挥主导作用，保障基本医疗卫生服务公平可及。")

/-- 第39条第3款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt39p3Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt39p3Scope : LegalModel (List NvArt39p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_071", "2019-12-28"⟩ (.ordinary 39) "3"
    "以政府资金、捐赠资产举办或者参与举办的医疗卫生机构不得设立为营利性医疗卫生机构。").literalModel
    "对应第39条第3款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt39p3Mapping : LegalModel.EnumerationMapping nvArt39p3Scope :=
  nvArt39p3Scope.mapSingle "以政府资金、捐赠资产举办或者参与举办的医疗卫生机构不得设立为营利性医疗卫生机构。"

@[norm_projection] def nvArt39p3Projection :
    LegalModel.EnumerationProjection nvArt39p3Scope :=
  nvArt39p3Mapping.statement .prohibition "以政府资金、捐赠资产举办或者参与举办的医疗卫生机构"
    (decode := nvArt39p3Mapping.decodeExact
      "不得设立为营利性医疗卫生机构"
      "以政府资金、捐赠资产举办或者参与举办的医疗卫生机构不得设立为营利性医疗卫生机构。")

/-- 第39条第4款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt39p4aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt39p4aScope : LegalModel (List NvArt39p4aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_071", "2019-12-28"⟩ (.ordinary 39) "4"
    "医疗卫生机构不得对外出租、承包医疗科室。").literalModel
    "对应第39条第4款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt39p4aMapping : LegalModel.EnumerationMapping nvArt39p4aScope :=
  nvArt39p4aScope.mapSingle "医疗卫生机构不得对外出租、承包医疗科室。"

@[norm_projection] def nvArt39p4aProjection :
    LegalModel.EnumerationProjection nvArt39p4aScope :=
  nvArt39p4aMapping.statement .prohibition "医疗卫生机构"
    (decode := nvArt39p4aMapping.decodeExact
      "不得对外出租、承包医疗科室"
      "医疗卫生机构不得对外出租、承包医疗科室。")

/-- 第39条第4款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt39p4bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt39p4bScope : LegalModel (List NvArt39p4bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_071", "2019-12-28"⟩ (.ordinary 39) "4"
    "非营利性医疗卫生机构不得向出资人、举办者分配或者变相分配收益。").literalModel
    "对应第39条第4款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt39p4bMapping : LegalModel.EnumerationMapping nvArt39p4bScope :=
  nvArt39p4bScope.mapSingle "非营利性医疗卫生机构不得向出资人、举办者分配或者变相分配收益。"

@[norm_projection] def nvArt39p4bProjection :
    LegalModel.EnumerationProjection nvArt39p4bScope :=
  nvArt39p4bMapping.statement .prohibition "非营利性医疗卫生机构"
    (decode := nvArt39p4bMapping.decodeExact
      "不得向出资人、举办者分配或者变相分配收益"
      "非营利性医疗卫生机构不得向出资人、举办者分配或者变相分配收益。")

/-- 第40条第1款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt40p1Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt40p1Scope : LegalModel (List NvArt40p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_071", "2019-12-28"⟩ (.ordinary 40) "1"
    "政府举办的医疗卫生机构应当坚持公益性质，所有收支均纳入预算管理，按照医疗卫生服务体系规划合理设置并控制规模。").literalModel
    "对应第40条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt40p1Mapping : LegalModel.EnumerationMapping nvArt40p1Scope :=
  nvArt40p1Scope.mapSingle "政府举办的医疗卫生机构应当坚持公益性质，所有收支均纳入预算管理，按照医疗卫生服务体系规划合理设置并控制规模。"

@[norm_projection] def nvArt40p1Projection :
    LegalModel.EnumerationProjection nvArt40p1Scope :=
  nvArt40p1Mapping.statement .duty "政府举办的医疗卫生机构"
    (decode := nvArt40p1Mapping.decodeExact
      "坚持公益性质，所有收支均纳入预算管理，按照医疗卫生服务体系规划合理设置并控制规模"
      "政府举办的医疗卫生机构应当坚持公益性质，所有收支均纳入预算管理，按照医疗卫生服务体系规划合理设置并控制规模。")

/-- 第40条第2款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt40p2Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt40p2Scope : LegalModel (List NvArt40p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_071", "2019-12-28"⟩ (.ordinary 40) "2"
    "国家鼓励政府举办的医疗卫生机构与社会力量合作举办非营利性医疗卫生机构。").literalModel
    "对应第40条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt40p2Mapping : LegalModel.EnumerationMapping nvArt40p2Scope :=
  nvArt40p2Scope.mapSingle "国家鼓励政府举办的医疗卫生机构与社会力量合作举办非营利性医疗卫生机构。"

@[norm_projection] def nvArt40p2Projection :
    LegalModel.EnumerationProjection nvArt40p2Scope :=
  nvArt40p2Mapping.statement .purpose "国家"
    (decode := nvArt40p2Mapping.decodeExact
      "鼓励政府举办的医疗卫生机构与社会力量合作举办非营利性医疗卫生机构"
      "国家鼓励政府举办的医疗卫生机构与社会力量合作举办非营利性医疗卫生机构。")

/-- 第40条第3款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt40p3Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt40p3Scope : LegalModel (List NvArt40p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_071", "2019-12-28"⟩ (.ordinary 40) "3"
    "政府举办的医疗卫生机构不得与其他组织投资设立非独立法人资格的医疗卫生机构，不得与社会资本合作举办营利性医疗卫生机构。").literalModel
    "对应第40条第3款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt40p3Mapping : LegalModel.EnumerationMapping nvArt40p3Scope :=
  nvArt40p3Scope.mapSingle "政府举办的医疗卫生机构不得与其他组织投资设立非独立法人资格的医疗卫生机构，不得与社会资本合作举办营利性医疗卫生机构。"

@[norm_projection] def nvArt40p3Projection :
    LegalModel.EnumerationProjection nvArt40p3Scope :=
  nvArt40p3Mapping.statement .prohibition "政府举办的医疗卫生机构"
    (decode := nvArt40p3Mapping.decodeExact
      "不得与其他组织投资设立非独立法人资格的医疗卫生机构，不得与社会资本合作举办营利性医疗卫生机构"
      "政府举办的医疗卫生机构不得与其他组织投资设立非独立法人资格的医疗卫生机构，不得与社会资本合作举办营利性医疗卫生机构。")

/-- 第100条第1款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt100p1Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt100p1Scope : LegalModel (List NvArt100p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_071", "2019-12-28"⟩ (.ordinary 100) "1"
    "违反本法规定，有下列行为之一的，由县级以上人民政府卫生健康主管部门责令改正，没收违法所得，并处违法所得二倍以上十倍以下的罚款，违法所得不足一万元的，按一万元计算；对直接负责的主管人员和其他直接责任人员依法给予处分：").literalModel
    "对应第100条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt100p1Mapping : LegalModel.EnumerationMapping nvArt100p1Scope :=
  nvArt100p1Scope.mapSingle "违反本法规定，有下列行为之一的，由县级以上人民政府卫生健康主管部门责令改正，没收违法所得，并处违法所得二倍以上十倍以下的罚款，违法所得不足一万元的，按一万元计算；对直接负责的主管人员和其他直接责任人员依法给予处分："

@[norm_projection] def nvArt100p1Projection :
    LegalModel.EnumerationProjection nvArt100p1Scope :=
  nvArt100p1Mapping.statement .penalty "有列举行为之一的医疗卫生机构等"
    (decode := nvArt100p1Mapping.decodeExact
      "责令改正，没收违法所得，并处违法所得二倍以上十倍以下的罚款；对直接负责的主管人员和其他直接责任人员依法给予处分"
      "违反本法规定，有下列行为之一的，由县级以上人民政府卫生健康主管部门责令改正，没收违法所得，并处违法所得二倍以上十倍以下的罚款，违法所得不足一万元的，按一万元计算；对直接负责的主管人员和其他直接责任人员依法给予处分：")
    (prerequisites := ["政府举办的医疗卫生机构与其他组织投资设立非独立法人资格的医疗卫生机构", "医疗卫生机构对外出租、承包医疗科室", "非营利性医疗卫生机构向出资人、举办者分配或者变相分配收益"])
    (quantityConstraint := some "违法所得二倍以上十倍以下；违法所得不足一万元的，按一万元计算")

end CnLaw.Semantics.BasicHealthcare
