import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 中华人民共和国长江保护法 · 尾矿库岸线禁令与责任
2020-12-26 通过，2021-03-01 施行（第96条）。仅取该版。
生态环境部 https://www.mee.gov.cn/ywgz/fgbz/fl/202012/t20201227_814985.shtml

第26条第3款按岸线分别核算距离，再合并两类范围并处理改建例外。
第88条第2项承接禁令，分验双罚金额和关闭条件。非个案处罚决定。
-/

namespace CnLaw.Semantics.YangtzeRiver.Tailings
open CnLaw CnLaw.Organization

@[legal_source] def art26p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_019", "2020-12-26", 26, "3"⟩
  quotation := "禁止在长江干流岸线三公里范围内和重要支流岸线一公里范围内新建、改建、扩建尾矿库；但是以提升安全、生态环境保护水平为目的的改建除外。"

@[legal_model, legal_non_action] inductive Bank where
  | main | important
  deriving DecidableEq

/-- 仅对这两类岸线求值。每个距离上限与其岸线配对，单位为米。 -/
@[legal_model] def limits : LegalModel (List (Bank × Nat)) :=
  ⟨{ source := art26p3
     methods := [.literal]
     conclusion := "干流岸线对应三千米，重要支流岸线对应一千米。"
     scopeNote := "不把普通支流纳入重要支流。"
     externalFacts := ["岸线位置与支流重要性由外部核定。"] },
    [(.main, 3000), (.important, 1000)]⟩

@[legal_model] def limitsMap : LegalModel.EnumerationMapping limits where
  entries := [("长江干流岸线三公里范围内", [(.main, 3000)]),
              ("重要支流岸线一公里范围内", [(.important, 1000)])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 距离为分子除以正分母，单位米。缺测时保留未定。 -/
@[legal_model] def withinBank : LegalModel (Bank → Option (Nat × {d : Nat // 0 < d}) → FactStatus) :=
  ⟨{ source := art26p3
     methods := [.literal]
     conclusion := "按岸线类别匹配相应上限，范围内按含本数计算。"
     scopeNote := "只比较已核定的距离，不选择测量起点或舍入方法。"
     assumptions := ["距离用非负有理数米，交叉相乘比较。"]
     externalFacts := ["该类岸线对应的实测距离。"] },
    fun b distance => match distance with
      | none => .undetermined
      | some (n, d) => FactStatus.ofBool (limits.expected.any fun p =>
          decide (p.1 = b ∧ n ≤ p.2 * d.val))⟩

theorem distance_iff (b : Bank) (n d : Nat) (hd : 0 < d) :
    withinBank.expected b (some (n, ⟨d, hd⟩)) = .established ↔
      n ≤ (if b = .main then 3000 else 1000) * d := by
  cases b <;> simp [withinBank, limits, FactStatus.ofBool] <;> split <;> simp_all

theorem missing_distance (b : Bank) : withinBank.expected b none = .undetermined := by
  rfl

@[legal_model, legal_action] inductive Work where
  | build | remodel | expand
  deriving DecidableEq

@[legal_model] def works : LegalModel (List Work) :=
  ⟨{ source := art26p3
     methods := [.literal]
     conclusion := "尾矿库新建、改建、扩建均列入审查，改建另查目的。"
     scopeNote := "按单项工程行为分类，不把多项工程合为改建。"
     externalFacts := ["工程性质和对象须查明。"] }, [.build, .remodel, .expand]⟩

@[legal_model] def worksMap : LegalModel.EnumerationMapping works where
  entries := [("新建", [.build]), ("改建", [.remodel]), ("扩建", [.expand])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def concepts : LegalModel (Work → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art26p3
     methods := [.literal]
     conclusion := "新建为设立设施，改建、扩建均改变已有设施，具体行为仍由本条区分。"
     scopeNote := "仅作尾矿库建设动作归类，共享概念不决定例外。" },
    fun | .build => [.establish] | .remodel | .expand => [.change]⟩

/-- 两类岸线范围分别取自距离判定或外部核定。目的指整个法定目的要件。 -/
@[legal_model] def ban : LegalModel (Work → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art26p3
     methods := [.literal]
     conclusion := "任一范围内即受管制，只有符合法定提升目的的改建除外。"
     scopeNote := "仅判断该款禁令，不决定其他许可或准入。"
     externalFacts := ["干流与重要支流范围各自是否命中，工程类别，法定提升目的是否成立。"] },
    fun w main important purpose =>
      (main.or important).and (if w = .remodel then purpose.not else .established)⟩

theorem ban_iff (w : Work) (m i p : FactStatus) :
    ban.expected w m i p = .established ↔
      (m = .established ∨ i = .established) ∧ (w ≠ .remodel ∨ p = .negated) := by
  cases w <;> cases m <;> cases i <;> cases p <;> decide

theorem remodel_exception (m i : FactStatus) :
    ban.expected .remodel m i .established = .negated := by
  cases m <;> cases i <;> decide

theorem pending_purpose (m i : FactStatus) :
    ban.expected .remodel m i .undetermined = .undetermined ↔
      m ≠ .negated ∨ i ≠ .negated := by
  cases m <;> cases i <;> decide

@[legal_source] def art88 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_019", "2020-12-26", 88, "1"⟩
  quotation := "违反本法规定，有下列行为之一的，由县级以上人民政府生态环境、自然资源等主管部门按照职责分工，责令停止违法行为，限期拆除并恢复原状，所需费用由违法者承担，没收违法所得，并处五十万元以上五百万元以下罚款，对直接负责的主管人员和其他直接责任人员处五万元以上十万元以下罚款；情节严重的，报经有批准权的人民政府批准，责令关闭：\n（一）在长江干支流岸线一公里范围内新建、扩建化工园区和化工项目的；\n（二）在长江干流岸线三公里范围内和重要支流岸线一公里范围内新建、改建、扩建尾矿库的；\n（三）违反生态环境准入清单的规定进行生产建设活动的。"

/-- 同一违法行为下，违法者与一名已核定责任人员的两笔拟处罚款，单位为分。 -/
@[legal_model] def fines : LegalModel (FactStatus → Nat → Nat → FactStatus) :=
  ⟨{ source := art88
     methods := [.literal, .systematic]
     conclusion := "第（二）项须先违反第26条第3款。违法者五十万至五百万元，直接负责的主管人员和其他直接责任人员每人五万至十万元，分别含两端。"
     scopeNote := "只检验两笔金额同时合规，不把人员罚款当成违法者罚款的组成部分，不计算处罚合并。"
     supporting := [⟨art26p3, .relatedProvision, "同版禁令及改建例外决定第（二）项的违法前提。"⟩]
     externalFacts := ["同一行为的禁令判断、责任人员身份及拟罚金额。"] },
    fun violation actor person => violation.and (FactStatus.ofBool
      (decide (50000000 ≤ actor ∧ actor ≤ 500000000 ∧ 5000000 ≤ person ∧ person ≤ 10000000)))⟩

theorem fines_iff (w : Work) (m i p : FactStatus) (a b : Nat) :
    fines.expected (ban.expected w m i p) a b = .established ↔
      ((m = .established ∨ i = .established) ∧ (w ≠ .remodel ∨ p = .negated)) ∧
      (50000000 ≤ a ∧ a ≤ 500000000 ∧ 5000000 ≤ b ∧ b ≤ 10000000) := by
  simp only [fines, FactStatus.and_eq_established_iff, ban_iff]
  simp [FactStatus.ofBool] <;> split <;> simp_all

@[legal_model] def closure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art88
     methods := [.literal, .systematic]
     conclusion := "第（二）项违法、情节严重并已报经有批准权的人民政府批准，才具备责令关闭条件。"
     scopeNote := "不从罚款额推定情节严重，不判断是否实际关闭。"
     supporting := [⟨art26p3, .relatedProvision, "同版第26条第3款决定第（二）项违法与否。"⟩]
     externalFacts := ["第（二）项违法、严重情节和有权政府批准情况。"] },
    fun violation serious approved => (violation.and serious).and approved⟩

theorem closure_iff (w : Work) (m i p serious approved : FactStatus) :
    closure.expected (ban.expected w m i p) serious approved = .established ↔
      (((m = .established ∨ i = .established) ∧ (w ≠ .remodel ∨ p = .negated)) ∧
        serious = .established) ∧ approved = .established := by
  simp only [closure, FactStatus.and_eq_established_iff, ban_iff]

-- 干流三公里、重要支流一公里，各自超出一毫米即不再命中该范围。
example :
    withinBank.expected .main (some (3000000, ⟨1000, by decide⟩)) = .established ∧
    withinBank.expected .main (some (3000001, ⟨1000, by decide⟩)) = .negated ∧
    withinBank.expected .important (some (1000000, ⟨1000, by decide⟩)) = .established ∧
    withinBank.expected .important (some (1000001, ⟨1000, by decide⟩)) = .negated := by decide

-- 同址同目的，改建例外不及扩建。严重但批准未明时不能直接判定关闭。
example :
    let m := withinBank.expected .main (some (3000, ⟨1, by decide⟩))
    let r := ban.expected .remodel m .negated .established
    let e := ban.expected .expand m .negated .established
    fines.expected r 50000000 5000000 = .negated ∧
    fines.expected e 50000000 5000000 = .established ∧
    closure.expected e .established .undetermined = .undetermined ∧
    closure.expected e .established .negated = .negated ∧
    closure.expected e .established .established = .established := by decide

-- 仅重要支流命中。两笔罚款分别越界一分，另一笔在界内也不能补足。
example :
    let v := ban.expected .build .negated .established .undetermined
    fines.expected v 500000000 10000000 = .established ∧
    fines.expected v 49999999 5000000 = .negated ∧
    fines.expected v 500000001 5000000 = .negated ∧
    fines.expected v 50000000 4999999 = .negated ∧
    fines.expected v 50000000 10000001 = .negated := by decide


/-! ## NormVerify 逐条原文—规则机器对照投影（第26、88条） -/

/-- 第88条第1.1款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt88p1_1Item1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt88p1_1Item1Scope : LegalModel (List NvArt88p1_1Item1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_019", "2020-12-26"⟩ (.ordinary 88) "1.1"
    "（一）在长江干支流岸线一公里范围内新建、扩建化工园区和化工项目的；").literalModel
    "对应第88条第1.1款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt88p1_1Item1Mapping : LegalModel.EnumerationMapping nvArt88p1_1Item1Scope :=
  nvArt88p1_1Item1Scope.mapSingle "（一）在长江干支流岸线一公里范围内新建、扩建化工园区和化工项目的；"

/-- 第88条第1.2款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt88p1_2Item2Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt88p1_2Item2Scope : LegalModel (List NvArt88p1_2Item2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_019", "2020-12-26"⟩ (.ordinary 88) "1.2"
    "（二）在长江干流岸线三公里范围内和重要支流岸线一公里范围内新建、改建、扩建尾矿库的；").literalModel
    "对应第88条第1.2款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt88p1_2Item2Mapping : LegalModel.EnumerationMapping nvArt88p1_2Item2Scope :=
  nvArt88p1_2Item2Scope.mapSingle "（二）在长江干流岸线三公里范围内和重要支流岸线一公里范围内新建、改建、扩建尾矿库的；"

/-- 第88条第1.3款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt88p1_3Item3Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt88p1_3Item3Scope : LegalModel (List NvArt88p1_3Item3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_019", "2020-12-26"⟩ (.ordinary 88) "1.3"
    "（三）违反生态环境准入清单的规定进行生产建设活动的。").literalModel
    "对应第88条第1.3款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt88p1_3Item3Mapping : LegalModel.EnumerationMapping nvArt88p1_3Item3Scope :=
  nvArt88p1_3Item3Scope.mapSingle "（三）违反生态环境准入清单的规定进行生产建设活动的。"

/-- 第88条第1款全文引文（`art88`）三项列举字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt88p1ItemsClause where
  | item1 | item2 | item3
  deriving DecidableEq, Repr

@[legal_model] def nvArt88p1ItemsScope : LegalModel (List NvArt88p1ItemsClause) :=
  ⟨{ source := art88
     methods := [.literal]
     conclusion := "对应第88条第1款第（一）至（三）项列举情形。"
     scopeNote := "补齐既有全文引文 `art88` 中三项列举的字符映射。" },
   [.item1, .item2, .item3]⟩

@[legal_model] def nvArt88p1ItemsMapping : LegalModel.EnumerationMapping nvArt88p1ItemsScope where
  entries := [
    ("（一）在长江干支流岸线一公里范围内新建、扩建化工园区和化工项目的", [.item1]),
    ("（二）在长江干流岸线三公里范围内和重要支流岸线一公里范围内新建、改建、扩建尾矿库的", [.item2]),
    ("（三）违反生态环境准入清单的规定进行生产建设活动的", [.item3])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第26条第3款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt26p3Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt26p3Scope : LegalModel (List NvArt26p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_019", "2020-12-26"⟩ (.ordinary 26) "3"
    "禁止在长江干流岸线三公里范围内和重要支流岸线一公里范围内新建、改建、扩建尾矿库；但是以提升安全、生态环境保护水平为目的的改建除外。").literalModel
    "对应第26条第3款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt26p3Mapping : LegalModel.EnumerationMapping nvArt26p3Scope :=
  nvArt26p3Scope.mapSingle "禁止在长江干流岸线三公里范围内和重要支流岸线一公里范围内新建、改建、扩建尾矿库；但是以提升安全、生态环境保护水平为目的的改建除外。"

@[norm_projection] def nvArt26p3Projection :
    LegalModel.EnumerationProjection nvArt26p3Scope :=
  nvArt26p3Mapping.statement .prohibition "任何单位或个人"
    (decode := nvArt26p3Mapping.decodeExact
      "禁止在长江干流岸线三公里范围内和重要支流岸线一公里范围内新建、改建、扩建尾矿库"
      "禁止在长江干流岸线三公里范围内和重要支流岸线一公里范围内新建、改建、扩建尾矿库；但是以提升安全、生态环境保护水平为目的的改建除外。")
    (exceptions := ["以提升安全、生态环境保护水平为目的的改建"])
    (territorialScope := some "长江干流岸线、重要支流岸线")
    (quantityConstraint := some "干流岸线三公里范围内；重要支流岸线一公里范围内")

/-- 第88条第1款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt88p1Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt88p1Scope : LegalModel (List NvArt88p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_019", "2020-12-26"⟩ (.ordinary 88) "1"
    "违反本法规定，有下列行为之一的，由县级以上人民政府生态环境、自然资源等主管部门按照职责分工，责令停止违法行为，限期拆除并恢复原状，所需费用由违法者承担，没收违法所得，并处五十万元以上五百万元以下罚款，对直接负责的主管人员和其他直接责任人员处五万元以上十万元以下罚款；情节严重的，报经有批准权的人民政府批准，责令关闭：").literalModel
    "对应第88条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt88p1Mapping : LegalModel.EnumerationMapping nvArt88p1Scope :=
  nvArt88p1Scope.mapSingle "违反本法规定，有下列行为之一的，由县级以上人民政府生态环境、自然资源等主管部门按照职责分工，责令停止违法行为，限期拆除并恢复原状，所需费用由违法者承担，没收违法所得，并处五十万元以上五百万元以下罚款，对直接负责的主管人员和其他直接责任人员处五万元以上十万元以下罚款；情节严重的，报经有批准权的人民政府批准，责令关闭："

@[norm_projection] def nvArt88p1Projection :
    LegalModel.EnumerationProjection nvArt88p1Scope :=
  nvArt88p1Mapping.statement .penalty "县级以上人民政府生态环境、自然资源等主管部门"
    (decode := nvArt88p1Mapping.decodeExact
      "按照职责分工，责令停止违法行为，限期拆除并恢复原状，所需费用由违法者承担，没收违法所得，并处五十万元以上五百万元以下罚款，对直接负责的主管人员和其他直接责任人员处五万元以上十万元以下罚款；情节严重的，报经有批准权的人民政府批准，责令关闭"
      "违反本法规定，有下列行为之一的，由县级以上人民政府生态环境、自然资源等主管部门按照职责分工，责令停止违法行为，限期拆除并恢复原状，所需费用由违法者承担，没收违法所得，并处五十万元以上五百万元以下罚款，对直接负责的主管人员和其他直接责任人员处五万元以上十万元以下罚款；情节严重的，报经有批准权的人民政府批准，责令关闭：")
    (prerequisites := ["违反本法规定，有下列行为之一：在长江干支流岸线一公里范围内新建、扩建化工园区和化工项目；在长江干流岸线三公里范围内和重要支流岸线一公里范围内新建、改建、扩建尾矿库；违反生态环境准入清单的规定进行生产建设活动"])
    (quantityConstraint := some "五十万元以上五百万元以下；五万元以上十万元以下")

end CnLaw.Semantics.YangtzeRiver.Tailings
