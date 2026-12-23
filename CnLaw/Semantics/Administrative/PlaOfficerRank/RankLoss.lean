import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中国人民解放军军官军衔条例》第六章第27、28条（1994-05-12 修正版）

先按批准权限分别检查取消事由，再核验法院判决剥夺的刑罚条件及刑满后的转致。
仅计算条文效果，不推断处分、判决已经作出。2017-01-01 起改革期间的调整适用
须另核具体办法与试行范围。司法部文本 https://xzfy.moj.gov.cn/c/2021-01-06/487602.shtml
-/

namespace CnLaw.Semantics.PlaOfficerRank
open CnLaw CnLaw.Organization

@[legal_source] def art27p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_012", "1994-05-12", 27, "1"⟩
  quotation := "对撤销军官职务并取消军官身份的人员，取消其军官军衔。取消军官军衔的批准权限与首次批准授予该级军衔的权限相同。"

@[legal_source] def art27p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_012", "1994-05-12", 27, "2"⟩
  quotation := "军官被开除军籍的，取消其军衔。取消军衔的批准权限与批准开除军籍的权限相同。"

/-- 取消军衔所参照的批准权限，不指定具体机关。 -/
@[legal_model, legal_non_action] inductive ApprovalBasis where
  /-- 首次批准授予该级军衔。 -/
  | firstGrant
  /-- 批准开除军籍。 -/
  | expulsion
  deriving DecidableEq

/-- 同一人的撤职、取消军官身份、作为军官被开除军籍三个事实分别核定。 -/
@[legal_model] def cancellation (removed statusLost expelled : FactStatus) :
    ApprovalBasis → FactStatus
  | .firstGrant => removed.and statusLost
  | .expulsion => expelled

@[legal_model] def cancellationRule :
    LegalModel (FactStatus → FactStatus → FactStatus → ApprovalBasis → FactStatus) :=
  ⟨{ source := art27p1
     supporting := [⟨art27p2, .relatedProvision, "同版第二款另定开除军籍时的权限。"⟩]
     methods := [.literal, .systematic]
     conclusion := "并要求两事实兼具；第二款另设独立事由，分别返回取消军衔的权限依据。"
     scopeNote := "可同时命中，不推定权限主体不同、优先关系或须重复审批。"
     externalFacts := ["各处分及身份变动是否成立，未核定保留未定。"] },
   cancellation⟩

/-- 第一款缺一不可；第二款不以撤职、取消身份为附加条件。 -/
theorem cancellation_iff (r s e : FactStatus) :
    (cancellationRule.expected r s e .firstGrant = .established ↔
      r = .established ∧ s = .established) ∧
    (cancellationRule.expected r s e .expulsion = .established ↔ e = .established) :=
  ⟨FactStatus.and_eq_established_iff r s, Iff.rfl⟩

/-- 两个权限依据同时成立的精确条件。 -/
theorem both_bases_iff (r s e : FactStatus) :
    (∀ b, cancellationRule.expected r s e b = .established) ↔
      r = .established ∧ s = .established ∧ e = .established := by
  obtain ⟨h, k⟩ := cancellation_iff r s e
  constructor
  · intro f
    exact ⟨(h.mp (f .firstGrant)).1, (h.mp (f .firstGrant)).2, k.mp (f .expulsion)⟩
  · rintro ⟨hr, hs, he⟩ b
    cases b
    · exact h.mpr ⟨hr, hs⟩
    · exact k.mpr he

@[legal_source] def art28p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_012", "1994-05-12", 28, "1"⟩
  quotation := "军官犯罪，被依法判处剥夺政治权利或者三年以上有期徒刑的，由法院判决剥夺其军衔。"

@[legal_source] def art28p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_012", "1994-05-12", 28, "2"⟩
  quotation := "退役军官犯罪的，依照前款规定剥夺其军衔。"

/-- 就本条军衔核定的主体身份；预备役军衔另依其法。 -/
@[legal_model, legal_non_action] inductive Officer where
  /-- 现役军官。 -/
  | active
  /-- 第二款转引的退役军官。 -/
  | retired
  deriving DecidableEq

/-- 依法判处的有期徒刑，按宣告刑折算整月，不用实服期间。 -/
@[legal_model, legal_non_action] inductive PrisonTerm where
  /-- 已核定未判有期徒刑。 -/
  | absent
  /-- 已核定的有期徒刑月数。 -/
  | months (n : Nat)
  /-- 未核定判处情况或刑期。 -/
  | unknown
  deriving DecidableEq

attribute [legal_auxiliary "已核定未判有期徒刑的对照状态，不在条文明列刑罚门槛内"] PrisonTerm.absent
attribute [legal_auxiliary "未核定判处情况或刑期的三值待定状态"] PrisonTerm.unknown

/-- 只检查三年门槛，不校验所报刑期本身是否合法。 -/
@[legal_model] def reachesThreeYears : PrisonTerm → FactStatus
  | .absent => .negated
  | .months n => FactStatus.ofBool (decide (36 ≤ n))
  | .unknown => .undetermined

/-- 是否触发法院判决剥夺军衔的规定。身份未知与刑罚未知分开。 -/
@[legal_model] def deprivation (officer : Option Officer) (crime rights : FactStatus)
    (term : PrisonTerm) : FactStatus :=
  let covered : FactStatus := match officer with
    | some .active | some .retired => .established
    | none => .undetermined
  covered.and (crime.and (rights.or (reachesThreeYears term)))

@[legal_model] def courtRule :
    LegalModel (Option Officer → FactStatus → FactStatus → PrisonTerm → FactStatus) :=
  ⟨{ source := art28p1
     supporting := [⟨art28p2, .relatedProvision, "同版第二款将前款规则适用于退役军官。"⟩]
     methods := [.literal, .systematic]
     conclusion := "或者允许任一刑罚条件单独成立，以上含三年；退役不免除刑罚门槛。"
     scopeNote := "仅判断本条法院判决事由，不从其他刑种推定政治权利判项。"
     assumptions := ["三年按36个月比较；none 表示军官身份未核定。"]
     externalFacts := ["同一案件的军官身份、犯罪事实、依法判处剥夺政治权利及有期徒刑情况。"] },
   deprivation⟩

@[legal_auxiliary "三值析取的确证条件"]
private theorem either_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 全部输入上，核定主体、犯罪与至少一项法定刑罚共同构成触发条件。 -/
theorem deprivation_iff (o : Option Officer) (c p : FactStatus) (t : PrisonTerm) :
    courtRule.expected o c p t = .established ↔
      o ≠ none ∧ c = .established ∧
      (p = .established ∨ ∃ n, t = .months n ∧ 36 ≤ n) := by
  have ht : reachesThreeYears t = .established ↔ ∃ n, t = .months n ∧ 36 ≤ n := by
    cases t with
    | months n => by_cases h : 36 ≤ n <;> simp [reachesThreeYears, h, FactStatus.ofBool]
    | _ => simp [reachesThreeYears]
  change deprivation o c p t = _ ↔ _
  cases o with
  | none => simp [deprivation, FactStatus.and_eq_established_iff]
  | some k =>
    cases k <;> simp [deprivation, FactStatus.and_eq_established_iff, either_established, ht]

@[legal_auxiliary "三值合取的否定条件"]
private theorem conjunction_negated (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-- 即使身份未核定，也只有犯罪被否定或两项刑罚门槛均被排除才能否定触发。 -/
theorem deprivation_negated_iff (o : Option Officer) (c p : FactStatus) (t : PrisonTerm) :
    courtRule.expected o c p t = .negated ↔
      c = .negated ∨ p = .negated ∧ (t = .absent ∨ ∃ n, t = .months n ∧ n < 36) := by
  have ht : reachesThreeYears t = .negated ↔ t = .absent ∨ ∃ n, t = .months n ∧ n < 36 := by
    cases t with
    | months n =>
      by_cases h : 36 ≤ n
      · simp [reachesThreeYears, h, FactStatus.ofBool, Nat.not_lt.mpr h]
      · simp [reachesThreeYears, h, FactStatus.ofBool, Nat.lt_of_not_ge h]
    | _ => simp [reachesThreeYears]
  change deprivation o c p t = _ ↔ _
  cases o with
  | none => simp [deprivation, conjunction_negated, FactStatus.or_eq_negated_iff, ht]
  | some k =>
    cases k <;> simp [deprivation, conjunction_negated, FactStatus.or_eq_negated_iff, ht]

/-- 无论犯罪与刑罚如何，转引保持全部三值结果。 -/
theorem retirement_preserves (c p : FactStatus) (t : PrisonTerm) :
    courtRule.expected (some .retired) c p t = courtRule.expected (some .active) c p t := rfl

/-- 刑期未核定时，已判剥夺政治权利仍足够；其余保持未定。 -/
theorem unknown_term (o : Officer) (p : FactStatus) :
    courtRule.expected (some o) .established p .unknown =
      if p = .established then .established else .undetermined := by
  cases o <;> cases p <;> decide

@[legal_source] def art28p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_012", "1994-05-12", 28, "3"⟩
  quotation := "军官犯罪被剥夺军衔，在服刑期满后，需要在军队中服役并授予军官军衔的，依照本条例第十六条的规定办理。"

/-- 实际因犯罪被剥夺军衔、刑满后、需要服役和需要授衔四项事实。 -/
@[legal_model] def referToArt16 (deprived afterTerm service grant : FactStatus) : FactStatus :=
  deprived.and (afterTerm.and (service.and grant))

@[legal_model] def referralRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art28p3
     methods := [.literal]
     conclusion := "被剥夺指已发生的结果；刑满后服役与授衔需求兼具才转致第十六条。"
     scopeNote := "仅判断转致，不推出自动复衔，也不计算第十六条批准权限。"
     externalFacts := ["军官因犯罪实际被剥夺军衔、服刑期满后的时点及两项需求。"] },
   referToArt16⟩

/-- 符合判决条件不能替代实际剥夺。 -/
theorem referral_iff (d a s g : FactStatus) :
    referralRule.expected d a s g = .established ↔
      d = .established ∧ a = .established ∧ s = .established ∧ g = .established := by
  simp [referralRule, referToArt16, FactStatus.and_eq_established_iff]

/-- 合成见证：仅撤职、身份未明、两款并存和单独开除。 -/
theorem cancellation_cases :
    cancellation .established .negated .negated .firstGrant = .negated ∧
    cancellation .established .undetermined .negated .firstGrant = .undetermined ∧
    (∀ b, cancellation .established .established .established b = .established) ∧
    cancellation .negated .negated .established .expulsion = .established := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro b
  cases b <;> rfl

/-- 合成见证：35、36、37个月，独立判项、缺证及刑满前后。 -/
theorem court_cases :
    deprivation (some .retired) .established .negated (.months 35) = .negated ∧
    deprivation (some .retired) .established .negated (.months 36) = .established ∧
    deprivation (some .active) .established .negated (.months 37) = .established ∧
    deprivation (some .active) .established .established .absent = .established ∧
    deprivation none .established .established .absent = .undetermined ∧
    referToArt16 .established .negated .established .established = .negated ∧
    referToArt16 .established .established .established .established = .established ∧
    referToArt16 .undetermined .established .established .established = .undetermined := by decide

/-! ## 逐条原文—规则机器核验投影（第 27、28 条） -/

/-- 第 27、28 条各规范分句的法定处理类别。 -/
@[legal_model, legal_non_action] inductive RankLossNormClause where
  | cancelOnRemovalAndStatusLoss
  | cancelOnExpulsion
  | referPostSentenceGrantToArt16
  deriving DecidableEq, Repr

@[legal_model] def art27p1CancelClause : LegalModel (List RankLossNormClause) :=
  (art27p1.atPosition 27 "1" "对撤销军官职务并取消军官身份的人员，取消其军官军衔。").literalModel
    "撤销军官职务并取消军官身份时取消军官军衔。"
    "仅核对第 27 条第 1 款前句的取消军衔规范。"
    [.cancelOnRemovalAndStatusLoss]

@[legal_model] def art27p1CancelMapping : LegalModel.EnumerationMapping art27p1CancelClause :=
  art27p1CancelClause.mapSingleExplicit "对撤销军官职务并取消军官身份的人员，取消其军官军衔" [.cancelOnRemovalAndStatusLoss]

@[norm_projection] def art27p1CancelProjection : LegalModel.EnumerationProjection art27p1CancelClause :=
  art27p1CancelMapping.statement .duty "有权取消军官军衔的机关"
    (decode := art27p1CancelMapping.decodeExact "取消其军官军衔"
      "对撤销军官职务并取消军官身份的人员，取消其军官军衔")
    (prerequisites := ["对撤销军官职务并取消军官身份的人员"])

@[legal_model] def art27p1ApprovalBasis : LegalModel (List ApprovalBasis) :=
  (art27p1.atPosition 27 "1" "取消军官军衔的批准权限与首次批准授予该级军衔的权限相同。").literalModel
    "第 27 条第 1 款取消军官军衔的批准权限参照首次批准授予该级军衔的权限。"
    "仅核对第 27 条第 1 款后句的权限转致。"
    [.firstGrant]

@[legal_model] def art27p1ApprovalBasisMapping : LegalModel.EnumerationMapping art27p1ApprovalBasis :=
  art27p1ApprovalBasis.mapSingleExplicit "取消军官军衔的批准权限与首次批准授予该级军衔的权限相同" [.firstGrant]

@[norm_projection] def art27p1ApprovalBasisProjection : LegalModel.EnumerationProjection art27p1ApprovalBasis :=
  art27p1ApprovalBasisMapping.statement .procedure "取消军官军衔的批准机关"
    (decode := art27p1ApprovalBasisMapping.decodeExact "批准权限与首次批准授予该级军衔的权限相同"
      "取消军官军衔的批准权限与首次批准授予该级军衔的权限相同")
    (prerequisites := ["取消军官军衔"])

@[legal_model] def art27p2CancelClause : LegalModel (List RankLossNormClause) :=
  (art27p2.atPosition 27 "2" "军官被开除军籍的，取消其军衔。").literalModel
    "军官被开除军籍时取消其军衔。"
    "仅核对第 27 条第 2 款前句的取消军衔规范。"
    [.cancelOnExpulsion]

@[legal_model] def art27p2CancelMapping : LegalModel.EnumerationMapping art27p2CancelClause :=
  art27p2CancelClause.mapSingleExplicit "军官被开除军籍的，取消其军衔" [.cancelOnExpulsion]

@[norm_projection] def art27p2CancelProjection : LegalModel.EnumerationProjection art27p2CancelClause :=
  art27p2CancelMapping.statement .duty "有权取消军衔的机关"
    (decode := art27p2CancelMapping.decodeExact "取消其军衔" "军官被开除军籍的，取消其军衔")
    (prerequisites := ["军官被开除军籍"])

@[legal_model] def art27p2ApprovalBasis : LegalModel (List ApprovalBasis) :=
  (art27p2.atPosition 27 "2" "取消军衔的批准权限与批准开除军籍的权限相同。").literalModel
    "第 27 条第 2 款取消军衔的批准权限参照批准开除军籍的权限。"
    "仅核对第 27 条第 2 款后句的权限转致。"
    [.expulsion]

@[legal_model] def art27p2ApprovalBasisMapping : LegalModel.EnumerationMapping art27p2ApprovalBasis :=
  art27p2ApprovalBasis.mapSingleExplicit "取消军衔的批准权限与批准开除军籍的权限相同" [.expulsion]

@[norm_projection] def art27p2ApprovalBasisProjection : LegalModel.EnumerationProjection art27p2ApprovalBasis :=
  art27p2ApprovalBasisMapping.statement .procedure "取消军衔的批准机关"
    (decode := art27p2ApprovalBasisMapping.decodeExact "批准权限与批准开除军籍的权限相同"
      "取消军衔的批准权限与批准开除军籍的权限相同")
    (prerequisites := ["取消军衔"])

@[legal_model] def art28p1DeprivationTerms : LegalModel (List (Officer × PrisonTerm)) :=
  art28p1.literalModel
    "现役军官犯罪被依法判处剥夺政治权利或者三年（36 个月）以上有期徒刑的，由法院判决剥夺其军衔。"
    "仅核对第 28 条第 1 款的主体、三年门槛与判决剥夺规范。"
    [(.active, .months 36)]

@[legal_model] def art28p1DeprivationMapping : LegalModel.EnumerationMapping art28p1DeprivationTerms :=
  art28p1DeprivationTerms.mapSingleExplicit "军官犯罪，被依法判处剥夺政治权利或者三年以上有期徒刑的，由法院判决剥夺其军衔" [(.active, .months 36)]

@[norm_projection] def art28p1DeprivationProjection : LegalModel.EnumerationProjection art28p1DeprivationTerms :=
  art28p1DeprivationMapping.statement .penalty "法院"
    (decode := art28p1DeprivationMapping.decodeExact "判决剥夺其军衔"
      "军官犯罪，被依法判处剥夺政治权利或者三年以上有期徒刑的，由法院判决剥夺其军衔")
    (prerequisites := ["军官犯罪", "被依法判处剥夺政治权利或者三年以上有期徒刑"])
    (quantityConstraint := some "三年以上有期徒刑")

@[legal_model] def art28p2RetiredOfficer : LegalModel (List Officer) :=
  art28p2.literalModel
    "退役军官犯罪的，依照第 28 条第 1 款规定剥夺其军衔。"
    "仅核对第 28 条第 2 款的退役军官准用规范。"
    [.retired]

@[legal_model] def art28p2RetiredOfficerMapping : LegalModel.EnumerationMapping art28p2RetiredOfficer :=
  art28p2RetiredOfficer.mapSingleExplicit "退役军官犯罪的，依照前款规定剥夺其军衔" [.retired]

@[norm_projection] def art28p2RetiredOfficerProjection : LegalModel.EnumerationProjection art28p2RetiredOfficer :=
  art28p2RetiredOfficerMapping.statement .penalty "法院"
    (decode := art28p2RetiredOfficerMapping.decodeExact "依照前款规定剥夺其军衔"
      "退役军官犯罪的，依照前款规定剥夺其军衔")
    (prerequisites := ["退役军官犯罪"])

@[legal_model] def art28p3ReferralClause : LegalModel (List RankLossNormClause) :=
  art28p3.literalModel
    "军官犯罪被剥夺军衔，服刑期满后需在军队服役并授予军官军衔的，依照本条例第 16 条办理。"
    "仅核对第 28 条第 3 款的刑满后转致规范。"
    [.referPostSentenceGrantToArt16]

@[legal_model] def art28p3ReferralMapping : LegalModel.EnumerationMapping art28p3ReferralClause :=
  art28p3ReferralClause.mapSingleExplicit "军官犯罪被剥夺军衔，在服刑期满后，需要在军队中服役并授予军官军衔的，依照本条例第十六条的规定办理"
  [.referPostSentenceGrantToArt16]

@[norm_projection] def art28p3ReferralProjection : LegalModel.EnumerationProjection art28p3ReferralClause :=
  art28p3ReferralMapping.statement .procedure "军官犯罪被剥夺军衔后需在军队中服役并授予军官军衔的人员"
    (decode := art28p3ReferralMapping.decodeExact "依照本条例第十六条的规定办理"
      "军官犯罪被剥夺军衔，在服刑期满后，需要在军队中服役并授予军官军衔的，依照本条例第十六条的规定办理")
    (prerequisites := ["军官犯罪被剥夺军衔", "在服刑期满后", "需要在军队中服役并授予军官军衔"])
    (proceduralTiming := some "服刑期满后")

end CnLaw.Semantics.PlaOfficerRank
