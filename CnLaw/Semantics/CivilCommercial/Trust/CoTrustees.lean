import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 信托事务的委托代理、分别处理与对外效力
《中华人民共和国信托法》2001-04-28 通过、2001-10-01 施行，第30、31条及第32条第1款。
https://www.shanghai.gov.cn/nw4198/20200813/0001-4198_206.html

每次核验同一信托、同一时点和一项具体事务。名册完整性及身份同一性须外部核定。
未能核实名册时不能用空表代替。条款内容、法定例外与第三人行为均须独立查明。
-/

namespace CnLaw.Semantics.Trust.CoTrustees
open CnLaw CnLaw.Organization

/-- 先核受托人是否有委托他人处理的依据，再核是否已实际依法委托。
performed 表示代理确已实施且其余适法条件已确认，不能只由第一项推得。 -/
@[legal_model] def agency (authorized necessity performed : FactStatus) :=
  let basis := authorized.or necessity
  (basis, basis.and performed)

@[legal_model] def agencyRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_016", "2001-04-28", 30, "1"⟩,
      "受托人应当自己处理信托事务，但信托文件另有规定或者有不得已事由的，可以委托他人代为处理。"⟩
    methods := [.literal, .systematic]
    supporting := [⟨⟨⟨.registered "cn_03_016", "2001-04-28", 30, "2"⟩,
      "受托人依法将信托事务委托他人代理的，应当对他人处理信托事务的行为承担责任。"⟩,
      .relatedProvision, "依法实际委托后受托人仍对代理处理行为负责。"⟩]
    conclusion := "文件授权或不得已事由可分别提供依据。依法实际委托后仍须对代理处理行为负责。"
    scopeNote := "只查本条两项依据及第二款归责，不推导违法转委托时免责或赔偿数额。"
    externalFacts := ["信托文件针对委托代理的规定、不得已事由、实际委托和其余合法性条件。"] }
  agency

theorem agency_iff (a n p : FactStatus) :
    ((agency a n p).1 = .established ↔ a = .established ∨ n = .established) ∧
    ((agency a n p).2 = .established ↔
      (a = .established ∨ n = .established) ∧ p = .established) := by
  cases a <;> cases n <;> cases p <;> decide

theorem authority_without_use (n : FactStatus) :
    agency .established n .negated = (.established, .negated) := by
  cases n <;> rfl

theorem necessity_preserves_responsibility (a : FactStatus) :
    agency a .established .established = (.established, .established) := by
  cases a <;> rfl

/-- 名册用外部核定的一人一号表示。某人须在册且另有不同的在册受托人。 -/
@[legal_model] def coTrustee (ids : List Nat) (who : Nat) : Bool :=
  decide (who ∈ ids) && ids.any (fun other => decide (other ≠ who))

/-- 第一项为须共同处理，第二项为依文件分别处理。
separate 指文件规定这项具体事务由受托人分别处理，不能当成转委托授权。 -/
@[legal_model] def handling (ids : List Nat) (who : Nat) (separate : FactStatus) :=
  let co := FactStatus.ofBool (coTrustee ids who)
  (co.and separate.not, co.and separate)

@[legal_model] def handlingRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_016", "2001-04-28", 31, "1"⟩,
      "同一信托的受托人有两个以上的，为共同受托人。"⟩
    methods := [.literal, .systematic]
    supporting := [⟨⟨⟨.registered "cn_03_016", "2001-04-28", 31, "2"⟩,
      "共同受托人应当共同处理信托事务，但信托文件规定对某些具体事务由受托人分别处理的，从其规定。"⟩,
      .relatedProvision, "按具体事务区分共同和分别处理。"⟩]
    conclusion := "同一信托中要有不同受托人。共同处理是默认路径，分别处理须有针对该事项的文件规定。"
    scopeNote := "只核对第31条前两款，不推定具体分工，也不跨信托合计人数。"
    externalFacts := ["同一信托的完整有效名册、主体身份及文件对具体事务的分别处理规定。"] }
  (coTrustee, handling)

theorem membership_iff (ids : List Nat) (x : Nat) :
    coTrustee ids x = true ↔ x ∈ ids ∧ ∃ y ∈ ids, y ≠ x := by
  simp [coTrustee, List.any_eq_true]

theorem duplicate_is_not_two (x : Nat) (s : FactStatus) :
    handling [x,x] x s = (.negated, .negated) := by
  simp [handling, coTrustee, FactStatus.ofBool, FactStatus.and]

theorem two_members (ids : List Nat) (x y : Nat) (hx : x ∈ ids) (hy : y ∈ ids)
    (hne : x ≠ y) (s : FactStatus) :
    handling ids x s = (s.not, s) := by
  have h := (membership_iff ids x).mpr ⟨hx, y, hy, Ne.symm hne⟩
  cases s <;> simp [handling, h, FactStatus.ofBool, FactStatus.not, FactStatus.and]

theorem assignment_pending (ids : List Nat) (x : Nat) :
    handling ids x .undetermined =
      if coTrustee ids x then (.undetermined, .undetermined) else (.negated, .negated) := by
  unfold handling
  cases coTrustee ids x <;> rfl

theorem separate_not_agency (x y : Nat) (h : x ≠ y) :
    handling [x,y] x .established = (.negated, .established) ∧
    agency .negated .negated .established = (.negated, .negated) := by
  exact ⟨two_members [x,y] x y (by simp) (by simp) h .established, rfl⟩

/-- 实际共同处理的事务出现分歧。第一项按文件处理，第二项进入法定决定人路径。 -/
@[legal_model] def disagreement (joint dissent specified : FactStatus) :=
  let trigger := joint.and dissent
  (trigger.and specified, trigger.and specified.not)

@[legal_model] def disagreementRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_016", "2001-04-28", 31, "3"⟩,
      "共同受托人共同处理信托事务，意见不一致时，按信托文件规定处理；信托文件未规定的，由委托人、受益人或者其利害关系人决定。"⟩
    methods := [.literal]
    conclusion := "共同受托人共同处理且意见不一致时先看信托文件，确无相关规定才交由委托人、受益人或者其利害关系人决定。"
    scopeNote := "应共同处理不等于实际共同处理。本条未在模型中推定决定人的优先次序或表决比例。"
    externalFacts := ["共同受托人实际共同处理、意见分歧、文件有无争议处理规定。"] }
  disagreement

theorem disagreement_iff (j d s : FactStatus) :
    ((disagreement j d s).1 = .established ↔
      (j = .established ∧ d = .established) ∧ s = .established) ∧
    ((disagreement j d s).2 = .established ↔
      (j = .established ∧ d = .established) ∧ s = .negated) := by
  cases j <;> cases d <;> cases s <;> decide

theorem unknown_terms :
    disagreement .established .established .undetermined = (.undetermined, .undetermined) ∧
    disagreement .established .established .negated = (.negated, .established) := by decide

/-- 第一项核对 who 对所列债务是否负连带清偿责任。第二项独立核对第三人
向 who 所作意思表示是否对另一在册受托人 peer 同样有效。 -/
@[legal_model] def externalEffects (ids : List Nat) (who peer : Nat) (debt declared : FactStatus) :=
  let co := FactStatus.ofBool (coTrustee ids who)
  let distinctPeer := FactStatus.ofBool (decide (peer ∈ ids ∧ peer ≠ who))
  (co.and debt, (co.and distinctPeer).and declared)

@[legal_model] def externalRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_016", "2001-04-28", 32, "1"⟩,
      "共同受托人处理信托事务对第三人所负债务，应当承担连带清偿责任。第三人对共同受托人之一所作的意思表示，对其他受托人同样有效。"⟩
    methods := [.literal, .systematic]
    conclusion := "债务与意思表示各自核验。第三人向其中一人所作的意思表示对其他共同受托人同样有效。"
    scopeNote := "仅核清偿关系及意思表示效力，不计算给付额，不判断第2款赔偿或第37条财产负担。"
    externalFacts := ["已核定的同一信托完整名册、处理信托事务对第三人所负债务、第三人向该人的有效意思表示。"] }
  externalEffects

theorem debt_iff (ids : List Nat) (x y : Nat) (d a : FactStatus) :
    (externalEffects ids x y d a).1 = .established ↔
      (x ∈ ids ∧ ∃ z ∈ ids, z ≠ x) ∧ d = .established := by
  rw [externalEffects, FactStatus.and_eq_established_iff, ← membership_iff]
  cases coTrustee ids x <;> simp [FactStatus.ofBool]

theorem declaration_iff (ids : List Nat) (x y : Nat) (d a : FactStatus) :
    (externalEffects ids x y d a).2 = .established ↔
      x ∈ ids ∧ y ∈ ids ∧ y ≠ x ∧ a = .established := by
  have h (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by
    cases b <;> decide
  simp only [externalEffects, FactStatus.and_eq_established_iff, h, membership_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hx, _⟩, hy, ne⟩, ha⟩
    exact ⟨hx, hy, ne, ha⟩
  · rintro ⟨hx, hy, ne, ha⟩
    exact ⟨⟨⟨hx, y, hy, ne⟩, hy, ne⟩, ha⟩

theorem separate_with_external_effect (x y : Nat) (h : x ≠ y) (d : FactStatus) :
    handling [x,y] x .established = (.negated, .established) ∧
    (externalEffects [x,y] x y d .established).2 = .established := by
  exact ⟨two_members [x,y] x y (by simp) (by simp) h .established,
    (declaration_iff [x,y] x y d .established).mpr ⟨by simp, by simp, Ne.symm h, rfl⟩⟩

theorem declaration_pending (ids : List Nat) (x y : Nat)
    (hx : x ∈ ids) (hy : y ∈ ids) (hne : x ≠ y) (d : FactStatus) :
    (externalEffects ids x y d .undetermined).2 = .undetermined := by
  have h := (membership_iff ids x).mpr ⟨hx, y, hy, Ne.symm hne⟩
  simp [externalEffects, h, hy, Ne.symm hne, FactStatus.ofBool, FactStatus.and]

theorem outsider_case :
    externalEffects [1,2] 1 3 .established .established = (.established, .negated) ∧
    externalEffects [1,2] 1 2 .negated .undetermined = (.negated, .undetermined) ∧
    externalEffects [1,2] 1 1 .established .established = (.established, .negated) := by decide

/-! ## 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive CoTrusteesClause where
  | art30p1SelfHandling
  | art30p2AgencyLiability
  | art31p1CoTrusteeDef
  | art31p2JointHandling
  | art31p3Disagreement
  | art32p1JointDebt
  | art32p1ThirdPartyDecl
  | art32p2JointCompensation
  deriving DecidableEq, Repr

@[legal_model] def art30p1Model : LegalModel (List CoTrusteesClause) :=
  agencyRule.reading.source.literalModel
    "受托人应当自己处理信托事务，但信托文件另有规定或者有不得已事由的，可以委托他人代为处理。"
    "仅核对第 30 条第 1 款。"
    [.art30p1SelfHandling]
@[legal_model] def art30p1Map : LegalModel.EnumerationMapping art30p1Model :=
  art30p1Model.mapSingleExplicit "受托人应当自己处理信托事务，但信托文件另有规定或者有不得已事由的，可以委托他人代为处理" [.art30p1SelfHandling]
@[norm_projection] def art30p1Projection : LegalModel.EnumerationProjection art30p1Model :=
  art30p1Map.statement .duty "受托人"
    (decode := art30p1Map.decodeExact
      "应当自己处理信托事务"
      "受托人应当自己处理信托事务，但信托文件另有规定或者有不得已事由的，可以委托他人代为处理")
    (exceptions := ["信托文件另有规定或者有不得已事由的，可以委托他人代为处理"])

@[legal_model] def art30p2Model : LegalModel (List CoTrusteesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 30 "2"
    "受托人依法将信托事务委托他人代理的，应当对他人处理信托事务的行为承担责任。").literalModel
    "受托人依法将信托事务委托他人代理的，应当对他人处理信托事务的行为承担责任。"
    "仅核对第 30 条第 2 款。"
    [.art30p2AgencyLiability]
@[legal_model] def art30p2Map : LegalModel.EnumerationMapping art30p2Model :=
  art30p2Model.mapSingleExplicit "受托人依法将信托事务委托他人代理的，应当对他人处理信托事务的行为承担责任" [.art30p2AgencyLiability]
@[norm_projection] def art30p2Projection : LegalModel.EnumerationProjection art30p2Model :=
  art30p2Map.statement .duty "受托人"
    (decode := art30p2Map.decodeExact
      "应当对他人处理信托事务的行为承担责任"
      "受托人依法将信托事务委托他人代理的，应当对他人处理信托事务的行为承担责任")
    (prerequisites := ["依法将信托事务委托他人代理"])

@[legal_model] def art31p1Model : LegalModel (List CoTrusteesClause) :=
  handlingRule.reading.source.literalModel
    "同一信托的受托人有两个以上的，为共同受托人。"
    "仅核对第 31 条第 1 款。"
    [.art31p1CoTrusteeDef]
@[legal_model] def art31p1Map : LegalModel.EnumerationMapping art31p1Model :=
  art31p1Model.mapSingleExplicit "同一信托的受托人有两个以上的，为共同受托人" [.art31p1CoTrusteeDef]
@[norm_projection] def art31p1Projection : LegalModel.EnumerationProjection art31p1Model :=
  art31p1Map.statement .composition "同一信托的受托人"
    (decode := art31p1Map.decodeExact
      "两个以上的受托人为共同受托人"
      "同一信托的受托人有两个以上的，为共同受托人")
    (prerequisites := ["同一信托的受托人有两个以上"])

@[legal_model] def art31p2Model : LegalModel (List CoTrusteesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 31 "2"
    "共同受托人应当共同处理信托事务，但信托文件规定对某些具体事务由受托人分别处理的，从其规定。").literalModel
    "共同受托人应当共同处理信托事务，但信托文件规定对某些具体事务分别处理的从其规定。"
    "仅核对第 31 条第 2 款。"
    [.art31p2JointHandling]
@[legal_model] def art31p2Map : LegalModel.EnumerationMapping art31p2Model :=
  art31p2Model.mapSingleExplicit "共同受托人应当共同处理信托事务，但信托文件规定对某些具体事务由受托人分别处理的，从其规定" [.art31p2JointHandling]
@[norm_projection] def art31p2Projection : LegalModel.EnumerationProjection art31p2Model :=
  art31p2Map.statement .duty "共同受托人"
    (decode := art31p2Map.decodeExact
      "应当共同处理信托事务"
      "共同受托人应当共同处理信托事务，但信托文件规定对某些具体事务由受托人分别处理的，从其规定")
    (exceptions := ["信托文件规定对某些具体事务由受托人分别处理的，从其规定"])

@[legal_model] def art31p3Model : LegalModel (List CoTrusteesClause) :=
  disagreementRule.reading.source.literalModel
    "共同受托人共同处理信托事务意见不一致时，按信托文件处理；未规定的由委托人、受益人或者其利害关系人决定。"
    "仅核对第 31 条第 3 款。"
    [.art31p3Disagreement]
@[legal_model] def art31p3Map : LegalModel.EnumerationMapping art31p3Model :=
  art31p3Model.mapSingleExplicit "共同受托人共同处理信托事务，意见不一致时，按信托文件规定处理；信托文件未规定的，由委托人、受益人或者其利害关系人决定" [.art31p3Disagreement]
@[norm_projection] def art31p3Projection : LegalModel.EnumerationProjection art31p3Model :=
  art31p3Map.statement .procedure "共同受托人"
    (decode := art31p3Map.decodeExact
      "意见不一致时，按信托文件规定处理；信托文件未规定的，由委托人、受益人或者其利害关系人决定"
      "共同受托人共同处理信托事务，意见不一致时，按信托文件规定处理；信托文件未规定的，由委托人、受益人或者其利害关系人决定")
    (prerequisites := ["共同处理信托事务，意见不一致"])

@[legal_model] def art32p1S1Model : LegalModel (List CoTrusteesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 32 "1"
    "共同受托人处理信托事务对第三人所负债务，应当承担连带清偿责任。").literalModel
    "共同受托人处理信托事务对第三人所负债务，应当承担连带清偿责任。"
    "仅核对第 32 条第 1 款第 1 句。"
    [.art32p1JointDebt]
@[legal_model] def art32p1S1Map : LegalModel.EnumerationMapping art32p1S1Model :=
  art32p1S1Model.mapSingleExplicit "共同受托人处理信托事务对第三人所负债务，应当承担连带清偿责任" [.art32p1JointDebt]
@[norm_projection] def art32p1S1Projection : LegalModel.EnumerationProjection art32p1S1Model :=
  art32p1S1Map.statement .duty "共同受托人"
    (decode := art32p1S1Map.decodeExact
      "应当承担连带清偿责任"
      "共同受托人处理信托事务对第三人所负债务，应当承担连带清偿责任")
    (prerequisites := ["处理信托事务对第三人所负债务"])

@[legal_model] def art32p1S2Model : LegalModel (List CoTrusteesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 32 "1"
    "第三人对共同受托人之一所作的意思表示，对其他受托人同样有效。").literalModel
    "第三人对共同受托人之一所作的意思表示，对其他受托人同样有效。"
    "仅核对第 32 条第 1 款第 2 句。"
    [.art32p1ThirdPartyDecl]
@[legal_model] def art32p1S2Map : LegalModel.EnumerationMapping art32p1S2Model :=
  art32p1S2Model.mapSingleExplicit "第三人对共同受托人之一所作的意思表示，对其他受托人同样有效" [.art32p1ThirdPartyDecl]
@[norm_projection] def art32p1S2Projection : LegalModel.EnumerationProjection art32p1S2Model :=
  art32p1S2Map.statement .effect "第三人"
    (decode := art32p1S2Map.decodeExact
      "对共同受托人之一所作的意思表示，对其他受托人同样有效"
      "第三人对共同受托人之一所作的意思表示，对其他受托人同样有效")

@[legal_model] def art32p2Model : LegalModel (List CoTrusteesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 32 "2"
    "共同受托人之一违反信托目的处分信托财产或者因违背管理职责、处理信托事务不当致使信托财产受到损失的，其他受托人应当承担连带赔偿责任。").literalModel
    "共同受托人之一违反信托目的处分信托财产或因管理失当致损的，其他受托人应当承担连带赔偿责任。"
    "仅核对第 32 条第 2 款。"
    [.art32p2JointCompensation]
@[legal_model] def art32p2Map : LegalModel.EnumerationMapping art32p2Model :=
  art32p2Model.mapSingleExplicit "共同受托人之一违反信托目的处分信托财产或者因违背管理职责、处理信托事务不当致使信托财产受到损失的，其他受托人应当承担连带赔偿责任"
  [.art32p2JointCompensation]
@[norm_projection] def art32p2Projection : LegalModel.EnumerationProjection art32p2Model :=
  art32p2Map.statement .penalty "其他受托人"
    (decode := art32p2Map.decodeExact
      "应当承担连带赔偿责任"
      "共同受托人之一违反信托目的处分信托财产或者因违背管理职责、处理信托事务不当致使信托财产受到损失的，其他受托人应当承担连带赔偿责任")
    (prerequisites := ["共同受托人之一违反信托目的处分信托财产或者因违背管理职责、处理信托事务不当致使信托财产受到损失"])

end CnLaw.Semantics.Trust.CoTrustees
