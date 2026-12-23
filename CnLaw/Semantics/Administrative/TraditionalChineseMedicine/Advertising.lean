import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国中医药法》第十九条、第五十七条：中医医疗广告

2016-12-25 通过，依第六十三条自 2017-07-01 施行。版本键取通过日 2016-12-25。
官方全文 https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_6955e10a898d449b8b8adb3b0f25f25d.html

先查拟发布内容，再对实际发布行为分别判断撤销、后续申请限制和转致。
-/

namespace CnLaw.Semantics.TCM.Advertising
open CnLaw CnLaw.Organization

@[legal_source] def art19 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_063", "2016-12-25", 19, "1"⟩
  quotation := "医疗机构发布中医医疗广告，应当经所在地省、自治区、直辖市人民政府中医药主管部门审查批准；未经审查批准，不得发布。发布的中医医疗广告内容应当与经审查批准的内容相符合，并符合《中华人民共和国广告法》的有关规定。"

/-- 核验的是所在地省级中医药主管部门的批准。只有已批准才比较内容。 -/
@[legal_model, legal_non_action] inductive Review where
  | unapproved
  | approved (matchesContent : FactStatus)
  | unknown
  deriving DecidableEq

attribute [legal_auxiliary "批准事实尚未核定的证据状态，条文未明列"] Review.unknown

/-- 医疗机构拟发布中医医疗广告时，第十九条所列条件是否齐备。 -/
@[legal_model] def compliant (review : Review) (adLawCompliant : FactStatus) : FactStatus :=
  match review with
  | .unapproved => .negated
  | .approved same => same.and adLawCompliant
  | .unknown => FactStatus.undetermined.and adLawCompliant

@[legal_model] def publicationRule : LegalModel (Review → FactStatus → FactStatus) :=
  ⟨{ source := art19
     methods := [.literal]
     conclusion := "未经批准不得发布；内容相符和符合广告法是并列要求。"
     scopeNote := "限医疗机构的中医医疗广告，不认定其他许可或实际发布。"
     externalFacts := ["批准机关、地域、批准效力、内容比对及广告法合规性均须核定。"] },
   compliant⟩

theorem compliant_iff (r : Review) (a : FactStatus) :
    compliant r a = .established ↔ r = .approved .established ∧ a = .established := by
  cases r <;> simp [compliant, FactStatus.and_eq_established_iff]

theorem approval_limits (a : FactStatus) :
    compliant .unapproved a = .negated ∧
    compliant (.approved .negated) a = .negated ∧
    (compliant .unknown a = .undetermined ↔ a ≠ .negated) := by
  cases a <;> decide

example :
    compliant (.approved .established) .established = .established ∧
    compliant (.approved .established) .negated = .negated ∧
    compliant (.approved .undetermined) .established = .undetermined ∧
    compliant .unknown .negated = .negated := by decide

@[legal_source] def art57p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_063", "2016-12-25", 57, "1"⟩
  quotation := "违反本法规定，发布的中医医疗广告内容与经审查批准的内容不相符的，由原审查部门撤销该广告的审查批准文件，一年内不受理该医疗机构的广告审查申请。"

/-- 两条明示的批准与内容比对情形。已获批但比对未定仍可输入，不列作法定词项。 -/
@[legal_model] def reviewStates : LegalModel (List Review) :=
  ⟨{ source := art19
     methods := [.literal, .systematic]
     conclusion := "区分未经审查批准、已批准且内容相符、已批准但内容不符。"
     scopeNote := "限中医医疗广告的批准与内容比对，不判断是否已发布。"
     supporting := [⟨art57p1, .relatedProvision, "明示与经审查批准的内容不相符的情形。"⟩]
     externalFacts := ["批准效力及内容比对结果须另行核定。"] },
   [.unapproved, .approved .established, .approved .negated]⟩

@[legal_model] def reviewMapping : LegalModel.EnumerationMapping reviewStates :=
  { entries := [("未经审查批准", [.unapproved]),
      ("与经审查批准的内容相符合", [.approved .established]),
      ("与经审查批准的内容不相符", [.approved .negated])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by exact List.Perm.refl _ }

/-- published 指该医疗机构已发布该中医医疗广告。输出为原审查部门应撤销该文件。 -/
@[legal_model] def revoke (published : FactStatus) (r : Review) : FactStatus :=
  published.and (match r with
    | .unapproved => .negated
    | .approved same => same.not
    | .unknown => .undetermined)

@[legal_model] def revocationRule : LegalModel (FactStatus → Review → FactStatus) :=
  ⟨{ source := art57p1
     methods := [.literal]
     conclusion := "发布且与批准内容不符触发原审查部门撤销；从未获批无该批准文件可撤。"
     scopeNote := "仅判断本款撤销义务，不推定已执行。"
     supporting := [⟨art19, .relatedProvision, "发布前批准和内容相符要求。"⟩]
     externalFacts := ["医疗机构发布中医医疗广告的事实及相应批准、内容比对结果。"] },
   revoke⟩

theorem revoke_iff (p : FactStatus) (r : Review) :
    revoke p r = .established ↔ p = .established ∧ r = .approved .negated := by
  cases r with
  | approved same => cases same <;> simp [revoke, FactStatus.and_eq_established_iff, FactStatus.not]
  | _ => simp [revoke, FactStatus.and_eq_established_iff]

/-- 原审查部门收到后续广告审查申请。负数表示期间尚未开始，0 表示期间内，
正数表示已满的法定年数。起算、届满和申请时点未核定时传 none。 -/
@[legal_model] def refuse (p : FactStatus) (r : Review) (sameInstitution : FactStatus)
    (elapsedYears : Option Int) : FactStatus :=
  (revoke p r).and (sameInstitution.and (match elapsedYears with
    | none => .undetermined
    | some n => FactStatus.ofBool (decide (0 ≤ n ∧ n < 1))))

@[legal_model] def applicationRule :
    LegalModel (FactStatus → Review → FactStatus → Option Int → FactStatus) :=
  ⟨{ source := art57p1
     methods := [.literal]
     conclusion := "撤销事由成立时，一年内不受理该机构的广告审查申请，不限于原广告。"
     scopeNote := "仅判断本款不受理事由；期满不当然批准或受理。"
     assumptions := ["以已满法定年数表示期间位置，期前用负值，不折算固定天数。"]
     externalFacts := ["发布与批准事实、申请机构同一性、法定期间起止与申请所处期间。"] },
   refuse⟩

theorem refuse_iff (p : FactStatus) (r : Review) (s : FactStatus) (y : Option Int) :
    refuse p r s y = .established ↔
      p = .established ∧ r = .approved .negated ∧ s = .established ∧ y = some 0 := by
  cases y with
  | none => simp [refuse, FactStatus.and_eq_established_iff]
  | some n =>
    have h : (0 ≤ n ∧ n < 1) ↔ n = 0 := by omega
    by_cases hn : n = 0 <;> simp [refuse, FactStatus.and_eq_established_iff, revoke_iff, h, hn, and_assoc,
      FactStatus.ofBool]

theorem missing_period (p : FactStatus) (r : Review) (s : FactStatus) :
    refuse p r s none = .undetermined ↔ revoke p r ≠ .negated ∧ s ≠ .negated := by
  unfold refuse
  cases revoke p r <;> cases s <;> decide

@[legal_source] def art57p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_063", "2016-12-25", 57, "2"⟩
  quotation := "违反本法规定，发布中医医疗广告有前款规定以外违法行为的，依照《中华人民共和国广告法》的规定给予处罚。"

/-- other 指除未获批和内容不符之外另经核定的违法行为。 -/
@[legal_model] def refer (p : FactStatus) (r : Review) (other : FactStatus) : FactStatus :=
  p.and (other.or (match r with
    | .unapproved => .established
    | .approved _ => .negated
    | .unknown => .undetermined))

@[legal_model] def referralRule : LegalModel (FactStatus → Review → FactStatus → FactStatus) :=
  ⟨{ source := art57p2
     methods := [.literal, .systematic]
     conclusion := "未经批准发布违反第十九条，归入前款以外行为；按行为区分，内容不符不吸收另项违法。"
     scopeNote := "仅转致广告法，不决定具体处罚、行为个数或能否并罚。"
     supporting := [⟨art19, .relatedProvision, "未获批准即发布的禁止依据。"⟩,
       ⟨art57p1, .relatedProvision, "前款特指内容不符。"⟩]
     externalFacts := ["实际发布、批准状态及是否另有本款所指违法行为。"] },
   refer⟩

theorem refer_iff (p : FactStatus) (r : Review) (o : FactStatus) :
    refer p r o = .established ↔
      p = .established ∧ (r = .unapproved ∨ o = .established) := by
  cases r <;> cases o <;> simp [refer, FactStatus.and_eq_established_iff, FactStatus.or]

/- 合成对照：不发布、未获批发布、内容不符、另项违法、证据不足。 -/
example :
    revoke .negated (.approved .negated) = .negated ∧
    revoke .established .unapproved = .negated ∧
    refer .established .unapproved .negated = .established ∧
    revoke .established (.approved .negated) = .established ∧
    refer .established (.approved .negated) .negated = .negated ∧
    refer .established (.approved .negated) .established = .established ∧
    revoke .established .unknown = .undetermined ∧
    refer .established .unknown .negated = .undetermined := by decide

example :
    refuse .established (.approved .negated) .established (some (-1)) = .negated ∧
    refuse .established (.approved .negated) .established (some 0) = .established ∧
    refuse .established (.approved .negated) .established (some 1) = .negated ∧
    refuse .established (.approved .negated) .negated (some 0) = .negated ∧
    refuse .established (.approved .negated) .established none = .undetermined := by decide

/-! ## 法条原文规范抽取对照投影（第 19 条、第 57 条） -/

@[legal_model, legal_non_action] inductive AdvertisingNormClause where
  | art19Approval | art19UnapprovedBar | art19ContentDuty
  | art57RevokeAndBar | art57AdLawReferral
  deriving DecidableEq, Repr

@[legal_model] def art19ApprovalScope : LegalModel (List AdvertisingNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_063", "2016-12-25"⟩ 19 "1" "医疗机构发布中医医疗广告，应当经所在地省、自治区、直辖市人民政府中医药主管部门审查批准")
    "医疗机构发布中医医疗广告须经省级中医药主管部门审查批准。"
    "限第19条第1款审批程序分句。" [.art19Approval]
@[legal_model] def art19ApprovalMapping :=
  art19ApprovalScope.mapSingleExplicit "医疗机构发布中医医疗广告，应当经所在地省、自治区、直辖市人民政府中医药主管部门审查批准" [.art19Approval]
@[norm_projection] def art19ApprovalProjection :=
  art19ApprovalMapping.statement .procedure "医疗机构"
    (decode := art19ApprovalMapping.decodeExact "发布中医医疗广告，应当经所在地省、自治区、直辖市人民政府中医药主管部门审查批准" "医疗机构发布中医医疗广告，应当经所在地省、自治区、直辖市人民政府中医药主管部门审查批准") (prerequisites := ["发布中医医疗广告"])

@[legal_model] def art19UnapprovedBarScope : LegalModel (List AdvertisingNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_063", "2016-12-25"⟩ 19 "1" "未经审查批准，不得发布。")
    "未经审查批准禁止发布中医医疗广告。"
    "限第19条第1款禁令分句。" [.art19UnapprovedBar]
@[legal_model] def art19UnapprovedBarMapping :=
  art19UnapprovedBarScope.mapSingleExplicit "未经审查批准，不得发布。" [.art19UnapprovedBar]
@[norm_projection] def art19UnapprovedBarProjection :=
  art19UnapprovedBarMapping.statement .prohibition "医疗机构"
    (decode := art19UnapprovedBarMapping.decodeExact "未经审查批准发布中医医疗广告" "未经审查批准，不得发布。")
    (prerequisites := ["未经审查批准"])

@[legal_model] def art19ContentDutyScope : LegalModel (List AdvertisingNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_063", "2016-12-25"⟩ 19 "1" "发布的中医医疗广告内容应当与经审查批准的内容相符合，并符合《中华人民共和国广告法》的有关规定。")
    "已发布中医医疗广告内容须与批准内容相符并符合广告法。"
    "限第19条第1款内容相符与广告法合规义务分句。" [.art19ContentDuty]
@[legal_model] def art19ContentDutyMapping :=
  art19ContentDutyScope.mapSingleExplicit "发布的中医医疗广告内容应当与经审查批准的内容相符合，并符合《中华人民共和国广告法》的有关规定。" [.art19ContentDuty]
@[norm_projection] def art19ContentDutyProjection :=
  art19ContentDutyMapping.statement .duty "发布中医医疗广告的医疗机构"
    (decode := art19ContentDutyMapping.decodeExact "发布的中医医疗广告内容应当与经审查批准的内容相符合，并符合《中华人民共和国广告法》的有关规定" "发布的中医医疗广告内容应当与经审查批准的内容相符合，并符合《中华人民共和国广告法》的有关规定。")

@[legal_model] def art57RevokeAndBarScope : LegalModel (List AdvertisingNormClause) :=
  LegalModel.literal art57p1
    "发布内容与批准内容不符时，原审查部门撤销批准文件并一年内不受理申请。"
    "限第57条第1款罚则。" [.art57RevokeAndBar]
@[legal_model] def art57RevokeAndBarMapping :=
  art57RevokeAndBarScope.mapSingleExplicit "违反本法规定，发布的中医医疗广告内容与经审查批准的内容不相符的，由原审查部门撤销该广告的审查批准文件，一年内不受理该医疗机构的广告审查申请。"
  [.art57RevokeAndBar]
@[norm_projection] def art57RevokeAndBarProjection :=
  art57RevokeAndBarMapping.statement .penalty "发布中医医疗广告的医疗机构"
    (decode := art57RevokeAndBarMapping.decodeExact "由原审查部门撤销该广告的审查批准文件，一年内不受理该医疗机构的广告审查申请" "违反本法规定，发布的中医医疗广告内容与经审查批准的内容不相符的，由原审查部门撤销该广告的审查批准文件，一年内不受理该医疗机构的广告审查申请。")
    (prerequisites := ["违反本法规定", "发布的中医医疗广告内容与经审查批准的内容不相符"])
    (proceduralTiming := some "一年内")
    (quantityConstraint := some "一年")

@[legal_model] def art57AdLawReferralScope : LegalModel (List AdvertisingNormClause) :=
  LegalModel.literal art57p2
    "前款规定以外的违法发布中医医疗广告行为依广告法处罚。"
    "限第57条第2款转致罚则。" [.art57AdLawReferral]
@[legal_model] def art57AdLawReferralMapping :=
  art57AdLawReferralScope.mapSingleExplicit "违反本法规定，发布中医医疗广告有前款规定以外违法行为的，依照《中华人民共和国广告法》的规定给予处罚。" [.art57AdLawReferral]
@[norm_projection] def art57AdLawReferralProjection :=
  art57AdLawReferralMapping.statement .penalty "发布中医医疗广告的医疗机构"
    (decode := art57AdLawReferralMapping.decodeExact "依照《中华人民共和国广告法》的规定给予处罚" "违反本法规定，发布中医医疗广告有前款规定以外违法行为的，依照《中华人民共和国广告法》的规定给予处罚。")
    (prerequisites := ["违反本法规定", "发布中医医疗广告有前款规定以外违法行为"])

end CnLaw.Semantics.TCM.Advertising
