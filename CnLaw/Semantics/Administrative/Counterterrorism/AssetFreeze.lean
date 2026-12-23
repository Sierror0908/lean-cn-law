import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国反恐怖主义法》公告资产的冻结、解冻与未立即冻结的责任
2015年12月27日通过，2016年1月1日起施行。仅核对2018年4月27日修正并于当日施行的文本。
工信部原文 https://www.miit.gov.cn/jgsj/zfs/fl/art/2022/art_2c79fa5f17834377afffd4cc359392bf.html

按第14条义务、第15条第2款与第95条解冻事由、第83条罚则阅读。
每次查询同一机构、同一财产和同一次公告。分别在履行时和后续审查时评价，不倒推既往责任。
FactStatus 保留未核事实。金额为整数分，拘留为整日。仅验证本条分档，不处理一般减免或第93条后果。
-/
namespace CnLaw.Semantics.Counterterrorism.AssetFreeze
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

@[legal_source] def art14 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_060", "2018-04-27", 14, "1"⟩
  quotation := "金融机构和特定非金融机构对国家反恐怖主义工作领导机构的办事机构公告的恐怖活动组织和人员的资金或者其他资产，应当立即予以冻结，并按照规定及时向国务院公安部门、国家安全部门和反洗钱行政主管部门报告。"

/-- 金融机构、特定非金融机构各自负有义务。 -/
@[legal_model, legal_non_action] inductive Institution where
  | financial | designatedNonfinancial
  deriving DecidableEq

@[legal_model] def institutions : LegalModel (List Institution) :=
  ⟨{ source := art14, methods := [.literal]
     conclusion := "金融机构、特定非金融机构各自负有义务。"
     scopeNote := "特定非金融机构的资格须另核。" },
    [.financial, .designatedNonfinancial]⟩

@[legal_model] def institutionsMapping : LegalModel.EnumerationMapping institutions :=
  { entries := [("金融机构", [.financial]), ("特定非金融机构", [.designatedNonfinancial])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 公告可指向恐怖活动组织或个人，无须二者共同持有。 -/
@[legal_model, legal_non_action] inductive Subject where
  | organization | person
  deriving DecidableEq

@[legal_model] def subjects : LegalModel (List Subject) :=
  ⟨{ source := art14, methods := [.literal]
     conclusion := "公告可指向恐怖活动组织或个人，无须二者共同持有。"
     scopeNote := "限国家反恐怖主义工作领导机构的办事机构公告的对象。" },
    [.organization, .person]⟩

@[legal_model] def subjectsMapping : LegalModel.EnumerationMapping subjects :=
  { entries := [("恐怖活动组织", [.organization]), ("人员", [.person])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 资金和其他资产均在冻结范围内。 -/
@[legal_model, legal_non_action] inductive Asset where
  | funds | other
  deriving DecidableEq

@[legal_model] def assets : LegalModel (List Asset) :=
  ⟨{ source := art14, methods := [.literal]
     conclusion := "资金和其他资产均在冻结范围内。"
     scopeNote := "须核定财产属于公告对象。" },
    [.funds, .other]⟩

@[legal_model] def assetsMapping : LegalModel.EnumerationMapping assets :=
  { entries := [("资金", [.funds]), ("其他资产", [.other])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 报告须覆盖国务院公安部门、国家安全部门和反洗钱行政主管部门三方。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | publicSecurity | stateSecurity | aml
  deriving DecidableEq

@[legal_model] def recipients : LegalModel (List Recipient) :=
  ⟨{ source := art14, methods := [.literal]
     conclusion := "报告须覆盖国务院公安部门、国家安全部门和反洗钱行政主管部门三方。"
     scopeNote := "不推断具体报送渠道和时限。" },
    [.publicSecurity, .stateSecurity, .aml]⟩

@[legal_model] def recipientsMapping : LegalModel.EnumerationMapping recipients :=
  { entries := [("国务院公安部门", [.publicSecurity]), ("国家安全部门", [.stateSecurity]), ("反洗钱行政主管部门", [.aml])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-- 三项分别核定机构属于上述范围、对象已经法定公告、财产属于该对象。 -/
@[legal_model] def duties : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art14, methods := [.literal]
     conclusion := "主体、公告和财产归属同时满足，即须立即冻结并按规定及时报告。"
     scopeNote := "同一次公告下的冻结与报告共用触发条件。"
     externalFacts := ["机构资格、公告机关及对象、资金或其他资产的归属。"] },
    fun institution announced owned => institution.and (announced.and owned)⟩

theorem duties_iff (i a o : FactStatus) :
    duties.expected i a o = .established ↔
      i = .established ∧ a = .established ∧ o = .established := by
  simp [duties, FactStatus.and_eq_established_iff]

/-- 核对已负义务者的履行。每一收报方均分别核定是否按规定及时报告。 -/
@[legal_model] def performance : LegalModel (FactStatus → (Recipient → FactStatus) → FactStatus) :=
  ⟨{ source := art14, methods := [.literal]
     conclusion := "并列义务须全部履行，向部分部门报告不能替代其余报告或立即冻结。"
     scopeNote := "只查已触发的义务。"
     externalFacts := ["冻结是否立即、各方报告是否按规定及时完成。"] },
    fun immediate reported => immediate.and (FactStatus.all (recipients.expected.map reported))⟩

theorem performance_iff (f : FactStatus) (r : Recipient → FactStatus) :
    performance.expected f r = .established ↔
      f = .established ∧ ∀ x, r x = .established := by
  simp [performance, recipients, FactStatus.all, FactStatus.and_eq_established_iff]
  intro _
  constructor
  · rintro ⟨a, b, c⟩ x
    cases x <;> assumption
  · exact fun e => ⟨e _, e _, e _⟩

example : performance.expected .established
    (fun x => if x = .aml then .negated else .established) = .negated := by decide

@[legal_source] def art15 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_060", "2018-04-27", 15, "2"⟩
  quotation := "国家反恐怖主义工作领导机构作出撤销认定的决定的，由国家反恐怖主义工作领导机构的办事机构予以公告；资金、资产已被冻结的，应当解除冻结。"

@[legal_source] def art95 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_060", "2018-04-27", 95, "1"⟩
  quotation := "对依照本法规定查封、扣押、冻结、扣留、收缴的物品、资金等，经审查发现与恐怖主义无关的，应当及时解除有关措施，予以退还。"


/-- 仅查依本法冻结的同一财产。撤销认定与经审查发现无关可分别触发解冻。 -/
@[legal_model] def release : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art15, methods := [.literal, .systematic]
     supporting := [⟨art95, .relatedProvision, "经审查发现无关是独立解除依据，另须退还。"⟩]
     conclusion := "已经冻结且任一事由成立即应解除，不把撤销公告的实际发布加为前提。"
     scopeNote := "仅取两条共通的解除冻结效果，未涵盖公告、退还或其他措施。"
     externalFacts := ["是否依本法已冻结、国家领导机构是否撤销该认定、审查是否发现该财产与恐怖主义无关。"] },
    fun frozen revoked unrelated => frozen.and (revoked.or unrelated)⟩

theorem release_iff (f r u : FactStatus) :
    release.expected f r u = .established ↔
      f = .established ∧ (r = .established ∨ u = .established) := by
  cases f <;> cases r <;> cases u <;> decide

/-- 即使未撤销认定，审查结论仍独立决定此分支，缺证时保留待定。 -/
theorem review_without_revocation (u : FactStatus) :
    release.expected .established .negated u = u := by cases u <;> decide

example : release.expected .established .established .undetermined = .established ∧
    release.expected .negated .established .established = .negated := by decide

@[legal_source] def art83 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_060", "2018-04-27", 83, "1"⟩
  quotation := "金融机构和特定非金融机构对国家反恐怖主义工作领导机构的办事机构公告的恐怖活动组织及恐怖活动人员的资金或者其他资产，未立即予以冻结的，由公安机关处二十万元以上五十万元以下罚款，并对直接负责的董事、高级管理人员和其他直接责任人员处十万元以下罚款；情节严重的，处五十万元以上罚款，并对直接负责的董事、高级管理人员和其他直接责任人员，处十万元以上五十万元以下罚款，可以并处五日以上十五日以下拘留。"

/-- 直接负责的董事、高级管理人员和其他直接责任人员均须单独核责。 -/
@[legal_model, legal_non_action] inductive Responsible where
  | director | senior | other
  deriving DecidableEq

@[legal_model] def persons : LegalModel (List Responsible) :=
  ⟨{ source := art83, methods := [.literal]
     conclusion := "直接负责的董事、高级管理人员和其他直接责任人员均须单独核责。"
     scopeNote := "每次核对一名责任人员，不按职称推定责任。" },
    [.director, .senior, .other]⟩

@[legal_model] def personsMapping : LegalModel.EnumerationMapping persons :=
  { entries := [("直接负责的董事", [.director]), ("高级管理人员", [.senior]), ("其他直接责任人员", [.other])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 公安机关适用第83条的行为要件。第四项是是否立即冻结，不是最终是否冻结。 -/
@[legal_model] def breach : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art83, methods := [.literal, .systematic]
     supporting := [⟨art14, .relatedProvision, "两条公告对象对应，罚则只取未立即冻结。"⟩]
     conclusion := "负有义务且未立即冻结才符合本条行为要件，漏报本身不足。"
     scopeNote := "不处理其他责任，未查明及时性不推定违法。" },
    fun i a o immediate => (duties.expected i a o).and immediate.not⟩

theorem breach_iff (i a o f : FactStatus) :
    breach.expected i a o f = .established ↔
      (i = .established ∧ a = .established ∧ o = .established) ∧ f = .negated := by
  simp only [breach, FactStatus.and_eq_established_iff, duties_iff]
  cases f <;> simp [FactStatus.not]

example : breach.expected .established .established .established .undetermined = .undetermined ∧
    breach.expected .established .established .established .established = .negated := by decide

/-- 对已核定违法的机构及一名已核责人员，核对公安机关拟处的两笔罚款和该人的并处拘留。
严重性由外部核定后分档，false 仅指已确定非严重。零分代表漏罚，none 表示决定不并拘。 -/
@[legal_model] def packageFits : LegalModel (Bool → Nat → Nat → Option Nat → Bool) :=
  ⟨{ source := art83, methods := [.literal]
     conclusion := "两笔罚款均须处，严重档机构罚款仅设下限，只有严重档可选择并拘，以上以下含端点。"
     scopeNote := "仅检查给定档次的组合，不从罚额认定情节或从职务推定责任。"
     assumptions := ["一般档个人罚款无明示下限，按分核对正金额，不设法定一分最低罚额。"]
     externalFacts := ["违法成立、直接责任归属及情节严重性。"] },
    fun serious unit person days =>
      if serious then
        decide (50000000 ≤ unit) && accepts (.band false 100000 500000) person &&
          (match days with
           | none => true
           | some d => decide (5 ≤ d ∧ d ≤ 15))
      else
        accepts (.band false 200000 500000) unit &&
          accepts (.band false 0 100000) person && days.isNone⟩

theorem ordinary_iff (u p : Nat) (d : Option Nat) :
    packageFits.expected false u p d = true ↔
      (20000000 ≤ u ∧ u ≤ 50000000) ∧ (1 ≤ p ∧ p ≤ 10000000) ∧ d = none := by
  cases d <;> simp [packageFits, accepts_band, and_assoc]

theorem serious_iff (u p : Nat) (d : Option Nat) :
    packageFits.expected true u p d = true ↔
      50000000 ≤ u ∧ (10000000 ≤ p ∧ p ≤ 50000000) ∧
        (d = none ∨ ∃ n, d = some n ∧ 5 ≤ n ∧ n ≤ 15) := by
  cases d <;> simp [packageFits, accepts_band, and_assoc]

/-- 跨档比较的是可选方案集合。共同端点不能反推情节，也不说明个案可同时适用两档。 -/
theorem shared_package_iff (u p : Nat) (d : Option Nat) :
    (packageFits.expected false u p d = true ∧ packageFits.expected true u p d = true) ↔
      u = 50000000 ∧ p = 10000000 ∧ d = none := by
  rw [ordinary_iff, serious_iff]
  constructor
  · rintro ⟨⟨_, _, hd⟩, _⟩ <;> grind
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨by decide, by simp⟩

-- 一般档机构门槛和个人漏罚，严重档机构超过五十万元一分不出界。
example : packageFits.expected false 19999999 1 none = false ∧
    packageFits.expected false 20000000 0 none = false ∧
    packageFits.expected false 20000000 1 none = true ∧
    packageFits.expected false 50000001 10000000 none = false ∧
    packageFits.expected true 50000001 10000000 none = true := by decide

-- 同一罚额，区分不并拘与并拘零日，检查两端及相邻日。
example : (let check := packageFits.expected true 50000000 10000000
    [none, some 0, some 4, some 5, some 15, some 16].map check) =
      [true, false, false, true, true, false] := by decide

example : packageFits.expected false 50000000 10000001 none = false ∧
    packageFits.expected true 50000000 9999999 none = false ∧
    packageFits.expected true 50000000 50000000 (some 15) = true ∧
    packageFits.expected true 50000000 50000001 (some 15) = false ∧
    packageFits.expected false 50000000 10000000 (some 5) = false := by decide

/-- 已核定违法和人员责任但严重性未定时，只给两档一致的区间核对结果，不选择处罚档次。 -/
@[legal_model] def checkProposal : LegalModel (FactStatus → Nat → Nat → Option Nat → FactStatus) :=
  ⟨{ source := art83, methods := [.literal]
     conclusion := "按情节区分方案，档次不明时保留两档核对结果的差异。"
     scopeNote := "成立只表示方案符合数额与拘留组合，不授权在事实未清时处罚。"
     assumptions := ["未知时两档同意才肯定，两档均排除才否定。"] },
    fun grade u p d =>
      let ordinary := packageFits.expected false u p d
      let serious := packageFits.expected true u p d
      match grade with
      | .negated => .ofBool ordinary
      | .established => .ofBool serious
      | .undetermined => if ordinary = serious then .ofBool ordinary else .undetermined⟩

theorem pending_grade_iff (u p : Nat) (d : Option Nat) :
    checkProposal.expected .undetermined u p d = .undetermined ↔
      packageFits.expected false u p d ≠ packageFits.expected true u p d := by
  simp only [checkProposal]
  cases packageFits.expected false u p d <;> cases packageFits.expected true u p d <;> decide

example : checkProposal.expected .undetermined 50000000 10000000 none = .established ∧
    checkProposal.expected .undetermined 50000000 10000000 (some 5) = .undetermined ∧
    checkProposal.expected .undetermined 50000000 10000000 (some 4) = .negated := by decide


/-! ## NormVerify 逐条原文—规则对照投影（第 14、15、83、95 条） -/

/-- 第 14、15、83、95 条逐条机器核验规范项。 -/
@[legal_model, legal_non_action] inductive AssetFreezeNormClause where
  | art14p1r0
  | art15p2r0
  | art15p2r1
  | art83p1r0
  | art95p1r0
  deriving DecidableEq

-- 第 14 条
@[legal_model] def nvart14p1r0Model : LegalModel (List AssetFreezeNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 14 "1" "金融机构和特定非金融机构对国家反恐怖主义工作领导机构的办事机构公告的恐怖活动组织和人员的资金或者其他资产，应当立即予以冻结，并按照规定及时向国务院公安部门、国家安全部门和反洗钱行政主管部门报告。").literalModel
    "第 14 条第 1 款/项规范（记录 0）。"
    "仅核对第 14 条第 1 款/项对应规范。"
    [.art14p1r0]

@[legal_model] def nvart14p1r0Mapping : LegalModel.EnumerationMapping nvart14p1r0Model :=
  nvart14p1r0Model.mapSingleExplicit "金融机构和特定非金融机构对国家反恐怖主义工作领导机构的办事机构公告的恐怖活动组织和人员的资金或者其他资产，应当立即予以冻结，并按照规定及时向国务院公安部门、国家安全部门和反洗钱行政主管部门报告"
  [.art14p1r0]

@[norm_projection] def nvart14p1r0Projection : LegalModel.EnumerationProjection nvart14p1r0Model :=
  nvart14p1r0Mapping.statement .duty "金融机构和特定非金融机构"
    (decode := nvart14p1r0Mapping.decodeExact "立即予以冻结，并按照规定及时向国务院公安部门、国家安全部门和反洗钱行政主管部门报告" "金融机构和特定非金融机构对国家反恐怖主义工作领导机构的办事机构公告的恐怖活动组织和人员的资金或者其他资产，应当立即予以冻结，并按照规定及时向国务院公安部门、国家安全部门和反洗钱行政主管部门报告")
    (prerequisites := ["对国家反恐怖主义工作领导机构的办事机构公告的恐怖活动组织和人员的资金或者其他资产"])
    (proceduralTiming := some "立即")

-- 第 15 条
@[legal_model] def nvart15p2r0Model : LegalModel (List AssetFreezeNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 15 "2" "国家反恐怖主义工作领导机构作出撤销认定的决定的，由国家反恐怖主义工作领导机构的办事机构予以公告；").literalModel
    "第 15 条第 2 款/项规范（记录 0）。"
    "仅核对第 15 条第 2 款/项对应规范。"
    [.art15p2r0]

@[legal_model] def nvart15p2r0Mapping : LegalModel.EnumerationMapping nvart15p2r0Model :=
  nvart15p2r0Model.mapSingleExplicit "国家反恐怖主义工作领导机构作出撤销认定的决定的，由国家反恐怖主义工作领导机构的办事机构予以公告" [.art15p2r0]

@[norm_projection] def nvart15p2r0Projection : LegalModel.EnumerationProjection nvart15p2r0Model :=
  nvart15p2r0Mapping.statement .procedure "国家反恐怖主义工作领导机构的办事机构"
    (decode := nvart15p2r0Mapping.decodeExact "予以公告" "国家反恐怖主义工作领导机构作出撤销认定的决定的，由国家反恐怖主义工作领导机构的办事机构予以公告")
    (prerequisites := ["国家反恐怖主义工作领导机构作出撤销认定的决定"])

@[legal_model] def nvart15p2r1Model : LegalModel (List AssetFreezeNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 15 "2" "资金、资产已被冻结的，应当解除冻结。").literalModel
    "第 15 条第 2 款/项规范（记录 1）。"
    "仅核对第 15 条第 2 款/项对应规范。"
    [.art15p2r1]

@[legal_model] def nvart15p2r1Mapping : LegalModel.EnumerationMapping nvart15p2r1Model :=
  nvart15p2r1Model.mapSingleExplicit "资金、资产已被冻结的，应当解除冻结" [.art15p2r1]

@[norm_projection] def nvart15p2r1Projection : LegalModel.EnumerationProjection nvart15p2r1Model :=
  nvart15p2r1Mapping.statement .duty "国家反恐怖主义工作领导机构的办事机构"
    (decode := nvart15p2r1Mapping.decodeExact "解除冻结" "资金、资产已被冻结的，应当解除冻结")
    (prerequisites := ["资金、资产已被冻结"])

-- 第 83 条
@[legal_model] def nvart83p1r0Model : LegalModel (List AssetFreezeNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 83 "1" "金融机构和特定非金融机构对国家反恐怖主义工作领导机构的办事机构公告的恐怖活动组织及恐怖活动人员的资金或者其他资产，未立即予以冻结的，由公安机关处二十万元以上五十万元以下罚款，并对直接负责的董事、高级管理人员和其他直接责任人员处十万元以下罚款；情节严重的，处五十万元以上罚款，并对直接负责的董事、高级管理人员和其他直接责任人员，处十万元以上五十万元以下罚款，可以并处五日以上十五日以下拘留。").literalModel
    "第 83 条第 1 款/项规范（记录 0）。"
    "仅核对第 83 条第 1 款/项对应规范。"
    [.art83p1r0]

@[legal_model] def nvart83p1r0Mapping : LegalModel.EnumerationMapping nvart83p1r0Model :=
  nvart83p1r0Model.mapSingleExplicit "金融机构和特定非金融机构对国家反恐怖主义工作领导机构的办事机构公告的恐怖活动组织及恐怖活动人员的资金或者其他资产，未立即予以冻结的，由公安机关处二十万元以上五十万元以下罚款，并对直接负责的董事、高级管理人员和其他直接责任人员处十万元以下罚款；情节严重的，处五十万元以上罚款，并对直接负责的董事、高级管理人员和其他直接责任人员，处十万元以上五十万元以下罚款，可以并处五日以上十五日以下拘留"
  [.art83p1r0]

@[norm_projection] def nvart83p1r0Projection : LegalModel.EnumerationProjection nvart83p1r0Model :=
  nvart83p1r0Mapping.statement .penalty "金融机构和特定非金融机构"
    (decode := nvart83p1r0Mapping.decodeExact "由公安机关处二十万元以上五十万元以下罚款，并对直接负责的董事、高级管理人员和其他直接责任人员处十万元以下罚款；情节严重的，处五十万元以上罚款，并对直接负责的董事、高级管理人员和其他直接责任人员，处十万元以上五十万元以下罚款，可以并处五日以上十五日以下拘留" "金融机构和特定非金融机构对国家反恐怖主义工作领导机构的办事机构公告的恐怖活动组织及恐怖活动人员的资金或者其他资产，未立即予以冻结的，由公安机关处二十万元以上五十万元以下罚款，并对直接负责的董事、高级管理人员和其他直接责任人员处十万元以下罚款；情节严重的，处五十万元以上罚款，并对直接负责的董事、高级管理人员和其他直接责任人员，处十万元以上五十万元以下罚款，可以并处五日以上十五日以下拘留")
    (prerequisites := ["对国家反恐怖主义工作领导机构的办事机构公告的恐怖活动组织及恐怖活动人员的资金或者其他资产，未立即予以冻结"])
    (quantityConstraint := some "二十万元以上五十万元以下罚款；直接责任人员十万元以下罚款；情节严重：五十万元以上罚款；直接责任人员十万元以上五十万元以下罚款；可以并处五日以上十五日以下拘留")

-- 第 95 条
@[legal_model] def nvart95p1r0Model : LegalModel (List AssetFreezeNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_060", "2018-04-27"⟩ 95 "1" "对依照本法规定查封、扣押、冻结、扣留、收缴的物品、资金等，经审查发现与恐怖主义无关的，应当及时解除有关措施，予以退还。").literalModel
    "第 95 条第 1 款/项规范（记录 0）。"
    "仅核对第 95 条第 1 款/项对应规范。"
    [.art95p1r0]

@[legal_model] def nvart95p1r0Mapping : LegalModel.EnumerationMapping nvart95p1r0Model :=
  nvart95p1r0Model.mapSingleExplicit "对依照本法规定查封、扣押、冻结、扣留、收缴的物品、资金等，经审查发现与恐怖主义无关的，应当及时解除有关措施，予以退还" [.art95p1r0]

@[norm_projection] def nvart95p1r0Projection : LegalModel.EnumerationProjection nvart95p1r0Model :=
  nvart95p1r0Mapping.statement .duty "有关部门"
    (decode := nvart95p1r0Mapping.decodeExact "应当及时解除有关措施，予以退还" "对依照本法规定查封、扣押、冻结、扣留、收缴的物品、资金等，经审查发现与恐怖主义无关的，应当及时解除有关措施，予以退还")
    (prerequisites := ["对依照本法规定查封、扣押、冻结、扣留、收缴的物品、资金等，经审查发现与恐怖主义无关"])

end CnLaw.Semantics.Counterterrorism.AssetFreeze
