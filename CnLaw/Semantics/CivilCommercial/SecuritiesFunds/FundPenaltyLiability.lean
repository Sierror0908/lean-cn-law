import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.SecuritiesFunds.ProhibitedActs

/-!
# 基金财产违法行为的罚则分工与罚款区间

《中华人民共和国证券投资基金法》（2015 年修正，`cn_03_018`）第 129 条第 1 款、第 130 条。
基金财产禁止投资与活动、关联交易程序由 `ProhibitedActs` 模块承担；本模块只补充：

1. 第 129 条与第 130 条对第 73 条各项与第 2 款的分工；
2. 第 130 条「除依照证券法处罚外」另加从业资格处分的并列结构及受罚主体；
3. 第 129 条对单位与责任人员两档罚款区间的含本数边界。

金额按人民币分计，零 `sorry`、零 `native_decide`、零自定义公理。
-/

namespace CnLaw.Semantics.SecuritiesFunds.FundPenaltyLiability

open CnLaw
open CnLaw.Semantics.SecuritiesFunds.ProhibitedActs

/-! ## 法源 -/

@[legal_source] def fundLawArt129 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_018", "2015-04-24", ArticleId.ordinary 129, "1"⟩
  quotation := "有本法第七十三条第一款第一项至第五项和第七项所列行为之一，或者违反本法第七十三条第二款规定的，责令改正，处十万元以上一百万元以下罚款；对直接负责的主管人员和其他直接责任人员给予警告，暂停或者撤销基金从业资格，并处三万元以上三十万元以下罚款。"

@[legal_source] def fundLawArt130 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_018", "2015-04-24", ArticleId.ordinary 130, "1"⟩
  quotation := "基金管理人、基金托管人有本法第七十三条第一款第六项规定行为的，除依照《中华人民共和国证券法》的有关规定处罚外，对直接负责的主管人员和其他直接责任人员暂停或者撤销基金从业资格。"

/-! ## 第 129 条与第 130 条的通道 -/

/-- 两条罚则条文对第 73 条违法行为的覆盖通道。 -/
@[legal_auxiliary "按第 129 条与第 130 条两档罚则条文划分的结果编码，具体归类由 penaltyChannel 承担"]
inductive PenaltyChannel where
  /-- 基金法第 129 条第 1 款。 -/
  | article129
  /-- 基金法第 130 条。 -/
  | article130
  deriving DecidableEq, Repr

/-- 第 73 条第 1 款各项与第 2 款的罚则通道。 -/
@[legal_model] def penaltyChannel : ProhibitedKind → PenaltyChannel
  | .underwriting => .article129
  | .lendingOrGuarantee => .article129
  | .unlimitedLiability => .article129
  | .otherFundUnits => .article129
  | .investInManagerOrCustodian => .article129
  | .insiderOrManipulation => .article130
  | .otherProhibited => .article129

/-- 违反第 73 条第 2 款的关联交易责任走第 129 条第 1 款。 -/
@[legal_model] def relatedPartyPenaltyChannel : PenaltyChannel := .article129

/-- 第 130 条的结构：证券法处罚与从业资格处分并列，不能择一。 -/
@[legal_model] structure Article130Outcome where
  /-- 是否依照证券法给予处罚。 -/
  securitiesLawPenalty : Bool
  /-- 是否暂停或者撤销基金从业资格。 -/
  qualificationSanction : Bool
  deriving DecidableEq, Repr

/-- 第 130 条要求的两项后果同时具备。 -/
@[legal_model] def article130Complete (o : Article130Outcome) : Bool :=
  o.securitiesLawPenalty && o.qualificationSanction

/-- 第 130 条的受罚主体：直接负责的主管人员和其他直接责任人员。 -/
@[legal_model] structure Article130Subject where
  /-- 是否为直接负责的主管人员或直接责任人员。 -/
  isResponsiblePerson : Bool
  deriving DecidableEq, Repr

/-- 第 130 条只适用于责任人员，不覆盖基金管理人本身。 -/
@[legal_model] def article130AppliesTo (s : Article130Subject) : Bool :=
  s.isResponsiblePerson

/-- 罚则通道综合解释模型。主体范围由 `article130AppliesTo` 和 `article130Rule` 单独承担。 -/
@[legal_model] def penaltyChannelRule :
    LegalModel (ProhibitedKind → PenaltyChannel × PenaltyChannel) :=
  ⟨{ source := fundLawArt129
     methods := [.literal, .systematic, .purposive]
     supporting :=
       [⟨fundLawArt130, .relatedProvision,
         "第 130 条只点名第 73 条第 1 款第（六）项，并明确在证券法处罚之外另对责任人员作资格处分。"⟩]
     conclusion := "第 129 条第 1 款覆盖第 73 条第 1 款第（一）至（五）、（七）项及违反第 2 款的行为；第 130 条只覆盖第 73 条第 1 款第（六）项。"
     scopeNote := "只核对罚则条文通道，不评价具体行政处罚裁量；责任人员主体范围由 article130AppliesTo 与 article130Rule 承担。"
     assumptions := ["第 73 条各项归类沿用 ProhibitedActs 的 ProhibitedKind 枚举。"]
     externalFacts := ["被指控行为所属的第 73 条项次或是否违反第 2 款。"] },
   fun k => (penaltyChannel k, relatedPartyPenaltyChannel)⟩

/-- 第 130 条后果与主体综合解释模型。 -/
@[legal_model] def article130Rule :
    LegalModel (Article130Outcome × Article130Subject → Bool × Bool) :=
  ⟨{ source := fundLawArt130
     methods := [.literal, .systematic]
     conclusion := "第 130 条以依照证券法处罚与对直接负责的主管人员和其他直接责任人员暂停或撤销基金从业资格为并列后果，基金管理人本身不是该条资格处分的对象。"
     scopeNote := "只核验第 130 条的后果结构与主体范围，不判断证券法具体处罚幅度。"
     assumptions := ["责任人员范围以行政处罚认定的直接负责主管人员和其他直接责任人员为准。"]
     externalFacts := ["是否已依证券法处罚、是否作出资格处分、受罚主体是否为责任人员。"] },
   fun p => (article130Complete p.1, article130AppliesTo p.2)⟩

/-! ## 第 129 条第 1 款的罚款区间（人民币分） -/

/-- 单位罚款下限：十万元。 -/
@[legal_model] def entityFineFloor : Nat := 10_000_000

/-- 单位罚款上限：一百万元。 -/
@[legal_model] def entityFineCeiling : Nat := 100_000_000

/-- 责任人员罚款下限：三万元。 -/
@[legal_model] def personFineFloor : Nat := 3_000_000

/-- 责任人员罚款上限：三十万元。 -/
@[legal_model] def personFineCeiling : Nat := 30_000_000

/-- 单位罚款是否落在「十万元以上一百万元以下」区间。 -/
@[legal_model] def withinEntityFineBand (fen : Nat) : Bool :=
  decide (entityFineFloor ≤ fen ∧ fen ≤ entityFineCeiling)

/-- 责任人员罚款是否落在「三万元以上三十万元以下」区间。 -/
@[legal_model] def withinPersonFineBand (fen : Nat) : Bool :=
  decide (personFineFloor ≤ fen ∧ fen ≤ personFineCeiling)

/-- 第 129 条罚款区间综合解释模型。 -/
@[legal_model] def fineBandRule :
    LegalModel (Nat × Nat → Bool × Bool) :=
  ⟨{ source := fundLawArt129
     methods := [.literal]
     conclusion := "第 129 条第 1 款对基金管理人、基金托管人处十万元以上一百万元以下罚款，对直接负责的主管人员和其他直接责任人员处三万元以上三十万元以下罚款；「以下」含本数。"
     scopeNote := "只核验罚款区间边界与主体对应关系，不计算违法所得倍数或其他罚则。"
     assumptions := ["金额统一折算为人民币分；「以上」「以下」均含本数。"]
     externalFacts := ["拟处罚金额及受罚主体是单位还是责任人员。"] },
   fun p => (withinEntityFineBand p.1, withinPersonFineBand p.2)⟩

/-! ## 定理 -/

/-- 只有第（六）项落到第 130 条。 -/
theorem item6_only_uses_article130 :
    ∀ i, penaltyChannel i = .article130 → i = .insiderOrManipulation := by
  intro i h
  cases i <;> simp [penaltyChannel] at h ⊢

/-- 第 129 条覆盖的六项。 -/
theorem article129_covers_six_items :
    penaltyChannel .underwriting = .article129 ∧
      penaltyChannel .lendingOrGuarantee = .article129 ∧
      penaltyChannel .unlimitedLiability = .article129 ∧
      penaltyChannel .otherFundUnits = .article129 ∧
      penaltyChannel .investInManagerOrCustodian = .article129 ∧
      penaltyChannel .otherProhibited = .article129 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 第 2 款与第（六）项走不同通道。 -/
theorem related_party_not_under_article130 :
    relatedPartyPenaltyChannel ≠ penaltyChannel .insiderOrManipulation := by decide

/-- 第 130 条两项后果并列，只满足一项不算完成本条。 -/
theorem article130_requires_both :
    article130Complete ⟨true, false⟩ = false ∧
      article130Complete ⟨false, true⟩ = false ∧
      article130Complete ⟨true, true⟩ = true := by
  refine ⟨rfl, rfl, rfl⟩

/-- 第 130 条对任意输入返回真，当且仅当两项后果均为真。 -/
theorem article130_complete_iff (o : Article130Outcome) :
    article130Complete o = true ↔
      o.securitiesLawPenalty = true ∧ o.qualificationSanction = true := by
  rcases o with ⟨securitiesLawPenalty, qualificationSanction⟩
  cases securitiesLawPenalty <;> cases qualificationSanction <;> simp [article130Complete]

/-- 基金管理人本身不落入第 130 条责任人员主体。 -/
theorem article130_not_for_manager_entity :
    article130AppliesTo ⟨false⟩ = false := rfl

/-- 第 130 条主体判断对任意输入返回真，当且仅当该主体是责任人员。 -/
theorem article130_applies_iff (s : Article130Subject) :
    article130AppliesTo s = true ↔ s.isResponsiblePerson = true := by
  rcases s with ⟨isResponsiblePerson⟩
  cases isResponsiblePerson <;> simp [article130AppliesTo]

/-- 第 129 条两档罚款的四个法定数值边界。 -/
theorem fine_band_constants :
    entityFineFloor = 10_000_000 ∧ entityFineCeiling = 100_000_000 ∧
      personFineFloor = 3_000_000 ∧ personFineCeiling = 30_000_000 := by
  decide

/-- 单位罚款区间对任意分值成立，当且仅当分值落在法定十万元至一百万元之间。 -/
theorem entity_fine_band_iff (fen : Nat) :
    withinEntityFineBand fen = true ↔ 10_000_000 ≤ fen ∧ fen ≤ 100_000_000 := by
  unfold withinEntityFineBand entityFineFloor entityFineCeiling
  simp only [decide_eq_true_eq]

/-- 责任人员罚款区间对任意分值成立，当且仅当分值落在法定三万元至三十万元之间。 -/
theorem person_fine_band_iff (fen : Nat) :
    withinPersonFineBand fen = true ↔ 3_000_000 ≤ fen ∧ fen ≤ 30_000_000 := by
  unfold withinPersonFineBand personFineFloor personFineCeiling
  simp only [decide_eq_true_eq]

/-- 单位罚款区间含两端。 -/
theorem fine_band_includes_lower_bound : withinEntityFineBand 10_000_000 = true := by decide

theorem fine_band_includes_upper_bound : withinEntityFineBand 100_000_000 = true := by decide

/-- 差一分即出界。 -/
theorem fine_band_excludes_one_fen_below : withinEntityFineBand 9_999_999 = false := by decide

theorem fine_band_excludes_one_fen_above : withinEntityFineBand 100_000_001 = false := by decide

/-- 责任人员区间含两端。 -/
theorem person_band_includes_bounds :
    withinPersonFineBand 3_000_000 = true ∧ withinPersonFineBand 30_000_000 = true := by
  decide

/-- 责任人员罚款上限低于单位上限。 -/
theorem person_band_ceiling_below_entity_ceiling (fen : Nat)
    (h : withinPersonFineBand fen = true) : fen ≤ entityFineCeiling := by
  unfold withinPersonFineBand personFineCeiling personFineFloor entityFineCeiling at *
  simp only [decide_eq_true_eq] at h
  omega

/-- 单位最低罚款高于责任人员最低罚款。 -/
theorem entity_floor_above_person_floor :
    withinPersonFineBand 3_000_000 = true ∧ withinEntityFineBand 3_000_000 = false := by
  decide

/-- 第（六）项与承销行为分别走第 130 条与第 129 条通道。 -/
theorem insider_and_underwriting_use_distinct_channels :
    penaltyChannel .insiderOrManipulation = .article130 ∧
      penaltyChannel .underwriting = .article129 := by
  decide

/-- 综合入口对任意两个独立金额的返回等于两项已证分量函数在各自参数上的结果。 -/
theorem fineBandRule_expected_eq_components (entity person : Nat) :
    fineBandRule.expected (entity, person) =
      (withinEntityFineBand entity, withinPersonFineBand person) := rfl

/-- 综合入口第一分量对任意金额成立，当且仅当该金额落在单位法定区间。 -/
theorem fineBandRule_entity_component_iff (entity person : Nat) :
    (fineBandRule.expected (entity, person)).1 = true ↔
      10_000_000 ≤ entity ∧ entity ≤ 100_000_000 := by
  rw [fineBandRule_expected_eq_components]
  exact entity_fine_band_iff entity

/-- 综合入口第二分量对任意金额成立，当且仅当该金额落在责任人员法定区间。 -/
theorem fineBandRule_person_component_iff (entity person : Nat) :
    (fineBandRule.expected (entity, person)).2 = true ↔
      3_000_000 ≤ person ∧ person ≤ 30_000_000 := by
  rw [fineBandRule_expected_eq_components]
  exact person_fine_band_iff person

/-- 双端点与仅单位、仅人员超限组合分别走各自分量。 -/
theorem fineBandRule_component_examples :
    fineBandRule.expected (100_000_000, 3_000_000) = (true, true) ∧
      fineBandRule.expected (100_000_001, 3_000_000) = (false, true) ∧
      fineBandRule.expected (100_000_000, 30_000_001) = (true, false) := by
  decide

end CnLaw.Semantics.SecuritiesFunds.FundPenaltyLiability