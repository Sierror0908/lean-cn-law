import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国著作权法》自然人作品保护期与摄影作品过渡规则

2020年第三次修正，2021年6月1日起施行。
https://ipc.court.gov.cn/zh-cn/news/view-6244.html

限已确定适用本版、属于第23条第1款的自然人作品。核验日在施行后或当日，
作品已创作完成。合作关系、完整作者名册、权利种类与旧法届满事实须另核。
-/
namespace CnLaw.Semantics.CopyrightTerm
open CnLaw CnLaw.Organization

@[legal_source] def unlimitedText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_004", "2020-11-11", 22, "1"⟩
  quotation := "作者的署名权、修改权、保护作品完整权的保护期不受限制。"

@[legal_source] def naturalText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_004", "2020-11-11", 23, "1"⟩
  quotation := "自然人的作品，其发表权、本法第十条第一款第五项至第十七项规定的权利的保护期为作者终生及其死亡后五十年，截止于作者死亡后第五十年的12月31日；如果是合作作品，截止于最后死亡的作者死亡后第五十年的12月31日。"

@[legal_source] def photoText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_004", "2020-11-11", 65, "1"⟩
  quotation := "摄影作品，其发表权、本法第十条第一款第五项至第十七项规定的权利的保护期在2021年6月1日前已经届满，但依据本法第二十三条第一款的规定仍在保护期内的，不再保护。"

/-- 一次核验一项权利。末项表示已定位到第10条第1款第5至17项之一。 -/
@[legal_model, legal_non_action] inductive Right where
  | attribution
  | modification
  | integrity
  | publication
  | item5To17
  deriving DecidableEq, Repr

@[legal_model] def unlimitedRights : LegalModel (List Right) :=
  ⟨{ source := unlimitedText
     methods := [.literal]
     conclusion := "第22条逐项列出保护期不受限制的三项权利。"
     scopeNote := "限本条明列的作者权利，不按人身权类别概括推定。" },
   [.attribution, .modification, .integrity]⟩

@[legal_model] def unlimitedMapping : LegalModel.EnumerationMapping unlimitedRights :=
  { entries := [("署名权", [.attribution]), ("修改权", [.modification]),
      ("保护作品完整权", [.integrity])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def ordinaryRights : LegalModel (List Right) :=
  ⟨{ source := naturalText
     methods := [.literal]
     conclusion := "第23条第1款列出发表权及第10条第1款第5至17项规定的权利。"
     scopeNote := "仅归类适用相同期限的权利。第5至17项按整段援引归为一组，具体权利另行核定。" },
   [.publication, .item5To17]⟩

@[legal_model] def ordinaryMapping : LegalModel.EnumerationMapping ordinaryRights :=
  { entries := [("发表权", [.publication]),
      ("本法第十条第一款第五项至第十七项规定的权利", [.item5To17])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def unlimited : LegalModel (Right → Bool) :=
  ⟨{ source := unlimitedText
     methods := [.literal]
     conclusion := "署名权、修改权、保护作品完整权的保护期不受限制。"
     scopeNote := "只判断本条所定的期限属性，不判断谁可以行使权利。"
     externalFacts := ["被核验的作者权利种类。"] },
   fun r => decide (r ∈ unlimitedRights.expected)⟩

theorem unlimited_iff (r : Right) :
    unlimited.expected r = true ↔
      r = .attribution ∨ r = .modification ∨ r = .integrity := by
  cases r <;> decide

/-- 同一核验日的作者情况。已死亡但无法核实年份也记作 unknown。 -/
@[legal_auxiliary "仅记录核验日的生存、死亡年份或材料缺失情况，保护期另由 within 和 ordinary 核验"]
inductive Life where
  | living
  | died (year : Nat)
  | unknown
  deriving DecidableEq, Repr

/-- 期限截至死亡后第五十年的最后一天，同一年度内不必区分月份和日期。 -/
@[legal_model] def within (year : Nat) : Life → FactStatus
  | .living => .established
  | .died d => .ofBool (decide (year ≤ d + 50))
  | .unknown => .undetermined

/-- 以全体作者中仍有一人满足期限为准，单人作品用单元素列表。
无名册时不给出已届满的结论。 -/
@[legal_model] def ordinary : LegalModel (Nat → List Life → FactStatus) :=
  ⟨{ source := naturalText
     methods := [.literal]
     conclusion := "发表权和第10条第1款第5至17项权利按终生及死后五十年核定，合作作品以最后死亡者为准。"
     scopeNote := "仅核第23条第1款的通常期限，摄影作品另接第65条。排除第2、3款和作者身份不明等特别情形。"
     assumptions := ["作者名册完整，未核准死亡年份或生存状态的作者保留占位。核验日已核为适用本版的有效日期。"]
     externalFacts := ["自然人作品分类与合作关系、作者名册、各作者在核验日是否健在或已查实的死亡年份、核验日所在公历年。"] },
   fun year authors =>
     if authors.isEmpty then .undetermined
     else authors.foldr (fun a t => (within year a).or t) .negated⟩

theorem one_author (y : Nat) (a : Life) : ordinary.expected y [a] = within y a := by
  simp only [ordinary, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.foldr_cons,
    List.foldr_nil]
  cases within y a <;> rfl

theorem any_in_term (y : Nat) (xs : List Life) :
    ordinary.expected y xs = .established ↔ ∃ a ∈ xs, within y a = .established := by
  have h (a b : FactStatus) : a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  have fold (as : List Life) :
      as.foldr (fun a t => (within y a).or t) FactStatus.negated = .established ↔
      ∃ a ∈ as, within y a = .established := by
    induction as with
    | nil => simp
    | cons a tail ih => simp [h, ih]
  cases xs with
  | nil => simp [ordinary]
  | cons a tail => exact fold (a :: tail)

theorem all_expired (y : Nat) (xs : List Life) :
    ordinary.expected y xs = .negated ↔
      xs ≠ [] ∧ ∀ a ∈ xs, within y a = .negated := by
  have fold (as : List Life) :
      as.foldr (fun a t => (within y a).or t) FactStatus.negated = .negated ↔
      ∀ a ∈ as, within y a = .negated := by
    induction as with
    | nil => simp
    | cons a tail ih => simp [FactStatus.or_eq_negated_iff, ih]
  cases xs with
  | nil => simp [ordinary]
  | cons a tail => exact ⟨fun h => ⟨by simp, (fold _).mp h⟩, fun h => (fold _).mpr h.2⟩

theorem living_suffices (y : Nat) (xs : List Life) (h : .living ∈ xs) :
    ordinary.expected y xs = .established :=
  (any_in_term ..).mpr ⟨.living, h, rfl⟩

theorem missing_biography (y : Nat) (xs : List Life) (h : .unknown ∈ xs)
    (insufficient : ∀ a ∈ xs, within y a ≠ .established) :
    ordinary.expected y xs = .undetermined := by
  cases e : ordinary.expected y xs
  · obtain ⟨a, ha, hactive⟩ := (any_in_term ..).mp e
    exact absurd hactive (insufficient a ha)
  · have impossible := ((all_expired ..).mp e).2 .unknown h
    contradiction
  · rfl

/-- 无需排序，死亡最晚的作者可以不止一位。 -/
theorem last_death (y last : Nat) (ds : List Nat) (member : last ∈ ds)
    (latest : ∀ d ∈ ds, d ≤ last) :
    ordinary.expected y (ds.map Life.died) = FactStatus.ofBool (decide (y ≤ last + 50)) := by
  by_cases active : y ≤ last + 50
  · simp only [active, decide_true, FactStatus.ofBool]
    exact (any_in_term ..).mpr ⟨.died last, List.mem_map.mpr ⟨last, member, rfl⟩,
      by simp [within, active, FactStatus.ofBool]⟩
  · simp only [active, decide_false, FactStatus.ofBool]
    apply (all_expired ..).mpr
    constructor
    · intro empty
      have hm : Life.died last ∈ ds.map Life.died := List.mem_map.mpr ⟨last, member, rfl⟩
      simp [empty] at hm
    · intro a ha
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
      have late : ¬ y ≤ d + 50 := by
        have := latest d hd
        omega
      simp [within, late, FactStatus.ofBool]

theorem following_year (last : Nat) (ds : List Nat) (member : last ∈ ds)
    (latest : ∀ d ∈ ds, d ≤ last) :
    ordinary.expected (last + 50) (ds.map Life.died) = .established ∧
    ordinary.expected (last + 51) (ds.map Life.died) = .negated := by
  rw [last_death _ last ds member latest, last_death _ last ds member latest]
  simp [FactStatus.ofBool]

/-- 输出依次为第65条例外是否适用、综合上述条文后是否仍在保护期。
旧法期限须在2021年6月1日之前已经届满；不能从新法的截止年反推。 -/
@[legal_model] def transition : LegalModel
    (Right → Nat → List Life → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := photoText
     supporting := [⟨naturalText, .relatedProvision, "先核自然人作品的一般保护期。"⟩,
       ⟨unlimitedText, .relatedProvision, "第22条所列三项权利不受该期限或摄影作品过渡条款限制。"⟩]
     methods := [.literal, .systematic]
     conclusion := "摄影作品的指定权利在修法施行前已经届满，按第23条第1款仍在期内的，也不再保护。"
     scopeNote := "只判断保护期。已核实本版适用，包括第66条的时间效力。第65条不改变第22条。"
     assumptions := ["同一作品、同一权利、同一核验日，前法届满指严格早于2021年6月1日。"]
     externalFacts := ["权利类别、第23条第1款的作者与日期事实、作品是否为摄影作品、前法保护期是否已在施行日前届满。"] },
   fun right year authors photo expiredBefore =>
     if unlimited.expected right then (.negated, .established)
     else if right ∈ ordinaryRights.expected then
       let active := ordinary.expected year authors
       let prior := photo.and expiredBefore
       (prior.and active, active.and prior.not)
     else (.undetermined, .undetermined)⟩

theorem no_limit_for_three (r : Right) (y : Nat) (xs : List Life)
    (photo before : FactStatus) (h : r = .attribution ∨ r = .modification ∨ r = .integrity) :
    transition.expected r y xs photo before = (.negated, .established) := by
  simp [transition, (unlimited_iff _).mpr h]

theorem photo_exception_iff (r : Right) (y : Nat) (xs : List Life) (photo before : FactStatus) :
    (transition.expected r y xs photo before).1 = .established ↔
      (r = .publication ∨ r = .item5To17) ∧ photo = .established ∧ before = .established ∧
      ordinary.expected y xs = .established := by
  cases r <;> simp [transition, unlimited, unlimitedRights, ordinaryRights, FactStatus.and_eq_established_iff, and_assoc]

theorem still_protected_iff (r : Right) (y : Nat) (xs : List Life) (photo before : FactStatus)
    (h : r = .publication ∨ r = .item5To17) :
    (transition.expected r y xs photo before).2 = .established ↔
      (∃ a ∈ xs, within y a = .established) ∧ (photo = .negated ∨ before = .negated) := by
  have neg (p b : FactStatus) :
      (p.and b).not = .established ↔ p = .negated ∨ b = .negated := by
    cases p <;> cases b <;> decide
  rcases h with rfl | rfl <;>
    simp [transition, unlimited, unlimitedRights, ordinaryRights, FactStatus.and_eq_established_iff, neg, any_in_term]

/-- 旧法下已届满的摄影作品指定权利不因新法恢复。
若一般期限本已届满，第65条例外本身并未触发。 -/
theorem no_revival (r : Right) (y : Nat) (xs : List Life)
    (h : r = .publication ∨ r = .item5To17) :
    transition.expected r y xs .established .established =
      (ordinary.expected y xs, .negated) := by
  rcases h with rfl | rfl <;> simp only [transition, unlimited, unlimitedRights, ordinaryRights] <;>
    cases ordinary.expected y xs <;> rfl

theorem old_term_unknown (r : Right) (y : Nat) (xs : List Life)
    (h : r = .publication ∨ r = .item5To17) (active : ordinary.expected y xs = .established) :
    transition.expected r y xs .established .undetermined =
      (.undetermined, .undetermined) := by
  rcases h with rfl | rfl <;> simp only [transition, unlimited, unlimitedRights, ordinaryRights, active] <;> rfl

theorem already_expired (r : Right) (y : Nat) (xs : List Life) (photo before : FactStatus)
    (h : r = .publication ∨ r = .item5To17) (expired : ordinary.expected y xs = .negated) :
    transition.expected r y xs photo before = (.negated, .negated) := by
  rcases h with rfl | rfl <;> simp only [transition, unlimited, unlimitedRights, ordinaryRights, expired] <;>
    cases photo.and before <;> rfl

example :
    let authors := [Life.died 1975, .died 1970]
    transition.expected .publication 2025 authors .negated .undetermined =
      (.negated, .established) ∧
    transition.expected .publication 2026 authors .negated .undetermined =
      (.negated, .negated) := by decide

example :
    let authors := [Life.died 2010]
    transition.expected .item5To17 2026 authors .established .established =
      (.established, .negated) ∧
    transition.expected .attribution 2026 authors .established .undetermined =
      (.negated, .established) := by decide

example :
    ordinary.expected 2026 [] = .undetermined ∧
    ordinary.expected 2026 [.died 1975, .unknown] = .undetermined ∧
    ordinary.expected 2026 [.unknown, .living] = .established := by decide


/-! ## NormVerify 逐条结构化对照投影 -/

/-- 本模块已建模条款的逐条结构化规范分句索引（供 NormVerify 机器对照核验）。 -/
@[legal_model, legal_non_action] inductive CopyrightTermNormClause where
  | art22_r0
  | art23_r0
  | art23_r1
  | art23_r2
  | art23_r3
  | art23_r4
  | art23_r5
  | art65_r0
  deriving DecidableEq

@[legal_model] def ctermArt22R0Model : LegalModel (List CopyrightTermNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 22 "1"
    "作者的署名权、修改权、保护作品完整权的保护期不受限制。").literalModel
    "第22条第1款规定：作者——署名权、修改权、保护作品完整权的保护期不受限制。"
    "仅核对第22条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art22_r0]

@[legal_model] def ctermArt22R0Mapping : LegalModel.EnumerationMapping ctermArt22R0Model :=
  ctermArt22R0Model.mapSingleExplicit "作者的署名权、修改权、保护作品完整权的保护期不受限制" [.art22_r0]

@[norm_projection] def ctermArt22R0Projection : LegalModel.EnumerationProjection ctermArt22R0Model :=
  ctermArt22R0Mapping.statement .other "作者"
    (decode := ctermArt22R0Mapping.decodeExact "署名权、修改权、保护作品完整权的保护期不受限制"
      "作者的署名权、修改权、保护作品完整权的保护期不受限制")

@[legal_model] def ctermArt23R0Model : LegalModel (List CopyrightTermNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 23 "1"
    "自然人的作品，其发表权、本法第十条第一款第五项至第十七项规定的权利的保护期为作者终生及其死亡后五十年，截止于作者死亡后第五十年的12月31日").literalModel
    "第23条第1款规定：自然人作者——发表权、本法第十条第一款第五项至第十七项规定的权利的保护期为作者终生及其死亡后五十年，截止于作者死亡后第五十年的12月31日。"
    "仅核对第23条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art23_r0]

@[legal_model] def ctermArt23R0Mapping : LegalModel.EnumerationMapping ctermArt23R0Model :=
  ctermArt23R0Model.mapSingleExplicit "自然人的作品，其发表权、本法第十条第一款第五项至第十七项规定的权利的保护期为作者终生及其死亡后五十年，截止于作者死亡后第五十年的12月31日"
  [.art23_r0]

@[norm_projection] def ctermArt23R0Projection : LegalModel.EnumerationProjection ctermArt23R0Model :=
  ctermArt23R0Mapping.statement .other "自然人作者"
    (decode := ctermArt23R0Mapping.decodeExact "发表权、本法第十条第一款第五项至第十七项规定的权利的保护期为作者终生及其死亡后五十年，截止于作者死亡后第五十年的12月31日"
      "自然人的作品，其发表权、本法第十条第一款第五项至第十七项规定的权利的保护期为作者终生及其死亡后五十年，截止于作者死亡后第五十年的12月31日")
    (prerequisites := ["自然人的作品"])
    (proceduralTiming := some "作者终生及其死亡后五十年")
    (quantityConstraint := some "五十年")

@[legal_model] def ctermArt23R1Model : LegalModel (List CopyrightTermNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 23 "1"
    "如果是合作作品，截止于最后死亡的作者死亡后第五十年的12月31日。").literalModel
    "第23条第1款规定：合作作者——保护期截止于最后死亡的作者死亡后第五十年的12月31日。"
    "仅核对第23条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art23_r1]

@[legal_model] def ctermArt23R1Mapping : LegalModel.EnumerationMapping ctermArt23R1Model :=
  ctermArt23R1Model.mapSingleExplicit "如果是合作作品，截止于最后死亡的作者死亡后第五十年的12月31日" [.art23_r1]

@[norm_projection] def ctermArt23R1Projection : LegalModel.EnumerationProjection ctermArt23R1Model :=
  ctermArt23R1Mapping.statement .other "合作作者"
    (decode := ctermArt23R1Mapping.decodeExact "保护期截止于最后死亡的作者死亡后第五十年的12月31日"
      "如果是合作作品，截止于最后死亡的作者死亡后第五十年的12月31日")
    (prerequisites := ["合作作品"])
    (proceduralTiming := some "最后死亡的作者死亡后第五十年")
    (quantityConstraint := some "五十年")

@[legal_model] def ctermArt23R2Model : LegalModel (List CopyrightTermNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 23 "2"
    "法人或者非法人组织的作品、著作权（署名权除外）由法人或者非法人组织享有的职务作品，其发表权的保护期为五十年，截止于作品创作完成后第五十年的12月31日").literalModel
    "第23条第2款规定：法人或者非法人组织——发表权的保护期为五十年，截止于作品创作完成后第五十年的12月31日。"
    "仅核对第23条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art23_r2]

@[legal_model] def ctermArt23R2Mapping : LegalModel.EnumerationMapping ctermArt23R2Model :=
  ctermArt23R2Model.mapSingleExplicit "法人或者非法人组织的作品、著作权（署名权除外）由法人或者非法人组织享有的职务作品，其发表权的保护期为五十年，截止于作品创作完成后第五十年的12月31日"
  [.art23_r2]

@[norm_projection] def ctermArt23R2Projection : LegalModel.EnumerationProjection ctermArt23R2Model :=
  ctermArt23R2Mapping.statement .other "法人或者非法人组织"
    (decode := ctermArt23R2Mapping.decodeExact "发表权的保护期为五十年，截止于作品创作完成后第五十年的12月31日"
      "法人或者非法人组织的作品、著作权（署名权除外）由法人或者非法人组织享有的职务作品，其发表权的保护期为五十年，截止于作品创作完成后第五十年的12月31日")
    (prerequisites := ["法人或者非法人组织的作品、著作权（署名权除外）由法人或者非法人组织享有的职务作品"])
    (proceduralTiming := some "作品创作完成后五十年")
    (quantityConstraint := some "五十年")

@[legal_model] def ctermArt23R3Model : LegalModel (List CopyrightTermNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 23 "2"
    "本法第十条第一款第五项至第十七项规定的权利的保护期为五十年，截止于作品首次发表后第五十年的12月31日，但作品自创作完成后五十年内未发表的，本法不再保护。").literalModel
    "第23条第2款规定：法人或者非法人组织——本法第十条第一款第五项至第十七项规定的权利的保护期为五十年，截止于作品首次发表后第五十年的12月31日。"
    "仅核对第23条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art23_r3]

@[legal_model] def ctermArt23R3Mapping : LegalModel.EnumerationMapping ctermArt23R3Model :=
  ctermArt23R3Model.mapSingleExplicit "本法第十条第一款第五项至第十七项规定的权利的保护期为五十年，截止于作品首次发表后第五十年的12月31日，但作品自创作完成后五十年内未发表的，本法不再保护"
  [.art23_r3]

@[norm_projection] def ctermArt23R3Projection : LegalModel.EnumerationProjection ctermArt23R3Model :=
  ctermArt23R3Mapping.statement .other "法人或者非法人组织"
    (decode := ctermArt23R3Mapping.decodeExact "本法第十条第一款第五项至第十七项规定的权利的保护期为五十年，截止于作品首次发表后第五十年的12月31日"
      "本法第十条第一款第五项至第十七项规定的权利的保护期为五十年，截止于作品首次发表后第五十年的12月31日，但作品自创作完成后五十年内未发表的，本法不再保护")
    (prerequisites := ["法人或者非法人组织的作品、著作权（署名权除外）由法人或者非法人组织享有的职务作品"])
    (exceptions := ["作品自创作完成后五十年内未发表的，本法不再保护"])
    (proceduralTiming := some "作品首次发表后五十年")
    (quantityConstraint := some "五十年")

@[legal_model] def ctermArt23R4Model : LegalModel (List CopyrightTermNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 23 "3"
    "视听作品，其发表权的保护期为五十年，截止于作品创作完成后第五十年的12月31日").literalModel
    "第23条第3款规定：视听作品制作者——发表权的保护期为五十年，截止于作品创作完成后第五十年的12月31日。"
    "仅核对第23条第3款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art23_r4]

@[legal_model] def ctermArt23R4Mapping : LegalModel.EnumerationMapping ctermArt23R4Model :=
  ctermArt23R4Model.mapSingleExplicit "视听作品，其发表权的保护期为五十年，截止于作品创作完成后第五十年的12月31日" [.art23_r4]

@[norm_projection] def ctermArt23R4Projection : LegalModel.EnumerationProjection ctermArt23R4Model :=
  ctermArt23R4Mapping.statement .other "视听作品制作者"
    (decode := ctermArt23R4Mapping.decodeExact "发表权的保护期为五十年，截止于作品创作完成后第五十年的12月31日"
      "视听作品，其发表权的保护期为五十年，截止于作品创作完成后第五十年的12月31日")
    (prerequisites := ["视听作品"])
    (proceduralTiming := some "作品创作完成后五十年")
    (quantityConstraint := some "五十年")

@[legal_model] def ctermArt23R5Model : LegalModel (List CopyrightTermNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 23 "3"
    "本法第十条第一款第五项至第十七项规定的权利的保护期为五十年，截止于作品首次发表后第五十年的12月31日，但作品自创作完成后五十年内未发表的，本法不再保护。").literalModel
    "第23条第3款规定：视听作品制作者——本法第十条第一款第五项至第十七项规定的权利的保护期为五十年，截止于作品首次发表后第五十年的12月31日。"
    "仅核对第23条第3款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art23_r5]

@[legal_model] def ctermArt23R5Mapping : LegalModel.EnumerationMapping ctermArt23R5Model :=
  ctermArt23R5Model.mapSingleExplicit "本法第十条第一款第五项至第十七项规定的权利的保护期为五十年，截止于作品首次发表后第五十年的12月31日，但作品自创作完成后五十年内未发表的，本法不再保护"
  [.art23_r5]

@[norm_projection] def ctermArt23R5Projection : LegalModel.EnumerationProjection ctermArt23R5Model :=
  ctermArt23R5Mapping.statement .other "视听作品制作者"
    (decode := ctermArt23R5Mapping.decodeExact "本法第十条第一款第五项至第十七项规定的权利的保护期为五十年，截止于作品首次发表后第五十年的12月31日"
      "本法第十条第一款第五项至第十七项规定的权利的保护期为五十年，截止于作品首次发表后第五十年的12月31日，但作品自创作完成后五十年内未发表的，本法不再保护")
    (prerequisites := ["视听作品"])
    (exceptions := ["作品自创作完成后五十年内未发表的，本法不再保护"])
    (proceduralTiming := some "作品首次发表后五十年")
    (quantityConstraint := some "五十年")

@[legal_model] def ctermArt65R0Model : LegalModel (List CopyrightTermNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 65 "1"
    "摄影作品，其发表权、本法第十条第一款第五项至第十七项规定的权利的保护期在2021年6月1日前已经届满，但依据本法第二十三条第一款的规定仍在保护期内的，不再保护。").literalModel
    "第65条第1款规定：摄影作品著作权人——发表权及本法第十条第一款第五项至第十七项规定的权利不再保护。"
    "仅核对第65条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art65_r0]

@[legal_model] def ctermArt65R0Mapping : LegalModel.EnumerationMapping ctermArt65R0Model :=
  ctermArt65R0Model.mapSingleExplicit "摄影作品，其发表权、本法第十条第一款第五项至第十七项规定的权利的保护期在2021年6月1日前已经届满，但依据本法第二十三条第一款的规定仍在保护期内的，不再保护"
  [.art65_r0]

@[norm_projection] def ctermArt65R0Projection : LegalModel.EnumerationProjection ctermArt65R0Model :=
  ctermArt65R0Mapping.statement .effect "摄影作品著作权人"
    (decode := ctermArt65R0Mapping.decodeExact "发表权及本法第十条第一款第五项至第十七项规定的权利不再保护"
      "摄影作品，其发表权、本法第十条第一款第五项至第十七项规定的权利的保护期在2021年6月1日前已经届满，但依据本法第二十三条第一款的规定仍在保护期内的，不再保护")
    (prerequisites := ["保护期在2021年6月1日前已经届满", "依据本法第二十三条第一款的规定仍在保护期内"])
    (proceduralTiming := some "2021年6月1日前")

end CnLaw.Semantics.CopyrightTerm
