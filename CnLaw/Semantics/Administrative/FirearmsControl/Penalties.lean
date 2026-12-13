import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国枪支管理法》第七章行政处罚边界
2015-04-24 第二次修正并施行。第43条第5款按人、物分别核对，第44条按项核对。
全文及第43条第5款见 https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_03a88157bf8a49c19f6b35a2e3ce5c19.html
第44条原文见 https://www.sac.gov.cn/xxgk/flfg/art/2015/art_47c26ec1b5bc4c478d1a63e80382d5da.html
仅核对本法列举的效果及上限，不作个案量罚、刑事认定或竞合处理。
-/

namespace CnLaw.Semantics.FirearmsControl
open CnLaw CnLaw.Organization

@[legal_source] def art43p5 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", ⟨43, 0⟩, "5"⟩
  quotation := "违反枪支管理规定，出租、出借枪支，情节轻微未构成犯罪的，由公安机关对个人或者单位负有直接责任的主管人员和其他直接责任人员处十五日以下拘留，可以并处五千元以下罚款；对出租、出借的枪支，应当予以没收。"

/-- 对拟处罚人的拘留及可选并处罚款只核上限。没收依据另看行为，不依赖该人身份。 -/
@[legal_model] structure RentalReview where
  confiscation : FactStatus
  personalBasis : FactStatus
  withinCaps : FactStatus
  deriving DecidableEq

@[legal_model] def reviewRental (violation minor crime liable : FactStatus)
    (days : Nat) (additionalFen : Option Nat) : RentalReview :=
  let basis := FactStatus.all [violation, minor, crime.not]
  let person := basis.and liable
  let fineOK := match additionalFen with
    | none => true
    | some fen => decide (fen ≤ 500000)
  ⟨basis, person, person.and (.ofBool (decide (days ≤ 15) && fineOK))⟩

@[legal_model] def rentalRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Nat → Option Nat → RentalReview) :=
  ⟨{ source := art43p5, methods := [.literal]
     conclusion := "违法出租或出借、情节轻微且未构成犯罪时应没收涉案枪支。对责任人处十五日以下拘留，可以并处五千元以下罚款。"
     scopeNote := "仅第五款，未命中不推断其他款责任。通过上限检查不表示零日或零元是有效处罚。"
     assumptions := ["日、分均为非负整数；none 表示不并处罚款。"]
     externalFacts := ["违法出租或出借、情节轻微、构成犯罪分别核定。", "拟处罚人是否为涉案个人或单位负有直接责任的主管人员、其他直接责任人员。"] },
   reviewRental⟩

theorem rental_caps_iff (v m c p : FactStatus) (d : Nat) (f : Option Nat) :
    (reviewRental v m c p d f).withinCaps = .established ↔
      v = .established ∧ m = .established ∧ c = .negated ∧ p = .established ∧
      d ≤ 15 ∧ (∀ n, f = some n → n ≤ 500000) := by
  have hn : c.not = .established ↔ c = .negated := by cases c <;> decide
  have hb (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  cases f <;> simp [reviewRental, FactStatus.all, FactStatus.and_eq_established_iff, hn, hb, and_assoc]

theorem rental_person_unknown (d : Nat) (f : Option Nat) :
    let r := reviewRental .established .established .negated .undetermined d f
    r.confiscation = .established ∧ r.personalBasis = .undetermined := by
  exact ⟨rfl, rfl⟩

theorem rental_crime_unknown (d : Nat) (f : Option Nat) :
    (reviewRental .established .established .undetermined .established d f).personalBasis =
      .undetermined := rfl

example :
    let check := reviewRental .established .established .negated .established
    (check 15 none).withinCaps = .established ∧
    (check 15 (some 500000)).withinCaps = .established ∧
    (check 16 none).withinCaps = .negated ∧
    (check 15 (some 500001)).withinCaps = .negated := by decide

@[legal_source] def art44p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", ⟨44, 0⟩, "1"⟩
  quotation := "违反本法规定，有下列行为之一的，由公安机关对个人或者单位负有直接责任的主管人员和其他直接责任人员处警告或者十五日以下拘留；构成犯罪的，依法追究刑事责任：\n（一）未按照规定的技术标准制造民用枪支的；\n（二）在禁止携带枪支的区域、场所携带枪支的；\n（三）不上缴报废枪支的；\n（四）枪支被盗、被抢或者丢失，不及时报告的；\n（五）制造、销售仿真枪的。"

@[legal_source] def art44p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_030", "2015-04-24", ⟨44, 0⟩, "2"⟩
  quotation := "有前款第（一）项至第（三）项所列行为的，没收其枪支，可以并处五千元以下罚款；有前款第（五）项所列行为的，由公安机关、工商行政管理部门按照各自职责范围没收其仿真枪，可以并处制造、销售金额五倍以下的罚款，情节严重的，由工商行政管理部门吊销营业执照。"

/-- 每次按已核定的一项查询。第五项的金额缺证与核定为零不同。 -/
@[legal_model] inductive Item where
  | nonstandard | prohibitedArea | failureToSurrender | lateReport
  | imitation (amountFen : Option Nat) (serious : FactStatus)
  deriving DecidableEq

/-- 第一款对已核定项别及责任人的两种行政处罚选项，仅检查拘留上限。 -/
@[legal_model] inductive Principal where
  | warning
  | detention (days : Nat)
  deriving DecidableEq

@[legal_model] inductive Additional where
  | unlisted
  | confiscateFirearm (optionalFineCapFen : Nat)
  | confiscateImitation (optionalFineCapFen : Option Nat) (revokeLicence : FactStatus)
  deriving DecidableEq

@[legal_model] def additional : Item → Additional
  | .nonstandard | .prohibitedArea | .failureToSurrender => .confiscateFirearm 500000
  | .lateReport => .unlisted
  | .imitation amount serious => .confiscateImitation (amount.map (· * 5)) serious

@[legal_model] def additionalRule : LegalModel (Item → Additional) :=
  ⟨{ source := art44p2, methods := [.literal]
     supporting := [⟨art44p1, .relatedProvision, "第一款按项确定第二款转引范围。"⟩]
     conclusion := "前三项没收并可并处定额上限罚款，第四项未列。第五项没收仿真枪，可并处金额五倍以下罚款，情节严重吊销营业执照。"
     scopeNote := "只列第二款效果，不排除第一款责任，不判断机关职权承继或处罚合并。"
     assumptions := ["按单项分别查询，金额单位为分，不自行加总制造与销售金额。"]
     externalFacts := ["已认定违反本法的具体项别、第五项计罚基数及情节严重与否。"] },
   additional⟩

theorem unlisted_iff_lateReport (i : Item) :
    additional i = .unlisted ↔ i = .lateReport := by
  cases i <;> simp [additional]

/-- 同时返回两款结果，第二款未列举不影响第一款。 -/
@[legal_model] def reviewItem (i : Item) (liable : FactStatus) (proposal : Principal) :
    FactStatus × Additional :=
  (liable.and (match proposal with
    | .warning => .established
    | .detention days => .ofBool (decide (days ≤ 15))), additional i)

@[legal_model] def itemRule : LegalModel (Item → FactStatus → Principal → FactStatus × Additional) :=
  ⟨{ source := art44p1, methods := [.literal]
     supporting := [⟨art44p2, .relatedProvision, "另列第二款各项附加后果。"⟩]
     conclusion := "第一款五项均列警告或十五日以下拘留，第二款仅就部分项别另作规定。"
     scopeNote := "只核对行政处罚种类与上限，不判定刑事责任、刑行衔接及实际执行。"
     externalFacts := ["项别已核定；拟处罚人是否为涉案个人或单位负有直接责任的主管人员、其他直接责任人员。"] },
   reviewItem⟩

theorem detention_iff (i : Item) (p : FactStatus) (days : Nat) :
    (reviewItem i p (.detention days)).1 = .established ↔ p = .established ∧ days ≤ 15 := by
  have hb (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp [reviewItem, FactStatus.and_eq_established_iff, hb]

theorem warning_without_additional_iff (i : Item) (p : FactStatus) :
    reviewItem i p .warning = (.established, .unlisted) ↔
      p = .established ∧ i = .lateReport := by
  simp [reviewItem, FactStatus.and_eq_established_iff, unlisted_iff_lateReport]

theorem fixed_cap_iff (i : Item) (n : Nat) :
    additional i = .confiscateFirearm n ↔
      (i = .nonstandard ∨ i = .prohibitedArea ∨ i = .failureToSurrender) ∧ n = 500000 := by
  cases i <;> simp [additional, eq_comm]

theorem missing_amount (s : FactStatus) :
    additional (.imitation none s) = .confiscateImitation none s := rfl

/-- 任意已核定金额下，上限本身可达，再加一分即超过上限。 -/
theorem fivefold_boundary (base : Nat) (s : FactStatus) :
    ∃ cap, additional (.imitation (some base) s) = .confiscateImitation (some cap) s ∧
      (∀ fine : Nat, fine ≤ cap ↔ fine ≤ 5 * base) ∧ 5 * base + 1 > cap := by
  refine ⟨base * 5, rfl, ?_, ?_⟩
  · intro fine; omega
  · omega

example :
    additional (.imitation (some 0) .undetermined) = .confiscateImitation (some 0) .undetermined ∧
    additional (.imitation (some 1) .established) = .confiscateImitation (some 5) .established ∧
    additional (.imitation (some 100001) .negated) = .confiscateImitation (some 500005) .negated := by
  decide

end CnLaw.Semantics.FirearmsControl
