import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政处罚法》规章权限、不予处罚与决定期限
2021年修订，2021-07-15施行。第13、14条分开核对具体规定和独立设定，
第32、33条区分处罚强度和不予处罚，第60条只检查立案后的决定期限。
https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html

每次查一个已确认的规章类别或同一当事人的同一违法行为。
三值结论仅及所查条件，否定一项根据不能推出应处罚。
-/

namespace CnLaw.Semantics.AdministrativePenalty.DecisionRules
open CnLaw CnLaw.Organization

/-- 规章可独立设定的处罚种类。罚款还须核对相应机关规定的限额。 -/
@[legal_model, legal_non_action] inductive Kind where
  | warning -- 警告
  | criticism -- 通报批评
  | fine -- 一定数额罚款
  deriving DecidableEq

@[legal_model] def departmentKinds : LegalModel (List Kind) :=
  ⟨{ source := ⟨⟨.registered "cn_04_026", "2021-07-15", 13, "2"⟩,
        "警告、通报批评或者一定数额罚款"⟩
     methods := [.literal]
     conclusion := "三种处罚择一检查，罚款的数额限制另核。"
     scopeNote := "仅国务院部门规章独立设定的种类。" },
   [.warning, .criticism, .fine]⟩

@[legal_model] def departmentMapping : LegalModel.EnumerationMapping departmentKinds :=
  { entries := [("警告", [.warning]), ("通报批评", [.criticism]), ("一定数额罚款", [.fine])] }

@[legal_model] def localKinds : LegalModel (List Kind) :=
  ⟨{ source := ⟨⟨.registered "cn_04_026", "2021-07-15", 14, "2"⟩,
        "警告、通报批评或者一定数额罚款"⟩
     methods := [.literal]
     conclusion := "三种处罚择一检查，罚款的数额限制另核。"
     scopeNote := "仅地方政府规章独立设定的种类。" },
   [.warning, .criticism, .fine]⟩

@[legal_model] def localMapping : LegalModel.EnumerationMapping localKinds :=
  { entries := [("警告", [.warning]), ("通报批评", [.criticism]), ("一定数额罚款", [.fine])] }

/-- 每一层级分别核定有无上位规范及其处罚范围。
部门规章查法律、行政法规，地方政府规章查法律、法规。 -/
@[legal_model] structure Bounds where
  enacted : FactStatus
  conduct : FactStatus
  kind : FactStatus
  extent : FactStatus

@[legal_model] def specification : LegalModel (Bounds → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_026", "2021-07-15", 13, "1"⟩,
        "国务院部门规章可以在法律、行政法规规定的给予行政处罚的行为、种类和幅度的范围内作出具体规定。"⟩
     supporting := [⟨⟨⟨.registered "cn_04_026", "2021-07-15", 14, "1"⟩,
        "地方政府规章可以在法律、法规规定的给予行政处罚的行为、种类和幅度的范围内作出具体规定。"⟩, .relatedProvision, "地方政府规章按法律、法规核定三项范围。"⟩]
     methods := [.literal]
     conclusion := "有上位依据且行为、种类、幅度均在其处罚范围内才能据此具体规定。"
     scopeNote := "只核第一款，未制定相应上位规范时另查第二款。"
     externalFacts := ["相应上位规范的制定情况及三项范围。"] },
   fun b => b.enacted.and (b.conduct.and (b.kind.and b.extent))⟩

theorem specification_iff (b : Bounds) :
    specification.expected b = .established ↔ b.enacted = .established ∧
      b.conduct = .established ∧ b.kind = .established ∧ b.extent = .established := by
  simp [specification, FactStatus.and_eq_established_iff]

/-- 对确认属于三种之一的提案逐项检查。罚款和限额单位为分。
零额或缺额无法核实为一定数额罚款，非罚款附金额视为输入不一致。 -/
@[legal_model] def amount : LegalModel (Kind → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_026", "2021-07-15", 13, "2"⟩,
        "尚未制定法律、行政法规的，国务院部门规章对违反行政管理秩序的行为，可以设定警告、通报批评或者一定数额罚款的行政处罚。罚款的限额由国务院规定。"⟩
     supporting := [⟨⟨⟨.registered "cn_04_026", "2021-07-15", 14, "2"⟩,
        "尚未制定法律、法规的，地方政府规章对违反行政管理秩序的行为，可以设定警告、通报批评或者一定数额罚款的行政处罚。罚款的限额由省、自治区、直辖市人民代表大会常务委员会规定。"⟩, .relatedProvision, "地方限额由省级人大常委会规定。"⟩]
     methods := [.literal]
     conclusion := "限额为上限，等额未超限。警告与通报批评无需罚款限额。"
     scopeNote := "只核数额，不从第51条当场决定门槛推算规章限额。"
     assumptions := ["零元不据以认定有罚款。"]
     externalFacts := ["本次拟设金额及相应有权机关规定的适用限额。"] },
   fun k proposed cap => match k, proposed, cap with
    | .fine, some (n + 1), some c => .ofBool (decide (n + 1 ≤ c))
    | .warning, none, _ | .criticism, none, _ => .established
    | _, _, _ => .undetermined⟩

theorem fine_range (n c : Nat) :
    amount.expected .fine (some n) (some c) = .established ↔ 1 ≤ n ∧ n ≤ c := by
  cases n <;> simp [amount, FactStatus.ofBool] <;> split <;> simp_all

theorem unresolved_fine (n c : Option Nat) :
    amount.expected .fine n c = .undetermined ↔ n = none ∨ n = some 0 ∨ c = none := by
  cases c <;> rcases n with _ | (_ | n) <;> simp [amount, FactStatus.ofBool] <;> split <;> simp_all

/-- 对同一提案分别询问两类规章能否独立设定。共同的法律、行政法规只核一次。
地方一侧还要查有无适用地方性法规。两种限额不得互用。 -/
@[legal_model] def creation :
    LegalModel (FactStatus → FactStatus → FactStatus → Kind → Option Nat →
      Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_026", "2021-07-15", 14, "2"⟩,
        "尚未制定法律、法规的，地方政府规章对违反行政管理秩序的行为，可以设定警告、通报批评或者一定数额罚款的行政处罚。罚款的限额由省、自治区、直辖市人民代表大会常务委员会规定。"⟩
     supporting := [⟨amount.reading.source, .relatedProvision, "部门规章查国务院规定的限额。"⟩]
     methods := [.literal, .systematic]
     conclusion := "未制定相应上位规范与违反行政管理秩序须并存。地方性法规只影响地方规章的这一授权。"
     scopeNote := "前项为部门规章，后项为地方政府规章。不判断上位规范已制定但未规定处罚时的其他依据。"
     externalFacts := ["法律或行政法规已制定、地方性法规已制定、违反行政管理秩序、处罚种类、金额、国务院限额、省级人大常委会限额。"] },
   fun national regional violation k proposed centralCap localCap =>
     let common := national.not.and violation
     ((common.and (.ofBool (departmentKinds.expected.contains k))).and
        (amount.expected k proposed centralCap),
      ((common.and regional.not).and (.ofBool (localKinds.expected.contains k))).and
        (amount.expected k proposed localCap))⟩

theorem regional_difference (k : Kind) (h : k ≠ .fine) (c l : Option Nat) :
    creation.expected .negated .established .established k none c l =
      (.established, .negated) := by
  cases k <;> first | rfl | contradiction

theorem distinct_caps (n c l : Nat) (hc : n + 1 ≤ c) (hl : l ≤ n) :
    creation.expected .negated .negated .established .fine (some (n + 1)) (some c) (some l) =
      (.established, .negated) := by
  have h : ¬ n + 1 ≤ l := by omega
  simp [creation, amount, hc, h]
  decide

example : creation.expected .negated .undetermined .established .warning none none none =
    (.established, .undetermined) := by decide

/-- 第32条五项独立根据。各字段指完整情形，尤其不能以配合代替立功。 -/
@[legal_model] structure Mitigation where
  voluntarilyRemovedOrReduced : FactStatus
  coercedOrTricked : FactStatus
  volunteeredUnknownViolation : FactStatus
  cooperatedWithMerit : FactStatus
  prescribedElsewhere : FactStatus

@[legal_model] def mitigationRequired : LegalModel (Mitigation → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_026", "2021-07-15", 32, "1"⟩,
        "当事人有下列情形之一，应当从轻或者减轻行政处罚："⟩
     supporting := [
       ⟨⟨⟨.registered "cn_04_026", "2021-07-15", 32, "1.1"⟩,
        "（一）主动消除或者减轻违法行为危害后果的；"⟩, .relatedProvision, "主动补救。"⟩,
       ⟨⟨⟨.registered "cn_04_026", "2021-07-15", 32, "1.2"⟩,
        "（二）受他人胁迫或者诱骗实施违法行为的；"⟩, .relatedProvision, "实施违法行为的原因。"⟩,
       ⟨⟨⟨.registered "cn_04_026", "2021-07-15", 32, "1.3"⟩,
        "（三）主动供述行政机关尚未掌握的违法行为的；"⟩, .relatedProvision, "主动供述与尚未掌握。"⟩,
       ⟨⟨⟨.registered "cn_04_026", "2021-07-15", 32, "1.4"⟩,
        "（四）配合行政机关查处违法行为有立功表现的；"⟩, .relatedProvision, "配合查处并有立功表现。"⟩,
       ⟨⟨⟨.registered "cn_04_026", "2021-07-15", 32, "1.5"⟩,
        "（五）法律、法规、规章规定其他应当从轻或者减轻行政处罚的。"⟩, .relatedProvision, "其他法定情形。"⟩]
     methods := [.literal]
     conclusion := "任一项成立即具备应当从轻或减轻的根据，缺少一项证据不能否定其余根据。"
     scopeNote := "在依法给予处罚时适用，不选择从轻还是减轻，也不推定应处罚。"
     externalFacts := ["逐项核定事实及其他法律、法规、规章规定。"] },
   fun m => m.voluntarilyRemovedOrReduced.or (m.coercedOrTricked.or
     (m.volunteeredUnknownViolation.or (m.cooperatedWithMerit.or m.prescribedElsewhere)))⟩

theorem mitigation_absent (m : Mitigation) :
    mitigationRequired.expected m = .negated ↔
      m.voluntarilyRemovedOrReduced = .negated ∧ m.coercedOrTricked = .negated ∧
      m.volunteeredUnknownViolation = .negated ∧ m.cooperatedWithMerit = .negated ∧
      m.prescribedElsewhere = .negated := by
  simp [mitigationRequired, FactStatus.or_eq_negated_iff]

example : mitigationRequired.expected ⟨.undetermined, .negated, .undetermined,
    .negated, .established⟩ = .established := by decide

/-- 第33条第一款。分别输出必须不罚和可以不罚的文本条件。
轻微后果指实际造成的轻微危害。相互冲突的后果记录待复核。 -/
@[legal_model] def correction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_026", "2021-07-15", 33, "1"⟩,
        "违法行为轻微并及时改正，没有造成危害后果的，不予行政处罚。初次违法且危害后果轻微并及时改正的，可以不予行政处罚。"⟩
     methods := [.literal]
     conclusion := "及时改正为两句共有条件。前句看行为轻微且无危害后果，后句看初次违法且危害后果轻微。"
     scopeNote := "只判两句所列根据，不代替裁量。"
     assumptions := ["实际轻微危害与无危害不能同时确证，不从无危害自动推定后句成立。"]
     externalFacts := ["行为轻微、初次违法、及时改正、未造成危害、实际造成轻微危害。"] },
   fun minor first timely harmless slight =>
     if harmless = .established ∧ slight = .established then (.undetermined, .undetermined)
     else (minor.and (timely.and harmless), first.and (timely.and slight))⟩

theorem grounds_differ (first minor : FactStatus) :
    correction.expected .established first .established .established .negated =
      (.established, .negated) ∧
    correction.expected minor .established .established .negated .established =
      (.negated, .established) := by
  cases first <;> cases minor <;> decide

theorem correction_limits (m f t : FactStatus) :
    correction.expected m f t .established .established = (.undetermined, .undetermined) ∧
    correction.expected m f .negated .negated .established = (.negated, .negated) := by
  cases m <;> cases f <;> cases t <;> decide

/-- 当事人举证是否已足以证明没有主观过错。另有规定的内容另核。 -/
@[legal_model] def noFault : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_026", "2021-07-15", 33, "2"⟩,
        "当事人有证据足以证明没有主观过错的，不予行政处罚。法律、行政法规另有规定的，从其规定。"⟩
     methods := [.literal]
     conclusion := "仅在排除法律、行政法规另有规定后，据当事人的充分证据判定本款不罚根据。"
     scopeNote := "证据不足不等于有主观过错，未核定特别规定时不适用默认结论。"
     externalFacts := ["当事人证明无主观过错的证据是否充分、是否适用特别规定。"] },
   fun proof special => if special = .negated then proof else .undetermined⟩

theorem proof_required (p s : FactStatus) :
    noFault.expected p s = .established ↔ p = .established ∧ s = .negated := by
  cases p <;> cases s <;> decide

/-- 第一项为必须不罚根据，第二项为仅有裁量根据且已排除两项强制根据。
第三项保留第32条事实，供决定依法处罚时使用。 -/
@[legal_model] def disposition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → Mitigation → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := correction.reading.source
     supporting := [⟨noFault.reading.source, .relatedProvision, "无过错不罚独立判断。"⟩,
       ⟨mitigationRequired.reading.source, .relatedProvision, "保留处罚时的从轻、减轻根据。"⟩]
     methods := [.systematic]
     conclusion := "任何强制不罚根据成立时，不再把结果作为仅可不罚处理。"
     scopeNote := "不据从轻减轻事实推断应处或应免。第一款事实矛盾时单独参看第二款判断。"
     externalFacts := ["同一行为的两款事实与第32条各项事实。"] },
   fun minor first timely harmless slight proof special m =>
     let grounds := correction.expected minor first timely harmless slight
     let required := grounds.1.or (noFault.expected proof special)
     if harmless = .established ∧ slight = .established then
       (.undetermined, .undetermined, mitigationRequired.expected m)
     else (required, required.not.and grounds.2, mitigationRequired.expected m)⟩

theorem conflicting_reports (minor first timely proof special : FactStatus) (m : Mitigation) :
    disposition.expected minor first timely .established .established proof special m =
      (.undetermined, .undetermined, mitigationRequired.expected m) := by
  rfl

theorem first_offence (m : Mitigation) (minor : FactStatus) :
    let result := disposition.expected minor .established .established .negated .established
    result .negated .negated m = (.negated, .established, mitigationRequired.expected m) ∧
    result .established .negated m = (.established, .negated, mitigationRequired.expected m) ∧
    result .established .undetermined m =
      (.undetermined, .undetermined, mitigationRequired.expected m) := by
  cases minor <;> exact ⟨rfl, rfl, rfl⟩

/-- 第60条，已立案且已决定。输入从立案起至作出决定依法计入的日数。 -/
@[legal_model] def withinPeriod : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_026", "2021-07-15", 60, "1"⟩,
        "行政机关应当自行政处罚案件立案之日起九十日内作出行政处罚决定。法律、法规、规章另有规定的，从其规定。"⟩
     methods := [.literal]
     conclusion := "九十日内含第九十日，法律、法规、规章另有规定时转查特别规则。"
     scopeNote := "只核普通期限，不计算日历或推定逾期决定的效力。"
     externalFacts := ["特别规定适用情况、依法核定的计入日数。"] },
   fun special elapsed => match special, elapsed with
    | .negated, some n => .ofBool (decide (n ≤ 90))
    | _, _ => .undetermined⟩

theorem decision_late (s : FactStatus) (n : Nat) :
    withinPeriod.expected s (some n) = .negated ↔ s = .negated ∧ 91 ≤ n := by
  cases s <;> simp [withinPeriod, FactStatus.ofBool] <;> split <;> simp_all <;> omega

theorem decision_unknown (s : FactStatus) (d : Option Nat) :
    withinPeriod.expected s d = .undetermined ↔ s ≠ .negated ∨ d = none := by
  cases s <;> cases d <;> simp [withinPeriod, FactStatus.ofBool] <;> split <;> simp

example : [89, 90, 91].map (fun d => withinPeriod.expected .negated (some d)) =
    [.established, .established, .negated] := by decide

-- 仅改变上位规范或违法行为的核定结果，就会改变独立设定权限。
example : creation.expected .established .negated .established .warning none none none =
    (.negated, .negated) ∧
    creation.expected .negated .negated .negated .criticism none none none =
    (.negated, .negated) ∧
    creation.expected .negated .negated .established .criticism none none none =
    (.established, .established) := by decide

example : creation.expected .negated .negated .established .fine (some 1) none (some 1) =
    (.undetermined, .established) ∧
    creation.expected .negated .negated .established .warning (some 1) none none =
    (.undetermined, .undetermined) := by decide

-- 同词异条及同条各项均须保持原定位，数值结果相同也不能交换依据。
example :
    [departmentKinds.reading, localKinds.reading, specification.reading, amount.reading,
      creation.reading, mitigationRequired.reading, correction.reading, noFault.reading,
      withinPeriod.reading].map (fun r =>
        (r.source :: r.supporting.map (·.source)).map fun s =>
          (s.provision.article, s.provision.paragraph)) =
    [[(13, "2")], [(14, "2")], [(13, "1"), (14, "1")], [(13, "2"), (14, "2")],
     [(14, "2"), (13, "2")],
     [(32, "1"), (32, "1.1"), (32, "1.2"), (32, "1.3"), (32, "1.4"), (32, "1.5")],
     [(33, "1")], [(33, "2")], [(60, "1")]] := by decide

end CnLaw.Semantics.AdministrativePenalty.DecisionRules
