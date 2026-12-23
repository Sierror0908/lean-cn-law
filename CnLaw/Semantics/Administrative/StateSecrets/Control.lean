import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Administrative.StateSecrets.Terms

/-!
# 《中华人民共和国保守国家秘密法》定密、知悉与离岗管理
2024-02-27 修订，2024-05-01 施行。第16、17、19、21、25、37、46条。
https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2024/art_4870c40a6f8249389684d03786d41639.html
第25、37条的配套判断限2024-09-01起适用修订后的实施条例时。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2024/art_8f6dddff03bf45eb907697833dab7eb9.html

每次核查同一机关、单位的一件事项。分别检验程序环节，否定只表示该项未满足。
密级沿用 Terms.Grade。证据不足或冲突未解的单项填未定，不据手续推定可公开。
-/
namespace CnLaw.Semantics.StateSecrets.Control
open CnLaw CnLaw.Organization Terms

@[legal_auxiliary "展开三值析取的真值表，供多条证明共用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 两项资格均指同一审核人。指定资格按本事项核实。末项是对承办人具体意见的后续审核批准。 -/
@[legal_model] def review : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_013", "2024-02-27", 16, "2"⟩,
       "机关、单位确定、变更和解除本机关、本单位的国家秘密，应当由承办人提出具体意见，经定密责任人审核批准。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_013", "2024-02-27", 16, "1"⟩,
       "机关、单位主要负责人及其指定的人员为定密责任人，负责本机关、本单位的国家秘密确定、变更和解除工作。"⟩, .relatedProvision, "确定审核人的资格。"⟩]
     conclusion := "承办人提出具体意见后，须由主要负责人或其指定的定密责任人审核批准。"
     scopeNote := "本机关、单位确定、变更或解除本机关、本单位国家秘密的内部程序。否认意见却确认事后批准时保留未定。"
     externalFacts := ["具体意见、主要负责人身份、有效指定、就该意见审核批准及其先后。"] },
   fun opinion head designated approvedAfter =>
     match opinion, approvedAfter with
     | .negated, .established => .undetermined
     | _, _ => opinion.and ((head.or designated).and approvedAfter)⟩

theorem review_iff (o h d a : FactStatus) :
    review.expected o h d a = .established ↔ o = .established ∧
      (h = .established ∨ d = .established) ∧ a = .established := by
  cases o <;> cases a <;> simp [review, FactStatus.and_eq_established_iff, either]

theorem inconsistent_record (h d : FactStatus) :
    review.expected .negated h d .established = .undetermined := rfl

/-! 第17条。按授权来源分别列出密级上限允许的集合。 -/
@[legal_model] def upperGrades : LegalModel (List Grade) :=
  ⟨{ source := ⟨⟨.registered "cn_04_013", "2024-02-27", 17, "2"⟩,
       "中央国家机关、省级机关及其授权的机关、单位可以确定绝密级、机密级和秘密级国家秘密"⟩
     methods := [.literal]
     conclusion := "中央国家机关、省级机关及其授权路径列出全部三级。"
     scopeNote := "仅核对原始定密的法定层级，不概括授予具体权限。" },
   [.top, .confidential, .secret]⟩

@[legal_model] def upperMapping : LegalModel.EnumerationMapping upperGrades where
  entries := [("绝密级", [.top]), ("机密级", [.confidential]), ("秘密级", [.secret])]

@[legal_model] def cityGrades : LegalModel (List Grade) :=
  ⟨{ source := ⟨⟨.registered "cn_04_013", "2024-02-27", 17, "2"⟩,
       "设区的市级机关及其授权的机关、单位可以确定机密级和秘密级国家秘密"⟩
     methods := [.literal]
     conclusion := "设区的市级机关及其授权路径只列机密、秘密。"
     scopeNote := "仅核对原始定密的法定层级，不概括授予具体权限。" },
   [.confidential, .secret]⟩

@[legal_model] def cityMapping : LegalModel.EnumerationMapping cityGrades where
  entries := [("机密级", [.confidential]), ("秘密级", [.secret])]

/-- 前两项分别核定上列两条路径下的具体职权（含有效授权），可有独立的权限来源。
后两项分别为特殊情况下无法通常授权、国家或省级保密行政管理部门已有效授予本项权限。 -/
@[legal_model] def competence : LegalModel
    (Grade → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_013", "2024-02-27", 17, "2"⟩,
       "中央国家机关、省级机关及其授权的机关、单位可以确定绝密级、机密级和秘密级国家秘密；设区的市级机关及其授权的机关、单位可以确定机密级和秘密级国家秘密；特殊情况下无法按照上述规定授权定密的，国家保密行政管理部门或者省、自治区、直辖市保密行政管理部门可以授予机关、单位定密权限。具体的定密权限、授权范围由国家保密行政管理部门规定。"⟩
     methods := [.literal]
     conclusion := "普通路径同时核对层级和具体范围。特殊授权须有无法通常授权的特殊情况及实际授予。"
     scopeNote := "只问第2款原始定密依据，不推断第4款专门权限、派生定密或授权义务。"
     externalFacts := ["各路径主体及事项、密级、授权效力与范围，特殊情况和实际授予。"] },
   fun g upper city exceptional granted =>
     ((upper.and (.ofBool (upperGrades.expected.contains g))).or
       (city.and (.ofBool (cityGrades.expected.contains g)))).or (exceptional.and granted)⟩

theorem top_authority (u c e a : FactStatus) :
    competence.expected .top u c e a = .established ↔
      u = .established ∨ e = .established ∧ a = .established := by
  simp [competence, either, FactStatus.and_eq_established_iff, upperGrades, cityGrades,
    FactStatus.ofBool]

theorem city_only (g : Grade) :
    competence.expected g .negated .established .negated .negated = .established ↔
      g = .confidential ∨ g = .secret := by cases g <;> decide

example : competence.expected .top .negated .established .established .undetermined =
    .undetermined := by decide

/-- 针对需要报请确定的本单位事项。无上级时另核有权业务主管部门或保密行政管理部门。 -/
@[legal_model] def referral : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_013", "2024-02-27", 17, "3"⟩,
       "下级机关、单位认为本机关、本单位产生的有关定密事项属于上级机关、单位的定密权限，应当先行采取保密措施，并立即报请上级机关、单位确定；没有上级机关、单位的，应当立即提请有相应定密权限的业务主管部门或者保密行政管理部门确定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "moj-1728" "中华人民共和国保守国家秘密法实施条例", "2024-09-01", 17, "2"⟩,
       "机关、单位对应当定密但本机关、本单位没有定密权限的事项，先行采取保密措施，并依照法定程序，报上级机关、单位确定；没有上级机关、单位的，报有定密权限的业务主管部门或者保密行政管理部门确定。"⟩,
       .companionNorm, "无上级路径也先行保护。"⟩]
     conclusion := "先行保护与立即报请均须满足，按有无上级选择受报者。"
     scopeNote := "条例施行后，本单位无权且认为属上级权限的事项及无上级的对应情形。"
     externalFacts := ["先行措施、有无上级、立即报请上级、立即提请有权业务主管部门或保密行政管理部门。"] },
   fun protectedFirst hasSuperior superior sector secrecy =>
     protectedFirst.and (match hasSuperior with
       | .established => superior
       | .negated => sector.or secrecy
       | .undetermined => .undetermined)⟩

theorem referral_iff (p h u b s : FactStatus) :
    referral.expected p h u b s = .established ↔ p = .established ∧
      ((h = .established ∧ u = .established) ∨
       (h = .negated ∧ (b = .established ∨ s = .established))) := by
  cases h <;> simp [referral, FactStatus.and_eq_established_iff, either]

/-- 新产生的国家秘密，逐项核查确定内容与同时性。 -/
@[legal_model] def initial : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_013", "2024-02-27", 19, "1"⟩,
       "机关、单位对所产生的国家秘密事项，应当按照保密事项范围的规定确定密级，同时确定保密期限和知悉范围；有条件的可以标注密点。"⟩
     methods := [.literal]
     conclusion := "依保密事项范围确定密级，同时确定期限和知悉范围。密点另按条例核查。"
     scopeNote := "只核对三项确定，不评价期限长短。"
     externalFacts := ["依规定定级、定级时确定期限、定级时确定知悉范围。"] },
   fun graded term audience => graded.and (term.and audience)⟩

theorem initial_iff (g t a : FactStatus) :
    initial.expected g t a = .established ↔
      g = .established ∧ t = .established ∧ a = .established := by
  simp only [initial, FactStatus.and_eq_established_iff]

/-- 范围外人员因工作需要知悉时，另查原定密方有无明确规定及遵守情况。 -/
@[legal_model] def expansion : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_013", "2024-02-27", 21, "3"⟩,
       "国家秘密的知悉范围以外的人员，因工作需要知悉国家秘密的，应当经过机关、单位主要负责人或者其指定的人员批准。原定密机关、单位对扩大国家秘密的知悉范围有明确规定的，应当遵守其规定。"⟩
     methods := [.literal]
     conclusion := "主要负责人或其指定人员批准，且原定密方有明确规定时须遵守。"
     scopeNote := "限已确认范围外且有工作需要者。批准不替代其他手续。"
     externalFacts := ["两类批准、原定密方是否有明确规定、适用时是否遵守。"] },
   fun head designated rules observed =>
     (head.or designated).and (match rules with
       | .negated => .established
       | .established => observed
       | .undetermined => .undetermined)⟩

theorem extra_rules (h d s : FactStatus) :
    expansion.expected h d .established s = .established ↔
      (h = .established ∨ d = .established) ∧ s = .established := by
  simp only [expansion, FactStatus.and_eq_established_iff, either]

theorem approval_alone (s : FactStatus) :
    expansion.expected .negated .established .negated s = .established ∧
    expansion.expected .negated .established .undetermined s = .undetermined ∧
    expansion.expected .negated .established .established s = s := by cases s <;> decide

/-- 条例另以能够明确密点为条件。检查这项义务的触发，不能由三项确定推断。 -/
@[legal_model] def marking : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "moj-1728" "中华人民共和国保守国家秘密法实施条例", "2024-09-01", 17, "3"⟩,
       "机关、单位确定国家秘密，能够明确密点的，按照国家保密规定确定并标注。"⟩
     methods := [.systematic, .literal]
     supporting := [⟨initial.reading.source, .relatedProvision, "第19条后段的密点标注。"⟩]
     conclusion := "在条例适用时，确定国家秘密且能够明确密点的，须依规定确定并标注。"
     scopeNote := "只问本项要求是否触发，不判断标注方式。"
     externalFacts := ["是否正在确定国家秘密、能否明确密点。"] },
   fun classifying identifiable => classifying.and identifiable⟩

theorem marking_trigger (c i : FactStatus) :
    marking.expected c i = .established ↔ c = .established ∧ i = .established :=
  FactStatus.and_eq_established_iff c i

/-! 第25条仅取实施条例第25条的不明确事项，不把争议程序混入。
国家路径成立表示报国家保密行政管理部门，否定指报省级，未定不选择。 -/
@[legal_model] def national : LegalModel (Grade → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_013", "2024-02-27", 25, "1"⟩,
       "机关、单位对是否属于国家秘密或者属于何种密级不明确或者有争议的，由国家保密行政管理部门或者省、自治区、直辖市保密行政管理部门按照国家保密规定确定。"⟩
     methods := [.systematic]
     supporting := [⟨⟨⟨.pending "moj-1728" "中华人民共和国保守国家秘密法实施条例", "2024-09-01", 25, "1"⟩,
       "机关、单位对符合保密法的规定，但保密事项范围没有规定的不明确事项，应当先行拟定密级、保密期限和知悉范围，采取相应的保密措施，并自拟定之日起10个工作日内报有关部门确定。拟定为绝密级的事项和中央国家机关拟定的机密级、秘密级的事项，报国家保密行政管理部门确定；其他机关、单位拟定的机密级、秘密级的事项，报省、自治区、直辖市保密行政管理部门确定。"⟩, .companionNorm, "区分拟定密级和拟定机关。"⟩]
     conclusion := "拟定绝密或由中央国家机关拟定的报国家，其余报省级。"
     scopeNote := "仅条例第25条所述符合法律规定但保密事项范围没有规定的不明确事项。"
     externalFacts := ["已拟定的密级、拟定者是否为中央国家机关。"] },
   fun g central => match g with
     | .top => .established
     | _ => central⟩

theorem destination (g : Grade) (c : FactStatus) :
    (national.expected g c = .established ↔ g = .top ∨ c = .established) ∧
    (national.expected g c = .negated ↔ g ≠ .top ∧ c = .negated) := by
  cases g <;> cases c <;> decide

/-- 分别输入自拟定之日起至报告、接报后至决定依法计入的工作日数。 -/
@[legal_model] def deadlines : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := national.reading.source
     methods := [.systematic]
     supporting := [⟨⟨⟨.pending "moj-1728" "中华人民共和国保守国家秘密法实施条例", "2024-09-01", 25, "1"⟩,
       "机关、单位对符合保密法的规定，但保密事项范围没有规定的不明确事项，应当先行拟定密级、保密期限和知悉范围，采取相应的保密措施，并自拟定之日起10个工作日内报有关部门确定。拟定为绝密级的事项和中央国家机关拟定的机密级、秘密级的事项，报国家保密行政管理部门确定；其他机关、单位拟定的机密级、秘密级的事项，报省、自治区、直辖市保密行政管理部门确定。"⟩, .companionNorm, "拟定至报告。"⟩,
       ⟨⟨⟨.pending "moj-1728" "中华人民共和国保守国家秘密法实施条例", "2024-09-01", 25, "2"⟩,
       "保密行政管理部门接到报告后，应当在10个工作日内作出决定。省、自治区、直辖市保密行政管理部门还应当将所作决定及时报国家保密行政管理部门备案。"⟩, .companionNorm, "接报后至决定。"⟩]
     conclusion := "两个工作日期间分别以10为含本数的上限，不相互借用。"
     scopeNote := "仅条例第25条不明确事项的两项时限，不判断备案。"
     externalFacts := ["按各自起算点及工作日历核定计入日数，未核填空。"] },
   fun report decision =>
     let within : Option Nat → FactStatus
       | none => .undetermined
       | some n => .ofBool (decide (n ≤ 10))
     (within report).and (within decision)⟩

theorem deadlines_iff (r d : Nat) :
    deadlines.expected (some r) (some d) = .established ↔ r ≤ 10 ∧ d ≤ 10 := by
  simp [deadlines, FactStatus.and_eq_established_iff, FactStatus.ofBool] <;> split <;> split <;> simp_all

theorem unknown_days (n : Option Nat) :
    deadlines.expected none n ≠ .established ∧ deadlines.expected n none ≠ .established := by
  simp [deadlines, FactStatus.and_eq_established_iff]

theorem adjacent_days (n : Nat) (h : n ≤ 10) :
    deadlines.expected (some n) (some 9) = .established ∧
    deadlines.expected (some 9) (some n) = .established ∧
    deadlines.expected (some n) (some 10) = .established ∧
    deadlines.expected (some 10) (some n) = .established ∧
    deadlines.expected (some n) (some 11) = .negated ∧
    deadlines.expected (some 11) (some n) = .negated ∧
    deadlines.expected (some n) none = .undetermined ∧
    deadlines.expected none (some n) = .undetermined := by
  simp [deadlines, h, FactStatus.ofBool, FactStatus.and]

example : deadlines.expected (some 0) (some 11) = .negated ∧
    deadlines.expected none (some 11) = .negated := by decide

/-- 输入已拟密级、拟定主体、是否报国家（否指报省级）、先拟期限和范围、采取措施、两段日数。 -/
@[legal_model] def unclear : LegalModel (Grade → FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := national.reading.source
     methods := [.systematic]
     supporting := deadlines.reading.supporting
     conclusion := "先拟三项、采取措施、报对部门且两段均合限，才通过这些环节。"
     scopeNote := "限条例第25条，已先拟密级且受报者在国家与省级保密行政管理部门间核查。"
     externalFacts := ["拟定主体与密级、受报部门、先行拟定其余两项、保护措施、两段工作日。"] },
   fun g central sentNational term scope guarded r d =>
     let correct := match national.expected g central with
       | .established => sentNational
       | .negated => sentNational.not
       | .undetermined => .undetermined
     correct.and (term.and (scope.and (guarded.and (deadlines.expected r d))))⟩

theorem provincial_case (t s p : FactStatus) (r d : Nat) :
    unclear.expected .secret .negated .negated t s p (some r) (some d) = .established ↔
      t = .established ∧ s = .established ∧ p = .established ∧ r ≤ 10 ∧ d ≤ 10 := by
  simp [unclear, national, FactStatus.not, FactStatus.and_eq_established_iff, deadlines_iff]

theorem top_not_provincial (c t s p : FactStatus) (r d : Option Nat) :
    unclear.expected .top c .negated t s p r d = .negated := rfl

/-- 境外提供、向境外在境内设立的组织机构提供、任聘境外人员因工作需要知悉。 -/
@[legal_model] def foreignCase : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_013", "2024-02-27", 37, "1"⟩,
       "机关、单位向境外或者向境外在中国境内设立的组织、机构提供国家秘密，任用、聘用的境外人员因工作需要知悉国家秘密的，按照国家有关规定办理。"⟩
     methods := [.literal]
     conclusion := "两类提供各自触发转引。人员路径须兼具任聘的境外人员身份和工作知悉需要。"
     scopeNote := "仅判断机关、单位是否遇到本条所列情形，不决定是否准许提供。"
     externalFacts := ["两种提供事实、人员身份及任聘关系、工作知悉需要。"] },
   fun abroad domestic employed need => abroad.or (domestic.or (employed.and need))⟩

theorem foreign_iff (a b e n : FactStatus) :
    foreignCase.expected a b e n = .established ↔ a = .established ∨
      b = .established ∨ e = .established ∧ n = .established := by
  simp only [foreignCase, either, FactStatus.and_eq_established_iff]

@[legal_model] def safeguards : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := foreignCase.reading.source
     methods := [.systematic]
     supporting := [⟨⟨⟨.pending "moj-1728" "中华人民共和国保守国家秘密法实施条例", "2024-09-01", 44, "1"⟩,
       "机关、单位向境外或者向境外在中国境内设立的组织、机构提供国家秘密，任用、聘用的境外人员因工作需要知悉国家秘密的，应当按照国家保密规定办理，进行审查评估，签订保密协议，督促落实保密管理要求。"⟩, .companionNorm, "第44条列举的三项办理要求。"⟩]
     conclusion := "审查评估、保密协议、督促落实三项须同时具备。"
     scopeNote := "只检查条例适用时三项手续，不代替其他国家规定。"
     externalFacts := ["已审查评估、已签订保密协议、已督促落实保密管理要求。"] },
   fun assessed agreement supervision => assessed.and (agreement.and supervision)⟩

theorem safeguards_iff (a b s : FactStatus) :
    safeguards.expected a b s = .established ↔
      a = .established ∧ b = .established ∧ s = .established :=
  by simp only [safeguards, FactStatus.and_eq_established_iff]

/-- 同一受聘境外人员在范围外因工作需要知悉，特定的内部批准不能补足协议。 -/
theorem approval_without_agreement (a s : FactStatus) :
    foreignCase.expected .negated .negated .established .established = .established ∧
    expansion.expected .established .negated .established .established = .established ∧
    safeguards.expected a .negated s = .negated := by cases a <;> cases s <;> decide

/-- 离岗离职时机关、单位的三项工作。 -/
@[legal_model] def departure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_013", "2024-02-27", 46, "1"⟩,
       "涉密人员离岗离职应当遵守国家保密规定。机关、单位应当开展保密教育提醒，清退国家秘密载体，实行脱密期管理。涉密人员在脱密期内，不得违反规定就业和出境，不得以任何方式泄露国家秘密；脱密期结束后，应当遵守国家保密规定，对知悉的国家秘密继续履行保密义务。涉密人员严重违反离岗离职及脱密期国家保密规定的，机关、单位应当及时报告同级保密行政管理部门，由保密行政管理部门会同有关部门依法采取处置措施。"⟩
     methods := [.literal]
     conclusion := "教育提醒、载体清退、脱密期管理分别查证，不能相互替代。"
     scopeNote := "限涉密人员离岗离职时的单位工作，不推断个人违规。"
     externalFacts := ["三项工作各自履行情况。"] },
   fun education recovery management => education.and (recovery.and management)⟩

theorem departure_iff (e r m : FactStatus) :
    departure.expected e r m = .established ↔
      e = .established ∧ r = .established ∧ m = .established := by
  simp only [departure, FactStatus.and_eq_established_iff]

/-- 已进入脱密期或已经结束。分别问期内就业出境限制是否适用、期满后继续义务是否触发。 -/
@[legal_model] def restrictions : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := departure.reading.source
     methods := [.literal]
     conclusion := "期内禁止违反规定就业和出境，期满后对知悉的国家秘密继续保密。"
     scopeNote := "第二项只查期满后条款，不否定期内禁泄，不推断期满即可自由就业出境。"
     externalFacts := ["脱密期是否已结束、是否知悉仍属国家秘密的事项。"] },
   fun ended known => (ended.not, ended.and known)⟩

theorem after_period (k : FactStatus) :
    restrictions.expected .negated k = (.established, .negated) ∧
    restrictions.expected .established k = (.negated, k) ∧
    (restrictions.expected .undetermined k).1 = .undetermined := by cases k <;> decide

-- 防止修订前后条号混用。尤其注意两部规范都有第17、25条，第37条转引条例第44条。
example : [review.reading.source, upperGrades.reading.source, cityGrades.reading.source,
    competence.reading.source, referral.reading.source, initial.reading.source,
    expansion.reading.source, marking.reading.source, national.reading.source,
    foreignCase.reading.source, departure.reading.source].map (·.provision.article) =
    [16, 17, 17, 17, 17, 19, 21, 17, 25, 37, 46] := by decide

example : (review.reading.supporting ++ referral.reading.supporting ++
    national.reading.supporting ++ deadlines.reading.supporting ++ safeguards.reading.supporting).map
    (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
    [(16, "1"), (17, "2"), (25, "1"), (25, "1"), (25, "2"), (44, "1")] := by decide

/-! ## 逐条原文—规则机器核验投影（第16、17、19、21、25、37、46条） -/

/-- 第16、17、19、21、25、37、46条各款分句的规范核验标识。 -/
@[legal_model, legal_non_action] inductive ControlClause where
  | art16Para1ResponsiblePersonDef
  | art16Para2ProposeAndApprove
  | art17Para1FollowAuthority
  | art17Para2CentralProvincialGrades
  | art17Para2CityGrades
  | art17Para2ExceptionalGrant
  | art17Para2NationalScopeRules
  | art17Para3ReportSuperior
  | art17Para3NoSuperiorReferral
  | art17Para4PoliceAndSecurityScope
  | art19Para1GradeTermScope
  | art19Para1OptionalPointMarking
  | art21Para1MinimalScope
  | art21Para2LimitToPersonOrOrgan
  | art21Para3OutsideApproval
  | art21Para3FollowOriginalExpansionRules
  | art25Para1UnclearDisputedPremise
  | art25Para1DeterminationAuthority
  | art37Para1ForeignProvisionHandling
  | art46Para1DepartureCompliance
  | art46Para1OrganDepartureDuties
  | art46Para1DeclassificationPeriodBans
  | art46Para1PostPeriodSecrecyDuty
  | art46Para1SeriousViolationReport
  deriving DecidableEq, Repr

@[legal_model] def art16Para1Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 16 "1"
    "机关、单位主要负责人及其指定的人员为定密责任人，负责本机关、本单位的国家秘密确定、变更和解除工作。").literalModel
    "机关、单位主要负责人及其指定人员为定密责任人，负责本单位定密、变更和解除工作。"
    "仅核对第16条第1款。"
    [.art16Para1ResponsiblePersonDef]
@[legal_model] def art16Para1Map : LegalModel.EnumerationMapping art16Para1Model :=
  art16Para1Model.mapSingleExplicit "机关、单位主要负责人及其指定的人员为定密责任人，负责本机关、本单位的国家秘密确定、变更和解除工作"
  [.art16Para1ResponsiblePersonDef]
@[norm_projection] def art16Para1Projection : LegalModel.EnumerationProjection art16Para1Model :=
  art16Para1Map.statement .composition "定密责任人"

@[legal_model] def art16Para2Model : LegalModel (List ControlClause) :=
  review.reading.source.literalModel
    "确定、变更和解除国家秘密须由承办人提出具体意见并经定密责任人审核批准。"
    "仅核对第16条第2款。"
    [.art16Para2ProposeAndApprove]
@[legal_model] def art16Para2Map : LegalModel.EnumerationMapping art16Para2Model :=
  art16Para2Model.mapSingleExplicit "机关、单位确定、变更和解除本机关、本单位的国家秘密，应当由承办人提出具体意见，经定密责任人审核批准" [.art16Para2ProposeAndApprove]
@[norm_projection] def art16Para2Projection : LegalModel.EnumerationProjection art16Para2Model :=
  art16Para2Map.statement .procedure "机关、单位"
    (decode := art16Para2Map.decodeExact
      "确定、变更和解除本机关、本单位的国家秘密，应当由承办人提出具体意见，经定密责任人审核批准"
      "机关、单位确定、变更和解除本机关、本单位的国家秘密，应当由承办人提出具体意见，经定密责任人审核批准")

@[legal_model] def art17Para1Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 17 "1"
    "确定国家秘密的密级，应当遵守定密权限。").literalModel
    "确定国家秘密的密级应当遵守定密权限。"
    "仅核对第17条第1款。"
    [.art17Para1FollowAuthority]
@[legal_model] def art17Para1Map : LegalModel.EnumerationMapping art17Para1Model :=
  art17Para1Model.mapSingleExplicit "确定国家秘密的密级，应当遵守定密权限" [.art17Para1FollowAuthority]
@[norm_projection] def art17Para1Projection : LegalModel.EnumerationProjection art17Para1Model :=
  art17Para1Map.statement .duty "确定国家秘密的密级的机关、单位"
    (decode := art17Para1Map.decodeExact "应当遵守定密权限" "确定国家秘密的密级，应当遵守定密权限")

@[legal_model] def art17Para2Rec1Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 17 "2"
    "中央国家机关、省级机关及其授权的机关、单位可以确定绝密级、机密级和秘密级国家秘密；").literalModel
    "中央国家机关、省级机关及其授权单位可确定绝密、机密、秘密三级国家秘密。"
    "仅核对第17条第2款第1分句。"
    [.art17Para2CentralProvincialGrades]
@[legal_model] def art17Para2Rec1Map : LegalModel.EnumerationMapping art17Para2Rec1Model :=
  art17Para2Rec1Model.mapSingleExplicit "中央国家机关、省级机关及其授权的机关、单位可以确定绝密级、机密级和秘密级国家秘密"
  [.art17Para2CentralProvincialGrades]
@[norm_projection] def art17Para2Rec1Projection : LegalModel.EnumerationProjection art17Para2Rec1Model :=
  art17Para2Rec1Map.statement .authority "中央国家机关、省级机关及其授权的机关、单位"
    (decode := art17Para2Rec1Map.decodeExact
      "可以确定绝密级、机密级和秘密级国家秘密"
      "中央国家机关、省级机关及其授权的机关、单位可以确定绝密级、机密级和秘密级国家秘密")

@[legal_model] def art17Para2Rec2Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 17 "2"
    "设区的市级机关及其授权的机关、单位可以确定机密级和秘密级国家秘密；").literalModel
    "设区的市级机关及其授权单位可确定机密级和秘密级国家秘密。"
    "仅核对第17条第2款第2分句。"
    [.art17Para2CityGrades]
@[legal_model] def art17Para2Rec2Map : LegalModel.EnumerationMapping art17Para2Rec2Model :=
  art17Para2Rec2Model.mapSingleExplicit "设区的市级机关及其授权的机关、单位可以确定机密级和秘密级国家秘密" [.art17Para2CityGrades]
@[norm_projection] def art17Para2Rec2Projection : LegalModel.EnumerationProjection art17Para2Rec2Model :=
  art17Para2Rec2Map.statement .authority "设区的市级机关及其授权的机关、单位"
    (decode := art17Para2Rec2Map.decodeExact
      "可以确定机密级和秘密级国家秘密"
      "设区的市级机关及其授权的机关、单位可以确定机密级和秘密级国家秘密")

@[legal_model] def art17Para2Rec3Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 17 "2"
    "特殊情况下无法按照上述规定授权定密的，国家保密行政管理部门或者省、自治区、直辖市保密行政管理部门可以授予机关、单位定密权限。").literalModel
    "特殊情况下国家或省级保密行政管理部门可授予机关、单位定密权限。"
    "仅核对第17条第2款第3分句。"
    [.art17Para2ExceptionalGrant]
@[legal_model] def art17Para2Rec3Map : LegalModel.EnumerationMapping art17Para2Rec3Model :=
  art17Para2Rec3Model.mapSingleExplicit
    "特殊情况下无法按照上述规定授权定密的，国家保密行政管理部门或者省、自治区、直辖市保密行政管理部门可以授予机关、单位定密权限"
    [.art17Para2ExceptionalGrant]
@[norm_projection] def art17Para2Rec3Projection : LegalModel.EnumerationProjection art17Para2Rec3Model :=
  art17Para2Rec3Map.statement .authority "国家保密行政管理部门或者省、自治区、直辖市保密行政管理部门"
    (decode := art17Para2Rec3Map.decodeExact
      "特殊情况下无法按照上述规定授权定密的，可以授予机关、单位定密权限"
      "特殊情况下无法按照上述规定授权定密的，国家保密行政管理部门或者省、自治区、直辖市保密行政管理部门可以授予机关、单位定密权限")
    (prerequisites := ["特殊情况下无法按照上述规定授权定密"])

@[legal_model] def art17Para2Rec4Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 17 "2"
    "具体的定密权限、授权范围由国家保密行政管理部门规定。").literalModel
    "具体的定密权限和授权范围由国家保密行政管理部门规定。"
    "仅核对第17条第2款末句。"
    [.art17Para2NationalScopeRules]
@[legal_model] def art17Para2Rec4Map : LegalModel.EnumerationMapping art17Para2Rec4Model :=
  art17Para2Rec4Model.mapSingleExplicit "具体的定密权限、授权范围由国家保密行政管理部门规定" [.art17Para2NationalScopeRules]
@[norm_projection] def art17Para2Rec4Projection : LegalModel.EnumerationProjection art17Para2Rec4Model :=
  art17Para2Rec4Map.statement .other "国家保密行政管理部门"
    (decode := art17Para2Rec4Map.decodeExact
      "规定具体的定密权限、授权范围"
      "具体的定密权限、授权范围由国家保密行政管理部门规定")

@[legal_model] def art17Para3Rec1Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 17 "3"
    "下级机关、单位认为本机关、本单位产生的有关定密事项属于上级机关、单位的定密权限，应当先行采取保密措施，并立即报请上级机关、单位确定；").literalModel
    "下级单位认为属上级定密权限的须先行采取保密措施并立即报请上级确定。"
    "仅核对第17条第3款前段。"
    [.art17Para3ReportSuperior]
@[legal_model] def art17Para3Rec1Map : LegalModel.EnumerationMapping art17Para3Rec1Model :=
  art17Para3Rec1Model.mapSingleExplicit
    "下级机关、单位认为本机关、本单位产生的有关定密事项属于上级机关、单位的定密权限，应当先行采取保密措施，并立即报请上级机关、单位确定"
    [.art17Para3ReportSuperior]
@[norm_projection] def art17Para3Rec1Projection : LegalModel.EnumerationProjection art17Para3Rec1Model :=
  art17Para3Rec1Map.statement .duty "下级机关、单位"
    (decode := art17Para3Rec1Map.decodeExact
      "认为本机关、本单位产生的有关定密事项属于上级机关、单位的定密权限，应当先行采取保密措施，并立即报请上级机关、单位确定"
      "下级机关、单位认为本机关、本单位产生的有关定密事项属于上级机关、单位的定密权限，应当先行采取保密措施，并立即报请上级机关、单位确定")
    (prerequisites := ["认为本机关、本单位产生的有关定密事项属于上级机关、单位的定密权限"])
    (proceduralTiming := some "立即")

@[legal_model] def art17Para3Rec2Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 17 "3"
    "没有上级机关、单位的，应当立即提请有相应定密权限的业务主管部门或者保密行政管理部门确定。").literalModel
    "没有上级机关、单位的应当立即提请有权业务主管部门或保密行政管理部门确定。"
    "仅核对第17条第3款后段。"
    [.art17Para3NoSuperiorReferral]
@[legal_model] def art17Para3Rec2Map : LegalModel.EnumerationMapping art17Para3Rec2Model :=
  art17Para3Rec2Model.mapSingleExplicit "没有上级机关、单位的，应当立即提请有相应定密权限的业务主管部门或者保密行政管理部门确定" [.art17Para3NoSuperiorReferral]
@[norm_projection] def art17Para3Rec2Projection : LegalModel.EnumerationProjection art17Para3Rec2Model :=
  art17Para3Rec2Map.statement .duty "下级机关、单位"
    (prerequisites := ["没有上级机关、单位"])
    (proceduralTiming := some "立即")

@[legal_model] def art17Para4Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 17 "4"
    "公安机关、国家安全机关在其工作范围内按照规定的权限确定国家秘密的密级。").literalModel
    "公安机关、国家安全机关在其工作范围内按规定权限确定国家秘密密级。"
    "仅核对第17条第4款。"
    [.art17Para4PoliceAndSecurityScope]
@[legal_model] def art17Para4Map : LegalModel.EnumerationMapping art17Para4Model :=
  art17Para4Model.mapSingleExplicit "公安机关、国家安全机关在其工作范围内按照规定的权限确定国家秘密的密级" [.art17Para4PoliceAndSecurityScope]
@[norm_projection] def art17Para4Projection : LegalModel.EnumerationProjection art17Para4Model :=
  art17Para4Map.statement .authority "公安机关、国家安全机关"
    (decode := art17Para4Map.decodeExact
      "在其工作范围内按照规定的权限确定国家秘密的密级"
      "公安机关、国家安全机关在其工作范围内按照规定的权限确定国家秘密的密级")
    (territorialScope := some "工作范围内")

@[legal_model] def art19Para1Rec1Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 19 "1"
    "机关、单位对所产生的国家秘密事项，应当按照保密事项范围的规定确定密级，同时确定保密期限和知悉范围；").literalModel
    "机关、单位产生国家秘密事项须依规定确定密级并同时确定保密期限和知悉范围。"
    "仅核对第19条第1款前段。"
    [.art19Para1GradeTermScope]
@[legal_model] def art19Para1Rec1Map : LegalModel.EnumerationMapping art19Para1Rec1Model :=
  art19Para1Rec1Model.mapSingleExplicit "机关、单位对所产生的国家秘密事项，应当按照保密事项范围的规定确定密级，同时确定保密期限和知悉范围" [.art19Para1GradeTermScope]
@[norm_projection] def art19Para1Rec1Projection : LegalModel.EnumerationProjection art19Para1Rec1Model :=
  art19Para1Rec1Map.statement .duty "机关、单位"
    (decode := art19Para1Rec1Map.decodeExact
      "对所产生的国家秘密事项，应当按照保密事项范围的规定确定密级，同时确定保密期限和知悉范围"
      "机关、单位对所产生的国家秘密事项，应当按照保密事项范围的规定确定密级，同时确定保密期限和知悉范围")

@[legal_model] def art19Para1Rec2Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 19 "1"
    "有条件的可以标注密点。").literalModel
    "有条件的可以标注密点。"
    "仅核对第19条第1款后段。"
    [.art19Para1OptionalPointMarking]
@[legal_model] def art19Para1Rec2Map : LegalModel.EnumerationMapping art19Para1Rec2Model :=
  art19Para1Rec2Model.mapSingleExplicit "有条件的可以标注密点" [.art19Para1OptionalPointMarking]
@[norm_projection] def art19Para1Rec2Projection : LegalModel.EnumerationProjection art19Para1Rec2Model :=
  art19Para1Rec2Map.statement .permission "机关、单位"
    (prerequisites := ["有条件的"])

@[legal_model] def art21Para1Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 21 "1"
    "国家秘密的知悉范围，应当根据工作需要限定在最小范围。").literalModel
    "国家秘密知悉范围应当根据工作需要限定在最小范围。"
    "仅核对第21条第1款。"
    [.art21Para1MinimalScope]
@[legal_model] def art21Para1Map : LegalModel.EnumerationMapping art21Para1Model :=
  art21Para1Model.mapSingleExplicit "国家秘密的知悉范围，应当根据工作需要限定在最小范围" [.art21Para1MinimalScope]
@[norm_projection] def art21Para1Projection : LegalModel.EnumerationProjection art21Para1Model :=
  art21Para1Map.statement .duty "机关、单位"

@[legal_model] def art21Para2Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 21 "2"
    "国家秘密的知悉范围能够限定到具体人员的，限定到具体人员；不能限定到具体人员的，限定到机关、单位，由该机关、单位限定到具体人员。").literalModel
    "知悉范围能限定到具体人员的限定到具体人员，否则限定到机关单位再限定到具体人员。"
    "仅核对第21条第2款。"
    [.art21Para2LimitToPersonOrOrgan]
@[legal_model] def art21Para2Map : LegalModel.EnumerationMapping art21Para2Model :=
  art21Para2Model.mapSingleExplicit
    "国家秘密的知悉范围能够限定到具体人员的，限定到具体人员；不能限定到具体人员的，限定到机关、单位，由该机关、单位限定到具体人员"
    [.art21Para2LimitToPersonOrOrgan]
@[norm_projection] def art21Para2Projection : LegalModel.EnumerationProjection art21Para2Model :=
  art21Para2Map.statement .procedure "机关、单位"

@[legal_model] def art21Para3Rec1Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 21 "3"
    "国家秘密的知悉范围以外的人员，因工作需要知悉国家秘密的，应当经过机关、单位主要负责人或者其指定的人员批准。").literalModel
    "知悉范围外人员因工作需要知悉国家秘密的须经主要负责人或其指定人员批准。"
    "仅核对第21条第3款第1句。"
    [.art21Para3OutsideApproval]
@[legal_model] def art21Para3Rec1Map : LegalModel.EnumerationMapping art21Para3Rec1Model :=
  art21Para3Rec1Model.mapSingleExplicit "国家秘密的知悉范围以外的人员，因工作需要知悉国家秘密的，应当经过机关、单位主要负责人或者其指定的人员批准"
  [.art21Para3OutsideApproval]
@[norm_projection] def art21Para3Rec1Projection : LegalModel.EnumerationProjection art21Para3Rec1Model :=
  art21Para3Rec1Map.statement .procedure "知悉范围以外的人员"
    (decode := art21Para3Rec1Map.decodeExact
      "因工作需要知悉国家秘密的，应当经过机关、单位主要负责人或者其指定的人员批准"
      "国家秘密的知悉范围以外的人员，因工作需要知悉国家秘密的，应当经过机关、单位主要负责人或者其指定的人员批准")
    (prerequisites := ["因工作需要知悉国家秘密"])

@[legal_model] def art21Para3Rec2Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 21 "3"
    "原定密机关、单位对扩大国家秘密的知悉范围有明确规定的，应当遵守其规定。").literalModel
    "原定密机关、单位对扩大知悉范围有明确规定的应当遵守其规定。"
    "仅核对第21条第3款第2句。"
    [.art21Para3FollowOriginalExpansionRules]
@[legal_model] def art21Para3Rec2Map : LegalModel.EnumerationMapping art21Para3Rec2Model :=
  art21Para3Rec2Model.mapSingleExplicit "原定密机关、单位对扩大国家秘密的知悉范围有明确规定的，应当遵守其规定" [.art21Para3FollowOriginalExpansionRules]
@[norm_projection] def art21Para3Rec2Projection : LegalModel.EnumerationProjection art21Para3Rec2Model :=
  art21Para3Rec2Map.statement .duty "机关、单位"
    (prerequisites := ["原定密机关、单位对扩大国家秘密的知悉范围有明确规定"])

@[legal_model] def art25Para1PremiseModel : LegalModel (List ControlClause) :=
  national.reading.source.literalModel
    "机关、单位对是否属于国家秘密或者属于何种密级不明确或者有争议的情形构成报请确定前提。"
    "补齐第25条第1款前段全文映射（上游规范抽取仅截取后段决定句）。"
    [.art25Para1UnclearDisputedPremise]
@[legal_model] def art25Para1PremiseMap : LegalModel.EnumerationMapping art25Para1PremiseModel :=
  art25Para1PremiseModel.mapSingleExplicit "机关、单位对是否属于国家秘密或者属于何种密级不明确或者有争议的" [.art25Para1UnclearDisputedPremise]

@[legal_model] def art25Para1Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 25 "1"
    "由国家保密行政管理部门或者省、自治区、直辖市保密行政管理部门按照国家保密规定确定。").literalModel
    "不明确或有争议事项由国家或省级保密行政管理部门按国家保密规定确定。"
    "仅核对第25条第1款后段。"
    [.art25Para1DeterminationAuthority]
@[legal_model] def art25Para1Map : LegalModel.EnumerationMapping art25Para1Model :=
  art25Para1Model.mapSingleExplicit "由国家保密行政管理部门或者省、自治区、直辖市保密行政管理部门按照国家保密规定确定" [.art25Para1DeterminationAuthority]
@[norm_projection] def art25Para1Projection : LegalModel.EnumerationProjection art25Para1Model :=
  art25Para1Map.statement .authority "国家保密行政管理部门或者省、自治区、直辖市保密行政管理部门"
    (decode := art25Para1Map.decodeExact
      "对是否属于国家秘密或者属于何种密级不明确或者有争议的事项，按照国家保密规定确定"
      "由国家保密行政管理部门或者省、自治区、直辖市保密行政管理部门按照国家保密规定确定")
    (prerequisites := ["机关、单位对是否属于国家秘密或者属于何种密级不明确或者有争议"])

@[legal_model] def art37Para1Model : LegalModel (List ControlClause) :=
  foreignCase.reading.source.literalModel
    "向境外或境外在境内机构提供国家秘密、任聘境外人员因工作需要知悉的，按国家有关规定办理。"
    "仅核对第37条全文。"
    [.art37Para1ForeignProvisionHandling]
@[legal_model] def art37Para1Map : LegalModel.EnumerationMapping art37Para1Model :=
  art37Para1Model.mapSingleExplicit
    "机关、单位向境外或者向境外在中国境内设立的组织、机构提供国家秘密，任用、聘用的境外人员因工作需要知悉国家秘密的，按照国家有关规定办理"
    [.art37Para1ForeignProvisionHandling]
@[norm_projection] def art37Para1Projection : LegalModel.EnumerationProjection art37Para1Model :=
  art37Para1Map.statement .procedure "机关、单位"
    (decode := art37Para1Map.decodeExact
      "向境外或境外在中国境内设立的组织、机构提供国家秘密，或任用、聘用的境外人员因工作需要知悉国家秘密的，按照国家有关规定办理"
      "机关、单位向境外或者向境外在中国境内设立的组织、机构提供国家秘密，任用、聘用的境外人员因工作需要知悉国家秘密的，按照国家有关规定办理")
    (prerequisites := ["向境外或者向境外在中国境内设立的组织、机构提供国家秘密", "任用、聘用的境外人员因工作需要知悉国家秘密"])

@[legal_model] def art46Para1Rec1Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 46 "1"
    "涉密人员离岗离职应当遵守国家保密规定。").literalModel
    "涉密人员离岗离职应当遵守国家保密规定。"
    "仅核对第46条第1款第1句。"
    [.art46Para1DepartureCompliance]
@[legal_model] def art46Para1Rec1Map : LegalModel.EnumerationMapping art46Para1Rec1Model :=
  art46Para1Rec1Model.mapSingleExplicit "涉密人员离岗离职应当遵守国家保密规定" [.art46Para1DepartureCompliance]
@[norm_projection] def art46Para1Rec1Projection : LegalModel.EnumerationProjection art46Para1Rec1Model :=
  art46Para1Rec1Map.statement .duty "涉密人员"
    (decode := art46Para1Rec1Map.decodeExact "离岗离职应当遵守国家保密规定" "涉密人员离岗离职应当遵守国家保密规定")

@[legal_model] def art46Para1Rec2Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 46 "1"
    "机关、单位应当开展保密教育提醒，清退国家秘密载体，实行脱密期管理。").literalModel
    "机关、单位应当开展保密教育提醒、清退国家秘密载体并实行脱密期管理。"
    "仅核对第46条第1款第2句。"
    [.art46Para1OrganDepartureDuties]
@[legal_model] def art46Para1Rec2Map : LegalModel.EnumerationMapping art46Para1Rec2Model :=
  art46Para1Rec2Model.mapSingleExplicit "机关、单位应当开展保密教育提醒，清退国家秘密载体，实行脱密期管理" [.art46Para1OrganDepartureDuties]
@[norm_projection] def art46Para1Rec2Projection : LegalModel.EnumerationProjection art46Para1Rec2Model :=
  art46Para1Rec2Map.statement .duty "机关、单位"
    (decode := art46Para1Rec2Map.decodeExact
      "开展保密教育提醒，清退国家秘密载体，实行脱密期管理"
      "机关、单位应当开展保密教育提醒，清退国家秘密载体，实行脱密期管理")

@[legal_model] def art46Para1Rec3Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 46 "1"
    "涉密人员在脱密期内，不得违反规定就业和出境，不得以任何方式泄露国家秘密").literalModel
    "涉密人员在脱密期内不得违反规定就业和出境、不得以任何方式泄露国家秘密。"
    "仅核对第46条第1款第3句前段。"
    [.art46Para1DeclassificationPeriodBans]
@[legal_model] def art46Para1Rec3Map : LegalModel.EnumerationMapping art46Para1Rec3Model :=
  art46Para1Rec3Model.mapSingleExplicit "涉密人员在脱密期内，不得违反规定就业和出境，不得以任何方式泄露国家秘密" [.art46Para1DeclassificationPeriodBans]
@[norm_projection] def art46Para1Rec3Projection : LegalModel.EnumerationProjection art46Para1Rec3Model :=
  art46Para1Rec3Map.statement .prohibition "涉密人员"
    (decode := art46Para1Rec3Map.decodeExact
      "不得违反规定就业和出境，不得以任何方式泄露国家秘密"
      "涉密人员在脱密期内，不得违反规定就业和出境，不得以任何方式泄露国家秘密")
    (prerequisites := ["在脱密期内"])
    (proceduralTiming := some "脱密期内")

@[legal_model] def art46Para1Rec4Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 46 "1"
    "脱密期结束后，应当遵守国家保密规定，对知悉的国家秘密继续履行保密义务。").literalModel
    "脱密期结束后涉密人员对知悉的国家秘密继续履行保密义务。"
    "仅核对第46条第1款第3句后段。"
    [.art46Para1PostPeriodSecrecyDuty]
@[legal_model] def art46Para1Rec4Map : LegalModel.EnumerationMapping art46Para1Rec4Model :=
  art46Para1Rec4Model.mapSingleExplicit "脱密期结束后，应当遵守国家保密规定，对知悉的国家秘密继续履行保密义务" [.art46Para1PostPeriodSecrecyDuty]
@[norm_projection] def art46Para1Rec4Projection : LegalModel.EnumerationProjection art46Para1Rec4Model :=
  art46Para1Rec4Map.statement .duty "涉密人员"
    (decode := art46Para1Rec4Map.decodeExact
      "遵守国家保密规定，对知悉的国家秘密继续履行保密义务"
      "脱密期结束后，应当遵守国家保密规定，对知悉的国家秘密继续履行保密义务")
    (prerequisites := ["脱密期结束后"])
    (proceduralTiming := some "脱密期结束后")

@[legal_model] def art46Para1Rec5Model : LegalModel (List ControlClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 46 "1"
    "涉密人员严重违反离岗离职及脱密期国家保密规定的，机关、单位应当及时报告同级保密行政管理部门，由保密行政管理部门会同有关部门依法采取处置措施。").literalModel
    "涉密人员严重违反离岗离职及脱密期规定的，单位应及时报告同级保密行政管理部门依法处置。"
    "仅核对第46条第1款末句。"
    [.art46Para1SeriousViolationReport]
@[legal_model] def art46Para1Rec5Map : LegalModel.EnumerationMapping art46Para1Rec5Model :=
  art46Para1Rec5Model.mapSingleExplicit
    "涉密人员严重违反离岗离职及脱密期国家保密规定的，机关、单位应当及时报告同级保密行政管理部门，由保密行政管理部门会同有关部门依法采取处置措施"
    [.art46Para1SeriousViolationReport]
@[norm_projection] def art46Para1Rec5Projection : LegalModel.EnumerationProjection art46Para1Rec5Model :=
  art46Para1Rec5Map.statement .procedure "机关、单位"
    (decode := art46Para1Rec5Map.decodeExact
      "及时报告同级保密行政管理部门，由保密行政管理部门会同有关部门依法采取处置措施"
      "涉密人员严重违反离岗离职及脱密期国家保密规定的，机关、单位应当及时报告同级保密行政管理部门，由保密行政管理部门会同有关部门依法采取处置措施")
    (prerequisites := ["涉密人员严重违反离岗离职及脱密期国家保密规定"])

end CnLaw.Semantics.StateSecrets.Control
