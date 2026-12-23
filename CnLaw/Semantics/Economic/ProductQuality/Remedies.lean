import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国产品质量法》从抽检异议到赔偿追偿
2018-12-29 第三次修正并施行。https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_cc0398e33f8d4e4fb591940fde346cea.html
第15、26、33、40、41、43、45条。每次核同一产品、同一争议和相应法定主体。
分别问程序条件、质量要求、售后责任、缺陷损害及期间。未定事实用三值逻辑，
主体或记录一致性未经确认时不作个案归责。期间输入为依法核算后的计数。
-/

namespace CnLaw.Semantics.Economic.ProductQuality.Remedies
open CnLaw CnLaw.Organization
open FactStatus

@[legal_auxiliary "三值析取成立的通用化简式"]
private theorem either_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的通用化简式"]
private theorem negative_yes (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

/-! ## 抽查检验结果异议 -/

@[legal_model, legal_non_action] inductive Party where
  | producer | seller
  deriving DecidableEq

@[legal_model] def applicants : LegalModel (List Party) :=
  ⟨{ source := .inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "4"
       "生产者、销售者"
     methods := [.literal]
     conclusion := "复检申请主体限生产者和销售者。"
     scopeNote := "只核本款申请主体，实际身份另核。" },
   [.producer, .seller]⟩

@[legal_model] def applicantsMapping : LegalModel.EnumerationMapping applicants where
  entries := [("生产者", [.producer]), ("销售者", [.seller])]

@[legal_model, legal_non_action] inductive Destination where
  | implementing | superior
  deriving DecidableEq

@[legal_model] def destinations : LegalModel (List Destination) :=
  ⟨{ source := .inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "4"
       "实施监督抽查的市场监督管理部门或者其上级市场监督管理部门"
     methods := [.literal]
     conclusion := "以实施本次监督抽查的部门为准确定两个去向。"
     scopeNote := "上级关系须经核定。" },
   [.implementing, .superior]⟩

@[legal_model] def destinationsMapping : LegalModel.EnumerationMapping destinations where
  entries := [("实施监督抽查的市场监督管理部门", [.implementing]), ("其上级市场监督管理部门", [.superior])]

/-- 按收到检验结果后依法计入的日数核对。申请人须经确认为生产者或销售者。
两个去向分别指实施抽查的市场监管部门及其上级市场监管部门。 -/
@[legal_model] def recheck :
    LegalModel ((Party → FactStatus) → FactStatus → (Destination → FactStatus) → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "4"
       "生产者、销售者对抽查检验的结果有异议的，可以自收到检验结果之日起十五日内向实施监督抽查的市场监督管理部门或者其上级市场监督管理部门申请复检，由受理复检的市场监督管理部门作出复检结论。"
     methods := [.literal]
     conclusion := "有异议且向任一法定部门申请，十五日内含第十五日。"
     scopeNote := "只核申请条件，不判受理、复检可行性及结论。"
     externalFacts := ["申请人资格、对结果有异议、两种去向、自收到结果依法计入的日数。"] },
   fun identity objection sent elapsed =>
     let eligible := (applicants.expected.map identity).foldr FactStatus.or .negated
     let reached := (destinations.expected.map sent).foldr FactStatus.or .negated
     if eligible = .established then
       (objection.and reached).and (match elapsed with
         | none => .undetermined
         | some days => ofBool (decide (days ≤ 15)))
     else .undetermined⟩

theorem recheck_iff (a : Party → FactStatus) (b : FactStatus) (d : Destination → FactStatus) (n : Nat) :
    recheck.expected a b d (some n) = .established ↔
      (a .producer = .established ∨ a .seller = .established) ∧ b = .established ∧
      (d .implementing = .established ∨ d .superior = .established) ∧ n ≤ 15 := by
  by_cases h : n ≤ 15 <;>
    simp [recheck, applicants, destinations, h, either_yes, ofBool] <;>
    split <;> simp_all [and_eq_established_iff, either_yes]

theorem recheck_boundary (d : FactStatus) :
    let test := recheck.expected (fun p => ofBool (decide (p = .producer))) .established
      (fun t => if t = .superior then .established else d)
    test (some 14) = .established ∧ test (some 15) = .established ∧
    test (some 16) = .negated ∧ test none = .undetermined := by
  cases d <;> decide

theorem recheck_outside (b : FactStatus) (d : Destination → FactStatus) (n : Option Nat) :
    recheck.expected (fun _ => .negated) b d n = .undetermined := by rfl

/-! ## 生产质量与进货查验 -/

@[legal_model, legal_non_action] inductive QualityTest where
  | safety | performance | conformity
  deriving DecidableEq

@[legal_model] def requirements : LegalModel (List QualityTest) :=
  ⟨{ source := .inEdition ⟨"cn_05_013", "2018-12-29"⟩ 26 "2"
       "产品质量应当符合下列要求："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 26 "2.1"
       "（一）不存在危及人身、财产安全的不合理的危险，有保障人体健康和人身、财产安全的国家标准、行业标准的，应当符合该标准；", .relatedProvision, "危险和适用安全标准同时查。"⟩,
       ⟨.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 26 "2.2"
       "（二）具备产品应当具备的使用性能，但是，对产品存在使用性能的瑕疵作出说明的除外；", .relatedProvision, "说明只影响使用性能。"⟩,
       ⟨.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 26 "2.3"
       "（三）符合在产品或者其包装上注明采用的产品标准，符合以产品说明、实物样品等方式表明的质量状况。", .relatedProvision, "注明标准和表明质量并查。"⟩]
     conclusion := "三项要求累积适用。"
     scopeNote := "质量表明方式不限于说明和样品。" },
   [.safety, .performance, .conformity]⟩

@[legal_model] def requirementsMapping : LegalModel.EnumerationMapping requirements where
  entries := [
    ("不存在危及人身、财产安全的不合理的危险，有保障人体健康和人身、财产安全的国家标准、行业标准的，应当符合该标准", [.safety]),
    ("具备产品应当具备的使用性能，但是，对产品存在使用性能的瑕疵作出说明的除外", [.performance]),
    ("符合在产品或者其包装上注明采用的产品标准，符合以产品说明、实物样品等方式表明的质量状况", [.conformity])]
  termsPresent := by decide +kernel
  distinctTerms := by decide +kernel

/-- 不符以实际适用的标准或实际表明的质量为参照。确认无此参照时相应不符为否，
尚未查清有无参照时保留未定。 -/
@[legal_model] structure Shortfall where
  lacksPerformance : FactStatus
  markedStandardMismatch : FactStatus
  representedQualityMismatch : FactStatus

@[legal_model] def quality :
    LegalModel (Shortfall → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := requirements.reading.source
     methods := [.literal]
     supporting := requirements.reading.supporting
     conclusion := "说明性能瑕疵不消除不合理危险、安全标准不符或与明示质量不符。"
     scopeNote := "只核第2款，说明是否充分另核，本项未规定事先二字。"
     externalFacts := ["三种不足、危险、违反适用安全标准、对应瑕疵已说明。"] },
   fun x danger breach explained =>
     all (requirements.expected.map fun
       | .safety => (danger.or breach).not
       | .performance => x.lacksPerformance.not.or explained
       | .conformity => (x.markedStandardMismatch.or x.representedQualityMismatch).not)⟩

theorem disclosed_quality (x : Shortfall) (d b : FactStatus) :
    quality.expected x d b .established = .established ↔
      (d = .negated ∧ b = .negated) ∧
      x.markedStandardMismatch = .negated ∧ x.representedQualityMismatch = .negated := by
  simp [quality, requirements, all, and_eq_established_iff, negative_yes, or_eq_negated_iff, either_yes]

@[legal_model, legal_non_action] inductive InspectionItem where
  | certificate | otherLabels
  deriving DecidableEq

@[legal_model] def inspectionItems : LegalModel (List InspectionItem) :=
  ⟨{ source := .inEdition ⟨"cn_05_013", "2018-12-29"⟩ 33 "1"
       "验明产品合格证明和其他标识。"
     methods := [.literal]
     conclusion := "合格证明之外还有其他标识。"
     scopeNote := "具体适用标识另核，不封闭其他标识种类。" },
   [.certificate, .otherLabels]⟩

@[legal_model] def inspectionItemsMapping : LegalModel.EnumerationMapping inspectionItems where
  entries := [("产品合格证明", [.certificate]), ("其他标识", [.otherLabels])]

@[legal_model] def intake :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_013", "2018-12-29"⟩ 33 "1"
       "销售者应当建立并执行进货检查验收制度，验明产品合格证明和其他标识。"
     methods := [.literal]
     conclusion := "制度须建立且执行，验明合格证明与其他标识缺一不可。"
     scopeNote := "对销售者的本次进货核查履行，不据此推断产品一定合格。"
     externalFacts := ["建制、执行、验明合格证明、验明其他标识。"] },
   fun setup run certificate labels => (setup.and run).and (all (inspectionItems.expected.map fun
     | .certificate => certificate
     | .otherLabels => labels))⟩

theorem intake_iff (a b c d : FactStatus) :
    intake.expected a b c d = .established ↔
      (a = .established ∧ b = .established) ∧ c = .established ∧ d = .established := by
  simp [intake, inspectionItems, all, and_eq_established_iff]

/-! ## 售后责任和内部追偿 -/

@[legal_model, legal_non_action] inductive Ground where
  | undisclosed | standard | representation
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := .inEdition ⟨"cn_05_013", "2018-12-29"⟩ 40 "1"
       "售出的产品有下列情形之一的，销售者应当负责修理、更换、退货；给购买产品的消费者造成损失的，销售者应当赔偿损失："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 40 "1.1"
       "（一）不具备产品应当具备的使用性能而事先未作说明的；", .relatedProvision, "仅此项要求事先未说明。"⟩,
       ⟨.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 40 "1.2"
       "（二）不符合在产品或者其包装上注明采用的产品标准的；", .relatedProvision, "以注明采用的标准为准。"⟩,
       ⟨.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 40 "1.3"
       "（三）不符合以产品说明、实物样品等方式表明的质量状况的。", .relatedProvision, "包括其他表明方式。"⟩]
     conclusion := "任一情形触发售后责任。"
     scopeNote := "限售出产品，不按三项累计计算赔偿。" },
   [.undisclosed, .standard, .representation]⟩

@[legal_model] def groundsMapping : LegalModel.EnumerationMapping grounds where
  entries := [
    ("不具备产品应当具备的使用性能而事先未作说明的", [.undisclosed]),
    ("不符合在产品或者其包装上注明采用的产品标准的", [.standard]),
    ("不符合以产品说明、实物样品等方式表明的质量状况的", [.representation])]

/-- 第一项为修理、更换、退货责任的共同触发条件，第二项为赔偿损失条件。
每次查销售者已售出的同一产品，不推定三种补救应同时履行。 -/
@[legal_model] def warranty : LegalModel (Shortfall → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := grounds.reading.source
     methods := [.literal]
     supporting := grounds.reading.supporting
     conclusion := "事先说明仅排除性能一项。赔偿另须给购买该产品的消费者造成损失。"
     scopeNote := "不确定具体补救方式及金额，不据本款推定缺陷侵权。"
     externalFacts := ["三类不足、已事先说明该性能瑕疵、购买消费者的因果损失。"] },
   fun x prior loss =>
     let duty := (all (grounds.expected.map fun
       | .undisclosed => x.lacksPerformance.not.or prior
       | .standard => x.markedStandardMismatch.not
       | .representation => x.representedQualityMismatch.not)).not
     (duty, duty.and loss)⟩

theorem warranty_iff (x : Shortfall) (prior loss : FactStatus) :
    (warranty.expected x prior loss).2 = .established ↔
      ((x.lacksPerformance = .established ∧ prior = .negated) ∨
        x.markedStandardMismatch = .established ∨ x.representedQualityMismatch = .established) ∧
      loss = .established := by
  cases x with
  | mk a b c =>
    simp only [warranty, and_eq_established_iff]
    cases a <;> cases b <;> cases c <;> cases prior <;> simp [grounds, all, FactStatus.and, FactStatus.or, FactStatus.not]

/-- 若事后说明经外部认定满足第26条第2款第2项，也不能倒推出已事先说明。 -/
theorem later_explanation (loss : FactStatus) :
    let x : Shortfall := ⟨.established, .negated, .negated⟩
    quality.expected x .negated .negated .established = .established ∧
    warranty.expected x .negated loss = (.established, loss) ∧
    warranty.expected x .established loss = (.negated, .negated) := by
  cases loss <;> decide

/-- 对每一项已履行的售后给付分别核查。先输出法定条件，再核当事人之间有无不同约定。 -/
@[legal_model] def reimbursement :
    LegalModel (Shortfall → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_013", "2018-12-29"⟩ 40 "2"
       "销售者依照前款规定负责修理、更换、退货、赔偿损失后，属于生产者的责任或者属于向销售者提供产品的其他销售者（以下简称供货者）的责任的，销售者有权向生产者、供货者追偿。"
     methods := [.literal, .systematic]
     supporting := [⟨grounds.reading.source, .relatedProvision, "先查第一款责任。"⟩,
       ⟨.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 40 "4"
       "生产者之间，销售者之间，生产者与销售者之间订立的买卖合同、承揽合同有不同约定的，合同当事人按照合同约定执行。", .relatedProvision, "另约只在相应合同当事人间核查。"⟩]
     conclusion := "销售者先履行第一款义务，后向负有相应责任的生产者或供货者追偿。另约适用时转查合同。"
     scopeNote := "逐一针对生产者或向该销售者供货的其他销售者。另约不改变本模型中的对外给付条件。"
     externalFacts := ["产品不足、事先说明、已依第一款履行相应给付、该对象责任、适用的买卖或承揽合同有不同约定。"] },
   fun x prior performed responsible different =>
     let base := ((warranty.expected x prior .undetermined).1.and performed).and responsible
     (base, if different = .negated then base else .undetermined)⟩

theorem recourse_order (x : Shortfall) (p r c : FactStatus) :
    (reimbursement.expected x p .negated r c).1 = .negated ∧
    ((reimbursement.expected x p .established r c).2 = .established ↔
      c = .negated ∧ (warranty.expected x p .undetermined).1 = .established ∧ r = .established) := by
  simp only [reimbursement]
  cases (warranty.expected x p .undetermined).1 <;> cases r <;> cases c <;> decide

/-! ## 缺陷损害及举证 -/

@[legal_model, legal_non_action] inductive Defence where
  | notReleased | later | undetectable
  deriving DecidableEq

@[legal_model] def defences : LegalModel (List Defence) :=
  ⟨{ source := .inEdition ⟨"cn_05_013", "2018-12-29"⟩ 41 "2"
       "生产者能够证明有下列情形之一的，不承担赔偿责任："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 41 "2.1"
       "（一）未将产品投入流通的；", .relatedProvision, "未投入流通。"⟩,
       ⟨.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 41 "2.2"
       "（二）产品投入流通时，引起损害的缺陷尚不存在的；", .relatedProvision, "致害缺陷在投入流通后出现。"⟩,
       ⟨.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 41 "2.3"
       "（三）将产品投入流通时的科学技术水平尚不能发现缺陷的存在的。", .relatedProvision, "以投入流通时的科技水平为准。"⟩]
     conclusion := "生产者证明任一项即满足免责列举。"
     scopeNote := "评价证明结果，不以主张代替证明。" },
   [.notReleased, .later, .undetectable]⟩

@[legal_model] def defencesMapping : LegalModel.EnumerationMapping defences where
  entries := [
    ("未将产品投入流通的", [.notReleased]),
    ("产品投入流通时，引起损害的缺陷尚不存在的", [.later]),
    ("将产品投入流通时的科学技术水平尚不能发现缺陷的存在的", [.undetectable])]

/-- 先核人身或其他财产是否因缺陷受损，产品自身损失不计入。 -/
@[legal_model] def damage : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_013", "2018-12-29"⟩ 41 "1"
       "因产品存在缺陷造成人身、缺陷产品以外的其他财产（以下简称他人财产）损害的，生产者应当承担赔偿责任。"
     methods := [.literal]
     conclusion := "人身、产品之外财产任一因缺陷受损即可。"
     scopeNote := "每项均已包含因果要求，未判具体责任主体。"
     externalFacts := ["缺陷所致人身损害、缺陷所致其他财产损害。"] },
   fun injury other => injury.or other⟩

/-- 三项均指同一生产者的举证结果。后两项若证成，均指向实际投入流通的时点。
第三项指当时存在而无法发现，不能与第二项就同一致害缺陷同时证成。 -/
@[legal_model] structure Proofs where
  notReleased : FactStatus
  later : FactStatus
  undetectable : FactStatus

@[legal_model] def producer :
    LegalModel (FactStatus → FactStatus → FactStatus → Proofs → FactStatus) :=
  ⟨{ source := damage.reading.source
     methods := [.literal, .systematic]
     supporting := ⟨defences.reading.source, .relatedProvision, "生产者负担免责证明。"⟩ ::
       defences.reading.supporting
     conclusion := "法定损害成立且生产者三项均未能证明时负赔偿责任。"
     scopeNote := "无主体资格、未核资格或投入流通或当时缺陷存在与否的证明相互冲突时留待复核。"
     externalFacts := ["生产者身份、两类因果损害、三项举证结果。未能证明须经核定。"] },
   fun actor injury other p =>
     if actor ≠ .established ∨
        (p.notReleased = .established ∧ (p.later.or p.undetectable) = .established) ∨
        (p.later = .established ∧ p.undetectable = .established) then .undetermined
     else (damage.expected injury other).and (all (defences.expected.map fun
       | .notReleased => p.notReleased.not
       | .later => p.later.not
       | .undetectable => p.undetectable.not))⟩

theorem producer_iff (a i o : FactStatus) (p : Proofs) :
    producer.expected a i o p = .established ↔
      a = .established ∧ (i = .established ∨ o = .established) ∧
      p.notReleased = .negated ∧ p.later = .negated ∧ p.undetectable = .negated := by
  simp only [producer, damage, defences, List.map, all]
  split
  · rename_i h
    simp only [either_yes] at h
    grind
  · simp only [and_eq_established_iff, either_yes, negative_yes]
    grind

theorem conflicting_proofs (i o u : FactStatus) :
    producer.expected .established i o ⟨.established, .established, u⟩ = .undetermined ∧
    producer.expected .established i o ⟨u, .established, .established⟩ = .undetermined := by
  simp [producer, FactStatus.or]

theorem science_proof (i : FactStatus) :
    let check := fun u => producer.expected .established i .established ⟨.negated, .negated, u⟩
    check .established = .negated ∧ check .undetermined = .undetermined ∧
    check .negated = .established := by cases i <;> decide

/-! ## 对外求偿和赔偿后的内部关系 -/

@[legal_model] def respondents : LegalModel (List Party) :=
  ⟨{ source := .inEdition ⟨"cn_05_013", "2018-12-29"⟩ 43 "1"
       "因产品存在缺陷造成人身、他人财产损害的，受害人可以向产品的生产者要求赔偿，也可以向产品的销售者要求赔偿。"
     methods := [.literal]
     conclusion := "受害人可选择生产者或销售者。"
     scopeNote := "请求对象不决定最终责任，不允许由此推断可以重复获赔。" },
   [.producer, .seller]⟩

@[legal_model] def respondentsMapping : LegalModel.EnumerationMapping respondents where
  entries := [("产品的生产者", [.producer]), ("产品的销售者", [.seller])]

/-- 以受害人选择的对象为付款一方，核其赔偿后能否向对方追偿。
责任输入逐份核定该份是否全归某一方。两方均被认定独负同一份责任时不判追偿。 -/
@[legal_model] def routes :
    LegalModel (FactStatus → FactStatus → Party → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_013", "2018-12-29"⟩ 43 "1"
       "因产品存在缺陷造成人身、他人财产损害的，受害人可以向产品的生产者要求赔偿，也可以向产品的销售者要求赔偿。属于产品的生产者的责任，产品的销售者赔偿的，产品的销售者有权向产品的生产者追偿。属于产品的销售者的责任，产品的生产者赔偿的，产品的生产者有权向产品的销售者追偿。"
     methods := [.literal, .systematic]
     supporting := [⟨damage.reading.source, .relatedProvision, "他人财产排除产品本身。"⟩]
     conclusion := "对外可请求任一方。内部追偿须该方已赔且属于另一方责任。"
     scopeNote := "限受害人及已核身份的双方。共同分担须按对应部分分别查明，不在此划分比例。"
     externalFacts := ["缺陷所致人身和其他财产损害、请求对象、实际赔偿、生产者责任、销售者责任。"] },
   fun injury other target paid byProducer bySeller =>
     let claim := (damage.expected injury other).and (ofBool (decide (target ∈ respondents.expected)))
     let opposite := match target with
       | .producer => bySeller
       | .seller => byProducer
     (claim, if byProducer = .established ∧ bySeller = .established then .undetermined
             else (claim.and paid).and opposite)⟩

theorem choice_and_recovery (i o paid p s : FactStatus)
    (consistent : ¬ (p = .established ∧ s = .established)) :
    let against := fun t => routes.expected i o t paid p s
    (against .producer).1 = (against .seller).1 ∧
    ((against .producer).2 = .established ↔
      ((i = .established ∨ o = .established) ∧ paid = .established) ∧ s = .established) ∧
    ((against .seller).2 = .established ↔
      ((i = .established ∨ o = .established) ∧ paid = .established) ∧ p = .established) := by
  simp [routes, consistent, respondents, damage, ofBool, and_eq_established_iff, either_yes]

theorem unpaid_or_unallocated (target : Party) (i : FactStatus) :
    routes.expected i .established target .negated .undetermined .undetermined = (.established, .negated) ∧
    routes.expected i .established target .established .undetermined .undetermined =
      (.established, .undetermined) := by
  cases target <;> cases i <;> exact ⟨rfl, rfl⟩

theorem conflicting_allocation (t : Party) (i o paid : FactStatus) :
    (routes.expected i o t paid .established .established).2 = .undetermined := by
  simp [routes]

/-! ## 第45条 两个起点和两种不同效果 -/

/-- 输入分别为自各自起算点已届满的法定整年数。以期间末日结束才算届满。
特别规则适用性未决时，只在两路结果一致时报告共同结果。 -/
@[legal_model] def limitation :
    LegalModel (FactStatus → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_013", "2018-12-29"⟩ 45 "1"
       "因产品存在缺陷造成损害要求赔偿的诉讼时效期间为二年，自当事人知道或者应当知道其权益受到损害时起计算。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2020-05-28"⟩ 188 "1"
          "向人民法院请求保护民事权利的诉讼时效期间为三年。法律另有规定的，依照其规定。",
        .companionNorm, "一般期间保留法律特别规定。"⟩,
       ⟨.inEdition ⟨"cn_03_001", "2020-05-28"⟩ 188 "2"
          "诉讼时效期间自权利人知道或者应当知道权利受到损害以及义务人之日起计算。法律另有规定的，依照其规定。",
        .companionNorm, "一般起算还须核义务人知悉事实。"⟩]
     conclusion := "适用第45条时从知道或应知权益受损起算二年。适用一般规则时从知道或应知损害及义务人起算三年。"
     scopeNote := "只问相应期间是否届满，不判抗辩成败、一般最长保护期或请求权消灭。"
     externalFacts := ["本请求是否适用第45条特别规则、两种起点各自依法计满的年数，含中止、中断等影响。"] },
   fun special harm both =>
     let short : FactStatus := match harm with
       | none => .undetermined
       | some n => ofBool (decide (2 ≤ n))
     let ordinary : FactStatus := match both with
       | none => .undetermined
       | some n => ofBool (decide (3 ≤ n))
     match special with
     | .established => short
     | .negated => ordinary
     | .undetermined => if short = ordinary then short else .undetermined⟩

theorem years_boundary (other : Option Nat) :
    let special := fun n => limitation.expected .established n other
    let general := limitation.expected .negated other
    special (some 1) = .negated ∧ special (some 2) = .established ∧
    special (some 3) = .established ∧ special none = .undetermined ∧
    general (some 2) = .negated ∧ general (some 3) = .established ∧
    general (some 4) = .established ∧ general none = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 固定同一观察时点，损害知悉已满二年，一般起点尚不足三年。 -/
theorem competing_periods (n m : Nat) (h : 2 ≤ n) (k : m < 3) :
    let test := fun a => limitation.expected a (some n) (some m)
    test .established = .established ∧ test .negated = .negated ∧ test .undetermined = .undetermined := by
  simp [limitation, h, Nat.not_le.mpr k, ofBool]

/-- 明示安全使用期按观察日相对末日的有符号日差核，零为末日。
外层未定表示证据不足，内层空值表示已核实没有明示期限。 -/
@[legal_model] def extinction : LegalModel (Option Nat → Option (Option Int) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_013", "2018-12-29"⟩ 45 "2"
       "因产品存在缺陷造成损害要求赔偿的请求权，在造成损害的缺陷产品交付最初消费者满十年丧失；但是，尚未超过明示的安全使用期的除外。"
     methods := [.literal]
     conclusion := "从交付最初消费者满十年起核请求权丧失，仍在明示安全使用期内含末日的除外。"
     scopeNote := "只问本款丧失条件，不以交付经销商或发现损害代替交付最初消费者。"
     externalFacts := ["自交付最初消费者依法计满的年数、是否明示及与安全使用期末日的日差。"] },
   fun years safety =>
     let ten : FactStatus := match years with
       | none => .undetermined
       | some n => ofBool (decide (10 ≤ n))
     ten.and (match safety with
       | none => .undetermined
       | some none => .established
       | some (some offset) => ofBool (decide (0 < offset)))⟩

theorem extinction_iff (n : Nat) (d : Int) :
    extinction.expected (some n) (some (some d)) = .established ↔ 10 ≤ n ∧ 0 < d := by
  by_cases h : 10 ≤ n <;> by_cases k : 0 < d <;>
    simp [extinction, and_eq_established_iff, ofBool, h, k]

theorem ten_year_boundary (s : Option (Option Int)) (n : Nat) (h : 10 ≤ n) :
    extinction.expected (some 9) s = .negated ∧
    extinction.expected (some 10) (some none) = .established ∧
    extinction.expected (some 11) (some none) = .established ∧
    extinction.expected (some n) (some (some (-1))) = .negated ∧
    extinction.expected (some n) (some (some 0)) = .negated ∧
    extinction.expected (some n) (some (some 1)) = .established ∧
    extinction.expected (some n) none = .undetermined := by
  simp [extinction, h, ofBool, FactStatus.and]

theorem unknown_delivery (s : Option (Option Int)) :
    extinction.expected none s ≠ .established := by
  simp [extinction, and_eq_established_iff]

-- 法源定位回归，单独检出只改条号而不改计算的错误。
example : [applicants.reading.source, destinations.reading.source, recheck.reading.source,
    requirements.reading.source, inspectionItems.reading.source, intake.reading.source,
    grounds.reading.source, reimbursement.reading.source, defences.reading.source,
    damage.reading.source, respondents.reading.source, routes.reading.source,
    limitation.reading.source, extinction.reading.source].map (·.provision.article) =
    [15, 15, 15, 26, 33, 33, 40, 40, 41, 41, 43, 43, 45, 45] := by rfl

example : (limitation.reading.supporting.map (·.source.provision.article)) = [188, 188] := by rfl

example : limitation.expected .undetermined (some 4) (some 3) = .established := by decide
example : producer.expected .negated .established .negated
    ⟨.negated, .negated, .negated⟩ = .undetermined := by decide

example : (requirements.reading.supporting ++ grounds.reading.supporting ++
    reimbursement.reading.supporting ++ defences.reading.supporting).map
      (fun e => (e.source.provision.article, e.source.provision.paragraph)) =
    [(26, "2.1"), (26, "2.2"), (26, "2.3"), (40, "1.1"), (40, "1.2"), (40, "1.3"),
     (40, "1"), (40, "4"), (41, "2.1"), (41, "2.2"), (41, "2.3")] := by rfl

example : producer.expected .established .established .negated
    ⟨.negated, .established, .negated⟩ = .negated := by decide
example : producer.expected .established .established .negated
    ⟨.established, .negated, .negated⟩ = .negated := by decide

/-! ## 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive RemediesClause where
  | art15p1SystemPurpose
  | art15p1CheckTargets
  | art15p1RandomSample
  | art15p1StateCouncilPlan
  | art15p1LocalCheck
  | art15p1OtherLawExemption
  | art15p2NoLocalRepeat
  | art15p2NoLowerRepeat
  | art15p3MayInspect
  | art15p3SampleNoFee
  | art15p3FeeBudget
  | art15p4ApplyRecheck
  | art15p4RecheckConclusion
  | art26p1ProducerDuty
  | art26p2RequirementsIntro
  | art26p2Item1
  | art26p2Item2
  | art26p2Item3
  | art33p1IntakeDuty
  | art40p1SellerWarrantyIntro
  | art40p1Item1
  | art40p1Item2
  | art40p1Item3
  | art40p2SellerRecourse
  | art40p3AdminOrder
  | art40p4ContractOverride
  | art41p1DefectLiability
  | art41p2DefenceIntro
  | art41p2Item1
  | art41p2Item2
  | art41p2Item3
  | art43p1VictimChoice
  | art43p1SellerRecourse
  | art43p1ProducerRecourse
  | art45p1TwoYearLimitation
  | art45p2TenYearExtinction
  deriving DecidableEq, Repr

@[legal_model] def art15p1S1Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "1"
    "国家对产品质量实行以抽查为主要方式的监督检查制度").literalModel
    "国家对产品质量实行以抽查为主要方式的监督检查制度。"
    "仅核对第 15 条第 1 款第 1 分句。"
    [.art15p1SystemPurpose]
@[legal_model] def art15p1S1Map : LegalModel.EnumerationMapping art15p1S1Model :=
  art15p1S1Model.mapSingleExplicit "国家对产品质量实行以抽查为主要方式的监督检查制度" [.art15p1SystemPurpose]
@[norm_projection] def art15p1S1Projection : LegalModel.EnumerationProjection art15p1S1Model :=
  art15p1S1Map.statement .purpose "国家"
    (decode := art15p1S1Map.decodeExact
      "对产品质量实行以抽查为主要方式的监督检查制度"
      "国家对产品质量实行以抽查为主要方式的监督检查制度")

@[legal_model] def art15p1S2Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "1"
    "对可能危及人体健康和人身、财产安全的产品，影响国计民生的重要工业产品以及消费者、有关组织反映有质量问题的产品进行抽查。").literalModel
    "对三类重点产品进行抽查。"
    "仅核对第 15 条第 1 款第 2 分句。"
    [.art15p1CheckTargets]
@[legal_model] def art15p1S2Map : LegalModel.EnumerationMapping art15p1S2Model :=
  art15p1S2Model.mapSingleExplicit "对可能危及人体健康和人身、财产安全的产品，影响国计民生的重要工业产品以及消费者、有关组织反映有质量问题的产品进行抽查" [.art15p1CheckTargets]
@[norm_projection] def art15p1S2Projection : LegalModel.EnumerationProjection art15p1S2Model :=
  art15p1S2Map.statement .duty "市场监督管理部门"
    (decode := art15p1S2Map.decodeExact
      "对可能危及人体健康和人身、财产安全的产品，影响国计民生的重要工业产品以及消费者、有关组织反映有质量问题的产品进行抽查"
      "对可能危及人体健康和人身、财产安全的产品，影响国计民生的重要工业产品以及消费者、有关组织反映有质量问题的产品进行抽查")

@[legal_model] def art15p1S3Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "1"
    "抽查的样品应当在市场上或者企业成品仓库内的待销产品中随机抽取。").literalModel
    "抽查样品应当在市场上或企业成品仓库待销产品中随机抽取。"
    "仅核对第 15 条第 1 款第 2 句。"
    [.art15p1RandomSample]
@[legal_model] def art15p1S3Map : LegalModel.EnumerationMapping art15p1S3Model :=
  art15p1S3Model.mapSingleExplicit "抽查的样品应当在市场上或者企业成品仓库内的待销产品中随机抽取" [.art15p1RandomSample]
@[norm_projection] def art15p1S3Projection : LegalModel.EnumerationProjection art15p1S3Model :=
  art15p1S3Map.statement .procedure "市场监督管理部门"
    (decode := art15p1S3Map.decodeExact
      "在市场上或者企业成品仓库内的待销产品中随机抽取样品"
      "抽查的样品应当在市场上或者企业成品仓库内的待销产品中随机抽取")

@[legal_model] def art15p1S4Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "1"
    "监督抽查工作由国务院市场监督管理部门规划和组织。").literalModel
    "监督抽查工作由国务院市场监督管理部门规划和组织。"
    "仅核对第 15 条第 1 款第 3 句。"
    [.art15p1StateCouncilPlan]
@[legal_model] def art15p1S4Map : LegalModel.EnumerationMapping art15p1S4Model :=
  art15p1S4Model.mapSingleExplicit "监督抽查工作由国务院市场监督管理部门规划和组织" [.art15p1StateCouncilPlan]
@[norm_projection] def art15p1S4Projection : LegalModel.EnumerationProjection art15p1S4Model :=
  art15p1S4Map.statement .authority "国务院市场监督管理部门"
    (decode := art15p1S4Map.decodeExact
      "规划和组织监督抽查工作"
      "监督抽查工作由国务院市场监督管理部门规划和组织")

@[legal_model] def art15p1S5Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "1"
    "县级以上地方市场监督管理部门在本行政区域内也可以组织监督抽查。").literalModel
    "县级以上地方市场监督管理部门在本行政区域内也可以组织监督抽查。"
    "仅核对第 15 条第 1 款第 4 句。"
    [.art15p1LocalCheck]
@[legal_model] def art15p1S5Map : LegalModel.EnumerationMapping art15p1S5Model :=
  art15p1S5Model.mapSingleExplicit "县级以上地方市场监督管理部门在本行政区域内也可以组织监督抽查" [.art15p1LocalCheck]
@[norm_projection] def art15p1S5Projection : LegalModel.EnumerationProjection art15p1S5Model :=
  art15p1S5Map.statement .authority "县级以上地方市场监督管理部门"
    (decode := art15p1S5Map.decodeExact
      "在本行政区域内组织监督抽查"
      "县级以上地方市场监督管理部门在本行政区域内也可以组织监督抽查")
    (territorialScope := some "本行政区域")

@[legal_model] def art15p1S6Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "1"
    "法律对产品质量的监督检查另有规定的，依照有关法律的规定执行。").literalModel
    "法律对产品质量监督检查另有规定的，依照有关法律的规定执行。"
    "仅核对第 15 条第 1 款第 5 句。"
    [.art15p1OtherLawExemption]
@[legal_model] def art15p1S6Map : LegalModel.EnumerationMapping art15p1S6Model :=
  art15p1S6Model.mapSingleExplicit "法律对产品质量的监督检查另有规定的，依照有关法律的规定执行" [.art15p1OtherLawExemption]
@[norm_projection] def art15p1S6Projection : LegalModel.EnumerationProjection art15p1S6Model :=
  art15p1S6Map.statement .exemption "市场监督管理部门"
    (decode := art15p1S6Map.decodeExact
      "法律对产品质量的监督检查另有规定的，依照有关法律的规定执行"
      "法律对产品质量的监督检查另有规定的，依照有关法律的规定执行")
    (prerequisites := ["法律对产品质量的监督检查另有规定"])

@[legal_model] def art15p2S1Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "2"
    "国家监督抽查的产品，地方不得另行重复抽查").literalModel
    "国家监督抽查的产品，地方不得另行重复抽查。"
    "仅核对第 15 条第 2 款前段。"
    [.art15p2NoLocalRepeat]
@[legal_model] def art15p2S1Map : LegalModel.EnumerationMapping art15p2S1Model :=
  art15p2S1Model.mapSingleExplicit "国家监督抽查的产品，地方不得另行重复抽查" [.art15p2NoLocalRepeat]
@[norm_projection] def art15p2S1Projection : LegalModel.EnumerationProjection art15p2S1Model :=
  art15p2S1Map.statement .prohibition "地方市场监督管理部门"
    (decode := art15p2S1Map.decodeExact
      "不得另行重复抽查国家监督抽查的产品"
      "国家监督抽查的产品，地方不得另行重复抽查")
    (prerequisites := ["产品已由国家监督抽查"])

@[legal_model] def art15p2S2Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "2"
    "上级监督抽查的产品，下级不得另行重复抽查。").literalModel
    "上级监督抽查的产品，下级不得另行重复抽查。"
    "仅核对第 15 条第 2 款后段。"
    [.art15p2NoLowerRepeat]
@[legal_model] def art15p2S2Map : LegalModel.EnumerationMapping art15p2S2Model :=
  art15p2S2Model.mapSingleExplicit "上级监督抽查的产品，下级不得另行重复抽查" [.art15p2NoLowerRepeat]
@[norm_projection] def art15p2S2Projection : LegalModel.EnumerationProjection art15p2S2Model :=
  art15p2S2Map.statement .prohibition "下级市场监督管理部门"
    (decode := art15p2S2Map.decodeExact
      "不得另行重复抽查上级监督抽查的产品"
      "上级监督抽查的产品，下级不得另行重复抽查")
    (prerequisites := ["产品已由上级监督抽查"])

@[legal_model] def art15p3S1Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "3"
    "根据监督抽查的需要，可以对产品进行检验。").literalModel
    "根据监督抽查的需要，可以对产品进行检验。"
    "仅核对第 15 条第 3 款第 1 句。"
    [.art15p3MayInspect]
@[legal_model] def art15p3S1Map : LegalModel.EnumerationMapping art15p3S1Model :=
  art15p3S1Model.mapSingleExplicit "根据监督抽查的需要，可以对产品进行检验" [.art15p3MayInspect]
@[norm_projection] def art15p3S1Projection : LegalModel.EnumerationProjection art15p3S1Model :=
  art15p3S1Map.statement .permission "市场监督管理部门"
    (decode := art15p3S1Map.decodeExact
      "对产品进行检验"
      "根据监督抽查的需要，可以对产品进行检验")
    (prerequisites := ["根据监督抽查的需要"])

@[legal_model] def art15p3S2Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "3"
    "检验抽取样品的数量不得超过检验的合理需要，并不得向被检查人收取检验费用。").literalModel
    "检验抽取样品数量不得超过合理需要，并不得向被检查人收取检验费用。"
    "仅核对第 15 条第 3 款第 2 句。"
    [.art15p3SampleNoFee]
@[legal_model] def art15p3S2Map : LegalModel.EnumerationMapping art15p3S2Model :=
  art15p3S2Model.mapSingleExplicit "检验抽取样品的数量不得超过检验的合理需要，并不得向被检查人收取检验费用" [.art15p3SampleNoFee]
@[norm_projection] def art15p3S2Projection : LegalModel.EnumerationProjection art15p3S2Model :=
  art15p3S2Map.statement .prohibition "市场监督管理部门"
    (decode := art15p3S2Map.decodeExact
      "检验抽取样品的数量不得超过检验的合理需要，并不得向被检查人收取检验费用"
      "检验抽取样品的数量不得超过检验的合理需要，并不得向被检查人收取检验费用")

@[legal_model] def art15p3S3Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "3"
    "监督抽查所需检验费用按照国务院规定列支。").literalModel
    "监督抽查所需检验费用按照国务院规定列支。"
    "仅核对第 15 条第 3 款第 3 句。"
    [.art15p3FeeBudget]
@[legal_model] def art15p3S3Map : LegalModel.EnumerationMapping art15p3S3Model :=
  art15p3S3Model.mapSingleExplicit "监督抽查所需检验费用按照国务院规定列支" [.art15p3FeeBudget]
@[norm_projection] def art15p3S3Projection : LegalModel.EnumerationProjection art15p3S3Model :=
  art15p3S3Map.statement .procedure "市场监督管理部门"
    (decode := art15p3S3Map.decodeExact
      "监督抽查所需检验费用按照国务院规定列支"
      "监督抽查所需检验费用按照国务院规定列支")

@[legal_model] def art15p4S1Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "4"
    "生产者、销售者对抽查检验的结果有异议的，可以自收到检验结果之日起十五日内向实施监督抽查的市场监督管理部门或者其上级市场监督管理部门申请复检").literalModel
    "生产者、销售者对抽查检验结果有异议的，可在十五日内申请复检。"
    "仅核对第 15 条第 4 款前段。"
    [.art15p4ApplyRecheck]
@[legal_model] def art15p4S1Map : LegalModel.EnumerationMapping art15p4S1Model :=
  art15p4S1Model.mapSingleExplicit "生产者、销售者对抽查检验的结果有异议的，可以自收到检验结果之日起十五日内向实施监督抽查的市场监督管理部门或者其上级市场监督管理部门申请复检"
  [.art15p4ApplyRecheck]
@[norm_projection] def art15p4S1Projection : LegalModel.EnumerationProjection art15p4S1Model :=
  art15p4S1Map.statement .right "生产者、销售者"
    (decode := art15p4S1Map.decodeExact
      "向实施监督抽查的市场监督管理部门或者其上级市场监督管理部门申请复检"
      "生产者、销售者对抽查检验的结果有异议的，可以自收到检验结果之日起十五日内向实施监督抽查的市场监督管理部门或者其上级市场监督管理部门申请复检")
    (prerequisites := ["对抽查检验的结果有异议"])
    (proceduralTiming := some "自收到检验结果之日起十五日内")
    (quantityConstraint := some "十五日")

@[legal_model] def art15p4S2Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 15 "4"
    "由受理复检的市场监督管理部门作出复检结论。").literalModel
    "由受理复检的市场监督管理部门作出复检结论。"
    "仅核对第 15 条第 4 款后段。"
    [.art15p4RecheckConclusion]
@[legal_model] def art15p4S2Map : LegalModel.EnumerationMapping art15p4S2Model :=
  art15p4S2Model.mapSingleExplicit "由受理复检的市场监督管理部门作出复检结论" [.art15p4RecheckConclusion]
@[norm_projection] def art15p4S2Projection : LegalModel.EnumerationProjection art15p4S2Model :=
  art15p4S2Map.statement .procedure "受理复检的市场监督管理部门"
    (decode := art15p4S2Map.decodeExact
      "作出复检结论"
      "由受理复检的市场监督管理部门作出复检结论")

@[legal_model] def art26p1Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 26 "1"
    "生产者应当对其生产的产品质量负责。").literalModel
    "生产者应当对其生产的产品质量负责。"
    "仅核对第 26 条第 1 款。"
    [.art26p1ProducerDuty]
@[legal_model] def art26p1Map : LegalModel.EnumerationMapping art26p1Model :=
  art26p1Model.mapSingleExplicit "生产者应当对其生产的产品质量负责" [.art26p1ProducerDuty]
@[norm_projection] def art26p1Projection : LegalModel.EnumerationProjection art26p1Model :=
  art26p1Map.statement .duty "生产者"
    (decode := art26p1Map.decodeExact
      "对其生产的产品质量负责"
      "生产者应当对其生产的产品质量负责")

@[legal_model] def art26p2IntroModel : LegalModel (List RemediesClause) :=
  requirements.reading.source.literalModel
    "产品质量应当符合法定三项要求。"
    "仅核对第 26 条第 2 款统领句。"
    [.art26p2RequirementsIntro]
@[legal_model] def art26p2IntroMap : LegalModel.EnumerationMapping art26p2IntroModel :=
  art26p2IntroModel.mapSingleExplicit "产品质量应当符合下列要求：" [.art26p2RequirementsIntro]
@[norm_projection] def art26p2IntroProjection : LegalModel.EnumerationProjection art26p2IntroModel :=
  art26p2IntroMap.statement .duty "生产者"
    (decode := art26p2IntroMap.decodeExact
      "产品质量应当符合下列要求：（一）不存在危及人身、财产安全的不合理的危险，有保障人体健康和人身、财产安全的国家标准、行业标准的，应当符合该标准；（二）具备产品应当具备的使用性能，但是，对产品存在使用性能的瑕疵作出说明的除外；（三）符合在产品或者其包装上注明采用的产品标准，符合以产品说明、实物样品等方式表明的质量状况。"
      "产品质量应当符合下列要求：")
    (exceptions := ["对产品存在使用性能的瑕疵作出说明的除外"])

@[legal_model] def art26p2ItemsModel : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 26 "2"
    "（一）不存在危及人身、财产安全的不合理的危险，有保障人体健康和人身、财产安全的国家标准、行业标准的，应当符合该标准；\n（二）具备产品应当具备的使用性能，但是，对产品存在使用性能的瑕疵作出说明的除外；\n（三）符合在产品或者其包装上注明采用的产品标准，符合以产品说明、实物样品等方式表明的质量状况。").literalModel
    "第 26 条第 2 款三项产品质量要求全项原文。"
    "补齐三项子目项号原文。"
    [.art26p2Item1, .art26p2Item2, .art26p2Item3]
@[legal_model] def art26p2ItemsMap : LegalModel.EnumerationMapping art26p2ItemsModel :=
  art26p2ItemsModel.mapAtoms [
    ("（一）不存在危及人身、财产安全的不合理的危险，有保障人体健康和人身、财产安全的国家标准、行业标准的，应当符合该标准；", .art26p2Item1),
    ("（二）具备产品应当具备的使用性能，但是，对产品存在使用性能的瑕疵作出说明的除外；", .art26p2Item2),
    ("（三）符合在产品或者其包装上注明采用的产品标准，符合以产品说明、实物样品等方式表明的质量状况。", .art26p2Item3)]

@[legal_model] def art33p1Model : LegalModel (List RemediesClause) :=
  intake.reading.source.literalModel
    "销售者应当建立并执行进货检查验收制度，验明产品合格证明和其他标识。"
    "仅核对第 33 条第 1 款。"
    [.art33p1IntakeDuty]
@[legal_model] def art33p1Map : LegalModel.EnumerationMapping art33p1Model :=
  art33p1Model.mapSingleExplicit "销售者应当建立并执行进货检查验收制度，验明产品合格证明和其他标识" [.art33p1IntakeDuty]
@[norm_projection] def art33p1Projection : LegalModel.EnumerationProjection art33p1Model :=
  art33p1Map.statement .duty "销售者"
    (decode := art33p1Map.decodeExact
      "建立并执行进货检查验收制度，验明产品合格证明和其他标识"
      "销售者应当建立并执行进货检查验收制度，验明产品合格证明和其他标识")

@[legal_model] def art40p1IntroModel : LegalModel (List RemediesClause) :=
  grounds.reading.source.literalModel
    "售出产品有法定三种情形之一的，销售者应当负责修理、更换、退货并赔偿损失。"
    "仅核对第 40 条第 1 款统领句。"
    [.art40p1SellerWarrantyIntro]
@[legal_model] def art40p1IntroMap : LegalModel.EnumerationMapping art40p1IntroModel :=
  art40p1IntroModel.mapSingleExplicit "售出的产品有下列情形之一的，销售者应当负责修理、更换、退货；给购买产品的消费者造成损失的，销售者应当赔偿损失："
  [.art40p1SellerWarrantyIntro]
@[norm_projection] def art40p1IntroProjection : LegalModel.EnumerationProjection art40p1IntroModel :=
  art40p1IntroMap.statement .duty "销售者"
    (decode := art40p1IntroMap.decodeExact
      "负责修理、更换、退货；赔偿损失"
      "售出的产品有下列情形之一的，销售者应当负责修理、更换、退货；给购买产品的消费者造成损失的，销售者应当赔偿损失：")
    (prerequisites := [
      "售出的产品有：不具备产品应当具备的使用性能而事先未作说明的；不符合在产品或者其包装上注明采用的产品标准的；不符合以产品说明、实物样品等方式表明的质量状况的",
      "给购买产品的消费者造成损失"])

@[legal_model] def art40p1ItemsModel : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 40 "1"
    "（一）不具备产品应当具备的使用性能而事先未作说明的；\n（二）不符合在产品或者其包装上注明采用的产品标准的；\n（三）不符合以产品说明、实物样品等方式表明的质量状况的。").literalModel
    "第 40 条第 1 款三项销售者售后责任情形。"
    "补齐三项子目项号原文。"
    [.art40p1Item1, .art40p1Item2, .art40p1Item3]
@[legal_model] def art40p1ItemsMap : LegalModel.EnumerationMapping art40p1ItemsModel :=
  art40p1ItemsModel.mapAtoms [
    ("（一）不具备产品应当具备的使用性能而事先未作说明的；", .art40p1Item1),
    ("（二）不符合在产品或者其包装上注明采用的产品标准的；", .art40p1Item2),
    ("（三）不符合以产品说明、实物样品等方式表明的质量状况的。", .art40p1Item3)]

@[legal_model] def art40p2Model : LegalModel (List RemediesClause) :=
  reimbursement.reading.source.literalModel
    "销售者履行第一款责任后属于生产者或供货者责任的，有权向其追偿。"
    "仅核对第 40 条第 2 款。"
    [.art40p2SellerRecourse]
@[legal_model] def art40p2Map : LegalModel.EnumerationMapping art40p2Model :=
  art40p2Model.mapSingleExplicit "销售者依照前款规定负责修理、更换、退货、赔偿损失后，属于生产者的责任或者属于向销售者提供产品的其他销售者（以下简称供货者）的责任的，销售者有权向生产者、供货者追偿"
  [.art40p2SellerRecourse]
@[norm_projection] def art40p2Projection : LegalModel.EnumerationProjection art40p2Model :=
  art40p2Map.statement .right "销售者"
    (decode := art40p2Map.decodeExact
      "向生产者、供货者追偿"
      "销售者依照前款规定负责修理、更换、退货、赔偿损失后，属于生产者的责任或者属于向销售者提供产品的其他销售者（以下简称供货者）的责任的，销售者有权向生产者、供货者追偿")
    (prerequisites := [
      "销售者依照前款规定负责修理、更换、退货、赔偿损失后",
      "属于生产者的责任或者属于向销售者提供产品的其他销售者（供货者）的责任"])

@[legal_model] def art40p3Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 40 "3"
    "销售者未按照第一款规定给予修理、更换、退货或者赔偿损失的，由市场监督管理部门责令改正。").literalModel
    "销售者未按第一款履行售后责任的，由市场监督管理部门责令改正。"
    "仅核对第 40 条第 3 款。"
    [.art40p3AdminOrder]
@[legal_model] def art40p3Map : LegalModel.EnumerationMapping art40p3Model :=
  art40p3Model.mapSingleExplicit "销售者未按照第一款规定给予修理、更换、退货或者赔偿损失的，由市场监督管理部门责令改正" [.art40p3AdminOrder]
@[norm_projection] def art40p3Projection : LegalModel.EnumerationProjection art40p3Model :=
  art40p3Map.statement .authority "市场监督管理部门"
    (decode := art40p3Map.decodeExact
      "责令改正"
      "销售者未按照第一款规定给予修理、更换、退货或者赔偿损失的，由市场监督管理部门责令改正")
    (prerequisites := ["销售者未按照第一款规定给予修理、更换、退货或者赔偿损失"])

@[legal_model] def art40p4Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 40 "4"
    "生产者之间，销售者之间，生产者与销售者之间订立的买卖合同、承揽合同有不同约定的，合同当事人按照合同约定执行。").literalModel
    "生产者与销售者间买卖合同、承揽合同有不同约定的，按合同约定执行。"
    "仅核对第 40 条第 4 款。"
    [.art40p4ContractOverride]
@[legal_model] def art40p4Map : LegalModel.EnumerationMapping art40p4Model :=
  art40p4Model.mapSingleExplicit "生产者之间，销售者之间，生产者与销售者之间订立的买卖合同、承揽合同有不同约定的，合同当事人按照合同约定执行" [.art40p4ContractOverride]
@[norm_projection] def art40p4Projection : LegalModel.EnumerationProjection art40p4Model :=
  art40p4Map.statement .other "合同当事人"
    (decode := art40p4Map.decodeExact
      "按照合同约定执行"
      "生产者之间，销售者之间，生产者与销售者之间订立的买卖合同、承揽合同有不同约定的，合同当事人按照合同约定执行")
    (prerequisites := ["生产者之间，销售者之间，生产者与销售者之间订立的买卖合同、承揽合同有不同约定"])

@[legal_model] def art41p1Model : LegalModel (List RemediesClause) :=
  damage.reading.source.literalModel
    "因产品存在缺陷造成人身、他人财产损害的，生产者应当承担赔偿责任。"
    "仅核对第 41 条第 1 款。"
    [.art41p1DefectLiability]
@[legal_model] def art41p1Map : LegalModel.EnumerationMapping art41p1Model :=
  art41p1Model.mapSingleExplicit "因产品存在缺陷造成人身、缺陷产品以外的其他财产（以下简称他人财产）损害的，生产者应当承担赔偿责任" [.art41p1DefectLiability]
@[norm_projection] def art41p1Projection : LegalModel.EnumerationProjection art41p1Model :=
  art41p1Map.statement .duty "生产者"
    (decode := art41p1Map.decodeExact
      "承担赔偿责任"
      "因产品存在缺陷造成人身、缺陷产品以外的其他财产（以下简称他人财产）损害的，生产者应当承担赔偿责任")
    (prerequisites := ["因产品存在缺陷造成人身、缺陷产品以外的其他财产（他人财产）损害"])

@[legal_model] def art41p2IntroModel : LegalModel (List RemediesClause) :=
  defences.reading.source.literalModel
    "生产者能够证明有法定三种情形之一的，不承担赔偿责任。"
    "仅核对第 41 条第 2 款统领句。"
    [.art41p2DefenceIntro]
@[legal_model] def art41p2IntroMap : LegalModel.EnumerationMapping art41p2IntroModel :=
  art41p2IntroModel.mapSingleExplicit "生产者能够证明有下列情形之一的，不承担赔偿责任：" [.art41p2DefenceIntro]
@[norm_projection] def art41p2IntroProjection : LegalModel.EnumerationProjection art41p2IntroModel :=
  art41p2IntroMap.statement .exemption "生产者"
    (decode := art41p2IntroMap.decodeExact
      "不承担赔偿责任"
      "生产者能够证明有下列情形之一的，不承担赔偿责任：")
    (prerequisites := ["生产者能够证明有下列情形之一：未将产品投入流通的；产品投入流通时，引起损害的缺陷尚不存在的；将产品投入流通时的科学技术水平尚不能发现缺陷的存在的"])

@[legal_model] def art41p2ItemsModel : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 41 "2"
    "（一）未将产品投入流通的；\n（二）产品投入流通时，引起损害的缺陷尚不存在的；\n（三）将产品投入流通时的科学技术水平尚不能发现缺陷的存在的。").literalModel
    "第 41 条第 2 款三项生产者免责情形。"
    "补齐三项子目项号原文。"
    [.art41p2Item1, .art41p2Item2, .art41p2Item3]
@[legal_model] def art41p2ItemsMap : LegalModel.EnumerationMapping art41p2ItemsModel :=
  art41p2ItemsModel.mapAtoms [
    ("（一）未将产品投入流通的；", .art41p2Item1),
    ("（二）产品投入流通时，引起损害的缺陷尚不存在的；", .art41p2Item2),
    ("（三）将产品投入流通时的科学技术水平尚不能发现缺陷的存在的。", .art41p2Item3)]

@[legal_model] def art43p1S1Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 43 "1"
    "因产品存在缺陷造成人身、他人财产损害的，受害人可以向产品的生产者要求赔偿，也可以向产品的销售者要求赔偿。").literalModel
    "因产品缺陷致损的，受害人可向生产者或销售者要求赔偿。"
    "仅核对第 43 条第 1 款第 1 句。"
    [.art43p1VictimChoice]
@[legal_model] def art43p1S1Map : LegalModel.EnumerationMapping art43p1S1Model :=
  art43p1S1Model.mapSingleExplicit "因产品存在缺陷造成人身、他人财产损害的，受害人可以向产品的生产者要求赔偿，也可以向产品的销售者要求赔偿" [.art43p1VictimChoice]
@[norm_projection] def art43p1S1Projection : LegalModel.EnumerationProjection art43p1S1Model :=
  art43p1S1Map.statement .right "受害人"
    (decode := art43p1S1Map.decodeExact
      "向产品的生产者要求赔偿，也可以向产品的销售者要求赔偿"
      "因产品存在缺陷造成人身、他人财产损害的，受害人可以向产品的生产者要求赔偿，也可以向产品的销售者要求赔偿")
    (prerequisites := ["因产品存在缺陷造成人身、他人财产损害"])

@[legal_model] def art43p1S2Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 43 "1"
    "属于产品的生产者的责任，产品的销售者赔偿的，产品的销售者有权向产品的生产者追偿。").literalModel
    "属于生产者责任而由销售者赔偿的，销售者有权向生产者追偿。"
    "仅核对第 43 条第 1 款第 2 句。"
    [.art43p1SellerRecourse]
@[legal_model] def art43p1S2Map : LegalModel.EnumerationMapping art43p1S2Model :=
  art43p1S2Model.mapSingleExplicit "属于产品的生产者的责任，产品的销售者赔偿的，产品的销售者有权向产品的生产者追偿" [.art43p1SellerRecourse]
@[norm_projection] def art43p1S2Projection : LegalModel.EnumerationProjection art43p1S2Model :=
  art43p1S2Map.statement .right "产品的销售者"
    (decode := art43p1S2Map.decodeExact
      "向产品的生产者追偿"
      "属于产品的生产者的责任，产品的销售者赔偿的，产品的销售者有权向产品的生产者追偿")
    (prerequisites := ["属于产品的生产者的责任，产品的销售者赔偿"])

@[legal_model] def art43p1S3Model : LegalModel (List RemediesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_013", "2018-12-29"⟩ 43 "1"
    "属于产品的销售者的责任，产品的生产者赔偿的，产品的生产者有权向产品的销售者追偿。").literalModel
    "属于销售者责任而由生产者赔偿的，生产者有权向销售者追偿。"
    "仅核对第 43 条第 1 款第 3 句。"
    [.art43p1ProducerRecourse]
@[legal_model] def art43p1S3Map : LegalModel.EnumerationMapping art43p1S3Model :=
  art43p1S3Model.mapSingleExplicit "属于产品的销售者的责任，产品的生产者赔偿的，产品的生产者有权向产品的销售者追偿" [.art43p1ProducerRecourse]
@[norm_projection] def art43p1S3Projection : LegalModel.EnumerationProjection art43p1S3Model :=
  art43p1S3Map.statement .right "产品的生产者"
    (decode := art43p1S3Map.decodeExact
      "向产品的销售者追偿"
      "属于产品的销售者的责任，产品的生产者赔偿的，产品的生产者有权向产品的销售者追偿")
    (prerequisites := ["属于产品的销售者的责任，产品的生产者赔偿"])

@[legal_model] def art45p1Model : LegalModel (List RemediesClause) :=
  limitation.reading.source.literalModel
    "因产品存在缺陷造成损害要求赔偿的诉讼时效期间为二年，自知道或应当知道权益受损时起算。"
    "仅核对第 45 条第 1 款。"
    [.art45p1TwoYearLimitation]
@[legal_model] def art45p1Map : LegalModel.EnumerationMapping art45p1Model :=
  art45p1Model.mapSingleExplicit "因产品存在缺陷造成损害要求赔偿的诉讼时效期间为二年，自当事人知道或者应当知道其权益受到损害时起计算" [.art45p1TwoYearLimitation]
@[norm_projection] def art45p1Projection : LegalModel.EnumerationProjection art45p1Model :=
  art45p1Map.statement .procedure "当事人"
    (decode := art45p1Map.decodeExact
      "诉讼时效期间为二年，自当事人知道或者应当知道其权益受到损害时起计算"
      "因产品存在缺陷造成损害要求赔偿的诉讼时效期间为二年，自当事人知道或者应当知道其权益受到损害时起计算")
    (prerequisites := ["因产品存在缺陷造成损害要求赔偿"])
    (proceduralTiming := some "二年")

@[legal_model] def art45p2Model : LegalModel (List RemediesClause) :=
  extinction.reading.source.literalModel
    "因产品缺陷损害赔偿请求权自交付最初消费者满十年丧失，尚未超过明示安全使用期的除外。"
    "仅核对第 45 条第 2 款。"
    [.art45p2TenYearExtinction]
@[legal_model] def art45p2Map : LegalModel.EnumerationMapping art45p2Model :=
  art45p2Model.mapSingleExplicit "因产品存在缺陷造成损害要求赔偿的请求权，在造成损害的缺陷产品交付最初消费者满十年丧失；但是，尚未超过明示的安全使用期的除外"
  [.art45p2TenYearExtinction]
@[norm_projection] def art45p2Projection : LegalModel.EnumerationProjection art45p2Model :=
  art45p2Map.statement .procedure "受害人"
    (decode := art45p2Map.decodeExact
      "请求权在造成损害的缺陷产品交付最初消费者满十年丧失"
      "因产品存在缺陷造成损害要求赔偿的请求权，在造成损害的缺陷产品交付最初消费者满十年丧失；但是，尚未超过明示的安全使用期的除外")
    (prerequisites := ["因产品存在缺陷造成损害要求赔偿"])
    (exceptions := ["尚未超过明示的安全使用期"])
    (proceduralTiming := some "十年")

end CnLaw.Semantics.Economic.ProductQuality.Remedies
