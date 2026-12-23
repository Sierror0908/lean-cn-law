import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国特种设备安全法》锅炉检验、机构与人员准入、隐患通报、保密与投诉
2013-06-29 通过，2014-01-01 施行。第44、50至56条选款。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html

按同一业务、同一时点分别查主体与履行。首个参数是该项主体和业务是否适用，
未确认适用（含明确不属）不作评价。事实冲突按未定输入，单项通过不授予许可。
-/

namespace CnLaw.Semantics.Social.SpecialEquipment.InspectionDuties
open CnLaw CnLaw.Organization

@[legal_auxiliary "有限三值合取的否定条件"]
private theorem failsAnd (x y : FactStatus) :
    x.and y = .negated ↔ x = .negated ∨ y = .negated := by
  cases x <;> cases y <;> decide

/-! ## 第44条 两类检验分别核对 -/

@[legal_model] def boilerUse : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 44 "1"
        "锅炉使用单位应当按照安全技术规范的要求进行锅炉水（介）质处理，并接受特种设备检验机构的定期检验。"
     methods := [.literal]
     conclusion := "水（介）质处理合规和接受定期检验均为必要条件。"
     scopeNote := "限锅炉使用单位。"
     externalFacts := ["主体、处理是否符合安全技术规范、是否接受特种设备检验机构的定期检验。"] },
   fun user treated periodic =>
     if user = .established then treated.and periodic else .undetermined⟩

@[legal_model] def boilerCleaning : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 44 "2"
        "从事锅炉清洗，应当按照安全技术规范的要求进行，并接受特种设备检验机构的监督检验。"
     methods := [.literal]
     conclusion := "清洗合规还须接受监督检验，不能代入定期检验结果。"
     scopeNote := "限从事锅炉清洗者，包括自行清洗的使用单位。"
     externalFacts := ["清洗主体、清洗是否符合安全技术规范、是否接受特种设备检验机构的监督检验。"] },
   fun cleaner cleaned supervised =>
     if cleaner = .established then cleaned.and supervised else .undetermined⟩

theorem boiler_use_evidence (u t p : FactStatus) :
    (boilerUse.expected u t p = .established ↔
      u = .established ∧ t = .established ∧ p = .established) ∧
    (boilerUse.expected u t p = .negated ↔
      u = .established ∧ (t = .negated ∨ p = .negated)) := by
  cases u <;> simp [boilerUse, FactStatus.and_eq_established_iff, failsAnd]

theorem boiler_cleaning_evidence (c w s : FactStatus) :
    (boilerCleaning.expected c w s = .established ↔
      c = .established ∧ w = .established ∧ s = .established) ∧
    (boilerCleaning.expected c w s = .negated ↔
      c = .established ∧ (w = .negated ∨ s = .negated)) := by
  cases c <;> simp [boilerCleaning, FactStatus.and_eq_established_iff, failsAnd]

/-- 使用单位自行合规清洗时，两种检验可以各有不同的证据状态。 -/
theorem boiler_inspections_independent (p s : FactStatus) :
    (boilerUse.expected .established .established p,
     boilerCleaning.expected .established .established s) = (p, s) := by
  cases p <;> cases s <;> rfl

/-! ## 第50条 核准不能代替实质条件 -/

@[legal_model, legal_non_action] inductive Requirement where
  | personnel
  | instrumentsAndEquipment
  | managementAndAccountability
  deriving DecidableEq, Repr

@[legal_model] def requirements : LegalModel (List Requirement) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 50 "1"
        "从事本法规定的监督检验、定期检验的特种设备检验机构，以及为特种设备生产、经营、使用提供检测服务的特种设备检测机构，应当具备下列条件，并经负责特种设备安全监督管理的部门核准，方可从事检验、检测工作"
     supporting := [
       ⟨.inEdition ⟨"cn_06_022", "2014-01-01"⟩ 50 "1.1"
        "（一）有与检验、检测工作相适应的检验、检测人员；", .relatedProvision, "人员适配。"⟩,
       ⟨.inEdition ⟨"cn_06_022", "2014-01-01"⟩ 50 "1.2"
        "（二）有与检验、检测工作相适应的检验、检测仪器和设备；", .relatedProvision, "仪器和设备适配。"⟩,
       ⟨.inEdition ⟨"cn_06_022", "2014-01-01"⟩ 50 "1.3"
        "（三）有健全的检验、检测管理制度和责任制度。", .relatedProvision, "两项制度健全。"⟩]
     methods := [.literal]
     conclusion := "下列条件分三项，核准另计。"
     scopeNote := "监督检验、定期检验机构及为生产、经营、使用提供检测服务的检测机构。" },
   [.personnel, .instrumentsAndEquipment, .managementAndAccountability]⟩

@[legal_model] def requirementTerms : LegalModel.EnumerationMapping requirements :=
  { entries := [("有与检验、检测工作相适应的检验、检测人员", [.personnel]),
                ("有与检验、检测工作相适应的检验、检测仪器和设备", [.instrumentsAndEquipment]),
                ("有健全的检验、检测管理制度和责任制度", [.managementAndAccountability])] }

/-- 同一机构拟从事的工作所需条件。各项均按该工作核定。 -/
@[legal_model] structure Capacity where
  staff : FactStatus
  instruments : FactStatus
  equipment : FactStatus
  management : FactStatus
  accountability : FactStatus

@[legal_model] def agencyEntry : LegalModel (FactStatus → Capacity → FactStatus → FactStatus) :=
  ⟨{ source := requirements.reading.source
     supporting := requirements.reading.supporting
     methods := [.literal]
     conclusion := "逐项查能力，另查从事该工作前是否已经主管部门核准。"
     scopeNote := "只核本条准入要件，不推定行政决定效力。"
     externalFacts := ["机构与业务范围、人员和仪器设备适配性、制度健全性、核准范围及时点。"] },
   fun agency c approved =>
     if agency = .established then
       approved.and (FactStatus.all (requirements.expected.map fun
         | .personnel => c.staff
         | .instrumentsAndEquipment => c.instruments.and c.equipment
         | .managementAndAccountability => c.management.and c.accountability))
     else .undetermined⟩

theorem inspection_agency_entry (a ok : FactStatus) (c : Capacity) :
    (agencyEntry.expected a c ok = .established ↔
      a = .established ∧ ok = .established ∧ c.staff = .established ∧
      (c.instruments = .established ∧ c.equipment = .established) ∧
      c.management = .established ∧ c.accountability = .established) ∧
    (agencyEntry.expected a c ok = .negated ↔
      a = .established ∧ (ok = .negated ∨ c.staff = .negated ∨
      (c.instruments = .negated ∨ c.equipment = .negated) ∨
      c.management = .negated ∨ c.accountability = .negated)) := by
  cases a <;> simp [agencyEntry, requirements, FactStatus.all,
    FactStatus.and_eq_established_iff, failsAnd]

/-! ## 第51条 个人准入与同时执业 -/

@[legal_model] def practitionerEntry : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 51 "1"
        "特种设备检验、检测机构的检验、检测人员应当经考核，取得检验、检测人员资格，方可从事检验、检测工作。"
     methods := [.literal]
     conclusion := "从业前既须经考核，又须取得相应资格。"
     scopeNote := "按拟从事工作的人员身份认定适用范围，身份本身不预设已取得资格。"
     externalFacts := ["人员范围、经考核与取得资格的事实及先后于从业的时间。"] },
   fun person assessed qualified =>
     if person = .established then assessed.and qualified else .undetermined⟩

theorem inspection_practitioner_entry (p a q : FactStatus) :
    (practitionerEntry.expected p a q = .established ↔
      p = .established ∧ a = .established ∧ q = .established) ∧
    (practitionerEntry.expected p a q = .negated ↔
      p = .established ∧ (a = .negated ∨ q = .negated)) := by
  cases p <;> simp [practitionerEntry, FactStatus.and_eq_established_iff, failsAnd]

/-- 机构有人适任不保证每个拟上岗者都已取证。 -/
theorem inspection_entry_separation (q : FactStatus) :
    agencyEntry.expected .established
      ⟨.established, .established, .established, .established, .established⟩
      .established = .established ∧
    practitionerEntry.expected .established .established q = q :=
  ⟨rfl, FactStatus.established_and q⟩

@[legal_model] def concurrentPractice : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 51 "2"
        "特种设备检验、检测机构的检验、检测人员不得同时在两个以上检验、检测机构中执业"
     methods := [.literal]
     conclusion := "以上含本数，按同一时点实际执业的不同机构数判断禁令是否命中。"
     scopeNote := "只查同时执业，不查变更手续或处罚。人员身份不要求当前正在执业。"
     externalFacts := ["人员范围、去重后的机构数，无法核定用空值。"] },
   fun person count =>
     if person = .established then
       match count with
       | some n => .ofBool (decide (2 ≤ n))
       | none => .undetermined
     else .undetermined⟩

theorem inspection_concurrency_count (p : FactStatus) (n : Nat) :
    (concurrentPractice.expected p (some n) = .established ↔ p = .established ∧ 1 < n) ∧
    (concurrentPractice.expected p (some n) = .negated ↔ p = .established ∧ n ≤ 1) := by
  cases p <;> by_cases h : 2 ≤ n <;> simp [concurrentPractice, h, FactStatus.ofBool] <;> omega

theorem inspection_concurrency_unknown (p : FactStatus) (n : Option Nat) :
    concurrentPractice.expected p n = .undetermined ↔ p ≠ .established ∨ n = none := by
  cases p <;> cases n with
  | none => decide
  | some k => by_cases h : 2 ≤ k <;> simp [concurrentPractice, h, FactStatus.ofBool]

theorem inspection_concurrency_edges (p : FactStatus) (h : p = .established) :
    concurrentPractice.expected p (some 1) = .negated ∧
    concurrentPractice.expected p (some 2) = .established ∧
    concurrentPractice.expected p (some 3) = .established := by
  subst p
  decide

/-! ## 第52条 作业依据 -/

@[legal_model] def workStandards :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 52 "1"
        "特种设备检验、检测工作应当遵守法律、行政法规的规定，并按照安全技术规范的要求进行。"
     methods := [.literal]
     conclusion := "遵守法律、行政法规与按安全技术规范作业须同时满足。"
     scopeNote := "限特种设备检验、检测工作，不查服务质量。"
     externalFacts := ["业务范围及三类适用要求各自的遵守情况。"] },
   fun work law regulations technical =>
     if work = .established then (law.and regulations).and technical else .undetermined⟩

theorem inspection_work_standards (w l r t : FactStatus) :
    (workStandards.expected w l r t = .established ↔
      w = .established ∧ l = .established ∧ r = .established ∧ t = .established) ∧
    (workStandards.expected w l r t = .negated ↔
      w = .established ∧ (l = .negated ∨ r = .negated ∨ t = .negated)) := by
  cases w <;> simp [workStandards, FactStatus.and_eq_established_iff, failsAnd, and_assoc, or_assoc]

/-! ## 第53条 发现严重事故隐患后的两条通知路径 -/

@[legal_model] structure HazardReview where
  dutiesTriggered : FactStatus
  noticeMissing : FactStatus
  reportMissing : FactStatus
  deriving DecidableEq

@[legal_model] def hazardResponse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → HazardReview) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 53 "2"
        "特种设备检验、检测机构及其检验、检测人员在检验、检测中发现特种设备存在严重事故隐患时，应当及时告知相关单位，并立即向负责特种设备安全监督管理的部门报告。"
     methods := [.literal]
     conclusion := "检验、检测中发现严重事故隐患同时触发两项义务，各按自己的对象和时效查缺项。"
     scopeNote := "逐一核机构或人员。缺项否定只表示未触发或该项已履行，不判断责任。"
     externalFacts := ["主体、在检验检测中是否发现严重事故隐患、是否及时告知相关单位、是否立即向主管部门报告。"] },
   fun actor found notified reported =>
     if actor = .established then
       ⟨found, found.and notified.not, found.and reported.not⟩
     else ⟨.undetermined, .undetermined, .undetermined⟩⟩

/-- 已发现时按各自的履行证据反推缺项。未发现时二者均不触发。 -/
theorem inspection_hazard_outcomes (a f n r : FactStatus) :
    hazardResponse.expected a f n r =
      if a ≠ .established then ⟨.undetermined, .undetermined, .undetermined⟩
      else match f with
        | .negated => ⟨.negated, .negated, .negated⟩
        | .established => ⟨.established, n.not, r.not⟩
        | .undetermined => ⟨.undetermined,
            if n = .established then .negated else .undetermined,
            if r = .established then .negated else .undetermined⟩ := by
  cases a <;> cases f <;> cases n <;> cases r <;> rfl

theorem inspection_hazard_channels (r : FactStatus) :
    hazardResponse.expected .established .established .established r =
      ⟨.established, .negated, r.not⟩ ∧
    hazardResponse.expected .established .established r .established =
      ⟨.established, r.not, .negated⟩ := by
  cases r <;> exact ⟨rfl, rfl⟩

/-! ## 第54条 受检方的配合 -/

@[legal_model] def cooperation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 54 "1"
        "特种设备生产、经营、使用单位应当按照安全技术规范的要求向特种设备检验、检测机构及其检验、检测人员提供特种设备相关资料和必要的检验、检测条件"
     methods := [.literal]
     conclusion := "相关资料与必要条件均须按安全技术规范向机构及其人员提供。"
     scopeNote := "限生产、经营、使用单位。资料真实性责任另核。"
     externalFacts := ["主体范围、向法定对象按要求提供资料和提供条件的情况，分别核定。"] },
   fun unit files facilities =>
     if unit = .established then files.and facilities else .undetermined⟩

theorem inspection_unit_cooperation (u d c : FactStatus) :
    (cooperation.expected u d c = .established ↔
      u = .established ∧ d = .established ∧ c = .established) ∧
    (cooperation.expected u d c = .negated ↔
      u = .established ∧ (d = .negated ∨ c = .negated)) := by
  cases u <;> simp [cooperation, FactStatus.and_eq_established_iff, failsAnd]

/-- 受检方配合齐全，仍须核查检验、检测方是否遵守安全技术规范。 -/
theorem inspection_cooperation_limits (t : FactStatus) :
    cooperation.expected .established .established .established = .established ∧
    workStandards.expected .established .established .established t = t :=
  ⟨rfl, FactStatus.established_and t⟩

/-! ## 第51条 关联证据与变更手续 -/

@[legal_model] def linkedQualification :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 51 "1"
        "经考核，取得检验、检测人员资格"
     methods := [.literal]
     conclusion := "若取证明确依据同一次考核，否认考核却确认据此取证时留待复核。"
     scopeNote := "取证与该次考核的关联由外部证据确认。冲突时暂不判定的约定尚待复核。独立事实仍按 practitionerEntry 核查。"
     externalFacts := ["人员范围、从业前考核、从业前依该次考核取得相应资格。"] },
   fun person assessed qualified =>
     if assessed = .negated ∧ qualified = .established then .undetermined
     else practitionerEntry.expected person assessed qualified⟩

theorem inspection_linked_qualification (p a q : FactStatus) :
    (linkedQualification.expected p a q = .established ↔
      p = .established ∧ a = .established ∧ q = .established) ∧
    (linkedQualification.expected p a q = .negated ↔
      p = .established ∧ (q = .negated ∨ (a = .negated ∧ q = .undetermined))) ∧
    (linkedQualification.expected p a q ≠ practitionerEntry.expected p a q ↔
      p = .established ∧ a = .negated ∧ q = .established) := by
  cases p <;> cases a <;> cases q <;> decide

@[legal_model] def changeDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 51 "2"
        "变更执业机构的，应当依法办理变更手续。"
     methods := [.literal]
     conclusion := "变更执业机构触发依法办理变更手续的义务。"
     scopeNote := "限检验、检测机构的检验、检测人员。不判断手续是否办妥。"
     externalFacts := ["人员范围、是否变更执业机构。"] },
   fun person changed => if person = .established then changed else .undetermined⟩

theorem inspection_practice_change (p c : FactStatus) :
    changeDuty.expected p c = (if p ≠ .established then .undetermined else c) := by
  cases p <;> rfl

example : concurrentPractice.expected .established none = .undetermined ∧
    changeDuty.expected .established .established = .established := ⟨rfl, rfl⟩

example : boilerUse.expected .established .established .negated = .negated ∧
    boilerCleaning.expected .established .established .established = .established := ⟨rfl, rfl⟩

example : hazardResponse.expected .established .established .established .negated =
    ⟨.established, .negated, .established⟩ := rfl

/-! ## 第55条 商业秘密 -/

@[legal_model] def confidentiality : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 55 "1"
        "特种设备检验、检测机构及其检验、检测人员对检验、检测过程中知悉的商业秘密，负有保密义务。"
     methods := [.literal]
     conclusion := "商业秘密属性与检验检测过程中知悉缺一不可。提供相关资料本身不能替代秘密属性认定。"
     scopeNote := "仅查本款保密义务触发，不评价其他保密依据或泄密事实。"
     externalFacts := ["机构或其人员身份、信息属商业秘密、在检验检测过程中知悉该信息。"] },
   fun actor secret learned =>
     if actor = .established then secret.and learned else .undetermined⟩

theorem equipment_secrecy_scope (a s l : FactStatus) :
    (confidentiality.expected a s l = .established ↔
      a = .established ∧ s = .established ∧ l = .established) ∧
    (confidentiality.expected a s l = .negated ↔
      a = .established ∧ (s = .negated ∨ l = .negated)) := by
  cases a <;> cases s <;> cases l <;> decide

/-- 受检方已按要求配合，仍须另查所交资料的商业秘密属性。 -/
theorem equipment_materials_secrecy (s : FactStatus) :
    cooperation.expected .established .established .established = .established ∧
    confidentiality.expected .established s .established = s := by
  cases s <;> exact ⟨rfl, rfl⟩

/-! ## 第56条 投诉权与调查处理义务 -/

@[legal_model] def complaint : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 56 "1"
        "特种设备检验机构及其检验人员利用检验工作故意刁难特种设备生产、经营、使用单位的，特种设备生产、经营、使用单位有权向负责特种设备安全监督管理的部门投诉，接到投诉的部门应当及时进行调查处理。"
     methods := [.literal]
     conclusion := "投诉权要求利用检验工作且故意刁难。按收件触发的待核读法，主管部门接到此类投诉即须及时调查处理，无须先证实指控。"
     scopeNote := "主体限检验机构或其检验人员与相应生产、经营、使用单位。仅检测业务不作本条判断。"
     externalFacts := ["双方主体及检验业务范围、利用检验工作、故意刁难该单位、主管部门收到该单位就此提出的投诉。"] },
   fun parties exploited deliberate received =>
     if parties = .established then (exploited.and deliberate, received)
     else (.undetermined, .undetermined)⟩

theorem inspection_complaint_outcomes (p e d r : FactStatus) :
    complaint.expected p e d r =
      if p ≠ .established then (.undetermined, .undetermined)
      else (if e = .negated ∨ d = .negated then .negated
            else if e = .established ∧ d = .established then .established
            else .undetermined, r) := by
  cases p <;> cases e <;> cases d <;> rfl

example : complaint.expected .undetermined .negated .negated .established =
    (.undetermined, .undetermined) := rfl

example : complaint.expected .established .established .undetermined .established =
    (.undetermined, .established) := by rfl

example : complaint.expected .established .established .established .negated =
    (.established, .negated) := by rfl

-- 同款分别引用完整准入规则和考核、取证两个要件。
example : linkedQualification.reading.source.provision = practitionerEntry.reading.source.provision ∧
    linkedQualification.reading.source.quotation = "经考核，取得检验、检测人员资格" := ⟨rfl, rfl⟩

-- 按模型定义顺序锁定主引和全部辅引位置。
example :
    [boilerUse.reading.source.provision,
     boilerCleaning.reading.source.provision,
     requirements.reading.source.provision,
     agencyEntry.reading.source.provision,
     practitionerEntry.reading.source.provision,
     concurrentPractice.reading.source.provision,
     workStandards.reading.source.provision,
     hazardResponse.reading.source.provision,
     cooperation.reading.source.provision,
     linkedQualification.reading.source.provision,
     changeDuty.reading.source.provision,
     confidentiality.reading.source.provision,
     complaint.reading.source.provision].map
      (fun p => (p.article, p.paragraph)) =
    [(44, "1"), (44, "2"), (50, "1"), (50, "1"), (51, "1"), (51, "2"),
     (52, "1"), (53, "2"), (54, "1"), (51, "1"), (51, "2"), (55, "1"), (56, "1")] := rfl

example :
    [boilerUse.reading.supporting,
     boilerCleaning.reading.supporting,
     requirements.reading.supporting,
     agencyEntry.reading.supporting,
     practitionerEntry.reading.supporting,
     concurrentPractice.reading.supporting,
     workStandards.reading.supporting,
     hazardResponse.reading.supporting,
     cooperation.reading.supporting,
     linkedQualification.reading.supporting,
     changeDuty.reading.supporting,
     confidentiality.reading.supporting,
     complaint.reading.supporting].map
      (fun xs => xs.map fun s => (s.source.provision.article, s.source.provision.paragraph)) =
    [[], [], [(50, "1.1"), (50, "1.2"), (50, "1.3")],
     [(50, "1.1"), (50, "1.2"), (50, "1.3")], [], [], [], [], [], [], [], [], []] := rfl

end CnLaw.Semantics.Social.SpecialEquipment.InspectionDuties
