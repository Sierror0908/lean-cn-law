import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 全国人民代表大会常务委员会关于批准《广东省经济特区条例》的决议
1980-08-26 批准施行。https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3512255.html

条例第10、19至22条。全国骨架将决议和条例合编为无编号正文，以下按正文段号定位。
先核客商雇用外籍人员的明列岗位和中国职工招聘渠道，再分查离职、待遇合同与劳动保护。
每次核对同一特区企业与同一人的事实。只判断该文本的要件，不裁判今天的用工合法性。
-/

namespace CnLaw.Semantics.GuangdongSEZ.Employment
open CnLaw CnLaw.Organization

/-- 第10条按工作性质列举，兼任两类也能分别核实。 -/
@[legal_model, legal_non_action] inductive Role where
  | technical | managerial
  deriving DecidableEq

@[legal_model] def roles : LegalModel (List Role) :=
  ⟨{ source := ⟨⟨.registered "cn_05_001", "1980-08-26", .body, "17"⟩,
        "客商在特区内可以独立经营自己的企业，雇用外籍人员担任技术和管理工作。"⟩
     methods := [.literal]
     conclusion := "技术和管理列举两类工作，不要求同一人兼任。"
     scopeNote := "只取客商在特区雇用外籍人员的明列范围。" },
   [.technical, .managerial]⟩

@[legal_model] def roleTerms : LegalModel.EnumerationMapping roles where
  entries := [("技术", [.technical]), ("管理工作", [.managerial])]

@[legal_model] def foreignPost : LegalModel (FactStatus → (Role → FactStatus) → FactStatus) :=
  ⟨{ source := roles.reading.source
     methods := [.literal]
     conclusion := "外籍身份和至少一种明列工作共同支持此项雇用许可。"
     scopeNote := "限特区内客商。未落入明列范围不推出禁止雇用，也不判工作许可手续。"
     externalFacts := ["外籍身份及实际承担的工作。"] },
   fun foreign job => foreign.and ((roles.expected.map job).foldr FactStatus.or .negated)⟩

theorem foreign_post_iff (f : FactStatus) (job : Role → FactStatus) :
    foreignPost.expected f job = .established ↔ f = .established ∧
      (job .technical = .established ∨ job .managerial = .established) := by
  change f.and ((job .technical).or ((job .managerial).or .negated)) = _ ↔ _
  cases f <;> cases job .technical <;> cases job .managerial <;> decide

/-- 第19条。介绍专指当地劳动服务公司介绍，同意专指省特区管理委员会对本次自招的同意。 -/
@[legal_model] structure Recruitment where
  localReferral : FactStatus
  investorRecruits : FactStatus
  consent : FactStatus
  enterpriseAssesses : FactStatus
  enterpriseHires : FactStatus
  laborContractSigned : FactStatus

/-- 分别检查招聘渠道与含共同手续在内的整套录用要求。 -/
@[legal_model] def recruitment : LegalModel (Recruitment → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_001", "1980-08-26", .body, "28"⟩,
        "各特区设立劳动服务公司。特区企业雇用中国职员和工人，或者由当地劳动服务公司介绍，或者经广东省经济特区管理委员会同意由客商自行招聘，都由企业考核录用，同职工签订劳动合同。"⟩
     methods := [.literal]
     conclusion := "同意只修饰客商自行招聘。两种渠道均由企业考核、录用并与职工签订劳动合同。"
     scopeNote := "限特区企业雇用中国职员和工人。两渠道不强制互斥，不判断劳动关系成立时间。"
     externalFacts := ["介绍、自招、相应同意、企业考核、录用和双方签约分别查证。"] },
   fun r =>
     let route := r.localReferral.or (r.investorRecruits.and r.consent)
     (route, route.and (r.enterpriseAssesses.and
       (r.enterpriseHires.and r.laborContractSigned)))⟩

theorem channel_iff (r : Recruitment) :
    (recruitment.expected r).1 = .established ↔ r.localReferral = .established ∨
      (r.investorRecruits = .established ∧ r.consent = .established) := by
  simp only [recruitment]
  cases r.localReferral <;> cases r.investorRecruits <;> cases r.consent <;> decide

theorem hiring_iff (r : Recruitment) :
    (recruitment.expected r).2 = .established ↔
      (r.localReferral = .established ∨
        (r.investorRecruits = .established ∧ r.consent = .established)) ∧
      r.enterpriseAssesses = .established ∧ r.enterpriseHires = .established ∧
      r.laborContractSigned = .established := by
  rw [← channel_iff]
  simp only [recruitment, FactStatus.and_eq_established_iff]

/-- 其余手续齐全，仅自招同意未核时，补充介绍证据可改变结论。 -/
theorem referral_resolves (c : FactStatus) :
    (recruitment.expected ⟨.negated, .established, c, .established, .established, .established⟩).2 = c ∧
    (recruitment.expected ⟨.established, .established, c, .established, .established, .established⟩).2 =
      .established := by cases c <;> decide

theorem missing_contract (r : Recruitment) :
    (recruitment.expected { r with laborContractSigned := .negated }).2 = .negated := by
  simp only [recruitment]
  generalize r.localReferral.or (r.investorRecruits.and r.consent) = route
  cases route <;> cases r.enterpriseAssesses <;> cases r.enterpriseHires <;> decide

/-- 第20条第1款依次返回解雇的必要性条件与连同合同手续一起核查的结果。 -/
@[legal_model] def dismissal : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_001", "1980-08-26", .body, "29"⟩,
        "特区企业雇用的职工，由该企业按其经营的要求进行管理，必要时可以解雇，其手续按照劳动合同的规定办理。"⟩
     methods := [.literal]
     conclusion := "解雇须有必要性，操作手续另依劳动合同。企业管理权本身不证明必要性。"
     scopeNote := "特区企业对所雇职工。未规定必要性的量化标准，不推定解雇效力。"
     externalFacts := ["本次解雇是否必要、是否按劳动合同办理手续。"] },
   fun necessary procedure => (necessary, necessary.and procedure)⟩

theorem dismissal_iff (n p : FactStatus) :
    (dismissal.expected n p).2 = .established ↔ n = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff n p

theorem procedure_pending (n : FactStatus) :
    dismissal.expected n .undetermined =
      (n, if n = .negated then .negated else .undetermined) := by cases n <;> decide

/-- 第20条第2款核对提请对象和劳动合同规定，不要求企业先证明解雇必要性。 -/
@[legal_model] def resignation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_001", "1980-08-26", .body, "30"⟩,
        "特区企业职工可按照劳动合同规定，向企业提请辞职。"⟩
     methods := [.literal]
     conclusion := "职工向所在企业提请辞职，须按劳动合同规定。核对提请不以企业批准为条件。"
     scopeNote := "只核特区企业职工的提请行为，不判断合同何时解除。"
     externalFacts := ["提请是否向所在企业作出、是否符合合同规定。"] },
   fun toEmployer conforms => toEmployer.and conforms⟩

theorem resignation_iff (e c : FactStatus) :
    resignation.expected e c = .established ↔ e = .established ∧ c = .established :=
  FactStatus.and_eq_established_iff e c

theorem distinct_exit_tests (p : FactStatus) :
    (dismissal.expected .negated p).2 = .negated ∧
    resignation.expected .established .established = .established := by cases p <;> decide

/-- 第21条逐项核对，工资水平与形式分别取证。 -/
@[legal_model, legal_non_action] inductive Matter where
  | payLevel | payForm | rewards | insurance | subsidies
  deriving DecidableEq

@[legal_model] def matters : LegalModel (List Matter) :=
  ⟨{ source := ⟨⟨.registered "cn_05_001", "1980-08-26", .body, "31"⟩,
        "特区企业中的中国职工工资水平、工资形式、奖励办法，以及劳动保险、国家对职工的各项补贴，按照广东省经济特区管理委员会的规定，由企业同职工签订合同。"⟩
     methods := [.literal]
     conclusion := "合同事项包括工资的两个方面、奖励、劳动保险和国家对职工的各项补贴。"
     scopeNote := "仅限特区企业中的中国职工，不指定工资或补贴标准。" },
   [.payLevel, .payForm, .rewards, .insurance, .subsidies]⟩

@[legal_model] def matterTerms : LegalModel.EnumerationMapping matters where
  entries := [("工资水平", [.payLevel]), ("工资形式", [.payForm]), ("奖励办法", [.rewards]),
    ("劳动保险", [.insurance]), ("国家对职工的各项补贴", [.subsidies])]

@[legal_model] def treatment :
    LegalModel ((Matter → FactStatus) → (Matter → FactStatus) → FactStatus) :=
  ⟨{ source := matters.reading.source
     methods := [.literal]
     conclusion := "每一事项均查企业与职工是否签约约定，以及是否依省特区管理委员会的规定。"
     scopeNote := "不假设必须另签一份合同，也不从劳动合同签字推定每项待遇均已约定。"
     externalFacts := ["各事项的双方签约证据和符合管理委员会规定的证据。"] },
   fun agreed conforms =>
     FactStatus.all (matters.expected.map fun m => (agreed m).and (conforms m))⟩

theorem all_matters_iff (a c : Matter → FactStatus) :
    treatment.expected a c = .established ↔
      ∀ m, a m = .established ∧ c m = .established := by
  simp only [treatment, FactStatus.all_eq_established_iff, List.forall_mem_map,
    FactStatus.and_eq_established_iff]
  constructor
  · intro h m
    apply h
    cases m <;> decide
  · exact fun h m _ => h m

/-- 第19条明列的中国职工类别。分类证据只决定能否援引该组规则。 -/
@[legal_model, legal_non_action] inductive Staff where
  | employee | worker
  deriving DecidableEq

@[legal_model] def staffClasses : LegalModel (List Staff) :=
  ⟨{ source := recruitment.reading.source
     methods := [.literal]
     conclusion := "中国职员与中国工人分别纳入，任一身份即可。"
     scopeNote := "限第19条招聘并续查第21条的共同范围，不反推其他职工待遇。" },
   [.employee, .worker]⟩

@[legal_model] def staffTerms : LegalModel.EnumerationMapping staffClasses where
  entries := [("职员", [.employee]), ("工人", [.worker])]

/-- 在同一中国职工的录用和待遇两方面均有肯定证据时，才能确认两条要求一并满足。 -/
@[legal_model] def jointReview : LegalModel (FactStatus → (Staff → FactStatus) →
    Recruitment → (Matter → FactStatus) → (Matter → FactStatus) → FactStatus) :=
  ⟨{ source := recruitment.reading.source
     supporting := [⟨matters.reading.source, .relatedProvision, "第21条列出须按规定签约的待遇事项。"⟩]
     methods := [.literal, .systematic]
     conclusion := "中国职员或工人同时核对录用手续和待遇约定。仅有签字证据不足以肯定两项均满足。"
     scopeNote := "只判断是否属于共同范围且两组要求均满足。范围外不据此认定违法。"
     externalFacts := ["中国职工身份、人员类别、同一人的录用和各项待遇事实。"] },
   fun chinese category r agreed conforms =>
     let included := chinese.and ((staffClasses.expected.map category).foldr FactStatus.or .negated)
     included.and ((recruitment.expected r).2.and (treatment.expected agreed conforms))⟩

theorem joint_review_iff (ch : FactStatus) (k : Staff → FactStatus) (r : Recruitment)
    (a c : Matter → FactStatus) :
    jointReview.expected ch k r a c = .established ↔
      (ch = .established ∧ (k .employee = .established ∨ k .worker = .established)) ∧
      (recruitment.expected r).2 = .established ∧
      ∀ m, a m = .established ∧ c m = .established := by
  simp only [jointReview, FactStatus.and_eq_established_iff, all_matters_iff]
  have h : ((staffClasses.expected.map k).foldr FactStatus.or .negated) = .established ↔
      k .employee = .established ∨ k .worker = .established := by
    change (k .employee).or ((k .worker).or .negated) = _ ↔ _
    cases k .employee <;> cases k .worker <;> decide
  rw [h]

theorem identity_pending (k : Staff → FactStatus) (r : Recruitment) (a c : Matter → FactStatus)
    (hk : k .worker = .established) (hr : (recruitment.expected r).2 = .established)
    (ht : treatment.expected a c = .established) :
    jointReview.expected .undetermined k r a c = .undetermined := by
  simp only [jointReview, hr, ht, staffClasses, List.map, List.foldr, hk]
  cases k .employee <;> rfl

/-- 即使录用手续齐全，国家补贴的合同记载仍可单独改变待遇核验结果。 -/
theorem subsidies_pivotal (s : FactStatus) :
    (recruitment.expected ⟨.established, .negated, .negated, .established, .established,
      .established⟩).2 = .established ∧
    jointReview.expected .established (fun k => if k = .worker then .established else .negated)
      ⟨.established, .negated, .negated, .established, .established, .established⟩
      (fun m => if m = .subsidies then s else .established)
      (fun _ => .established) = s := by cases s <;> decide

/-- 第22条同时检查措施与实际工作条件。 -/
@[legal_model] def protection : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_001", "1980-08-26", .body, "32"⟩,
        "特区企业应有必要的劳动保护措施，保证职工在安全、卫生的条件下进行工作。"⟩
     methods := [.literal]
     conclusion := "必要劳动保护措施、安全条件、卫生条件均须具备。"
     scopeNote := "对特区企业职工，不沿用第19条的中国职工限制。不判断事故责任。"
     externalFacts := ["措施是否必要且齐备、工作条件是否安全、卫生。"] },
   fun measures safe hygienic => measures.and (safe.and hygienic)⟩

theorem protection_iff (m s h : FactStatus) :
    protection.expected m s h = .established ↔
      m = .established ∧ s = .established ∧ h = .established := by
  simp only [protection, FactStatus.and_eq_established_iff]

theorem post_does_not_settle_protection (h : FactStatus) :
    foreignPost.expected .established (fun r => if r = .technical then .established else .negated) =
      .established ∧ protection.expected .established .established h = h := by
  cases h <;> decide

end CnLaw.Semantics.GuangdongSEZ.Employment
