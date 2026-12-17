import CnLaw.Semantics.Administrative.SciTechProgress.ProjectIP

/-!
# 《中华人民共和国科学技术进步法》科研人员、经费增长与仪器共享
2021-12-24 第二次修订，2022-01-01 施行。沿用项目知识产权模块的版本登记。
https://www.most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/202201/t20220118_179043.html

先看第60、67、68条的兼职、诚信和项目失败，再看第86条两期金额，
最后区分第94、102、111条的评议、管理与责任条件。否定只针对所问要件。
-/

namespace CnLaw.Semantics.SciTechProgress.ResearchResources
open CnLaw CnLaw.Organization FactStatus

/-! ## 兼职与科研活动 -/

@[legal_model, legal_non_action] inductive Employer where
  | researchInstitute | higherEducation
  deriving DecidableEq

@[legal_model] def employers : LegalModel (List Employer) :=
  ⟨{ source := family.source .v2021 60 "2" "利用财政性资金设立的科学技术研究开发机构和高等学校的科学技术人员"
     methods := [.literal]
     conclusion := "两类单位并列，财政性资金设立这一限定共同修饰两类。"
     scopeNote := "只列兼职条款所涉人员的所在单位类型。" },
   [.researchInstitute, .higherEducation]⟩

@[legal_model] def employerTerms : LegalModel.EnumerationMapping employers :=
  { entries := [("科学技术研究开发机构", [.researchInstitute]), ("高等学校", [.higherEducation])] }

/-- 经核定属于该类单位的科技人员才进入兼职条件审查。 -/
@[legal_model] def partTime : LegalModel ((Employer → FactStatus) → FactStatus → FactStatus →
    FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2021 60 "2"
       "利用财政性资金设立的科学技术研究开发机构和高等学校的科学技术人员，在履行岗位职责、完成本职工作、不发生利益冲突的前提下，经所在单位同意，可以从事兼职工作获得合法收入。"
     methods := [.literal]
     conclusion := "同意与履职、完成本职及无利益冲突须同时具备。"
     scopeNote := "只问本款兼职取得合法收入的许可，不判断离岗或收入分配。"
     externalFacts := ["是否为各类单位的科技人员、单位设立资金、履职、完成本职、利益冲突和单位同意。"] },
   fun staff publicOrigin duty work conflict consent =>
     let eligible := (employers.expected.map staff).foldr FactStatus.or negated
     if eligible.and publicOrigin = established then
       duty.and (work.and (conflict.not.and consent))
     else undetermined⟩

theorem part_time_iff (s : Employer → FactStatus) (p d w c a : FactStatus) :
    partTime.expected s p d w c a = established ↔
      (s .researchInstitute = established ∨ s .higherEducation = established) ∧
      p = established ∧ d = established ∧ w = established ∧ c = negated ∧ a = established := by
  have h (x y : FactStatus) : x.or (y.or negated) = established ↔
      x = established ∨ y = established := by cases x <;> cases y <;> decide
  cases c <;> simp [partTime, employers, and_eq_established_iff, h, FactStatus.not] <;> split <;> simp [and_eq_established_iff] <;> grind

theorem consent_insufficient (s : Employer → FactStatus) (p d w : FactStatus) :
    partTime.expected s p d w established established ≠ established := by
  simp [part_time_iff]

/-- 第67条只抽取科学技术活动中弄虚作假的禁止，不推定项目失败即造假。 -/
@[legal_model] def dishonesty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2021 67 "1" "不得在科学技术活动中弄虚作假"
     methods := [.literal]
     conclusion := "承接本条主语，须查行为是否发生于科学技术活动中。"
     scopeNote := "仅核对这一禁止行为，不决定处罚。"
     supporting := [⟨family.source .v2021 67 "1" "科学技术人员应当大力弘扬爱国、创新、求实、奉献、协同、育人的科学家精神",
                     .relatedProvision, "本条前段确定主体。"⟩]
     externalFacts := ["科技人员身份、科学技术活动属性及弄虚作假事实。"] },
   fun person activity falsehood =>
     if person = established then activity.and falsehood else undetermined⟩

theorem dishonesty_iff (p a f : FactStatus) :
    dishonesty.expected p a f = established ↔
      p = established ∧ a = established ∧ f = established := by
  cases p <;> cases a <;> cases f <;> decide

/-- 证据指原始记录等材料整体的证明力，针对同一人已尽责仍不能完成同一项目这一事实。 -/
@[legal_model] def failure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2021 68 "1"
       "原始记录等能够证明承担探索性强、风险高的科学技术研究开发项目的科学技术人员已经履行了勤勉尽责义务仍不能完成该项目的，予以免责。"
     methods := [.literal]
     conclusion := "项目须兼具强探索性和高风险。材料足证与尽责或不能完成的否定认定相冲突时暂不判定。"
     scopeNote := "只核对不能完成项目的免责条件，不能据此免除独立的诚信责任。"
     externalFacts := ["承担该研发项目的科技人员身份、探索性强、风险高、已尽责、仍不能完成、材料足证。"] },
   fun bearer exploratory risky diligent unable proof =>
     if bearer ≠ established ∨ (proof = established ∧ (diligent = negated ∨ unable = negated))
     then undetermined
     else exploratory.and (risky.and (diligent.and (unable.and proof)))⟩

theorem failure_iff (b e r d u p : FactStatus) :
    failure.expected b e r d u p = established ↔ b = established ∧
      e = established ∧ r = established ∧ d = established ∧ u = established ∧ p = established := by
  simp only [failure]
  split
  · simp only [reduceCtorEq]
    grind
  · rw [and_eq_established_iff, and_eq_established_iff, and_eq_established_iff,
        and_eq_established_iff]
    grind

theorem conflicting_proof (b e r d u : FactStatus) (h : d = negated ∨ u = negated) :
    failure.expected b e r d u established = undetermined := by
  simp [failure, h]

/-- 材料未核定不能推出免责，项目未完成也不能代替第67条的造假证据。 -/
theorem separate_inquiries (f : FactStatus) :
    failure.expected established established established established established undetermined =
      undetermined ∧ dishonesty.expected established established f = f := by
  cases f <;> decide

/-! ## 第86条 国家财政的两项增长幅度 -/

/-- 各项金额为整数分。正基期下两边的增长率同时加一，再交叉相乘，可保留下降情形。 -/
@[legal_model] def growth : LegalModel (FactStatus → Nat → Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := family.source .v2021 86 "1" "国家财政用于科学技术经费的增长幅度，应当高于国家财政经常性收入的增长幅度。"
     methods := [.literal]
     conclusion := "高于须严格大于。比较两项相对增幅，等幅不满足。"
     scopeNote := "仅比较国家财政两项，不判断总体投入水平或全社会研发经费占比。"
     assumptions := ["按同一期间各自相对基期的变化率计算，基期为零不作比率判断。"]
     externalFacts := ["四项金额已核且口径可比，依次为科技经费基期、本期和经常性收入基期、本期。"] },
   fun comparable base current revenueBase revenue =>
     if comparable = established ∧ base ≠ 0 ∧ revenueBase ≠ 0 then
       ofBool (decide (revenue * base < current * revenueBase))
     else undetermined⟩

theorem incomparable_iff (k : FactStatus) (b c r s : Nat) :
    growth.expected k b c r s = undetermined ↔ k ≠ established ∨ b = 0 ∨ r = 0 := by
  simp only [growth, ofBool]
  split <;> grind [FactStatus.ofBool]

theorem growth_iff (k : FactStatus) (b c r s : Nat) :
    growth.expected k b c r s = established ↔
      k = established ∧ b ≠ 0 ∧ r ≠ 0 ∧ c * r > s * b := by
  simp only [growth]
  split <;> grind [FactStatus.ofBool]

/-- 在任意可比的等幅点，将本期科技经费上下移动一分。 -/
theorem growth_cent (b c r s : Nat) (hb : b ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0)
    (tie : c * r = s * b) :
    growth.expected established b (c - 1) r s = negated ∧
    growth.expected established b c r s = negated ∧
    growth.expected established b (c + 1) r s = established := by
  have lower := Nat.mul_le_mul_right r (Nat.sub_le c 1)
  have lo : ¬ s * b < (c - 1) * r := by omega
  have hi : s * b < (c + 1) * r := by rw [Nat.add_mul, Nat.one_mul]; omega
  simp [growth, hb, hr, hi, lo, tie, ofBool]

-- 经费从100到102，收入从1000到1010。经费增加的金额较少，增幅却较大。
example : growth.expected established 100 102 1000 1010 = established ∧
    growth.expected established 1 0 1 0 = negated ∧
    growth.expected established 100 99 100 98 = established := by decide

/-! ## 购置评议与共享 -/

@[legal_model, legal_non_action] inductive Asset where
  | instrument | equipment
  deriving DecidableEq

@[legal_model] def assets : LegalModel (List Asset) :=
  ⟨{ source := family.source .v2021 94 "1" "以财政性资金为主购置的大型科学仪器、设备"
     methods := [.literal]
     conclusion := "大型科学这一限定适用于仪器和设备。"
     scopeNote := "只列联合评议的资产种类，大小及资金构成另核。" },
   [.instrument, .equipment]⟩

@[legal_model] def assetTerms : LegalModel.EnumerationMapping assets :=
  { entries := [("仪器", [.instrument]), ("设备", [.equipment])] }

/-- 对同一购置分别核实资产范围和主要资金来源。 -/
@[legal_model] def jointReview : LegalModel ((Asset → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2021 94 "1" "并开展对以财政性资金为主购置的大型科学仪器、设备的联合评议工作。"
     methods := [.literal]
     conclusion := "联合评议对象须符合大型科学仪器或设备范围，并以财政性资金为主购置。"
     scopeNote := "仅判明列对象，不把重复购置本身判为违法，不给为主指定数值比例。"
     externalFacts := ["按各类别核定是否属于大型科学仪器或大型科学设备、财政性资金是否为主。"] },
   fun large primary => ((assets.expected.map large).foldr FactStatus.or negated).and primary⟩

theorem review_iff (l : Asset → FactStatus) (p : FactStatus) :
    jointReview.expected l p = established ↔
      (l .instrument = established ∨ l .equipment = established) ∧ p = established := by
  simp only [jointReview, assets, List.map, List.foldr, and_eq_established_iff]
  cases l .instrument <;> cases l .equipment <;> simp [FactStatus.or]

@[legal_model, legal_non_action] inductive Disclosure where
  | rules | usage
  deriving DecidableEq

@[legal_model] def disclosures : LegalModel (List Disclosure) :=
  ⟨{ source := family.source .v2021 102 "2" "共享使用制度和使用情况"
     methods := [.literal]
     conclusion := "制度与使用情况均属公布对象，不能任择一项。"
     scopeNote := "按信息逐项核定保密范围。" },
   [.rules, .usage]⟩

@[legal_model] def disclosureTerms : LegalModel.EnumerationMapping disclosures :=
  { entries := [("共享使用制度", [.rules]), ("使用情况", [.usage])] }

/-- 每一信息项返回通常公布路径与保密转介路径，另对具体使用安排单独核实。 -/
@[legal_model] def sharing : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := family.source .v2021 102 "2"
       "科学技术资源的管理单位应当向社会公布所管理的科学技术资源的共享使用制度和使用情况，并根据使用制度安排使用；法律、行政法规规定应当保密的，依照其规定。"
     methods := [.literal]
     conclusion := "对所查事项分别核查法定保密，有保密要求即转依该规定。"
     scopeNote := "逐项用于公布或依制度安排使用。保密不推出一概拒绝使用。"
     externalFacts := ["是否为该资源管理单位，该事项是否依法或依行政法规应当保密。"] },
   fun manager secret =>
     if manager = established then (secret.not, secret) else (undetermined, undetermined)⟩

theorem sharing_paths (m s : FactStatus) :
    (sharing.expected m s = (established, negated) ↔ m = established ∧ s = negated) ∧
    (sharing.expected m s = (negated, established) ↔ m = established ∧ s = established) ∧
    (sharing.expected m s = (undetermined, undetermined) ↔ m ≠ established ∨ s = undetermined) := by
  cases m <;> cases s <;> decide

/-- 只查完全按通常路径公布两项的情形，转介事项须另依保密规范审查。 -/
@[legal_model] def fullPublication : LegalModel (FactStatus → (Disclosure → FactStatus) →
    (Disclosure → FactStatus) → FactStatus) :=
  ⟨{ source := sharing.reading.source
     methods := [.literal]
     conclusion := "仅在两项均走通常路径时合并检查两项是否已向社会公布。"
     scopeNote := "含转介或路径不明时不评价整体履行。"
     externalFacts := ["管理单位身份、各项是否应保密、各项是否已公布。"] },
   fun m secret published =>
     let items := disclosures.expected
     if (items.map fun i => (sharing.expected m (secret i)).1).all (· == established)
     then FactStatus.all (items.map published) else undetermined⟩

theorem publication_iff (m : FactStatus) (s p : Disclosure → FactStatus) :
    fullPublication.expected m s p = established ↔ m = established ∧
      s .rules = negated ∧ s .usage = negated ∧ p .rules = established ∧ p .usage = established := by
  simp only [fullPublication, disclosures, List.map, List.all_cons, List.all_nil]
  have ordinary (x y : FactStatus) : (sharing.expected x y).1 = established ↔
      x = established ∧ y = negated := by cases x <;> cases y <;> decide
  simp [ordinary, FactStatus.all]
  split <;> simp [and_eq_established_iff] <;> grind

/-! ## 第111条 购置资金的两种待核读法 -/

@[legal_model, legal_non_action] inductive Funding where
  | fiscal | stateCapital
  deriving DecidableEq

@[legal_model] def sources : LegalModel (List Funding) :=
  ⟨{ source := family.source .v2021 111 "1" "利用财政性资金和国有资本"
     methods := [.literal]
     conclusion := "先列出两类购置资金，再分别检验共同使用与任一使用。"
     scopeNote := "仅列资金，购置对象限本句的大型科学仪器、设备。" },
   [.fiscal, .stateCapital]⟩

@[legal_model] def sourceTerms : LegalModel.EnumerationMapping sources :=
  { entries := [("财政性资金", [.fiscal]), ("国有资本", [.stateCapital])] }

/-- 针对同一大型科学仪器或设备。违背共享义务须在购置后并违反本法，不能仅据未公布推断。 -/
@[legal_model] structure Purchase where
  /-- 是否为购置后负该项共享义务的主体。 -/
  obligated : FactStatus
  /-- 各类资金是否实际用于购置。 -/
  used : Funding → FactStatus
  /-- 购置后未履行共享义务，已结合保密等规定核对。 -/
  nonperformance : FactStatus

/-- 左侧要求两种资金同时使用，右侧把两者视为所列的资金类别。 -/
@[legal_model] def triggers : LegalModel (Purchase → FactStatus × FactStatus) :=
  ⟨{ source := family.source .v2021 111 "1"
       "违反本法规定，利用财政性资金和国有资本购置大型科学仪器、设备后，不履行大型科学仪器、设备等科学技术资源共享使用义务的，由有关主管部门责令改正"
     methods := [.literal, .systematic]
     conclusion := "对和字分别按累积条件、并列来源试算责令改正前提。两种读法都要求购置后不履行共享义务。"
     scopeNote := "只查所购大型科学仪器、设备自身的共享，未选定读法，不决定其他责任。"
     supporting := [⟨sharing.reading.source, .relatedProvision, "管理单位的使用安排和保密转介须另核。"⟩,
                    ⟨jointReview.reading.source, .relatedProvision, "评议的为主限定不直接移用于本条。"⟩]
     externalFacts := ["购置和义务主体、两类资金使用、违反本法的共享义务不履行。"] },
   fun x =>
     if x.obligated = established then
       let funds := sources.expected.map x.used
       ((FactStatus.all funds).and x.nonperformance,
        (funds.foldr FactStatus.or negated).and x.nonperformance)
     else (undetermined, undetermined)⟩

@[legal_model] def readings : LegalModel (Interpretation.Candidate Purchase ×
    Interpretation.Candidate Purchase) :=
  ⟨{ source := triggers.reading.source
     methods := [.literal]
     conclusion := "和字可作共同投入假设，也可作资金类别列举假设，分别记录肯定条件。"
     scopeNote := "两者均待法学复核，均不作为已采纳规则。" },
   ({ id := "purchase-both"
      provisionId := "cn_04_019:2021-12-24:111.1"
      methods := [.literal]
      basis := { kind := .statutoryText, sourceTitle := "科学技术进步法第111条", scopeNote := "和连接共同使用的资金。" }
      status := .unverified
      applies := fun x => x.obligated = established
      holds := fun x => (triggers.expected x).1 = established },
    { id := "purchase-either"
      provisionId := "cn_04_019:2021-12-24:111.1"
      methods := [.literal]
      basis := { kind := .statutoryText, sourceTitle := "科学技术进步法第111条", scopeNote := "和并列资金类别。" }
      status := .unverified
      applies := fun x => x.obligated = established
      holds := fun x => (triggers.expected x).2 = established })⟩

theorem funding_split (f c : FactStatus) :
    triggers.expected ⟨established, (fun | .fiscal => f | .stateCapital => c), established⟩ = (negated, established) ↔
      (f = established ∧ c = negated) ∨ (f = negated ∧ c = established) := by
  cases f <;> cases c <;> decide

theorem single_source_pending :
    let x : Purchase := ⟨established, (fun | .fiscal => established | .stateCapital => negated), established⟩
    ¬ readings.expected.1.holds x ∧ readings.expected.2.holds x ∧
      readings.expected.1.isCurrent = false ∧ readings.expected.2.isCurrent = false := by
  exact ⟨(by intro h; cases h), rfl, rfl, rfl⟩

theorem performance_controls (u : Funding → FactStatus) :
    triggers.expected ⟨established, u, negated⟩ = (negated, negated) ∧
    (triggers.expected ⟨established, u, undetermined⟩).1 ≠ established ∧
    (triggers.expected ⟨established, u, undetermined⟩).2 ≠ established := by
  simp only [triggers, sources, List.map, List.foldr, FactStatus.all, ↓reduceIte]
  cases u .fiscal <;> cases u .stateCapital <;> decide

theorem uncertain_subject (u : Funding → FactStatus) (m n : FactStatus) (h : m ≠ established) :
    triggers.expected ⟨m, u, n⟩ = (undetermined, undetermined) := by
  simp [triggers, h]

-- 同一购置已查明违反共享义务。另一资金来源未核只影响共同投入读法。
example :
    triggers.expected ⟨established, fun _ => established, established⟩ =
      (established, established) ∧
    triggers.expected ⟨established, (fun | .fiscal => established | .stateCapital => undetermined),
      established⟩ = (undetermined, established) ∧
    triggers.expected ⟨established, fun _ => negated, established⟩ = (negated, negated) := by decide

-- 同一项目即使已经尽责，仍须核查风险与证明材料。未核身份时不径行免责。
example :
    failure.expected established established established established established established = established ∧
    failure.expected established established negated established established established = negated ∧
    failure.expected established established established established established negated = negated ∧
    failure.expected undetermined established established established established established = undetermined := by
  decide

-- 分别核对条款定位，防止计算保持不变时误引相邻条文。
example :
    [employers.reading.source, partTime.reading.source, dishonesty.reading.source,
     (dishonesty.reading.supporting[0]'(by decide)).source, failure.reading.source, growth.reading.source,
     assets.reading.source, jointReview.reading.source, disclosures.reading.source,
     sharing.reading.source, sources.reading.source, triggers.reading.source].map
      (fun t => (t.provision.article, t.provision.paragraph)) =
    [(60, "2"), (60, "2"), (67, "1"), (67, "1"), (68, "1"), (86, "1"),
     (94, "1"), (94, "1"), (102, "2"), (102, "2"), (111, "1"), (111, "1")] := by decide

end CnLaw.Semantics.SciTechProgress.ResearchResources
