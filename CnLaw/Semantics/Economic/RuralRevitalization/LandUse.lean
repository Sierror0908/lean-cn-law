import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》中的用地、撤并与落户
2021-04-29 通过并公布，2021-06-01 施行。https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=88908

第14、38条区分用途管制与违法占地建房，第51、55条分别查撤并和落户条件，
第61、67条查投入比例变化与地块资格。每项只回答所问要件，不裁判许可或责任。
事实分为证实、否定和未定。相互冲突的同一事实证据在输入时记为未定。
-/

namespace CnLaw.Semantics.RuralRevitalization.LandUse
open CnLaw.Organization

/-- 仅列耕地转入的其他农用地明例。 -/
@[legal_model, legal_non_action] inductive FarmUse where
  | forest  -- 林地
  | garden  -- 园地
  deriving DecidableEq

@[legal_model] def farmUses : LegalModel (List FarmUse) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 14, "1"⟩,
        "严格控制耕地转为林地、园地等其他类型农用地。"⟩
     methods := [.literal]
     conclusion := "林地、园地是其他类型农用地的明例，等字后的范围另核。"
     scopeNote := "仅列耕地转入的其他农用地明例。" },
   [.forest, .garden]⟩

@[legal_model] def farmUsesMapping : LegalModel.EnumerationMapping farmUses where
  entries := [("林地", [.forest]),
              ("园地", [.garden])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 同一地块转换前是否农用地、转换后是否建设用地。 -/
@[legal_model] def construction : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 14, "1"⟩,
        "严格控制农用地转为建设用地"⟩
     methods := [.literal]
     conclusion := "来源须为农用地，不限于耕地，去向须为建设用地。"
     scopeNote := "仅识别严格控制的转换，不判断是否准予。"
     externalFacts := ["转换前后的法定地类。"] },
   fun agricultural built => agricultural.and built⟩

theorem construction_iff (a b : FactStatus) :
    construction.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

/-- 对同一地块另查从耕地转至其他类型农用地。 -/
@[legal_model] def controls :
    LegalModel (FactStatus → (FarmUse → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := farmUses.reading.source
     methods := [.literal]
     conclusion := "这一类限从耕地转出，转入其他类型农用地不限于明例。"
     scopeNote := "只判断是否涉及此项管制，不能据此认定违法。"
     externalFacts := ["原为耕地、转入各明列用途或其余非耕地类型农用地的事实。"] },
   fun cultivated changed rest =>
     cultivated.and (farmUses.expected.foldr (fun u acc => (changed u).or acc) rest)⟩

theorem other_farm_iff (c r : FactStatus) (f : FarmUse → FactStatus) :
    controls.expected c f r = .established ↔ c = .established ∧
      (f .forest = .established ∨ f .garden = .established ∨ r = .established) := by
  have hor (a b : FactStatus) : a.or b = .established ↔
      a = .established ∨ b = .established := by cases a <;> cases b <;> decide
  simp [controls, farmUses, FactStatus.and_eq_established_iff, hor]

example : controls.expected .established (fun _ => .negated) .undetermined =
    .undetermined := by decide

/-- 同一省级区域、同一面积单位的期初期末总量。质量是否提高独立核定。 -/
@[legal_model] def preservation : LegalModel (Option (Nat × Nat) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 14, "1"⟩,
        "耕地总量不减少、质量有提高。"⟩
     methods := [.literal]
     conclusion := "总量持平符合不减少，质量持平不满足有提高，二者须同时满足。"
     scopeNote := "只核对省级政府措施所指向的两项目标，不推断逐宗补充义务或履职责任。"
     assumptions := ["面积用共同计量单位精确表示，不取整。"]
     externalFacts := ["同口径总量对及质量提高证据。"] },
   fun areas improved =>
     let quantity : FactStatus := match areas with
       | none => .undetermined
       | some (before, after) => if before ≤ after then .established else .negated
     quantity.and improved⟩

theorem targets_iff (a b : Nat) (q : FactStatus) :
    preservation.expected (some (a,b)) q = .established ↔ a ≤ b ∧ q = .established := by
  change (if a ≤ b then FactStatus.established else .negated).and q = _ ↔ _
  simp [FactStatus.and_eq_established_iff]

theorem area_edges (n : Nat) (q : FactStatus) :
    preservation.expected (some (n,n)) q = q ∧
    preservation.expected (some (n,n+1)) q = q ∧
    preservation.expected (some (n+1,n)) q = .negated ∧
    preservation.expected none q = (if q = .negated then .negated else .undetermined) := by
  cases q <;> simp [preservation, Nat.not_succ_le_self, FactStatus.and]

/-- 第38条第2款的禁止对象。违法性专指该次占地，不用一般建房瑕疵替代。 -/
@[legal_model] def housing : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 38, "2"⟩, "严格禁止违法占用耕地建房"⟩
     methods := [.literal]
     conclusion := "用途为建房、占用耕地及该占用违法须同时证实。"
     scopeNote := "只查行为特征，不判断管理机关是否尽责。"
     externalFacts := ["所查占地的建房用途、是否耕地及占地行为的违法性。"] },
   fun building occupied unlawful => building.and (occupied.and unlawful)⟩

theorem housing_iff (b c u : FactStatus) :
    housing.expected b c u = .established ↔
      b = .established ∧ c = .established ∧ u = .established := by
  cases b <;> cases c <;> cases u <;> decide

/-- 即使确认农用地转为建设用地，仍不能跳过违法性审查。 -/
theorem control_without_illegality_evidence (u : FactStatus) :
    construction.expected .established .established = .established ∧
    housing.expected .established .established u = u := by
  cases u <;> decide

/-- 只问撤并行为是否有任一瑕疵，独立于谁负有布局职责。 -/
@[legal_model] def mergerConduct : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 51, "1"⟩,
        "严禁违背农民意愿、违反法定程序撤并村庄。"⟩
     methods := [.literal]
     conclusion := "意愿和程序分别保护，按任一违反即触及行为禁令核查。"
     scopeNote := "只识别撤并及其瑕疵，不推定禁令的主体范围或责任。"
     externalFacts := ["是否撤并村庄、是否违背农民意愿、是否违反法定程序。"] },
   fun occurrence will procedure => occurrence.and (will.or procedure)⟩

/-- 同一撤并事项。先核主体、地域与撤并事实，再分别试算任一违反与两项俱违。 -/
@[legal_model] def merger :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 51, "1"⟩,
        "县级人民政府和乡镇人民政府应当优化本行政区域内乡村发展布局，按照尊重农民意愿、方便群众生产生活、保持乡村功能和特色的原则，因地制宜安排村庄布局，依法编制村庄规划，分类有序推进村庄建设，严格规范村庄撤并，严禁违背农民意愿、违反法定程序撤并村庄。"⟩
     methods := [.literal]
     conclusion := "尊重意愿与依法办理各有要求。首项按任一违反即触禁，次项对照同时违反的读法。"
     scopeNote := "限县级或乡镇政府在本行政区域撤并村庄，范围不明或不符均不判断。不外推至所有搬迁。"
     externalFacts := ["是否县级或乡镇政府、是否在本行政区域撤并村庄、是否违背农民意愿、是否违反法定程序。"] },
   fun tier localMerger againstWill irregular =>
     if tier.and localMerger = .established then
       (mergerConduct.expected .established againstWill irregular, againstWill.and irregular)
     else (.undetermined, .undetermined)⟩

/-- 将同时违反的对照明确列为反事实，不能据此排除仅有一项瑕疵的撤并。 -/
@[legal_model] def bothRequired :
    LegalModel (Interpretation.Candidate (FactStatus × FactStatus × FactStatus × FactStatus)) :=
  ⟨{ source := merger.reading.source
     methods := [.literal]
     conclusion := "假设顿号要求两项同时违反，用于检验这一额外限制的影响。"
     scopeNote := "仅为对照，不作为现行解释。四项事实及顺序同撤并模型。"
     externalFacts := merger.reading.externalFacts },
   { id := "bothRequired"
     provisionId := "cn_05_060#art51"
     methods := [.literal]
     basis := { kind := .counterfactualOrDraft, sourceTitle := "假设撤并须两项俱违才触禁" }
     status := .counterfactual
     applies := fun (s,m,_,_) => s.and m = .established
     holds := fun (s,m,w,p) => (merger.expected s m w p).2 = .established }⟩

/-- 恰有一项证实、另一项被否定时，两种检验给出相反的确定答案。 -/
theorem merger_difference (s m w p : FactStatus) :
    merger.expected s m w p = (.established, .negated) ↔
      s = .established ∧ m = .established ∧ ((w = .established ∧ p = .negated) ∨
        (p = .established ∧ w = .negated)) := by
  cases s <;> cases m <;> cases w <;> cases p <;> decide

theorem merger_scope (s m w p : FactStatus) (h : s.and m ≠ .established) :
    merger.expected s m w p = (.undetermined, .undetermined) := by
  simp [merger, h]

theorem merger_notice (m w p : FactStatus) :
    mergerConduct.expected m w p = .established ↔
      m = .established ∧ (w = .established ∨ p = .established) := by
  cases m <;> cases w <;> cases p <;> decide

example : bothRequired.expected.isCurrent = false ∧
    ¬ bothRequired.expected.holds (.established, .established, .established, .negated) ∧
    (merger.expected .established .established .established .negated).1 = .established := by
  refine ⟨rfl, ?_, rfl⟩
  change FactStatus.negated ≠ FactStatus.established
  decide

example : merger.expected .established .established .undetermined .negated =
    (.undetermined, .negated) := by decide

/-- 仅列进城落户条款点名的权利。 -/
@[legal_model, legal_non_action] inductive Right where
  | contract  -- 土地承包经营权
  | homestead  -- 宅基地使用权
  | distribution  -- 集体收益分配权
  deriving DecidableEq

@[legal_model] def rights : LegalModel (List Right) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 55, "2"⟩,
        "不得以退出土地承包经营权、宅基地使用权、集体收益分配权等作为农民进城落户的条件"⟩
     methods := [.literal]
     conclusion := "三项均受保护，未列权利是否属于等字范围另核。"
     scopeNote := "仅列进城落户条款点名的权利。" },
   [.contract, .homestead, .distribution]⟩

@[legal_model] def rightsMapping : LegalModel.EnumerationMapping rights where
  entries := [("土地承包经营权", [.contract]),
              ("宅基地使用权", [.homestead]),
              ("集体收益分配权", [.distribution])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 每项事实指要求退出该权利才准落户。实际退出、自愿流转均不能代替附条件的证据。 -/
@[legal_model] def settlement :
    LegalModel (FactStatus → FactStatus → (Right → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := rights.reading.source
     methods := [.literal]
     conclusion := "把退出任何一项受保护权利作为条件即触禁，不要求已经退出。"
     scopeNote := "限县级以上地方人民政府办理农民进城落户。只核退出条件，不判权利转让效力。"
     externalFacts := ["主体和落户事项是否适用、各明列权利是否被附加退出条件、是否另有适用本款的退出条件。"] },
   fun tier farmerEntry demanded other =>
     if tier.and farmerEntry = .established then
       rights.expected.foldr (fun right acc => (demanded right).or acc) other
     else .undetermined⟩

theorem settlement_iff (s m r : FactStatus) (d : Right → FactStatus) :
    settlement.expected s m d r = .established ↔ s = .established ∧ m = .established ∧
      (d .contract = .established ∨ d .homestead = .established ∨
       d .distribution = .established ∨ r = .established) := by
  have hor (a b : FactStatus) : a.or b = .established ↔
      a = .established ∨ b = .established := by cases a <;> cases b <;> decide
  cases s <;> cases m <;> simp [settlement, rights, hor, FactStatus.and]

theorem settlement_scope (s m r : FactStatus) (d : Right → FactStatus) (h : s.and m ≠ .established) :
    settlement.expected s m d r = .undetermined := by simp [settlement, h]

/-- 三项明列都排除后，其他受保护权利的证据仍会改变结果。 -/
theorem residual_rights (r : FactStatus) :
    settlement.expected .established .established (fun _ => .negated) r = r := by cases r <;> decide

example : settlement.expected .established .established
    (fun x => if x = .homestead then .established else .undetermined)
    .undetermined = .established := by decide

/-- 第61条只比较方向。输入为同口径、已通分的两期份额（前期分子、后期分子、公共分母）。
未能精确通分或口径未核时传 none。零分母或超出整体的分子不作比例判断。 -/
@[legal_model] def investment : LegalModel (Option (Nat × Nat × Nat) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 61, "1"⟩,
        "按照国家有关规定调整完善土地使用权出让收入使用范围，提高农业农村投入比例"⟩
     methods := [.literal]
     conclusion := "提高要求后期比例严格大于前期，持平不算提高。"
     scopeNote := "只比较各级政府农业农村投入比例，不确定法定基期、最低比例或重点用途履行情况。"
     assumptions := ["以同一正分母精确表示两期比例，均在零与整体之间，含两端。"]
     externalFacts := ["按适用规定确定可比期间、计算口径及两期份额。"] },
   fun data => match data with
     | none => .undetermined
     | some (a,b,d) =>
       if 0 < d ∧ a ≤ d ∧ b ≤ d then
         if a < b then .established else .negated
       else .undetermined⟩

theorem increase_iff (a b d : Nat) :
    investment.expected (some (a,b,d)) = .established ↔ 0 < d ∧ a < b ∧ b ≤ d := by
  simp [investment]
  split <;> simp <;> omega

theorem invalid_share (a b d : Nat) :
    investment.expected none = .undetermined ∧
    (investment.expected (some (a,b,d)) = .undetermined ↔ d = 0 ∨ d < a ∨ d < b) := by
  simp [investment]
  by_cases h : a < b <;> simp [h] <;> omega

/-- 同一正分母下相差一个分子单位、持平及达到整体后再增一个单位。 -/
theorem share_edges (n d : Nat) (h : n < d) :
    investment.expected (some (n,n+1,d)) = .established ∧
    investment.expected (some (n,n,d)) = .negated ∧
    investment.expected (some (n+1,n,d)) = .negated ∧
    investment.expected (some (d,d,d)) = .negated ∧
    investment.expected (some (d,d+1,d)) = .undetermined := by
  simp [investment, Nat.zero_lt_of_lt h, Nat.le_of_lt h, Nat.succ_le_of_lt h]

/-- 只列本款点名的经营性用途。 -/
@[legal_model, legal_non_action] inductive Use where
  | industry  -- 工业
  | commerce  -- 商业
  deriving DecidableEq

@[legal_model] def uses : LegalModel (List Use) :=
  ⟨{ source := ⟨⟨.registered "cn_05_060", "2021-04-29", 67, "3"⟩,
        "经国土空间规划确定为工业、商业等经营性用途并依法登记的集体经营性建设用地"⟩
     methods := [.literal]
     conclusion := "工业和商业为规划用途的明例，其他经营性用途须另行核定。"
     scopeNote := "只列本款点名的经营性用途。" },
   [.industry, .commerce]⟩

@[legal_model] def usesMapping : LegalModel.EnumerationMapping uses where
  entries := [("工业", [.industry]),
              ("商业", [.commerce])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 查土地所有权人拟交用的同一地块。规划用途和依法登记须指向该地块。 -/
@[legal_model] def parcel :
    LegalModel (FactStatus → (Use → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := uses.reading.source
     methods := [.literal]
     conclusion := "集体经营性建设用地须兼有规划确定的经营性用途及依法登记。"
     scopeNote := "仅核地块条件，不据此推出交易已获准、优先顺序已满足或合同有效。"
     externalFacts := ["地类、国土空间规划是否确定各明列用途或其他经营性用途、是否依法登记。"] },
   fun collective planned other registered =>
     let purpose := uses.expected.foldr (fun u acc => (planned u).or acc) other
     collective.and (purpose.and registered)⟩

theorem parcel_iff (c o r : FactStatus) (p : Use → FactStatus) :
    parcel.expected c p o r = .established ↔ c = .established ∧
      (p .industry = .established ∨ p .commerce = .established ∨ o = .established) ∧
      r = .established := by
  have hor (a b : FactStatus) : a.or b = .established ↔
      a = .established ∨ b = .established := by cases a <;> cases b <;> decide
  simp [parcel, uses, FactStatus.and_eq_established_iff, hor]

theorem registration_needed (p : Use → FactStatus) (o : FactStatus) :
    parcel.expected .established p o .negated = .negated := by
  simp only [parcel]
  generalize uses.expected.foldr (fun u acc => (p u).or acc) o = t
  cases t <;> rfl

example : parcel.expected .established (fun _ => .negated) .undetermined .established =
    .undetermined := by decide

-- 逐条锁定引文位置，避免条号错移而计算结果不变。
example :
    [farmUses.reading.source, construction.reading.source, preservation.reading.source,
     housing.reading.source, mergerConduct.reading.source, merger.reading.source,
     rights.reading.source, investment.reading.source, uses.reading.source].map
      (fun x => (x.provision.article, x.provision.paragraph)) =
    [(14,"1"), (14,"1"), (14,"1"), (38,"2"), (51,"1"), (51,"1"),
     (55,"2"), (61,"1"), (67,"3")] := by rfl

end CnLaw.Semantics.RuralRevitalization.LandUse
