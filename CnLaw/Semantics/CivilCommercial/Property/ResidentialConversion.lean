import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 住宅改为经营性用房时哪些业主须同意？

《中华人民共和国民法典》第279条（2020年5月28日通过）及
《最高人民法院关于审理建筑物区分所有权纠纷案件适用法律若干问题的解释》
第10、11条（2020年12月23日修正），上述文本自2021年1月1日起施行。
时间效力另核。限业主将住宅改为经营性用房这一情形。第278条共同决定
的面积、人数多数表决门槛不用于替代这里的一致同意。
-/

namespace CnLaw.Semantics.ResidentialConversion

open CnLaw CnLaw.Organization

/-! ## 解释第11条 利害关系及举证 -/

/-- 输入是同一建筑区划内、转换业主以外的业主。是否同栋、是否主张利害关系、
不利影响是否已证明分别判断。两项输出依次为本条认定依据和栋外举证要求。 -/
@[legal_model] def interest : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 11, "1"⟩
                 quotation := "业主将住宅改变为经营性用房，本栋建筑物内的其他业主，应当认定为民法典第二百七十九条所称“有利害关系的业主”。建筑区划内，本栋建筑物之外的业主，主张与自己有利害关系的，应证明其房屋价值、生活质量受到或者可能受到不利影响。" }
     methods := [.literal]
     conclusion := "本栋其他业主直接认定。区划内其他楼栋业主自行主张时负举证责任，已经或可能遭受不利影响均可进入证明评价。"
     scopeNote := "本条路径未获证明时身份待核，不代替其他证据的综合判断。证明对象为房屋价值、生活质量受到或可能受到的不利影响，是否已足够证明由外部核定。"
     externalFacts := ["是否本栋其他业主、本人是否提出主张、对不利影响的举证评价。"] },
   fun same claim proof =>
     (if same = .established ∨ (claim = .established ∧ proof = .established) then
       .established else .undetermined, same.not.and claim)⟩

theorem interest_iff (s c p : FactStatus) :
    ((interest.expected s c p).1 = .established ↔
      s = .established ∨ c = .established ∧ p = .established) ∧
    (interest.expected s c p).1 ≠ .negated ∧
    ((interest.expected s c p).2 = .established ↔ s = .negated ∧ c = .established) ∧
    ((interest.expected s c p).2 = .negated ↔ s = .established ∨ c = .negated) := by
  cases s <;> cases c <;> cases p <;> decide

theorem same_building (claim proof : FactStatus) :
    interest.expected .established claim proof = (.established, .negated) := by
  cases claim <;> cases proof <;> decide

theorem outside_proof (proof : FactStatus) :
    interest.expected .negated .established proof = (proof.or .undetermined, .established) := by
  cases proof <;> decide

/-! ## 民法典第279条 一致同意和其他规范约束 -/

/-- 身份及同意均须就同一业主认定。某一举证路径不成立不等于已确认没有利害关系。 -/
@[legal_model] structure Owner where
  interested : FactStatus
  consents : FactStatus

/-- 完整性尚未经核实或名册为空时不自动认定一致同意。
但一名已核明有利害关系且不同意的业主即足以排除一致同意。 -/
@[legal_model] def unanimity (complete : Bool) (owners : List Owner) : FactStatus :=
  let coverage := if complete && !owners.isEmpty then FactStatus.established else .undetermined
  coverage.and (FactStatus.all (owners.map fun o => o.interested.not.or o.consents))

/-- 栋外主张未获证明，且未同意。即使名册完整也不能把该业主排除后得出一致同意。 -/
theorem unproven_interest (p : FactStatus) (h : p ≠ .established) :
    unanimity true [⟨(interest.expected .negated .established p).1, .negated⟩] =
      .undetermined := by
  cases p <;> first | contradiction | decide

/-- 分别返回一致同意及本条全部条件。传入实际遵守法律、法规、管理规约的评价。 -/
@[legal_model] def conditions : LegalModel
    (Bool → List Owner → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 279, "1"⟩
                 quotation := "业主不得违反法律、法规以及管理规约，将住宅改变为经营性用房。业主将住宅改变为经营性用房的，除遵守法律、法规以及管理规约外，应当经有利害关系的业主一致同意。" }
     methods := [.literal, .systematic]
     conclusion := "每名有利害关系的业主均须同意。此外须遵守法律、法规和管理规约，任一违反均不能用一致同意补足。"
     scopeNote := "核验第279条条件，不代替其他行政审批。只有名册完整、非空时才出具肯定的一致同意结论。"
     supporting := [{ source := interest.reading.source, role := .authoritativeInterpretation
                      scopeNote := "逐人核实利害关系，不能只统计提交同意意见的人。" }]
     assumptions := ["名册完整性是核证条件。空名册不对无人享有利害关系时的法律效果作肯定或否定推断。"]
     externalFacts := ["名册及完整性、各人利害关系与有效同意、法律法规和管理规约遵守情况。"] },
   fun complete owners law regulation covenant =>
     let yes := unanimity complete owners
     (yes, yes.and (law.and (regulation.and covenant)))⟩

theorem unanimity_iff (complete : Bool) (owners : List Owner) :
    unanimity complete owners = .established ↔
      (complete = true ∧ owners ≠ []) ∧
      ∀ o ∈ owners, o.interested = .negated ∨ o.consents = .established := by
  simp [unanimity, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem opposition_iff (complete : Bool) (owners : List Owner) :
    unanimity complete owners = .negated ↔
      ∃ o ∈ owners, o.interested = .established ∧ o.consents = .negated := by
  simp [unanimity, FactStatus.and_eq_negated_iff, FactStatus.all_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]
  split <;> simp

theorem empty_roll (complete : Bool) : unanimity complete [] = .undetermined := by
  cases complete <;> decide

theorem incomplete_without_opposition (owners : List Owner)
    (h : ¬ ∃ o ∈ owners, o.interested = .established ∧ o.consents = .negated) :
    unanimity false owners = .undetermined := by
  simp [FactStatus.eq_undetermined_iff_not_established_and_not_negated, unanimity_iff,
    opposition_iff, h]

theorem conditions_iff (complete : Bool) (owners : List Owner) (l r c : FactStatus) :
    (conditions.expected complete owners l r c).1 = unanimity complete owners ∧
    ((conditions.expected complete owners l r c).2 = .established ↔
      unanimity complete owners = .established ∧ l = .established ∧ r = .established ∧
      c = .established) ∧
    ((conditions.expected complete owners l r c).2 = .negated ↔
      unanimity complete owners = .negated ∨ l = .negated ∨ r = .negated ∨ c = .negated) := by
  simp only [conditions, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

theorem covenant_still_binds :
    conditions.expected true [⟨.established, .established⟩] .established .established .negated =
      (.established, .negated) := by decide

/-! ## 解释第10条 特定救济与多数同意抗辩 -/

/-- 对排除妨害、消除危险、恢复原状或赔偿损失中的每项请求独立调用。
第一项为本款支持事由，第二项为不支持以多数同意抗辩的事由。 -/
@[legal_model] def remedies : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 10, "1"⟩
                 quotation := "业主将住宅改变为经营性用房，未依据民法典第二百七十九条的规定经有利害关系的业主一致同意，有利害关系的业主请求排除妨害、消除危险、恢复原状或者赔偿损失的，人民法院应予支持。" }
     methods := [.literal, .systematic]
     conclusion := "未获一致同意时支持利害关系业主的列明请求。以多数同意代替一致同意的抗辩不获支持。"
     scopeNote := "只就已经发生的住宅改经营性用房核对请求和抗辩。不从缺证推定未经同意，也不计算损害额。"
     supporting := [{ source := { provision := ⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 10, "2"⟩
                                  quotation := "将住宅改变为经营性用房的业主以多数有利害关系的业主同意其行为进行抗辩的，人民法院不予支持。" }
                      role := .relatedProvision
                      scopeNote := "单独排除多数同意抗辩。" },
                    { source := conditions.reading.source, role := .relatedProvision
                      scopeNote := "仅取第一项一致同意，不能以违反管理规约代替欠缺一致同意。" }]
     externalFacts := ["一致同意状态、请求人利害关系、是否提出本项列明请求、转换业主是否以多数同意抗辩。"] },
   fun unanimous claimant requested majorityDefence =>
     (unanimous.not.and (claimant.and requested), majorityDefence)⟩

theorem remedies_iff (u i q m : FactStatus) :
    ((remedies.expected u i q m).1 = .established ↔
      u = .negated ∧ i = .established ∧ q = .established) ∧
    ((remedies.expected u i q m).1 = .negated ↔
      u = .established ∨ i = .negated ∨ q = .negated) ∧
    (remedies.expected u i q m).2 = m := by
  simp only [remedies, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 本栋一人明确反对，无论其余业主如何表态，均能排除一致同意。 -/
theorem one_dissenter (rest : List Owner) (complete : Bool) :
    remedies.expected (unanimity complete (⟨.established, .negated⟩ :: rest))
      .established .established .established = (.established, .established) := by
  have h := (opposition_iff complete (⟨.established, .negated⟩ :: rest)).2
    ⟨_, List.mem_cons_self, rfl, rfl⟩
  rw [h]
  rfl

theorem missing_consent :
    remedies.expected (unanimity true [⟨.established, .undetermined⟩])
      .established .established .established = (.undetermined, .established) := by decide

theorem provision_locations :
    conditions.provision = ⟨.registered "cn_03_001", "2020-05-28", .ordinary 279, "1"⟩ ∧
    [interest.provision, remedies.provision].map (fun p => (p.article, p.paragraph)) =
      [(.ordinary 11, "1"), (.ordinary 10, "1")] ∧
    remedies.supporting.map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(.ordinary 10, "2"), (.ordinary 279, "1")] := by decide

end CnLaw.Semantics.ResidentialConversion
