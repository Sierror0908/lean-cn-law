import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专属经济区和大陆架法》第五条第一款、第七条、第九条
1998-06-26 通过、公布并施行（第十六条）。
https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019568.shtml

同一主体、同一作业点分条判断。先看是否触发，再核查各条明列的要求。
作业点可同时涉及专属经济区和大陆架。跨地点项目须分别输入，不能拼接事实。
-/

namespace CnLaw.Semantics.EEZContinentalShelf
open CnLaw CnLaw.Organization

/-- 各条共用的主体范围。其他主体仅排除本专题的触发依据。 -/
@[legal_model] inductive Actor where
  | internationalOrganization
  | foreignOrganization
  | foreignIndividual
  | other
  | unknown
  deriving DecidableEq

@[legal_model] def covered : Actor → FactStatus
  | .internationalOrganization | .foreignOrganization | .foreignIndividual => .established
  | .other => .negated
  | .unknown => .undetermined

/-- 区域指本次活动所涉的中国海域或资源所属区域。进入事实单独核定。
勘查、开发均专指自然资源，钻探包括非资源目的。 -/
@[legal_model] structure Facts where
  actor : Actor
  entersEEZ : FactStatus
  fishing : FactStatus
  eez : FactStatus
  shelf : FactStatus
  exploring : FactStatus
  developing : FactStatus
  drilling : FactStatus
  marineScience : FactStatus

/-- 每条分别输入覆盖该项活动的主管机关批准及守法情况。
条约、协定一栏表示全部适用要求的履行情况，适用范围不明时保留未定。 -/
@[legal_model] structure Evidence where
  approved : FactStatus
  domesticCompliance : FactStatus
  treatyCompliance : FactStatus

/-- 未触发、触发待定与已触发后的履行状态分开，未触发不授予许可。 -/
@[legal_model] inductive Review where
  | outside
  | unresolved
  | required (satisfied : FactStatus)
  deriving DecidableEq

@[legal_model] def review (trigger conditions : FactStatus) : Review :=
  match trigger with
  | .negated => .outside
  | .undetermined => .unresolved
  | .established => .required conditions

@[legal_source] def art5 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_032", "1998-06-26", ⟨5, 0⟩, "1"⟩
  quotation := "任何国际组织、外国的组织或者个人进入中华人民共和国的专属经济区从事渔业活动，必须经中华人民共和国主管机关批准，并遵守中华人民共和国的法律、法规及中华人民共和国与有关国家签订的条约、协定。"

@[legal_model] def fishery (f : Facts) (e : Evidence) : Review :=
  review ((covered f.actor).and (f.entersEEZ.and f.fishing))
    ((e.approved.and e.domesticCompliance).and e.treatyCompliance)

@[legal_model] def fisheryModel : LegalModel (Facts → Evidence → Review) :=
  ⟨{ source := art5
     methods := [.literal]
     conclusion := "进入专属经济区从事渔业活动还须遵守中国与有关国家签订的条约、协定。主管机关批准与遵守中国法律、法规须并行满足。"
     scopeNote := "限国际组织、外国组织及外国个人，仅核对本款明列要求，不推定整体合法性。"
     assumptions := ["按同一作业点独立核查各活动，主体中的外国修饰组织和个人。"]
     externalFacts := ["主体身份、区域、主管机关批准范围及守法情况", "进入事实、渔业活动及相关条约和协定的适用与履行"] },
   fishery⟩

@[legal_source] def art7 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_032", "1998-06-26", ⟨7, 0⟩, "1"⟩
  quotation := "任何国际组织、外国的组织或者个人对中华人民共和国的专属经济区和大陆架的自然资源进行勘查、开发活动或者在中华人民共和国的大陆架上为任何目的进行钻探，必须经中华人民共和国主管机关批准，并遵守中华人民共和国的法律、法规。"

@[legal_model] def resources (f : Facts) (e : Evidence) : Review :=
  let useResources := (f.eez.or f.shelf).and (f.exploring.or f.developing)
  review ((covered f.actor).and (useResources.or (f.shelf.and f.drilling)))
    (e.approved.and e.domesticCompliance)

@[legal_model] def resourcesModel : LegalModel (Facts → Evidence → Review) :=
  ⟨{ source := art7
     methods := [.literal]
     conclusion := "任一区域的自然资源勘查或开发均可触发。大陆架钻探另成一支，不限目的。主管机关批准与遵守中国法律、法规须并行满足。"
     scopeNote := "限国际组织、外国组织及外国个人，仅核对本条明列要求，不推定整体合法性。"
     assumptions := ["按同一作业点独立核查各活动，主体中的外国修饰组织和个人。"]
     externalFacts := ["主体身份、区域、主管机关批准范围及守法情况", "资源归属、勘查、开发和钻探事实"] },
   resources⟩

@[legal_source] def art9 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_032", "1998-06-26", ⟨9, 0⟩, "1"⟩
  quotation := "任何国际组织、外国的组织或者个人在中华人民共和国的专属经济区和大陆架进行海洋科学研究，必须经中华人民共和国主管机关批准，并遵守中华人民共和国的法律、法规。"

@[legal_model] def research (f : Facts) (e : Evidence) : Review :=
  review ((covered f.actor).and ((f.eez.or f.shelf).and f.marineScience))
    (e.approved.and e.domesticCompliance)

@[legal_model] def researchModel : LegalModel (Facts → Evidence → Review) :=
  ⟨{ source := art9
     methods := [.literal]
     conclusion := "在任一区域进行海洋科学研究即可触发，不要求同时开发资源。主管机关批准与遵守中国法律、法规须并行满足。"
     scopeNote := "限国际组织、外国组织及外国个人，仅核对本条明列要求，不推定整体合法性。"
     assumptions := ["按同一作业点独立核查各活动，主体中的外国修饰组织和个人。"]
     externalFacts := ["主体身份、区域、主管机关批准范围及守法情况", "海洋科学研究的定性"] },
   research⟩

/-- 三条的主体列举相同，保留身份未核定的情形。 -/
@[legal_model] def actorModel : LegalModel (Actor → FactStatus) :=
  ⟨{ source := art5
     methods := [.literal]
     conclusion := "列举主体包括国际组织、外国组织和外国个人。"
     supporting := [⟨art7, .relatedProvision, "资源活动和钻探的主体范围。"⟩,
                    ⟨art9, .relatedProvision, "海洋科研的主体范围。"⟩]
     scopeNote := "限本法三条，不推断其他主体在其他规定下的义务。"
     assumptions := ["将外国的理解为同时限定组织和个人。"]
     externalFacts := ["组织性质、个人国籍及身份认定"] },
   covered⟩

@[legal_model] def reviewModel : LegalModel (FactStatus → FactStatus → Review) :=
  ⟨{ source := art5
     methods := [.literal]
     conclusion := "必须经批准并守法分别涉及义务的触发与履行，未履行不能消灭触发依据。"
     supporting := [⟨art7, .relatedProvision, "资源活动和钻探的批准及守法要求。"⟩,
                    ⟨art9, .relatedProvision, "海洋科研的批准及守法要求。"⟩]
     scopeNote := "只判断各条所列义务，不判断处罚。"
     assumptions := ["触发依据未定时暂不评价履行。"]
     externalFacts := ["各条触发事实和履行证据"] },
   review⟩

private theorem either_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

private theorem required_iff (t c s : FactStatus) :
    review t c = .required s ↔ t = .established ∧ c = s := by
  cases t <;> simp [review]

/-- 即使批准材料齐全，触发事实待核也不能据此给出履行结论。 -/
theorem review_bounds (t c : FactStatus) :
    (review t c = .outside ↔ t = .negated) ∧
    (review t c = .unresolved ↔ t = .undetermined) := by
  cases t <;> simp [review]

theorem actor_iff (a : Actor) :
    covered a = .established ↔
      a = .internationalOrganization ∨ a = .foreignOrganization ∨ a = .foreignIndividual := by
  cases a <;> decide

/-- 仅获批准且遵守国内法，尚不足以证明第五条第一款的全部要求均满足。 -/
theorem fishery_satisfied_iff (f : Facts) (e : Evidence) :
    fishery f e = .required .established ↔
      covered f.actor = .established ∧ f.entersEEZ = .established ∧
      f.fishing = .established ∧ e.approved = .established ∧
      e.domesticCompliance = .established ∧ e.treatyCompliance = .established := by
  simp only [fishery, required_iff, FactStatus.and_eq_established_iff, and_assoc]

/-- 第七条的两条路径可独立成立，保留包括未定在内的全部履行结果。 -/
theorem resources_required_iff (f : Facts) (e : Evidence) (s : FactStatus) :
    resources f e = .required s ↔
      covered f.actor = .established ∧
      (((f.eez = .established ∨ f.shelf = .established) ∧
        (f.exploring = .established ∨ f.developing = .established)) ∨
        (f.shelf = .established ∧ f.drilling = .established)) ∧
      e.approved.and e.domesticCompliance = s := by
  simp only [resources, required_iff, FactStatus.and_eq_established_iff,
    either_established, and_assoc]

/-- 任一适用区域即可。科研的明列要求不以渔业条约履行状态为条件。 -/
theorem research_satisfied_iff (f : Facts) (e : Evidence) :
    research f e = .required .established ↔
      covered f.actor = .established ∧
      (f.eez = .established ∨ f.shelf = .established) ∧
      f.marineScience = .established ∧ e.approved = .established ∧
      e.domesticCompliance = .established := by
  simp only [research, required_iff, FactStatus.and_eq_established_iff,
    either_established, and_assoc]

/-- 大陆架科研钻探同时触发两条。各自的批准范围与履行情况分别核查。 -/
theorem scientific_drilling (f : Facts) (d r : Evidence)
    (a : covered f.actor = .established) (h : f.shelf = .established)
    (hd : f.drilling = .established) (hr : f.marineScience = .established) :
    resources f d = .required (d.approved.and d.domesticCompliance) ∧
    research f r = .required (r.approved.and r.domesticCompliance) := by
  rw [resources_required_iff, research, required_iff]
  exact ⟨⟨a, Or.inr ⟨h, hd⟩, rfl⟩,
    ⟨(FactStatus.and_eq_established_iff ..).2 ⟨a,
      (FactStatus.and_eq_established_iff ..).2
        ⟨(either_established ..).2 (Or.inr h), hr⟩⟩, rfl⟩⟩

/- 合成对照。其余事实保持不变，分别调整条约履行、区域、批准或主体。 -/
section
open FactStatus

example : let f : Facts := ⟨.foreignIndividual, established, established, established,
    negated, negated, negated, negated, negated⟩
  fishery f ⟨established, established, negated⟩ = .required negated ∧
  fishery f ⟨established, established, undetermined⟩ = .required undetermined ∧
  fishery f ⟨established, established, established⟩ = .required established ∧
  fishery { f with entersEEZ := negated } ⟨established, established, established⟩ =
    .outside := by decide

example : let f : Facts := ⟨.internationalOrganization, negated, negated, negated,
    established, negated, negated, established, established⟩
  let e : Evidence := ⟨established, established, undetermined⟩
  resources f e = .required established ∧
  resources { f with shelf := negated } e = .outside ∧
  resources { f with shelf := undetermined } e = .unresolved ∧
  research f { e with approved := negated } = .required negated ∧
  research { f with actor := .other } e = .outside ∧
  research { f with actor := .unknown } e = .unresolved := by decide

end
end CnLaw.Semantics.EEZContinentalShelf
