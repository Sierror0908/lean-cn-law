import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国畜牧法》遗传资源审批、养殖场管理与市场选址
2022-10-30 修订，2023-03-01 施行。逐条对照市场监管总局公布文本：
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_a0ccfd3dfa904c05833fbf9733c0f62d.html

第13、15–17条按同一资源和同一时点核查。第39–41、50、62条分别核查
一场、一项生产行为或一个候选场址。各项只回答注明的条件或义务，
不认定批准效力或处罚。事实有矛盾时该事实填未定，不以缺证代替否定。
-/

namespace CnLaw.Semantics.AnimalHusbandry.ResourcesAndFarms
open CnLaw CnLaw.Organization

/-! ## 两级保护名录与鉴定前的临时保护 -/

/-- 两项分别检查国家级和省级名录的制定、调整与公布程序。 -/
@[legal_model] def registers :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2022-10-30"⟩ 13 "2" "省、自治区、直辖市人民政府农业农村主管部门根据全国畜禽遗传资源保护和利用规划及本行政区域内的畜禽遗传资源状况，制定、调整并公布省级畜禽遗传资源保护名录，并报国务院农业农村主管部门备案，加强对地方畜禽遗传资源的保护。"
     supporting := [⟨.inEdition ⟨"cn_05_037", "2022-10-30"⟩ 13 "1" "国务院农业农村主管部门根据畜禽遗传资源分布状况，制定全国畜禽遗传资源保护和利用规划，制定、调整并公布国家级畜禽遗传资源保护名录，对原产我国的珍贵、稀有、濒危的畜禽遗传资源实行重点保护。",
       .relatedProvision, "区分国家级名录的制定依据和省级名录的报备。"⟩]
     methods := [.literal]
     conclusion := "国家级名录依据资源分布。省级名录须兼顾全国规划和辖区资源状况，并报国务院农业农村主管部门备案。"
     scopeNote := "只核名录程序，不从报备情况推断个别品种是否在册。"
     externalFacts := ["国务院农业农村主管部门制定或调整国家级名录时依据资源分布、已公布该名录。",
       "省级农业农村主管部门制定或调整时符合全国规划、依据当地状况并公布、向法定部门报备。"] },
   fun distribution published plan localPublication filed =>
     (distribution.and published, FactStatus.all [plan, localPublication, filed])⟩

theorem register_steps (d n p l f : FactStatus) :
    registers.expected d n p l f = (.established, .established) ↔
      (d = .established ∧ n = .established) ∧
      p = .established ∧ l = .established ∧ f = .established := by
  simp [registers, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 返回鉴定前保护义务是否触发，以及已触发且有步骤未落实的判断。 -/
@[legal_model] def interim :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := registers.reading.source.atPosition 15 "1" "新发现的畜禽遗传资源在国家畜禽遗传资源委员会鉴定前，省、自治区、直辖市人民政府农业农村主管部门应当制定保护方案，采取临时保护措施，并报国务院农业农村主管部门备案。"
     methods := [.literal]
     conclusion := "新发现且尚未经委员会鉴定即触发，制定方案、临时措施与报备缺一不可。"
     scopeNote := "只查省级农业农村主管部门当下的保护义务。"
     externalFacts := ["新发现、国家畜禽遗传资源委员会已鉴定、已制定方案、已采取临时措施、已报国务院农业农村主管部门备案。"] },
   fun fresh identified plan measures filed =>
     let duty := fresh.and identified.not
     (duty, duty.and (FactStatus.all [plan, measures, filed]).not)⟩

theorem interim_omission (p m f : FactStatus) :
    (interim.expected .established .negated p m f).2 = .established ↔
      p = .negated ∨ m = .negated ∨ f = .negated := by
  cases p <;> cases m <;> cases f <;> decide

/-! ## 引进、输出与合作。各程序事实按同一申请的先后关系取证。 -/

/-- 只审查引进的通常路径。特别规定是否适用与特别机关的权限分开。 -/
@[legal_model] def inbound :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := registers.reading.source.atPosition 16 "1" "从境外引进畜禽遗传资源的，应当向省、自治区、直辖市人民政府农业农村主管部门提出申请；受理申请的农业农村主管部门经审核，报国务院农业农村主管部门经评估论证后批准；但是国务院对批准机关另有规定的除外。经批准的，依照《中华人民共和国进出境动植物检疫法》的规定办理相关手续并实施检疫。"
     methods := [.literal]
     conclusion := "仅在确认国务院未另定批准机关时，核对省级申请、审核上报、国务院农业农村主管部门评估论证后批准。"
     scopeNote := "特别路径或适用性不明时不据通常程序下结论。后续步骤指沿同一程序完成的步骤，与明确缺失的前序冲突则待定。批准后的检疫另查。"
     externalFacts := ["另定批准机关、省级农业农村主管部门收到申请、受理部门审核后上报、国务院农业农村主管部门沿上述审核上报程序经评估论证后批准。"] },
   fun special applied reviewed assessedApproval =>
     if special ≠ .negated then .undetermined
     else if applied = .negated ∧ (reviewed = .established ∨ assessedApproval = .established)
          then .undetermined
     else if reviewed = .negated ∧ assessedApproval = .established then .undetermined
     else FactStatus.all [applied, reviewed, assessedApproval]⟩

theorem ordinary_import (s a r c : FactStatus) :
    inbound.expected s a r c = .established ↔
      s = .negated ∧ a = .established ∧ r = .established ∧ c = .established := by
  cases s <;> cases a <;> cases r <;> cases c <;> decide

theorem other_authority (s a r c : FactStatus) (h : s ≠ .negated) :
    inbound.expected s a r c = .undetermined := by simp [inbound, h]

/-- 两个独立问题：名录审批是否触发，输出检疫是否触发。 -/
@[legal_model] def outbound :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := registers.reading.source.atPosition 17 "1" "国家对畜禽遗传资源享有主权。向境外输出或者在境内与境外机构、个人合作研究利用列入保护名录的畜禽遗传资源的，应当向省、自治区、直辖市人民政府农业农村主管部门提出申请，同时提出国家共享惠益的方案；受理申请的农业农村主管部门经审核，报国务院农业农村主管部门批准。"
     supporting := [⟨registers.reading.source.atPosition 17 "2" "向境外输出畜禽遗传资源的，还应当依照《中华人民共和国进出境动植物检疫法》的规定办理相关手续并实施检疫。",
       .relatedProvision, "输出检疫的对象未限定在保护名录内。"⟩]
     methods := [.literal]
     conclusion := "列入保护名录共同限定输出与境内对外合作研究利用。检疫另由输出触发。"
     scopeNote := "只判断本条前两款义务，未触发不表示准许输出。"
     externalFacts := ["属于适用的保护名录、向境外输出、在境内与境外机构或个人合作研究利用。"] },
   fun listed abroad domesticCoop => (listed.and (abroad.or domesticCoop), abroad)⟩

theorem listed_routes (l e c : FactStatus) :
    (outbound.expected l e c).1 = .established ↔
      l = .established ∧ (e = .established ∨ c = .established) := by
  cases l <;> cases e <;> cases c <;> decide

theorem unlisted_export (c : FactStatus) :
    outbound.expected .negated .established c = (.negated, .established) := by
  cases c <;> rfl

/-- 第17条第1款的手续核查，与禁止事由独立。 -/
@[legal_model] def benefitProcedure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := outbound.reading.source
     methods := [.literal]
     conclusion := "申请时须同时提出国家共享惠益方案，省级受理部门审核上报后由国务院农业农村主管部门批准。"
     scopeNote := "核对一件名录内输出或境内合作的手续，不以手续替代鉴定。"
     externalFacts := ["向省级农业农村主管部门申请、同时交方案、审核后上报、沿上述审核上报程序获法定中央部门批准。"] },
   fun applied simultaneous reviewed approved =>
     if applied = .negated ∧
         (simultaneous = .established ∨ reviewed = .established ∨ approved = .established)
       then .undetermined
     else if reviewed = .negated ∧ approved = .established then .undetermined
     else FactStatus.all [applied, simultaneous, reviewed, approved]⟩

theorem benefit_steps (a b r c : FactStatus) :
    benefitProcedure.expected a b r c = .established ↔
      a = .established ∧ b = .established ∧ r = .established ∧ c = .established := by
  cases a <;> cases b <;> cases r <;> cases c <;> decide

theorem inconsistent_sequence (a b : FactStatus) :
    inbound.expected .negated a .negated .established = .undetermined ∧
    benefitProcedure.expected a b .negated .established = .undetermined := by
  cases a <;> cases b <;> decide

example : benefitProcedure.expected .established .negated .established .established =
    .negated := by decide

@[legal_model] def preIdentificationBan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := registers.reading.source.atPosition 17 "3" "新发现的畜禽遗传资源在国家畜禽遗传资源委员会鉴定前，不得向境外输出，不得与境外机构、个人合作研究利用。"
     supporting := [⟨interim.reading.source, .relatedProvision, "两条以同一鉴定事实划界。"⟩]
     methods := [.literal]
     conclusion := "新发现资源鉴定前的禁令不以列名或未获批准为条件，合作禁令未限定在境内。"
     scopeNote := "仅核本款禁令，不从已鉴定推出可输出。"
     externalFacts := ["新发现、委员会已鉴定、向境外输出、与境外机构或个人合作研究利用。"] },
   fun fresh identified abroad coop => (fresh.and identified.not).and (abroad.or coop)⟩

theorem protection_and_ban (n i e c p m f : FactStatus) :
    preIdentificationBan.expected n i e c = .established ↔
      (interim.expected n i p m f).1 = .established ∧
        (e = .established ∨ c = .established) := by
  simp only [preIdentificationBan, interim, FactStatus.and_eq_established_iff]
  cases e <;> cases c <;> simp [FactStatus.or]

example : preIdentificationBan.expected .established .undetermined .established .negated =
    .undetermined := by decide

/-! ## 第39条 养殖场条件 -/

@[legal_model, legal_non_action] inductive FarmCondition where
  /-- 有与其饲养规模相适应的生产场所和配套的生产设施。 -/
  | premises
  /-- 有为其服务的畜牧兽医技术人员。 -/
  | personnel
  /-- 具备法律、行政法规和国务院农业农村主管部门规定的防疫条件。 -/
  | prevention
  /-- 有与畜禽粪污无害化处理和资源化利用相适应的设施设备。 -/
  | waste
  /-- 法律、行政法规规定的其他条件。 -/
  | other
  deriving DecidableEq, Repr

@[legal_model] def facilitiesItems : LegalModel (List FarmCondition) :=
  ⟨{ source := registers.reading.source.atPosition 39 "1" "畜禽养殖场应当具备下列条件："
     supporting := [
       ⟨registers.reading.source.atPosition 39 "1.1" "（一）有与其饲养规模相适应的生产场所和配套的生产设施；",
        .relatedProvision, "第1项整体核定。"⟩,
       ⟨registers.reading.source.atPosition 39 "1.2" "（二）有为其服务的畜牧兽医技术人员；",
        .relatedProvision, "第2项整体核定。"⟩,
       ⟨registers.reading.source.atPosition 39 "1.3" "（三）具备法律、行政法规和国务院农业农村主管部门规定的防疫条件；",
        .relatedProvision, "第3项整体核定。"⟩,
       ⟨registers.reading.source.atPosition 39 "1.4" "（四）有与畜禽粪污无害化处理和资源化利用相适应的设施设备；",
        .relatedProvision, "第4项整体核定。"⟩,
       ⟨registers.reading.source.atPosition 39 "1.5" "（五）法律、行政法规规定的其他条件。",
        .relatedProvision, "第5项整体核定。"⟩]
     methods := [.literal]
     conclusion := "逐项累计核查，最后一项须另查适用规定。"
     scopeNote := "只列养殖场条件，复合项按整项取证。" },
   [.premises, .personnel, .prevention, .waste, .other]⟩

@[legal_model] def facilitiesTerms : LegalModel.EnumerationMapping facilitiesItems where
  entries :=
      [("有与其饲养规模相适应的生产场所和配套的生产设施", [.premises]),
       ("有为其服务的畜牧兽医技术人员", [.personnel]),
       ("具备法律、行政法规和国务院农业农村主管部门规定的防疫条件", [.prevention]),
       ("有与畜禽粪污无害化处理和资源化利用相适应的设施设备", [.waste]),
       ("法律、行政法规规定的其他条件", [.other])]

@[legal_model] def facilities :
    LegalModel (FactStatus → (FarmCondition → FactStatus) → FactStatus) :=
  ⟨{ facilitiesItems.reading with
     conclusion := "须确认属于畜禽养殖场，全部项目满足才确认齐备。"
     externalFacts := ["养殖场身份，各项是否完整满足。兜底项须核实全部适用要求或确认无追加要求。"] },
   fun farm check =>
     if farm = .established then FactStatus.all (facilitiesItems.expected.map check)
     else .undetermined⟩

theorem facilities_complete (farm : FactStatus) (check : FarmCondition → FactStatus) :
    facilities.expected farm check = .established ↔
      farm = .established ∧ ∀ i, check i = .established := by
  cases farm <;> simp [facilities, FactStatus.all_eq_established_iff]
  constructor
  · intro h i
    apply h
    cases i <;> simp [facilitiesItems]
  · intro h i _
    exact h i

/-! ## 第41条 养殖档案内容 -/

@[legal_model, legal_non_action] inductive RecordGroup where
  /-- 畜禽的品种、数量、繁殖记录、标识情况、来源和进出场日期。 -/
  | stock
  /-- 饲料、饲料添加剂、兽药等投入品的来源、名称、使用对象、时间和用量。 -/
  | inputs
  /-- 检疫、免疫、消毒情况。 -/
  | health
  /-- 畜禽发病、死亡和无害化处理情况。 -/
  | losses
  /-- 畜禽粪污收集、储存、无害化处理和资源化利用情况。 -/
  | waste
  /-- 国务院农业农村主管部门规定的其他内容。 -/
  | other
  deriving DecidableEq, Repr

@[legal_model] def recordsItems : LegalModel (List RecordGroup) :=
  ⟨{ source := registers.reading.source.atPosition 41 "1" "畜禽养殖场应当建立养殖档案，载明下列内容："
     supporting := [
       ⟨registers.reading.source.atPosition 41 "1.1" "（一）畜禽的品种、数量、繁殖记录、标识情况、来源和进出场日期；",
        .relatedProvision, "第1项整体核定。"⟩,
       ⟨registers.reading.source.atPosition 41 "1.2" "（二）饲料、饲料添加剂、兽药等投入品的来源、名称、使用对象、时间和用量；",
        .relatedProvision, "第2项整体核定。"⟩,
       ⟨registers.reading.source.atPosition 41 "1.3" "（三）检疫、免疫、消毒情况；",
        .relatedProvision, "第3项整体核定。"⟩,
       ⟨registers.reading.source.atPosition 41 "1.4" "（四）畜禽发病、死亡和无害化处理情况；",
        .relatedProvision, "第4项整体核定。"⟩,
       ⟨registers.reading.source.atPosition 41 "1.5" "（五）畜禽粪污收集、储存、无害化处理和资源化利用情况；",
        .relatedProvision, "第5项整体核定。"⟩,
       ⟨registers.reading.source.atPosition 41 "1.6" "（六）国务院农业农村主管部门规定的其他内容。",
        .relatedProvision, "第6项整体核定。"⟩]
     methods := [.literal]
     conclusion := "逐项累计核查，最后一项须另查适用规定。"
     scopeNote := "只列养殖档案内容，复合项按整项取证。" },
   [.stock, .inputs, .health, .losses, .waste, .other]⟩

@[legal_model] def recordsTerms : LegalModel.EnumerationMapping recordsItems where
  entries :=
      [("畜禽的品种、数量、繁殖记录、标识情况、来源和进出场日期", [.stock]),
       ("饲料、饲料添加剂、兽药等投入品的来源、名称、使用对象、时间和用量", [.inputs]),
       ("检疫、免疫、消毒情况", [.health]),
       ("畜禽发病、死亡和无害化处理情况", [.losses]),
       ("畜禽粪污收集、储存、无害化处理和资源化利用情况", [.waste]),
       ("国务院农业农村主管部门规定的其他内容", [.other])]

@[legal_model] def records :
    LegalModel (FactStatus → (RecordGroup → FactStatus) → FactStatus) :=
  ⟨{ recordsItems.reading with
     conclusion := "须确认属于畜禽养殖场，全部项目满足才确认齐备。"
     externalFacts := ["养殖场身份，各项是否完整满足。兜底项须核实全部适用要求或确认无追加要求。"] },
   fun farm check =>
     if farm = .established then FactStatus.all (recordsItems.expected.map check)
     else .undetermined⟩

theorem records_complete (farm : FactStatus) (check : RecordGroup → FactStatus) :
    records.expected farm check = .established ↔
      farm = .established ∧ ∀ i, check i = .established := by
  cases farm <;> simp [records, FactStatus.all_eq_established_iff]
  constructor
  · intro h i
    apply h
    cases i <;> simp [recordsItems]
  · intro h i _
    exact h i

/-- 未确认是养殖场时，不能套用养殖场清单。 -/
theorem uncertain_farm (f : FactStatus) (h : f ≠ .established)
    (a : FarmCondition → FactStatus) (b : RecordGroup → FactStatus) :
    facilities.expected f a = .undetermined ∧ records.expected f b = .undetermined := by
  simp [facilities, records, h]

example : records.expected .established (fun i =>
    if i = .other then .undetermined else .established) = .undetermined := by decide

/-! ## 第39条第2款 备案与代码 -/

@[legal_model, legal_non_action] inductive FilingField where
  | name
  | address
  | breeds
  | scale
  deriving DecidableEq, Repr

@[legal_model] def filingFields : LegalModel (List FilingField) :=
  ⟨{ source := registers.reading.source.atPosition 39 "2" "畜禽养殖场的名称、养殖地址、畜禽品种和养殖规模"
     methods := [.literal]
     conclusion := "名称、地址、品种、规模均属备案事项。"
     scopeNote := "限本款明列内容。" },
   [.name, .address, .breeds, .scale]⟩

@[legal_model] def filingTerms : LegalModel.EnumerationMapping filingFields where
  entries := [("名称", [.name]), ("养殖地址", [.address]), ("畜禽品种", [.breeds]), ("养殖规模", [.scale])]

/-- 返回向正确机关备案且内容齐备，以及连同取得代码在内的完成情况。 -/
@[legal_model] def filing :
    LegalModel (FactStatus → FactStatus → (FilingField → FactStatus) → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := registers.reading.source.atPosition 39 "2" "畜禽养殖场兴办者应当将畜禽养殖场的名称、养殖地址、畜禽品种和养殖规模，向养殖场所在地县级人民政府农业农村主管部门备案，取得畜禽标识代码。"
     methods := [.literal]
     conclusion := "备案须向场址所在地县级人民政府农业农村主管部门办理。取得代码单独取证。"
     scopeNote := "只核养殖场兴办者，不把取得代码当作已备案的证明。"
     externalFacts := ["兴办者身份、向法定机关办理、各项内容已报、已取得畜禽标识代码。"] },
   fun founder county submitted code =>
     if founder = .established then
       let complete := county.and (FactStatus.all (filingFields.expected.map submitted))
       (complete, complete.and code)
     else (.undetermined, .undetermined)⟩

theorem filing_and_code (c k : FactStatus) (s : FilingField → FactStatus) :
    (filing.expected .established c s k).2 = .established ↔
      (c = .established ∧ ∀ i, s i = .established) ∧ k = .established := by
  simp [filing, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
  have allFields : ∀ i, i ∈ filingFields.expected := by
    intro i
    cases i <;> simp [filingFields]
  simp [allFields]

example : filing.expected .established .established (fun _ => .established) .undetermined =
    (.established, .undetermined) := by decide

/-- 第40条分别核对一般要求和违反法律法规在禁养区建设的禁令。
法规遵守情况针对所查选址或建设行为，禁养区标签本身不代替违规认定。 -/
@[legal_model] def farmSite :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := registers.reading.source.atPosition 40 "1" "畜禽养殖场的选址、建设应当符合国土空间规划，并遵守有关法律法规的规定；不得违反法律法规的规定，在禁养区域建设畜禽养殖场。"
     methods := [.literal]
     conclusion := "规划和法律法规须同时遵守。后半句专指违反法律法规在禁养区域建设。"
     scopeNote := "对象已核为养殖场选址或建设。核定违规时应核实适用禁养依据，不自行划区。"
     externalFacts := ["符合国土空间规划、遵守有关法律法规、涉及建设、位于禁养区域。"] },
   fun planning lawful building zone =>
     (planning.and lawful, FactStatus.all [building, zone, lawful.not])⟩

theorem planning_and_law (p l b z : FactStatus) :
    (farmSite.expected p l b z).1 = .established ↔
      p = .established ∧ l = .established := by
  exact FactStatus.and_eq_established_iff p l

theorem restricted_construction (p l b z : FactStatus) :
    (farmSite.expected p l b z).2 = .established ↔
      b = .established ∧ z = .established ∧ l = .negated := by
  cases l <;> simp [farmSite, FactStatus.all, FactStatus.and_eq_established_iff, FactStatus.not]

example : farmSite.expected .established .undetermined .established .established =
    (.undetermined, .undetermined) := by decide

/-! ## 第50条 养蜂生产中的危害物品 -/

@[legal_model, legal_non_action] inductive BeeArticle where
  | drug
  | container
  deriving DecidableEq, Repr

@[legal_model] def beeArticles : LegalModel (List BeeArticle) :=
  ⟨{ source := registers.reading.source.atPosition 50 "1" "危害蜂产品质量安全的药品和容器"
     methods := [.literal]
     conclusion := "危害蜂产品质量安全这一限定同时修饰两类物品。"
     scopeNote := "不扩张到蜂场中一切物质。" },
   [.drug, .container]⟩

@[legal_model] def beeTerms : LegalModel.EnumerationMapping beeArticles where
  entries := [("药品", [.drug]), ("容器", [.container])]

@[legal_model] def beeBan :
    LegalModel (FactStatus → (BeeArticle → FactStatus) → FactStatus) :=
  ⟨{ source := registers.reading.source.atPosition 50 "1"
       "养蜂生产者在生产过程中，不得使用危害蜂产品质量安全的药品和容器，确保蜂产品质量。"
     methods := [.literal]
     conclusion := "任一类危害物品的使用均触发禁令，不要求同时使用。"
     scopeNote := "仅判断生产中的使用，不查器具标准。"
     externalFacts := ["是否养蜂生产者在生产中、按类别核实是否使用了危害蜂产品质量安全的物品。"] },
   fun producer harmfulUse =>
     if producer = .established then
       (FactStatus.all (beeArticles.expected.map fun i => (harmfulUse i).not)).not
     else .undetermined⟩

theorem either_harmful_use (u : BeeArticle → FactStatus) :
    beeBan.expected .established u = .established ↔
      u .drug = .established ∨ u .container = .established := by
  simp [beeBan, beeArticles, FactStatus.all]
  cases u .drug <;> cases u .container <;> decide

/-! ## 第62条第2款 批发市场选址。距离以精确分数米表示。 -/

/-- 输入为已核定的最近距离（分子、分母），零分母与缺证均未定。 -/
@[legal_model] def clearance : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := registers.reading.source.atPosition 62 "2" "距离种畜禽场和大型畜禽养殖场三公里以外"
     methods := [.literal]
     conclusion := "以外按排除界点的文义读取，三公里折合三千米。"
     assumptions := ["每类分别取最近距离，不作取整。"]
     scopeNote := "距离测量起止点由外部核实，无可用距离不推定合格。" },
   fun distance => match distance with
     | none => .undetermined
     | some (_, 0) => .undetermined
     | some (n, d + 1) => FactStatus.ofBool (decide (3000 * (d + 1) < n))⟩

@[legal_model] def market :
    LegalModel (FactStatus → Option (Nat × Nat) → Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := registers.reading.source.atPosition 62 "2" "畜禽批发市场选址，应当符合法律、行政法规和国务院农业农村主管部门规定的动物防疫条件，并距离种畜禽场和大型畜禽养殖场三公里以外。"
     methods := [.literal]
     conclusion := "动物防疫条件、距种畜禽场及距大型畜禽养殖场的距离要求须同时满足。"
     scopeNote := "只查畜禽批发市场选址，不推定获准设立。"
     externalFacts := ["法定防疫条件、两类场各自最近距离。"] },
   fun health breeding large =>
     FactStatus.all [health, clearance.expected breeding, clearance.expected large]⟩

theorem both_distances (h : FactStatus) (a b d e : Nat) :
    market.expected h (some (a, d+1)) (some (b, e+1)) = .established ↔
      h = .established ∧ 3000 * (d+1) < a ∧ 3000 * (e+1) < b := by
  by_cases ha : 3000 * (d+1) < a <;> by_cases hb : 3000 * (e+1) < b <;>
    simp [market, FactStatus.all, FactStatus.and_eq_established_iff, clearance, FactStatus.ofBool, ha, hb]

theorem metre_edges (d : Nat) :
    clearance.expected (some (2999 * (d+1), d+1)) = .negated ∧
    clearance.expected (some (3000 * (d+1), d+1)) = .negated ∧
    clearance.expected (some (3001 * (d+1), d+1)) = .established := by
  have lo : ¬ 3000 * (d+1) < 2999 * (d+1) := by omega
  have hi : 3000 * (d+1) < 3001 * (d+1) := by omega
  simp [clearance, lo, hi, FactStatus.ofBool]

theorem missing_distance (h : FactStatus) (x : Option (Nat × Nat)) (n : Nat) :
    clearance.expected none = .undetermined ∧
    market.expected h none x ≠ .established ∧ market.expected h x none ≠ .established ∧
    clearance.expected (some (n, 0)) = .undetermined := by
  simp [market, FactStatus.all, FactStatus.and_eq_established_iff, clearance]
  <;> cases h <;> cases x <;> simp_all [FactStatus.and]

example : market.expected .established none (some (3001, 1)) = .undetermined := by decide
example : market.expected .established (some (3000, 1)) none = .negated := by decide

-- 否认提出申请，却确认沿该申请完成了审核，须退回核实。
example : inbound.expected .negated .negated .established .negated = .undetermined := by decide
example : benefitProcedure.expected .negated .negated .established .negated =
    .undetermined := by decide
example : benefitProcedure.expected .negated .established .negated .negated =
    .undetermined := by decide

-- 条号也是变异测试的数值目标。逐组检查定位，避免误把相邻条文作为依据。
example :
    [registers.reading, interim.reading, inbound.reading, outbound.reading,
     preIdentificationBan.reading, facilitiesItems.reading, filingFields.reading,
     filing.reading, farmSite.reading, recordsItems.reading, beeArticles.reading,
     beeBan.reading, clearance.reading, market.reading].map
        (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
      [(13,"2"), (15,"1"), (16,"1"), (17,"1"), (17,"3"), (39,"1"), (39,"2"),
       (39,"2"), (40,"1"), (41,"1"), (50,"1"), (50,"1"), (62,"2"), (62,"2")] := by rfl

example :
    [registers.reading, outbound.reading, facilitiesItems.reading, recordsItems.reading].flatMap
      (fun r => r.supporting.map fun t => (t.source.provision.article, t.source.provision.paragraph)) =
    [(13,"1"), (17,"2"), (39,"1.1"), (39,"1.2"), (39,"1.3"), (39,"1.4"), (39,"1.5"),
     (41,"1.1"), (41,"1.2"), (41,"1.3"), (41,"1.4"), (41,"1.5"), (41,"1.6")] := by rfl

/-! ## NormVerify 逐条核验投影（第 13、15、16、17、39、40、41、50、62 条） -/

/-- 第13条国家级与省级畜禽遗传资源保护名录职责。 -/
@[legal_model, legal_non_action] inductive Art13RegisterAuthority where
  | nationalPlanAndList
  | provincialListAndFiling
  deriving DecidableEq, Repr

@[legal_model] def art13p1Scope : LegalModel (List Art13RegisterAuthority) :=
  (registers.reading.source.atPosition 13 "1"
    "国务院农业农村主管部门根据畜禽遗传资源分布状况，制定全国畜禽遗传资源保护和利用规划，制定、调整并公布国家级畜禽遗传资源保护名录，对原产我国的珍贵、稀有、濒危的畜禽遗传资源实行重点保护。").literalModel
    "国务院农业农村主管部门制定全国规划与国家级保护名录。" "对应第13条第1款。" [.nationalPlanAndList]
@[legal_model] def art13p1Mapping : LegalModel.EnumerationMapping art13p1Scope :=
  art13p1Scope.mapSingleExplicit "国务院农业农村主管部门根据畜禽遗传资源分布状况，制定全国畜禽遗传资源保护和利用规划，制定、调整并公布国家级畜禽遗传资源保护名录，对原产我国的珍贵、稀有、濒危的畜禽遗传资源实行重点保护"
  [.nationalPlanAndList]
@[norm_projection] def art13p1Projection : LegalModel.EnumerationProjection art13p1Scope :=
  art13p1Mapping.statement .authority "国务院农业农村主管部门"
    (decode := art13p1Mapping.decodeWrapped "国务院农业农村主管部门根据畜禽遗传资源分布状况，")
    (prerequisites := ["根据畜禽遗传资源分布状况"])

@[legal_model] def art13p2Scope : LegalModel (List Art13RegisterAuthority) :=
  registers.withExpected [.provincialListAndFiling]
@[legal_model] def art13p2Mapping : LegalModel.EnumerationMapping art13p2Scope :=
  art13p2Scope.mapSingleExplicit "省、自治区、直辖市人民政府农业农村主管部门根据全国畜禽遗传资源保护和利用规划及本行政区域内的畜禽遗传资源状况，制定、调整并公布省级畜禽遗传资源保护名录，并报国务院农业农村主管部门备案，加强对地方畜禽遗传资源的保护"
  [.provincialListAndFiling]
@[norm_projection] def art13p2Projection : LegalModel.EnumerationProjection art13p2Scope :=
  art13p2Mapping.statement .authority "省、自治区、直辖市人民政府农业农村主管部门"
    (decode := art13p2Mapping.decodeWrapped "省、自治区、直辖市人民政府农业农村主管部门根据全国畜禽遗传资源保护和利用规划及本行政区域内的畜禽遗传资源状况，")
    (prerequisites := ["根据全国畜禽遗传资源保护和利用规划及本行政区域内的畜禽遗传资源状况"])

/-- 第15条新发现资源鉴定前临时保护方案与报备义务。 -/
@[legal_model, legal_non_action] inductive Art15InterimDuty where
  | temporaryProtectionAndFiling
  deriving DecidableEq, Repr

@[legal_model] def art15Scope : LegalModel (List Art15InterimDuty) :=
  interim.withExpected [.temporaryProtectionAndFiling]
@[legal_model] def art15Mapping : LegalModel.EnumerationMapping art15Scope :=
  art15Scope.mapSingle "新发现的畜禽遗传资源在国家畜禽遗传资源委员会鉴定前，省、自治区、直辖市人民政府农业农村主管部门应当制定保护方案，采取临时保护措施，并报国务院农业农村主管部门备案"
@[norm_projection] def art15Projection : LegalModel.EnumerationProjection art15Scope :=
  art15Mapping.statement .duty "省、自治区、直辖市人民政府农业农村主管部门"
    (decode := art15Mapping.decodeWrapped "新发现的畜禽遗传资源在国家畜禽遗传资源委员会鉴定前，省、自治区、直辖市人民政府农业农村主管部门应当")
    (prerequisites := ["新发现的畜禽遗传资源在国家畜禽遗传资源委员会鉴定前"])

/-- 第16条境外引进审批检疫与安全控制措施。 -/
@[legal_model, legal_non_action] inductive Art16InboundRule where
  | inboundApprovalAndQuarantine
  | hazardSafetyControl
  deriving DecidableEq, Repr

@[legal_model] def art16p1Scope : LegalModel (List Art16InboundRule) :=
  inbound.withExpected [.inboundApprovalAndQuarantine]
@[legal_model] def art16p1Mapping : LegalModel.EnumerationMapping art16p1Scope :=
  art16p1Scope.mapSingleExplicit "从境外引进畜禽遗传资源的，应当向省、自治区、直辖市人民政府农业农村主管部门提出申请；受理申请的农业农村主管部门经审核，报国务院农业农村主管部门经评估论证后批准；但是国务院对批准机关另有规定的除外。经批准的，依照《中华人民共和国进出境动植物检疫法》的规定办理相关手续并实施检疫"
  [.inboundApprovalAndQuarantine]
@[norm_projection] def art16p1Projection : LegalModel.EnumerationProjection art16p1Scope :=
  art16p1Mapping.statement .procedure "从境外引进畜禽遗传资源的单位或个人"
    (decode := art16p1Mapping.decodeExact
      "应当向省、自治区、直辖市人民政府农业农村主管部门提出申请；受理申请的农业农村主管部门经审核，报国务院农业农村主管部门经评估论证后批准；经批准的，依照《中华人民共和国进出境动植物检疫法》的规定办理相关手续并实施检疫"
      "从境外引进畜禽遗传资源的，应当向省、自治区、直辖市人民政府农业农村主管部门提出申请；受理申请的农业农村主管部门经审核，报国务院农业农村主管部门经评估论证后批准；但是国务院对批准机关另有规定的除外。经批准的，依照《中华人民共和国进出境动植物检疫法》的规定办理相关手续并实施检疫")
    (prerequisites := ["从境外引进畜禽遗传资源"])
    (exceptions := ["国务院对批准机关另有规定的除外"])

@[legal_model] def art16p2Scope : LegalModel (List Art16InboundRule) :=
  (registers.reading.source.atPosition 16 "2"
    "从境外引进的畜禽遗传资源被发现对境内畜禽遗传资源、生态环境有危害或者可能产生危害的，国务院农业农村主管部门应当商有关主管部门，及时采取相应的安全控制措施。").literalModel
    "发现境外引进资源存在或可能产生危害时国务院农业农村主管部门应当及时采取安全控制措施。" "对应第16条第2款。" [.hazardSafetyControl]
@[legal_model] def art16p2Mapping : LegalModel.EnumerationMapping art16p2Scope :=
  art16p2Scope.mapSingleExplicit "从境外引进的畜禽遗传资源被发现对境内畜禽遗传资源、生态环境有危害或者可能产生危害的，国务院农业农村主管部门应当商有关主管部门，及时采取相应的安全控制措施"
  [.hazardSafetyControl]
@[norm_projection] def art16p2Projection : LegalModel.EnumerationProjection art16p2Scope :=
  art16p2Mapping.statement .duty "国务院农业农村主管部门"
    (decode := art16p2Mapping.decodeWrapped "从境外引进的畜禽遗传资源被发现对境内畜禽遗传资源、生态环境有危害或者可能产生危害的，国务院农业农村主管部门应当")
    (prerequisites := ["从境外引进的畜禽遗传资源被发现对境内畜禽遗传资源、生态环境有危害或者可能产生危害"])
    (proceduralTiming := some "及时")

/-- 第17条国家主权、名录输出与合作审批、输出检疫及鉴定前禁令。 -/
@[legal_model, legal_non_action] inductive Art17OutboundRule where
  | stateSovereignty
  | listedExportOrCoopApproval
  | exportQuarantine
  | preIdentificationExportBan
  deriving DecidableEq, Repr

@[legal_model] def art17p1SovScope : LegalModel (List Art17OutboundRule) :=
  (registers.reading.source.atPosition 17 "1" "国家对畜禽遗传资源享有主权。").literalModel
    "国家对畜禽遗传资源享有主权。" "对应第17条第1款前句。" [.stateSovereignty]
@[legal_model] def art17p1SovMapping : LegalModel.EnumerationMapping art17p1SovScope :=
  art17p1SovScope.mapSingleExplicit "国家对畜禽遗传资源享有主权" [.stateSovereignty]
@[norm_projection] def art17p1SovProjection : LegalModel.EnumerationProjection art17p1SovScope :=
  art17p1SovMapping.statement .right "国家"
    (decode := art17p1SovMapping.decodeWrapped "国家")

@[legal_model] def art17p1AppScope : LegalModel (List Art17OutboundRule) :=
  (registers.reading.source.atPosition 17 "1"
    "向境外输出或者在境内与境外机构、个人合作研究利用列入保护名录的畜禽遗传资源的，应当向省、自治区、直辖市人民政府农业农村主管部门提出申请，同时提出国家共享惠益的方案；受理申请的农业农村主管部门经审核，报国务院农业农村主管部门批准。").literalModel
    "输出或合作研究利用保护名录内资源须提出申请与国家共享惠益方案并报批。" "对应第17条第1款后句。" [.listedExportOrCoopApproval]
@[legal_model] def art17p1AppMapping : LegalModel.EnumerationMapping art17p1AppScope :=
  art17p1AppScope.mapSingleExplicit "向境外输出或者在境内与境外机构、个人合作研究利用列入保护名录的畜禽遗传资源的，应当向省、自治区、直辖市人民政府农业农村主管部门提出申请，同时提出国家共享惠益的方案；受理申请的农业农村主管部门经审核，报国务院农业农村主管部门批准"
  [.listedExportOrCoopApproval]
@[norm_projection] def art17p1AppProjection : LegalModel.EnumerationProjection art17p1AppScope :=
  art17p1AppMapping.statement .procedure "向境外输出或者在境内与境外机构、个人合作研究利用列入保护名录的畜禽遗传资源的单位或个人"
    (decode := art17p1AppMapping.decodeWrapped "向境外输出或者在境内与境外机构、个人合作研究利用列入保护名录的畜禽遗传资源的，")
    (prerequisites := ["向境外输出或者在境内与境外机构、个人合作研究利用列入保护名录的畜禽遗传资源"])

@[legal_model] def art17p2Scope : LegalModel (List Art17OutboundRule) :=
  (registers.reading.source.atPosition 17 "2"
    "向境外输出畜禽遗传资源的，还应当依照《中华人民共和国进出境动植物检疫法》的规定办理相关手续并实施检疫。").literalModel
    "向境外输出畜禽遗传资源还应当依法办理检疫手续。" "对应第17条第2款。" [.exportQuarantine]
@[legal_model] def art17p2Mapping : LegalModel.EnumerationMapping art17p2Scope :=
  art17p2Scope.mapSingleExplicit "向境外输出畜禽遗传资源的，还应当依照《中华人民共和国进出境动植物检疫法》的规定办理相关手续并实施检疫" [.exportQuarantine]
@[norm_projection] def art17p2Projection : LegalModel.EnumerationProjection art17p2Scope :=
  art17p2Mapping.statement .procedure "向境外输出畜禽遗传资源的单位或个人"
    (decode := art17p2Mapping.decodeWrapped "向境外输出畜禽遗传资源的，")
    (prerequisites := ["向境外输出畜禽遗传资源"])

@[legal_model] def art17p3Scope : LegalModel (List Art17OutboundRule) :=
  preIdentificationBan.withExpected [.preIdentificationExportBan]
@[legal_model] def art17p3Mapping : LegalModel.EnumerationMapping art17p3Scope :=
  art17p3Scope.mapSingleExplicit "新发现的畜禽遗传资源在国家畜禽遗传资源委员会鉴定前，不得向境外输出，不得与境外机构、个人合作研究利用" [.preIdentificationExportBan]
@[norm_projection] def art17p3Projection : LegalModel.EnumerationProjection art17p3Scope :=
  art17p3Mapping.statement .prohibition "任何单位或个人"
    (decode := art17p3Mapping.decodeWrapped "新发现的畜禽遗传资源在国家畜禽遗传资源委员会鉴定前，")
    (prerequisites := ["新发现的畜禽遗传资源在国家畜禽遗传资源委员会鉴定前"])

/-- 第39条养殖场五项条件（上游 N 截断子项）、兴办备案与分级制定标准。 -/
@[legal_model, legal_non_action] inductive Art39FarmRule where
  | farmConditionsLead
  | founderFilingAndCode
  | nationalScaleAndFilingRules
  | provincialHouseholdRequirements
  deriving DecidableEq, Repr

@[legal_model] def art39p1LeadScope : LegalModel (List Art39FarmRule) :=
  facilitiesItems.withExpected [.farmConditionsLead]
@[legal_model] def art39p1LeadMapping : LegalModel.EnumerationMapping art39p1LeadScope :=
  art39p1LeadScope.mapSingleExplicit "畜禽养殖场应当具备下列条件" [.farmConditionsLead]
@[norm_projection] def art39p1LeadProjection : LegalModel.EnumerationProjection art39p1LeadScope :=
  art39p1LeadMapping.statement .duty "畜禽养殖场"
    (decode := art39p1LeadMapping.decodeExact
      "具备下列条件：有与其饲养规模相适应的生产场所和配套的生产设施；有为其服务的畜牧兽医技术人员；具备法律、行政法规和国务院农业农村主管部门规定的防疫条件；有与畜禽粪污无害化处理和资源化利用相适应的设施设备；法律、行政法规规定的其他条件"
      "畜禽养殖场应当具备下列条件")

@[norm_projection] def art39p1ItemsProjection : LegalModel.EnumerationProjection facilitiesItems :=
  facilitiesTerms.statement .duty "畜禽养殖场"
    (decode := facilitiesTerms.decodeStrippedSplit "；" (dropPre := "具备下列条件："))

/-- 第39条第1款养殖场五项条件完整法源词项映射（覆盖官方全文）。 -/
@[legal_model] def art39p1FullScope : LegalModel (List FarmCondition) :=
  (registers.reading.source.atPosition 39 "1"
    "畜禽养殖场应当具备下列条件：\n（一）有与其饲养规模相适应的生产场所和配套的生产设施；\n（二）有为其服务的畜牧兽医技术人员；\n（三）具备法律、行政法规和国务院农业农村主管部门规定的防疫条件；\n（四）有与畜禽粪污无害化处理和资源化利用相适应的设施设备；\n（五）法律、行政法规规定的其他条件。").literalModel
    "畜禽养殖场应当具备五项法定条件。"
    "对应第39条第1款完整官方正文。"
    [.premises, .personnel, .prevention, .waste, .other]

@[legal_model] def art39p1FullMapping : LegalModel.EnumerationMapping art39p1FullScope :=
  art39p1FullScope.mapAtoms
    [("有与其饲养规模相适应的生产场所和配套的生产设施", .premises),
     ("有为其服务的畜牧兽医技术人员", .personnel),
     ("具备法律、行政法规和国务院农业农村主管部门规定的防疫条件", .prevention),
     ("有与畜禽粪污无害化处理和资源化利用相适应的设施设备", .waste),
     ("法律、行政法规规定的其他条件", .other)]

@[legal_model] def art39p2Scope : LegalModel (List Art39FarmRule) :=
  filing.withExpected [.founderFilingAndCode]
@[legal_model] def art39p2Mapping : LegalModel.EnumerationMapping art39p2Scope :=
  art39p2Scope.mapSingleExplicit "畜禽养殖场兴办者应当将畜禽养殖场的名称、养殖地址、畜禽品种和养殖规模，向养殖场所在地县级人民政府农业农村主管部门备案，取得畜禽标识代码"
  [.founderFilingAndCode]
@[norm_projection] def art39p2Projection : LegalModel.EnumerationProjection art39p2Scope :=
  art39p2Mapping.statement .duty "畜禽养殖场兴办者"
    (decode := art39p2Mapping.decodeWrapped "畜禽养殖场兴办者应当")

@[legal_model] def art39p3Scope : LegalModel (List Art39FarmRule) :=
  (registers.reading.source.atPosition 39 "3"
    "畜禽养殖场的规模标准和备案管理办法，由国务院农业农村主管部门制定。").literalModel
    "养殖场规模标准和备案管理办法由国务院农业农村主管部门制定。" "对应第39条第3款。" [.nationalScaleAndFilingRules]
@[legal_model] def art39p3Mapping : LegalModel.EnumerationMapping art39p3Scope :=
  art39p3Scope.mapSingleExplicit "畜禽养殖场的规模标准和备案管理办法，由国务院农业农村主管部门制定" [.nationalScaleAndFilingRules]
@[norm_projection] def art39p3Projection : LegalModel.EnumerationProjection art39p3Scope :=
  art39p3Mapping.statement .authority "国务院农业农村主管部门"
    (decode := art39p3Mapping.decodeExact "制定畜禽养殖场的规模标准和备案管理办法" "畜禽养殖场的规模标准和备案管理办法，由国务院农业农村主管部门制定")

@[legal_model] def art39p4Scope : LegalModel (List Art39FarmRule) :=
  (registers.reading.source.atPosition 39 "4"
    "畜禽养殖户的防疫条件、畜禽粪污无害化处理和资源化利用要求，由省、自治区、直辖市人民政府农业农村主管部门会同有关部门规定。").literalModel
    "养殖户防疫与粪污处理利用要求由省级农业农村主管部门会同有关部门规定。" "对应第39条第4款。" [.provincialHouseholdRequirements]
@[legal_model] def art39p4Mapping : LegalModel.EnumerationMapping art39p4Scope :=
  art39p4Scope.mapSingleExplicit "畜禽养殖户的防疫条件、畜禽粪污无害化处理和资源化利用要求，由省、自治区、直辖市人民政府农业农村主管部门会同有关部门规定"
  [.provincialHouseholdRequirements]
@[norm_projection] def art39p4Projection : LegalModel.EnumerationProjection art39p4Scope :=
  art39p4Mapping.statement .authority "省、自治区、直辖市人民政府农业农村主管部门会同有关部门"
    (decode := art39p4Mapping.decodeExact "规定畜禽养殖户的防疫条件、畜禽粪污无害化处理和资源化利用要求" "畜禽养殖户的防疫条件、畜禽粪污无害化处理和资源化利用要求，由省、自治区、直辖市人民政府农业农村主管部门会同有关部门规定")

/-- 第40条养殖场选址规划合规与禁养区禁建。 -/
@[legal_model, legal_non_action] inductive Art40SiteRule where
  | complyPlanningAndLaws
  | noBuildInProhibitedZone
  deriving DecidableEq, Repr

@[legal_model] def art40DutyScope : LegalModel (List Art40SiteRule) :=
  (registers.reading.source.atPosition 40 "1"
    "畜禽养殖场的选址、建设应当符合国土空间规划，并遵守有关法律法规的规定；").literalModel
    "畜禽养殖场选址建设应当符合国土空间规划并遵守法律法规。" "对应第40条前句。" [.complyPlanningAndLaws]
@[legal_model] def art40DutyMapping : LegalModel.EnumerationMapping art40DutyScope :=
  art40DutyScope.mapSingleExplicit "畜禽养殖场的选址、建设应当符合国土空间规划，并遵守有关法律法规的规定" [.complyPlanningAndLaws]
@[norm_projection] def art40DutyProjection : LegalModel.EnumerationProjection art40DutyScope :=
  art40DutyMapping.statement .duty "畜禽养殖场"
    (decode := art40DutyMapping.decodeWrapped "畜禽养殖场的")

@[legal_model] def art40BanScope : LegalModel (List Art40SiteRule) :=
  (registers.reading.source.atPosition 40 "1"
    "不得违反法律法规的规定，在禁养区域建设畜禽养殖场。").literalModel
    "不得违反法律法规规定在禁养区域建设畜禽养殖场。" "对应第40条后句。" [.noBuildInProhibitedZone]
@[legal_model] def art40BanMapping : LegalModel.EnumerationMapping art40BanScope :=
  art40BanScope.mapSingleExplicit "不得违反法律法规的规定，在禁养区域建设畜禽养殖场" [.noBuildInProhibitedZone]
@[norm_projection] def art40BanProjection : LegalModel.EnumerationProjection art40BanScope :=
  art40BanMapping.statement .prohibition "任何单位或个人"

/-- 第41条养殖档案六项载明内容（上游 N 截断子项）。 -/
@[legal_model, legal_non_action] inductive Art41RecordsLead where
  | establishBreedingArchives
  deriving DecidableEq, Repr

@[legal_model] def art41LeadScope : LegalModel (List Art41RecordsLead) :=
  recordsItems.withExpected [.establishBreedingArchives]
@[legal_model] def art41LeadMapping : LegalModel.EnumerationMapping art41LeadScope :=
  art41LeadScope.mapSingle "畜禽养殖场应当建立养殖档案，载明下列内容"
@[norm_projection] def art41LeadProjection : LegalModel.EnumerationProjection art41LeadScope :=
  art41LeadMapping.statement .duty "畜禽养殖场"
    (decode := art41LeadMapping.decodeExact
      "建立养殖档案，载明下列内容：畜禽的品种、数量、繁殖记录、标识情况、来源和进出场日期；饲料、饲料添加剂、兽药等投入品的来源、名称、使用对象、时间和用量；检疫、免疫、消毒情况；畜禽发病、死亡和无害化处理情况；畜禽粪污收集、储存、无害化处理和资源化利用情况；国务院农业农村主管部门规定的其他内容"
      "畜禽养殖场应当建立养殖档案，载明下列内容")

@[norm_projection] def art41ItemsProjection : LegalModel.EnumerationProjection recordsItems :=
  recordsTerms.statement .duty "畜禽养殖场"
    (decode := recordsTerms.decodeStrippedSplit "；" (dropPre := "建立养殖档案，载明下列内容："))

/-- 第41条养殖档案六项载明内容完整法源词项映射（覆盖官方全文）。 -/
@[legal_model] def art41FullScope : LegalModel (List RecordGroup) :=
  (registers.reading.source.atPosition 41 "1"
    "畜禽养殖场应当建立养殖档案，载明下列内容：\n（一）畜禽的品种、数量、繁殖记录、标识情况、来源和进出场日期；\n（二）饲料、饲料添加剂、兽药等投入品的来源、名称、使用对象、时间和用量；\n（三）检疫、免疫、消毒情况；\n（四）畜禽发病、死亡和无害化处理情况；\n（五）畜禽粪污收集、储存、无害化处理和资源化利用情况；\n（六）国务院农业农村主管部门规定的其他内容。").literalModel
    "畜禽养殖场应当建立养殖档案并载明六项法定内容。"
    "对应第41条完整官方正文。"
    [.stock, .inputs, .health, .losses, .waste, .other]

@[legal_model] def art41FullMapping : LegalModel.EnumerationMapping art41FullScope :=
  art41FullScope.mapAtoms
    [("畜禽的品种、数量、繁殖记录、标识情况、来源和进出场日期", .stock),
     ("饲料、饲料添加剂、兽药等投入品的来源、名称、使用对象、时间和用量", .inputs),
     ("检疫、免疫、消毒情况", .health),
     ("畜禽发病、死亡和无害化处理情况", .losses),
     ("畜禽粪污收集、储存、无害化处理和资源化利用情况", .waste),
     ("国务院农业农村主管部门规定的其他内容", .other)]

/-- 第50条养蜂禁用危害药品容器与器具达标义务。 -/
@[legal_model, legal_non_action] inductive Art50BeekeepingRule where
  | noHarmfulDrugsOrContainers
  | equipmentTechnicalStandards
  deriving DecidableEq, Repr

@[legal_model] def art50BanScope : LegalModel (List Art50BeekeepingRule) :=
  beeBan.withExpected [.noHarmfulDrugsOrContainers]
@[legal_model] def art50BanMapping : LegalModel.EnumerationMapping art50BanScope :=
  art50BanScope.mapSingleExplicit "养蜂生产者在生产过程中，不得使用危害蜂产品质量安全的药品和容器，确保蜂产品质量" [.noHarmfulDrugsOrContainers]
@[norm_projection] def art50BanProjection : LegalModel.EnumerationProjection art50BanScope :=
  art50BanMapping.statement .prohibition "养蜂生产者"
    (decode := art50BanMapping.decodeWrapped "养蜂生产者在生产过程中，")
    (prerequisites := ["在生产过程中"])

@[legal_model] def art50EquipScope : LegalModel (List Art50BeekeepingRule) :=
  (registers.reading.source.atPosition 50 "1"
    "养蜂器具应当符合国家标准和国务院有关部门规定的技术要求。").literalModel
    "养蜂器具应当符合国家标准和国务院有关部门技术要求。" "对应第50条后句。" [.equipmentTechnicalStandards]
@[legal_model] def art50EquipMapping : LegalModel.EnumerationMapping art50EquipScope :=
  art50EquipScope.mapSingleExplicit "养蜂器具应当符合国家标准和国务院有关部门规定的技术要求" [.equipmentTechnicalStandards]
@[norm_projection] def art50EquipProjection : LegalModel.EnumerationProjection art50EquipScope :=
  art50EquipMapping.statement .duty "养蜂生产者"

/-- 第62条畜禽批发市场扶持与防疫及三公里选址要求。 -/
@[legal_model, legal_non_action] inductive Art62WholesaleMarketRule where
  | localSupportWholesaleMarket
  | epidemicAndThreeKmSite
  deriving DecidableEq, Repr

@[legal_model] def art62p1Scope : LegalModel (List Art62WholesaleMarketRule) :=
  (registers.reading.source.atPosition 62 "1"
    "县级以上地方人民政府应当根据农产品批发市场发展规划，对在畜禽集散地建立畜禽批发市场给予扶持。").literalModel
    "县级以上地方人民政府应当根据规划对畜禽批发市场给予扶持。" "对应第62条第1款。" [.localSupportWholesaleMarket]
@[legal_model] def art62p1Mapping : LegalModel.EnumerationMapping art62p1Scope :=
  art62p1Scope.mapSingleExplicit "县级以上地方人民政府应当根据农产品批发市场发展规划，对在畜禽集散地建立畜禽批发市场给予扶持" [.localSupportWholesaleMarket]
@[norm_projection] def art62p1Projection : LegalModel.EnumerationProjection art62p1Scope :=
  art62p1Mapping.statement .duty "县级以上地方人民政府"
    (decode := art62p1Mapping.decodeWrapped "县级以上地方人民政府应当根据农产品批发市场发展规划，")
    (prerequisites := ["根据农产品批发市场发展规划"])

@[legal_model] def art62p2Scope : LegalModel (List Art62WholesaleMarketRule) :=
  market.withExpected [.epidemicAndThreeKmSite]
@[legal_model] def art62p2Mapping : LegalModel.EnumerationMapping art62p2Scope :=
  art62p2Scope.mapSingleExplicit "畜禽批发市场选址，应当符合法律、行政法规和国务院农业农村主管部门规定的动物防疫条件，并距离种畜禽场和大型畜禽养殖场三公里以外"
  [.epidemicAndThreeKmSite]
@[norm_projection] def art62p2Projection : LegalModel.EnumerationProjection art62p2Scope :=
  art62p2Mapping.statement .duty "畜禽批发市场"
    (decode := art62p2Mapping.decodeExact
      "选址应当符合动物防疫条件，并距离种畜禽场和大型畜禽养殖场三公里以外"
      "畜禽批发市场选址，应当符合法律、行政法规和国务院农业农村主管部门规定的动物防疫条件，并距离种畜禽场和大型畜禽养殖场三公里以外")
    (quantityConstraint := some "三公里以外")

end CnLaw.Semantics.AnimalHusbandry.ResourcesAndFarms
