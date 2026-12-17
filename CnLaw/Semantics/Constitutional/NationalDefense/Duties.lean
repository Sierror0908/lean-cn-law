import CnLaw.Semantics.Constitutional.NationalDefense.Compensation
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDecisions

/-!
# 《中华人民共和国国防法》决定依据、资产用途与履职边界
2020-12-26 修订，2021-01-01 施行。https://xzca.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_b0172c706da44ac1a2b19ab25fb13a90.html

第12、13条核对决定与主席行为，第40、42条区分归属、批准与报批，
第55、57、60、62条区分保护义务、权利及履职保障。沿用补偿专题的版别。
每次只查同一事项。三值分别表示所查要件成立、否定或未核定。
-/

namespace CnLaw.Semantics.NationalDefense.Duties
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution

@[legal_auxiliary "三值析取的成立条件，供各独立规则化简"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "只在适用范围已核定时报告判断值"]
private def withinScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

@[legal_auxiliary "展开范围检查的成立条件"]
private theorem within_iff (s r : FactStatus) :
    withinScope s r = .established ↔ s = .established ∧ r = .established := by
  cases s <;> simp [withinScope]

/-! ## 第12、13条。决定事实按机关和事项分别取证。 -/

@[legal_model] def plenary : LegalModel (List OrgId) :=
  ⟨{ source := defenseFamily.source .revised2020 12 "1" "全国人民代表大会"
     methods := [.literal]
     conclusion := "战争与和平问题的决定主体为全国人大。"
     scopeNote := "仅识别本句所列机关，具体要件另核。" },
   [npcOrgId]⟩

@[legal_model] def plenaryMapping : LegalModel.EnumerationMapping plenary :=
  { entries := [("全国人民代表大会", [npcOrgId])] }

@[legal_model, legal_organization_use] def plenaryRefs : OrganizationReferences plenaryMapping :=
  ⟨fun id => some (.organization id)⟩


@[legal_model] def committee : LegalModel (List OrgId) :=
  ⟨{ source := defenseFamily.source .revised2020 12 "2" "全国人民代表大会常务委员会"
     methods := [.literal]
     conclusion := "决定战争状态的宣布及动员的主体为全国人大常委会。"
     scopeNote := "仅识别本句所列机关，具体要件另核。" },
   [npcscOrgId]⟩

@[legal_model] def committeeMapping : LegalModel.EnumerationMapping committee :=
  { entries := [("全国人民代表大会常务委员会", [npcscOrgId])] }

@[legal_model, legal_organization_use] def committeeRefs : OrganizationReferences committeeMapping :=
  ⟨fun id => some (.organization id)⟩

/-- 只表动员范围，不表示决定或发布行为。 -/
@[legal_model, legal_non_action] inductive Extent where
  | nationwide | regional
  deriving DecidableEq

@[legal_model] def extents : LegalModel (List Extent) :=
  ⟨{ source := defenseFamily.source .revised2020 12 "2" "全国总动员或者局部动员"
     methods := [.literal]
     conclusion := "两种动员范围分别核对。"
     scopeNote := "仅识别本句所列范围，具体要件另核。" },
   [.nationwide, .regional]⟩

@[legal_model] def extentsMapping : LegalModel.EnumerationMapping extents :=
  { entries := [("全国总动员", [.nationwide]), ("局部动员", [.regional])] }

/-- 分别返回全国人大和常委会两条依据。全国人大决定内容是否支持宣布须单独查明。 -/
@[legal_model] def warBases : LegalModel
    ((OrgId → FactStatus) → (OrgId → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := defenseFamily.source .revised2020 12 "1"
       "全国人民代表大会依照宪法规定，决定战争和和平的问题，并行使宪法规定的国防方面的其他职权。"
     supporting := [⟨defenseFamily.source .revised2020 12 "2"
       "全国人民代表大会常务委员会依照宪法规定，决定战争状态的宣布，决定全国总动员或者局部动员，并行使宪法规定的国防方面的其他职权。",
       .relatedProvision, "另查常委会的宣布决定。"⟩,
       ⟨CommitteeDecisions.warDecisionBinding.reading.source, .relatedProvision, "宪法第67条第19项限定常委会权限。"⟩]
     methods := [.literal, .systematic]
     conclusion := "全国人大决定战争与和平问题。常委会决定战争状态的宣布时另查闭会与法定事由。"
     scopeNote := "只查支持宣布的决定依据，不推定任何和平决定支持宣布。"
     externalFacts := ["各机关已作出的相应决定及内容、闭会、武装侵犯、必须履行共同防止侵略条约。"] },
   fun warPeace declaration recess armed treaty =>
     (FactStatus.all (plenary.expected.map warPeace),
      FactStatus.all (committee.expected.map fun id =>
        (declaration id).and (CommitteeDecisions.warDecisionBinding.expected id
          .declarationOfWarState recess armed treaty)))⟩

theorem committee_basis (p d : OrgId → FactStatus) (r a t : FactStatus) :
    (warBases.expected p d r a t).2 = .established ↔
      d npcscOrgId = .established ∧ r = .established ∧
        (a = .established ∨ t = .established) := by
  change FactStatus.all [((d npcscOrgId).and (r.and (a.or t)))] = .established ↔ _
  simp [FactStatus.all, FactStatus.and_eq_established_iff, either]

/-- 第一项核对主席宣布战争状态，第二项逐范围核对主席发布动员令。
输入的主席行为须已核定主体；只检验其先行依据。 -/
@[legal_model] def presidentialBasis : LegalModel
    ((OrgId → FactStatus) → (OrgId → FactStatus) → FactStatus → FactStatus → FactStatus →
      (OrgId → Extent → FactStatus) → FactStatus × (Extent → FactStatus)) :=
  ⟨{ source := defenseFamily.source .revised2020 13 "1"
       "中华人民共和国主席根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定，宣布战争状态，发布动员令，并行使宪法规定的国防方面的其他职权。"
     supporting := [⟨warBases.reading.source, .relatedProvision, "全国人大决定范围。"⟩,
       ⟨CommitteeDecisions.warDecisionBinding.reading.source, .relatedProvision, "常委会决定宣布的宪法条件。"⟩,
       ⟨defenseFamily.source .revised2020 12 "2"
         "全国人民代表大会常务委员会依照宪法规定，决定战争状态的宣布，决定全国总动员或者局部动员，并行使宪法规定的国防方面的其他职权。",
         .relatedProvision, "常委会的宣布决定与动员决定分列。"⟩]
     methods := [.systematic]
     conclusion := "按职权分配理解两个决定机关的并列。宣布查任一相应依据，发布动员令查常委会同范围决定。"
     scopeNote := "不判断主席行为实际发生或动员实施条件，不排除其他职权。"
     externalFacts := ["第12条各事实及先于主席行为的同事项、同范围决定。"] },
   fun p d r a t mobilized =>
     let bases := warBases.expected p d r a t
     (bases.1.or bases.2, fun e =>
       withinScope (.ofBool (extents.expected.contains e))
         (FactStatus.all (committee.expected.map fun id => mobilized id e)))⟩

theorem announcement_iff (p d : OrgId → FactStatus) (r a t : FactStatus)
    (m : OrgId → Extent → FactStatus) :
    (presidentialBasis.expected p d r a t m).1 = .established ↔
      p npcOrgId = .established ∨ (d npcscOrgId = .established ∧ r = .established ∧
        (a = .established ∨ t = .established)) := by
  simp only [presidentialBasis, either, committee_basis]
  simp [warBases, plenary, FactStatus.all, FactStatus.and_eq_established_iff]

theorem order_scope (p d : OrgId → FactStatus) (r a t : FactStatus)
    (m : OrgId → Extent → FactStatus) (e : Extent) :
    (presidentialBasis.expected p d r a t m).2 e = m npcscOrgId e := by
  cases e <;> exact FactStatus.and_established _

example : (presidentialBasis.expected (fun _ => .established) (fun _ => .negated)
    .negated .negated .negated (fun _ e => .ofBool (e == .regional))).2 .nationwide =
    .negated := by decide

/-! ## 第40、42条。以同一项技术成果为例，另查一般国防资产的用途限制。 -/

@[legal_model] def stateOwnedResult : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := defenseFamily.source .revised2020 40 "2" "国防资产属于国家所有。"
     supporting := [⟨defenseFamily.source .revised2020 40 "1"
       "国家为武装力量建设、国防科研生产和其他国防建设直接投入的资金、划拨使用的土地等资源，以及由此形成的用于国防目的的武器装备和设备设施、物资器材、技术成果等属于国防资产。",
       .relatedProvision, "只取由该款资源形成的技术成果路径。"⟩]
     methods := [.systematic]
     conclusion := "技术成果由法定投入资源形成并用于国防目的时，依国防资产归属规则认定国家所有。"
     scopeNote := "只检验这一路径，未满足不推断私人所有，也不处理后来变更用途的权属。"
     externalFacts := ["技术成果属性、与本条资源的形成关系、国防用途。"] },
   fun technical derived defense => technical.and (derived.and defense)⟩

theorem ownership_path (t d u : FactStatus) :
    stateOwnedResult.expected t d u = .established ↔
      t = .established ∧ d = .established ∧ u = .established := by
  simp [stateOwnedResult, FactStatus.and_eq_established_iff]

@[legal_model] def principals : LegalModel (List OrgId) :=
  ⟨{ source := defenseFamily.source .revised2020 42 "2" "国务院、中央军事委员会"
     methods := [.literal]
     conclusion := "两机关既出现在直接批准部分，也出现在授权部分。"
     scopeNote := "仅识别本句所列机关，具体要件另核。" },
   [stateCouncilOrgId, centralMilitaryCommissionOrgId]⟩

@[legal_model] def principalsMapping : LegalModel.EnumerationMapping principals :=
  { entries := [("国务院", [stateCouncilOrgId]), ("中央军事委员会", [centralMilitaryCommissionOrgId])] }

@[legal_model, legal_organization_use] def principalsRefs : OrganizationReferences principalsMapping :=
  ⟨fun id => some (.organization id)⟩

/-- 按同一决定或同一授权分别核对两机关参与。单方是否足够作为待核读法参数，
不把两份无关文件拼为共同决定。 -/
@[legal_model] def approval : LegalModel
    (FactStatus → FactStatus → (OrgId → FactStatus) → (OrgId → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := defenseFamily.source .revised2020 42 "2"
       "未经国务院、中央军事委员会或者国务院、中央军事委员会授权的机构批准，国防资产的占有、使用单位不得改变国防资产用于国防的目的。"
     methods := [.literal]
     conclusion := "直接批准与获授权机构批准择一。后一路径须同时有授权和该机构批准。"
     assumptions := ["分别为直接批准与授权输入读法。成立表示任一即可，否定表示须共同，未核时只采两读法一致的结果。"]
     scopeNote := "比较并列名称的读法，不认定单方权限。授权与批准须涉及同一机构、事项和权限范围。"
     externalFacts := ["两机关对直接批准或对授权的参与、受权机构作出的批准。"] },
   fun directSingle delegationSingle direct delegation granted =>
     let sufficient := fun (single : FactStatus) (f : OrgId → FactStatus) =>
       (FactStatus.all (principals.expected.map f)).or
         (single.and ((f stateCouncilOrgId).or (f centralMilitaryCommissionOrgId)))
     (sufficient directSingle direct).or ((sufficient delegationSingle delegation).and granted)⟩

theorem joint_approval (d a : OrgId → FactStatus) (g : FactStatus) :
    approval.expected .negated .negated d a g = .established ↔
      (d stateCouncilOrgId = .established ∧ d centralMilitaryCommissionOrgId = .established) ∨
      ((a stateCouncilOrgId = .established ∧ a centralMilitaryCommissionOrgId = .established) ∧
        g = .established) := by
  simp [approval, principals, FactStatus.all, either, FactStatus.and_eq_established_iff]

/-- 仅国务院直接批准且无机构批准时，结果随读法变化；未核读法维持未定。 -/
theorem unilateral_difference (s u : FactStatus) (a : OrgId → FactStatus) :
    approval.expected s u (fun id => .ofBool (id == stateCouncilOrgId)) a .negated = s := by
  have noGrant (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  simp only [approval, noGrant]
  cases s <;> rfl

/-- 只有中央军委授权一机构时，机构实际批准与授权读法缺一不可。 -/
theorem delegated_difference (s u g : FactStatus) :
    approval.expected s u (fun _ => .negated)
      (fun id => .ofBool (id == centralMilitaryCommissionOrgId)) g = u.and g := by
  cases s <;> cases u <;> cases g <;> rfl

/-- 同一国防资产的占有或使用单位拟改变国防目的。单独输出未获批准的禁止条件。 -/
@[legal_model] def barredChange : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → (OrgId → FactStatus) →
      (OrgId → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := approval.reading.source
     methods := [.literal]
     conclusion := "占有或使用单位改变国防目的而未获法定批准，命中本句禁止。"
     scopeNote := "主体不符或不明则未决。获批不推定其他要件满足。"
     externalFacts := ["是否为占有或使用单位、是否改变国防目的、批准读法和各项证据。"] },
   fun holder change s u d a g =>
     withinScope holder (change.and (approval.expected s u d a g).not)⟩

theorem change_bar (h c s u : FactStatus) (d a : OrgId → FactStatus) (g : FactStatus) :
    barredChange.expected h c s u d a g = .established ↔
      h = .established ∧ c = .established ∧ approval.expected s u d a g = .negated := by
  simp only [barredChange, within_iff, FactStatus.and_eq_established_iff]
  cases approval.expected s u d a g <;> simp [FactStatus.not]

@[legal_model] def secondaryUse : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := defenseFamily.source .revised2020 42 "2"
       "国防资产中的技术成果，在坚持国防优先、确保安全的前提下，可以根据国家有关规定用于其他用途。"
     methods := [.literal]
     conclusion := "技术成果另作他用须坚持国防优先、确保安全并符合国家有关规定。"
     scopeNote := "只核本句许可条件，不把兼用直接认定为改变目的，也不据此免除批准。"
     externalFacts := ["是否为国防资产中的技术成果、国防优先、安全、符合有关规定。"] },
   fun tech priority safety rules => tech.and (priority.and (safety.and rules))⟩

theorem secondary_conditions (t p s r : FactStatus) :
    secondaryUse.expected t p s r = .established ↔
      t = .established ∧ p = .established ∧ s = .established ∧ r = .established := by
  simp [secondaryUse, FactStatus.and_eq_established_iff]

@[legal_model] def filing : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := defenseFamily.source .revised2020 42 "3"
       "国防资产的管理机构或者占有、使用单位对不再用于国防目的的国防资产，应当按照规定报批，依法改作其他用途或者进行处置。"
     methods := [.literal]
     conclusion := "管理机构或占有、使用单位面对不再用于国防目的的资产须按规定报批。"
     scopeNote := "只查应报而尚未报的状态，不将报批当作批准，不判断改用或处置是否合法。"
     externalFacts := ["管理机构资格、占有或使用单位资格、已不再用于国防、按规定报批。"] },
   fun manager holder ceased filed => withinScope (manager.or holder) (ceased.and filed.not)⟩

theorem outstanding_filing (m h c f : FactStatus) :
    filing.expected m h c f = .established ↔
      (m = .established ∨ h = .established) ∧ c = .established ∧ f = .negated := by
  simp only [filing, within_iff, either, FactStatus.and_eq_established_iff]
  cases f <;> simp [FactStatus.not]

-- 已报批，直接批准与机构批准均无，报批不能代替批准。
example (s : FactStatus) :
    filing.expected .negated .established .established .established = .negated ∧
    barredChange.expected .established .established s s (fun _ => .negated)
      (fun _ => .negated) .negated = .established := by
  cases s <;> decide

/-! ## 第55、57条。复用主体类型，分别按本条原文确定范围。
身份未核、证据矛盾或不属明列主体均传 none，不按免责处理。 -/

@[legal_model] def protectors : LegalModel (List Claimant) :=
  ⟨{ source := defenseFamily.source .revised2020 55 "2" "公民和组织"
     methods := [.literal]
     conclusion := "公民与组织分别负保护义务。"
     scopeNote := "仅识别本句所列范围，具体要件另核。" },
   [.citizen, .organization]⟩

@[legal_model] def protectorsMapping : LegalModel.EnumerationMapping protectors :=
  { entries := [("公民", [.citizen]), ("组织", [.organization])] }

/-- 保护义务与破坏、危害禁令分开核对。第一项表示应保护，第二项表示命中禁令。 -/
@[legal_model] def facilities : LegalModel
    ((Option Claimant) → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := defenseFamily.source .revised2020 55 "2"
       "公民和组织应当保护国防设施，不得破坏、危害国防设施。"
     methods := [.literal]
     conclusion := "保护义务取决于对象性质，破坏或危害任一成立即可触及禁令。"
     scopeNote := "仅核国防设施，不推定所有国防资产都是设施，也不判处罚。"
     externalFacts := ["同一主体的资格、对象是否国防设施、破坏和危害事实。"] },
   fun who facility damage endanger =>
     let scope := match who with
       | none => FactStatus.undetermined
       | some party => FactStatus.ofBool (protectors.expected.contains party)
     (withinScope scope facility, withinScope scope (facility.and (damage.or endanger)))⟩

theorem facility_prohibition (w : Claimant) (f d e : FactStatus) :
    (facilities.expected (some w) f d e).2 = .established ↔
      f = .established ∧ (d = .established ∨ e = .established) := by
  cases w <;> simp [facilities, protectors, within_iff, either,
    FactStatus.and_eq_established_iff, FactStatus.ofBool]

theorem protection_without_damage (w : Claimant) :
    facilities.expected (some w) .established .negated .negated = (.established, .negated) := by
  cases w <;> rfl

@[legal_model] def rightHolders : LegalModel (List Claimant) :=
  ⟨{ source := defenseFamily.source .revised2020 57 "1" "公民和组织"
     methods := [.literal]
     conclusion := "公民与组织分别享有本条权利。"
     scopeNote := "仅识别本句所列范围，具体要件另核。" },
   [.citizen, .organization]⟩

@[legal_model] def rightHoldersMapping : LegalModel.EnumerationMapping rightHolders :=
  { entries := [("公民", [.citizen]), ("组织", [.organization])] }

/-- 分别核对建议权、制止或检举权的对象。后两项同以危害国防利益的行为为对象。 -/
@[legal_model] def rights : LegalModel
    ((Option Claimant) → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := defenseFamily.source .revised2020 57 "1"
       "公民和组织有对国防建设提出建议的权利，有对危害国防利益的行为进行制止或者检举的权利。"
     methods := [.literal]
     conclusion := "建议指向国防建设；制止或检举以危害国防利益的行为为对象，不以前次建议为前提。"
     scopeNote := "仅判断权利对象，不推导必须制止或具体手段合法。"
     externalFacts := ["主体身份、建议是否针对国防建设、行为是否危害国防利益。"] },
   fun who construction harm =>
     let scope := match who with
       | none => FactStatus.undetermined
       | some party => FactStatus.ofBool (rightHolders.expected.contains party)
     (withinScope scope construction, withinScope scope harm)⟩

theorem rights_independent (w : Claimant) (c h : FactStatus) :
    rights.expected (some w) c h = (c, h) := by
  cases w <;> rfl

theorem outsider_pending (f d e c h : FactStatus) :
    facilities.expected none f d e = (.undetermined, .undetermined) ∧
    rights.expected none c h = (.undetermined, .undetermined) := by
  exact ⟨rfl, rfl⟩

/-! ## 第60、62条。只考察军人执行命令这一情形。 -/

/-- 逐项核对并列要求。是否有拒绝违法命令的权利不属于本条给出的判断。 -/
@[legal_model] def compliance : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := defenseFamily.source .revised2020 60 "1"
       "军人必须模范地遵守宪法和法律，遵守军事法规，执行命令，严守纪律。"
     methods := [.literal]
     conclusion := "执行命令不替代守法、遵守军事法规和严守纪律。只在各项适用及履行情况可核时判断全部满足。"
     scopeNote := "如命令违法而执行要求是否适用未明，该项输入未定。合取不成立不能推出拒绝权或责任。"
     externalFacts := ["军人身份、模范遵守宪法和法律、遵守军事法规、满足执行命令要求、严守纪律。"] },
   fun soldier law regulations execution discipline =>
     withinScope soldier (law.and (regulations.and (execution.and discipline)))⟩

theorem cumulative_duties (s l r e d : FactStatus) :
    compliance.expected s l r e d = .established ↔
      s = .established ∧ l = .established ∧ r = .established ∧
      e = .established ∧ d = .established := by
  simp [compliance, within_iff, FactStatus.and_eq_established_iff]

@[legal_model] def protectedAct : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := defenseFamily.source .revised2020 62 "4" "军人依法履行职责的行为受法律保护。"
     methods := [.literal]
     conclusion := "所查军人行为须属履行职责且依法，执行命令本身不能证明这两项。"
     scopeNote := "只核本款保护条件，不推断免责或其他救济。"
     externalFacts := ["军人身份、是否履行职责、该行为是否依法。"] },
   fun soldier duty lawful => withinScope soldier (duty.and lawful)⟩

theorem protection_iff (s d l : FactStatus) :
    protectedAct.expected s d l = .established ↔
      s = .established ∧ d = .established ∧ l = .established := by
  simp [protectedAct, within_iff, FactStatus.and_eq_established_iff]

/-- 即使执行要求已满足，守法要件被否定仍不能证成全部履行。另查具体行为合法性。 -/
theorem execution_limit (r d : FactStatus) :
    compliance.expected .established .negated r .established d = .negated ∧
    protectedAct.expected .established .established .undetermined = .undetermined := by
  exact ⟨rfl, rfl⟩

example : compliance.expected .established .established .established .undetermined
    .established = .undetermined := by decide

-- 回归核对主法源与跨款依据，防止相邻条款错引仍得出相同计算结果。
example :
    [plenary.provision, committee.provision, extents.provision, warBases.provision,
     presidentialBasis.provision, stateOwnedResult.provision, principals.provision,
     approval.provision, barredChange.provision, secondaryUse.provision, filing.provision,
     protectors.provision, facilities.provision, rightHolders.provision, rights.provision,
     compliance.provision, protectedAct.provision].map (fun p => (p.article, p.paragraph)) =
    [(12,"1"), (12,"2"), (12,"2"), (12,"1"), (13,"1"), (40,"2"),
     (42,"2"), (42,"2"), (42,"2"), (42,"2"), (42,"3"), (55,"2"), (55,"2"),
     (57,"1"), (57,"1"), (60,"1"), (62,"4")] := by decide

example :
    (warBases.supporting ++ presidentialBasis.supporting ++ stateOwnedResult.supporting).map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(12,"2"), (67,"1.19"), (12,"1"), (67,"1.19"), (12,"2"), (40,"1")] := by decide

example :
    plenaryRefs.referent npcOrgId = some (.organization npcOrgId) ∧
    committeeRefs.referent npcscOrgId = some (.organization npcscOrgId) ∧
    principalsRefs.referent stateCouncilOrgId = some (.organization stateCouncilOrgId) ∧
    principalsRefs.referent centralMilitaryCommissionOrgId =
      some (.organization centralMilitaryCommissionOrgId) := by decide

end CnLaw.Semantics.NationalDefense.Duties
