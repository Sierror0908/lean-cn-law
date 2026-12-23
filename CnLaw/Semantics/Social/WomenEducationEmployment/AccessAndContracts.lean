import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 从义务教育到就业的妇女权益保障
《中华人民共和国妇女权益保障法》2022-10-30 修订，2023-01-01 施行。
https://gzca.miit.gov.cn/zwgk/zcwj/zcfg/art/2022/art_47b4c78a8f52484587e1b198c52fa909.html
仅核对指定要件。同一事实证据冲突或尚未查明记未定。主体不符不推断免责。
-/
namespace CnLaw.Semantics.Social.WomenEducationEmployment.AccessAndContracts
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "展开三值析取的确证条件"]
private theorem eitherYes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定要求确有反证"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_model, legal_non_action] inductive Authority where
  | township | countyEducation
  deriving DecidableEq

@[legal_model] def authorities : LegalModel (List Authority) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2023-01-01"⟩ 36 "2"
       "当地乡镇人民政府或者县级人民政府教育行政部门"
     methods := [.literal]
     conclusion := "按原文列出本款明示范围。"
     scopeNote := "仅列明示类别，具体归属另核。" },
   [.township, .countyEducation]⟩

@[legal_model] def authoritiesTerms : LegalModel.EnumerationMapping authorities where
  entries := [("当地乡镇人民政府", [.township]),
    ("县级人民政府教育行政部门", [.countyEducation])]

@[legal_model, legal_organization_use] def authoritiesRefs : OrganizationReferences authoritiesTerms :=
  ⟨fun
    | .township => some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localGovernmentType)
    | .countyEducation => none⟩

@[legal_model] def correction : LegalModel (Authority → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2023-01-01"⟩ 36 "2"
       "对无正当理由不送适龄女性未成年人入学的父母或者其他监护人，由当地乡镇人民政府或者县级人民政府教育行政部门给予批评教育，依法责令其限期改正。"
     methods := [.literal]
     conclusion := "先判监护人无正当理由不送适龄女性未成年人入学，再查同一有权机关是否完成批评教育和依法责令限期改正两项。"
     externalFacts := ["所选机关管辖、父母或其他监护人不送入学、正当理由、批评教育、依法责令限期改正、对象是否适龄女性未成年人。"]
     scopeNote := "第一项为触发事实。第二项只在触发且属所选机关管辖时核查，不推定具体天数或两措施先后。" },
   fun office competent guardianFailure justified educated ordered inScope =>
     let trigger := inScope.and (guardianFailure.and justified.not)
     (trigger, if office ∈ authorities.expected ∧ competent = .established ∧
       trigger = .established then educated.and ordered else .undetermined)⟩

theorem schooling_trigger_iff (o : Authority) (c g j e d i : FactStatus) :
    (correction.expected o c g j e d i).1 = .established ↔
      i = .established ∧ g = .established ∧ j = .negated := by
  simp only [correction, FactStatus.and_eq_established_iff, absent]

theorem schooling_trigger_status (o : Authority) (c g j e d i : FactStatus) :
    (correction.expected o c g j e d i).1 = i.and (g.and j.not) := rfl

-- 管辖、对象及无正当理由均已核实，未送入学事实待核，触发与履行均待核。
example : correction.expected .township .established .undetermined .negated
    .established .established .established = (.undetermined, .undetermined) := rfl

theorem schooling_measures_iff (o : Authority) (c g j e d i : FactStatus) :
    (correction.expected o c g j e d i).2 = .established ↔
      (c = .established ∧ i = .established ∧ g = .established ∧ j = .negated) ∧
      e = .established ∧ d = .established := by
  have h : o ∈ authorities.expected := by cases o <;> decide
  simp only [correction, h, true_and, FactStatus.and_eq_established_iff, absent]
  split <;> simp_all [FactStatus.and_eq_established_iff]

theorem schooling_wrong_authority (o : Authority) (g j e d i : FactStatus) :
    (correction.expected o .negated g j e d i).2 = .undetermined := by
  simp [correction]

theorem schooling_measures_status (o : Authority) (c g j e d i : FactStatus) :
    (correction.expected o c g j e d i).2 =
      if c = .established ∧ i = .established ∧ g = .established ∧ j = .negated
      then e.and d else .undetermined := by
  have h : o ∈ authorities.expected := by cases o <;> decide
  simp only [correction, h, true_and, FactStatus.and_eq_established_iff, absent]

-- 有正当理由，纠正未触发。即使两项措施都没做，履行仍待核。
example : correction.expected .countyEducation .established .established .established
    .negated .negated .established = (.negated, .undetermined) := rfl

@[legal_model] def admission : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2023-01-01"⟩ 37 "2"
       "学校在录取学生时，除国家规定的特殊专业外，不得以性别为由拒绝录取女性或者提高对女性的录取标准。"
     methods := [.literal]
     conclusion := "核对学校录取中因性别拒录女性或提高女性录取标准，排除国家规定的特殊专业。"
     externalFacts := ["专业是否属国家规定的例外、性别事由、拒录和提标事实。"]
     scopeNote := "按同一录取决定核验。特殊专业只排除此款禁止，不判定总体合法。" },
   fun special becauseSex refused higher =>
     special.not.and (becauseSex.and (refused.or higher))⟩

theorem school_sex_bar_iff (s b r h : FactStatus) :
    admission.expected s b r h = .established ↔
      s = .negated ∧ b = .established ∧ (r = .established ∨ h = .established) := by
  simp only [admission, FactStatus.and_eq_established_iff, absent, eitherYes]

theorem school_sex_bar_status (s b r h : FactStatus) :
    admission.expected s b r h =
      if s = .established ∨ b = .negated ∨ (r = .negated ∧ h = .negated) then .negated
      else if s = .negated ∧ b = .established ∧ (r = .established ∨ h = .established)
        then .established else .undetermined := by
  cases s <;> cases b <;> cases r <;> cases h <;> decide

-- 因性别拒录且未提标。仅改变特殊专业例外，第二种情形不能判否。
example :
    [admission.expected .negated .established .established .negated,
     admission.expected .undetermined .established .established .negated,
     admission.expected .established .established .established .negated] =
    [.established, .undetermined, .negated] := rfl

theorem school_major_boundary (r : FactStatus) :
    admission.expected .established .established r .established = .negated ∧
    admission.expected .undetermined .established r .established = .undetermined := by
  cases r <;> decide

@[legal_model, legal_non_action] inductive Provider where
  | central | local | department
  deriving DecidableEq

@[legal_model] def trainingBodies : LegalModel (List Provider) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2023-01-01"⟩ 39 "2"
       "各级人民政府和有关部门"
     methods := [.literal]
     conclusion := "按原文列出本款明示范围。"
     scopeNote := "仅列明示类别，具体归属另核。" },
   [.central, .local, .department]⟩

@[legal_model] def trainingBodiesTerms : LegalModel.EnumerationMapping trainingBodies where
  entries := [("各级人民政府", [.central, .local]),
    ("有关部门", [.department])]

@[legal_model, legal_organization_use] def trainingBodiesRefs : OrganizationReferences trainingBodiesTerms :=
  ⟨fun
    | .central => some (.organization stateCouncilOrgId)
    | .local => some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localGovernmentType)
    | .department => none⟩

@[legal_model] def training : LegalModel (Provider → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2023-01-01"⟩ 39 "2"
       "各级人民政府和有关部门应当采取措施，根据城镇和农村妇女的需要，组织妇女接受职业教育和实用技术培训。"
     methods := [.literal]
     conclusion := "核对组织职业教育和实用技术培训两项是否均落实且符合城乡妇女需要。"
     externalFacts := ["职责归属、措施是否回应城乡需要、两类培训的组织情况。"]
     scopeNote := "按职责已核定的主体整体措施核查，不要求每名妇女同时参加两项。" },
   fun body responsible responsive vocational practical =>
     if body ∈ trainingBodies.expected ∧ responsible = .established then
       responsive.and (vocational.and practical) else .undetermined⟩

theorem women_training_iff (b : Provider) (c n v p : FactStatus) :
    training.expected b c n v p = .established ↔
      c = .established ∧ n = .established ∧ v = .established ∧ p = .established := by
  have h : b ∈ trainingBodies.expected := by cases b <;> decide
  simp only [training, h, true_and]
  split <;> simp_all [FactStatus.and_eq_established_iff]

theorem women_training_incomplete (b : Provider) (n : FactStatus) :
    training.expected b .established n .established .negated = .negated := by
  cases b <;> cases n <;> decide

theorem women_training_status (b : Provider) (c n v p : FactStatus) :
    training.expected b c n v p =
      if c = .established then n.and (v.and p) else .undetermined := by
  have h : b ∈ trainingBodies.expected := by cases b <;> decide
  simp only [training, h, true_and]

-- 地方政府已回应需求且两项培训齐备，职责未明时仍待核。
example : training.expected .local .undetermined .established .established .established =
    .undetermined := rfl

@[legal_model] def employmentBodies : LegalModel (List Provider) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2023-01-01"⟩ 42 "1"
       "各级人民政府和有关部门"
     methods := [.literal]
     conclusion := "按原文列出本款明示范围。"
     scopeNote := "仅列明示类别，具体归属另核。" },
   [.central, .local, .department]⟩

@[legal_model] def employmentBodiesTerms : LegalModel.EnumerationMapping employmentBodies where
  entries := [("各级人民政府", [.central, .local]),
    ("有关部门", [.department])]

@[legal_model, legal_organization_use] def employmentBodiesRefs : OrganizationReferences employmentBodiesTerms :=
  ⟨fun
    | .central => some (.organization stateCouncilOrgId)
    | .local => some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localGovernmentType)
    | .department => none⟩

@[legal_model] def employment : LegalModel (Provider → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2023-01-01"⟩ 42 "1"
       "各级人民政府和有关部门应当完善就业保障政策措施，防止和纠正就业性别歧视，为妇女创造公平的就业创业环境，为就业困难的妇女提供必要的扶持和援助。"
     methods := [.literal]
     conclusion := "分判防止和纠正就业性别歧视的措施是否齐备、就业困难妇女的必要扶持和援助是否落实。"
     externalFacts := ["职责归属、防止和纠正措施、就业困难、必要扶持与援助。"]
     scopeNote := "前项核组织措施，后项核具体妇女。困难未确证时不评价个案履行。" },
   fun body responsible prevention correctionMeasures difficulty support aid =>
     if body ∈ employmentBodies.expected ∧ responsible = .established then
       (prevention.and correctionMeasures,
        if difficulty = .established then support.and aid else .undetermined)
     else (.undetermined, .undetermined)⟩

theorem women_job_support_iff (b : Provider) (c p m d s a : FactStatus) :
    (employment.expected b c p m d s a).2 = .established ↔
      c = .established ∧ d = .established ∧ s = .established ∧ a = .established := by
  have h : b ∈ employmentBodies.expected := by cases b <;> decide
  simp only [employment, h, true_and]
  by_cases hc : c = .established <;> by_cases hd : d = .established <;>
    simp [hc, hd, FactStatus.and_eq_established_iff]

theorem women_job_measures_independent (b : Provider) (p m s a : FactStatus) :
    employment.expected b .established p m .undetermined s a =
      (p.and m, .undetermined) := by cases b <;> rfl

theorem women_job_measures_status (b : Provider) (c p m d s a : FactStatus) :
    (employment.expected b c p m d s a).1 =
      if c = .established then p.and m else .undetermined := by
  cases b <;> cases c <;> rfl

theorem women_job_support_status (b : Provider) (c p m d s a : FactStatus) :
    (employment.expected b c p m d s a).2 =
      if c = .established ∧ d = .established then s.and a else .undetermined := by
  cases b <;> cases c <;> cases d <;> rfl

-- 只有扶持、没有援助。困难从确证变为未明时，仅个案结论变化。
example : employment.expected .department .established .established .established
    .established .established .negated = (.established, .negated) := rfl

example : employment.expected .department .established .established .established
    .undetermined .established .negated = (.established, .undetermined) := rfl

-- 改为职责未明，即使困难已确认，两项均待核。
example : employment.expected .department .undetermined .established .established
    .established .established .negated = (.undetermined, .undetermined) := rfl


@[legal_model, legal_non_action] inductive Format where
  | chapter | annex | specialContract
  deriving DecidableEq

@[legal_model] def formats : LegalModel (List Format) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2023-01-01"⟩ 44 "2"
       "专章、附件或者单独订立女职工权益保护专项集体合同"
     methods := [.literal]
     conclusion := "按原文列出本款明示范围。"
     scopeNote := "仅列明示类别，具体归属另核。" },
   [.chapter, .annex, .specialContract]⟩

@[legal_model] def formatsTerms : LegalModel.EnumerationMapping formats where
  entries := [("专章", [.chapter]),
    ("附件", [.annex]),
    ("单独订立女职工权益保护专项集体合同", [.specialContract])]

@[legal_model] def collective : LegalModel (FactStatus → FactStatus → (Format → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2023-01-01"⟩ 44 "2"
       "职工一方与用人单位订立的集体合同中应当包含男女平等和女职工权益保护相关内容，也可以就相关内容制定专章、附件或者单独订立女职工权益保护专项集体合同。"
     methods := [.literal]
     conclusion := "分别核查集体合同两类内容是否齐备、是否采用至少一种列举形式。"
     externalFacts := ["合同内容归属、两类内容和各形式的采用情况。"]
     scopeNote := "以职工一方与用人单位订立的集体合同为对象。内容按已核定属于该合同的材料判断，不裁断专项合同能否替代。" },
   fun equality protection used =>
     (equality.and protection, (formats.expected.map used).foldr FactStatus.or .negated)⟩

theorem women_collective_content (e p : FactStatus) (u : Format → FactStatus) :
    (collective.expected e p u).1 = .established ↔
      e = .established ∧ p = .established := FactStatus.and_eq_established_iff _ _

theorem women_collective_formats (e p : FactStatus) (u : Format → FactStatus) :
    (collective.expected e p u).2 = .established ↔
      u .chapter = .established ∨ u .annex = .established ∨
      u .specialContract = .established := by
  simp [collective, formats, eitherYes]

theorem women_collective_content_status (e p : FactStatus) (u : Format → FactStatus) :
    (collective.expected e p u).1 = e.and p := rfl

theorem women_collective_formats_status (e p : FactStatus) (u : Format → FactStatus) :
    (collective.expected e p u).2 =
      (u .chapter).or ((u .annex).or (u .specialContract)) := by
  have h (x : FactStatus) : x.or .negated = x := by cases x <;> rfl
  change (u .chapter).or ((u .annex).or ((u .specialContract).or .negated)) = _
  rw [h]

-- 保护内容待核，三种形式均无。只有内容待核。
example : collective.expected .established .undetermined (fun _ => .negated) =
    (.undetermined, .negated) := rfl

-- 两类内容齐备，只有附件待核。与下例相比，形式从否变为待核。
example : collective.expected .established .established
    (fun f => if f = .annex then .undetermined else .negated) =
    (.established, .undetermined) := rfl

example : collective.expected .established .established (fun _ => .negated) =
    (.established, .negated) := rfl

@[legal_model, legal_non_action] inductive Stage where
  | recruitment | admission | promotion | grade | title | post | training | dismissal
  deriving DecidableEq

@[legal_model] def stages : LegalModel (List Stage) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2023-01-01"⟩ 49 "1"
       "招聘、录取、晋职、晋级、评聘专业技术职称和职务、培训、辞退"
     methods := [.literal]
     conclusion := "按原文列出本款明示范围。"
     scopeNote := "仅列明示类别，具体归属另核。" },
   [.recruitment, .admission, .promotion, .grade, .title, .post, .training, .dismissal]⟩

@[legal_model] def stagesTerms : LegalModel.EnumerationMapping stages where
  entries := [("招聘", [.recruitment]),
    ("录取", [.admission]),
    ("晋职", [.promotion]),
    ("晋级", [.grade]),
    ("评聘专业技术职称和职务", [.title, .post]),
    ("培训", [.training]),
    ("辞退", [.dismissal])]

@[legal_model] def inspection : LegalModel (Option Stage → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2023-01-01"⟩ 49 "1"
       "人力资源和社会保障部门应当将招聘、录取、晋职、晋级、评聘专业技术职称和职务、培训、辞退等过程中的性别歧视行为纳入劳动保障监察范围。"
     methods := [.literal]
     conclusion := "人力资源和社会保障部门应将所列过程或其他已核定涵盖过程中的性别歧视纳入监察。"
     externalFacts := ["就业过程归类、其他过程是否涵盖、性别歧视认定。"]
     scopeNote := "未匹配明列环节时另核等字范围。性别歧视须独立认定，不从合同文本直接推出。" },
   fun stage otherCovered bias =>
     match stage with
     | some x => if x ∈ stages.expected then bias else .undetermined
     | none => otherCovered.and bias⟩

theorem women_inspection_named (x : Stage) (other bias : FactStatus) :
    inspection.expected (some x) other bias = bias := by cases x <;> rfl

theorem women_inspection_open (other bias : FactStatus) :
    inspection.expected none other bias = .established ↔
      other = .established ∧ bias = .established := FactStatus.and_eq_established_iff _ _

theorem women_inspection_open_status (other bias : FactStatus) :
    inspection.expected none other bias = other.and bias := rfl

-- 其他过程确认在范围内，歧视事实待核，监察条件仍待核。
example : inspection.expected none .established .undetermined = .undetermined := rfl

example : inspection.expected none .undetermined .established = .undetermined := rfl

example : correction.expected .township .established .established .undetermined
    .established .established .established = (.undetermined, .undetermined) := rfl

-- 固定机关类别引用，县级教育行政部门不等同于县级政府本身。
example :
    [authoritiesRefs.referent .township, authoritiesRefs.referent .countyEducation,
     trainingBodiesRefs.referent .central, trainingBodiesRefs.referent .local,
     employmentBodiesRefs.referent .central, employmentBodiesRefs.referent .local] =
    [some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localGovernmentType), none,
     some (.organization stateCouncilOrgId),
     some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localGovernmentType),
     some (.organization stateCouncilOrgId),
     some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localGovernmentType)] := rfl

-- 按条文顺序固定主引和辅助引文的位置。
example :
    let pos := fun (s : LawSource.SourceText) => (s.provision.article, s.provision.paragraph)
    let cite := fun {α : Type} (m : LegalModel α) => (pos m.reading.source, m.supporting.map pos)
    [cite authorities,
     cite correction,
     cite admission,
     cite trainingBodies,
     cite training,
     cite employmentBodies,
     cite employment,
     cite formats,
     cite collective,
     cite stages,
     cite inspection] =
    [((36, "2"), []),
     ((36, "2"), []),
     ((37, "2"), []),
     ((39, "2"), []),
     ((39, "2"), []),
     ((42, "1"), []),
     ((42, "1"), []),
     ((44, "2"), []),
     ((44, "2"), []),
     ((49, "1"), []),
     ((49, "1"), [])] := rfl

end CnLaw.Semantics.Social.WomenEducationEmployment.AccessAndContracts
