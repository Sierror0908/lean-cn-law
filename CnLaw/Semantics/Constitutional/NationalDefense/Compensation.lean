import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国国防法（2020-12-26 修订，依第73条自 2021-01-01 施行）
工信部西藏自治区通信管理局 https://xzca.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_b0172c706da44ac1a2b19ab25fb13a90.html

第51条第2款核对政府层级、受损者和同一征收或征用事件，第58条第2款核对
受损主体和致损原因。逐人逐项判断直接经济损失，不计算金额或推定两款可以重复受偿。
-/

namespace CnLaw.Semantics.NationalDefense
open CnLaw CnLaw.Organization
inductive DefenseEdition where | revised2020 deriving DecidableEq
@[legal_auxiliary "固定镜像的版本元数据，供按日查找正文，不判定个案适用"]
def edition2020 : Edition.Version := ⟨"cn_02_031", "法律/国防法",
  "81ba8aa06fcfee0c4ac8cc2b8962c3a9f5de551e74d40f642209b883081533be", 20210101, none⟩
@[legal_edition_family] def defenseFamily : Edition.Family DefenseEdition :=
  let ref : Edition.Reference := ⟨edition2020.instrument, "2020-12-26"⟩
  ⟨edition2020.instrument, [(.revised2020, ⟨ref, "中华人民共和国国防法"⟩)], by decide,
    by decide, by decide, by decide, [(.revised2020, ⟨ref, edition2020⟩)]⟩
example : Edition.lookup [edition2020] "cn_02_031" 20201231 = .outsideRecordedPeriods := by decide
example : Edition.lookup [edition2020] "cn_02_031" 20210101 = .unique edition2020 := by decide

@[legal_auxiliary "按输入名单折叠三值析取，不自行选定名单或事实"]
private def anyFact {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  (xs.map f).foldr FactStatus.or .negated

@[legal_auxiliary "三值析取右单位元，用于展开名单"]
private theorem or_negated (a : FactStatus) : a.or .negated = a := by
  cases a <;> rfl

@[legal_auxiliary "三值析取的代数性质，供两款的成立条件证明复用"]
private theorem or_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_source] def art51p2 : LawSource.SourceText where
  provision := .fromFamily defenseFamily .revised2020 51 "2"
  quotation := "县级以上人民政府对被征收、征用者因征收、征用所造成的直接经济损失，按照国家有关规定给予公平、合理的补偿。"

/-- 人民政府的层级下限包含县级。 -/
@[legal_model, legal_non_action] inductive Level where
  | belowCounty | county | aboveCounty
  deriving DecidableEq

attribute [legal_auxiliary "低于县级是明列范围外的比较状态"] Level.belowCounty

@[legal_model] def levels : LegalModel (List Level) :=
  ⟨{ source := art51p2
     methods := [.literal]
     conclusion := "人民政府的层级下限包含县级。"
     scopeNote := "只核层级，不分配具体管辖。" }, [.county, .aboveCounty]⟩

@[legal_model] def levelsMapping : LegalModel.EnumerationMapping levels where
  entries := [("县级以上", [.county, .aboveCounty])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 被征收者和被征用者均属受补偿主体。 -/
@[legal_model, legal_non_action] inductive Affected where
  | expropriated | requisitioned
  deriving DecidableEq

@[legal_model] def affectedParties : LegalModel (List Affected) :=
  ⟨{ source := art51p2
     methods := [.literal]
     conclusion := "被征收者和被征用者均属受补偿主体。"
     scopeNote := "按受损者身份分类，不判断征收或征用权限。" }, [.expropriated, .requisitioned]⟩

@[legal_model] def affectedPartiesMapping : LegalModel.EnumerationMapping affectedParties where
  entries := [("被征收、征用者", [.expropriated, .requisitioned])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 每一身份分别输入当事人资格及该次事件对本项损失的因果关系。层级不明用 none。 -/
@[legal_model] def duty : LegalModel
    (Option Level → (Affected → FactStatus) → (Affected → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art51p2
     methods := [.literal]
     conclusion := "县级以上人民政府对相应被征收或被征用者因该次事件所受直接经济损失，按国家有关规定给予公平、合理的补偿。"
     scopeNote := "只核该款义务的主体层级和损失要件，不推定具体政府有管辖权，也不判断履行是否公平合理。"
     assumptions := ["按同一受损者、同一损失逐事件核对，不能跨事件拼接。"]
     externalFacts := ["候选人民政府层级、当事人身份、各事件因果关系及损失是否为直接经济损失。"] },
   fun level party cause direct =>
     let inScope := match level with
       | none => FactStatus.undetermined
       | some l => FactStatus.ofBool (levels.expected.contains l)
     let linked := fun a => (party a).and (cause a)
     inScope.and (direct.and (anyFact affectedParties.expected linked))⟩

theorem duty_iff (l : Option Level) (p c : Affected → FactStatus) (d : FactStatus) :
    duty.expected l p c d = .established ↔
      (l = some .county ∨ l = some .aboveCounty) ∧ d = .established ∧
      ((p .expropriated = .established ∧ c .expropriated = .established) ∨
       (p .requisitioned = .established ∧ c .requisitioned = .established)) := by
  simp only [duty, affectedParties, anyFact, List.map, List.foldr, or_negated,
    FactStatus.and_eq_established_iff, or_iff]
  cases l with
  | none => simp
  | some l => cases l <;> simp [levels, FactStatus.ofBool]

/-- 层级未明不会证成义务；已否定直接经济损失时仍可排除此款。 -/
theorem unknown_level (p c : Affected → FactStatus) (d : FactStatus) :
    duty.expected none p c d ≠ .established ∧
    duty.expected none p c .negated = .negated := by
  simp [duty_iff]
  rfl

/-- 层级未明而其余实体要件均已证成时，补偿义务保持待定而非直接否定。 -/
theorem unknown_level_undetermined (p c : Affected → FactStatus)
    (h : (p .expropriated = .established ∧ c .expropriated = .established) ∨
         (p .requisitioned = .established ∧ c .requisitioned = .established)) :
    duty.expected none p c .established = .undetermined := by
  simp only [duty, affectedParties, anyFact, List.map, List.foldr, or_negated]
  rcases h with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · simp [hp, hc, FactStatus.and, FactStatus.or]
  · cases p .expropriated <;> cases c .expropriated <;> simp [hp, hc, FactStatus.and, FactStatus.or]

-- 身份和原因分属不同事件，即使达到县级也不能拼接。
example : duty.expected (some .county)
    (fun a => .ofBool (a == .expropriated)) (fun a => .ofBool (a == .requisitioned))
    .established = .negated := by decide
example : duty.expected (some .county) (fun _ => .established)
    (fun a => .ofBool (a == .requisitioned)) .established = .established := by decide
example : duty.expected (some .belowCounty) (fun _ => .established)
    (fun _ => .established) .established = .negated := by decide

@[legal_source] def art58p2 : LawSource.SourceText where
  provision := .fromFamily defenseFamily .revised2020 58 "2"
  quotation := "公民和组织因国防建设和军事活动在经济上受到直接损失的，可以依照国家有关规定获得补偿。"

/-- 公民和组织分别可以成为受损主体。 -/
@[legal_model, legal_non_action] inductive Claimant where
  | citizen | organization
  deriving DecidableEq

@[legal_model] def claimants : LegalModel (List Claimant) :=
  ⟨{ source := art58p2
     methods := [.literal]
     conclusion := "公民和组织分别可以成为受损主体。"
     scopeNote := "不移入第一款的训练或任务条件。" }, [.citizen, .organization]⟩

@[legal_model] def claimantsMapping : LegalModel.EnumerationMapping claimants where
  entries := [("公民", [.citizen]), ("组织", [.organization])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 国防建设和军事活动按并列的致损事由理解。 -/
@[legal_model, legal_non_action] inductive Origin where
  | construction | militaryActivity
  deriving DecidableEq

@[legal_model] def origins : LegalModel (List Origin) :=
  ⟨{ source := art58p2
     methods := [.literal]
     conclusion := "国防建设和军事活动按并列的致损事由理解。"
     scopeNote := "标识损失来源，不描述实施行为或授予权限。" }, [.construction, .militaryActivity]⟩

@[legal_model] def originsMapping : LegalModel.EnumerationMapping origins where
  entries := [("国防建设", [.construction]), ("军事活动", [.militaryActivity])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 能否进入依国家有关规定获得补偿的范围。身份与原因分别核查，未核定不记为否定。 -/
@[legal_model] def eligibility : LegalModel
    ((Claimant → FactStatus) → (Origin → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art58p2
     methods := [.literal]
     conclusion := "公民或组织因任一列明事由受到直接经济损失，可以依照国家有关规定获得补偿。"
     scopeNote := "不要求先有征收征用，不据此指定给付机关或认定实际获偿。"
     assumptions := ["并列事由按各自足以致损理解，不要求同时发生。"]
     externalFacts := ["主体资格、各事由与该项损失的因果关系、损失的直接性和经济性质。"] },
   fun who cause direct =>
     (anyFact claimants.expected who).and
       (direct.and (anyFact origins.expected cause))⟩

theorem eligibility_iff (w : Claimant → FactStatus) (c : Origin → FactStatus) (d : FactStatus) :
    eligibility.expected w c d = .established ↔
      (w .citizen = .established ∨ w .organization = .established) ∧ d = .established ∧
      (c .construction = .established ∨ c .militaryActivity = .established) := by
  simp only [eligibility, claimants, origins, anyFact, List.map, List.foldr, or_negated,
    FactStatus.and_eq_established_iff, or_iff]

/-- 主体已核定且损失直接，一项原因否定、另一项待核时不能径行拒绝。 -/
theorem cause_pending (w : Claimant → FactStatus) (h : w .organization = .established) :
    eligibility.expected w (fun o => if o = .construction then .negated else .undetermined)
      .established = .undetermined := by
  simp only [eligibility, claimants, origins, anyFact, List.map, List.foldr, or_negated, h]
  cases w .citizen <;> rfl

/-- 同一损失仅属间接损失时，两款均不能据此成立，其他救济另查。 -/
theorem indirect_loss (l : Option Level) (p c : Affected → FactStatus)
    (w : Claimant → FactStatus) (o : Origin → FactStatus) :
    duty.expected l p c .negated = .negated ∧
    eligibility.expected w o .negated = .negated := by
  constructor
  · cases l with
    | none => rfl
    | some l => cases l <;> rfl
  · change (anyFact claimants.expected w).and .negated = .negated
    cases anyFact claimants.expected w <;> rfl

-- 仅有国防建设致损且未被征收征用的组织，两款结论可以不同。
example :
    eligibility.expected (fun a => .ofBool (a == .organization))
      (fun o => .ofBool (o == .construction)) .established = .established ∧
    duty.expected (some .county) (fun _ => .negated) (fun _ => .negated)
      .established = .negated := by decide

/-! ## 逐条原文—规则机器核验对照 -/

@[legal_source] def art51p1 : LawSource.SourceText where
  provision := .fromFamily defenseFamily .revised2020 51 "1"
  quotation := "国家根据国防动员需要，可以依法征收、征用组织和个人的设备设施、交通工具、场所和其他财产。"

/-- 第51条、第58条各规范单元。 -/
@[legal_model, legal_non_action] inductive DefenseRule where
  | mobilizationExpropriation
  | expropriationCompensation
  | participantDuties
  | participantTreatment
  | economicLossCompensation
  deriving DecidableEq, Repr

@[legal_model] def art51p1Scope : LegalModel (List DefenseRule) :=
  art51p1.literalModel
    "国家根据国防动员需要可以依法征收、征用组织和个人的列明财产。"
    "对应第51条第1款权限，不判断具体征收、征用的程序或机关。"
    [.mobilizationExpropriation]
    (supporting := [⟨art51p2, .relatedProvision, "同条第2款规定相应补偿。"⟩])

@[legal_model] def art51p1Mapping : LegalModel.EnumerationMapping art51p1Scope :=
  art51p1Scope.mapSingle "国家根据国防动员需要，可以依法征收、征用组织和个人的设备设施、交通工具、场所和其他财产"

@[norm_projection] def art51p1Projection : LegalModel.EnumerationProjection art51p1Scope :=
  art51p1Mapping.statement .authority "国家"
    (decode := art51p1Mapping.decodeExact
      "根据国防动员需要，依法征收、征用组织和个人的设备设施、交通工具、场所和其他财产"
      "国家根据国防动员需要，可以依法征收、征用组织和个人的设备设施、交通工具、场所和其他财产")
    (prerequisites := ["国防动员需要"])

@[legal_model] def art51p2Scope : LegalModel (List DefenseRule) :=
  ⟨duty.reading, [.expropriationCompensation]⟩

@[legal_model] def art51p2Mapping : LegalModel.EnumerationMapping art51p2Scope :=
  art51p2Scope.mapSingle "县级以上人民政府对被征收、征用者因征收、征用所造成的直接经济损失，按照国家有关规定给予公平、合理的补偿"

@[norm_projection] def art51p2Projection : LegalModel.EnumerationProjection art51p2Scope :=
  art51p2Mapping.statement .duty "县级以上人民政府"
    (decode := art51p2Mapping.decodeWrapped "县级以上人民政府")
    (prerequisites := ["因征收、征用造成直接经济损失"])

/-- 第58条第1款前半句：参加军事训练和担负任务时的职责义务。 -/
@[legal_model] def art58p1DutyScope : LegalModel (List DefenseRule) :=
  ({ provision := .fromFamily defenseFamily .revised2020 58 "1"
     quotation := "民兵、预备役人员和其他公民依法参加军事训练，担负战备勤务、防卫作战、非战争军事行动等任务时，应当履行自己的职责和义务；" } :
      LawSource.SourceText).literalModel
    "民兵、预备役人员和其他公民依法参加军事训练或担负列明任务时，应当履行职责和义务。"
    "对应第58条第1款前半句，不列举具体职责内容。"
    [.participantDuties]

@[legal_model] def art58p1DutyMapping : LegalModel.EnumerationMapping art58p1DutyScope :=
  art58p1DutyScope.mapSingle "民兵、预备役人员和其他公民依法参加军事训练，担负战备勤务、防卫作战、非战争军事行动等任务时，应当履行自己的职责和义务"

@[norm_projection] def art58p1DutyProjection : LegalModel.EnumerationProjection art58p1DutyScope :=
  art58p1DutyMapping.statement .duty "民兵、预备役人员和其他公民"
    (decode := art58p1DutyMapping.decodeWrapped "民兵、预备役人员和其他公民")
    (prerequisites := ["依法参加军事训练，担负战备勤务、防卫作战、非战争军事行动等任务时"])

/-- 第58条第1款后半句：国家和社会保障待遇并实行抚恤优待。 -/
@[legal_model] def art58p1TreatmentScope : LegalModel (List DefenseRule) :=
  ({ provision := .fromFamily defenseFamily .revised2020 58 "1"
     quotation := "国家和社会保障其享有相应的待遇，按照有关规定对其实行抚恤优待。" } :
      LawSource.SourceText).literalModel
    "国家和社会保障前述人员享有相应待遇，并按有关规定实行抚恤优待。"
    "对应第58条第1款后半句，回指前句所述依法参加军事训练或担负列明任务人员，不可脱离前句参与要件作无条件给付；不计算待遇或抚恤标准。"
    [.participantTreatment]

@[legal_model] def art58p1TreatmentMapping : LegalModel.EnumerationMapping art58p1TreatmentScope :=
  art58p1TreatmentScope.mapSingle "国家和社会保障其享有相应的待遇，按照有关规定对其实行抚恤优待"

@[norm_projection] def art58p1TreatmentProjection :
    LegalModel.EnumerationProjection art58p1TreatmentScope :=
  art58p1TreatmentMapping.statement .duty "国家和社会"
    (decode := art58p1TreatmentMapping.decodeWrapped "国家和社会")

@[legal_model] def art58p2Scope : LegalModel (List DefenseRule) :=
  ⟨eligibility.reading, [.economicLossCompensation]⟩

@[legal_model] def art58p2Mapping : LegalModel.EnumerationMapping art58p2Scope :=
  art58p2Scope.mapSingle "公民和组织因国防建设和军事活动在经济上受到直接损失的，可以依照国家有关规定获得补偿"

@[norm_projection] def art58p2Projection : LegalModel.EnumerationProjection art58p2Scope :=
  art58p2Mapping.statement .right "公民和组织"
    (decode := art58p2Mapping.decodeWrapped "公民和组织")
    (prerequisites := ["因国防建设和军事活动在经济上受到直接损失"])

end CnLaw.Semantics.NationalDefense
