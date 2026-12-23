import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国国家勋章和国家荣誉称号法》礼遇、保管、追授、管理与施行（第11–12、14–17、19–21条）

2015 年 12 月 27 日通过，依第二十一条自 2016 年 1 月 1 日起施行（全国目录 `cn_02_041`，
官方文本锚点 `lexifina/china-law@8cfb75cfc5/法律/国家勋章和国家荣誉称号法`）。

## 已建模条款与阅读导航
1. **第11条（尊重、崇高礼遇与国家规定待遇）**：`privilegeModel` 核对获得者三类受尊重、受邀礼遇及待遇资格。
2. **第12条（功绩与事迹宣传）**：`publicityModel` 核对国家和社会通过多种形式宣传获得者卓越功绩和杰出事迹。
3. **第14条（按规定佩带与妥善保管）**：`recipientCareModel` 核对获得者依规佩带并妥善保管勋章、奖章及证书。
4. **第15条（去世后保存顺位与营利性使用禁令）**：`posthumousCustodyModel` 与 `profitProhibitionModel`
   分别刻画继承人/指定人保存、无继承人且无被指定人时国家可以收存的互斥顺位，以及严禁出售、出租或用于其他营利性活动的绝对禁令（去世后仍持续约束）。
5. **第16条与第21条（本法施行日与施行后去世追授边界）**：使用精确公历 `CnLaw.TimePeriod.Ymd` 刻画
   `2016-01-01` 施行边界，并就第16条“本法施行后去世的”在施行日当天（`2016-01-01`）是否包含的问题，
   并列登记两种 `.unverified` 候选解释并证出 `DisagreeOn` 精确分歧见证。
6. **第17条（获得者保持荣誉与模范守法义务）**：`recipientConductModel` 核对四项自律义务。
7. **第19条（具体事项办理机构）**：`workOfficeHandlingModel` 核对国家功勋荣誉表彰有关工作机构的办理职责。
8. **第20条（国务院、中央军委各自职权范围内表彰奖励工作）**：`parallelCommendationModel` 核对两机关在各自职权范围内开展表彰奖励的边界。

## 共用计算口径与模型边界
- 全部事实输入使用三态 `FactStatus`，日期使用 `CnLaw.TimePeriod.Ymd` 并对无效公历日期及缺失日期失败关闭为 `.undetermined`。
- 第13条（终身享有例外）与第18条（撤销实体条件）已由 `CnLaw.Semantics.Constitutional.StateHonors.Revocation` 建模，本模块不重复登记。
-/

namespace CnLaw.Semantics.Constitutional.StateHonors.RightsCustodyAndAdministration

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod
open CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "三态列表析取聚合助手，空列表无肯定证据"]
private def anyOf {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_auxiliary "三态析取肯定充要引理"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定肯定充要引理"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三态合取否定充要引理"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定之否定充要引理"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三态空列表全合取不为否定引理"]
private theorem all_nil_negated : (FactStatus.all [] = .negated) ↔ False := by decide

@[legal_auxiliary "三态非空全合取否定充要引理"]
private theorem all_cons_negated (x : FactStatus) (xs : List FactStatus) :
    FactStatus.all (x :: xs) = .negated ↔ x = .negated ∨ FactStatus.all xs = .negated := by
  simp only [FactStatus.all, and_negated_iff]

@[legal_auxiliary "三态列表析取否定全称引理"]
private theorem anyOf_negated_iff {α : Type} (xs : List α) (f : α → FactStatus) :
    anyOf xs f = .negated ↔ ∀ x ∈ xs, f x = .negated := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    change (f x).or (anyOf xs f) = .negated ↔ _
    simp [FactStatus.or_eq_negated_iff, ih]

@[legal_auxiliary "三态列表析取肯定存在性引理"]
private theorem anyOf_established_iff {α : Type} (xs : List α) (f : α → FactStatus) :
    anyOf xs f = .established ↔ ∃ x ∈ xs, f x = .established := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    change (f x).or (anyOf xs f) = .established ↔ _
    simp [or_established_iff, ih]

/-! ## 第11条：尊重、崇高礼遇与国家规定待遇 -/

/-- 第11条明列的获得者受尊重、礼遇与待遇项目。 -/
@[legal_model, legal_non_action] inductive HonorPrivilegeKind where
  | stateAndSocietyRespect
  | stateCelebrationAndMajorEventInvitation
  | statePrescribedBenefits
  deriving DecidableEq, Repr

@[legal_model] def honorPrivileges : LegalModel (List HonorPrivilegeKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 11) "1"
    "国家勋章和国家荣誉称号获得者应当受到国家和社会的尊重，享有受邀参加国家庆典和其他重大活动等崇高礼遇和国家规定的待遇。").literalModel
    "获得者享有国家和社会尊重、受邀参加国家庆典和其他重大活动等崇高礼遇以及国家规定的待遇。"
    "“等崇高礼遇”保留开放性，具体待遇标准依国家有关规定另核。"
    [.stateAndSocietyRespect, .stateCelebrationAndMajorEventInvitation, .statePrescribedBenefits]

@[legal_model] def honorPrivilegesMap : EnumerationMapping honorPrivileges :=
  honorPrivileges.mapAtoms
    [("国家和社会的尊重", .stateAndSocietyRespect),
     ("受邀参加国家庆典和其他重大活动等崇高礼遇", .stateCelebrationAndMajorEventInvitation),
     ("国家规定的待遇", .statePrescribedBenefits)]

/-- 第11条礼遇与待遇享有核查输入。 -/
@[legal_model] structure PrivilegeFacts where
  isHonorRecipient : FactStatus
  revokedUnderLaw : FactStatus
  recipientAlive : FactStatus
  hasStatePrescribedBenefitBasis : FactStatus
  requestedPrivilege : HonorPrivilegeKind
  deriving DecidableEq, Repr

/-- 第11条：按礼遇与待遇类别分别核查享有条件（受尊重不因去世终止；受邀参加庆典活动须在世；国家规定待遇须另核具体待遇依据）。 -/
@[legal_model] def privilegeModel : LegalModel (PrivilegeFacts → FactStatus) :=
  honorPrivileges.withExpected
    (fun p =>
      let unrevoked := p.isHonorRecipient.and p.revokedUnderLaw.not
      match p.requestedPrivilege with
      | .stateAndSocietyRespect => unrevoked
      | .stateCelebrationAndMajorEventInvitation => unrevoked.and p.recipientAlive
      | .statePrescribedBenefits => unrevoked.and p.hasStatePrescribedBenefitBasis)
    (conclusion := "未依法被撤销的获得者均应当受到国家和社会尊重；受邀参加国家庆典和其他重大活动等礼遇以在世为前提；国家规定的待遇须结合国家具体待遇规定核定。")
    (scopeNote := "不替代具体待遇细则或特定庆典邀请名额安排；撤销状态依第13、18条另核。")

theorem art11_privilege_iff (p : PrivilegeFacts) :
    (privilegeModel.expected p = .established ↔
      p.isHonorRecipient = .established ∧
      p.revokedUnderLaw = .negated ∧
      (match p.requestedPrivilege with
        | .stateAndSocietyRespect => True
        | .stateCelebrationAndMajorEventInvitation => p.recipientAlive = .established
        | .statePrescribedBenefits => p.hasStatePrescribedBenefitBasis = .established)) ∧
    (privilegeModel.expected p = .negated ↔
      p.isHonorRecipient = .negated ∨
      p.revokedUnderLaw = .established ∨
      (match p.requestedPrivilege with
        | .stateAndSocietyRespect => False
        | .stateCelebrationAndMajorEventInvitation => p.recipientAlive = .negated
        | .statePrescribedBenefits => p.hasStatePrescribedBenefitBasis = .negated)) := by
  rcases p with ⟨rec, rev, alive, basis, kind⟩
  cases kind <;>
    simp [privilegeModel, LegalModel.withExpected, FactStatus.and_eq_established_iff,
      and_negated_iff, not_established_iff, not_negated_iff, and_assoc, or_assoc]

/-! ## 第12条：多种形式宣传功绩和事迹 -/

/-- 第12条明列的宣传主体。 -/
@[legal_model, legal_non_action] inductive PublicityActor where
  | state
  | society
  deriving DecidableEq, Repr

@[legal_model] def publicityActors : LegalModel (List PublicityActor) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 12) "1"
    "国家和社会通过多种形式，宣传国家勋章和国家荣誉称号获得者的卓越功绩和杰出事迹。").literalModel
    "国家与社会共同承担通过多种形式宣传获得者卓越功绩和杰出事迹的职责。"
    "不限定具体宣传媒介或场次。"
    [.state, .society]

@[legal_model] def publicityActorsMap : EnumerationMapping publicityActors :=
  publicityActors.mapAtoms [("国家", .state), ("社会", .society)]

/-- 第12条宣传核查输入。 -/
@[legal_model] structure PublicityFacts where
  isHonorRecipient : FactStatus
  actorParticipates : PublicityActor → FactStatus
  publicizesMeritsAndDeeds : FactStatus

/-- 第12条：判断宣传活动是否符合第12条主体与内容要求。 -/
@[legal_model] def publicityModel : LegalModel (PublicityFacts → FactStatus) :=
  publicityActors.withExpected
    (fun f =>
      FactStatus.all
        [f.isHonorRecipient, anyOf publicityActors.expected f.actorParticipates,
         f.publicizesMeritsAndDeeds])
    (conclusion := "针对国家勋章或国家荣誉称号获得者，由国家或社会通过多种形式宣传其卓越功绩和杰出事迹的，符合第12条要求。")
    (scopeNote := "仅核对第12条正面宣传要件，不评价具体宣传内容的真实性或著作权问题。")

theorem art12_publicity_iff (f : PublicityFacts) :
    (publicityModel.expected f = .established ↔
      f.isHonorRecipient = .established ∧
      (f.actorParticipates .state = .established ∨
        f.actorParticipates .society = .established) ∧
      f.publicizesMeritsAndDeeds = .established) ∧
    (publicityModel.expected f = .negated ↔
      f.isHonorRecipient = .negated ∨
      (f.actorParticipates .state = .negated ∧
        f.actorParticipates .society = .negated) ∨
      f.publicizesMeritsAndDeeds = .negated) := by
  constructor
  · simp [publicityModel, LegalModel.withExpected, publicityActors,
      LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, anyOf_established_iff]
  · simp [publicityModel, LegalModel.withExpected, publicityActors,
      LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false, anyOf_negated_iff]

/-! ## 第14条：按规定佩带与妥善保管义务 -/

/-- 第14条明列的获得者两项日常义务。 -/
@[legal_model, legal_action] inductive RecipientCareDuty where
  | wearPerRegulations
  | safekeepItems
  deriving DecidableEq, Repr

@[legal_model] def recipientCareDuties : LegalModel (List RecipientCareDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 14) "1"
    "国家勋章和国家荣誉称号获得者应当按照规定佩带国家勋章、国家荣誉称号奖章，妥善保管勋章、奖章及证书。").literalModel
    "获得者须同时履行按规定佩带勋章/奖章和妥善保管勋章、奖章及证书两项义务。"
    "具体佩带场合与方式按国家有关佩带规定另核。"
    [.wearPerRegulations, .safekeepItems]

@[legal_model] def recipientCareDutiesMap : EnumerationMapping recipientCareDuties :=
  recipientCareDuties.mapAtoms
    [("按照规定佩带国家勋章、国家荣誉称号奖章", .wearPerRegulations),
     ("妥善保管勋章、奖章及证书", .safekeepItems)]

@[legal_model] def recipientCareActionAdapter :
    LegalModel (RecipientCareDuty → List Shared.ActionVocabulary.Action) :=
  recipientCareDuties.withExpected
    (fun
      | .wearPerRegulations => [.comply]
      | .safekeepItems => [.protect])
    (conclusion := "按规定佩带对应遵守规范，妥善保管对应保护实物与证书。")
    (scopeNote := "仅记录抽象动作词义成分，不创设额外罚则。")

/-- 第14条履行核查输入。 -/
@[legal_model] structure RecipientCareFacts where
  isHonorRecipient : FactStatus
  dutyFulfilled : RecipientCareDuty → FactStatus

/-- 第14条：核对获得者是否同时履行按规定佩带与妥善保管两项义务。 -/
@[legal_model] def recipientCareModel : LegalModel (RecipientCareFacts → FactStatus) :=
  recipientCareDuties.withExpected
    (fun c =>
      FactStatus.all
        [c.isHonorRecipient, c.dutyFulfilled .wearPerRegulations, c.dutyFulfilled .safekeepItems])
    (conclusion := "获得者须同时按规定佩带且妥善保管勋章、奖章及证书，任一项违反即未完整履行第14条义务。")
    (scopeNote := "限在世获得者本人的佩带与保管义务；去世后实物保存见第15条第一款。")

theorem art14_care_iff (c : RecipientCareFacts) :
    (recipientCareModel.expected c = .established ↔
      c.isHonorRecipient = .established ∧
      c.dutyFulfilled .wearPerRegulations = .established ∧
      c.dutyFulfilled .safekeepItems = .established) ∧
    (recipientCareModel.expected c = .negated ↔
      c.isHonorRecipient = .negated ∨
      c.dutyFulfilled .wearPerRegulations = .negated ∨
      c.dutyFulfilled .safekeepItems = .negated) := by
  constructor
  · simp only [recipientCareModel, LegalModel.withExpected, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [recipientCareModel, LegalModel.withExpected, all_cons_negated, all_nil_negated, or_false]

/-! ## 第15条：去世后保存顺位与营利性使用禁令 -/

/-- 第15条第一款明列的去世后实物保存主体顺位类别。 -/
@[legal_model, legal_non_action] inductive PosthumousCustodianKind where
  | heir
  | designatedPerson
  | stateCustody
  deriving DecidableEq, Repr

@[legal_model] def posthumousCustodians : LegalModel (List PosthumousCustodianKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 15) "1"
    "国家勋章和国家荣誉称号获得者去世的，其获得的勋章、奖章及证书由其继承人或者指定的人保存；没有继承人或者被指定人的，可以由国家收存。").literalModel
    "获得者去世后，优先由继承人或指定的人保存；仅在既无继承人又无被指定人时，方可由国家收存。"
    "两级顺位互斥；继承人与被指定人之间的内部顺位由民法或遗嘱另核，本条未强制排他。"
    [.heir, .designatedPerson, .stateCustody]

@[legal_model] def posthumousCustodiansMap : EnumerationMapping posthumousCustodians :=
  posthumousCustodians.mapAtoms
    [("继承人", .heir), ("指定的人", .designatedPerson), ("国家收存", .stateCustody)]

/-- 第15条第二款明列的禁止营利性行为方式。 -/
@[legal_model, legal_action] inductive ProhibitedCommercialUse where
  | sell
  | rentOut
  | otherProfitMakingActivity
  deriving DecidableEq, Repr

@[legal_model] def prohibitedCommercialUses : LegalModel (List ProhibitedCommercialUse) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 15) "2"
    "国家勋章、国家荣誉称号奖章及证书不得出售、出租或者用于从事其他营利性活动。").literalModel
    "勋章、奖章及证书严禁出售、出租或用于从事其他营利性活动。"
    "该禁令指向物品本身，不因获得者去世或转移保存而解除。"
    [.sell, .rentOut, .otherProfitMakingActivity]

@[legal_model] def prohibitedCommercialUsesMap :
    EnumerationMapping prohibitedCommercialUses :=
  prohibitedCommercialUses.mapAtoms
    [("出售", .sell), ("出租", .rentOut), ("用于从事其他营利性活动", .otherProfitMakingActivity)]

@[legal_model] def prohibitedCommercialActionAdapter :
    LegalModel (ProhibitedCommercialUse → List Shared.ActionVocabulary.Action) :=
  prohibitedCommercialUses.withExpected
    (fun
      | .sell => [.sell]
      | .rentOut => [.leaseOut]
      | .otherProfitMakingActivity => [.conduct])
    (conclusion := "出售对应出卖，出租对应对外出租，其他营利性活动对应实施营利行为。")
    (scopeNote := "仅记录抽象动作词义，具体违法责任依有关法律另核。")

/-- 第15条第一款去世后保存顺位核查输入。 -/
@[legal_model] structure PosthumousCustodyFacts where
  holderDeceased : FactStatus
  hasHeir : FactStatus
  hasDesignatedPerson : FactStatus
  deriving DecidableEq, Repr

/-- 第15条第一款：依次输出（继承人/指定人保存是否触发，国家可以收存是否触发）。 -/
@[legal_model] def posthumousCustodyModel :
    LegalModel (PosthumousCustodyFacts → FactStatus × FactStatus) :=
  posthumousCustodians.withExpected
    (fun c =>
      let privateSave := c.holderDeceased.and (c.hasHeir.or c.hasDesignatedPerson)
      let stateCollect := c.holderDeceased.and (c.hasHeir.not.and c.hasDesignatedPerson.not)
      (privateSave, stateCollect))
    (conclusion := "获得者去世且存在继承人或被指定人时，由其保存；仅当获得者去世且继承人与被指定人均核定不存在时，国家收存通道方触发。")
    (scopeNote := "“没有继承人或者被指定人的”在自然语境中指二者皆无；若仅排除其一而另一项未核定，国家收存保持未定。")

/-- 第15条第一款顺位全称三态充要条件与严格互斥性。 -/
theorem art15_custody_iff_and_exclusive (c : PosthumousCustodyFacts) :
    ((posthumousCustodyModel.expected c).1 = .established ↔
      c.holderDeceased = .established ∧
      (c.hasHeir = .established ∨ c.hasDesignatedPerson = .established)) ∧
    ((posthumousCustodyModel.expected c).1 = .negated ↔
      c.holderDeceased = .negated ∨
      (c.hasHeir = .negated ∧ c.hasDesignatedPerson = .negated)) ∧
    ((posthumousCustodyModel.expected c).2 = .established ↔
      c.holderDeceased = .established ∧
      c.hasHeir = .negated ∧ c.hasDesignatedPerson = .negated) ∧
    ((posthumousCustodyModel.expected c).2 = .negated ↔
      c.holderDeceased = .negated ∨
      c.hasHeir = .established ∨ c.hasDesignatedPerson = .established) ∧
    ¬ ((posthumousCustodyModel.expected c).1 = .established ∧
       (posthumousCustodyModel.expected c).2 = .established) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [posthumousCustodyModel, LegalModel.withExpected, FactStatus.and_eq_established_iff,
      or_established_iff]
  · simp only [posthumousCustodyModel, LegalModel.withExpected, and_negated_iff,
      FactStatus.or_eq_negated_iff]
  · simp only [posthumousCustodyModel, LegalModel.withExpected, FactStatus.and_eq_established_iff,
      not_established_iff]
  · simp only [posthumousCustodyModel, LegalModel.withExpected, and_negated_iff, not_negated_iff]
  · intro ⟨h1, h2⟩
    simp only [posthumousCustodyModel, LegalModel.withExpected, FactStatus.and_eq_established_iff,
      or_established_iff, not_established_iff] at h1 h2
    rcases h1.2 with hh | hd
    · rw [hh] at h2; cases h2.2.1
    · rw [hd] at h2; cases h2.2.2

/-- 无论继承人或被指定人哪一方被否定而另一方未查明，在获得者已去世时国家收存均严格保持 `.undetermined`。 -/
theorem art15_state_custody_pending_if_designee_unknown (a b : FactStatus)
    (hPending : (a = .negated ∧ b = .undetermined) ∨ (a = .undetermined ∧ b = .negated)) :
    (posthumousCustodyModel.expected ⟨.established, a, b⟩).2 = .undetermined := by
  rcases hPending with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- 第15条第二款：判断针对勋章、奖章或证书的行为是否触发营利性使用禁令。 -/
@[legal_model] def profitProhibitionModel :
    LegalModel ((ProhibitedCommercialUse → FactStatus) → FactStatus) :=
  prohibitedCommercialUses.withExpected
    (fun uses => anyOf prohibitedCommercialUses.expected uses)
    (conclusion := "出售、出租或用于从事其他营利性活动任一成立，即违反第15条第二款绝对禁令。")
    (scopeNote := "对物品本身持续有效，不因获得者去世或依法交由继承人/指定人保存而豁免。")

theorem art15_profit_ban_iff (uses : ProhibitedCommercialUse → FactStatus) :
    (profitProhibitionModel.expected uses = .established ↔
      uses .sell = .established ∨
      uses .rentOut = .established ∨
      uses .otherProfitMakingActivity = .established) ∧
    (profitProhibitionModel.expected uses = .negated ↔
      uses .sell = .negated ∧
      uses .rentOut = .negated ∧
      uses .otherProfitMakingActivity = .negated) := by
  constructor
  · simp [profitProhibitionModel, LegalModel.withExpected, prohibitedCommercialUses,
      LawSource.SourceText.literalModel, LegalModel.literal, anyOf_established_iff]
  · simp [profitProhibitionModel, LegalModel.withExpected, prohibitedCommercialUses,
      LawSource.SourceText.literalModel, LegalModel.literal, anyOf_negated_iff]

/-- 跨款全称对照：对任意去世保管场景 `c`（无论在世、继承人保存或国家收存），
只要存在任一营利性使用行为，第15条第2款绝对禁令恒成立。 -/
theorem art15_profit_ban_survives_custody_transfer (c : PosthumousCustodyFacts)
    (uses : ProhibitedCommercialUse → FactStatus)
    (hSale : uses .sell = .established ∨ uses .rentOut = .established ∨
      uses .otherProfitMakingActivity = .established) :
    profitProhibitionModel.expected uses = .established ∧
    (c.holderDeceased = .established → (c.hasHeir = .established ∨ c.hasDesignatedPerson = .established) →
      (posthumousCustodyModel.expected c).1 = .established) := by
  refine ⟨(art15_profit_ban_iff uses).1.mpr hSale, ?_⟩
  intro hd hh
  exact (art15_custody_iff_and_exclusive c).1.mpr ⟨hd, hh⟩

/-! ## 第21条与第16条：本法施行日（2016-01-01）与施行后去世追授边界 -/

/-- 本法第21条规定的施行日：2016 年 1 月 1 日。 -/
@[legal_model] def commencementDate : Ymd := ⟨2016, 1, 1⟩

/-- 第21条：按精确公历日期判断本法是否已施行（无效日期失败关闭为 `.undetermined`）。 -/
@[legal_model] def inForceOnModel : LegalModel (Ymd → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 21) "1" "本法自2016年1月1日起施行。").literalModel
    "本法自 2016 年 1 月 1 日（含当日）起施行；早于该日尚未施行，非法公历日期保留未定。"
    "仅刻画整法施行起算日期边界，不推定具体案件的溯及力或过渡适用。"
    (fun d => if !d.valid then .undetermined else FactStatus.ofBool (commencementDate.le d))
    (assumptions := ["采用 `CnLaw.TimePeriod.Ymd` 公历校验，对非法日期（如 2 月 30 日）返回 `.undetermined`。"])
    (externalFacts := ["待核查事件发生的实际公历日期。"])

theorem art21_commencement_boundaries :
    inForceOnModel.expected ⟨2015, 12, 31⟩ = .negated ∧
    inForceOnModel.expected ⟨2016, 1, 1⟩ = .established ∧
    inForceOnModel.expected ⟨2016, 1, 2⟩ = .established ∧
    inForceOnModel.expected ⟨2016, 2, 30⟩ = .undetermined := by
  decide

/-- 第21条全称刻画：对任意公历日期 `d`，有效且不早于 2016-01-01 为成立，早于为否定，非法日期保持未定。 -/
theorem art21_in_force_iff (d : Ymd) :
    (inForceOnModel.expected d = .established ↔ d.valid = true ∧ commencementDate.le d = true) ∧
    (inForceOnModel.expected d = .negated ↔ d.valid = true ∧ commencementDate.le d = false) ∧
    (inForceOnModel.expected d = .undetermined ↔ d.valid = false) := by
  simp only [inForceOnModel, LawSource.SourceText.literalModel, LegalModel.literal]
  cases hv : d.valid <;> cases hle : commencementDate.le d <;> simp [FactStatus.ofBool]

/-- 第16条“本法施行后去世的”在施行日当天（2016-01-01）是否包含的两种待法学复核读法：
- `inclusiveOfEffectiveDay`：本法自 2016-01-01 零时起施行，施行日当天去世已属“施行后去世”（`2016-01-01 ≤ deathDate`）；
- `strictlyAfterEffectiveDay`：按字面严格区分“施行日”与“施行后”，仅次日起算（`2016-01-01 < deathDate`）。 -/
@[legal_auxiliary "用于并列对照第16条“本法施行后去世的”在2016-01-01当日的两种待复核口径，非条文明列枚举"]
inductive PosthumousDateReading where
  | inclusiveOfEffectiveDay
  | strictlyAfterEffectiveDay
  deriving DecidableEq, Repr

/-- 第16条追授核查输入。 -/
@[legal_model] structure PosthumousConferralFacts where
  outstandingContributionInLifetime : FactStatus
  meetsSubstantiveAwardCriteria : FactStatus
  deathDate : Option Ymd
  deriving DecidableEq, Repr

@[legal_auxiliary "按指定边界读法判定去世日期是否满足第16条“本法施行后去世的”，缺失或非法日期失败关闭为未定"]
def posthumousDateQualifies (r : PosthumousDateReading) (deathDate : Option Ymd) : FactStatus :=
  match deathDate with
  | none => .undetermined
  | some d =>
    if !d.valid then .undetermined
    else
      match r with
      | .inclusiveOfEffectiveDay => FactStatus.ofBool (commencementDate.le d)
      | .strictlyAfterEffectiveDay => FactStatus.ofBool (commencementDate.lt d)

/-- 第16条：在给定施行日边界读法下，判断已故杰出人士是否具备追授资格。 -/
@[legal_model] def posthumousConferralModel :
    LegalModel (PosthumousDateReading → PosthumousConferralFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 16) "1"
    "生前作出突出贡献符合本法规定授予国家勋章、国家荣誉称号条件的人士，本法施行后去世的，可以向其追授国家勋章、国家荣誉称号。").literalModel
    "追授须同时满足生前作出突出贡献、符合本法授予条件以及本法施行后去世三项要件；其中施行日当天（2016-01-01）去世是否落入“本法施行后去世的”并列保留两种未核验读法。"
    "本条为许可性规范（“可以向其追授”），满足条件不等于自动授予，仍须履行法定授予程序。"
    (fun r f =>
      FactStatus.all
        [f.outstandingContributionInLifetime, f.meetsSubstantiveAwardCriteria,
         posthumousDateQualifies r f.deathDate])
    (methods := [.literal, .systematic])
    (supporting := [inForceOnModel.asRelatedSupport "第21条规定本法自 2016 年 1 月 1 日起施行。"])
    (assumptions := ["去世日期采用精确公历 `Ymd`，缺失或非法公历日期保持 `.undetermined`。"])
    (externalFacts := ["生前突出贡献、是否符合第3或第4条授予条件及实际去世公历日期。"])

/-- 将第16条施行日当日的两种读法均登记为 `.unverified` 的 `Interpretation.Candidate`，不预设择一。 -/
@[legal_model] def art16DateCandidate (r : PosthumousDateReading) :
    Interpretation.Candidate PosthumousConferralFacts where
  id := match r with
    | .inclusiveOfEffectiveDay => "state_honors.art16.inclusiveOfEffectiveDay"
    | .strictlyAfterEffectiveDay => "state_honors.art16.strictlyAfterEffectiveDay"
  provisionId := "cn_02_041#16.1"
  methods := match r with
    | .inclusiveOfEffectiveDay => [.systematic, .purposive]
    | .strictlyAfterEffectiveDay => [.literal]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《国家勋章和国家荣誉称号法》第16条“本法施行后去世的”施行当日边界对照（待法学复核）"
    scopeNote := "对照 2016-01-01 当日去世是否落入第16条追授时间范围"
  }
  status := .unverified
  applies := fun f =>
    f.outstandingContributionInLifetime = .established ∧
    f.meetsSubstantiveAwardCriteria = .established ∧
    f.deathDate.isSome = true
  holds := fun f => posthumousConferralModel.expected r f = .established

@[legal_model] def art16DateCandidateModel :
    LegalModel (PosthumousDateReading → Interpretation.Candidate PosthumousConferralFacts) :=
  posthumousConferralModel.withExpected art16DateCandidate
    (conclusion := "并列记录第16条施行日当日边界的两种待核候选解释，均标记为 unverified。")
    (scopeNote := "仅揭示 2016-01-01 单日边界差异，不构成有权法律解释。")

/-- 2015-12-31（施行前一日）去世在两种读法下均排除追授；2016-01-02 去世在满足生前要件时两种读法均肯定。 -/
theorem art16_unambiguous_dates (r : PosthumousDateReading) :
    posthumousConferralModel.expected r ⟨.established, .established, some ⟨2015, 12, 31⟩⟩ = .negated ∧
    posthumousConferralModel.expected r ⟨.established, .established, some ⟨2016, 1, 2⟩⟩ = .established ∧
    posthumousConferralModel.expected r ⟨.established, .established, none⟩ = .undetermined ∧
    posthumousConferralModel.expected r ⟨.established, .established, some ⟨2016, 2, 30⟩⟩ = .undetermined := by
  cases r <;> decide

/-- 第16条去世日期原始公历全称判定定理：
对任意边界读法 `r` 与任意可选日期 `deathDate : Option Ymd`，从原始公历日期直接证明：
1. 缺失或非法公历日期恒返回 `.undetermined`；
2. 合法公历日期 `d` 在 `inclusiveOfEffectiveDay` 下当且仅当不早于 `2016-01-01`（`Ymd.le ⟨2016, 1, 1⟩ d = true`）判 `.established`、否则 `.negated`；
3. 合法公历日期 `d` 在 `strictlyAfterEffectiveDay` 下当且仅当晚于 `2016-01-01`（`Ymd.lt ⟨2016, 1, 1⟩ d = true`）判 `.established`、否则 `.negated`。 -/
theorem art16_posthumous_date_raw_iff (r : PosthumousDateReading) (deathDate : Option Ymd) :
    (posthumousConferralModel.expected r ⟨.established, .established, deathDate⟩ =
      posthumousDateQualifies r deathDate) ∧
    (deathDate = none → posthumousDateQualifies r deathDate = .undetermined) ∧
    (∀ d : Ymd, deathDate = some d → d.valid = false →
      posthumousDateQualifies r deathDate = .undetermined) ∧
    (∀ d : Ymd, deathDate = some d → d.valid = true →
      match r with
      | .inclusiveOfEffectiveDay =>
        (posthumousDateQualifies r deathDate = .established ↔
          (⟨2016, 1, 1⟩ : Ymd).le d = true) ∧
        (posthumousDateQualifies r deathDate = .negated ↔
          (⟨2016, 1, 1⟩ : Ymd).le d = false)
      | .strictlyAfterEffectiveDay =>
        (posthumousDateQualifies r deathDate = .established ↔
          (⟨2016, 1, 1⟩ : Ymd).lt d = true) ∧
        (posthumousDateQualifies r deathDate = .negated ↔
          (⟨2016, 1, 1⟩ : Ymd).lt d = false)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hq : posthumousDateQualifies r deathDate <;>
      simp [posthumousConferralModel, LawSource.SourceText.literalModel, LegalModel.literal,
        hq, FactStatus.all, FactStatus.and]
  · intro h; subst h; rfl
  · intro d hd hinv; subst hd
    simp [posthumousDateQualifies, hinv]
  · intro d hd hv; subst hd
    cases r
    · simp only [posthumousDateQualifies, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        commencementDate]
      cases (⟨2016, 1, 1⟩ : Ymd).le d <;> simp [FactStatus.ofBool]
    · simp only [posthumousDateQualifies, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        commencementDate]
      cases (⟨2016, 1, 1⟩ : Ymd).lt d <;> simp [FactStatus.ofBool]

/-- 第16条全称三态刻画（直接基于原始去世公历日期 `f.deathDate`）：
1. 追授资格成立当且仅当生前两要件均成立且去世日期合法并按所选读法满足不早于（或严格晚于）`2016-01-01`；
2. 追授资格否定当且仅当任一生前要件否定，或去世日期合法且按所选读法不满足对应日期条件；
3. 生前两要件均成立而去世日期缺失或非法时，严格保持 `.undetermined`。 -/
theorem art16_posthumous_iff (r : PosthumousDateReading) (f : PosthumousConferralFacts) :
    (posthumousConferralModel.expected r f = .established ↔
      f.outstandingContributionInLifetime = .established ∧
      f.meetsSubstantiveAwardCriteria = .established ∧
      ∃ d : Ymd, f.deathDate = some d ∧ d.valid = true ∧
        match r with
        | .inclusiveOfEffectiveDay => (⟨2016, 1, 1⟩ : Ymd).le d = true
        | .strictlyAfterEffectiveDay => (⟨2016, 1, 1⟩ : Ymd).lt d = true) ∧
    (posthumousConferralModel.expected r f = .negated ↔
      f.outstandingContributionInLifetime = .negated ∨
      f.meetsSubstantiveAwardCriteria = .negated ∨
      ∃ d : Ymd, f.deathDate = some d ∧ d.valid = true ∧
        match r with
        | .inclusiveOfEffectiveDay => (⟨2016, 1, 1⟩ : Ymd).le d = false
        | .strictlyAfterEffectiveDay => (⟨2016, 1, 1⟩ : Ymd).lt d = false) ∧
    (f.outstandingContributionInLifetime = .established →
      f.meetsSubstantiveAwardCriteria = .established →
      (f.deathDate = none ∨ ∃ d : Ymd, f.deathDate = some d ∧ d.valid = false) →
      posthumousConferralModel.expected r f = .undetermined) := by
  rcases f with ⟨c, m, dd⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [posthumousConferralModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    cases dd with
    | none =>
      have h0 := (art16_posthumous_date_raw_iff r none).2.1 rfl
      simp [h0]
    | some d =>
      cases hv : d.valid
      · have h0 := (art16_posthumous_date_raw_iff r (some d)).2.2.1 d rfl hv
        simp [h0, hv]
      · have h0 := (art16_posthumous_date_raw_iff r (some d)).2.2.2 d rfl hv
        cases r <;> simp [hv, h0.1]
  · simp only [posthumousConferralModel, LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false]
    cases dd with
    | none =>
      have h0 := (art16_posthumous_date_raw_iff r none).2.1 rfl
      simp [h0]
    | some d =>
      cases hv : d.valid
      · have h0 := (art16_posthumous_date_raw_iff r (some d)).2.2.1 d rfl hv
        simp [h0, hv]
      · have h0 := (art16_posthumous_date_raw_iff r (some d)).2.2.2 d rfl hv
        cases r <;> simp [hv, h0.2]
  · intro h1 h2 hmiss
    dsimp only at h1 h2 hmiss
    have hq : posthumousDateQualifies r dd = .undetermined := by
      rcases hmiss with hnone | ⟨d, hd, hinv⟩
      · exact (art16_posthumous_date_raw_iff r dd).2.1 hnone
      · exact (art16_posthumous_date_raw_iff r dd).2.2.1 d hd hinv
    simp [posthumousConferralModel, LawSource.SourceText.literalModel, LegalModel.literal,
      h1, h2, hq, FactStatus.all, FactStatus.and]

/-- 第16条成立集合（`holds`）精确分歧域全称刻画：对任意追授案件 `f`，两种待复核候选读法在
“是否成立（`.established`）”上产生分歧，当且仅当生前两项实体要件均成立且去世日期恰为本法施行日 `2016-01-01`。
注：若比较完整三值输出（含 `.undetermined` 与 `.negated` 之差），见 `art16_full_tristate_disagree_domain_iff`。 -/
theorem art16_disagree_domain_iff (f : PosthumousConferralFacts) :
    ((art16DateCandidate .inclusiveOfEffectiveDay).holds f ↔
      (art16DateCandidate .strictlyAfterEffectiveDay).holds f) ↔
    ¬ (f.outstandingContributionInLifetime = .established ∧
       f.meetsSubstantiveAwardCriteria = .established ∧
       f.deathDate = some commencementDate) := by
  rcases f with ⟨c, m, dd⟩
  dsimp [art16DateCandidate]
  rw [(art16_posthumous_iff .inclusiveOfEffectiveDay ⟨c, m, dd⟩).1,
      (art16_posthumous_iff .strictlyAfterEffectiveDay ⟨c, m, dd⟩).1]
  cases dd with
  | none => simp
  | some d =>
    by_cases hv : d.valid = true
    · by_cases heq : d = commencementDate
      · subst heq
        cases c <;> cases m <;> decide
      · have hsame : (⟨2016, 1, 1⟩ : Ymd).le d = (⟨2016, 1, 1⟩ : Ymd).lt d := by
          unfold Ymd.le
          have hne : ((⟨2016, 1, 1⟩ : Ymd) == d) = false := by
            cases hbeq : ((⟨2016, 1, 1⟩ : Ymd) == d)
            · rfl
            · exact absurd (eq_of_beq hbeq).symm heq
          simp [hne]
        simp [hv, hsame, heq]
    · simp [hv, show d ≠ commencementDate by intro h; subst h; exact hv rfl]

/-- 第16条完整三值输出精确分歧域全称刻画：
对任意追授案件 `f`，两种待复核读法的完整 `FactStatus` 输出不同，当且仅当去世日期恰为 `2016-01-01` 且
生前两项实体要件均未被否定（覆盖生前均成立时的 `.established` vs `.negated`，以及生前至少一项待核时的
`.undetermined` vs `.negated`）。 -/
theorem art16_full_tristate_disagree_domain_iff (f : PosthumousConferralFacts) :
    (posthumousConferralModel.expected .inclusiveOfEffectiveDay f ≠
      posthumousConferralModel.expected .strictlyAfterEffectiveDay f ↔
      f.outstandingContributionInLifetime ≠ .negated ∧
      f.meetsSubstantiveAwardCriteria ≠ .negated ∧
      f.deathDate = some commencementDate) ∧
    (posthumousConferralModel.expected .inclusiveOfEffectiveDay
        ⟨.undetermined, .established, some ⟨2016, 1, 1⟩⟩ = .undetermined ∧
     posthumousConferralModel.expected .strictlyAfterEffectiveDay
        ⟨.undetermined, .established, some ⟨2016, 1, 1⟩⟩ = .negated) := by
  refine ⟨?_, by decide⟩
  rcases f with ⟨c, m, dd⟩
  cases dd with
  | none =>
    simp [posthumousConferralModel, LawSource.SourceText.literalModel, LegalModel.literal,
      posthumousDateQualifies]
  | some d =>
    by_cases hv : d.valid = true
    · by_cases heq : d = commencementDate
      · subst heq
        have hv' : commencementDate.valid = true := by decide
        have hle : commencementDate.le commencementDate = true := by decide
        have hlt : commencementDate.lt commencementDate = false := by decide
        simp only [posthumousConferralModel, LawSource.SourceText.literalModel, LegalModel.literal,
          posthumousDateQualifies, hv', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hle, hlt, FactStatus.ofBool, FactStatus.all]
        cases c <;> cases m <;> decide
      · have hsame : commencementDate.le d = commencementDate.lt d := by
          unfold Ymd.le
          have hne : (commencementDate == d) = false := by
            cases hbeq : (commencementDate == d)
            · rfl
            · exact absurd (eq_of_beq hbeq).symm heq
          simp [hne]
        simp [posthumousConferralModel, LawSource.SourceText.literalModel, LegalModel.literal,
          posthumousDateQualifies, hv, hsame, heq]
    · simp [posthumousConferralModel, LawSource.SourceText.literalModel, LegalModel.literal,
        posthumousDateQualifies, hv, show d ≠ commencementDate by intro h; subst h; exact hv rfl]

/-- 精确分歧见证：对于生前符合全部实体条件且于 2016 年 1 月 1 日施行当日去世的人士，
两种待核候选解释正式产生 `Interpretation.DisagreeOn` 分歧。 -/
theorem art16_effective_day_disagreeOn :
    Interpretation.DisagreeOn
      (fun f =>
        f.outstandingContributionInLifetime = .established ∧
        f.meetsSubstantiveAwardCriteria = .established ∧
        f.deathDate.isSome = true)
      (art16DateCandidate .inclusiveOfEffectiveDay).holds
      (art16DateCandidate .strictlyAfterEffectiveDay).holds := by
  refine ⟨⟨.established, .established, some ⟨2016, 1, 1⟩⟩, ?_, Or.inl ⟨?_, ?_⟩⟩
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp [art16DateCandidate]
    decide
  · intro h
    dsimp [art16DateCandidate] at h
    have hneg :
        posthumousConferralModel.expected .strictlyAfterEffectiveDay
          ⟨.established, .established, some ⟨2016, 1, 1⟩⟩ = .negated := by decide
    rw [hneg] at h
    cases h

/-! ## 第17条：获得者珍视荣誉、模范守法与维护声誉义务 -/

/-- 第17条明列的获得者四项行为准则。 -/
@[legal_model, legal_action] inductive RecipientConductDuty where
  | cherishAndMaintainHonor
  | exemplaryComplianceWithConstitutionAndLaw
  | serveThePeople
  | safeguardHonorReputation
  deriving DecidableEq, Repr

@[legal_model] def recipientConductDuties : LegalModel (List RecipientConductDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 17) "1"
    "国家勋章和国家荣誉称号获得者，应当珍视并保持国家给予的荣誉，模范地遵守宪法和法律，努力为人民服务，自觉维护国家勋章和国家荣誉称号的声誉。").literalModel
    "获得者须同时践行珍视保持荣誉、模范遵守宪法法律、努力为人民服务及自觉维护声誉四项义务。"
    "违反本条不自动触发第18条撤销，撤销仍须单独满足第18条犯罪判刑或严重违法违纪及严重损害声誉要件。"
    [.cherishAndMaintainHonor, .exemplaryComplianceWithConstitutionAndLaw,
     .serveThePeople, .safeguardHonorReputation]

@[legal_model] def recipientConductDutiesMap : EnumerationMapping recipientConductDuties :=
  recipientConductDuties.mapAtoms
    [("珍视并保持国家给予的荣誉", .cherishAndMaintainHonor),
     ("模范地遵守宪法和法律", .exemplaryComplianceWithConstitutionAndLaw),
     ("努力为人民服务", .serveThePeople),
     ("自觉维护国家勋章和国家荣誉称号的声誉", .safeguardHonorReputation)]

@[legal_model] def recipientConductActionAdapter :
    LegalModel (RecipientConductDuty → List Shared.ActionVocabulary.Action) :=
  recipientConductDuties.withExpected
    (fun
      | .cherishAndMaintainHonor => [.protect]
      | .exemplaryComplianceWithConstitutionAndLaw => [.comply]
      | .serveThePeople => [.serve]
      | .safeguardHonorReputation => [.protect])
    (conclusion := "分别对应维护荣誉、模范守法、为人民服务与维护声誉四类抽象行为。")
    (scopeNote := "仅记录抽象动作词义，不设定惩戒标准。")

/-- 第17条履行核查输入。 -/
@[legal_model] structure RecipientConductFacts where
  isHonorRecipient : FactStatus
  dutyFulfilled : RecipientConductDuty → FactStatus

/-- 第17条：核对获得者是否全面履行四项行为义务。 -/
@[legal_model] def recipientConductModel : LegalModel (RecipientConductFacts → FactStatus) :=
  recipientConductDuties.withExpected
    (fun f =>
      FactStatus.all
        [f.isHonorRecipient,
         f.dutyFulfilled .cherishAndMaintainHonor,
         f.dutyFulfilled .exemplaryComplianceWithConstitutionAndLaw,
         f.dutyFulfilled .serveThePeople,
         f.dutyFulfilled .safeguardHonorReputation])
    (conclusion := "四项义务须同时满足方为全面履行第17条要求。")
    (scopeNote := "仅评价第17条规范义务，不替代第18条撤销条件判定。")

theorem art17_conduct_iff (f : RecipientConductFacts) :
    (recipientConductModel.expected f = .established ↔
      f.isHonorRecipient = .established ∧
      f.dutyFulfilled .cherishAndMaintainHonor = .established ∧
      f.dutyFulfilled .exemplaryComplianceWithConstitutionAndLaw = .established ∧
      f.dutyFulfilled .serveThePeople = .established ∧
      f.dutyFulfilled .safeguardHonorReputation = .established) ∧
    (recipientConductModel.expected f = .negated ↔
      f.isHonorRecipient = .negated ∨
      f.dutyFulfilled .cherishAndMaintainHonor = .negated ∨
      f.dutyFulfilled .exemplaryComplianceWithConstitutionAndLaw = .negated ∨
      f.dutyFulfilled .serveThePeople = .negated ∨
      f.dutyFulfilled .safeguardHonorReputation = .negated) := by
  constructor
  · simp only [recipientConductModel, LegalModel.withExpected, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [recipientConductModel, LegalModel.withExpected, all_cons_negated, all_nil_negated, or_false]

/-! ## 第19条：国家功勋荣誉表彰有关工作机构办理具体事项 -/

/-- 第19条办理具体事项核查输入。 -/
@[legal_model] structure WorkOfficeHandlingFacts where
  isSpecificMatterUnderLaw : FactStatus
  isMeritHonorWorkOffice : FactStatus
  deriving DecidableEq, Repr

/-- 第19条：国家勋章和国家荣誉称号的有关具体事项由国家功勋荣誉表彰有关工作机构办理。 -/
@[legal_model] def workOfficeHandlingModel : LegalModel (WorkOfficeHandlingFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 19) "1"
    "国家勋章和国家荣誉称号的有关具体事项，由国家功勋荣誉表彰有关工作机构办理。").literalModel
    "仅国家功勋荣誉表彰有关工作机构具备办理本法有关具体事项的法定职责主体资格。"
    "不涵盖第5至8条及第18条明定专属于委员长会议、全国人大常委会或国家主席的宪法性决定与颁授权。"
    (fun f => f.isSpecificMatterUnderLaw.and f.isMeritHonorWorkOffice)
    (externalFacts := ["待办事项是否属于国家勋章和国家荣誉称号有关具体事项，以及承办机构是否属国家功勋荣誉表彰有关工作机构。"])

theorem art19_work_office_iff (f : WorkOfficeHandlingFacts) :
    (workOfficeHandlingModel.expected f = .established ↔
      f.isSpecificMatterUnderLaw = .established ∧ f.isMeritHonorWorkOffice = .established) ∧
    (workOfficeHandlingModel.expected f = .negated ↔
      f.isSpecificMatterUnderLaw = .negated ∨ f.isMeritHonorWorkOffice = .negated) := by
  simp only [workOfficeHandlingModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff, and_self]

/-! ## 第20条：国务院、中央军委各自职权范围内的表彰奖励工作 -/

/-- 第20条明列可在各自职权范围内开展功勋荣誉表彰奖励工作的两类中央机关。 -/
@[legal_model, legal_non_action] inductive ParallelAwardAuthority where
  | stateCouncil
  | centralMilitaryCommission
  deriving DecidableEq, Repr

@[legal_model] def parallelAwardAuthorities : LegalModel (List ParallelAwardAuthority) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2016-01-01"⟩ (.ordinary 20) "1"
    "国务院、中央军事委员会可以在各自的职权范围内开展功勋荣誉表彰奖励工作。").literalModel
    "国务院和中央军事委员会各自可在其职权范围内开展功勋荣誉表彰奖励工作。"
    "属于国家最高荣誉之外的并行表彰奖励授权，不赋予其授予国家勋章或国家荣誉称号的权力。"
    [.stateCouncil, .centralMilitaryCommission]

@[legal_model] def parallelAwardAuthoritiesMap :
    EnumerationMapping parallelAwardAuthorities :=
  parallelAwardAuthorities.mapAtoms
    [("国务院", .stateCouncil), ("中央军事委员会", .centralMilitaryCommission)]

@[legal_model, legal_organization_use] def parallelAwardAuthoritiesRefs :
    OrganizationReferences parallelAwardAuthoritiesMap :=
  parallelAwardAuthoritiesMap.orgRefs fun
    | .stateCouncil => some (.organization stateCouncilOrgId)
    | .centralMilitaryCommission => some (.organization centralMilitaryCommissionOrgId)

/-- 第20条职权范围内表彰奖励核查输入。 -/
@[legal_model] structure ParallelCommendationFacts where
  organ : OrgId
  withinOwnAuthorityScope : FactStatus
  deriving DecidableEq, Repr

/-- 第20条：判断主体是否可在第20条授权下开展功勋荣誉表彰奖励工作。 -/
@[legal_model] def parallelCommendationModel :
    LegalModel (ParallelCommendationFacts → FactStatus) :=
  parallelAwardAuthorities.withExpected
    (fun f =>
      let organOk := FactStatus.ofBool
        (f.organ == stateCouncilOrgId || f.organ == centralMilitaryCommissionOrgId)
      organOk.and f.withinOwnAuthorityScope)
    (conclusion := "国务院或中央军事委员会须在各自职权范围内开展功勋荣誉表彰奖励工作；超出自身职权范围或非两机关主体均不满足本条授权。")
    (scopeNote := "仅核对第20条授权边界，不替代具体行政或军事表彰条例。")

theorem art20_parallel_commendation_iff (f : ParallelCommendationFacts) :
    (parallelCommendationModel.expected f = .established ↔
      (f.organ = stateCouncilOrgId ∨ f.organ = centralMilitaryCommissionOrgId) ∧
      f.withinOwnAuthorityScope = .established) ∧
    (parallelCommendationModel.expected f = .negated ↔
      (f.organ ≠ stateCouncilOrgId ∧ f.organ ≠ centralMilitaryCommissionOrgId) ∨
      f.withinOwnAuthorityScope = .negated) := by
  constructor
  · simp only [parallelCommendationModel, LegalModel.withExpected,
      FactStatus.and_eq_established_iff]
    cases h1 : (f.organ == stateCouncilOrgId) <;>
      cases h2 : (f.organ == centralMilitaryCommissionOrgId) <;>
      simp_all [FactStatus.ofBool]
  · simp only [parallelCommendationModel, LegalModel.withExpected, and_negated_iff]
    cases h1 : (f.organ == stateCouncilOrgId) <;>
      cases h2 : (f.organ == centralMilitaryCommissionOrgId) <;>
      simp_all [FactStatus.ofBool]

/-! ## 合成边界回归示例 -/

example :
    parallelCommendationModel.expected ⟨stateCouncilOrgId, .established⟩ = .established ∧
    parallelCommendationModel.expected ⟨centralMilitaryCommissionOrgId, .negated⟩ = .negated ∧
    parallelCommendationModel.expected ⟨npcscOrgId, .established⟩ = .negated ∧
    parallelCommendationModel.expected ⟨stateCouncilOrgId, .undetermined⟩ = .undetermined := by
  decide

end CnLaw.Semantics.Constitutional.StateHonors.RightsCustodyAndAdministration
