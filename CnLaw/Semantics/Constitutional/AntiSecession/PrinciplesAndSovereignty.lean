import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《反分裂国家法》立法宗旨、一个中国原则、内部事务与统一职责（第 1–4 条）

- **正式法名**：《反分裂国家法》（全国目录编号 `cn_02_037`）。
- **版本与施行**：2005 年 3 月 14 日第十届全国人民代表大会第三次会议通过，中华人民共和国主席令第三十四号公布，自 `2005-03-14` 起施行。
- **已建模条款**：第 1 条、第 2 条（第 1–2 款）、第 3 条（第 1–2 款）、第 4 条（与既有模块
  `CnLaw.Semantics.Constitutional.AntiSecession.MeasuresAndProtection` 的第 5–10 条合并构成全法 10/10 条号登记）。
- **阅读导航**：
  1. 第 1 条：五项明列立法目的与宪法依据的逐项核验（每次调用核验五项明列目的之一与合宪依据，不证五项同时满足）；
  2. 第 2 条：一个中国原则、全中国人民（含台湾同胞）维护主权和领土完整的共同义务，以及对“台独”分裂势力以任何名义、任何方式分裂国家的绝对禁止（对名义与方式不变）；
  3. 第 3 条：台湾问题作为中国内战遗留问题的性质界定，以及解决台湾问题、实现祖国统一作为中国内部事务不受任何外国势力干涉的排他规则；
  4. 第 4 条：完成统一祖国大业作为全中国人民（含台湾同胞）神圣职责，并与第 2 条第 1 款共同义务构成两项并列义务清单。
- **共用计算口径与模型边界**：
  - 事实输入统一采用三值认识状态 `CnLaw.Organization.FactStatus`（`established` / `negated` / `undetermined`），未查明事实保持未定，不塌缩为否定或肯定；
  - 本模块限定作用域于《反分裂国家法》（`cn_02_037`）第 1–4 条，不替代宪法或国际法规范的另行适用，也不对具体历史或现实事件作事实认定。
-/

namespace CnLaw.Semantics.Constitutional.AntiSecession.PrinciplesAndSovereignty

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.LegalModel

/-! ## 第 1 条：五项立法目的与宪法依据 -/

/-- 第 1 条明列的五项立法目的。 -/
@[legal_model, legal_non_action] inductive LegislativePurpose where
  | opposeAndContainTaiwanIndependence
  | promotePeacefulReunification
  | safeguardCrossStraitPeace
  | safeguardSovereigntyAndIntegrity
  | safeguardFundamentalInterestsOfChineseNation
  deriving DecidableEq, Repr

/-- 第 1 条五项明列立法目的清单绑定。 -/
@[legal_model] def art1PurposesModel : LegalModel (List LegislativePurpose) :=
  (SourceText.mk ⟨.registered "cn_02_037", "2005-03-14", .ordinary 1, "1"⟩
    "为了反对和遏制“台独”分裂势力分裂国家，促进祖国和平统一，维护台湾海峡地区和平稳定，维护国家主权和领土完整，维护中华民族的根本利益，根据宪法，制定本法。").literalModel
    "第 1 条明列反对和遏制“台独”分裂势力分裂国家、促进祖国和平统一、维护台海和平稳定、维护国家主权和领土完整、维护中华民族根本利益五项立法目的。"
    "仅刻画第 1 条明列立法目的清单，不替代后续具体实体条款的触发要件。"
    [.opposeAndContainTaiwanIndependence, .promotePeacefulReunification,
     .safeguardCrossStraitPeace, .safeguardSovereigntyAndIntegrity,
     .safeguardFundamentalInterestsOfChineseNation]

@[legal_model] def art1PurposesMapping : EnumerationMapping art1PurposesModel :=
  art1PurposesModel.mapAtoms
    [("反对和遏制“台独”分裂势力分裂国家", .opposeAndContainTaiwanIndependence),
     ("促进祖国和平统一", .promotePeacefulReunification),
     ("维护台湾海峡地区和平稳定", .safeguardCrossStraitPeace),
     ("维护国家主权和领土完整", .safeguardSovereigntyAndIntegrity),
     ("维护中华民族的根本利益", .safeguardFundamentalInterestsOfChineseNation)]

/-- 第 1 条立法依据与目的符合性核验输入。 -/
@[legal_model] structure Art1BasisFacts where
  groundedInConstitution : FactStatus
  servesStatutoryPurpose : FactStatus
  purpose : LegislativePurpose
  deriving DecidableEq, Repr

/-- 第 1 条核验规则：同时满足依宪法制定且服务于本条五项明列目的之一。 -/
@[legal_model] def art1BasisAligned (f : Art1BasisFacts) : FactStatus :=
  let listed := FactStatus.ofBool (art1PurposesModel.expected.contains f.purpose)
  FactStatus.all [f.groundedInConstitution, f.servesStatutoryPurpose, listed]

@[legal_model] def art1BasisBinding : LegalModel (Art1BasisFacts → FactStatus) :=
  art1PurposesModel.withExpected art1BasisAligned
    "第 1 条规定本法根据宪法制定并服务于五项明列立法目的；须同时核定合宪依据与对应法定目的。"
    "仅检验目的与合宪依据结构对齐，不替代第 6–9 条的具体措施授权。"

/-- 第 1 条全称充要与三值保真定理：核验成立当且仅当宪法依据与目的服务事实均证成；任一项否定时整体否定；从而未决态严格保真。 -/
theorem art1_basis_aligned_iff (f : Art1BasisFacts) :
    (art1BasisAligned f = .established ↔
      f.groundedInConstitution = .established ∧ f.servesStatutoryPurpose = .established) ∧
    (art1BasisAligned f = .negated ↔
      f.groundedInConstitution = .negated ∨ f.servesStatutoryPurpose = .negated) := by
  rcases f with ⟨c, s, p⟩
  cases c <;> cases s <;> cases p <;> decide

/-- 第 1 条穷尽性定理：五项法定立法目的全部列入 `art1PurposesModel.expected`。 -/
theorem art1_purposes_complete (p : LegislativePurpose) :
    p ∈ art1PurposesModel.expected := by
  cases p <;> decide

example :
    art1BasisAligned ⟨.established, .established, .promotePeacefulReunification⟩ = .established ∧
    art1BasisAligned ⟨.negated, .established, .promotePeacefulReunification⟩ = .negated ∧
    art1BasisAligned ⟨.established, .undetermined, .safeguardSovereigntyAndIntegrity⟩ = .undetermined := by
  decide

/-! ## 第 2 条与第 4 条：一个中国原则、禁止任何名义方式分裂与全中国人民两项职责义务 -/

/-- 第 2 条第 1 款与第 4 条明列的适用人群范畴：均显式包含台湾同胞在内的全中国人民。 -/
@[legal_model, legal_non_action] inductive ChinesePeopleSegment where
  | taiwanCompatriots
  | mainlandAndOtherChinesePeople
  deriving DecidableEq, Repr

/-- 第 2 条第 1 款与第 4 条并列确立的全中国人民两项法定职责义务。 -/
@[legal_model, legal_non_action] inductive NationalReunificationDuty where
  | safeguardSovereigntyAndIntegrity
  | accomplishGreatTaskOfReunification
  deriving DecidableEq, Repr

/-- 第 2 条第 1 款人群范围绑定。 -/
@[legal_model] def art2PeopleModel : LegalModel (List ChinesePeopleSegment) :=
  (SourceText.mk ⟨.registered "cn_02_037", "2005-03-14", .ordinary 2, "1"⟩
    "世界上只有一个中国，大陆和台湾同属一个中国，中国的主权和领土完整不容分割。维护国家主权和领土完整是包括台湾同胞在内的全中国人民的共同义务。").literalModel
    "第 2 条第 1 款确立世界上只有一个中国、大陆和台湾同属一个中国、主权和领土完整不容分割，并明确共同义务主体涵盖包括台湾同胞在内的全中国人民。"
    "仅刻画第 2 条第 1 款明文主体分类，不替代国籍法或居民身份的个案认定。"
    [.taiwanCompatriots, .mainlandAndOtherChinesePeople]

@[legal_model] def art2PeopleMapping : EnumerationMapping art2PeopleModel :=
  art2PeopleModel.mapAtoms
    [("台湾同胞", .taiwanCompatriots),
     ("全中国人民", .mainlandAndOtherChinesePeople)]

/-- 第 2 条第 1 款与第 4 条合并义务清单绑定。 -/
@[legal_model] def art2And4DutiesModel : LegalModel (List NationalReunificationDuty) :=
  (SourceText.mk ⟨.registered "cn_02_037", "2005-03-14", .ordinary 4, "1"⟩
    "完成统一祖国的大业是包括台湾同胞在内的全中国人民的神圣职责。").literalModel
    "第 2 条第 1 款规定维护国家主权和领土完整为共同义务，第 4 条规定完成统一祖国的大业为神圣职责，两者主体均明确包含台湾同胞在内的全中国人民。"
    "两项职责义务的规范性质与具体行为要求须结合宪法与本法其他条款体系理解。"
    [.safeguardSovereigntyAndIntegrity, .accomplishGreatTaskOfReunification]
    (methods := [.literal, .systematic])
    (supporting := [art2PeopleModel.asRelatedSupport "第 2 条第 1 款明定维护国家主权和领土完整为全中国人民的共同义务。"])

@[legal_model] def art2And4DutiesMapping : EnumerationMapping art2And4DutiesModel :=
  art2And4DutiesModel.mapAtoms
    [("维护国家主权和领土完整", .safeguardSovereigntyAndIntegrity),
     ("完成统一祖国的大业", .accomplishGreatTaskOfReunification)]

/-- 判定特定人员是否负有第 2 条第 1 款共同义务与第 4 条神圣职责。 -/
@[legal_model] def bearsArt2And4Duty (isChinesePeople : FactStatus)
    (segment : Option ChinesePeopleSegment) (duty : NationalReunificationDuty) : FactStatus :=
  let listedDuty := FactStatus.ofBool (art2And4DutiesModel.expected.contains duty)
  match segment with
  | some .taiwanCompatriots => FactStatus.all [isChinesePeople, listedDuty]
  | some .mainlandAndOtherChinesePeople => FactStatus.all [isChinesePeople, listedDuty]
  | none => FactStatus.all [isChinesePeople, listedDuty]

@[legal_model] def art2And4DutyBinding :
    LegalModel (FactStatus → Option ChinesePeopleSegment → NationalReunificationDuty → FactStatus) :=
  art2And4DutiesModel.withExpected bearsArt2And4Duty
    "只要核定属于全中国人民（无论细分归属台湾同胞抑或大陆及其他中国公民），即同等负有第 2 条第 1 款共同义务与第 4 条神圣职责；归属未明时按三值逻辑保留未定。"
    "仅判定本法第 2 条第 1 款与第 4 条义务归属，不创设未见于条文的个案刑事或行政罚则。"

/-- 第 2 条第 2 款：国家绝不允许“台独”分裂势力以任何名义、任何方式把台湾从中国分裂出去。 -/
@[legal_model] structure SecessionActFacts where
  isSeparatistForce : FactStatus
  causesOrAttemptsSecession : FactStatus
  claimedNamePretext : String
  usedMethodForm : String
  deriving DecidableEq, Repr

/-- 第 2 条第 2 款绝对禁止判定：若系“台独”分裂势力且实施分裂台湾出中国行为，则无论何种名义或方式均绝对禁止（`established` 表示落入禁令）。 -/
@[legal_model] def art2SecessionProhibited (f : SecessionActFacts) : FactStatus :=
  let _ := (f.claimedNamePretext, f.usedMethodForm)
  FactStatus.and f.isSeparatistForce f.causesOrAttemptsSecession

@[legal_model] def art2p2Binding : LegalModel (SecessionActFacts → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_037", "2005-03-14", .ordinary 2, "2"⟩
    "台湾是中国的一部分。国家绝不允许“台独”分裂势力以任何名义、任何方式把台湾从中国分裂出去。").literalModel
    "第 2 条第 2 款明确台湾是中国的一部分，并对“台独”分裂势力把台湾从中国分裂出去的行为设立绝对禁令，不受所假借名义或所采用方式影响。"
    "本规则仅判定第 2 条第 2 款禁令是否触发；采取非和平方式及其他必要措施的法定条件另由第 8 条规制。"
    art2SecessionProhibited
    (assumptions := ["claimedNamePretext 与 usedMethodForm 显式保留在输入结构中以证成对任何名义与任何方式的不变性。"])
    (externalFacts := ["行为主体是否属于“台独”分裂势力，以及行为是否系把台湾从中国分裂出去。"])

/-- 第 2 条第 1 款与第 4 条全称定理：无论细分人群或具体职责，义务状态精确等于全中国人民归属状态（台湾同胞与其他中国公民同等适用，未决时保持未定）。 -/
theorem art2_art4_taiwan_compatriots_equal_duty (status : FactStatus)
    (seg : Option ChinesePeopleSegment) (duty : NationalReunificationDuty) :
    bearsArt2And4Duty status seg duty = status := by
  cases status <;> cases seg with
  | none => cases duty <;> decide
  | some s => cases s <;> cases duty <;> decide

/-- 第 4 条与第 2 条第 1 款三值忠实定理：身份归属未决时职责义务判定保持未定，不塌缩为否定。 -/
theorem art4_duty_undetermined_when_status_unknown (seg : Option ChinesePeopleSegment)
    (duty : NationalReunificationDuty) :
    bearsArt2And4Duty .undetermined seg duty = .undetermined := by
  cases seg with
  | none => cases duty <;> decide
  | some s => cases s <;> cases duty <;> decide

/-- 第 2 条第 2 款核心不变性定理：对任意名义借口与任意实施方式，只要核定为“台独”分裂势力实施分裂行为，均绝对触发第 2 条第 2 款禁止规则。 -/
theorem art2_secession_prohibited_invariant_to_name_and_method (name method : String) :
    art2SecessionProhibited ⟨.established, .established, name, method⟩ = .established := by
  rfl

/-- 第 2 条第 2 款全称充要与三值保真定理：禁令触发当且仅当分裂势力主体与分裂行为均证成；任一要件否定时禁令否定；一成立一未决时保持未定。 -/
theorem art2_secession_prohibited_iff (f : SecessionActFacts) :
    (art2SecessionProhibited f = .established ↔
      f.isSeparatistForce = .established ∧ f.causesOrAttemptsSecession = .established) ∧
    (art2SecessionProhibited f = .negated ↔
      f.isSeparatistForce = .negated ∨ f.causesOrAttemptsSecession = .negated) ∧
    (f.isSeparatistForce = .established → f.causesOrAttemptsSecession = .undetermined →
      art2SecessionProhibited f = .undetermined) := by
  rcases f with ⟨a, b, _, _⟩
  cases a <;> cases b <;> simp [art2SecessionProhibited, FactStatus.and]

example :
    art2SecessionProhibited ⟨.established, .established, "公投", "修宪"⟩ = .established ∧
    art2SecessionProhibited ⟨.established, .undetermined, "法理", "议案"⟩ = .undetermined ∧
    art2SecessionProhibited ⟨.negated, .established, "学术讨论", "发表论文"⟩ = .negated := by
  decide

/-! ## 第 3 条：中国内战遗留问题性质与排斥任何外国势力干涉的内部事务规则 -/

/-- 第 3 条对台湾问题性质及解决归属的两项法定定性。 -/
@[legal_model, legal_non_action] inductive TaiwanIssueCharacterization where
  | legacyOfChineseCivilWar
  | chinaInternalAffair
  deriving DecidableEq, Repr

/-- 第 3 条两项法定定性清单绑定。 -/
@[legal_model] def art3CharacterizationModel : LegalModel (List TaiwanIssueCharacterization) :=
  (SourceText.mk ⟨.registered "cn_02_037", "2005-03-14", .ordinary 3, "1"⟩
    "台湾问题是中国内战的遗留问题。").literalModel
    "第 3 条第 1 款将台湾问题定性为中国内战的遗留问题，第 2 款明确解决台湾问题、实现祖国统一是中国的内部事务。"
    "仅刻画第 3 条法定定性，不替代国际条约或外交实践的具体评估。"
    [.legacyOfChineseCivilWar, .chinaInternalAffair]
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_037", "2005-03-14", .ordinary 3, "2"⟩ "解决台湾问题，实现祖国统一，是中国的内部事务，不受任何外国势力的干涉。",
        .relatedProvision, "第 3 条第 2 款确立内部事务属性及排斥外国势力干涉原则。"⟩])

@[legal_model] def art3CharacterizationMapping : EnumerationMapping art3CharacterizationModel :=
  art3CharacterizationModel.mapAtoms
    [("中国内战的遗留问题", .legacyOfChineseCivilWar),
     ("中国的内部事务", .chinaInternalAffair)]

/-- 第 3 条第 2 款外国势力干涉排除核验输入。 -/
@[legal_model] structure ForeignInterferenceFacts where
  isForeignForce : FactStatus
  concernsTaiwanQuestionOrReunification : FactStatus
  constitutesInterference : FactStatus
  claimedJustification : String
  deriving DecidableEq, Repr

/-- 第 3 条第 2 款判定：外国势力对解决台湾问题、实现祖国统一实施干涉的，无论提出何种理由均依法被排除（`established` 表示构成受本款排除的非法干涉）。 -/
@[legal_model] def art3ForeignInterferenceBarred (f : ForeignInterferenceFacts) : FactStatus :=
  let _ := f.claimedJustification
  FactStatus.all [f.isForeignForce, f.concernsTaiwanQuestionOrReunification, f.constitutesInterference]

@[legal_model] def art3p2Binding : LegalModel (ForeignInterferenceFacts → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_037", "2005-03-14", .ordinary 3, "2"⟩
    "解决台湾问题，实现祖国统一，是中国的内部事务，不受任何外国势力的干涉。").literalModel
    "凡外国势力针对解决台湾问题或实现祖国统一实施干涉行为的，一律不受允许，且不因任何外方主张之理由而获正当化。"
    "本条判定排斥外国势力干涉；非干涉性质的正常国际交往不落入本条禁令。"
    art3ForeignInterferenceBarred
    (supporting := [art3CharacterizationModel.asRelatedSupport "第 3 条第 1 款历史定性构成第 2 款内部事务原则的前提说明。"])
    (externalFacts := ["行为主体是否属外国势力、事项是否涉及解决台湾问题或实现祖国统一、行为是否构成干涉。"])

/-- 第 3 条第 2 款全称充要与三值保真定理：外国干涉禁令成立当且仅当三项事实均证成，否定当且仅当任一项事实否定，从而未决态严格保真。 -/
theorem art3_foreign_interference_barred_iff (f : ForeignInterferenceFacts) :
    (art3ForeignInterferenceBarred f = .established ↔
      f.isForeignForce = .established ∧
      f.concernsTaiwanQuestionOrReunification = .established ∧
      f.constitutesInterference = .established) ∧
    (art3ForeignInterferenceBarred f = .negated ↔
      f.isForeignForce = .negated ∨
      f.concernsTaiwanQuestionOrReunification = .negated ∨
      f.constitutesInterference = .negated) := by
  rcases f with ⟨a, b, c, _⟩
  cases a <;> cases b <;> cases c <;> simp [art3ForeignInterferenceBarred, FactStatus.all, FactStatus.and]

/-- 第 3 条第 2 款理由无关性定理：任何外国势力所援引理由均不能使对涉台内部事务的干涉合法化。 -/
theorem art3_foreign_interference_invariant_to_justification (just : String) :
    art3ForeignInterferenceBarred ⟨.established, .established, .established, just⟩ = .established := by
  rfl

/-- 第 3 条第 2 款三值边界定理：若是否构成干涉尚待核定，禁令保持未定而非静默放行或否定。 -/
theorem art3_foreign_interference_undetermined_if_act_unknown (just : String) :
    art3ForeignInterferenceBarred ⟨.established, .established, .undetermined, just⟩ = .undetermined := by
  rfl

example :
    art3ForeignInterferenceBarred ⟨.established, .established, .established, "所谓航行自由"⟩ = .established ∧
    art3ForeignInterferenceBarred ⟨.negated, .established, .established, "内部协商"⟩ = .negated ∧
    art3ForeignInterferenceBarred ⟨.established, .established, .negated, "普通经贸往来"⟩ = .negated := by
  decide

end CnLaw.Semantics.Constitutional.AntiSecession.PrinciplesAndSovereignty
