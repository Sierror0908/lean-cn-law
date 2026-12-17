import Std
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# PropertyObstruction

《最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释》
第1条（2020-12-23修正，2021-01-01施行）。

法源：
https://www.court.gov.cn/zixun/xiangqing/282621.html

主法：
《中华人民共和国民法典》第179、937、939、942条，
2020-05-28通过，2021-01-01施行。
https://www.court.gov.cn/zixun/xiangqing/233181.html

S1：规范违反与实际妨碍分别核验。
S2：停止侵害、排除妨碍、恢复原状分别核验。

证据未知不等于事实不存在。
不计算损失，不自动授权强制措施，不裁断解释第4条。
-/

namespace CnLaw.Semantics.PropertyObstruction

open CnLaw.LawSource CnLaw.Interpretation
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-- 法律事实的三值证据状态。 -/
@[legal_auxiliary "三值证据编码；不是法条明列类别，也不独立作法律判断"]
inductive Evidence where
  | no
  | unknown
  | yes
  deriving DecidableEq, Repr

@[legal_auxiliary "通用三值合取，不含具体法律条件"]
private def evAnd : Evidence → Evidence → Evidence
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

@[legal_auxiliary "通用三值析取，不含具体法律条件"]
private def evOr : Evidence → Evidence → Evidence
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

@[legal_auxiliary "三值合取真值表的纯逻辑性质"]
private theorem evAnd_yes (a b : Evidence) :
    evAnd a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取真值表的纯逻辑性质"]
private theorem evOr_yes (a b : Evidence) :
    evOr a b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取的左否定元性质"]
private theorem evAnd_no_left (a : Evidence) :
    evAnd .no a = .no := rfl

@[legal_auxiliary "三值合取的右否定元性质"]
private theorem evAnd_no_right (a : Evidence) :
    evAnd a .no = .no := by
  cases a <;> rfl

/--
同一具体行为的事实输入。

versionApplicable:
  已确认本次适用民法典及2020年修正版本。
  不以诉讼日期自动决定实体法时间效力。

provider:
  请求人具有与争议物业服务事项相对应的物业服务人资格。
  不要求物业服务人已全面履行全部合同义务。

contractBinding:
  被援引的合同义务依法对该业主具有约束力。

contractBreach:
  该行为违反所援引的合同义务。

ordinaryLegalBreach:
  违反法律、法规的行为，不限于942条第2款类型。

qualifying942Breach:
  属于942条第2款治安、环保、消防等法律法规违反行为。

covenantBreach:
  违反具有约束力的管理规约。

actualObstruction:
  同一行为实际妨碍相关物业服务与管理。
  不要求已经产生可量化的经济损失。

其余字段用于分别判断救济方式。
-/
@[legal_model]
structure Facts where
  versionApplicable : Evidence
  provider : Evidence
  owner : Evidence
  contractBinding : Evidence
  contractBreach : Evidence
  ordinaryLegalBreach : Evidence
  qualifying942Breach : Evidence
  covenantBreach : Evidence
  actualObstruction : Evidence
  inServiceArea : Evidence
  ongoingInfringement : Evidence
  concreteRecurrence : Evidence
  persistentObstacle : Evidence
  alteredCondition : Evidence
  restorationAppropriate : Evidence
  deriving DecidableEq, Repr

/-- 第1条中的合同违反与规范违反是选择关系。 -/
@[legal_model]
def violation (f : Facts) : Evidence :=
  evOr
    (evAnd f.contractBinding f.contractBreach)
    (evOr
      (evOr f.ordinaryLegalBreach f.qualifying942Breach)
      f.covenantBreach)

/--
解释第1条共同实体要件。
不含具体请求及救济对应性。
-/
@[legal_model]
def gate (f : Facts) : Evidence :=
  evAnd f.versionApplicable
    (evAnd f.provider
      (evAnd f.owner
        (evAnd (violation f) f.actualObstruction)))

/-- S1：共同要件成立的完整全称刻画。 -/
theorem art1_gate_iff (f : Facts) :
    gate f = .yes ↔
      f.versionApplicable = .yes ∧
      f.provider = .yes ∧
      f.owner = .yes ∧
      ((f.contractBinding = .yes ∧
        f.contractBreach = .yes) ∨
       ((f.ordinaryLegalBreach = .yes ∨
         f.qualifying942Breach = .yes) ∨
        f.covenantBreach = .yes)) ∧
      f.actualObstruction = .yes := by
  simp only [gate, violation, evAnd_yes, evOr_yes]

/-- 明确不存在实际妨碍时，违反规范不足以成立第1条共同要件。 -/
theorem art1_no_obstruction
    (f : Facts)
    (h : f.actualObstruction = .no) :
    gate f = .no := by
  simp only [gate, h, evAnd_no_right]

/-- 不存在任何适用的违反行为时，妨碍事实本身不足。 -/
theorem art1_no_violation
    (f : Facts)
    (h : violation f = .no) :
    gate f = .no := by
  simp only [gate, h, evAnd_no_left, evAnd_no_right]

/-- 其他共同要件均成立，但实际妨碍缺乏证据。 -/
theorem art1_obstruction_evidence_missing
    (f : Facts)
    (hv : f.versionApplicable = .yes)
    (hp : f.provider = .yes)
    (ho : f.owner = .yes)
    (hb : violation f = .yes)
    (hx : f.actualObstruction = .unknown) :
    gate f = .unknown := by
  simp [gate, hv, hp, ho, hb, hx, evAnd]

/-- 合同路径不成立不妨碍独立的法律法规违反路径。 -/
theorem art1_legal_route_independent
    (f : Facts)
    (h : f.ordinaryLegalBreach = .yes) :
    violation f = .yes := by
  apply (evOr_yes _ _).mpr
  right
  apply (evOr_yes _ _).mpr
  left
  exact (evOr_yes _ _).mpr (Or.inl h)

/-- 仅有不具约束力的合同条款且无其他违反依据，不成立违反要件。 -/
theorem art1_unbinding_contract_insufficient
    (f : Facts)
    (hb : f.contractBinding = .no)
    (hl : f.ordinaryLegalBreach = .no)
    (hq : f.qualifying942Breach = .no)
    (hc : f.covenantBreach = .no) :
    violation f = .no := by
  simp [violation, hb, hl, hq, hc, evAnd, evOr]

@[legal_model, legal_non_action]
inductive Remedy where
  | stopInfringement
  | removeObstruction
  | restoreCondition
  deriving DecidableEq, Repr

/--
停止侵害的两种候选解释。
均须满足第1条实际妨碍等共同要件。
-/
@[legal_model, legal_non_action]
inductive StopPolicy where
  | strict
  | preventive
  deriving DecidableEq, Repr

attribute [legal_auxiliary "严格停止说是解释候选参数，不是法定明列词项"] StopPolicy.strict
attribute [legal_auxiliary "预防性扩张说是解释候选参数，不是法定明列词项"] StopPolicy.preventive

/--
一项具体请求。

requested：物业服务人是否提出该项请求。
correspondence：该具体请求的范围、内容与行为及后果
是否具有对应性，由外部事实和法律判断提供。
-/
@[legal_model]
structure Request where
  kind : Remedy
  requested : Evidence
  correspondence : Evidence
  deriving DecidableEq, Repr

/--
不同责任方式所对应的事实条件。

恢复原状须分别判断状态改变以及恢复的适当性。
restorationAppropriate不等于经济损失数额。
-/
@[legal_model]
def fit (policy : StopPolicy)
    (f : Facts) (kind : Remedy) : Evidence :=
  match kind with
  | .stopInfringement =>
      match policy with
      | .strict => f.ongoingInfringement
      | .preventive =>
          evOr f.ongoingInfringement f.concreteRecurrence
  | .removeObstruction =>
      f.persistentObstacle
  | .restoreCondition =>
      evAnd f.alteredCondition f.restorationAppropriate

/--
对单项责任请求的司法支持判断。

yes：本模型所列实体要件成立。
no：存在明确不成立的要件。
unknown：无已知否定要件，但仍缺少必要证据。

不表示完整诉讼裁判，不决定其他法律依据下的请求权。
-/
@[legal_model]
def support (policy : StopPolicy)
    (f : Facts) (r : Request) : Evidence :=
  evAnd (gate f)
    (evAnd r.requested
      (evAnd r.correspondence (fit policy f r.kind)))

/-- S2：具体请求的完整支持条件。 -/
theorem art1_support_iff
    (policy : StopPolicy) (f : Facts) (r : Request) :
    support policy f r = .yes ↔
      (f.versionApplicable = .yes ∧
       f.provider = .yes ∧
       f.owner = .yes ∧
       ((f.contractBinding = .yes ∧
         f.contractBreach = .yes) ∨
        ((f.ordinaryLegalBreach = .yes ∨
          f.qualifying942Breach = .yes) ∨
         f.covenantBreach = .yes)) ∧
       f.actualObstruction = .yes) ∧
      r.requested = .yes ∧
      r.correspondence = .yes ∧
      fit policy f r.kind = .yes := by
  simp only [support, evAnd_yes, art1_gate_iff]

/-- 严格停止侵害模型的全称条件。 -/
theorem art1_stop_strict_iff
    (f : Facts) (requested correspondence : Evidence) :
    support .strict f
        ⟨.stopInfringement, requested, correspondence⟩ = .yes ↔
      gate f = .yes ∧
      requested = .yes ∧
      correspondence = .yes ∧
      f.ongoingInfringement = .yes := by
  simp only [support, fit, evAnd_yes]

/-- 预防性候选模型仍保留第1条共同要件。 -/
theorem art1_stop_preventive_iff
    (f : Facts) (requested correspondence : Evidence) :
    support .preventive f
        ⟨.stopInfringement, requested, correspondence⟩ = .yes ↔
      gate f = .yes ∧
      requested = .yes ∧
      correspondence = .yes ∧
      (f.ongoingInfringement = .yes ∨
       f.concreteRecurrence = .yes) := by
  simp only [support, fit, evAnd_yes, evOr_yes]

/-- 排除妨碍与停止侵害分别核验。 -/
theorem art1_remove_iff
    (policy : StopPolicy) (f : Facts)
    (requested correspondence : Evidence) :
    support policy f
        ⟨.removeObstruction, requested, correspondence⟩ = .yes ↔
      gate f = .yes ∧
      requested = .yes ∧
      correspondence = .yes ∧
      f.persistentObstacle = .yes := by
  simp only [support, fit, evAnd_yes]

/-- 恢复原状具有独立的状态及适当性条件。 -/
theorem art1_restore_iff
    (policy : StopPolicy) (f : Facts)
    (requested correspondence : Evidence) :
    support policy f
        ⟨.restoreCondition, requested, correspondence⟩ = .yes ↔
      gate f = .yes ∧
      requested = .yes ∧
      correspondence = .yes ∧
      f.alteredCondition = .yes ∧
      f.restorationAppropriate = .yes := by
  simp only [support, fit, evAnd_yes]

/-- 实际妨碍不存在时，任一候选解释下均不能支持本条请求。 -/
theorem art1_support_no_obstruction
    (policy : StopPolicy) (f : Facts) (r : Request)
    (h : f.actualObstruction = .no) :
    support policy f r = .no := by
  rw [support, art1_no_obstruction f h]
  rfl

/-- 未提出该项请求，不产生该项请求的肯定支持输出。 -/
theorem art1_unrequested_remedy
    (policy : StopPolicy) (f : Facts) (r : Request)
    (h : r.requested = .no) :
    support policy f r = .no := by
  simp only [support, h, evAnd_no_left, evAnd_no_right]

/-- 已确定具体措施不具有对应性。 -/
theorem art1_noncorresponding_remedy
    (policy : StopPolicy) (f : Facts) (r : Request)
    (h : r.correspondence = .no) :
    support policy f r = .no := by
  simp only [support, h, evAnd_no_left, evAnd_no_right]

/-- 对应性证据不足，不得静默输出支持或实体否定。 -/
theorem art1_correspondence_evidence_missing
    (policy : StopPolicy) (f : Facts) (r : Request)
    (hg : gate f = .yes)
    (hr : r.requested = .yes)
    (hc : r.correspondence = .unknown)
    (hf : fit policy f r.kind = .yes) :
    support policy f r = .unknown := by
  simp [support, hg, hr, hc, hf, evAnd]

/-- 责任方式自身的事实证据不足。 -/
theorem art1_remedy_evidence_missing
    (policy : StopPolicy) (f : Facts) (r : Request)
    (hg : gate f = .yes)
    (hr : r.requested = .yes)
    (hc : r.correspondence = .yes)
    (hf : fit policy f r.kind = .unknown) :
    support policy f r = .unknown := by
  simp [support, hg, hr, hc, hf, evAnd]

/-- 改变停止侵害的解释口径，不改变排除妨碍请求的输出。 -/
theorem art1_remove_policy_invariant
    (f : Facts) (requested correspondence : Evidence) :
    support .strict f
        ⟨.removeObstruction, requested, correspondence⟩ =
    support .preventive f
        ⟨.removeObstruction, requested, correspondence⟩ := by
  rfl

/-- 改变停止侵害的解释口径，不改变恢复原状请求的输出。 -/
theorem art1_restore_policy_invariant
    (f : Facts) (requested correspondence : Evidence) :
    support .strict f
        ⟨.restoreCondition, requested, correspondence⟩ =
    support .preventive f
        ⟨.restoreCondition, requested, correspondence⟩ := by
  rfl

/-! ## 民法典第942条第2款衔接 -/

/--
942条第2款的义务触发范围。
不要求行为人必须是业主，也不要求已形成实际妨碍。
-/
@[legal_model]
def scope942 (f : Facts) : Evidence :=
  evAnd f.versionApplicable
    (evAnd f.provider
      (evAnd f.inServiceArea f.qualifying942Breach))

@[legal_model]
structure Action942 where
  timelyReasonableRestraint : Evidence
  reportedToAuthority : Evidence
  assistedHandling : Evidence
  deriving DecidableEq, Repr

/--
仅判断制止措施是否满足本款所模型化的范围及合理及时条件。
不是行政强制、私力拆除或其他具体权限的授权规则。
-/
@[legal_model]
def restraint942
    (f : Facts) (a : Action942) : Evidence :=
  evAnd (scope942 f) a.timelyReasonableRestraint

/-- 942条第2款三项义务的履行分别输入、共同核验。 -/
@[legal_model]
def performance942
    (f : Facts) (a : Action942) : Evidence :=
  evAnd (scope942 f)
    (evAnd a.timelyReasonableRestraint
      (evAnd a.reportedToAuthority a.assistedHandling))

theorem art942_scope_iff (f : Facts) :
    scope942 f = .yes ↔
      f.versionApplicable = .yes ∧
      f.provider = .yes ∧
      f.inServiceArea = .yes ∧
      f.qualifying942Breach = .yes := by
  simp only [scope942, evAnd_yes]

theorem art942_restraint_iff
    (f : Facts) (a : Action942) :
    restraint942 f a = .yes ↔
      scope942 f = .yes ∧
      a.timelyReasonableRestraint = .yes := by
  simp only [restraint942, evAnd_yes]

theorem art942_performance_iff
    (f : Facts) (a : Action942) :
    performance942 f a = .yes ↔
      scope942 f = .yes ∧
      a.timelyReasonableRestraint = .yes ∧
      a.reportedToAuthority = .yes ∧
      a.assistedHandling = .yes := by
  simp only [performance942, evAnd_yes]

/--
跨条一致性：
942条义务已经触发，但实际妨碍不存在，
不因此获得解释第1条的请求支持。
-/
theorem art942_without_art1_obstruction
    (policy : StopPolicy) (f : Facts) (r : Request)
    (hs : scope942 f = .yes)
    (ho : f.actualObstruction = .no) :
    scope942 f = .yes ∧ support policy f r = .no :=
  ⟨hs, art1_support_no_obstruction policy f r ho⟩

/-- 已及时合理制止，但报告证据缺失。 -/
theorem art942_report_evidence_missing
    (f : Facts) (a : Action942)
    (hs : scope942 f = .yes)
    (ht : a.timelyReasonableRestraint = .yes)
    (hr : a.reportedToAuthority = .unknown)
    (ha : a.assistedHandling = .yes) :
    performance942 f a = .unknown := by
  simp [performance942, hs, ht, hr, ha, evAnd]

/-! ## 合成场景：不是裁判事实 -/

@[legal_auxiliary "合成回归事实，不是裁判事实或一般规则"]
def baseCase : Facts :=
  { versionApplicable := .yes
    provider := .yes
    owner := .yes
    contractBinding := .yes
    contractBreach := .yes
    ordinaryLegalBreach := .no
    qualifying942Breach := .no
    covenantBreach := .no
    actualObstruction := .yes
    inServiceArea := .yes
    ongoingInfringement := .yes
    concreteRecurrence := .no
    persistentObstacle := .yes
    alteredCondition := .yes
    restorationAppropriate := .yes }

@[legal_auxiliary "固定请求回归输入；候选仅比较已提出且对应的停止侵害请求"]
def stopClaim : Request :=
  ⟨.stopInfringement, .yes, .yes⟩

@[legal_auxiliary "固定排除妨碍回归请求输入"]
def removeClaim : Request :=
  ⟨.removeObstruction, .yes, .yes⟩

@[legal_auxiliary "固定恢复原状回归请求输入"]
def restoreClaim : Request :=
  ⟨.restoreCondition, .yes, .yes⟩

/-- 第1条成立不蕴含942条第2款必然触发。 -/
theorem art1_does_not_imply_art942 :
    ∃ f : Facts,
      support .strict f stopClaim = .yes ∧
      scope942 f = .no := by
  refine ⟨baseCase, ?_, ?_⟩ <;> decide

/-- 实际妨碍单变量反例。 -/
example :
    gate baseCase = .yes ∧
    gate { baseCase with actualObstruction := .no } = .no ∧
    gate { baseCase with actualObstruction := .unknown } =
      .unknown := by
  decide

/-- 合同绑定与合同违反不能混同。 -/
example :
    gate baseCase = .yes ∧
    gate { baseCase with contractBinding := .no } = .no := by
  decide

/-- 存在妨碍但无任何适用违反依据。 -/
example :
    gate { baseCase with contractBreach := .no } = .no := by
  decide

/-- 单独改变停止侵害事实，不影响其他两种责任。 -/
example :
    let f := { baseCase with ongoingInfringement := .no }
    support .strict baseCase stopClaim = .yes ∧
    support .strict f stopClaim = .no ∧
    support .strict f removeClaim = .yes ∧
    support .strict f restoreClaim = .yes := by
  decide

/-- 单独改变持续障碍事实。 -/
example :
    let f := { baseCase with persistentObstacle := .no }
    support .strict baseCase removeClaim = .yes ∧
    support .strict f removeClaim = .no ∧
    support .strict f stopClaim = .yes ∧
    support .strict f restoreClaim = .yes := by
  decide

/-- 单独改变恢复原状适当性。 -/
example :
    let f := { baseCase with restorationAppropriate := .no }
    support .strict baseCase restoreClaim = .yes ∧
    support .strict f restoreClaim = .no ∧
    support .strict f stopClaim = .yes ∧
    support .strict f removeClaim = .yes := by
  decide

/-- 单独改变具体请求的对应性证据。 -/
example :
    support .strict baseCase restoreClaim = .yes ∧
    support .strict baseCase
      { restoreClaim with correspondence := .unknown } =
      .unknown := by
  decide

/-- 942条范围内的违反行为，不自动证明实际妨碍。 -/
example :
    let f := { baseCase with qualifying942Breach := .yes }
    scope942 f = .yes ∧
    scope942 { f with actualObstruction := .no } = .yes ∧
    support .strict
      { f with actualObstruction := .no } stopClaim = .no := by
  decide

/-- 合理制止不自动证明报告、协助义务已经履行。 -/
example :
    let f := { baseCase with qualifying942Breach := .yes }
    let a : Action942 := ⟨.yes, .yes, .yes⟩
    restraint942 f a = .yes ∧
    performance942 f a = .yes ∧
    restraint942 f { a with reportedToAuthority := .no } =
      .yes ∧
    performance942 f { a with reportedToAuthority := .no } =
      .no := by
  decide

/-- 修正版本的适用性未知，不自动适用现行版本。 -/
example :
    gate { baseCase with versionApplicable := .unknown } =
      .unknown := by
  decide

/-! ## 多解释边界：停止后存在具体再次发生危险 -/

@[legal_auxiliary "两候选的合成分歧见证，不是裁判事实"]
def pausedCase : Facts :=
  { baseCase with
    ongoingInfringement := .no
    concreteRecurrence := .yes }

/--
严格停止说候选。
unverified表示尚未完成专门法学复核，
不是对该口径权威效力的确认。
-/
@[legal_model]
def strictCandidate :
    CnLaw.Interpretation.Candidate Facts :=
  { id := "property-obstruction-stop-strict"
    provisionId := "property_service_interp#art1"
    methods := [.literal, .systematic]
    basis :=
      { kind := .judicialInterpretation
        sourceTitle := "物业服务纠纷司法解释第1条"
        documentNumber := "法释〔2020〕17号（修改决定）"
        effectiveDate := some 20210101
        scopeNote := "停止侵害的持续行为口径，待复核" }
    status := .unverified
    applies := fun f => gate f = .yes
    holds := fun f =>
      support .strict f stopClaim = .yes }

/--
预防性扩张候选。
结合民法典179、1167条讨论再次侵害风险，
并不据此直接认定1167条的独立侵权请求权成立。
-/
@[legal_model]
def preventiveCandidate :
    CnLaw.Interpretation.Candidate Facts :=
  { id := "property-obstruction-stop-preventive"
    provisionId := "property_service_interp#art1"
    methods := [.systematic, .purposive]
    basis :=
      { kind := .judicialInterpretation
        sourceTitle := "物业服务纠纷司法解释第1条"
        documentNumber := "法释〔2020〕17号（修改决定）"
        effectiveDate := some 20210101
        scopeNote := "结合民法典179、1167条讨论预防性救济，待复核" }
    status := .unverified
    applies := fun f => gate f = .yes
    holds := fun f =>
      support .preventive f stopClaim = .yes }

/-- 第1条待复核的解释分歧：已发生实际妨碍、行为现已停止但有具体再发危险时，
严格持续行为口径与预防性救济口径对停止侵害请求的支持结论不同。
两候选均为 unverified，不据此认定现行裁判冲突或立法瑕疵。 -/
theorem art1_stop_interpretation_divergence :
    CnLaw.Interpretation.DisagreeOn
      (fun f : Facts => gate f = .yes)
      strictCandidate.holds
      preventiveCandidate.holds := by
  refine ⟨pausedCase, ?_, ?_⟩
  · decide
  · right
    change support .preventive pausedCase stopClaim = .yes ∧
      ¬ support .strict pausedCase stopClaim = .yes
    decide

/-- 单独改变再次发生危险，严格模型保持不变。 -/
example :
    support .strict pausedCase stopClaim = .no ∧
    support .strict
      { pausedCase with concreteRecurrence := .no }
      stopClaim = .no ∧
    support .preventive pausedCase stopClaim = .yes ∧
    support .preventive
      { pausedCase with concreteRecurrence := .no }
      stopClaim = .no := by
  decide

/-- 待复核候选不能冒充已确认的现行解释。 -/
theorem art1_candidates_not_current :
    strictCandidate.isCurrent = false ∧
    preventiveCandidate.isCurrent = false := by
  decide

/-! ## 版本化法源及实际模型绑定

版别采用法源版本日期，而非施行日或仓库提交日。
解释虽有语料键，尚未纳入全国库登记，故使用 pending；民法典维持 registered。
第1条的文号是修改决定的文号；不另造修正后解释的独立文号。
-/

@[legal_source]
def art1Source : SourceText :=
  { provision := ⟨.pending "property_service_interp" "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释",
      "2020-12-23", .ordinary 1, "1"⟩
    quotation := "业主违反物业服务合同或者法律、法规、管理规约，实施妨碍物业服务与管理的行为，物业服务人请求业主承担停止侵害、排除妨碍、恢复原状等相应民事责任的，人民法院应予支持。" }

@[legal_source]
def art937ProviderSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 937, "2"⟩
    quotation := "物业服务人包括物业服务企业和其他管理人。" }

@[legal_source]
def art939BindingSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 939, "1"⟩
    quotation := "建设单位依法与物业服务人订立的前期物业服务合同，以及业主委员会与业主大会依法选聘的物业服务人订立的物业服务合同，对业主具有法律约束力。" }

@[legal_source]
def art179CombinationSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 179, "3"⟩
    quotation := "本条规定的承担民事责任的方式，可以单独适用，也可以合并适用。" }

@[legal_source]
def art942Source : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 942, "2"⟩
    quotation := "对物业服务区域内违反有关治安、环保、消防等法律法规的行为，物业服务人应当及时采取合理措施制止、向有关行政主管部门报告并协助处理。" }

@[legal_source]
def art1167Source : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 1167, "1"⟩
    quotation := "侵权行为危及他人人身、财产安全的，被侵权人有权请求侵权人承担停止侵害、排除妨碍、消除危险等侵权责任。" }

/-- S1：共同要件及违反依据的选择关系。 -/
def art1GateReading : Reading SourceText :=
  { source := art1Source
    methods := [.literal, .systematic]
    conclusion := "违反合同或法律法规、管理规约与实际妨碍分别成立；合同路径须有约束力，其他规范违反路径独立。"
    scopeNote := "2020年修正第1条，自2021-01-01施行；只处理业主与相关物业服务人的本条请求。"
    supporting :=
      [⟨art937ProviderSource, .relatedProvision, "物业服务人资格的主体范围"⟩,
       ⟨art939BindingSource, .relatedProvision, "合同对业主的约束力前提"⟩,
       ⟨art942Source, .relatedProvision, "本款违法行为只是独立法律法规违反路径之一，不自动成立实际妨碍"⟩]
    assumptions := ["同一行为的违反依据和妨碍事实分别输入；法律与法规分别认定后可经显式桥接输入原合并证据字段。",
      "三值合取析取只是证据传播约定，不是举证责任规则。"]
    externalFacts := ["主法和解释的时间适用性、主体资格、合同约束力、规范违反及实际妨碍由外部认定。"] }

@[legal_model]
def violationModel : LegalModel (Facts → Evidence) :=
  ⟨art1GateReading, violation⟩

@[legal_model]
def gateModel : LegalModel (Facts → Evidence) :=
  ⟨art1GateReading, gate⟩

/-- 第1条明示的违反依据类别，非法律动作；不枚举各项法律或法规的具体内容。 -/
@[legal_model, legal_non_action]
inductive ViolationBasis where
  | contract
  | law
  | regulation
  | covenant
  deriving DecidableEq, Repr

def violationBasisReading : Reading SourceText :=
  { art1GateReading with
    conclusion := "分别识别物业服务合同、法律、法规、管理规约四类违反依据；法律与法规违反为独立的析取路径。"
    scopeNote := "只映射明示依据类别，不穷尽具体法律、法规或合同内容，也不排除其他条文下独立请求权。"
    assumptions := ["类别本身不是违反证据；四类输入是同一行为经外部核验的违反证据。合同仍须另核验约束力。",
      "法律、法规两项以三值析取写入原 ordinaryLegalBreach；qualifying942Breach 保持独立，不由类别推断。"] }

@[legal_model]
def violationBasisModel : LegalModel (List ViolationBasis) :=
  ⟨violationBasisReading, [.contract, .law, .regulation, .covenant]⟩

@[legal_model]
def violationBasisMapping : LegalModel.EnumerationMapping violationBasisModel where
  entries := [("物业服务合同", [.contract]), ("法律", [.law]),
    ("法规", [.regulation]), ("管理规约", [.covenant])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-- 显式输入各类违反的证据；仅更新原三个违反字段，不推定合同约束力或实际妨碍。 -/
@[legal_model]
def withViolationBasisEvidence (f : Facts) (evidence : ViolationBasis → Evidence) : Facts :=
  { f with
    contractBreach := evidence .contract
    ordinaryLegalBreach := evOr (evidence .law) (evidence .regulation)
    covenantBreach := evidence .covenant }

@[legal_model]
def violationBasisBridgeModel : LegalModel (Facts → (ViolationBasis → Evidence) → Facts) :=
  ⟨violationBasisReading, withViolationBasisEvidence⟩

/-- 对所有输入，桥接后的判断仍为原违反依据析取式。 -/
theorem art1_basis_bridge_violation (f : Facts) (e : ViolationBasis → Evidence) :
    violation (violationBasisBridgeModel.expected f e) =
      evOr (evAnd f.contractBinding (e .contract))
        (evOr (evOr (evOr (e .law) (e .regulation)) f.qualifying942Breach)
          (e .covenant)) := rfl

/-- 第1条的三种明列责任方式是请求标的的类别，不是物业服务人的动作权限。 -/
def remedyReading : Reading SourceText :=
  { source := art1Source
    methods := [.literal, .systematic]
    conclusion := "停止侵害、排除妨碍、恢复原状为三个独立的责任请求类别。"
    scopeNote := "只列原文明示三项；等字保留开放性，不穷尽责任方式。"
    supporting := [⟨art179CombinationSource, .relatedProvision, "责任方式可单独或合并适用，不从一项推定其他项"⟩]
    assumptions := ["枚举表示请求标的，不表示物业服务人有权自行实施该措施。"] }

@[legal_model]
def remedyModel : LegalModel (List Remedy) :=
  ⟨remedyReading, [.stopInfringement, .removeObstruction, .restoreCondition]⟩

@[legal_model]
def remedyMapping : LegalModel.EnumerationMapping remedyModel where
  entries := [("停止侵害", [.stopInfringement]),
    ("排除妨碍", [.removeObstruction]), ("恢复原状", [.restoreCondition])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-- S2：保留原来的逐项对应性判断和两种停止侵害解释。 -/
def art1SupportReading : Reading SourceText :=
  { source := art1Source
    methods := [.literal, .systematic]
    conclusion := "共同要件、具体请求、对应性及该责任方式的事实条件均须分别核验；排除妨碍须持续障碍，不要求恢复适当性；恢复原状须状态改变及恢复适当性，不要求持续障碍。两项请求不互相推出。"
    scopeNote := "只给出本条模型内的请求判断；严格停止与预防性扩张仍是并列候选。两项独立请求由 Request.kind 区分，停止侵害候选选择不改变其输出。"
    supporting :=
      [⟨art179CombinationSource, .relatedProvision, "单独或合并适用不等于任一请求当然成立"⟩,
       ⟨art937ProviderSource, .relatedProvision, "物业服务人资格"⟩,
       ⟨art939BindingSource, .relatedProvision, "合同约束力前提"⟩,
       ⟨art1167Source, .relatedProvision, "仅讨论预防性救济边界，不推导本条之外的独立侵权请求权"⟩]
    assumptions := ["持续侵害、具体再发危险、持续障碍、状态改变及恢复适当性是原模型解释条件，不冒充法条新增明文。"]
    externalFacts := ["各项请求是否提出、对应性以及各自事实条件须单独认定；未知不等于否定。"] }

@[legal_model]
def fitModel : LegalModel (StopPolicy → Facts → Remedy → Evidence) :=
  ⟨art1SupportReading, fit⟩

@[legal_model]
def supportModel : LegalModel (StopPolicy → Facts → Request → Evidence) :=
  ⟨art1SupportReading, support⟩

/-- 同一实际绑定的责任标签投影，任意请求、对应性及解释参数均保留。 -/
theorem support_model_eq (p : StopPolicy) (f : Facts) (kind : Remedy)
    (requested correspondence : Evidence) :
    supportModel.expected p f ⟨kind, requested, correspondence⟩ =
      support p f ⟨kind, requested, correspondence⟩ := rfl

/-- 排除妨碍投影等于原判断，包括证据不足和否定输出。 -/
theorem removal_model_eq (p : StopPolicy) (f : Facts)
    (requested correspondence : Evidence) :
    supportModel.expected p f ⟨.removeObstruction, requested, correspondence⟩ =
      support p f ⟨.removeObstruction, requested, correspondence⟩ :=
  support_model_eq p f .removeObstruction requested correspondence

/-- 恢复原状投影等于原判断，包括证据不足和否定输出。 -/
theorem restoration_model_eq (p : StopPolicy) (f : Facts)
    (requested correspondence : Evidence) :
    supportModel.expected p f ⟨.restoreCondition, requested, correspondence⟩ =
      support p f ⟨.restoreCondition, requested, correspondence⟩ :=
  support_model_eq p f .restoreCondition requested correspondence

/-- 原全称命题与实际绑定一致，不改写原命题的前提。 -/
theorem removal_model_iff (p : StopPolicy) (f : Facts)
    (requested correspondence : Evidence) :
    supportModel.expected p f ⟨.removeObstruction, requested, correspondence⟩ = .yes ↔
      gate f = .yes ∧ requested = .yes ∧ correspondence = .yes ∧
      f.persistentObstacle = .yes :=
  art1_remove_iff p f requested correspondence

theorem restoration_model_iff (p : StopPolicy) (f : Facts)
    (requested correspondence : Evidence) :
    supportModel.expected p f ⟨.restoreCondition, requested, correspondence⟩ = .yes ↔
      gate f = .yes ∧ requested = .yes ∧ correspondence = .yes ∧
      f.alteredCondition = .yes ∧ f.restorationAppropriate = .yes :=
  art1_restore_iff p f requested correspondence

/-- 第942条第2款：动作分类不同于第1条的请求标的。 -/
@[legal_model, legal_action]
inductive Duty942 where
  | restrain
  | report
  | assist
  deriving DecidableEq, Repr

def art942Reading : Reading SourceText :=
  { source := art942Source
    methods := [.literal, .systematic]
    conclusion := "本款范围内分别核验及时合理制止、报告、协助处理；三项共同履行与第1条请求支持不同。"
    scopeNote := "只处理第942条第2款的义务及履行，不授予行政强制权限，也不重复登记覆盖。"
    supporting := [⟨art1Source, .relatedProvision, "区分业主实际妨碍的民事责任请求与本款义务"⟩]
    assumptions := ["治安、环保、消防等属于开放列举，仍沿用 qualifying942Breach 合并输入；显式桥接区分领域关联和实际违法，并保留其他符合本款的违法证据。"]
    externalFacts := ["版本适用、物业服务人资格、区域及违法类型、各项履行的及时合理性和事实由外部认定。"] }

@[legal_model]
def scope942Model : LegalModel (Facts → Evidence) :=
  ⟨art942Reading, scope942⟩

@[legal_model]
def restraint942Model : LegalModel (Facts → Action942 → Evidence) :=
  ⟨art942Reading, restraint942⟩

@[legal_model]
def performance942Model : LegalModel (Facts → Action942 → Evidence) :=
  ⟨art942Reading, performance942⟩

/-- 第942条第2款明示的违法领域，不是法律动作，也不是违法事实。 -/
@[legal_model, legal_non_action]
inductive ViolationDomain942 where
  | publicSecurity
  | environmentalProtection
  | fireSafety
  deriving DecidableEq, Repr

def domain942Reading : Reading SourceText :=
  { art942Reading with
    conclusion := "治安、环保、消防是明示领域；领域关联不等于违反有关法律法规。"
    scopeNote := "等字保留开放性：明列映射不穷尽本款违法领域，其他符合本款的违法证据单独输入。"
    assumptions := ["related 与 unlawful 分别是同一行为的领域关联及违反该领域有关法律法规的证据；不从领域名称或关联推断违法。",
      "otherQualifyingBreach 必须是外部认定的其他符合本款的违法证据；未核验不能当作 no。",
      "三值合取、析取只合并证据；仍由原 scope942 核验区域、主体与版本。"] }

@[legal_model]
def domain942Model : LegalModel (List ViolationDomain942) :=
  ⟨domain942Reading, [.publicSecurity, .environmentalProtection, .fireSafety]⟩

@[legal_model]
def domain942Mapping : LegalModel.EnumerationMapping domain942Model where
  entries := [("治安", [.publicSecurity]), ("环保", [.environmentalProtection]),
    ("消防", [.fireSafety])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-- 仅把领域关联、实际违法及其他符合本款的违法证据合并回原字段。 -/
@[legal_model]
def with942DomainEvidence (f : Facts)
    (related unlawful : ViolationDomain942 → Evidence)
    (otherQualifyingBreach : Evidence) : Facts :=
  { f with
    qualifying942Breach :=
      evOr (evAnd (related .publicSecurity) (unlawful .publicSecurity))
        (evOr (evAnd (related .environmentalProtection) (unlawful .environmentalProtection))
          (evOr (evAnd (related .fireSafety) (unlawful .fireSafety)) otherQualifyingBreach)) }

@[legal_model]
def domain942BridgeModel : LegalModel
    (Facts → (ViolationDomain942 → Evidence) → (ViolationDomain942 → Evidence) → Evidence → Facts) :=
  ⟨domain942Reading, with942DomainEvidence⟩

/-- 桥接不改变原范围判断；领域、违法及开放余项仍须输入证据。 -/
theorem art942_domain_bridge_scope (f : Facts) (related unlawful : ViolationDomain942 → Evidence)
    (other : Evidence) :
    scope942 (domain942BridgeModel.expected f related unlawful other) =
      evAnd f.versionApplicable (evAnd f.provider (evAnd f.inServiceArea
        (evOr (evAnd (related .publicSecurity) (unlawful .publicSecurity))
          (evOr (evAnd (related .environmentalProtection) (unlawful .environmentalProtection))
            (evOr (evAnd (related .fireSafety) (unlawful .fireSafety)) other))))) := rfl

@[legal_model]
def duty942Model : LegalModel (List Duty942) :=
  ⟨art942Reading, [.restrain, .report, .assist]⟩

@[legal_model]
def duty942Mapping : LegalModel.EnumerationMapping duty942Model where
  entries := [("及时采取合理措施制止", [.restrain]),
    ("向有关行政主管部门报告", [.report]), ("协助处理", [.assist])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-- 共享动作只表达抽象类别，不省略本地模型中的主体、对象和条件。 -/
@[legal_model]
def duty942ActionAdapter : LegalModel (Duty942 → List Action) :=
  ⟨art942Reading, fun d => match d with
    | .restrain => [.takeMeasure]
    | .report => [.report]
    | .assist => [.assist]⟩

/-- 逐项读取原履行事实，保留原来的三项合取规则。 -/
@[legal_model]
def duty942Evidence (a : Action942) : Duty942 → Evidence
  | .restrain => a.timelyReasonableRestraint
  | .report => a.reportedToAuthority
  | .assist => a.assistedHandling

@[legal_model]
def duty942EvidenceModel : LegalModel (Action942 → Duty942 → Evidence) :=
  ⟨art942Reading, duty942Evidence⟩

theorem art942_duties_match_performance (f : Facts) (a : Action942) :
    performance942 f a =
      evAnd (scope942 f) (evAnd (duty942Evidence a .restrain)
        (evAnd (duty942Evidence a .report) (duty942Evidence a .assist))) := rfl

/-- 两候选的 ID、适用域、实质判断和未审定状态均保留。 -/
def strictReading : Reading SourceText :=
  { art1SupportReading with
    methods := [.literal, .systematic]
    conclusion := "严格停止说：已停止且仅有再次发生危险，不满足持续侵害的条件。"
    scopeNote := "property-obstruction-stop-strict；未核验候选，不进入现行规则集。" }

def preventiveReading : Reading SourceText :=
  { art1SupportReading with
    methods := [.systematic, .purposive]
    conclusion := "预防性扩张说：实际妨碍已经发生且有具体再发危险，可能支持停止侵害请求。"
    scopeNote := "property-obstruction-stop-preventive；未核验候选，不认定第1167条独立请求权成立。" }

@[legal_model]
def strictCandidateModel : LegalModel (Candidate Facts) :=
  ⟨strictReading, strictCandidate⟩

@[legal_model]
def preventiveCandidateModel : LegalModel (Candidate Facts) :=
  ⟨preventiveReading, preventiveCandidate⟩

/-! ## 绑定及请求分离回归 -/

example : remedyMapping.decode "停止侵害" = some [.stopInfringement] ∧
    remedyMapping.decode "排除妨碍" = some [.removeObstruction] ∧
    remedyMapping.decode "恢复原状" = some [.restoreCondition] ∧
    remedyMapping.decode "赔偿损失" = none := by
  decide

example : duty942Mapping.decode "及时采取合理措施制止" = some [.restrain] ∧
    duty942Mapping.decode "向有关行政主管部门报告" = some [.report] ∧
    duty942Mapping.decode "协助处理" = some [.assist] := by
  decide

/-- 两项请求各自未提出或对应性不明，不影响另一项。 -/
example :
    supportModel.expected .strict baseCase ⟨.removeObstruction, .yes, .yes⟩ = .yes ∧
    supportModel.expected .strict baseCase ⟨.restoreCondition, .yes, .yes⟩ = .yes ∧
    supportModel.expected .strict baseCase ⟨.removeObstruction, .no, .yes⟩ = .no ∧
    supportModel.expected .strict baseCase ⟨.restoreCondition, .yes, .yes⟩ = .yes ∧
    supportModel.expected .strict baseCase ⟨.removeObstruction, .yes, .yes⟩ = .yes ∧
    supportModel.expected .strict baseCase ⟨.restoreCondition, .no, .yes⟩ = .no ∧
    supportModel.expected .strict baseCase ⟨.removeObstruction, .yes, .unknown⟩ = .unknown ∧
    supportModel.expected .strict baseCase ⟨.restoreCondition, .yes, .yes⟩ = .yes ∧
    supportModel.expected .strict baseCase ⟨.removeObstruction, .yes, .yes⟩ = .yes ∧
    supportModel.expected .strict baseCase ⟨.restoreCondition, .yes, .unknown⟩ = .unknown := by
  decide

/-- 同一妨碍事实下，分别改变两种责任的必要事实。 -/
example :
    let withoutObstacle := { baseCase with persistentObstacle := .no }
    let withoutChange := { baseCase with alteredCondition := .no }
    supportModel.expected .strict withoutObstacle ⟨.removeObstruction, .yes, .yes⟩ = .no ∧
    supportModel.expected .strict withoutObstacle ⟨.restoreCondition, .yes, .yes⟩ = .yes ∧
    supportModel.expected .strict withoutChange ⟨.removeObstruction, .yes, .yes⟩ = .yes ∧
    supportModel.expected .strict withoutChange ⟨.restoreCondition, .yes, .yes⟩ = .no := by
  decide

/-- 任一停止侵害解释下，两项请求的未知证据和否定输出仍分别判断。 -/
example (p : StopPolicy) :
    supportModel.expected p baseCase ⟨.removeObstruction, .unknown, .yes⟩ = .unknown ∧
    supportModel.expected p baseCase ⟨.restoreCondition, .yes, .yes⟩ = .yes ∧
    supportModel.expected p baseCase ⟨.removeObstruction, .yes, .yes⟩ = .yes ∧
    supportModel.expected p baseCase ⟨.restoreCondition, .unknown, .yes⟩ = .unknown ∧
    supportModel.expected p baseCase ⟨.removeObstruction, .yes, .no⟩ = .no ∧
    supportModel.expected p baseCase ⟨.restoreCondition, .yes, .yes⟩ = .yes ∧
    supportModel.expected p baseCase ⟨.removeObstruction, .yes, .yes⟩ = .yes ∧
    supportModel.expected p baseCase ⟨.restoreCondition, .yes, .no⟩ = .no :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## v2：违反依据及违法领域桥接回归 -/

/-- 锁定法源原词及枚举值；不以同义词替换原文，不增加未明示的构造器。 -/
example : violationBasisMapping.entries =
    [("物业服务合同", [.contract]), ("法律", [.law]),
      ("法规", [.regulation]), ("管理规约", [.covenant])] := rfl

example : domain942Mapping.entries =
    [("治安", [.publicSecurity]), ("环保", [.environmentalProtection]),
      ("消防", [.fireSafety])] := rfl

/-- 仅违反法律与仅违反法规均走原合并路径；既不要求二者同时成立，也不推定妨碍。 -/
example :
    let onlyLaw : ViolationBasis → Evidence := fun
      | .law => .yes
      | _ => .no
    let onlyRegulation : ViolationBasis → Evidence := fun
      | .regulation => .yes
      | _ => .no
    let l := violationBasisBridgeModel.expected baseCase onlyLaw
    let r := violationBasisBridgeModel.expected baseCase onlyRegulation
    l.ordinaryLegalBreach = .yes ∧ r.ordinaryLegalBreach = .yes ∧
    l = r ∧ gateModel.expected l = .yes ∧ gateModel.expected r = .yes ∧
    gateModel.expected { l with actualObstruction := .no } = .no ∧
    gateModel.expected { r with actualObstruction := .no } = .no := by
  decide

/-- 证据不足保持 unknown；合同违反不代替合同约束力。 -/
example :
    let missingLaw : ViolationBasis → Evidence := fun
      | .law => .unknown
      | _ => .no
    let onlyContract : ViolationBasis → Evidence := fun
      | .contract => .yes
      | _ => .no
    let onlyCovenant : ViolationBasis → Evidence := fun
      | .covenant => .yes
      | _ => .no
    gateModel.expected (violationBasisBridgeModel.expected baseCase missingLaw) = .unknown ∧
    gateModel.expected (violationBasisBridgeModel.expected baseCase (fun _ => .no)) = .no ∧
    gateModel.expected (violationBasisBridgeModel.expected baseCase onlyContract) = .yes ∧
    gateModel.expected (violationBasisBridgeModel.expected
      { baseCase with contractBinding := .no } onlyContract) = .no ∧
    gateModel.expected (violationBasisBridgeModel.expected
      { baseCase with contractBinding := .no } onlyCovenant) = .yes := by
  decide

/-- 已知消防领域，分别核验没有违法、违法证据不足及实际违法。 -/
example :
    let related : ViolationDomain942 → Evidence := fun
      | .fireSafety => .yes
      | _ => .no
    let missing : ViolationDomain942 → Evidence := fun
      | .fireSafety => .unknown
      | _ => .no
    let proven : ViolationDomain942 → Evidence := fun
      | .fireSafety => .yes
      | _ => .no
    scope942Model.expected (domain942BridgeModel.expected baseCase related (fun _ => .no) .no) = .no ∧
    scope942Model.expected (domain942BridgeModel.expected baseCase related missing .no) = .unknown ∧
    scope942Model.expected (domain942BridgeModel.expected baseCase related proven .no) = .yes ∧
    scope942Model.expected (domain942BridgeModel.expected baseCase (fun _ => .no) proven .no) = .no ∧
    scope942Model.expected (domain942BridgeModel.expected
      { baseCase with actualObstruction := .no } related proven .no) = .yes ∧
    gateModel.expected (domain942BridgeModel.expected
      { baseCase with actualObstruction := .no } related proven .no) = .no := by
  decide

/-- 每个明示领域均可独立成立；开放余项成立或未知也不被丢弃。 -/
example :
    let security : ViolationDomain942 → Evidence := fun
      | .publicSecurity => .yes
      | _ => .no
    let environment : ViolationDomain942 → Evidence := fun
      | .environmentalProtection => .yes
      | _ => .no
    scope942Model.expected (domain942BridgeModel.expected baseCase security security .no) = .yes ∧
    scope942Model.expected (domain942BridgeModel.expected baseCase environment environment .no) = .yes ∧
    scope942Model.expected (domain942BridgeModel.expected baseCase (fun _ => .no) (fun _ => .no) .yes) = .yes ∧
    scope942Model.expected (domain942BridgeModel.expected baseCase (fun _ => .no) (fun _ => .no) .unknown) = .unknown := by
  decide

end CnLaw.Semantics.PropertyObstruction
