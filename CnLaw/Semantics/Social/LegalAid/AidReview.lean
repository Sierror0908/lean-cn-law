import CnLaw.Generated.Social.LegalAidLaw
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary
import Init.Omega

/-!
《中华人民共和国法律援助法》（2021-08-20 通过，2022-01-01 施行）第 43、44、49 条与
《办理法律援助案件程序规定》（司法部令第 148 号修订）第 13、17、19、21–24、39、44 条。
限 2023 年 9 月 1 日起的普通依申请案件。各环节传入自身的实际起算事件。
-/

namespace CnLaw.Semantics.AidReview

open CnLaw CnLaw.Generated.LegalAidLaw CnLaw.LawSource CnLaw.Interpretation
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

@[legal_auxiliary "核验法律援助法骨架第 43、44、49 条有效款项路径，不引入额外法律判断"]
theorem source_paths :
    [sec_43, sec_44, sec_49].all (fun s => s.live "1" && s.live "2") = true ∧
    sec_49.live "3" = true ∧
    [1, 2, 3].all (fun i => sec_44.hasPath [1, i]) = true := by decide

/-- 当事人补充材料或说明所需时间、机构请求异地协作核查时间逐日核定。 -/
@[legal_model] structure Day where
  supplementation : Bool := false
  cooperation : Bool := false
  holiday : Bool := false
  deriving Repr

@[legal_auxiliary "以自然日序映射每日节假日与扣除情形的函数类型别名"]
abbrev Calendar := Nat → Day

/-- 各环节的起点依次为收到申请、作出给予决定、收到不予或终止决定、收到异议。 -/
@[legal_auxiliary "审查、指派、异议与复核答复四类程序时限阶段标签，由各条具体时限规则直接绑定"]
inductive Stage where
  | decision | assignment | objection | response
  deriving DecidableEq, Repr

@[legal_model] def quota : Stage → Nat
  | .decision => 7
  | .assignment => 3
  | .objection => 15
  | .response => 5

@[legal_model] def credited (s : Stage) (d : Day) : Bool :=
  s != .decision || !(d.supplementation || d.cooperation)

/-- 从起日的次日开始计。节假日一般计入，届满日另核。 -/
@[legal_model] def elapsed (cal : Calendar) (s : Stage) (start span : Nat) : Nat :=
  (List.range span).countP fun i => credited s (cal (start + i + 1))

theorem elapsed_step (cal : Calendar) (s : Stage) (start span : Nat) :
    elapsed cal s start (span + 1) = elapsed cal s start span +
      if credited s (cal (start + span + 1)) then 1 else 0 := by
  simp [elapsed, List.range_succ, List.countP_append]

theorem skip_once_iff (cal : Calendar) (s : Stage) (start span : Nat) :
    elapsed cal s start (span + 1) = elapsed cal s start span ↔
      s = .decision ∧
      ((cal (start + span + 1)).supplementation = true ∨
       (cal (start + span + 1)).cooperation = true) := by
  rw [elapsed_step]
  simp [credited]
  grind

theorem no_other_pauses (cal : Calendar) (s : Stage) (start span : Nat)
    (hs : s ≠ .decision) : elapsed cal s start span = span := by
  induction span with
  | zero => simp [elapsed]
  | succ n ih => simp [elapsed_step, ih, credited, hs]

@[legal_model] def eligible (cal : Calendar) (s : Stage) (start span : Nat) : Bool :=
  decide (quota s ≤ elapsed cal s start span) && !(cal (start + span)).holiday

/-- horizon 为自起日向后可核实的天数。无结果表示日历范围内未找到届满日。 -/
@[legal_model] def deadline (cal : Calendar) (s : Stage) (start horizon : Nat) : Option Nat :=
  ((List.range (horizon + 1)).find? (eligible cal s start)).map (start + ·)

theorem deadline_iff (cal : Calendar) (s : Stage) (start horizon due : Nat) :
    deadline cal s start horizon = some due ↔
      ∃ n, n ≤ horizon ∧ due = start + n ∧ eligible cal s start n = true ∧
        ∀ i, i < n → eligible cal s start i = false := by
  unfold deadline
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨n, h, rfl⟩
    obtain ⟨ok, i, hi, heq, first⟩ := List.find?_eq_some_iff_getElem.mp h
    rw [List.getElem_range] at heq
    subst i
    simp only [List.length_range] at hi
    refine ⟨n, by omega, rfl, ok, ?_⟩
    intro j hj
    simpa using first j hj
  · rintro ⟨n, hn, rfl, ok, first⟩
    refine ⟨n, List.find?_eq_some_iff_getElem.mpr ⟨ok, n, by simpa using Nat.lt_succ_of_le hn, ?_, ?_⟩, rfl⟩
    · exact List.getElem_range _
    · intro i hi
      simp [first i hi]

theorem insufficient_calendar_iff (cal : Calendar) (s : Stage) (start horizon : Nat) :
    deadline cal s start horizon = none ↔
      ∀ n, n ≤ horizon → elapsed cal s start n < quota s ∨
        (cal (start + n)).holiday = true := by
  simp [deadline, List.find?_eq_none, eligible, Nat.lt_succ_iff]
  grind

theorem deadline_bounds (cal : Calendar) (s : Stage) (start horizon due : Nat)
    (h : deadline cal s start horizon = some due) :
    start + quota s ≤ due ∧ due ≤ start + horizon ∧ (cal due).holiday = false := by
  obtain ⟨n, hn, rfl, ok, _⟩ := (deadline_iff ..).mp h
  simp [eligible] at ok
  have upper : elapsed cal s start n ≤ n := by
    unfold elapsed
    exact Nat.le_trans List.countP_le_length (by simp)
  exact ⟨by omega, by omega, ok.2⟩

theorem longer_calendar (cal : Calendar) (s : Stage) (start horizon extra due : Nat)
    (h : deadline cal s start horizon = some due) :
    deadline cal s start (horizon + extra) = some due := by
  obtain ⟨n, hn, rest⟩ := (deadline_iff ..).mp h
  exact (deadline_iff ..).mpr ⟨n, by omega, rest⟩

theorem ordinary_deadline (s : Stage) (start horizon : Nat) (h : quota s ≤ horizon) :
    deadline (fun _ => {}) s start horizon = some (start + quota s) := by
  have plain : ∀ n, elapsed (fun _ => {}) s start n = n := by
    intro n
    induction n with
    | zero => simp [elapsed]
    | succ n ih => simp [elapsed_step, ih, credited]
  refine (deadline_iff ..).mpr ⟨quota s, h, rfl, ?_, ?_⟩
  · simp [eligible, plain]
  · intro n hn
    simp [eligible, plain, hn]

@[legal_auxiliary "实际行为日序与法定届满日比较结果的四值技术状态"]
inductive Timing where
  | reversed | unresolved | within | late
  deriving Repr, DecidableEq

/-- 在同一日序上核对实际行为。日期倒置、日历不够与超过期限分开。 -/
@[legal_model] def compareDay (cal : Calendar) (s : Stage) (start horizon actual : Nat) : Timing :=
  if actual < start then .reversed
  else match deadline cal s start horizon with
    | none => .unresolved
    | some due => if actual ≤ due then .within else .late

theorem within_iff (cal : Calendar) (s : Stage) (start horizon actual : Nat) :
    compareDay cal s start horizon actual = .within ↔ start ≤ actual ∧
      ∃ due, deadline cal s start horizon = some due ∧ actual ≤ due := by
  by_cases before : actual < start
  · simp [compareDay, before, Nat.not_le.mpr before]
  · cases h : deadline cal s start horizon <;> simp [compareDay, before, h, Nat.le_of_not_gt before]

theorem cutoff (cal : Calendar) (s : Stage) (start horizon due : Nat)
    (h : deadline cal s start horizon = some due) :
    compareDay cal s start horizon due = .within ∧
    compareDay cal s start horizon (due + 1) = .late := by
  have bound := deadline_bounds cal s start horizon due h
  simp [compareDay, h, show ¬due < start by omega, show ¬due + 1 < start by omega]

@[legal_model, legal_non_action] inductive Filing where
  | litigation | arbitration | reconsideration
  deriving Repr, DecidableEq

/-- 仅在确需及时起诉或申请时提供该项。运行中可剩零个整日，已经届满单列。 -/
@[legal_auxiliary "法定时效或期限剩余整日数的三值输入状态，非法条明列类别"]
inductive Limit where
  | running (daysLeft : Nat) | expired | pending
  deriving Repr

@[legal_model] structure Urgency where
  timelyFiling : Option (Filing × Limit) := none
  immediatePropertyPreservation : Bool := false
  immediateEvidencePreservation : Bool := false
  immediateAdvanceExecution : Bool := false
  otherPrescribed : Bool := false
  deriving Repr

@[legal_model] def independent (u : Urgency) : Bool :=
  u.immediatePropertyPreservation || u.immediateEvidencePreservation ||
    u.immediateAdvanceExecution || u.otherPrescribed

/-- 第 44 条。只检验先行援助许可，无须等到普通审查期末。 -/
@[legal_model] def mayAssistEarly (u : Urgency) : Option Bool :=
  if independent u then some true
  else match u.timelyFiling with
    | some (_, .running n) => some (decide (n < 7))
    | some (_, .pending) => none
    | _ => some false

theorem early_iff (u : Urgency) :
    mayAssistEarly u = some true ↔ independent u = true ∨
      ∃ f n, u.timelyFiling = some (f, .running n) ∧ n < 7 := by
  unfold mayAssistEarly
  split
  · simp_all
  · rcases h : u.timelyFiling with _ | ⟨_, _ | _ | _⟩ <;> simp_all [and_assoc]

theorem early_pending_iff (u : Urgency) :
    mayAssistEarly u = none ↔ independent u = false ∧
      ∃ f, u.timelyFiling = some (f, .pending) := by
  unfold mayAssistEarly
  split
  · simp_all
  · rcases h : u.timelyFiling with _ | ⟨_, _ | _ | _⟩ <;> simp_all

theorem early_cutoff (f : Filing) :
    mayAssistEarly { timelyFiling := some (f, .running 6) } = some true ∧
    mayAssistEarly { timelyFiling := some (f, .running 7) } = some false ∧
    mayAssistEarly { timelyFiling := some (f, .expired) } = some false ∧
    mayAssistEarly { timelyFiling := some (f, .pending), immediateEvidencePreservation := true } = some true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 许可与实际先行提供分开，后者触发限期补手续与材料的义务。 -/
@[legal_model] def earlyPlan (u : Urgency) (provided : Bool) : Option Bool × Bool :=
  (mayAssistEarly u, provided)

theorem permission_not_performance (u : Urgency) (ok : mayAssistEarly u = some true) :
    earlyPlan u false = (some true, false) ∧ earlyPlan u true = (some true, true) := by
  simp [earlyPlan, ok]

@[legal_auxiliary "审查阶段申请材料齐备性与审核状态输入类型，非法条明列类别"]
inductive Application where
  | missingBeforeNotice
  | awaitingResponse
  | requiredResponseFailed
  | ready (meetsConditions : Option Bool)
  deriving Repr

@[legal_auxiliary "审查各状态的下一步程序处置结果类型，具体法定动作由下述规范投影独立绑定"]
inductive ReviewAction where
  | requestAllOrExplanation | awaitResponse | deemedWithdrawn | assess
  | grantInWriting | denyInWritingWithReasonsAndReviewInstructions
  deriving Repr, DecidableEq

/-- 保持对历史公有类型名称 `Action` 的兼容别名。 -/
@[legal_auxiliary "保持既有外部引用对 `AidReview.Action` 名称的兼容别名"]
abbrev Action := ReviewAction

/-- 限属本机构受理范围的申请。区分尚待补正与已核定未按要求补正。 -/
@[legal_model] def nextAction : Application → ReviewAction
  | .missingBeforeNotice => .requestAllOrExplanation
  | .awaitingResponse => .awaitResponse
  | .requiredResponseFailed => .deemedWithdrawn
  | .ready none => .assess
  | .ready (some true) => .grantInWriting
  | .ready (some false) => .denyInWritingWithReasonsAndReviewInstructions

theorem disposition_iff (a : Application) :
    (nextAction a = .deemedWithdrawn ↔ a = .requiredResponseFailed) ∧
    (nextAction a = .grantInWriting ↔ a = .ready (some true)) ∧
    (nextAction a = .denyInWritingWithReasonsAndReviewInstructions ↔
      a = .ready (some false)) := by
  rcases a with _ | _ | _ | (_ | (_ | _)) <;> simp [nextAction]

/-- 后续阶段按实际事件启动。收到不予决定的是申请人，收到终止决定的是受援人。 -/
@[legal_auxiliary "触发各审查、指派、异议与复核时限的实际起算事件载荷"]
inductive Event where
  | applicationReceived (day : Nat)
  | grantMade (day : Nat)
  | denialReceived (day : Nat)
  | terminationReceived (day : Nat)
  | objectionReceived (day : Nat)
  deriving Repr

@[legal_model] def dueFor (cal : Calendar) (horizon : Nat) : Event → Option Nat
  | .applicationReceived d => deadline cal .decision d horizon
  | .grantMade d => deadline cal .assignment d horizon
  | .denialReceived d | .terminationReceived d => deadline cal .objection d horizon
  | .objectionReceived d => deadline cal .response d horizon

theorem same_objection_window (cal : Calendar) (horizon d : Nat) :
    dueFor cal horizon (.denialReceived d) = dueFor cal horizon (.terminationReceived d) := rfl

theorem separate_clocks (received granted notified objection : Nat) :
    let due := dueFor (fun _ => {}) 15
    due (.applicationReceived received) = some (received + 7) ∧
    due (.grantMade granted) = some (granted + 3) ∧
    due (.denialReceived notified) = some (notified + 15) ∧
    due (.objectionReceived objection) = some (objection + 5) := by
  exact ⟨ordinary_deadline .decision _ _ (by decide), ordinary_deadline .assignment _ _ (by decide),
    ordinary_deadline .objection _ _ (by decide), ordinary_deadline .response _ _ (by decide)⟩

@[legal_auxiliary "司法行政机关异议复核结果的内部判定状态"]
inductive ObjectionResult where
  | pending | orderCorrection | upholdWithReasons
  deriving Repr, DecidableEq

/-- 司法行政机关复核认定，独立于原机构的判断。 -/
@[legal_model] def reconsiderObjection : Option Bool → ObjectionResult
  | none => .pending
  | some true => .orderCorrection
  | some false => .upholdWithReasons

@[legal_model, legal_non_action] inductive Channel where
  | administrativeReconsideration | administrativeLitigation
  deriving Repr, DecidableEq

/-- 仅列第 49 条第 3 款的两项救济入口，具体受理条件另核。 -/
@[legal_model] def channels (actual : ObjectionResult) (dissatisfied : Bool) : List Channel :=
  if actual == .upholdWithReasons && dissatisfied then
    [.administrativeReconsideration, .administrativeLitigation]
  else []

theorem channel_iff (actual : ObjectionResult) (dissatisfied : Bool) (c : Channel) :
    c ∈ channels actual dissatisfied ↔ actual = .upholdWithReasons ∧ dissatisfied = true := by
  cases actual <;> cases dissatisfied <;> cases c <;> decide

theorem reviewed_channels (qualifies : Option Bool) (dissatisfied : Bool) (c : Channel) :
    c ∈ channels (reconsiderObjection qualifies) dissatisfied ↔
      qualifies = some false ∧ dissatisfied = true := by
  rw [channel_iff]
  rcases qualifies with _ | (_ | _) <;> simp [reconsiderObjection]

/-! ## 法源—解释绑定与逐条 NormVerify 机器对照（第 43、44 条第 1 款与第 49 条） -/

/-- 第 43、44 条第 1 款与第 49 条涉及的法定程序与救济动作。 -/
@[legal_model, legal_action] inductive AidReviewRuleAction where
  | reviewWithin7DaysAndDecide
  | assignWithin3DaysOnGrant
  | notifyDenialInWritingWithReasons
  | notifySupplementationOnce
  | deemApplicationWithdrawn
  | decideEarlyAssistance
  | fileObjectionToJusticeDept
  | reviewObjectionWithin5Days
  | seekReconsiderationOrLitigation
  deriving DecidableEq, Repr

@[legal_model] def aidReviewRuleActionToShared :
    AidReviewRuleAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action
  | .reviewWithin7DaysAndDecide => [.examine, .decide]
  | .assignWithin3DaysOnGrant => [.assign]
  | .notifyDenialInWritingWithReasons => [.convey]
  | .notifySupplementationOnce => [.convey, .request]
  | .deemApplicationWithdrawn => [.decide]
  | .decideEarlyAssistance => [.decide, .assist]
  | .fileObjectionToJusticeDept => [.submit]
  | .reviewObjectionWithin5Days => [.examine, .decide]
  | .seekReconsiderationOrLitigation => [.request]

/-- 第 43 条第 1 款：七日内审查决定、三日内指派、不予时书面告知并说明理由。 -/
@[legal_model] def art43p1Scope : LegalModel (List AidReviewRuleAction) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 43) "1"
      "法律援助机构应当自收到法律援助申请之日起七日内进行审查，作出是否给予法律援助的决定。决定给予法律援助的，应当自作出决定之日起三日内指派法律援助人员为受援人提供法律援助；决定不给予法律援助的，应当书面告知申请人，并说明理由。")
    "法律援助机构七日内审查并决定是否给予法律援助，决定给予的三日内指派人员，决定不予的书面告知并说明理由。"
    "仅覆盖第 43 条第 1 款审查与指派时限及不予决定告知程序。"
    [.reviewWithin7DaysAndDecide, .assignWithin3DaysOnGrant, .notifyDenialInWritingWithReasons]

@[legal_model] def art43p1Mapping : LegalModel.EnumerationMapping art43p1Scope :=
  art43p1Scope.mapAtoms [
    ("法律援助机构应当自收到法律援助申请之日起七日内进行审查，作出是否给予法律援助的决定", .reviewWithin7DaysAndDecide),
    ("决定给予法律援助的，应当自作出决定之日起三日内指派法律援助人员为受援人提供法律援助", .assignWithin3DaysOnGrant),
    ("决定不给予法律援助的，应当书面告知申请人，并说明理由", .notifyDenialInWritingWithReasons)
  ]

theorem art43p1Mapping_decode_pinned :
    art43p1Mapping.decode "法律援助机构应当自收到法律援助申请之日起七日内进行审查，作出是否给予法律援助的决定" = some [.reviewWithin7DaysAndDecide] ∧
    art43p1Mapping.decode "决定给予法律援助的，应当自作出决定之日起三日内指派法律援助人员为受援人提供法律援助" = some [.assignWithin3DaysOnGrant] ∧
    art43p1Mapping.decode "决定不给予法律援助的，应当书面告知申请人，并说明理由" = some [.notifyDenialInWritingWithReasons] := by
  simp [art43p1Mapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art43p1Projection :
    LegalModel.EnumerationProjection art43p1Scope :=
  art43p1Mapping.statement .procedure "法律援助机构"
    (decode := fun text => do
      let [s1, s2, s3] := text.splitOn "；" | none
      let a ← art43p1Mapping.decode ("法律援助机构应当" ++ s1)
      let [s2a, s2b] := s2.splitOn "，" | none
      let b ← art43p1Mapping.decode (s2a ++ "，应当" ++ s2b)
      let [s3a, s3b] := s3.splitOn "，" | none
      let [s3b1, s3b2] := s3b.splitOn "并" | none
      let c ← art43p1Mapping.decode (s3a ++ "，应当" ++ s3b1 ++ "，并" ++ s3b2)
      return a ++ b ++ c)
    (proceduralTiming := some "七日内审查；三日内指派")
    (variants := [(fun t => t.replace "七日内" "三十日内", none)])
    (wrongActors := ["司法行政部门"])

/-- 第 43 条第 2 款：材料不齐全一次性告知补正或说明，未按要求办理视为撤回申请。 -/
@[legal_model] def art43p2Scope : LegalModel (List AidReviewRuleAction) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 43) "2"
      "申请人提交的申请材料不齐全的，法律援助机构应当一次性告知申请人需要补充的材料或者要求申请人作出说明。申请人未按要求补充材料或者作出说明的，视为撤回申请。")
    "申请材料不齐全时机构一次性告知补充材料或作出说明，申请人未按要求办理的视为撤回申请。"
    "仅覆盖第 43 条第 2 款一次性补正告知与视为撤回规则。"
    [.notifySupplementationOnce, .deemApplicationWithdrawn]

@[legal_model] def art43p2Mapping : LegalModel.EnumerationMapping art43p2Scope :=
  art43p2Scope.mapAtoms [
    ("申请人提交的申请材料不齐全的，法律援助机构应当一次性告知申请人需要补充的材料或者要求申请人作出说明", .notifySupplementationOnce),
    ("申请人未按要求补充材料或者作出说明的，视为撤回申请", .deemApplicationWithdrawn)
  ]

theorem art43p2Mapping_decode_pinned :
    art43p2Mapping.decode "申请人提交的申请材料不齐全的，法律援助机构应当一次性告知申请人需要补充的材料或者要求申请人作出说明" = some [.notifySupplementationOnce] ∧
    art43p2Mapping.decode "申请人未按要求补充材料或者作出说明的，视为撤回申请" = some [.deemApplicationWithdrawn] := by
  simp [art43p2Mapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art43p2Projection :
    LegalModel.EnumerationProjection art43p2Scope :=
  art43p2Mapping.statement .procedure "法律援助机构"
    (decode := art43p2Mapping.decodeHeadTail "；" "申请人提交的申请材料不齐全的，法律援助机构应当")
    (prerequisites := ["申请人提交的申请材料不齐全"])
    (variants := [(fun t => t.replace "视为撤回申请" "直接批准申请", none)])
    (wrongActors := ["申请人"])

/-- 第 44 条第 1 款明列的三项先行提供法律援助紧急事由及第（一）项列举的三种程序类型。 -/
@[legal_model, legal_non_action] inductive EarlyAssistanceGround where
  | imminentDeadline
  | immediatePreservationOrAdvanceExecution
  | otherStatutory
  deriving DecidableEq, Repr

@[legal_model] def art44p1EarlyGrounds : LegalModel (List EarlyAssistanceGround) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 44) "1"
      "法律援助机构收到法律援助申请后，发现有下列情形之一的，可以决定先行提供法律援助：\n（一）距法定时效或者期限届满不足七日，需要及时提起诉讼或者申请仲裁、行政复议；\n（二）需要立即申请财产保全、证据保全或者先予执行；\n（三）法律、法规、规章规定的其他情形。")
    "列明法律援助机构可以决定先行提供法律援助的三类法定紧急情形。"
    "与 `mayAssistEarly` 共同刻画第 44 条第 1 款，第 2 款补办义务由 `Eligibility` 模块独立核验。"
    [.imminentDeadline, .immediatePreservationOrAdvanceExecution, .otherStatutory]

@[legal_model] def art44p1EarlyGroundsMapping :
    LegalModel.EnumerationMapping art44p1EarlyGrounds :=
  art44p1EarlyGrounds.mapAtoms [
    ("距法定时效或者期限届满不足七日，需要及时提起诉讼或者申请仲裁、行政复议", .imminentDeadline),
    ("需要立即申请财产保全、证据保全或者先予执行", .immediatePreservationOrAdvanceExecution),
    ("法律、法规、规章规定的其他情形", .otherStatutory)
  ]

@[legal_model] def art44p1FilingScope : LegalModel (List Filing) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 44) "1.1"
      "（一）距法定时效或者期限届满不足七日，需要及时提起诉讼或者申请仲裁、行政复议；")
    "第 44 条第 1 款第（一）项列明诉讼、仲裁与行政复议三类需要及时提起的法定程序。"
    "仅列明第（一）项程序类别。"
    [.litigation, .arbitration, .reconsideration]

@[legal_model] def art44p1FilingMapping : LegalModel.EnumerationMapping art44p1FilingScope :=
  art44p1FilingScope.mapAtoms [
    ("诉讼", .litigation),
    ("仲裁", .arbitration),
    ("行政复议", .reconsideration)
  ]

/-- 第 44 条第 1 款统领句：法律援助机构收到申请后发现列明情形可以决定先行提供法律援助。 -/
@[legal_model] def art44p1IntroScope : LegalModel (List AidReviewRuleAction) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 44) "1"
      "法律援助机构收到法律援助申请后，发现有下列情形之一的，可以决定先行提供法律援助：")
    "法律援助机构收到申请后发现存在第 44 条第 1 款三类情形之一时，可以决定先行提供法律援助。"
    "仅覆盖第 44 条第 1 款许可规则，不替代第 2 款受援人事后补办手续与材料义务。"
    [.decideEarlyAssistance]

@[legal_model] def art44p1IntroMapping : LegalModel.EnumerationMapping art44p1IntroScope :=
  art44p1IntroScope.mapSingleExplicit
    "法律援助机构收到法律援助申请后，发现有下列情形之一的，可以决定先行提供法律援助"
    [.decideEarlyAssistance]

@[norm_projection] def art44p1IntroProjection :
    LegalModel.EnumerationProjection art44p1IntroScope :=
  art44p1IntroMapping.statement .permission "法律援助机构"
    (decode := art44p1IntroMapping.decodeWrapped
      "法律援助机构收到法律援助申请后，发现有下列情形之一的，可以" "")
    (prerequisites := ["发现有下列情形之一：距法定时效或者期限届满不足七日，需要及时提起诉讼或者申请仲裁、行政复议；需要立即申请财产保全、证据保全或者先予执行；法律、法规、规章规定的其他情形"])
    (variants := [(fun t => t.replace "先行提供" "拒绝提供", none)])
    (wrongActors := ["受援人"])

/-- 第 49 条第 1 款：申请人、受援人对不予或终止决定有异议的可向司法行政部门提出。 -/
@[legal_model] def art49p1Scope : LegalModel (List AidReviewRuleAction) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 49) "1"
      "申请人、受援人对法律援助机构不予法律援助、终止法律援助的决定有异议的，可以向设立该法律援助机构的司法行政部门提出。")
    "申请人、受援人对不予或终止法律援助决定有异议的，有权向设立该机构的司法行政部门提出异议。"
    "仅覆盖第 49 条第 1 款异议提出权，十五日异议期限结合司法部令第 148 号程序规定核验。"
    [.fileObjectionToJusticeDept]

@[legal_model] def art49p1Mapping : LegalModel.EnumerationMapping art49p1Scope :=
  art49p1Scope.mapSingleExplicit
    "申请人、受援人对法律援助机构不予法律援助、终止法律援助的决定有异议的，可以向设立该法律援助机构的司法行政部门提出"
    [.fileObjectionToJusticeDept]

@[norm_projection] def art49p1Projection :
    LegalModel.EnumerationProjection art49p1Scope :=
  art49p1Mapping.statement .right "申请人、受援人"
    (decode := art49p1Mapping.decodeWrapped "申请人、受援人" "")
    (prerequisites := ["对法律援助机构不予法律援助、终止法律援助的决定有异议"])
    (variants := [(fun t => t.replace "司法行政部门" "人民法院", none)])
    (wrongActors := ["法律援助机构"])

/-- 第 49 条第 2 款：司法行政部门自收到异议之日起五日内审查并作出维持或责令改正决定。 -/
@[legal_model] def art49p2Scope : LegalModel (List AidReviewRuleAction) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 49) "2"
      "司法行政部门应当自收到异议之日起五日内进行审查，作出维持法律援助机构决定或者责令法律援助机构改正的决定。")
    "司法行政部门自收到异议之日起五日内审查，并作出维持原决定或者责令改正决定。"
    "仅覆盖第 49 条第 2 款五日审查与决定义务。"
    [.reviewObjectionWithin5Days]

@[legal_model] def art49p2Mapping : LegalModel.EnumerationMapping art49p2Scope :=
  art49p2Scope.mapSingleExplicit
    "司法行政部门应当自收到异议之日起五日内进行审查，作出维持法律援助机构决定或者责令法律援助机构改正的决定"
    [.reviewObjectionWithin5Days]

@[norm_projection] def art49p2Projection :
    LegalModel.EnumerationProjection art49p2Scope :=
  art49p2Mapping.statement .duty "司法行政部门"
    (decode := art49p2Mapping.decodeWrapped "司法行政部门应当" "")
    (prerequisites := ["收到异议"])
    (proceduralTiming := some "自收到异议之日起五日内")
    (quantityConstraint := some "五日")
    (variants := [(fun t => t.replace "五日内" "三十日内", none)])
    (wrongActors := ["法律援助机构"])

/-- 第 49 条第 3 款：对维持决定不服的，可以依法申请行政复议或者提起行政诉讼。 -/
@[legal_model] def art49p3ChannelsScope : LegalModel (List Channel) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_027", "2021-08-20"⟩ (.ordinary 49) "3"
      "申请人、受援人对司法行政部门维持法律援助机构决定不服的，可以依法申请行政复议或者提起行政诉讼。")
    "申请人、受援人对司法行政部门维持决定不服的，可依法选择申请行政复议或提起行政诉讼两条救济途径。"
    "仅覆盖第 49 条第 3 款两类救济途径，具体复议或起诉期限另核行政复议法与行政诉讼法。"
    [.administrativeReconsideration, .administrativeLitigation]

@[legal_model] def art49p3ChannelsMapping :
    LegalModel.EnumerationMapping art49p3ChannelsScope :=
  art49p3ChannelsScope.mapAtoms [
    ("申请人、受援人对司法行政部门维持法律援助机构决定不服的，可以依法申请行政复议", .administrativeReconsideration),
    ("或者提起行政诉讼", .administrativeLitigation)
  ]

theorem art49p3ChannelsMapping_decode_pinned :
    art49p3ChannelsMapping.decode "申请人、受援人对司法行政部门维持法律援助机构决定不服的，可以依法申请行政复议" = some [.administrativeReconsideration] ∧
    art49p3ChannelsMapping.decode "或者提起行政诉讼" = some [.administrativeLitigation] := by
  simp [art49p3ChannelsMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art49p3ChannelsProjection :
    LegalModel.EnumerationProjection art49p3ChannelsScope :=
  art49p3ChannelsMapping.statement .right "申请人、受援人"
    (decode := art49p3ChannelsMapping.decodeParts "或者" ["申请人、受援人", "或者"])
    (prerequisites := ["对司法行政部门维持法律援助机构决定不服"])
    (variants := [(fun t => t.replace "提起行政诉讼" "提起刑事自诉", none)])
    (wrongActors := ["法律援助机构"])

@[legal_model] def art49p3ActionScope : LegalModel (List AidReviewRuleAction) :=
  art49p3ChannelsScope.withExpected [.seekReconsiderationOrLitigation]
    (conclusion := "对维持决定不服时依法申请行政复议或者提起行政诉讼。")

@[legal_model] def art49p3ActionMapping :
    LegalModel.EnumerationMapping art49p3ActionScope :=
  art49p3ActionScope.mapSingleExplicit
    "申请人、受援人对司法行政部门维持法律援助机构决定不服的，可以依法申请行政复议或者提起行政诉讼"
    [.seekReconsiderationOrLitigation]

@[legal_model] def aidReviewRuleActionAdapter :
    LegalModel (AidReviewRuleAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  art43p1Scope.withRelatedSources
    [(art43p2Scope.reading.source, "第 43 条第 2 款一次性补正告知与视为撤回。"),
     (art44p1IntroScope.reading.source, "第 44 条第 1 款决定先行提供法律援助。"),
     (art49p1Scope.reading.source, "第 49 条第 1 款向司法行政部门提出异议。"),
     (art49p2Scope.reading.source, "第 49 条第 2 款五日内审查作出维持或责令改正决定。"),
     (art49p3ActionScope.reading.source, "第 49 条第 3 款依法申请行政复议或提起行政诉讼。")]
    aidReviewRuleActionToShared
    (conclusion := "将第 43、44 条第 1 款及第 49 条涉及的审查、指派、补正告知、先行援助、异议复核与行政救济动作映射至共享抽象行为词汇。")
    (scopeNote := "仅作抽象动作成分对齐，不扩大具体机构或司法行政部门权限。")

/-- 将本模块全部可执行时限、紧急先行援助、申请处置与异议救济函数绑定至《法律援助法》第 43、44、49 条。 -/
@[legal_model] def aidReviewRulesModel :
    LegalModel ((Stage → Nat) × (Stage → Day → Bool) ×
      (Calendar → Stage → Nat → Nat → Nat) × (Calendar → Stage → Nat → Nat → Bool) ×
      (Calendar → Stage → Nat → Nat → Option Nat) ×
      (Calendar → Stage → Nat → Nat → Nat → Timing) ×
      (Urgency → Bool) × (Urgency → Option Bool) × (Urgency → Bool → Option Bool × Bool) ×
      (Application → ReviewAction) × (Calendar → Nat → Event → Option Nat) ×
      (Option Bool → ObjectionResult) × (ObjectionResult → Bool → List Channel)) :=
  art43p1Scope.withRelatedSources
    [(art43p2Scope.reading.source, "第 43 条第 2 款补正告知与视为撤回申请。"),
     (art44p1EarlyGrounds.reading.source, "第 44 条第 1 款先行提供法律援助的紧急情形。"),
     (art49p1Scope.reading.source, "第 49 条第 1 款异议提出。"),
     (art49p2Scope.reading.source, "第 49 条第 2 款五日内审查复核。"),
     (art49p3ChannelsScope.reading.source, "第 49 条第 3 款行政复议与行政诉讼救济入口。")]
    (quota, credited, elapsed, eligible, deadline, compareDay, independent, mayAssistEarly,
     earlyPlan, nextAction, dueFor, reconsiderObjection, channels)
    (conclusion := "将第 43、44、49 条（及司法部令第 148 号程序规定）的审查、指派、异议、复核期限及紧急先行援助、补正与救济入口计算函数直接绑定至法源。")
    (scopeNote := "适用于 2023-09-01 起的普通依申请法律援助案件，不含刑事通知辩护。")

@[legal_auxiliary "审查与复核日历时限的固定测试样例日历，不构成独立法律判断"]
private def sample : Calendar := fun d =>
  { supplementation := d == 2 || d == 3
    cooperation := d == 3 || d == 4
    holiday := d == 10 || d == 11 }

example : dueFor sample 11 (.applicationReceived 0) = none ∧
    dueFor sample 12 (.applicationReceived 0) = some 12 ∧
    dueFor sample 12 (.grantMade 7) = some 12 := by decide

example : compareDay sample .response 12 6 11 = .reversed ∧
    compareDay sample .response 12 6 17 = .within ∧
    compareDay sample .response 12 6 18 = .late := by decide

example : nextAction .requiredResponseFailed = .deemedWithdrawn ∧
    nextAction (.ready none) = .assess ∧
    channels (reconsiderObjection (some true)) true = [] := by decide

end CnLaw.Semantics.AidReview
