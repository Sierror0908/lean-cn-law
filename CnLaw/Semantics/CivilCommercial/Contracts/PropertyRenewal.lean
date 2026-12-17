import Std
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 物业服务合同的续聘、拒续通知与不定期继续（民法典第947–948条）

**法源与版别**：《中华人民共和国民法典》，全国库版别键 2020-05-28（通过日），
2021-01-01 施行，第947、948条各两款；引文为原文逐字，不作改写。
https://www.court.gov.cn/zixun/xiangqing/233181.html

**已建模条款**：
- 第947条第1款：届满前依法共同决定续聘时的续订要求；
- 第947条第2款：物业服务人届满前拒续时的书面通知义务、法定九十日与另约期间；
- 第948条第1款：届满后无续聘或另聘决定、继续服务时形成不定期合同；
- 第948条第2款：不定期合同的随时解除权与提前六十日书面通知。

**阅读导航**：
1. 共用口径：三值证据、相对届满的时间状态、提前日数比较；
2. S1 第947条：续聘 → 拒续通知 → 本条法源绑定 → 性质定理 → 回归与待复核解释分歧；
3. S2 第948条：届满前后映射 → 不定期继续 → 解除权与通知 → 绑定 → 性质定理 → 回归；
4. 第947、948条的跨条分离。

**计量口径**：条件为三值证据（成立 / 不成立 / 未查明），未查明不等于不成立；
提前日数为按适用期间计算规则在外部算出的带符号整数日，负数表示时间顺序倒置；
相对届满的时间状态由外部独立认定。

**模型边界**：不认定表决效力、合同效力、解除救济、退出移交或物业费；
不以通知瑕疵推定续订、继续或解除的法律效果。
-/

namespace CnLaw.Semantics.PropertyRenewal

open CnLaw

/-! ## 共用口径：三值证据、届满时间状态与期间比较 -/

/-- 三值证据：已证成、已证否、证据不足。 -/
@[legal_auxiliary "通用三值证据状态，不是法定行为或法定列举"]
inductive Evidence where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

/-- 三值合取：明确不成立即阻断，缺证保留为未查明。 -/
@[legal_auxiliary "通用三值合取，不确定具体法律条件"]
def both : Evidence → Evidence → Evidence
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

/-- 三值否定：未查明的否定仍为未查明。 -/
@[legal_auxiliary "通用三值否定，不确定具体法律条件"]
def negE : Evidence → Evidence
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

/-- 事件相对于约定届满时点的精确关系，须独立认定：届满前、恰逢届满、届满后或不明。 -/
@[legal_model, legal_non_action]
inductive Phase where
  | before
  | atExpiry
  | after
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "届满时点的边界对照，不是法条明列的时间条件"] Phase.atExpiry
attribute [legal_auxiliary "时间证据不足，不是法定时间条件"] Phase.unknown

/-- “届满前”条件：恰逢届满不属于届满前。 -/
@[legal_model]
def beforeE : Phase → Evidence
  | .before => .yes
  | .unknown => .unknown
  | _ => .no

/-- “届满后”条件：恰逢届满不属于届满后。 -/
@[legal_model]
def afterE : Phase → Evidence
  | .after => .yes
  | .unknown => .unknown
  | _ => .no

/-- 另约通知期间终点的替代读法：允许恰逢届满。仅供端点候选解释使用。 -/
@[legal_model]
def beforeOrAtE : Phase → Evidence
  | .before => .yes
  | .atExpiry => .yes
  | .after => .no
  | .unknown => .unknown

/-- 提前日数比较：实际提前日数不少于所需日数即满足（含本数）。
日数按适用的期间计算规则在外部算出，负数表示时间顺序倒置；任一缺失即为未查明。 -/
@[legal_auxiliary "通用整数期间比较，不选择任何法定期间"]
def leadCheck (lead required : Option Int) : Evidence :=
  match lead, required with
  | some l, some r =>
      if r ≤ l then .yes else .no
  | _, _ => .unknown

/-- 与 `leadCheck` 成立分支对应的命题形式，供定理陈述使用。 -/
@[legal_auxiliary "通用整数比较命题，不选择任何法定期间"]
def Enough (lead required : Option Int) : Prop :=
  match lead, required with
  | some l, some r => r ≤ l
  | _, _ => False

@[legal_auxiliary "三值合取的纯逻辑引理"]
private theorem both_yes (a b : Evidence) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的纯逻辑引理"]
private theorem neg_yes (a : Evidence) :
    negE a = .yes ↔ a = .no := by
  cases a <;> decide

private theorem before_yes (p : Phase) :
    beforeE p = .yes ↔ p = .before := by
  cases p <;> decide

private theorem after_yes (p : Phase) :
    afterE p = .yes ↔ p = .after := by
  cases p <;> decide

@[legal_auxiliary "整数比较的通用逻辑引理"]
private theorem lead_yes (l r : Option Int) :
    leadCheck l r = .yes ↔ Enough l r := by
  cases l with
  | none => simp [leadCheck, Enough]
  | some d =>
    cases r with
    | none => simp [leadCheck, Enough]
    | some n =>
      by_cases h : n ≤ d
      · simp [leadCheck, Enough, h]
      · simp [leadCheck, Enough, h]

/-- 含本数的最低期间比较：差一日不满足，恰好与多一日满足；适用于任意整数阈值。 -/
@[legal_auxiliary "任意整数阈值的算术边界，不选择法定期限"]
theorem notice_period_boundary (n : Int) :
    leadCheck (some (n - 1)) (some n) = .no ∧
    leadCheck (some n) (some n) = .yes ∧
    leadCheck (some (n + 1)) (some n) = .yes := by
  have h₁ : ¬ n ≤ n - 1 := by omega
  have h₂ : n ≤ n + 1 := by omega
  simp [leadCheck, h₁, h₂]

/-- 缺少日期证据时，即使期间已知也不能证成期间满足。 -/
@[legal_auxiliary "通用期间输入缺证的计算性质，不选择法定期限"]
theorem notice_missing_date (n : Int) :
    leadCheck none (some n) = .unknown := by
  rfl

/-! ## S1 — 第947条 -/

/-! ### 第1款：届满前依法共同决定续聘与续订 -/

/-- 民法典第947条第1款（全国库版别键 2020-05-28，2021-01-01 施行）。 -/
@[legal_source] def sourceArt947p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 947, "1"⟩
  quotation := "物业服务期限届满前，业主依法共同决定续聘的，应当与原物业服务人在合同期限届满前续订物业服务合同。"

/-- 续聘案件事实：依法共同决定续聘及其时间状态、与原物业服务人实际续订及其时间状态。 -/
@[legal_model]
structure RenewalCase where
  lawfulJointRenewal : Evidence
  decisionPhase : Phase
  renewedWithOriginal : Evidence
  renewalPhase : Phase
  deriving Repr

/-- 第1款：届满前依法共同决定续聘，即产生续订要求。 -/
@[legal_model]
def renewalDuty (c : RenewalCase) : Evidence :=
  both c.lawfulJointRenewal (beforeE c.decisionPhase)

/-- 第1款要求成立，且已在届满前与原物业服务人实际续订。这不是合同效力判断。 -/
@[legal_model]
def renewalCompleted (c : RenewalCase) : Evidence :=
  both (renewalDuty c)
    (both c.renewedWithOriginal (beforeE c.renewalPhase))

/-! ### 第2款：届满前拒续与书面通知 -/

/-- 民法典第947条第2款：拒续通知义务、九十日默认期间与另约例外。 -/
@[legal_source] def sourceArt947p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 947, "2"⟩
  quotation := "物业服务期限届满前，物业服务人不同意续聘的，应当在合同期限届满前九十日书面通知业主或者业主委员会，但是合同对通知期限另有约定的除外。"

/-- 通知期间的两类依据：法定默认与合同另约。是类别，不是对可约定日数的法定列举。 -/
@[legal_model, legal_non_action] inductive NoticePeriodBasis where
  | statutory | agreed
  deriving DecidableEq, Repr

@[legal_model] def refusalPeriodBinding : LegalModel (List NoticePeriodBasis) where
  reading := {
    source := sourceArt947p2
    methods := [.literal]
    conclusion := "九十日为默认期间；依法适用的另约期间替代默认期间。"
    scopeNote := "只映射法定默认与另约例外两类，不把任何具体另约日数解释成原文明列。"
    externalFacts := ["是否适用另约以及具体约定日数。"] }
  expected := [.statutory, .agreed]

@[legal_model] def refusalPeriodMapping : LegalModel.EnumerationMapping refusalPeriodBinding where
  entries := [("九十日", [.statutory]), ("合同对通知期限另有约定", [.agreed])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 本案适用的通知期间。另约期间以已独立认定其依法适用为前提；
缺少合同证据不等于已证明没有另约。 -/
@[legal_model, legal_non_action]
inductive NoticePeriod where
  | statutory
  | agreed (days : Nat)
  | unknown
  deriving DecidableEq, Repr

-- 只有缺证构造子不是法定类别。两个实质构造子由下方代表输入投影覆盖，
-- 其载荷不是法定日数。
attribute [legal_auxiliary "适用期间尚未核定的证据状态，不是法定明列词"] NoticePeriod.unknown

/-- 法定类别与外部认定的载荷分开；缺证没有法定类别。 -/
@[legal_model] def NoticePeriod.basis : NoticePeriod → Option NoticePeriodBasis
  | .statutory => some .statutory
  | .agreed _ => some .agreed
  | .unknown => none

/-- 绑定法源的代表输入投影，不是通知期间的解码器。另约30日沿用既有回归见证
`thirtyDayNotice`，第947条并未规定该载荷；第二分量由 `refusalDays` 所用的同一类别投影计算。 -/
@[legal_model] def refusalPeriodInputBinding :
    LegalModel (List (NoticePeriod × Option NoticePeriodBasis)) where
  reading := {
    source := sourceArt947p2
    methods := [.literal]
    conclusion := "九十日对应法定默认期间；合同对通知期限另有约定对应适用另约期间这一类别。"
    scopeNote := "原构造器代表输入与其类别投影成对展示；agreed 30 取自原回归，仅为见证，不是法定、推定或默认日数。法定词项的类别解码仍使用 refusalPeriodMapping。"
    externalFacts := ["另约是否依法适用及实际约定日数须独立认定，不从代表输入或词项解码取得。"] }
  expected := [(.statutory, NoticePeriod.basis .statutory),
    (.agreed 30, NoticePeriod.basis (.agreed 30))]

@[legal_model] def refusalPeriodInputMapping :
    LegalModel.EnumerationMapping refusalPeriodInputBinding where
  entries := [("九十日", [(.statutory, some .statutory)]),
    ("合同对通知期限另有约定", [(.agreed 30, some .agreed)])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 适用的最低通知日数：法定为90日，另约取实际约定日数，缺证为 `none`。 -/
@[legal_model]
def refusalDays (p : NoticePeriod) : Option Int :=
  match p.basis with
  | some .statutory => some 90
  | some .agreed =>
    match p with
    | .agreed days => some (Int.ofNat days)
    | _ => none
  | none => none

@[legal_model] def refusalDaysBinding : LegalModel (NoticePeriod → Option Int) :=
  ⟨refusalPeriodBinding.reading, refusalDays⟩

/-- 代表输入恰好投影到法定两类；任意另约载荷与样例同属一类，
但绑定计算始终返回实际输入的日数。 -/
theorem art947_period_input_projection (days : Nat) :
    refusalPeriodInputBinding.expected =
      [(.statutory, some .statutory),
        (.agreed 30, NoticePeriod.basis (.agreed days))] ∧
    refusalPeriodInputBinding.expected.map Prod.snd =
      refusalPeriodBinding.expected.map some ∧
    NoticePeriod.basis (.agreed days) = some .agreed ∧
    refusalDaysBinding.expected (.agreed days) = some (Int.ofNat days) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 在内核中锁定代表输入对与原文词项。该映射的通用解码只返回代表输入，
不用于取得案件输入或适用期间。 -/
example : refusalPeriodInputMapping.entries =
    [("九十日", [(.statutory, some .statutory)]),
      ("合同对通知期限另有约定", [(.agreed 30, some .agreed)])] := rfl

example : NoticePeriod.basis .statutory = some .statutory := rfl
example (days : Nat) : NoticePeriod.basis (.agreed days) = some .agreed := rfl
example : NoticePeriod.basis .unknown = none := rfl

example : refusalDays .statutory = some 90 := rfl
example (days : Nat) : refusalDays (.agreed days) = some (Int.ofNat days) := rfl
example : refusalDays .unknown = none := rfl

/-- 原构造子与模式匹配仍可使用；绑定法源的计算在每个输入上与原写法一致。 -/
example (p : NoticePeriod) : refusalDays p =
    (match p with
    | .statutory => some 90
    | .agreed days => some (Int.ofNat days)
    | .unknown => none) := by
  cases p <;> rfl

/-- 用原归纳类型的消去子本身做兼容性见证。 -/
example (p : NoticePeriod) :
    NoticePeriod.rec (motive := fun _ => Option Int)
      (some 90) (fun days => some (Int.ofNat days)) none p = refusalDays p := by
  cases p <;> rfl

/-- 书面拒续通知的两类明列对象，不是两种行为。 -/
@[legal_model, legal_non_action] inductive RefusalRecipient where
  | owners | committee
  deriving DecidableEq, Repr

@[legal_model] def refusalRecipientBinding : LegalModel (List RefusalRecipient) where
  reading := {
    source := sourceArt947p2
    methods := [.literal]
    conclusion := "书面拒续通知的明列对象为业主或者业主委员会。"
    scopeNote := "不将或者解释为必须同时通知；实际对象身份及通知事实需外部认定。"
    externalFacts := ["通知是否到达相应业主或业主委员会。"] }
  expected := [.owners, .committee]

@[legal_model] def refusalRecipientMapping : LegalModel.EnumerationMapping refusalRecipientBinding where
  entries := [("业主", [.owners]), ("业主委员会", [.committee])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 对原“通知对象”合并证据的可选类型化细化：任一明列对象成立即可；未查明不是否定事实。 -/
@[legal_model] def refusalRecipientEvidence (e : RefusalRecipient → Evidence) : Evidence :=
  negE (refusalRecipientBinding.expected.foldr (fun r rest => both (negE (e r)) rest) .yes)

/-- 拒续案件事实：拒续及其时间状态、书面形式、通知对象、通知时间状态、
实际提前日数（外部算出的整数日）与适用期间。 -/
@[legal_model]
structure RefusalCase where
  providerRefuses : Evidence
  refusalPhase : Phase
  writtenNotice : Evidence
  ownersOrCommittee : Evidence
  noticePhase : Phase
  noticeLeadDays : Option Int
  period : NoticePeriod
  deriving Repr

/-- 第2款：届满前拒续即触发通知义务。 -/
@[legal_model]
def refusalDuty (c : RefusalCase) : Evidence :=
  both c.providerRefuses (beforeE c.refusalPhase)

/-- 通知核心条件：书面形式、对象适格、提前日数达到适用期间。 -/
@[legal_model]
def refusalNoticeCore (c : RefusalCase) : Evidence :=
  both c.writtenNotice
    (both c.ownersOrCommittee
      (leadCheck c.noticeLeadDays (refusalDays c.period)))

/-- 通知核心使用实际约定日数，从不使用30日代表输入；对每个案件、每个日数都成立。 -/
theorem art947_agreed_notice_actual_days (c : RefusalCase) (days : Nat) :
    refusalNoticeCore { c with period := .agreed days } =
      both c.writtenNotice
        (both c.ownersOrCommittee
          (leadCheck c.noticeLeadDays (some (Int.ofNat days)))) := rfl

/-- 严格读法：通知本身也必须在届满前作出。 -/
@[legal_model]
def refusalNotice (c : RefusalCase) : Evidence :=
  both (refusalDuty c)
    (both (beforeE c.noticePhase) (refusalNoticeCore c))

/-- 端点候选读法：仅当独立认定适用的另约期间为零日、且实际提前也为零日时，
允许恰逢届满的通知；时间状态与提前日数须指向同一事件，冲突证据须先复核。
这是候选解释，不认定零日通知约定必然有效。 -/
@[legal_model]
def refusalNoticeAlternative (c : RefusalCase) : Evidence :=
  if c.period = .agreed 0 ∧ c.noticeLeadDays = some 0 then
    both (refusalDuty c)
      (both (beforeOrAtE c.noticePhase) (refusalNoticeCore c))
  else
    refusalNotice c

/-- 用另行认定的类型化对象证据计算既有严格判断，不改变既有案件接口。 -/
@[legal_model] def refusalNoticeForRecipients (c : RefusalCase)
    (e : RefusalRecipient → Evidence) : Evidence :=
  refusalNotice { c with ownersOrCommittee := refusalRecipientEvidence e }

/-- 零日端点情形之外，两种读法完全一致。 -/
theorem art947_strict_outside_zero (c : RefusalCase)
    (h : ¬ (c.period = .agreed 0 ∧ c.noticeLeadDays = some 0)) :
    refusalNoticeAlternative c = refusalNotice c := by
  simp [refusalNoticeAlternative, h]

/-! ### 第947条的法源绑定
解释记录描述既有判断，不表示采纳任何候选解释。 -/

@[legal_model] def renewalBinding : LegalModel ((RenewalCase → Evidence) × (RenewalCase → Evidence)) where
  reading := {
    source := sourceArt947p1
    methods := [.literal]
    conclusion := "届满前依法共同决定续聘触发续订要求；届满前与原物业实际续订单独核验。"
    scopeNote := "不判断强制缔约、表决效力或合同效力；拒续义务另行判断。"
    supporting := [⟨sourceArt947p2, .relatedProvision, "同条第二款的拒续通知义务与续订要求分别核验。"⟩]
    externalFacts := ["依法共同决定、原物业身份、续订事实与相应时间。"] }
  expected := (renewalDuty, renewalCompleted)

@[legal_model] def refusalBinding : LegalModel
    ((RefusalCase → Evidence) × (RefusalCase → Evidence) × (RefusalCase → Evidence) ×
      (RefusalCase → (RefusalRecipient → Evidence) → Evidence)) where
  reading := {
    source := sourceArt947p2
    methods := [.literal]
    conclusion := "届满前拒续触发书面通知义务；严格读法要求届满前、对象适格及达到适用期间。"
    scopeNote := "严格读法为待复核解释，不以通知不满足推定合同续订或解除效果。"
    assumptions := ["期间按外部认定的整数日比较，时点与日数指向同一通知。"]
    externalFacts := ["拒续时点、书面形式、对象、送达时点及适用的约定期间。"] }
  expected := (refusalDuty, refusalNoticeCore, refusalNotice, refusalNoticeForRecipients)

/-! ### 第947条性质定理 -/

/-- 第947条全部主要判断的全称刻画；续聘与拒续两条线有意相互独立。 -/
theorem art947_s1 (r : RenewalCase) (f : RefusalCase) :
    (renewalDuty r = .yes ↔
      r.lawfulJointRenewal = .yes ∧
      r.decisionPhase = .before) ∧
    (renewalCompleted r = .yes ↔
      (r.lawfulJointRenewal = .yes ∧
        r.decisionPhase = .before) ∧
      (r.renewedWithOriginal = .yes ∧
        r.renewalPhase = .before)) ∧
    (refusalDuty f = .yes ↔
      f.providerRefuses = .yes ∧
      f.refusalPhase = .before) ∧
    (refusalNotice f = .yes ↔
      (f.providerRefuses = .yes ∧
        f.refusalPhase = .before) ∧
      (f.noticePhase = .before ∧
        (f.writtenNotice = .yes ∧
          (f.ownersOrCommittee = .yes ∧
            Enough f.noticeLeadDays
              (refusalDays f.period))))) := by
  simp [renewalDuty, renewalCompleted,
    refusalDuty, refusalNotice, refusalNoticeCore,
    both_yes, before_yes, lead_yes]

/-- 已认定适用的另约期间替代九十日默认期间。 -/
theorem art947_agreed_period (days : Nat) (lead : Int) :
    leadCheck (some lead) (refusalDays (.agreed days)) = .yes ↔
      Int.ofNat days ≤ lead := by
  rw [lead_yes]
  rfl

/-- 期间证据缺失时不能证成期间满足。 -/
theorem art947_unknown_period (lead : Option Int) :
    leadCheck lead (refusalDays .unknown) = .unknown := by
  cases lead <;> rfl

/-! ### 第947条回归 -/

@[legal_auxiliary "合成续聘回归事实，不是法律规则"]
def renewalBase : RenewalCase :=
  { lawfulJointRenewal := .yes
    decisionPhase := .before
    renewedWithOriginal := .yes
    renewalPhase := .before }

@[legal_auxiliary "合成拒续回归事实，不是法律规则"]
def refusalBase : RefusalCase :=
  { providerRefuses := .yes
    refusalPhase := .before
    writtenNotice := .yes
    ownersOrCommittee := .yes
    noticePhase := .before
    noticeLeadDays := some 90
    period := .statutory }

/- 第1款：续聘决定、续订与时间。 -/

example : renewalDuty renewalBase = .yes := by decide

example : renewalCompleted renewalBase = .yes := by decide

example :
    renewalDuty
      { renewalBase with lawfulJointRenewal := .no } = .no := by
  decide

example :
    renewalDuty
      { renewalBase with lawfulJointRenewal := .unknown } =
      .unknown := by
  decide

example :
    renewalDuty
      { renewalBase with decisionPhase := .atExpiry } = .no := by
  decide

example :
    renewalCompleted
      { renewalBase with renewedWithOriginal := .no } = .no := by
  decide

example :
    renewalCompleted
      { renewalBase with renewalPhase := .atExpiry } = .no := by
  decide

example :
    renewalDuty
      { renewalBase with renewedWithOriginal := .no } = .yes := by
  decide

/- 第2款：法定九十日边界及各项独立的通知条件。 -/

example : refusalNotice refusalBase = .yes := by decide

example :
    refusalNotice
      { refusalBase with noticeLeadDays := some 89 } = .no := by
  decide

example :
    refusalNotice
      { refusalBase with noticeLeadDays := some 91 } = .yes := by
  decide

example :
    refusalNotice
      { refusalBase with writtenNotice := .no } = .no := by
  decide

example :
    refusalNotice
      { refusalBase with ownersOrCommittee := .no } = .no := by
  decide

example :
    refusalNotice
      { refusalBase with ownersOrCommittee := .unknown } =
      .unknown := by
  decide

example :
    refusalDuty
      { refusalBase with refusalPhase := .atExpiry } = .no := by
  decide

example :
    refusalNotice
      { refusalBase with noticeLeadDays := none } = .unknown := by
  decide

example :
    refusalNotice
      { refusalBase with period := .unknown } = .unknown := by
  decide

/- 第2款：只改变适用的约定期间。 -/

@[legal_auxiliary "合成30日通知事实，不是法定期间"]
def thirtyDayNotice : RefusalCase :=
  { refusalBase with noticeLeadDays := some 30 }

example : refusalNotice thirtyDayNotice = .no := by decide

example :
    refusalNotice
      { thirtyDayNotice with period := .agreed 30 } = .yes := by
  decide

example :
    refusalNotice
      { thirtyDayNotice with period := .agreed 31 } = .no := by
  decide

/-- 类别投影相同，不代表不同的约定期间在实际通知判断中可以互换。 -/
example :
    NoticePeriod.basis (.agreed 0) = NoticePeriod.basis (.agreed 30) ∧
    NoticePeriod.basis (.agreed 30) = NoticePeriod.basis (.agreed 31) ∧
    refusalDays (.agreed 0) = some 0 ∧
    refusalDays (.agreed 30) = some 30 ∧
    refusalDays (.agreed 31) = some 31 ∧
    refusalNotice { thirtyDayNotice with period := .agreed 0 } = .yes ∧
    refusalNotice { thirtyDayNotice with period := .agreed 30 } = .yes ∧
    refusalNotice { thirtyDayNotice with period := .agreed 31 } = .no ∧
    NoticePeriod.basis .unknown = none ∧
    refusalNotice { thirtyDayNotice with period := .unknown } = .unknown := by
  decide

example :
    refusalNotice
      { refusalBase with period := .agreed 120 } = .no := by
  decide

/-- 业主续聘决定与物业服务人拒续可以作为事实并存，两条法定线互不抹除。 -/
theorem art947_parallel_duties :
    renewalDuty renewalBase = .yes ∧
    refusalDuty refusalBase = .yes ∧
    refusalNotice refusalBase = .yes := by
  decide

/-! ### 第947条第2款待复核的端点解释分歧 -/

@[legal_auxiliary "合成解释分歧见证，不认定零日约定有效"]
def zeroDayEndpoint : RefusalCase :=
  { refusalBase with
    period := .agreed 0
    noticeLeadDays := some 0
    noticePhase := .atExpiry }

-- 下方定理说明会被统一缺陷账本抓取为候选摘要（候选 719e0f88ce5e），保持原文不译。
/--
第947条第二款待复核的解释分歧：物业服务人已于届满前表示不续聘，另约零日且该约定适用时，恰逢届满时点的书面通知是否及时？

Explicit divergence between strict-before-expiry and
agreed-period endpoint readings.

Applicability of the zero-day agreement remains external.
-/
theorem art947_endpoint_interpretation_difference :
    refusalNotice zeroDayEndpoint = .no ∧
    refusalNoticeAlternative zeroDayEndpoint = .yes := by
  decide

/-- 自相矛盾的原始记录不能证成恰逢届满的及时通知；这些检查不裁决哪项证据准确。 -/
theorem art947_inconsistent_endpoint :
    refusalNoticeAlternative
      { refusalBase with
        noticePhase := .atExpiry
        noticeLeadDays := some 90
        period := .statutory } = .no ∧
    refusalNoticeAlternative
      { refusalBase with
        noticePhase := .atExpiry
        noticeLeadDays := some 15
        period := .agreed 15 } = .no ∧
    refusalNoticeAlternative
      { zeroDayEndpoint with noticeLeadDays := some 1 } = .no := by
  decide

open CnLaw.Interpretation

/-- 比较域：已认定届满前拒续，且适用某一另约通知期间时才比较第2款两种读法。 -/
@[legal_model]
def agreedNoticeDomain (c : RefusalCase) : Prop :=
  refusalDuty c = .yes ∧ ∃ days, c.period = .agreed days

@[legal_model]
def strictNoticeCandidate : Candidate RefusalCase where
  id := "property-renewal-strict-notice"
  provisionId := "cn_03_001:947"
  methods := [.literal]
  basis := {
    kind := .counterfactualOrDraft
    sourceTitle := "Art. 947 para. 2: the agreement changes only the lead time"
    scopeNote := "Unverified reading for legal review."
  }
  status := .unverified
  applies := agreedNoticeDomain
  holds := fun c => refusalNotice c = .yes

@[legal_model]
def endpointNoticeCandidate : Candidate RefusalCase where
  id := "property-renewal-endpoint-notice"
  provisionId := "cn_03_001:947"
  methods := [.literal]
  basis := {
    kind := .counterfactualOrDraft
    sourceTitle := "Art. 947 para. 2: the agreed period may include expiry"
    scopeNote := "The validity of the clause must be assessed separately."
  }
  status := .unverified
  applies := agreedNoticeDomain
  holds := fun c => refusalNoticeAlternative c = .yes

/-- 绑定原有的未核验候选对象及其实际适用、成立谓词，不改变其状态。 -/
@[legal_model] def strictNoticeCandidateBinding : LegalModel (Candidate RefusalCase) where
  reading := {
    source := sourceArt947p2
    methods := [.literal]
    conclusion := "严格候选解释：另约只改变提前日数，通知仍须在届满前。"
    scopeNote := "限已确认届满前拒续且另约期间适用的共同域；未采纳。"
    externalFacts := ["另约适用性及同一通知的时点和提前日数。"] }
  expected := strictNoticeCandidate

@[legal_model] def endpointNoticeCandidateBinding : LegalModel
    (Candidate RefusalCase × (RefusalCase → Evidence)) where
  reading := {
    source := sourceArt947p2
    methods := [.literal]
    conclusion := "端点候选解释：仅适用另约零日且实际提前零日时可包含恰逢届满。"
    scopeNote := "限共同适用域；其他输入仍采用严格读法；未采纳，不认定零日约定有效。"
    assumptions := ["通知时点与提前日数须来自同一事件，冲突证据须先复核。"]
    externalFacts := ["另约零日依法适用及实际通知时间。"] }
  expected := (endpointNoticeCandidate, refusalNoticeAlternative)

/-- 只比较通知是否合规这一肯定结论，不比较另约期间、拒续或由此解除的效力。 -/
theorem art947_endpoint_disagreement :
    DisagreeOn agreedNoticeDomain strictNoticeCandidate.holds
      endpointNoticeCandidate.holds := by
  obtain ⟨strict, endpoint⟩ := art947_endpoint_interpretation_difference
  refine ⟨zeroDayEndpoint, ⟨rfl, 0, rfl⟩, Or.inr ⟨endpoint, ?_⟩⟩
  change ¬ refusalNotice zeroDayEndpoint = .yes
  rw [strict]
  decide

/-- 两种候选均未核验，不属于现行解释。 -/
theorem art947_candidates_not_current :
    strictNoticeCandidate.isCurrent = false ∧
    endpointNoticeCandidate.isCurrent = false :=
  ⟨rfl, rfl⟩

example :
    refusalNoticeAlternative
      { zeroDayEndpoint with noticePhase := .after } = .no := by
  decide

/-- 合成回归：通知在届满前，另约期间和外部给定的提前日数均为零。
只核对模型分支，不从时相推算日数，也不认定约定有效。 -/
theorem art947_before_zero_lead :
    refusalNoticeAlternative { zeroDayEndpoint with noticePhase := .before } = .yes := by
  decide

-- 显式构造应与上面的记录更新等价，且严格读法在该输入也肯定。
example :
    let c : RefusalCase := ⟨.yes, .before, .yes, .yes, .before, some 0, .agreed 0⟩
    c = { zeroDayEndpoint with noticePhase := .before } ∧
      refusalDuty c = .yes ∧ refusalNoticeCore c = .yes ∧ refusalNotice c = .yes := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 一致的零日约定下两种读法的边界对照：届满前提前一日、恰逢届满、届满后倒置一日。 -/
example :
    refusalNotice { zeroDayEndpoint with noticePhase := .before, noticeLeadDays := some 1 } = .yes ∧
    refusalNoticeAlternative { zeroDayEndpoint with noticePhase := .before, noticeLeadDays := some 1 } = .yes ∧
    refusalNotice zeroDayEndpoint = .no ∧
    refusalNoticeAlternative zeroDayEndpoint = .yes ∧
    refusalNotice { zeroDayEndpoint with noticePhase := .after, noticeLeadDays := some (-1) } = .no ∧
    refusalNoticeAlternative
      { zeroDayEndpoint with noticePhase := .after, noticeLeadDays := some (-1) } = .no := by
  decide

/-- 类型化通知对象细化保持原严格通知判断。 -/
example : refusalNoticeForRecipients refusalBase (fun r => match r with
    | .owners => .yes
    | .committee => .no) = .yes := by decide
example : refusalNoticeForRecipients refusalBase (fun r => match r with
    | .owners => .no
    | .committee => .yes) = .yes := by decide
example : refusalNoticeForRecipients refusalBase (fun _ => .no) = .no := by decide
example : refusalNoticeForRecipients refusalBase (fun r => match r with
    | .owners => .unknown
    | .committee => .no) = .unknown := by decide

/-! ## S2 — 第948条 -/

/-- 民法典第948条第1款：届满后无续聘或另聘决定且继续服务时，原合同继续有效、期限不定。 -/
@[legal_source] def sourceArt948p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 948, "1"⟩
  quotation := "物业服务期限届满后，业主没有依法作出续聘或者另聘物业服务人的决定，物业服务人继续提供物业服务的，原物业服务合同继续有效，但是服务期限为不定期。"

/-- 民法典第948条第2款：不定期合同的随时解除权与提前六十日书面通知。 -/
@[legal_source] def sourceArt948p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 948, "2"⟩
  quotation := "当事人可以随时解除不定期物业服务合同，但是应当提前六十日书面通知对方。"

/-- 两条明示的时间条件：第947条的“届满前”与第948条的“届满后”。
恰逢届满与时间不明是模型边界，不是明列词项。 -/
@[legal_model] def expiryPhaseBinding : LegalModel (List Phase) where
  reading := {
    source := sourceArt947p1
    methods := [.literal]
    conclusion := "届满前与届满后是两条分别明示的时间条件。"
    scopeNote := "只映射明示时间条件；恰逢届满与时间不明仍由原模型分别处理。"
    supporting := [⟨sourceArt948p1, .relatedProvision, "第948条第一款规定届满后条件。"⟩]
    externalFacts := ["实际届满时点及决定、通知或继续服务的时间。"] }
  expected := [.before, .after]

@[legal_model] def expiryPhaseMapping : LegalModel.EnumerationMapping expiryPhaseBinding where
  entries := [("届满前", [.before]), ("届满后", [.after])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-! ### 第1款：届满后不定期继续 -/

/-- 第948条第1款业主决定的两种不同内容：续聘原物业服务人、另聘物业服务人。 -/
@[legal_model, legal_action] inductive SelectionAction where
  | renew | replace
  deriving DecidableEq, Repr

@[legal_model] def selectionActionBinding : LegalModel (List SelectionAction) where
  reading := {
    source := sourceArt948p1
    methods := [.literal]
    conclusion := "分别核对续聘与另聘物业服务人的决定，二者均无方进入继续服务路径。"
    scopeNote := "明列决定内容；不认定表决效力，也不把两类选聘决定合并。"
    externalFacts := ["两类依法决定是否存在。"] }
  expected := [.renew, .replace]

@[legal_model] def selectionActionMapping : LegalModel.EnumerationMapping selectionActionBinding where
  entries := [("续聘", [.renew]), ("另聘物业服务人", [.replace])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 共享动作词表只抽象“选聘”；续聘原物业与另聘他人的本地区分保持不变。 -/
@[legal_model] def selectionSharedAction : SelectionAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action
  | .renew => [.appoint]
  | .replace => [.appoint]

@[legal_model] def selectionSharedActionBinding :
    LegalModel (SelectionAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) where
  reading := {
    source := sourceArt948p1
    methods := [.literal]
    conclusion := "续聘及另聘均具有选聘行为成分，具体对象由本地类型分别表示。"
    scopeNote := "共享抽象不表示两种决定相同，不推出任何新增权限或有效性。" }
  expected := selectionSharedAction

/-- 继续服务案件事实：观察时点相对届满的状态、两类依法决定是否存在、是否实际继续服务。 -/
@[legal_model]
structure ContinuationCase where
  observationPhase : Phase
  lawfulRenewalDecision : Evidence
  lawfulReplacementDecision : Evidence
  continuedService : Evidence
  deriving Repr

/-- 每个类型化决定读取原有的独立证据字段。 -/
@[legal_model] def selectionEvidence (c : ContinuationCase) : SelectionAction → Evidence
  | .renew => c.lawfulRenewalDecision
  | .replace => c.lawfulReplacementDecision

/-- 第1款：原合同继续有效、期限不定。描述的是在观察时点形成法定继续状态，
不是该状态不可逆转地持续。 -/
@[legal_model]
def indefiniteContinuation (c : ContinuationCase) : Evidence :=
  both (afterE c.observationPhase)
    (selectionActionBinding.expected.foldr
      (fun a rest => both (negE (selectionEvidence c a)) rest)
      c.continuedService)

/-- 类型化决定枚举计算出的结果与原判断完全相同。 -/
example (c : ContinuationCase) :
    indefiniteContinuation c =
      both (afterE c.observationPhase)
        (both (negE c.lawfulRenewalDecision)
          (both (negE c.lawfulReplacementDecision) c.continuedService)) := rfl

/-! ### 第2款：不定期合同的解除权与六十日通知 -/

/-- 解除案件事实：行使时是否为不定期合同、行使者是否为合同当事人、书面形式、
是否通知对方、拟解除日的提前日数（外部算出的整数日）。 -/
@[legal_model]
structure TerminationCase where
  indefiniteAtExercise : Evidence
  byContractParty : Evidence
  writtenNotice : Evidence
  notifiedCounterparty : Evidence
  noticeLeadDays : Option Int
  deriving Repr

/-- 第2款：任一方当事人均可行使解除权。 -/
@[legal_model]
def terminationRight (c : TerminationCase) : Evidence :=
  both c.indefiniteAtExercise c.byContractParty

/-- 是否符合明示的六十日书面通知要求。区间按拟解除日计算；
本函数不认定实际的法律解除日。 -/
@[legal_model]
def terminationNotice (c : TerminationCase) : Evidence :=
  both (terminationRight c)
    (both c.writtenNotice
      (both c.notifiedCounterparty
        (leadCheck c.noticeLeadDays (some 60))))

/-! ### 第948条的法源绑定 -/

@[legal_model] def continuationBinding : LegalModel (ContinuationCase → Evidence) where
  reading := {
    source := sourceArt948p1
    methods := [.literal]
    conclusion := "届满后两类依法决定均无且原物业继续服务，原合同继续有效且期限不定。"
    scopeNote := "仅判断不定期继续形成，不判断其永久存续或第950条过渡服务。"
    externalFacts := ["届满时间、两类决定及原物业实际继续提供服务。"] }
  expected := indefiniteContinuation

@[legal_model] def terminationBinding : LegalModel
    ((TerminationCase → Evidence) × (TerminationCase → Evidence)) where
  reading := {
    source := sourceArt948p2
    methods := [.literal]
    conclusion := "不定期物业合同当事人的解除权与提前六十日书面通知对方的要求分别判断。"
    scopeNote := "核验60日文本基准，不认定不足通知的法律效果、实际解除日或另约效力。"
    externalFacts := ["行使时合同状态、当事人身份、书面形式、对方及拟解除提前日数。"] }
  expected := (terminationRight, terminationNotice)

/-! ### 第948条性质定理 -/

/-- 第948条全部主要判断的全称刻画。 -/
theorem art948_s2 (c : ContinuationCase) (t : TerminationCase) :
    (indefiniteContinuation c = .yes ↔
      c.observationPhase = .after ∧
      (c.lawfulRenewalDecision = .no ∧
        (c.lawfulReplacementDecision = .no ∧
          c.continuedService = .yes))) ∧
    (terminationRight t = .yes ↔
      t.indefiniteAtExercise = .yes ∧
      t.byContractParty = .yes) ∧
    (terminationNotice t = .yes ↔
      (t.indefiniteAtExercise = .yes ∧
        t.byContractParty = .yes) ∧
      (t.writtenNotice = .yes ∧
        (t.notifiedCounterparty = .yes ∧
          Enough t.noticeLeadDays (some 60)))) := by
  simp [indefiniteContinuation, selectionActionBinding, selectionEvidence, terminationRight,
    terminationNotice, both_yes, after_yes,
    neg_yes, lead_yes]

/-- 依法续聘决定的证据缺失，不能当作已证明没有该决定。 -/
theorem art948_missing_renewal_decision
    (c : ContinuationCase)
    (hp : c.observationPhase = .after)
    (hr : c.lawfulRenewalDecision = .unknown)
    (hn : c.lawfulReplacementDecision = .no)
    (hs : c.continuedService = .yes) :
    indefiniteContinuation c = .unknown := by
  simp [indefiniteContinuation, selectionActionBinding, selectionEvidence, hp, hr, hn, hs,
    afterE, negE, both]

/-- 依法另聘决定的证据缺失同样被独立保留。 -/
theorem art948_missing_replacement_decision
    (c : ContinuationCase)
    (hp : c.observationPhase = .after)
    (hr : c.lawfulRenewalDecision = .no)
    (hn : c.lawfulReplacementDecision = .unknown)
    (hs : c.continuedService = .yes) :
    indefiniteContinuation c = .unknown := by
  simp [indefiniteContinuation, selectionActionBinding, selectionEvidence, hp, hr, hn, hs,
    afterE, negE, both]

/-! ### 第948条回归 -/

@[legal_auxiliary "合成继续服务回归事实，不是法律规则"]
def continuationBase : ContinuationCase :=
  { observationPhase := .after
    lawfulRenewalDecision := .no
    lawfulReplacementDecision := .no
    continuedService := .yes }

@[legal_auxiliary "合成解除通知回归事实，不是法律规则"]
def terminationBase : TerminationCase :=
  { indefiniteAtExercise := .yes
    byContractParty := .yes
    writtenNotice := .yes
    notifiedCounterparty := .yes
    noticeLeadDays := some 60 }

/- 第1款：届满、两类决定与实际继续服务。 -/

example :
    indefiniteContinuation continuationBase = .yes := by
  decide

example :
    indefiniteContinuation
      { continuationBase with observationPhase := .atExpiry } =
      .no := by
  decide

example :
    indefiniteContinuation
      { continuationBase with observationPhase := .unknown } =
      .unknown := by
  decide

example :
    indefiniteContinuation
      { continuationBase with lawfulRenewalDecision := .yes } =
      .no := by
  decide

example :
    indefiniteContinuation
      { continuationBase with lawfulReplacementDecision := .yes } =
      .no := by
  decide

example :
    indefiniteContinuation
      { continuationBase with continuedService := .no } = .no := by
  decide

example :
    indefiniteContinuation
      { continuationBase with continuedService := .unknown } =
      .unknown := by
  decide

example :
    indefiniteContinuation
      { continuationBase with lawfulRenewalDecision := .unknown } =
      .unknown := by
  decide

example :
    indefiniteContinuation
      { continuationBase with
        lawfulReplacementDecision := .unknown } = .unknown := by
  decide

/- 第2款：解除权与另行要求的六十日通知。 -/

example : terminationRight terminationBase = .yes := by decide

example : terminationNotice terminationBase = .yes := by decide

example :
    terminationNotice
      { terminationBase with noticeLeadDays := some 59 } = .no := by
  decide

example :
    terminationNotice
      { terminationBase with noticeLeadDays := some 61 } = .yes := by
  decide

example :
    terminationNotice
      { terminationBase with writtenNotice := .no } = .no := by
  decide

example :
    terminationNotice
      { terminationBase with notifiedCounterparty := .no } = .no := by
  decide

example :
    terminationRight
      { terminationBase with byContractParty := .no } = .no := by
  decide

example :
    terminationNotice
      { terminationBase with indefiniteAtExercise := .no } = .no := by
  decide

example :
    terminationNotice
      { terminationBase with indefiniteAtExercise := .unknown } =
      .unknown := by
  decide

example :
    terminationNotice
      { terminationBase with noticeLeadDays := none } = .unknown := by
  decide

/-- 通知不足并不否定法定解除权；其对实际解除日的影响仍待认定。 -/
theorem art948_right_notice_separation :
    terminationRight
      { terminationBase with noticeLeadDays := some 59 } = .yes ∧
    terminationNotice
      { terminationBase with noticeLeadDays := some 59 } = .no := by
  decide

/-! ## 第947、948条的跨条分离 -/

/-- 有瑕疵的拒续通知本身不能证成不定期继续；第948条另有独立条件。 -/
theorem art947_art948_independence :
    refusalNotice
      { refusalBase with noticeLeadDays := some 89 } = .no ∧
    indefiniteContinuation
      { continuationBase with continuedService := .no } = .no := by
  decide

/-- 先前合规的拒续通知并不是第948条继续谓词中的明示排除条件。 -/
theorem art948_prior_refusal_not_automatic_bar :
    refusalNotice refusalBase = .yes ∧
    indefiniteContinuation continuationBase = .yes := by
  decide

end CnLaw.Semantics.PropertyRenewal
