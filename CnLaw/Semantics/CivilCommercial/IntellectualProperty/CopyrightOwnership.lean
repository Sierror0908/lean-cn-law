import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.IntellectualProperty.EmploymentWork

/-!
# 《中华人民共和国著作权法》作品归属与使用条件
2020年修正，2021-06-01施行。第18至20、24、42、46条选段。
https://wb.flk.npc.gov.cn/flfg/PDF/3d00c03d87cf4863878081a3e1b54638.pdf

先核一般职务作品的许可期限、委托归属和原件展览，再分别核合理使用与付酬许可。
每次只核同一作品的一次行为。事实相互矛盾时应将相应事实标为未定。
-/

namespace CnLaw.Semantics.CopyrightOwnership
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 一般职务作品的作者许可第三人。交付日与许可日均为公历日期。
末日时钟为自零时起算的（许可分钟，截止分钟）。 -/
@[legal_model] def licenceWindow (delivery event : Ymd) (calendar : DaySchedule)
    (clock : Option (Nat × Nat)) : TimeOutcome DeadlineStatus :=
  (computePeriodEnd delivery (.years 2) .excludeStartDay .rolloverToNextWorkday calendar).bind
    fun last => checkDeadline delivery last event clock

@[legal_model] def windowRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_004", "2020-11-11", 18, "1"⟩,
        "作品完成两年内，未经单位同意，作者不得许可第三人以与单位使用的相同方式使用该作品。"⟩
    supporting := [
      ⟨⟨⟨.pending "copyright-implementation" "中华人民共和国著作权法实施条例",
          "2013-03-01", 12, "2"⟩, "作品完成两年的期限，自作者向单位交付作品之日起计算。"⟩,
        .companionNorm, "以交付日定位起算事件。"⟩,
      ⟨⟨⟨.registered "cn_03_001", "2021-01-01", 201, "1"⟩,
        "按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算。"⟩,
        .relatedProvision, "起算日不计入年数。"⟩,
      ⟨⟨⟨.registered "cn_03_001", "2021-01-01", 202, "1"⟩,
        "按照年、月计算期间的，到期月的对应日为期间的最后一日；没有对应日的，月末日为期间的最后一日。"⟩,
        .relatedProvision, "闰日无对应日时取月末。"⟩,
      ⟨⟨⟨.registered "cn_03_001", "2021-01-01", 203, "1"⟩,
        "期间的最后一日是法定休假日的，以法定休假日结束的次日为期间的最后一日。"⟩,
        .relatedProvision, "末日按法定休假表顺延。"⟩,
      ⟨⟨⟨.registered "cn_03_001", "2021-01-01", 203, "2"⟩,
        "期间的最后一日的截止时间为二十四时；有业务时间的，停止业务活动的时间为截止时间。"⟩,
        .relatedProvision, "截止分钟计入期间。"⟩]
    methods := [.literal, .systematic]
    conclusion := "从交付计算两个公历年，比较许可时点与调整后的末日。"
    scopeNote := "只计算同方式许可限制期间，不给优先使用权另设届满日。"
    assumptions := ["适用民事期间通则。交付当日仅核交付后行为，交付前的情形待核。"]
    externalFacts := ["交付与许可日期、法定休假表、末日时刻。"] }
  licenceWindow

/-- 沿用既有归属判定。只对已确认为普通职务作品的作者判断本句禁止是否触发。 -/
@[legal_model] def sameModeBar : LegalModel
    (Option EmploymentWork.Work → TimeOutcome DeadlineStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2020-11-11", 18, "1"⟩,
        "自然人为完成法人或者非法人组织工作任务所创作的作品是职务作品，除本条第二款的规定以外，著作权由作者享有，但法人或者非法人组织有权在其业务范围内优先使用。作品完成两年内，未经单位同意，作者不得许可第三人以与单位使用的相同方式使用该作品。"⟩
     methods := [.literal]
     conclusion := "普通职务作品在期内同方式许可且未经同意才触发本句禁止。"
     scopeNote := "其余主体、特殊职务作品和日期错误均不据此判定可否许可。"
     externalFacts := ["职务作品事实未查清时输入 none、期间结果、是否同方式、单位是否同意。"] },
   fun w period same consent =>
     if w.map EmploymentWork.rights = some .authorWithUnitPriority then
       match period with
       | .determined .timely => same.and consent.not
       | .determined .expired => .negated
       | .unknown _ => .undetermined
     else .undetermined⟩

/-- 普通职务作品期满后本项禁令不适用，期限待查时保留待核，期内另查同方式使用和单位同意。 -/
theorem same_mode_bar_status (w : Option EmploymentWork.Work) (period : TimeOutcome DeadlineStatus)
    (same consent : FactStatus) :
    sameModeBar.expected w period same consent =
      if w.map EmploymentWork.rights ≠ some .authorWithUnitPriority then .undetermined
      else if period = .determined .expired then .negated
      else if period = .determined .timely then (same.not.or consent).not
      else .undetermined := by
  cases w with
  | none => simp [sameModeBar]
  | some w =>
    by_cases h : EmploymentWork.rights w = .authorWithUnitPriority
    · cases period with
      | unknown => simp [sameModeBar, h]
      | determined d => cases d <;> simp [sameModeBar, h] <;> cases same <;> cases consent <;> rfl
    · simp [sameModeBar, h]

theorem unknown_work (p : TimeOutcome DeadlineStatus) (s c : FactStatus) :
    sameModeBar.expected none p s c = .undetermined := by rfl

theorem ordinary_bar (w : EmploymentWork.Work) (p : TimeOutcome DeadlineStatus)
    (s c : FactStatus) :
    sameModeBar.expected (some w) p s c = .established ↔
      EmploymentWork.rights w = .authorWithUnitPriority ∧ p = .determined .timely ∧
      s = .established ∧ c = .negated := by
  by_cases h : EmploymentWork.rights w = .authorWithUnitPriority
  · cases p with
    | unknown => simp [sameModeBar, h]
    | determined d => cases d <;> cases s <;> cases c <;> simp [sameModeBar, h] <;> decide
  · simp [sameModeBar, h]

/-- 一般期间的对应日为工作日时无需顺延。 -/
theorem anniversary (d e last : Ymd) (cal : DaySchedule) (clock : Option (Nat × Nat))
    (hd : d.valid = true) (ha : d.addYearsClamped? 2 = some last)
    (hw : cal last = .workday) :
    licenceWindow d e cal clock = checkDeadline d last e clock := by
  have hv := (addYearsClamped?_valid ha).2
  simp [licenceWindow, computePeriodEnd, computeRawPeriodEnd, hd, ha,
    adjustForHoliday_workday_unchanged hv hw, TimeOutcome.bind]

theorem closing_minute (d l : Ymd) (cal : DaySchedule)
    (h : computePeriodEnd d (.years 2) .excludeStartDay .rolloverToNextWorkday cal =
      .determined l) (hd : d.valid = true) (hl : l.valid = true) (ho : l.lt d = false)
    (n : Nat) (bound : n + 2 ≤ 1440) :
    licenceWindow d l cal (some (n, n+1)) = .determined .timely ∧
    licenceWindow d l cal (some (n+1, n+1)) = .determined .timely ∧
    licenceWindow d l cal (some (n+2, n+1)) = .determined .expired ∧
    licenceWindow d l cal none = .unknown .missingLastDayClock := by
  have h0 : n ≤ 1440 := by omega
  have h1 : n+1 ≤ 1440 := by omega
  have hll : l.lt l = false := by simp [Ymd.lt]
  simp [licenceWindow, h, TimeOutcome.bind, checkDeadline, hd, hl, ho, hll, h0, h1, bound]

example : licenceWindow ⟨2024,2,29⟩ ⟨2026,2,28⟩ (fun _ => .workday) (some (1440,1440)) =
    .determined .timely := by decide
example : licenceWindow ⟨2024,2,29⟩ ⟨2026,2,29⟩ (fun _ => .workday) none =
    .unknown .invalidDate := by decide

theorem invalid_delivery (d e : Ymd) (cal : DaySchedule) (clock : Option (Nat × Nat))
    (hd : d.valid = false) :
    licenceWindow d e cal clock = .unknown .invalidDate := by
  simp [licenceWindow, computePeriodEnd, computeRawPeriodEnd, hd, TimeOutcome.bind]

/-- 按一项权利核验。主体编号可指共同权利人。明确约定但尚未查明受益人时仍待核。 -/
@[legal_model] def commission :
    LegalModel (FactStatus → Nat → FactStatus → Option Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2020-11-11", 19, "1"⟩,
        "受委托创作的作品，著作权的归属由委托人和受托人通过合同约定。合同未作明确约定或者没有订立合同的，著作权属于受托人。"⟩
     methods := [.literal]
     conclusion := "无合同或已认定归属不明时归受托人。尚未查清合同内容不能推定归属不明。"
     scopeNote := "仅判受委托创作时的初始归属。未确认受委托或约定事实矛盾时不作推断。"
     externalFacts := ["委托创作关系、受托人、明确归属条款是否存在、据此查明的权利人。"] },
   fun commissioned contractor clear holder =>
     if commissioned = .established then
       match clear, holder with
       | .negated, none => some contractor
       | .established, h => h
       | _, _ => none
     else none⟩

theorem commission_owner (q : FactStatus) (a : Nat) (c : FactStatus) (h : Option Nat) (x : Nat) :
    commission.expected q a c h = some x ↔ q = .established ∧
      ((c = .negated ∧ h = none ∧ a = x) ∨ (c = .established ∧ h = some x)) := by
  cases q <;> cases c <;> cases h <;> simp [commission]

theorem commission_pending (q : FactStatus) (a : Nat) (c : FactStatus) (h : Option Nat) :
    commission.expected q a c h = none ↔ q ≠ .established ∨ c = .undetermined ∨
      (c = .negated ∧ h ≠ none) ∨ (c = .established ∧ h = none) := by
  cases q <;> cases c <;> cases h <;> simp [commission]

/-- 第20条两款均限于这两类原件的展览。 -/
@[legal_model, legal_non_action] inductive OriginalKind where
  | fineArt
  | photograph
  deriving DecidableEq, Repr

@[legal_model] def displayKinds : LegalModel (List OriginalKind) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2020-11-11", 20, "1"⟩,
        "美术、摄影作品"⟩
     methods := [.literal]
     conclusion := "原件展览权的特别归属限于美术、摄影作品。"
     scopeNote := "不扩及其他作品类别或复制件。" },
   [.fineArt, .photograph]⟩

@[legal_model] def displayMapping : LegalModel.EnumerationMapping displayKinds :=
  { entries := [("美术", [.fineArt]), ("摄影作品", [.photograph])] }

@[legal_model] def publicationKinds : LegalModel (List OriginalKind) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2020-11-11", 20, "2"⟩,
        "美术、摄影作品"⟩
     methods := [.literal]
     conclusion := "发表权例外限于美术、摄影作品。"
     scopeNote := "不扩及其他作品类别或复制件。" },
   [.fineArt, .photograph]⟩

@[legal_model] def publicationMapping : LegalModel.EnumerationMapping publicationKinds :=
  { entries := [("美术", [.fineArt]), ("摄影作品", [.photograph])] }

/-- 核对已知作品是否属于任一明列类别，未定不作否定。 -/
@[legal_model] def matchesKind (kinds : List OriginalKind) (isKind : OriginalKind → FactStatus) :=
  kinds.foldr (fun k acc => (isKind k).or acc) FactStatus.negated

/-- 已核实原件所有权转移且无另行处分。返回其他著作权的原归属及原件展览权的特别归属。
第二项未定时不以原件所有权推定展览权。 -/
@[legal_model] def afterTransfer : LegalModel
    ((OriginalKind → FactStatus) → Option Nat → Nat → Option Nat × Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2020-11-11", 20, "1"⟩,
        "作品原件所有权的转移，不改变作品著作权的归属，但美术、摄影作品原件的展览权由原件所有人享有。"⟩
     methods := [.literal]
     conclusion := "原件转移不使其他著作权随之移转。两类原件的展览权归原件所有人。"
     scopeNote := "第二项只报告本款特别归属，不判断其他作品是否存在展览权。"
     externalFacts := ["作品类别、原权利人、取得原件所有权的主体。"] },
   fun kinds prior buyer =>
     (prior, if matchesKind displayKinds.expected kinds = .established then some buyer else none)⟩

@[legal_model] def publicationDefence : LegalModel
    ((OriginalKind → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2020-11-11", 20, "2"⟩,
        "作者将未发表的美术、摄影作品的原件所有权转让给他人，受让人展览该原件不构成对作者发表权的侵犯。"⟩
     methods := [.literal]
     conclusion := "作者转让时尚未发表，受让人展览该原件，方核本款对发表权的特别保护。"
     scopeNote := "条件不齐不反推侵权。"
     externalFacts := ["作品类别、作者向他人转让原件所有权、转让时未发表、受让人展览该原件。"] },
   fun kinds byAuthor unpublished exhibits =>
     if exhibits = .established then
       (matchesKind publicationKinds.expected kinds).and (byAuthor.and unpublished)
     else .undetermined⟩

/-- 受让人展览原件未获确认时待核，确认后须核对作品类别、作者转让和未发表三项。 -/
theorem publication_defence_status (kinds : OriginalKind → FactStatus)
    (byAuthor unpublished exhibits : FactStatus) :
    publicationDefence.expected kinds byAuthor unpublished exhibits =
      if exhibits ≠ .established then .undetermined
      else FactStatus.all [FactStatus.any [kinds .fineArt, kinds .photograph], byAuthor, unpublished] := by
  cases exhibits <;> simp [publicationDefence, matchesKind, publicationKinds, FactStatus.any,
    FactStatus.all, FactStatus.and_established]

theorem transferred_commission (k : OriginalKind → FactStatus) (a buyer : Nat)
    (h : k .fineArt = .established ∨ k .photograph = .established) :
    afterTransfer.expected k (commission.expected .established a .negated none) buyer =
      (some a, some buyer) := by
  have hk : matchesKind displayKinds.expected k = .established := by
    change (k .fineArt).or ((k .photograph).or .negated) = _
    cases ha : k .fineArt <;> cases hp : k .photograph <;> simp_all
    all_goals decide
  simp [afterTransfer, commission, hk]

theorem display_only (k : OriginalKind → FactStatus) (a : Option Nat) (b : Nat)
    (h : k .fineArt ≠ .established ∧ k .photograph ≠ .established) :
    afterTransfer.expected k a b = (a, none) := by
  have hk : matchesKind displayKinds.expected k ≠ .established := by
    change (k .fineArt).or ((k .photograph).or .negated) ≠ _
    cases ha : k .fineArt <;> cases hp : k .photograph <;> simp_all
    all_goals decide
  simp [afterTransfer, hk]

theorem exhibition_iff (k : OriginalKind → FactStatus) (a u e : FactStatus) :
    publicationDefence.expected k a u e = .established ↔
      e = .established ∧ (k .fineArt = .established ∨ k .photograph = .established) ∧
      a = .established ∧ u = .established := by
  have hk : matchesKind publicationKinds.expected k = .established ↔
      k .fineArt = .established ∨ k .photograph = .established := by
    change (k .fineArt).or ((k .photograph).or .negated) = _ ↔ _
    cases k .fineArt <;> cases k .photograph <;> decide
  cases e <;> simp [publicationDefence, FactStatus.and_eq_established_iff, hk]

/-- 第24条第1款共同要求。核对同时免许可、免付酬并符合本款限制的完整路径。
指明义务按本款原文检查，另有例外时另核。 -/
@[legal_model] def compliantUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2020-11-11", 24, "1"⟩,
        "在下列情况下使用作品，可以不经著作权人许可，不向其支付报酬，但应当指明作者姓名或者名称、作品名称，并且不得影响该作品的正常使用，也不得不合理地损害著作权人的合法权益："⟩
     methods := [.literal]
     conclusion := "命中具体情形仍须核对作者和作品标示、正常使用以及合法权益两项限制。"
     scopeNote := "只判断本款条件是否齐备，不以欠缺某项直接推定侵权。"
     externalFacts := ["具体情形、作者姓名或名称和作品名称已指明、未影响正常使用、未不合理损害合法权益。"] },
   fun route credit title normal interests => FactStatus.all [route, credit, title, normal, interests]⟩

@[legal_model] def performance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2020-11-11", 24, "1.9"⟩,
        "（九）免费表演已经发表的作品，该表演未向公众收取费用，也未向表演者支付报酬，且不以营利为目的；"⟩
     methods := [.literal]
     conclusion := "免费表演还须核对是否付给表演者报酬以及营利目的。"
     scopeNote := "限实际表演行为，仅检查第九项。"
     externalFacts := ["作品已发表、未向公众收费、未付表演者报酬、无营利目的。"] },
   fun published free unpaid nonprofit => FactStatus.all [published, free, unpaid, nonprofit]⟩

@[legal_model] def accessible :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2020-11-11", 24, "1.12"⟩,
        "（十二）以阅读障碍者能够感知的无障碍方式向其提供已经发表的作品；"⟩
     methods := [.literal]
     conclusion := "须向阅读障碍者提供其能够感知的无障碍形式，且作品已发表。"
     scopeNote := "只核本项，不推定符合其他提供程序。"
     externalFacts := ["已发表、向阅读障碍者提供、提供方式对其可感知且无障碍。"] },
   fun published audience format => FactStatus.all [published, audience, format]⟩

theorem performance_iff (p f u n a t r i : FactStatus) :
    compliantUse.expected (performance.expected p f u n) a t r i = .established ↔
      p = .established ∧ f = .established ∧ u = .established ∧ n = .established ∧
      a = .established ∧ t = .established ∧ r = .established ∧ i = .established := by
  simp [compliantUse, performance, FactStatus.all_eq_established_iff, and_assoc]

theorem accessible_iff (p b m a t r i : FactStatus) :
    compliantUse.expected (accessible.expected p b m) a t r i = .established ↔
      p = .established ∧ b = .established ∧ m = .established ∧
      a = .established ∧ t = .established ∧ r = .established ∧ i = .established := by
  simp [compliantUse, accessible, FactStatus.all_eq_established_iff, and_assoc]

theorem independent_limits (route a t : FactStatus) :
    compliantUse.expected route a t .negated .established = .negated ∧
    compliantUse.expected route a t .established .negated = .negated := by
  cases route <;> cases a <;> cases t <;> decide

example : compliantUse.expected (performance.expected .established .established .negated .established)
    .established .established .established .established = .negated := by decide

/-- 录音制作者以他人音乐作品制作录音制品。分别核对按规定付酬即可免许可的路径、
声明禁止使用的路径。前者的成立不表示已经付款。 -/
@[legal_model] def recording :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2020-11-11", 42, "2"⟩,
        "录音制作者使用他人已经合法录制为录音制品的音乐作品制作录音制品，可以不经著作权人许可，但应当按照规定支付报酬；著作权人声明不许使用的不得使用。"⟩
     methods := [.literal]
     conclusion := "已有合法录音且无禁用声明才可援引付酬免许可。声明禁止时不得援引此路径使用。"
     scopeNote := "只核第二款。第二项否定仅表示本款禁止路径未触发，不判断其他许可依据。"
     externalFacts := ["录音制作者以他人音乐作品制作录音制品、他人已合法录为录音制品、权利人声明不许使用。"] },
   fun covered prior objection =>
     if covered = .established then (prior.and objection.not, prior.and objection)
     else (.undetermined, .undetermined)⟩

theorem recording_routes (q p o : FactStatus) :
    ((recording.expected q p o).1 = .established ↔
      q = .established ∧ p = .established ∧ o = .negated) ∧
    ((recording.expected q p o).2 = .established ↔
      q = .established ∧ p = .established ∧ o = .established) := by
  cases q <;> cases p <;> cases o <;> decide

/-- 第46条两款分别核对许可与付酬义务。只输出本条自身的要求。 -/
@[legal_model] def broadcast : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2020-11-11", 46, "2"⟩,
        "广播电台、电视台播放他人已发表的作品，可以不经著作权人许可，但应当按照规定支付报酬。"⟩
     supporting := [⟨⟨⟨.registered "cn_03_004", "2020-11-11", 46, "1"⟩,
        "广播电台、电视台播放他人未发表的作品，应当取得著作权人许可，并支付报酬。"⟩, .relatedProvision, "未发表时须获许可且付酬。"⟩]
     methods := [.literal, .systematic]
     conclusion := "发表改变许可要求。两款均须付酬，已发表时按规定付酬。"
     scopeNote := "限广播电台、电视台播放他人作品。其他权利客体或另有例外时另核。"
     externalFacts := ["是否属于广播电台或电视台播放他人作品、作品是否已发表。"] },
   fun covered published =>
     if covered = .established then (published.not, .established)
     else (.undetermined, .undetermined)⟩

theorem broadcast_fee (q p : FactStatus) :
    ((broadcast.expected q p).2 = .established ↔ q = .established) ∧
    ((broadcast.expected q p).1 = .established ↔ q = .established ∧ p = .negated) ∧
    ((broadcast.expected q p).1 = .negated ↔ q = .established ∧ p = .established) := by
  cases q <;> cases p <;> decide

theorem unresolved_use (q p : FactStatus) (h : q ≠ .established) :
    broadcast.expected q p = (.undetermined, .undetermined) ∧
    recording.expected q p .negated = (.undetermined, .undetermined) ∧
    recording.expected .established .established .undetermined = (.undetermined, .undetermined) ∧
    broadcast.expected .established .undetermined = (.undetermined, .established) := by
  cases q <;> simp_all [broadcast, recording] <;> decide

-- 条号或款项错移不改变计算值，另核对登记位置。
example :
    windowRule.reading.source.provision =
      ⟨.registered "cn_03_004", "2020-11-11", 18, "1"⟩ ∧
    sameModeBar.reading.source.provision =
      ⟨.registered "cn_03_004", "2020-11-11", 18, "1"⟩ ∧
    commission.reading.source.provision =
      ⟨.registered "cn_03_004", "2020-11-11", 19, "1"⟩ := by decide

example :
    displayKinds.reading.source.provision =
      ⟨.registered "cn_03_004", "2020-11-11", 20, "1"⟩ ∧
    publicationKinds.reading.source.provision =
      ⟨.registered "cn_03_004", "2020-11-11", 20, "2"⟩ ∧
    afterTransfer.reading.source.provision =
      ⟨.registered "cn_03_004", "2020-11-11", 20, "1"⟩ ∧
    publicationDefence.reading.source.provision =
      ⟨.registered "cn_03_004", "2020-11-11", 20, "2"⟩ := by decide

example :
    compliantUse.reading.source.provision =
      ⟨.registered "cn_03_004", "2020-11-11", 24, "1"⟩ ∧
    performance.reading.source.provision =
      ⟨.registered "cn_03_004", "2020-11-11", 24, "1.9"⟩ ∧
    accessible.reading.source.provision =
      ⟨.registered "cn_03_004", "2020-11-11", 24, "1.12"⟩ := by decide

example :
    recording.reading.source.provision =
      ⟨.registered "cn_03_004", "2020-11-11", 42, "2"⟩ ∧
    broadcast.reading.source.provision =
      ⟨.registered "cn_03_004", "2020-11-11", 46, "2"⟩ := by decide


/-! ## NormVerify 逐条结构化对照投影 -/

/-- 本模块已建模条款的逐条结构化规范分句索引（供 NormVerify 机器对照核验）。 -/
@[legal_model, legal_non_action] inductive CopyrightOwnershipNormClause where
  | art18_u0
  | art18_u1
  | art18_u2
  | art18_u3
  | art18_r0
  | art18_r1
  | art18_r2
  | art18_r3
  | art18_r4
  | art18_r5
  | art18_r6
  | art19_r0
  | art19_r1
  | art20_r0
  | art20_r1
  | art20_r2
  | art24_r0
  | art24_r1
  | art24_r2
  | art24_r3
  | art24_r4
  | art24_r5
  | art24_r6
  | art24_r7
  | art24_r8
  | art24_r9
  | art24_r10
  | art24_r11
  | art24_r12
  | art24_r13
  | art24_r14
  | art24_r15
  | art42_r0
  | art42_r1
  | art46_r0
  | art46_r1
  deriving DecidableEq

@[legal_model] def cownArt18U0Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 18 "2.1"
    "（一）主要是利用法人或者非法人组织的物质技术条件创作，并由法人或者非法人组织承担责任的工程设计图、产品设计图、地图、示意图、计算机软件等职务作品；").literalModel
    "第18条第2.1款（项）原文规范内容：主要是利用法人或者非法人组织的物质技术条件创作，并由法人或者非法人组织承担责任的工程设计图、产品设计图、地图、示意图、计算机软件等职务作品。"
    "补齐第18条第2.1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u0]

@[legal_model] def cownArt18U0Mapping : LegalModel.EnumerationMapping cownArt18U0Model :=
  cownArt18U0Model.mapSingleExplicit "主要是利用法人或者非法人组织的物质技术条件创作，并由法人或者非法人组织承担责任的工程设计图、产品设计图、地图、示意图、计算机软件等职务作品"
  [.art18_u0]

@[legal_model] def cownArt18U1Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 18 "2.2"
    "（二）报社、期刊社、通讯社、广播电台、电视台的工作人员创作的职务作品；").literalModel
    "第18条第2.2款（项）原文规范内容：报社、期刊社、通讯社、广播电台、电视台的工作人员创作的职务作品。"
    "补齐第18条第2.2款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u1]

@[legal_model] def cownArt18U1Mapping : LegalModel.EnumerationMapping cownArt18U1Model :=
  cownArt18U1Model.mapSingleExplicit "报社、期刊社、通讯社、广播电台、电视台的工作人员创作的职务作品" [.art18_u1]

@[legal_model] def cownArt18U2Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 18 "2.3"
    "（三）法律、行政法规规定或者合同约定著作权由法人或者非法人组织享有的职务作品。").literalModel
    "第18条第2.3款（项）原文规范内容：法律、行政法规规定或者合同约定著作权由法人或者非法人组织享有的职务作品。"
    "补齐第18条第2.3款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u2]

@[legal_model] def cownArt18U2Mapping : LegalModel.EnumerationMapping cownArt18U2Model :=
  cownArt18U2Model.mapSingleExplicit "法律、行政法规规定或者合同约定著作权由法人或者非法人组织享有的职务作品" [.art18_u2]

@[legal_model] def cownArt18U3Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 18 "2"
    "有下列情形之一的职务作品，").literalModel
    "第18条第2款（项）原文规范内容：有下列情形之一的职务作品。"
    "补齐第18条第2款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art18_u3]

@[legal_model] def cownArt18U3Mapping : LegalModel.EnumerationMapping cownArt18U3Model :=
  cownArt18U3Model.mapSingleExplicit "有下列情形之一的职务作品" [.art18_u3]

@[legal_model] def cownArt18R0Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 18 "1"
    "自然人为完成法人或者非法人组织工作任务所创作的作品是职务作品").literalModel
    "第18条第1款规定：自然人——为完成法人或者非法人组织工作任务所创作的作品是职务作品。"
    "仅核对第18条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art18_r0]

@[legal_model] def cownArt18R0Mapping : LegalModel.EnumerationMapping cownArt18R0Model :=
  cownArt18R0Model.mapSingleExplicit "自然人为完成法人或者非法人组织工作任务所创作的作品是职务作品" [.art18_r0]

@[norm_projection] def cownArt18R0Projection : LegalModel.EnumerationProjection cownArt18R0Model :=
  cownArt18R0Mapping.statement .composition "自然人"
    (decode := cownArt18R0Mapping.decodeExact "为完成法人或者非法人组织工作任务所创作的作品是职务作品"
      "自然人为完成法人或者非法人组织工作任务所创作的作品是职务作品")
    (prerequisites := ["为完成法人或者非法人组织工作任务"])

@[legal_model] def cownArt18R1Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 18 "1"
    "除本条第二款的规定以外，著作权由作者享有").literalModel
    "第18条第1款规定：作者——享有职务作品的著作权。"
    "仅核对第18条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art18_r1]

@[legal_model] def cownArt18R1Mapping : LegalModel.EnumerationMapping cownArt18R1Model :=
  cownArt18R1Model.mapSingleExplicit "除本条第二款的规定以外，著作权由作者享有" [.art18_r1]

@[norm_projection] def cownArt18R1Projection : LegalModel.EnumerationProjection cownArt18R1Model :=
  cownArt18R1Mapping.statement .right "作者"
    (decode := cownArt18R1Mapping.decodeExact "享有职务作品的著作权"
      "除本条第二款的规定以外，著作权由作者享有")
    (prerequisites := ["除本条第二款规定以外"])
    (exceptions := ["本条第二款规定的情形"])

@[legal_model] def cownArt18R2Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 18 "1"
    "但法人或者非法人组织有权在其业务范围内优先使用。").literalModel
    "第18条第1款规定：法人或者非法人组织——有权在其业务范围内优先使用职务作品。"
    "仅核对第18条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art18_r2]

@[legal_model] def cownArt18R2Mapping : LegalModel.EnumerationMapping cownArt18R2Model :=
  cownArt18R2Model.mapSingleExplicit "但法人或者非法人组织有权在其业务范围内优先使用" [.art18_r2]

@[norm_projection] def cownArt18R2Projection : LegalModel.EnumerationProjection cownArt18R2Model :=
  cownArt18R2Mapping.statement .right "法人或者非法人组织"
    (decode := cownArt18R2Mapping.decodeExact "有权在其业务范围内优先使用职务作品"
      "但法人或者非法人组织有权在其业务范围内优先使用")
    (prerequisites := ["职务作品"])
    (territorialScope := some "业务范围内")

@[legal_model] def cownArt18R3Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 18 "1"
    "作品完成两年内，未经单位同意，作者不得许可第三人以与单位使用的相同方式使用该作品。").literalModel
    "第18条第1款规定：作者——不得许可第三人以与单位使用的相同方式使用该作品。"
    "仅核对第18条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art18_r3]

@[legal_model] def cownArt18R3Mapping : LegalModel.EnumerationMapping cownArt18R3Model :=
  cownArt18R3Model.mapSingleExplicit "作品完成两年内，未经单位同意，作者不得许可第三人以与单位使用的相同方式使用该作品" [.art18_r3]

@[norm_projection] def cownArt18R3Projection : LegalModel.EnumerationProjection cownArt18R3Model :=
  cownArt18R3Mapping.statement .prohibition "作者"
    (decode := cownArt18R3Mapping.decodeExact "不得许可第三人以与单位使用的相同方式使用该作品"
      "作品完成两年内，未经单位同意，作者不得许可第三人以与单位使用的相同方式使用该作品")
    (prerequisites := ["作品完成两年内", "未经单位同意"])
    (proceduralTiming := some "作品完成两年内")

@[legal_model] def cownArt18R4Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 18 "2"
    "作者享有署名权").literalModel
    "第18条第2款规定：作者——享有署名权。"
    "仅核对第18条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art18_r4]

@[legal_model] def cownArt18R4Mapping : LegalModel.EnumerationMapping cownArt18R4Model :=
  cownArt18R4Model.mapSingleExplicit "作者享有署名权" [.art18_r4]

@[norm_projection] def cownArt18R4Projection : LegalModel.EnumerationProjection cownArt18R4Model :=
  cownArt18R4Mapping.statement .right "作者"
    (decode := cownArt18R4Mapping.decodeExact "享有署名权"
      "作者享有署名权")
    (prerequisites := ["职务作品属于本条第二款规定的情形之一"])

@[legal_model] def cownArt18R5Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 18 "2"
    "著作权的其他权利由法人或者非法人组织享有").literalModel
    "第18条第2款规定：法人或者非法人组织——享有著作权的其他权利。"
    "仅核对第18条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art18_r5]

@[legal_model] def cownArt18R5Mapping : LegalModel.EnumerationMapping cownArt18R5Model :=
  cownArt18R5Model.mapSingleExplicit "著作权的其他权利由法人或者非法人组织享有" [.art18_r5]

@[norm_projection] def cownArt18R5Projection : LegalModel.EnumerationProjection cownArt18R5Model :=
  cownArt18R5Mapping.statement .right "法人或者非法人组织"
    (decode := cownArt18R5Mapping.decodeExact "享有著作权的其他权利"
      "著作权的其他权利由法人或者非法人组织享有")
    (prerequisites := ["职务作品属于本条第二款规定的情形之一"])

@[legal_model] def cownArt18R6Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 18 "2"
    "法人或者非法人组织可以给予作者奖励").literalModel
    "第18条第2款规定：法人或者非法人组织——可以给予作者奖励。"
    "仅核对第18条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art18_r6]

@[legal_model] def cownArt18R6Mapping : LegalModel.EnumerationMapping cownArt18R6Model :=
  cownArt18R6Model.mapSingleExplicit "法人或者非法人组织可以给予作者奖励" [.art18_r6]

@[norm_projection] def cownArt18R6Projection : LegalModel.EnumerationProjection cownArt18R6Model :=
  cownArt18R6Mapping.statement .permission "法人或者非法人组织"
    (decode := cownArt18R6Mapping.decodeExact "可以给予作者奖励"
      "法人或者非法人组织可以给予作者奖励")
    (prerequisites := ["职务作品属于本条第二款规定的情形之一"])

@[legal_model] def cownArt19R0Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 19 "1"
    "受委托创作的作品，著作权的归属由委托人和受托人通过合同约定。").literalModel
    "第19条第1款规定：委托人和受托人——通过合同约定受委托创作的作品的著作权归属。"
    "仅核对第19条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art19_r0]

@[legal_model] def cownArt19R0Mapping : LegalModel.EnumerationMapping cownArt19R0Model :=
  cownArt19R0Model.mapSingleExplicit "受委托创作的作品，著作权的归属由委托人和受托人通过合同约定" [.art19_r0]

@[norm_projection] def cownArt19R0Projection : LegalModel.EnumerationProjection cownArt19R0Model :=
  cownArt19R0Mapping.statement .procedure "委托人和受托人"
    (decode := cownArt19R0Mapping.decodeExact "通过合同约定受委托创作的作品的著作权归属"
      "受委托创作的作品，著作权的归属由委托人和受托人通过合同约定")
    (prerequisites := ["受委托创作的作品"])

@[legal_model] def cownArt19R1Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 19 "1"
    "合同未作明确约定或者没有订立合同的，著作权属于受托人。").literalModel
    "第19条第1款规定：受托人——著作权属于受托人。"
    "仅核对第19条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art19_r1]

@[legal_model] def cownArt19R1Mapping : LegalModel.EnumerationMapping cownArt19R1Model :=
  cownArt19R1Model.mapSingleExplicit "合同未作明确约定或者没有订立合同的，著作权属于受托人" [.art19_r1]

@[norm_projection] def cownArt19R1Projection : LegalModel.EnumerationProjection cownArt19R1Model :=
  cownArt19R1Mapping.statement .right "受托人"
    (decode := cownArt19R1Mapping.decodeExact "著作权属于受托人"
      "合同未作明确约定或者没有订立合同的，著作权属于受托人")
    (prerequisites := ["合同未作明确约定或者没有订立合同"])

@[legal_model] def cownArt20R0Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 20 "1"
    "作品原件所有权的转移，不改变作品著作权的归属").literalModel
    "第20条第1款规定：作品原件所有权人——作品原件所有权的转移，不改变作品著作权的归属。"
    "仅核对第20条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art20_r0]

@[legal_model] def cownArt20R0Mapping : LegalModel.EnumerationMapping cownArt20R0Model :=
  cownArt20R0Model.mapSingleExplicit "作品原件所有权的转移，不改变作品著作权的归属" [.art20_r0]

@[norm_projection] def cownArt20R0Projection : LegalModel.EnumerationProjection cownArt20R0Model :=
  cownArt20R0Mapping.statement .other "作品原件所有权人"
    (decode := cownArt20R0Mapping.decodeExact "作品原件所有权的转移，不改变作品著作权的归属"
      "作品原件所有权的转移，不改变作品著作权的归属")
    (prerequisites := ["作品原件所有权转移"])

@[legal_model] def cownArt20R1Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 20 "1"
    "但美术、摄影作品原件的展览权由原件所有人享有。").literalModel
    "第20条第1款规定：美术、摄影作品原件所有人——享有美术、摄影作品原件的展览权。"
    "仅核对第20条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art20_r1]

@[legal_model] def cownArt20R1Mapping : LegalModel.EnumerationMapping cownArt20R1Model :=
  cownArt20R1Model.mapSingleExplicit "但美术、摄影作品原件的展览权由原件所有人享有" [.art20_r1]

@[norm_projection] def cownArt20R1Projection : LegalModel.EnumerationProjection cownArt20R1Model :=
  cownArt20R1Mapping.statement .right "美术、摄影作品原件所有人"
    (decode := cownArt20R1Mapping.decodeExact "享有美术、摄影作品原件的展览权"
      "但美术、摄影作品原件的展览权由原件所有人享有")
    (prerequisites := ["美术、摄影作品原件所有权转移"])

@[legal_model] def cownArt20R2Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 20 "2"
    "作者将未发表的美术、摄影作品的原件所有权转让给他人，受让人展览该原件不构成对作者发表权的侵犯。").literalModel
    "第20条第2款规定：受让人——展览该原件不构成对作者发表权的侵犯。"
    "仅核对第20条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art20_r2]

@[legal_model] def cownArt20R2Mapping : LegalModel.EnumerationMapping cownArt20R2Model :=
  cownArt20R2Model.mapSingleExplicit "作者将未发表的美术、摄影作品的原件所有权转让给他人，受让人展览该原件不构成对作者发表权的侵犯" [.art20_r2]

@[norm_projection] def cownArt20R2Projection : LegalModel.EnumerationProjection cownArt20R2Model :=
  cownArt20R2Mapping.statement .exemption "受让人"
    (decode := cownArt20R2Mapping.decodeExact "展览该原件不构成对作者发表权的侵犯"
      "作者将未发表的美术、摄影作品的原件所有权转让给他人，受让人展览该原件不构成对作者发表权的侵犯")
    (prerequisites := ["作者将未发表的美术、摄影作品的原件所有权转让给他人", "受让人展览该原件"])

@[legal_model] def cownArt24R0Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1"
    "在下列情况下使用作品，可以不经著作权人许可，不向其支付报酬").literalModel
    "第24条第1款规定：使用作品的人——可以不经著作权人许可，不向其支付报酬。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r0]

@[legal_model] def cownArt24R0Mapping : LegalModel.EnumerationMapping cownArt24R0Model :=
  cownArt24R0Model.mapSingleExplicit "在下列情况下使用作品，可以不经著作权人许可，不向其支付报酬" [.art24_r0]

@[norm_projection] def cownArt24R0Projection : LegalModel.EnumerationProjection cownArt24R0Model :=
  cownArt24R0Mapping.statement .exemption "使用作品的人"
    (decode := cownArt24R0Mapping.decodeExact "可以不经著作权人许可，不向其支付报酬"
      "在下列情况下使用作品，可以不经著作权人许可，不向其支付报酬")
    (prerequisites := ["在下列情况下使用作品"])

@[legal_model] def cownArt24R1Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1"
    "但应当指明作者姓名或者名称、作品名称，并且不得影响该作品的正常使用，也不得不合理地损害著作权人的合法权益").literalModel
    "第24条第1款规定：使用作品的人——应当指明作者姓名或者名称、作品名称，并且不得影响该作品的正常使用，也不得不合理地损害著作权人的合法权益。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r1]

@[legal_model] def cownArt24R1Mapping : LegalModel.EnumerationMapping cownArt24R1Model :=
  cownArt24R1Model.mapSingleExplicit "但应当指明作者姓名或者名称、作品名称，并且不得影响该作品的正常使用，也不得不合理地损害著作权人的合法权益" [.art24_r1]

@[norm_projection] def cownArt24R1Projection : LegalModel.EnumerationProjection cownArt24R1Model :=
  cownArt24R1Mapping.statement .duty "使用作品的人"
    (decode := cownArt24R1Mapping.decodeExact "应当指明作者姓名或者名称、作品名称，并且不得影响该作品的正常使用，也不得不合理地损害著作权人的合法权益"
      "但应当指明作者姓名或者名称、作品名称，并且不得影响该作品的正常使用，也不得不合理地损害著作权人的合法权益")
    (prerequisites := ["在下列情况下使用作品"])

@[legal_model] def cownArt24R2Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1.1"
    "（一）为个人学习、研究或者欣赏，使用他人已经发表的作品；").literalModel
    "第24条第1款规定：使用作品的人——可以不经著作权人许可，不向其支付报酬（为个人学习、研究或者欣赏，使用他人已经发表的作品）。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r2]

@[legal_model] def cownArt24R2Mapping : LegalModel.EnumerationMapping cownArt24R2Model :=
  cownArt24R2Model.mapSingleExplicit "（一）为个人学习、研究或者欣赏，使用他人已经发表的作品" [.art24_r2]

@[norm_projection] def cownArt24R2Projection : LegalModel.EnumerationProjection cownArt24R2Model :=
  cownArt24R2Mapping.statement .exemption "使用作品的人"
    (decode := cownArt24R2Mapping.decodeExact "可以不经著作权人许可，不向其支付报酬（为个人学习、研究或者欣赏，使用他人已经发表的作品）"
      "（一）为个人学习、研究或者欣赏，使用他人已经发表的作品")
    (prerequisites := ["为个人学习、研究或者欣赏", "使用他人已经发表的作品"])

@[legal_model] def cownArt24R3Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1.2"
    "（二）为介绍、评论某一作品或者说明某一问题，在作品中适当引用他人已经发表的作品；").literalModel
    "第24条第1款规定：使用作品的人——可以不经著作权人许可，不向其支付报酬（为介绍、评论某一作品或者说明某一问题，在作品中适当引用他人已经发表的作品）。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r3]

@[legal_model] def cownArt24R3Mapping : LegalModel.EnumerationMapping cownArt24R3Model :=
  cownArt24R3Model.mapSingleExplicit "（二）为介绍、评论某一作品或者说明某一问题，在作品中适当引用他人已经发表的作品" [.art24_r3]

@[norm_projection] def cownArt24R3Projection : LegalModel.EnumerationProjection cownArt24R3Model :=
  cownArt24R3Mapping.statement .exemption "使用作品的人"
    (decode := cownArt24R3Mapping.decodeExact "可以不经著作权人许可，不向其支付报酬（为介绍、评论某一作品或者说明某一问题，在作品中适当引用他人已经发表的作品）"
      "（二）为介绍、评论某一作品或者说明某一问题，在作品中适当引用他人已经发表的作品")
    (prerequisites := ["为介绍、评论某一作品或者说明某一问题", "在作品中适当引用他人已经发表的作品"])

@[legal_model] def cownArt24R4Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1.3"
    "（三）为报道新闻，在报纸、期刊、广播电台、电视台等媒体中不可避免地再现或者引用已经发表的作品；").literalModel
    "第24条第1款规定：报纸、期刊、广播电台、电视台等媒体——可以不经著作权人许可，不向其支付报酬（为报道新闻，不可避免地再现或者引用已经发表的作品）。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r4]

@[legal_model] def cownArt24R4Mapping : LegalModel.EnumerationMapping cownArt24R4Model :=
  cownArt24R4Model.mapSingleExplicit "（三）为报道新闻，在报纸、期刊、广播电台、电视台等媒体中不可避免地再现或者引用已经发表的作品" [.art24_r4]

@[norm_projection] def cownArt24R4Projection : LegalModel.EnumerationProjection cownArt24R4Model :=
  cownArt24R4Mapping.statement .exemption "报纸、期刊、广播电台、电视台等媒体"
    (decode := cownArt24R4Mapping.decodeExact "可以不经著作权人许可，不向其支付报酬（为报道新闻，不可避免地再现或者引用已经发表的作品）"
      "（三）为报道新闻，在报纸、期刊、广播电台、电视台等媒体中不可避免地再现或者引用已经发表的作品")
    (prerequisites := ["为报道新闻", "在报纸、期刊、广播电台、电视台等媒体中不可避免地再现或者引用已经发表的作品"])

@[legal_model] def cownArt24R5Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1.4"
    "（四）报纸、期刊、广播电台、电视台等媒体刊登或者播放其他报纸、期刊、广播电台、电视台等媒体已经发表的关于政治、经济、宗教问题的时事性文章，但著作权人声明不许刊登、播放的除外；").literalModel
    "第24条第1款规定：报纸、期刊、广播电台、电视台等媒体——可以不经著作权人许可，不向其支付报酬（刊登或者播放其他媒体已经发表的关于政治、经济、宗教问题的时事性文章）。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r5]

@[legal_model] def cownArt24R5Mapping : LegalModel.EnumerationMapping cownArt24R5Model :=
  cownArt24R5Model.mapSingleExplicit "（四）报纸、期刊、广播电台、电视台等媒体刊登或者播放其他报纸、期刊、广播电台、电视台等媒体已经发表的关于政治、经济、宗教问题的时事性文章，但著作权人声明不许刊登、播放的除外"
  [.art24_r5]

@[norm_projection] def cownArt24R5Projection : LegalModel.EnumerationProjection cownArt24R5Model :=
  cownArt24R5Mapping.statement .exemption "报纸、期刊、广播电台、电视台等媒体"
    (decode := cownArt24R5Mapping.decodeExact "可以不经著作权人许可，不向其支付报酬（刊登或者播放其他媒体已经发表的关于政治、经济、宗教问题的时事性文章）"
      "（四）报纸、期刊、广播电台、电视台等媒体刊登或者播放其他报纸、期刊、广播电台、电视台等媒体已经发表的关于政治、经济、宗教问题的时事性文章，但著作权人声明不许刊登、播放的除外")
    (prerequisites := ["刊登或者播放其他报纸、期刊、广播电台、电视台等媒体已经发表的关于政治、经济、宗教问题的时事性文章"])
    (exceptions := ["著作权人声明不许刊登、播放的除外"])

@[legal_model] def cownArt24R6Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1.5"
    "（五）报纸、期刊、广播电台、电视台等媒体刊登或者播放在公众集会上发表的讲话，但作者声明不许刊登、播放的除外；").literalModel
    "第24条第1款规定：报纸、期刊、广播电台、电视台等媒体——可以不经著作权人许可，不向其支付报酬（刊登或者播放在公众集会上发表的讲话）。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r6]

@[legal_model] def cownArt24R6Mapping : LegalModel.EnumerationMapping cownArt24R6Model :=
  cownArt24R6Model.mapSingleExplicit "（五）报纸、期刊、广播电台、电视台等媒体刊登或者播放在公众集会上发表的讲话，但作者声明不许刊登、播放的除外" [.art24_r6]

@[norm_projection] def cownArt24R6Projection : LegalModel.EnumerationProjection cownArt24R6Model :=
  cownArt24R6Mapping.statement .exemption "报纸、期刊、广播电台、电视台等媒体"
    (decode := cownArt24R6Mapping.decodeExact "可以不经著作权人许可，不向其支付报酬（刊登或者播放在公众集会上发表的讲话）"
      "（五）报纸、期刊、广播电台、电视台等媒体刊登或者播放在公众集会上发表的讲话，但作者声明不许刊登、播放的除外")
    (prerequisites := ["刊登或者播放在公众集会上发表的讲话"])
    (exceptions := ["作者声明不许刊登、播放的除外"])

@[legal_model] def cownArt24R7Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1.6"
    "（六）为学校课堂教学或者科学研究，翻译、改编、汇编、播放或者少量复制已经发表的作品，供教学或者科研人员使用，但不得出版发行；").literalModel
    "第24条第1款规定：学校课堂教学或者科学研究人员——可以不经著作权人许可，不向其支付报酬（翻译、改编、汇编、播放或者少量复制已经发表的作品，供教学或者科研人员使用）。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r7]

@[legal_model] def cownArt24R7Mapping : LegalModel.EnumerationMapping cownArt24R7Model :=
  cownArt24R7Model.mapSingleExplicit "（六）为学校课堂教学或者科学研究，翻译、改编、汇编、播放或者少量复制已经发表的作品，供教学或者科研人员使用，但不得出版发行" [.art24_r7]

@[norm_projection] def cownArt24R7Projection : LegalModel.EnumerationProjection cownArt24R7Model :=
  cownArt24R7Mapping.statement .exemption "学校课堂教学或者科学研究人员"
    (decode := cownArt24R7Mapping.decodeExact "可以不经著作权人许可，不向其支付报酬（翻译、改编、汇编、播放或者少量复制已经发表的作品，供教学或者科研人员使用）"
      "（六）为学校课堂教学或者科学研究，翻译、改编、汇编、播放或者少量复制已经发表的作品，供教学或者科研人员使用，但不得出版发行")
    (prerequisites := ["为学校课堂教学或者科学研究", "翻译、改编、汇编、播放或者少量复制已经发表的作品", "供教学或者科研人员使用"])
    (exceptions := ["但不得出版发行"])

@[legal_model] def cownArt24R8Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1.7"
    "（七）国家机关为执行公务在合理范围内使用已经发表的作品；").literalModel
    "第24条第1款规定：国家机关——可以不经著作权人许可，不向其支付报酬（为执行公务在合理范围内使用已经发表的作品）。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r8]

@[legal_model] def cownArt24R8Mapping : LegalModel.EnumerationMapping cownArt24R8Model :=
  cownArt24R8Model.mapSingleExplicit "（七）国家机关为执行公务在合理范围内使用已经发表的作品" [.art24_r8]

@[norm_projection] def cownArt24R8Projection : LegalModel.EnumerationProjection cownArt24R8Model :=
  cownArt24R8Mapping.statement .exemption "国家机关"
    (decode := cownArt24R8Mapping.decodeExact "可以不经著作权人许可，不向其支付报酬（为执行公务在合理范围内使用已经发表的作品）"
      "（七）国家机关为执行公务在合理范围内使用已经发表的作品")
    (prerequisites := ["国家机关为执行公务", "在合理范围内使用已经发表的作品"])

@[legal_model] def cownArt24R9Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1.8"
    "（八）图书馆、档案馆、纪念馆、博物馆、美术馆、文化馆等为陈列或者保存版本的需要，复制本馆收藏的作品；").literalModel
    "第24条第1款规定：图书馆、档案馆、纪念馆、博物馆、美术馆、文化馆等——可以不经著作权人许可，不向其支付报酬（为陈列或者保存版本的需要，复制本馆收藏的作品）。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r9]

@[legal_model] def cownArt24R9Mapping : LegalModel.EnumerationMapping cownArt24R9Model :=
  cownArt24R9Model.mapSingleExplicit "（八）图书馆、档案馆、纪念馆、博物馆、美术馆、文化馆等为陈列或者保存版本的需要，复制本馆收藏的作品" [.art24_r9]

@[norm_projection] def cownArt24R9Projection : LegalModel.EnumerationProjection cownArt24R9Model :=
  cownArt24R9Mapping.statement .exemption "图书馆、档案馆、纪念馆、博物馆、美术馆、文化馆等"
    (decode := cownArt24R9Mapping.decodeExact "可以不经著作权人许可，不向其支付报酬（为陈列或者保存版本的需要，复制本馆收藏的作品）"
      "（八）图书馆、档案馆、纪念馆、博物馆、美术馆、文化馆等为陈列或者保存版本的需要，复制本馆收藏的作品")
    (prerequisites := ["为陈列或者保存版本的需要", "复制本馆收藏的作品"])

@[legal_model] def cownArt24R10Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1.9"
    "（九）免费表演已经发表的作品，该表演未向公众收取费用，也未向表演者支付报酬，且不以营利为目的；").literalModel
    "第24条第1款规定：表演者——可以不经著作权人许可，不向其支付报酬（免费表演已经发表的作品）。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r10]

@[legal_model] def cownArt24R10Mapping : LegalModel.EnumerationMapping cownArt24R10Model :=
  cownArt24R10Model.mapSingleExplicit "（九）免费表演已经发表的作品，该表演未向公众收取费用，也未向表演者支付报酬，且不以营利为目的" [.art24_r10]

@[norm_projection] def cownArt24R10Projection : LegalModel.EnumerationProjection cownArt24R10Model :=
  cownArt24R10Mapping.statement .exemption "表演者"
    (decode := cownArt24R10Mapping.decodeExact "可以不经著作权人许可，不向其支付报酬（免费表演已经发表的作品）"
      "（九）免费表演已经发表的作品，该表演未向公众收取费用，也未向表演者支付报酬，且不以营利为目的")
    (prerequisites := ["免费表演已经发表的作品", "该表演未向公众收取费用", "未向表演者支付报酬", "不以营利为目的"])

@[legal_model] def cownArt24R11Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1.10"
    "（十）对设置或者陈列在公共场所的艺术作品进行临摹、绘画、摄影、录像；").literalModel
    "第24条第1款规定：使用作品的人——可以不经著作权人许可，不向其支付报酬（对设置或者陈列在公共场所的艺术作品进行临摹、绘画、摄影、录像）。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r11]

@[legal_model] def cownArt24R11Mapping : LegalModel.EnumerationMapping cownArt24R11Model :=
  cownArt24R11Model.mapSingleExplicit "（十）对设置或者陈列在公共场所的艺术作品进行临摹、绘画、摄影、录像" [.art24_r11]

@[norm_projection] def cownArt24R11Projection : LegalModel.EnumerationProjection cownArt24R11Model :=
  cownArt24R11Mapping.statement .exemption "使用作品的人"
    (decode := cownArt24R11Mapping.decodeExact "可以不经著作权人许可，不向其支付报酬（对设置或者陈列在公共场所的艺术作品进行临摹、绘画、摄影、录像）"
      "（十）对设置或者陈列在公共场所的艺术作品进行临摹、绘画、摄影、录像")
    (prerequisites := ["对设置或者陈列在公共场所的艺术作品进行临摹、绘画、摄影、录像"])

@[legal_model] def cownArt24R12Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1.11"
    "（十一）将中国公民、法人或者非法人组织已经发表的以国家通用语言文字创作的作品翻译成少数民族语言文字作品在国内出版发行；").literalModel
    "第24条第1款规定：翻译者——可以不经著作权人许可，不向其支付报酬（将中国公民、法人或者非法人组织已经发表的以国家通用语言文字创作的作品翻译成少数民族语言文字作品在国内出版发行）。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r12]

@[legal_model] def cownArt24R12Mapping : LegalModel.EnumerationMapping cownArt24R12Model :=
  cownArt24R12Model.mapSingleExplicit "（十一）将中国公民、法人或者非法人组织已经发表的以国家通用语言文字创作的作品翻译成少数民族语言文字作品在国内出版发行" [.art24_r12]

@[norm_projection] def cownArt24R12Projection : LegalModel.EnumerationProjection cownArt24R12Model :=
  cownArt24R12Mapping.statement .exemption "翻译者"
    (decode := cownArt24R12Mapping.decodeExact "可以不经著作权人许可，不向其支付报酬（将中国公民、法人或者非法人组织已经发表的以国家通用语言文字创作的作品翻译成少数民族语言文字作品在国内出版发行）"
      "（十一）将中国公民、法人或者非法人组织已经发表的以国家通用语言文字创作的作品翻译成少数民族语言文字作品在国内出版发行")
    (prerequisites := ["将中国公民、法人或者非法人组织已经发表的以国家通用语言文字创作的作品翻译成少数民族语言文字作品", "在国内出版发行"])

@[legal_model] def cownArt24R13Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1.12"
    "（十二）以阅读障碍者能够感知的无障碍方式向其提供已经发表的作品；").literalModel
    "第24条第1款规定：提供无障碍方式的人——可以不经著作权人许可，不向其支付报酬（以阅读障碍者能够感知的无障碍方式向其提供已经发表的作品）。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r13]

@[legal_model] def cownArt24R13Mapping : LegalModel.EnumerationMapping cownArt24R13Model :=
  cownArt24R13Model.mapSingleExplicit "（十二）以阅读障碍者能够感知的无障碍方式向其提供已经发表的作品" [.art24_r13]

@[norm_projection] def cownArt24R13Projection : LegalModel.EnumerationProjection cownArt24R13Model :=
  cownArt24R13Mapping.statement .exemption "提供无障碍方式的人"
    (decode := cownArt24R13Mapping.decodeExact "可以不经著作权人许可，不向其支付报酬（以阅读障碍者能够感知的无障碍方式向其提供已经发表的作品）"
      "（十二）以阅读障碍者能够感知的无障碍方式向其提供已经发表的作品")
    (prerequisites := ["以阅读障碍者能够感知的无障碍方式向其提供已经发表的作品"])

@[legal_model] def cownArt24R14Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "1.13"
    "（十三）法律、行政法规规定的其他情形。").literalModel
    "第24条第1款规定：使用作品的人——可以不经著作权人许可，不向其支付报酬（法律、行政法规规定的其他情形）。"
    "仅核对第24条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r14]

@[legal_model] def cownArt24R14Mapping : LegalModel.EnumerationMapping cownArt24R14Model :=
  cownArt24R14Model.mapSingleExplicit "（十三）法律、行政法规规定的其他情形" [.art24_r14]

@[norm_projection] def cownArt24R14Projection : LegalModel.EnumerationProjection cownArt24R14Model :=
  cownArt24R14Mapping.statement .exemption "使用作品的人"
    (decode := cownArt24R14Mapping.decodeExact "可以不经著作权人许可，不向其支付报酬（法律、行政法规规定的其他情形）"
      "（十三）法律、行政法规规定的其他情形")
    (prerequisites := ["法律、行政法规规定的其他情形"])

@[legal_model] def cownArt24R15Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 24 "2"
    "前款规定适用于对与著作权有关的权利的限制。").literalModel
    "第24条第2款规定：与著作权有关的权利人——前款规定适用于对与著作权有关的权利的限制。"
    "仅核对第24条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art24_r15]

@[legal_model] def cownArt24R15Mapping : LegalModel.EnumerationMapping cownArt24R15Model :=
  cownArt24R15Model.mapSingleExplicit "前款规定适用于对与著作权有关的权利的限制" [.art24_r15]

@[norm_projection] def cownArt24R15Projection : LegalModel.EnumerationProjection cownArt24R15Model :=
  cownArt24R15Mapping.statement .other "与著作权有关的权利人"
    (decode := cownArt24R15Mapping.decodeExact "前款规定适用于对与著作权有关的权利的限制"
      "前款规定适用于对与著作权有关的权利的限制")
    (prerequisites := ["前款规定的情形"])

@[legal_model] def cownArt42R0Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 42 "1"
    "录音录像制作者使用他人作品制作录音录像制品，应当取得著作权人许可，并支付报酬。").literalModel
    "第42条第1款规定：录音录像制作者——取得著作权人许可，并支付报酬。"
    "仅核对第42条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art42_r0]

@[legal_model] def cownArt42R0Mapping : LegalModel.EnumerationMapping cownArt42R0Model :=
  cownArt42R0Model.mapSingleExplicit "录音录像制作者使用他人作品制作录音录像制品，应当取得著作权人许可，并支付报酬" [.art42_r0]

@[norm_projection] def cownArt42R0Projection : LegalModel.EnumerationProjection cownArt42R0Model :=
  cownArt42R0Mapping.statement .duty "录音录像制作者"
    (decode := cownArt42R0Mapping.decodeExact "取得著作权人许可，并支付报酬"
      "录音录像制作者使用他人作品制作录音录像制品，应当取得著作权人许可，并支付报酬")
    (prerequisites := ["使用他人作品制作录音录像制品"])

@[legal_model] def cownArt42R1Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 42 "2"
    "录音制作者使用他人已经合法录制为录音制品的音乐作品制作录音制品，可以不经著作权人许可，但应当按照规定支付报酬；著作权人声明不许使用的不得使用。").literalModel
    "第42条第2款规定：录音制作者——可以不经著作权人许可，但应当按照规定支付报酬。"
    "仅核对第42条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art42_r1]

@[legal_model] def cownArt42R1Mapping : LegalModel.EnumerationMapping cownArt42R1Model :=
  cownArt42R1Model.mapSingleExplicit "录音制作者使用他人已经合法录制为录音制品的音乐作品制作录音制品，可以不经著作权人许可，但应当按照规定支付报酬；著作权人声明不许使用的不得使用"
  [.art42_r1]

@[norm_projection] def cownArt42R1Projection : LegalModel.EnumerationProjection cownArt42R1Model :=
  cownArt42R1Mapping.statement .permission "录音制作者"
    (decode := cownArt42R1Mapping.decodeExact "可以不经著作权人许可，但应当按照规定支付报酬"
      "录音制作者使用他人已经合法录制为录音制品的音乐作品制作录音制品，可以不经著作权人许可，但应当按照规定支付报酬；著作权人声明不许使用的不得使用")
    (prerequisites := ["使用他人已经合法录制为录音制品的音乐作品制作录音制品"])
    (exceptions := ["著作权人声明不许使用的不得使用"])

@[legal_model] def cownArt46R0Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 46 "1"
    "广播电台、电视台播放他人未发表的作品，应当取得著作权人许可，并支付报酬。").literalModel
    "第46条第1款：广播电台、电视台播放他人未发表的作品，应当取得著作权人许可，并支付报酬。"
    "限广播电台、电视台播放他人未发表作品情形，须同时取得著作权人许可并支付报酬；不替代具体个案事实核定，许可与付酬义务的独立核验见 broadcast 与 broadcast_fee。"
    [.art46_r0]

@[legal_model] def cownArt46R0Mapping : LegalModel.EnumerationMapping cownArt46R0Model :=
  cownArt46R0Model.mapSingleExplicit "广播电台、电视台播放他人未发表的作品，应当取得著作权人许可，并支付报酬" [.art46_r0]

@[norm_projection] def cownArt46R0Projection : LegalModel.EnumerationProjection cownArt46R0Model :=
  cownArt46R0Mapping.statement .duty "广播电台、电视台"
    (decode := cownArt46R0Mapping.decodeExact "取得著作权人许可，并支付报酬"
      "广播电台、电视台播放他人未发表的作品，应当取得著作权人许可，并支付报酬")
    (prerequisites := ["播放他人未发表的作品"])

@[legal_model] def cownArt46R1Model : LegalModel (List CopyrightOwnershipNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 46 "2"
    "广播电台、电视台播放他人已发表的作品，可以不经著作权人许可，但应当按照规定支付报酬。").literalModel
    "第46条第2款：广播电台、电视台播放他人已发表的作品，可以不经著作权人许可，但仍应当按照规定支付报酬（仅免除许可，不免除付酬义务）。"
    "限广播电台、电视台播放他人已发表作品情形；上游抽取将该款归类为 .permission 以对齐免许可授权，但按规定支付报酬义务仍然有效，需区分许可与付酬两项后果时应直接指向 broadcast 及 broadcast_fee 第二分量，勿仅按 .duty 筛选而漏掉付酬义务。"
    [.art46_r1]

@[legal_model] def cownArt46R1Mapping : LegalModel.EnumerationMapping cownArt46R1Model :=
  cownArt46R1Model.mapSingleExplicit "广播电台、电视台播放他人已发表的作品，可以不经著作权人许可，但应当按照规定支付报酬" [.art46_r1]

@[norm_projection] def cownArt46R1Projection : LegalModel.EnumerationProjection cownArt46R1Model :=
  cownArt46R1Mapping.statement .permission "广播电台、电视台"
    (decode := cownArt46R1Mapping.decodeExact "可以不经著作权人许可，但应当按照规定支付报酬"
      "广播电台、电视台播放他人已发表的作品，可以不经著作权人许可，但应当按照规定支付报酬")
    (prerequisites := ["播放他人已发表的作品"])

end CnLaw.Semantics.CopyrightOwnership
