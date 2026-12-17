import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Succession.Basic

/-!
# 数份遗嘱中哪一项处分在后

《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）
第 1142 条第 3 款。https://www.court.gov.cn/zixun/xiangqing/233181.html

逐项检验一份候选处分是否严格晚于其余与之抵触的处分。先查效力、撤回、
变更和抵触范围，再用已认定的设立顺序。落款同日既可能查清先后，也可能
仍待查。Basic 中的日期比较及一期修法设想保留原义，均不替代事实认定。
-/

namespace CnLaw.Semantics.WillPriority
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Succession (FormalWill dateLater)

/-- 与候选处分对照的另一份遗嘱中的一项处分。
operative 表示经效力、撤回和变更审查后仍可参与比较。
conflicts 表示争议部分无法并存，不以受益人姓名是否相同推定。
order 比较候选与该项的设立先后，gt 表示候选较晚，lt 表示较早，
eq 仅用于已查明确属同时，未能证明先后用 none。 -/
@[legal_model] structure Rival where
  operative : FactStatus
  conflicts : FactStatus
  order : Option Ordering
  deriving DecidableEq, Repr

/-- applies 表示有须比较的抵触处分。strictlyLast 表示可据本款严格在后而优先。
第二项为否时须结合第一项阅读，不推定无效、法定继承、均分或其他分配结果。 -/
@[legal_model] structure Assessment where
  applies : FactStatus
  strictlyLast : FactStatus
  deriving DecidableEq, Repr

/-- 比较须有至少一项实际抵触。对每一项潜在抵触，须能排除其参与比较，
或者已证明候选在其后。一项后来但已撤回的处分不妨碍其他项排序。 -/
@[legal_model] def priority : LegalModel (FactStatus → List Rival → Assessment) :=
  ⟨{ source := {
       provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 1142, "3"⟩
       quotation := "立有数份遗嘱，内容相抵触的，以最后的遗嘱为准。" }
     methods := [.literal, .systematic]
     conclusion := "对同一抵触部分，须确有数份可比较的遗嘱，且候选处分晚于其余相抵触的处分，方能依本款确认其在后。"
     scopeNote := "只检验严格在后的根据。无从排序时不裁断真实意思、证明责任后果或遗产归属。"
     assumptions := ["逐一检验同一遗嘱人的同一争议部分，列全其他相关处分，排除自身，顺序证据相互一致。"]
     externalFacts := ["各项处分是否仍可参与比较、是否抵触，以及依据全部证据认定的设立顺序。"] },
   fun active rivals =>
     let relevant := fun r : Rival => r.operative.and r.conflicts
     let applies := active.and (rivals.foldr (fun r rest => (relevant r).or rest) .negated)
     let passes := fun r : Rival =>
       (relevant r).not.or (match r.order with
         | none => .undetermined
         | some ord => FactStatus.ofBool (ord == .gt))
     ⟨applies, applies.and (FactStatus.all (rivals.map passes))⟩⟩

/-- 必须有另一份仍可参与比较、且内容确实抵触的处分。 -/
theorem applies_iff (active : FactStatus) (rs : List Rival) :
    (priority.expected active rs).applies = .established ↔
      active = .established ∧ ∃ r ∈ rs, r.operative = .established ∧ r.conflicts = .established := by
  have disj (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp only [priority, FactStatus.and_eq_established_iff]
  apply and_congr_right
  intro _
  induction rs with
  | nil => simp
  | cons r rs ih => simp only [List.foldr_cons, disj, FactStatus.and_eq_established_iff,
      ih, List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- 未排除的每项都需有严格在后证据。另一项效力或抵触待核且先后不明时，
不能凭候选已晚于某一份就选定它。 -/
theorem strictly_last_iff (active : FactStatus) (rs : List Rival) :
    (priority.expected active rs).strictlyLast = .established ↔
      (priority.expected active rs).applies = .established ∧
      ∀ r ∈ rs, r.operative = .negated ∨ r.conflicts = .negated ∨ r.order = some .gt := by
  have pass (r : Rival) :
      (r.operative.and r.conflicts).not.or (match r.order with
        | none => .undetermined
        | some ord => FactStatus.ofBool (ord == .gt)) = .established ↔
      r.operative = .negated ∨ r.conflicts = .negated ∨ r.order = some .gt := by
    rcases r with ⟨o, c, _ | ord⟩
    · cases o <;> cases c <;> decide
    · cases o <;> cases c <;> cases ord <;> decide
  simp only [priority, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff,
    List.forall_mem_map, pass]

/-- 一份遗嘱或空清单不发生本款的优先比较。 -/
theorem no_rival (active : FactStatus) :
    priority.expected active [] = ⟨.negated, .negated⟩ := by cases active <;> rfl

/-- 仅有一处已核实的抵触时，未查明顺序与确属同时给出不同记录。 -/
theorem pair_order (ord : Option Ordering) :
    priority.expected .established [⟨.established, .established, ord⟩] =
      ⟨.established, match ord with
        | none => .undetermined
        | some .gt => .established
        | _ => .negated⟩ := by
  rcases ord with _ | o
  · rfl
  · cases o <;> rfl

/-- 同一对遗嘱按相反方向核查时，不可能双方都严格在后。 -/
theorem strict_priority_asymmetric (a b conflict : FactStatus) (ord : Option Ordering) :
    (priority.expected a [⟨b, conflict, ord⟩]).strictlyLast = .established →
    (priority.expected b [⟨a, conflict, ord.map Ordering.swap⟩]).strictlyLast ≠ .established := by
  simp only [strictly_last_iff, applies_iff, List.mem_singleton, forall_eq, exists_eq_left]
  rintro ⟨⟨rfl, rfl, rfl⟩, h⟩
  simp at h
  subst ord
  decide

/-- 自书遗嘱的日期入口。仅在落款日期已核为实际设立日时使用。
同日以另经认定的顺序为准；异日的顺序与另行提供的认定相矛盾时退回待核。
日期本身待查时直接给 priority 提供据全案证据认定的顺序或 none。 -/
@[legal_model] def datedRival :
    LegalModel (FormalWill → FormalWill → FactStatus → FactStatus → Option Ordering → Rival) :=
  ⟨{ source := priority.reading.source
     methods := [.literal, .systematic]
     conclusion := "自书遗嘱注明的年月日相同，不能仅凭日期确定设立先后。同日仍可用其他证据确定顺序。"
     scopeNote := "仅将已核实的日期与另行认定的先后对照。不凭遗嘱编号、受益人或举证顺序排序。"
     supporting := [{
       source := { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 1134, "1"⟩
                   quotation := "自书遗嘱由遗嘱人亲笔书写，签名，注明年、月、日。" }
       role := .relatedProvision
       scopeNote := "第1134条只说明自书遗嘱的日期记载要求，形式要件另审。" }]
     assumptions := ["日期冲突时不选取相互矛盾的两项认定中的任一项。"]
     externalFacts := ["同一遗嘱人的两份自书遗嘱的实际设立日期，以及有无另行查明的顺序。"] },
   fun a b operative conflicts evidence =>
     let order := if dateLater a.date b.date then some Ordering.gt
                  else if dateLater b.date a.date then some Ordering.lt
                  else none
     let checked := match order, evidence with
       | none, e => e
       | d, none => d
       | some d, some e => if d = e then some d else none
     ⟨operative, conflicts, checked⟩⟩

/-- 同日的两项有效抵触处分，先后取决于另经查明的顺序。 -/
theorem same_date_evidence (a b : FormalWill) (same : a.date = b.date) (e : Option Ordering) :
    priority.expected .established [datedRival.expected a b .established .established e] =
      ⟨.established, match e with
        | none => .undetermined
        | some .gt => .established
        | _ => .negated⟩ := by
  simpa only [datedRival, same, show dateLater b.date b.date = false by simp [dateLater],
    Bool.false_eq_true, ite_false] using pair_order e

/-- 已核实候选的设立日更晚。无相反认定时可定先后，有冲突时重新查证。 -/
theorem later_date_check (a b : FormalWill) (later : dateLater a.date b.date = true) :
    (priority.expected .established [datedRival.expected a b .established .established none]).strictlyLast =
      .established ∧
    (priority.expected .established [datedRival.expected a b .established .established (some .gt)]).strictlyLast =
      .established ∧
    (priority.expected .established [datedRival.expected a b .established .established (some .lt)]).strictlyLast =
      .undetermined ∧
    (priority.expected .established [datedRival.expected a b .established .established (some .eq)]).strictlyLast =
      .undetermined := by
  simp only [datedRival, later, ite_true]
  decide

/-- 对方设立日在后且无其他顺序认定，候选不享有严格在后优先。 -/
theorem earlier_date (a b : FormalWill) (notLater : dateLater a.date b.date = false)
    (earlier : dateLater b.date a.date = true) :
    priority.expected .established [datedRival.expected a b .established .established none] =
      ⟨.established, .negated⟩ := by
  simp only [datedRival, notLater, earlier, Bool.false_eq_true, ite_false, ite_true]
  rfl

-- 逐条锁定法源，防止切换相邻条文后计算本身仍通过。
example : priority.provision = ⟨.registered "cn_03_001", "2020-05-28", .ordinary 1142, "3"⟩ ∧
    datedRival.supporting.map (·.provision) =
      [⟨.registered "cn_03_001", "2020-05-28", .ordinary 1134, "1"⟩] := by decide

/-- 已撤回的项目或互不抵触的项目可单独剔除，不改变其他项目的核验结果。 -/
theorem irrelevant_item (a : FactStatus) (r : Rival) (rs : List Rival)
    (h : r.operative = .negated ∨ r.conflicts = .negated) :
    priority.expected a (r :: rs) = priority.expected a rs := by
  have hn : r.operative.and r.conflicts = .negated := by
    rcases r with ⟨o, c, t⟩
    cases o <;> cases c <;> simp_all [FactStatus.and]
  have skip (x : FactStatus) : FactStatus.negated.or x = x := by cases x <;> rfl
  have clear (x : FactStatus) : FactStatus.negated.not.or x = .established := rfl
  simp only [priority, List.foldr_cons, List.map_cons, FactStatus.all, hn, skip, clear,
    FactStatus.established_and]

/-- 比较依据来自设立顺序，输入列表的排列不影响结果，包括事实待核的情况。 -/
theorem permutation (active : FactStatus) {xs ys : List Rival} (h : xs.Perm ys) :
    priority.expected active xs = priority.expected active ys := by
  have disj (a b c : FactStatus) : b.or (a.or c) = a.or (b.or c) := by
    cases a <;> cases b <;> cases c <;> rfl
  have conj (a b c : FactStatus) : b.and (a.and c) = a.and (b.and c) := by
    cases a <;> cases b <;> cases c <;> rfl
  have all_perm {l m : List FactStatus} (p : l.Perm m) : FactStatus.all l = FactStatus.all m := by
    induction p with
    | nil => rfl
    | cons x _ ih => simp only [FactStatus.all, ih]
    | swap x y l => exact conj x y (FactStatus.all l)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have any_perm := h.foldr_eq'
    (f := fun r s => (r.operative.and r.conflicts).or s)
    (fun _ _ _ _ _ => disj _ _ _) .negated
  simp only [priority, any_perm]
  rw [all_perm (h.map _)]

/-- 同一项财产另有第三份在后的抵触处分时，仅晚于第二份不够。
第三份是否已撤回待核时保留不确定性；已撤回时排除这一障碍。 -/
theorem third_will (operative : FactStatus) :
    priority.expected .established
        [⟨.established, .established, some .gt⟩, ⟨operative, .established, some .lt⟩] =
      ⟨.established, operative.not⟩ := by
  cases operative <;> rfl

end CnLaw.Semantics.WillPriority
