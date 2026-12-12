import Init

/-!
《住房公积金管理条例》2026 年第三次修订，第 19、20、40 条（2026-09-20 起）。
https://xzfg.moj.gov.cn/front/law/detail?LawID=1822
建金〔2018〕45 号第四项（生产经营困难企业授权审批）
https://www.beijing.gov.cn/zhengce/zhengcefagui/201905/t20190522_61163.html

一次判断限同一单位、当月同一申请事项及其覆盖的全额。审核指内部通过后的审核，
批准指审核后对该事项的当期有效决定。授权、困难、日历和实际应缴额由外部核定。
-/
namespace CnLaw.Semantics.HousingProvidentRelief

inductive Decision where
  | noApproval
  | committee
  | centre (validDelegation : Bool)
  deriving DecidableEq

structure Application where
  hardship : Bool
  congressPassed : Bool
  unionPassed : Bool
  reviewed : Bool
  decision : Decision

def approved (a : Application) : Bool :=
  a.hardship && (a.congressPassed || a.unionPassed) && a.reviewed &&
    match a.decision with
    | .committee => true
    | .centre delegated => delegated
    | .noApproval => false

theorem approved_iff (a : Application) :
    approved a = true ↔ a.hardship = true ∧
      (a.congressPassed = true ∨ a.unionPassed = true) ∧ a.reviewed = true ∧
      (a.decision = .committee ∨ a.decision = .centre true) := by
  cases a with
  | mk h c u r d =>
    cases d <;> simp [approved, and_assoc]

/-- 分为单位。降比后核定额及减额均为正，缓缴覆盖原额。 -/
inductive Request where
  | reduce (reduced discount : Nat) (positive : 0 < reduced) (lower : 0 < discount)
  | defer (ordinary : Nat) (positive : 0 < ordinary)

def ordinaryDue : Request → Nat
  | .reduce n d _ _ => n + d
  | .defer n _ => n

/-- 只判断本期到期额，缓缴的后续补缴义务不因此消灭。 -/
def due (a : Application) (q : Request) : Nat :=
  if approved a then
    match q with
    | .reduce n _ _ _ => n
    | .defer .. => 0
  else ordinaryDue q

theorem review_alone (q : Request) :
    due ⟨true, false, true, true, .noApproval⟩ q = ordinaryDue q := rfl

theorem delegated_deferral (n : Nat) (hn : 0 < n) :
    due ⟨true, false, true, true, .centre true⟩ (.defer n hn) = 0 := rfl

theorem unauthorized_centre (a : Application) (q : Request)
    (h : a.decision = .centre false) : due a q = ordinaryDue q := by
  simp [due, approved, h]

theorem reduction_bounds (a : Application) (n d : Nat) (hn : 0 < n) (hd : 0 < d) :
    0 < due a (.reduce n d hn hd) ∧
    (due a (.reduce n d hn hd) < n + d ↔ approved a = true) := by
  cases h : approved a <;> simp [due, h, ordinaryDue, hd, hn] <;> omega

theorem deferral_iff (a : Application) (n : Nat) (hn : 0 < n) :
    due a (.defer n hn) = 0 ↔ approved a = true := by
  cases h : approved a <;> simp [due, h, ordinaryDue, Nat.ne_of_gt hn]

/-- 已发出的有效责令针对同一笔欠缴，末日仍在限期内。 -/
inductive Order where
  | absent
  | issued (elapsed limit : Nat)

inductive Stage where
  | noCurrentShortfall
  | mustOrder
  | awaitingCompliance
  | mayApply
  deriving DecidableEq, Repr

/-- days 为发薪起算的核定日数，paid 为截至观察日累计汇缴金额（分）。
仅给出第 40 条的程序阶段，不评价其他申请条件或既往迟延责任。 -/
def stage (days required paid : Nat) (order : Order) : Stage :=
  if days ≤ 5 ∨ required ≤ paid then .noCurrentShortfall
  else match order with
    | .absent => .mustOrder
    | .issued elapsed limit => if elapsed ≤ limit then .awaitingCompliance else .mayApply

theorem order_iff (days required paid : Nat) (o : Order) :
    stage days required paid o = .mustOrder ↔
      5 < days ∧ paid < required ∧ o = .absent := by
  cases o <;> simp [stage] <;> split <;> simp_all <;> first | omega | split <;> decide

theorem no_application_without_order (days required paid : Nat) :
    stage days required paid .absent ≠ .mayApply := by
  unfold stage
  split <;> decide

theorem fifth_day (required paid : Nat) :
    stage 5 required paid .absent = .noCurrentShortfall := by simp [stage]

theorem sixth_day_review_only (q : Request) (paid : Nat) (h : paid < ordinaryDue q) :
    stage 6 (due ⟨true, false, true, true, .noApproval⟩ q) paid .absent = .mustOrder :=
  (order_iff ..).2 ⟨by decide, h, rfl⟩

theorem last_order_day (days required paid limit : Nat)
    (late : 5 < days) (short : paid < required) :
    stage days required paid (.issued limit limit) = .awaitingCompliance := by
  simp [stage, Nat.not_le.mpr late, Nat.not_le.mpr short]

theorem application_iff (days required paid elapsed limit : Nat) :
    stage days required paid (.issued elapsed limit) = .mayApply ↔
      5 < days ∧ paid < required ∧ limit < elapsed := by
  simp [stage]
  split <;> simp_all <;> omega

theorem cured (days required paid : Nat) (o : Order) (h : required ≤ paid) :
    stage days required paid o = .noCurrentShortfall := by simp [stage, h]

def demoOutput : IO Unit := do
  let amount := due ⟨true, false, true, true, .noApproval⟩ (.defer 10000 (by decide))
  IO.println s!"住房公积金（仅审核，未缴）第5日 {repr (stage 5 amount 0 .absent)}，第6日 {repr (stage 6 amount 0 .absent)}"

end CnLaw.Semantics.HousingProvidentRelief
