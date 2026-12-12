import CnLaw.Kernel.DatedReference

namespace CnLaw.Semantics.NssfHandover

/-! 全国社会保障基金境内投资管理办法（第117号令）第28、29、35、36、59条。
一次境内委托交接的已核事实。资格、充分理由、合同解释等由外部认定。 -/

/-- 第28条第4项仅适用于管理人。两个构造子的社保基金会判断标准不同。 -/
inductive Office where
  | manager (councilFindsReplacementBeneficial custodianFindsReplacementBeneficial
      councilConsents : Bool)
  | custodian (councilFindsRetirementWarranted : Bool)
  deriving Repr

structure Grounds where
  lostQualifications : Bool     -- 第25条或第33条
  institutionalEvent : Bool     -- 各第2项，含接管人接管资产等
  authorityFindsInability : Bool -- 任一有权机关有充分理由认定不能继续履职
  otherRuleOrContract : Bool    -- 对应兜底项
  overdueUnder52 : Bool         -- 违反第13条，经责令限期改正，逾期不改正
  deriving Repr

def Grounds.any (g : Grounds) : Bool :=
  g.lostQualifications || g.institutionalEvent || g.authorityFindsInability ||
    g.otherRuleOrContract || g.overdueUnder52

def mustRetire (o : Office) (g : Grounds) : Bool :=
  g.any || match o with
  | .manager council proposal consent => council || (proposal && consent)
  | .custodian council => council

/-- 同一继任者。履职阶段包含已确定这一前提。 -/
inductive Successor where
  | undetermined | designated | serving
  deriving DecidableEq, Repr

/-- 本次聘任的备案事实，第三项涵盖全部相关金融监管机构。 -/
structure Filings where
  finance : Bool
  humanResources : Bool
  regulators : Bool
  deriving Repr

structure Result where
  groundRequiresRetirement : Bool
  appointmentPending : Bool
  retirementPointReached : Bool
  filingPending : Bool
  deriving Repr

/-- 第29、36条。另行进入更换或退任程序也可启动交接（如第57条）。
未确定继任者时不计入任何声称针对该聘任的备案。 -/
def assess (day : DatedReference.Day) (o : Office) (g : Grounds)
    (changeUnderway : Bool) (s : Successor) (f : Filings) : Option Result :=
  if day < 20270101 then none else
    let required := mustRetire o g
    let active := required || changeUnderway
    let filed := s != .undetermined && f.finance && f.humanResources && f.regulators
    some ⟨required, active && s == .undetermined, active && s == .serving, active && !filed⟩

theorem outside_iff (d o g c s f) :
    assess d o g c s f = none ↔ d < 20270101 := by
  unfold assess
  split <;> simp_all

theorem common_iff (g : Grounds) :
    g.any = true ↔ g.lostQualifications ∨ g.institutionalEvent ∨
      g.authorityFindsInability ∨ g.otherRuleOrContract ∨ g.overdueUnder52 := by
  simp [Grounds.any, or_assoc]

theorem manager_iff (g a b c) :
    mustRetire (.manager a b c) g = true ↔ g.any ∨ a ∨ (b ∧ c) := by
  simp [mustRetire]

theorem custodian_iff (g a) :
    mustRetire (.custodian a) g = true ↔ g.any ∨ a := by
  simp [mustRetire]

theorem consent_changes_iff (g a b) :
    mustRetire (.manager a b false) g ≠ mustRetire (.manager a b true) g ↔
      g.any = false ∧ a = false ∧ b = true := by
  unfold mustRetire
  cases g.any <;> cases a <;> cases b <;> decide

theorem no_consent (d g s f) (hd : 20270101 ≤ d) (hg : g.any = false) :
    assess d (.manager false true false) g false s f =
      some ⟨false, false, false, false⟩ := by
  simp [assess, Nat.not_lt_of_ge hd, mustRetire, hg]

theorem before_designation (d o g c f) (hd : 20270101 ≤ d)
    (h : mustRetire o g ∨ c = true) :
    assess d o g c .undetermined f = some ⟨mustRetire o g, true, false, true⟩ := by
  have ha := Bool.or_eq_true _ _ |>.mpr h
  simp [assess, Nat.not_lt_of_ge hd, ha]

theorem retirement_iff (d o g c s f) :
    (assess d o g c s f).map Result.retirementPointReached = some true ↔
      20270101 ≤ d ∧ (mustRetire o g ∨ c = true) ∧ s = .serving := by
  unfold assess
  split
  · rename_i h
    simp [Nat.not_le_of_lt h]
  · simp_all [Nat.not_lt]

theorem filing_pending_iff (d o g c s f) :
    (assess d o g c s f).map Result.filingPending = some true ↔
      20270101 ≤ d ∧ (mustRetire o g ∨ c = true) ∧
        (s = .undetermined ∨ f.finance = false ∨ f.humanResources = false ∨
          f.regulators = false) := by
  unfold assess
  split
  · rename_i h
    simp [Nat.not_le_of_lt h]
  · simp_all [Nat.not_lt, or_assoc]

/-- 同一交接从确定到履职，备案状态保持不变，原任退任节点随之改变。 -/
theorem transition (d o g c f) (hd : 20270101 ≤ d) (h : mustRetire o g ∨ c = true) :
    ∃ pending, assess d o g c .designated f =
        some ⟨mustRetire o g, false, false, pending⟩ ∧
      assess d o g c .serving f = some ⟨mustRetire o g, false, true, pending⟩ := by
  have ha := Bool.or_eq_true _ _ |>.mpr h
  simp [assess, Nat.not_lt_of_ge hd, ha, show (Successor.serving != .undetermined) = true by decide,
    show (Successor.designated != .undetermined) = true by decide]

theorem consent_transition (d g f) (hd : 20270101 ≤ d) :
    ∃ pending, assess d (.manager false true true) g false .designated f =
        some ⟨true, false, false, pending⟩ ∧
      assess d (.manager false true true) g false .serving f =
        some ⟨true, false, true, pending⟩ := by
  have h : mustRetire (.manager false true true) g = true := by simp [mustRetire]
  simpa only [h] using transition d (.manager false true true) g false f hd (.inl h)

theorem independent_change (d o g f) (hd : 20270101 ≤ d) (hg : mustRetire o g = false) :
    ∃ pending, assess d o g true .serving f = some ⟨false, false, true, pending⟩ := by
  obtain ⟨p, _, hs⟩ := transition d o g true f hd (.inr rfl)
  exact ⟨p, by simpa only [hg] using hs⟩

end CnLaw.Semantics.NssfHandover
