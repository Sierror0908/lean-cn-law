import Init.Omega

/-!
# 《民法典》第278条：业主共同决定的数量门槛

本模块仅核验第278条第2款的参与和同意比例，不认定决议整体合法有效。
输入须由外部依法确认：业主资格及去重、专有部分面积及其总和、有效参与、
同意票效力、事项分类，以及适用第278条的一般共同决定程序。
面积按同一精确整数单位输入，可以统一扩大单位分母，不能先将面积或比例舍入。
人数不能以房屋套数或通知送达数机械替代；未投同意票的有效参与者仍留在参与分母中。

第278条第1款第（六）至（八）项使用较高同意门槛，其余各项使用普通同意门槛。
不覆盖第279条住宅改经营性用房的利害关系业主一致同意、第281条紧急维修程序，
也不判断召集、通知、代理、表决程序、地方规定或少数业主权益是否满足法律要求。
返回 `some true` 仅表示数字输入有效且本条数量门槛满足；`none` 表示数字输入无效。
事实或法律前提尚未确认时不得调用本模块作为决议效力判断。
这些证明核验现行规则的实现，不主张存在立法缺陷或提出修法方案。
-/

namespace CnLaw.Semantics.OwnersVoting

/-- 一个维度的已确认总量、有效参与量、同意量；用于面积或依法计数的业主人数。 -/
structure Measure where
  total : Nat
  participating : Nat
  approving : Nat
  deriving DecidableEq, Repr

/-- 总量必须为正，同意者属于参与者，参与者属于全体。 -/
abbrev Measure.Valid (m : Measure) : Prop :=
  0 < m.total ∧ m.approving ≤ m.participating ∧ m.participating ≤ m.total

/-- 三倍参与量至少为二倍总量：精确表达三分之二以上，不使用整数除法。 -/
abbrev Measure.HasQuorum (m : Measure) : Prop :=
  2 * m.total ≤ 3 * m.participating

/-- 普通事项要求同意量严格超过参与量的一半。 -/
abbrev Measure.OrdinaryConsent (m : Measure) : Prop :=
  m.participating < 2 * m.approving

/-- 第（六）至（八）项要求同意量达到参与量的四分之三。 -/
abbrev Measure.EnhancedConsent (m : Measure) : Prop :=
  3 * m.participating ≤ 4 * m.approving

structure Ballot where
  /-- 全体、参与、同意业主的专有部分面积之和；总面积不另加共有部分面积。 -/
  area : Measure
  owners : Measure
  deriving DecidableEq, Repr

abbrev Ballot.Valid (b : Ballot) : Prop := b.area.Valid ∧ b.owners.Valid

abbrev Ballot.HasQuorum (b : Ballot) : Prop :=
  b.area.HasQuorum ∧ b.owners.HasQuorum

inductive ConsentKind where
  | ordinary
  | enhanced
  deriving DecidableEq, Repr

/-- 面积和人数均须达到相应同意门槛，不能择一。 -/
abbrev Ballot.HasConsent (kind : ConsentKind) (b : Ballot) : Prop :=
  if kind = .ordinary then
    b.area.OrdinaryConsent ∧ b.owners.OrdinaryConsent
  else
    b.area.EnhancedConsent ∧ b.owners.EnhancedConsent

/-- 输入有效性、双参与门槛、双同意门槛同时满足。 -/
abbrev MeetsThresholds (kind : ConsentKind) (b : Ballot) : Prop :=
  b.Valid ∧ b.HasQuorum ∧ b.HasConsent kind

/-- 对应第278条第1款第（一）至（九）项；具体事项归类由外部法律判断提供。 -/
inductive Matter where
  | rulesOfProcedure
  | managementCovenant
  | ownersCommittee
  | propertyServiceProvider
  | useMaintenanceFunds
  | raiseMaintenanceFunds
  | rebuildBuildings
  | changeCommonUseOrBusiness
  | otherMajorMatters
  deriving DecidableEq, Repr

def Matter.consentKind : Matter → ConsentKind
  | .raiseMaintenanceFunds | .rebuildBuildings | .changeCommonUseOrBusiness => .enhanced
  | _ => .ordinary

/-- 无效数字输入不进入门槛判断；有效输入的布尔结果仅表示数量条件。 -/
def numericalResult (matter : Matter) (b : Ballot) : Option Bool :=
  if b.Valid then some (decide (b.HasQuorum ∧ b.HasConsent matter.consentKind)) else none

/-- 九类事项中恰有第（六）至（八）项采用较高同意门槛。 -/
theorem enhanced_matters_iff (matter : Matter) :
    matter.consentKind = .enhanced ↔
      matter = .raiseMaintenanceFunds ∨ matter = .rebuildBuildings ∨
        matter = .changeCommonUseOrBusiness := by
  cases matter <;> simp [Matter.consentKind]

/-- 数字结果为真，恰好对应有效输入下的全部数量条件。 -/
theorem numerical_result_true_iff (matter : Matter) (b : Ballot) :
    numericalResult matter b = some true ↔ MeetsThresholds matter.consentKind b := by
  simp [numericalResult, MeetsThresholds]

/-- 不合格输入被明确拒绝，而不是借零分母或超额计票判为通过。 -/
theorem invalid_input_returns_none (matter : Matter) (b : Ballot) (h : ¬ b.Valid) :
    numericalResult matter b = none := by
  simp [numericalResult, h]

/-- 结果缺失恰好对应至少一个数字输入条件未满足。 -/
theorem numerical_result_none_iff (matter : Matter) (b : Ballot) :
    numericalResult matter b = none ↔ ¬ b.Valid := by
  by_cases h : b.Valid <;> simp [numericalResult, h]

/-- 有效表决未达到双重参与或同意门槛时，返回明确的否定结果。 -/
theorem numerical_result_false_iff (matter : Matter) (b : Ballot) :
    numericalResult matter b = some false ↔
      b.Valid ∧ ¬ (b.HasQuorum ∧ b.HasConsent matter.consentKind) := by
  by_cases h : b.Valid <;> by_cases passed : b.HasQuorum ∧ b.HasConsent matter.consentKind <;>
    simp [numericalResult, h, passed] <;> assumption

/-- 正的总量和三分之二参与门槛共同保证参与量非零。 -/
theorem quorum_requires_positive_participation (m : Measure)
    (hv : m.Valid) (hq : m.HasQuorum) : 0 < m.participating := by
  simp only [Measure.Valid, Measure.HasQuorum] at *
  omega

/-- 两个维度的参与条件都不可省略。 -/
theorem acceptance_requires_both_quorums (kind : ConsentKind) (b : Ballot)
    (h : MeetsThresholds kind b) :
    2 * b.area.total ≤ 3 * b.area.participating ∧
      2 * b.owners.total ≤ 3 * b.owners.participating := by
  exact h.2.1

/-- 非零参与量下，四分之三以上必然严格过半。 -/
theorem enhanced_consent_implies_ordinary (m : Measure)
    (hp : 0 < m.participating) (h : m.EnhancedConsent) : m.OrdinaryConsent := by
  simp only [Measure.EnhancedConsent, Measure.OrdinaryConsent] at *
  omega

/-- 完整的较高数量门槛蕴含普通数量门槛；不改变事项本身的法律分类。 -/
theorem enhanced_thresholds_imply_ordinary (b : Ballot)
    (h : MeetsThresholds .enhanced b) : MeetsThresholds .ordinary b := by
  rcases h with ⟨hv, hq, hc⟩
  simp only [Ballot.HasConsent, reduceCtorEq, ↓reduceIte] at hc ⊢
  exact ⟨hv, hq,
    enhanced_consent_implies_ordinary b.area
      (quorum_requires_positive_participation b.area hv.1 hq.1) hc.1,
    enhanced_consent_implies_ordinary b.owners
      (quorum_requires_positive_participation b.owners hv.2 hq.2) hc.2⟩

/-- 只增加同意量、固定总量与参与量，并保持输入有效，不会失去已满足的门槛。 -/
theorem approvals_monotone (kind : ConsentKind) (before after : Ballot)
    (h : MeetsThresholds kind before) (hv : after.Valid)
    (haTotal : before.area.total = after.area.total)
    (hoTotal : before.owners.total = after.owners.total)
    (haPart : before.area.participating = after.area.participating)
    (hoPart : before.owners.participating = after.owners.participating)
    (haYes : before.area.approving ≤ after.area.approving)
    (hoYes : before.owners.approving ≤ after.owners.approving) :
    MeetsThresholds kind after := by
  rcases h with ⟨_, hq, hc⟩
  refine ⟨hv, ?_, ?_⟩
  · simp only [Ballot.HasQuorum, Measure.HasQuorum] at *
    omega
  · cases kind <;>
      simp only [Ballot.HasConsent, reduceCtorEq, ↓reduceIte,
        Measure.OrdinaryConsent, Measure.EnhancedConsent] at * <;> omega

/-- 在整倍数算例中，参与量恰为总量三分之二时包含等号。 -/
theorem quorum_includes_two_thirds (n yes : Nat) :
    (Measure.mk (3 * n) (2 * n) yes).HasQuorum := by
  simp only [Measure.HasQuorum]
  omega

/-- 普通同意门槛不包含恰好一半；即使参与门槛已满足也不能据此通过。 -/
theorem ordinary_excludes_one_half (total n : Nat) :
    ¬ (Measure.mk total (2 * n) n).OrdinaryConsent := by
  simp [Measure.OrdinaryConsent]

/-- 较高同意门槛包含恰好四分之三；有效性及参与门槛仍须另行满足。 -/
theorem enhanced_includes_three_quarters (total n : Nat) :
    (Measure.mk total (4 * n) (3 * n)).EnhancedConsent := by
  simp only [Measure.EnhancedConsent]
  omega

/-- 算例辅助：各计数业主的专有面积相同，每位恰占一个共同面积单位。 -/
def uniformBallot (total participating approving : Nat) : Ballot :=
  ⟨⟨total, participating, approving⟩, ⟨total, participating, approving⟩⟩

/-- 120位等面积业主，80位参与、45位同意：使用资金满足门槛，筹集资金不满足。 -/
theorem use_and_raise_funds_differ :
    numericalResult .useMaintenanceFunds (uniformBallot 120 80 45) = some true ∧
    numericalResult .raiseMaintenanceFunds (uniformBallot 120 80 45) = some false := by
  decide

/-- 80位参与时，普通门槛的40/41与较高门槛的59/60边界均逐票区分。 -/
theorem consent_boundary_examples :
    numericalResult .useMaintenanceFunds (uniformBallot 120 80 40) = some false ∧
    numericalResult .useMaintenanceFunds (uniformBallot 120 80 41) = some true ∧
    numericalResult .raiseMaintenanceFunds (uniformBallot 120 80 59) = some false ∧
    numericalResult .raiseMaintenanceFunds (uniformBallot 120 80 60) = some true := by
  decide

/-- 总量120时，79参与且全票同意仍失败；80参与且足额同意则刚好满足参与门槛。 -/
theorem participation_boundary_examples :
    numericalResult .raiseMaintenanceFunds (uniformBallot 120 79 79) = some false ∧
    numericalResult .raiseMaintenanceFunds (uniformBallot 120 80 60) = some true := by
  decide

/-- 误用全体总量作同意分母，会拒绝实际满足数量条件的表决。 -/
theorem total_denominator_rejects_eligible_votes :
    MeetsThresholds .ordinary (uniformBallot 120 80 45) ∧ ¬ (120 < 2 * 45) ∧
    MeetsThresholds .enhanced (uniformBallot 120 80 60) ∧ ¬ (3 * 120 ≤ 4 * 60) := by
  decide

/-- 仅人数达标不足以通过：面积参与不足或面积同意恰好一半均须拒绝。 -/
theorem owners_only_check_is_insufficient :
    numericalResult .useMaintenanceFunds ⟨⟨1200, 790, 450⟩, ⟨120, 80, 45⟩⟩ = some false ∧
    numericalResult .useMaintenanceFunds ⟨⟨1200, 800, 400⟩, ⟨120, 80, 45⟩⟩ = some false := by
  decide

/-- 仅面积达标同样不足以通过：人数参与不足或人数同意恰好一半均须拒绝。 -/
theorem area_only_check_is_insufficient :
    numericalResult .useMaintenanceFunds ⟨⟨1200, 800, 450⟩, ⟨120, 79, 45⟩⟩ = some false ∧
    numericalResult .useMaintenanceFunds ⟨⟨1200, 800, 450⟩, ⟨120, 80, 40⟩⟩ = some false := by
  decide

/-- 同意量不变而参与量增加可能失去多数；这是参与分母规则，不是立法漏洞。 -/
theorem increased_participation_can_change_result :
    numericalResult .useMaintenanceFunds (uniformBallot 120 80 45) = some true ∧
    numericalResult .useMaintenanceFunds (uniformBallot 120 100 45) = some false := by
  decide

/-- 空集合、超总量参与、超参与量同意不进入门槛判断。 -/
theorem invalid_input_examples :
    numericalResult .raiseMaintenanceFunds (uniformBallot 0 0 0) = none ∧
    numericalResult .useMaintenanceFunds (uniformBallot 120 121 121) = none ∧
    numericalResult .useMaintenanceFunds (uniformBallot 120 80 81) = none := by
  decide

end CnLaw.Semantics.OwnersVoting
