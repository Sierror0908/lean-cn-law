import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国人民防空法》2009-08-27 修正版
先查第22条结建义务和第48条违法不建，再查第49条七项行为、并罚与赔偿。
限于县级以上人民政府人民防空主管部门适用本法的条内判断。
三值事实保留未核定状态。金额为整数分，不决定个案处罚、减免或数行为合并。
-/

namespace CnLaw.Semantics.CivilAirDefense
open CnLaw CnLaw.Organization

@[legal_source] def art22 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_031", "2009-08-27", ⟨22, 0⟩, "1"⟩
  quotation := "城市新建民用建筑，按照国家有关规定修建战时可用于防空的地下室。"

/-- 城市、新建、民用建筑分别核定。最后一项指国家有关规定要求本项目结建。 -/
@[legal_model] structure Project where
  urban : FactStatus
  newlyBuilt : FactStatus
  civilBuilding : FactStatus
  requiredByRules : FactStatus

@[legal_model] def duty (p : Project) : FactStatus :=
  p.urban.and (p.newlyBuilt.and (p.civilBuilding.and p.requiredByRules))

@[legal_model] def construction : LegalModel (Project → FactStatus) :=
  ⟨{ source := art22
     methods := [.literal]
     conclusion := "城市、新建、民用限定建筑范围，按国家有关规定确定具体结建义务。"
     scopeNote := "只判断本条战时可用于防空的地下室修建义务。"
     externalFacts := ["项目属性及适用国家规定的结果，含是否依法获准易地建设。"] },
   duty⟩

/-- 任一限定缺证都不能仅据其余肯定事实确认义务。 -/
theorem duty_iff (p : Project) :
    construction.expected p = .established ↔ p.urban = .established ∧
      p.newlyBuilt = .established ∧ p.civilBuilding = .established ∧
      p.requiredByRules = .established := by
  simp only [construction, duty, FactStatus.and_eq_established_iff]

@[legal_source] def art48 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_031", "2009-08-27", ⟨48, 0⟩, "1"⟩
  quotation := "城市新建民用建筑，违反国家有关规定不修建战时可用于防空的地下室的，由县级以上人民政府人民防空主管部门对当事人给予警告，并责令限期修建，可以并处十万元以下的罚款。"

/-- 两种命令均须伴随警告，分别指限期修建和限期改正违法行为。 -/
@[legal_model] inductive Order where
  | build | correct
  deriving DecidableEq

/-- 第一项为警告和指定命令的共同触发状态，最后一项为本条下拟议并罚方案的适用状态。 -/
@[legal_model] structure Response where
  warningAndOrder : FactStatus
  order : Order
  plan : FactStatus
  deriving DecidableEq

/-- omitted 指不修建。none 表示决定不并罚，some 为拟罚金额（分）。 -/
@[legal_model] def omission (p : Project) (omitted : FactStatus) (fine : Option Nat) : Response :=
  let trigger := (duty p).and omitted
  ⟨trigger, .build, match fine with
    | none => trigger
    | some n => trigger.and (.ofBool (decide (0 < n ∧ n ≤ 10000000)))⟩

@[legal_model] def failureToBuild : LegalModel (Project → FactStatus → Option Nat → Response) :=
  ⟨{ source := art48
     methods := [.literal, .systematic]
     supporting := [⟨art22, .relatedProvision, "同版第22条确定结建义务。"⟩]
     conclusion := "负有义务而不建才触发警告及限期修建。可以并处允许不罚款，以下含本数。"
     scopeNote := "仅核本条构成与通常幅度，方案不成立不消除警告和命令。"
     assumptions := ["实际罚款以正整数分表示，零不充当不并罚，未设法定最低额。"]
     externalFacts := ["项目结建义务所涉事实及是否不修建。"] },
   omission⟩

private theorem confirmed (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 无论如何拟罚，违法不建才触发警告及限期修建。 -/
theorem build_order_iff (p : Project) (o : FactStatus) (f : Option Nat) :
    ((failureToBuild.expected p o f).warningAndOrder = .established ∧
      (failureToBuild.expected p o f).order = .build) ↔
      construction.expected p = .established ∧ o = .established := by
  simp [failureToBuild, omission, construction, FactStatus.and_eq_established_iff]

/-- 不并罚与每一分金额的检验共用同一违法前提。 -/
theorem build_plan_iff (p : Project) (o : FactStatus) (f : Option Nat) :
    (failureToBuild.expected p o f).plan = .established ↔
      (duty p = .established ∧ o = .established) ∧
      ∀ n, f = some n → 0 < n ∧ n ≤ 10000000 := by
  cases f <;> simp [failureToBuild, omission, FactStatus.and_eq_established_iff,
    confirmed]

@[legal_source] def art49 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_031", "2009-08-27", ⟨49, 0⟩, "1"⟩
  quotation := "有下列行为之一的，由县级以上人民政府人民防空主管部门对当事人给予警告，并责令限期改正违法行为，可以对个人并处五千元以下的罚款、对单位并处一万元至五万元的罚款；造成损失的，应当依法赔偿损失：（一）侵占人民防空工程的；（二）不按照国家规定的防护标准和质量标准修建人民防空工程的；（三）违反国家有关规定，改变人民防空工程主体结构、拆除人民防空工程设备设施或者采用其他方法危害人民防空工程的安全和使用效能的；（四）拆除人民防空工程后拒不补建的；（五）占用人民防空通信专用频率、使用与防空警报相同的音响信号或者擅自拆除人民防空通信、警报设备设施的；（六）阻挠安装人民防空通信、警报设施，拒不改正的；（七）向人民防空工程内排入废水、废气或者倾倒废弃物的。"

/-- 按项次输入。第（一）至（三）、（五）、（七）项各为整项认定。
第（四）、（六）项拆分行为和针对该行为的后续拒绝。 -/
@[legal_model] structure Conduct where
  appropriation : FactStatus
  substandard : FactStatus
  unlawfulAlterationOrHarm : FactStatus
  demolished : FactStatus
  refusedRebuild : FactStatus
  communicationOffense : FactStatus
  obstructed : FactStatus
  refusedCorrection : FactStatus
  waste : FactStatus

@[legal_model] def listed (c : Conduct) : FactStatus :=
  c.appropriation.or (c.substandard.or (c.unlawfulAlterationOrHarm.or
    ((c.demolished.and c.refusedRebuild).or (c.communicationOffense.or
      ((c.obstructed.and c.refusedCorrection).or c.waste)))))

/-- 个人或单位。none 表示主体类别未核定。 -/
@[legal_model] inductive Party where
  | individual | unit
  deriving DecidableEq

/-- 未定主体仍可排除两档都不容许的金额。 -/
@[legal_model] def band (party : Option Party) (n : Nat) : FactStatus :=
  let personal := decide (0 < n ∧ n ≤ 500000)
  let corporate := decide (1000000 ≤ n ∧ n ≤ 5000000)
  match party with
  | some .individual => .ofBool personal
  | some .unit => .ofBool corporate
  | none => if personal || corporate then .undetermined else .negated

/-- loss 为该行为造成损失的认定。第二个结果专指本条赔偿义务。 -/
@[legal_model] def violations :
    LegalModel (Conduct → Option Party → FactStatus → Option Nat → Response × FactStatus) :=
  ⟨{ source := art49
     methods := [.literal]
     conclusion := "之一按析取，拆除和阻挠分别须结合拒不补建和拒不改正。警告与限期改正并行，罚款按主体可选，赔偿另看致损。"
     scopeNote := "仅本条列举行为，不裁定具体罚额、损失数额或其他法上的责任。"
     assumptions := ["正整数分表示实际罚款，none 表示不并罚。个人无明示最低额，单位区间含两端。"]
     externalFacts := ["各项完整构成或所列分解事实、当事人类别及损失因果关系。"] },
   fun c party loss fine =>
     let t := listed c
     (⟨t, .correct, match fine with
       | none => t
       | some n => t.and (band party n)⟩, t.and loss)⟩

/-- 逐项检验触发条件，不要求其他项均已查清。 -/
theorem correction_iff (c : Conduct) (p : Option Party) (l : FactStatus) (f : Option Nat) :
    ((violations.expected c p l f).1.warningAndOrder = .established ∧
      (violations.expected c p l f).1.order = .correct) ↔
      c.appropriation = .established ∨ c.substandard = .established ∨
      c.unlawfulAlterationOrHarm = .established ∨
      (c.demolished = .established ∧ c.refusedRebuild = .established) ∨
      c.communicationOffense = .established ∨
      (c.obstructed = .established ∧ c.refusedCorrection = .established) ∨
      c.waste = .established := by
  simp [violations, listed, either, FactStatus.and_eq_established_iff]

/-- 两档不重叠，不能在主体未定时确认一笔具体罚款。 -/
theorem fine_iff (c : Conduct) (p : Option Party) (l : FactStatus) (n : Nat) :
    (violations.expected c p l (some n)).1.plan = .established ↔
      listed c = .established ∧
      ((p = some .individual ∧ 0 < n ∧ n ≤ 500000) ∨
       (p = some .unit ∧ 1000000 ≤ n ∧ n ≤ 5000000)) := by
  cases p with
  | none =>
    simp [violations, FactStatus.and_eq_established_iff, band]
    split <;> simp
  | some p =>
    cases p <;> simp [violations, FactStatus.and_eq_established_iff,
      band, confirmed]

/-- 第49条的赔偿只随列举行为和致损变化，不依赖实际是否选择并罚。 -/
theorem compensation_iff (c : Conduct) (p : Option Party) (l : FactStatus) (f : Option Nat) :
    (violations.expected c p l f).2 = .established ↔
      listed c = .established ∧ l = .established :=
  FactStatus.and_eq_established_iff _ _

/-- 不并罚保留警告及命令的全部三值状态。 -/
theorem no_fine (c : Conduct) (p : Option Party) (l : FactStatus) :
    (violations.expected c p l none).1 = ⟨listed c, .correct, listed c⟩ := rfl

/-- 即使行为相同，也没有一个正罚额可在两种身份下同时成立。 -/
theorem disjoint_fines (c : Conduct) (l : FactStatus) (n : Nat) :
    ¬ ((violations.expected c (some .individual) l (some n)).1.plan = .established ∧
       (violations.expected c (some .unit) l (some n)).1.plan = .established) := by
  simp only [fine_iff]
  simp
  omega

-- 合成回归。项目属性相同，改变国家规定的适用结果或罚额。
open FactStatus in
example :
    let p : Project := ⟨established, established, established, established⟩
    let check := fun n => (failureToBuild.expected p established (some n)).plan
    [0, 1, 9999999, 10000000, 10000001].map check =
      [negated, established, established, established, negated] ∧
    failureToBuild.expected p established none = ⟨established, .build, established⟩ ∧
    (failureToBuild.expected {p with requiredByRules := negated} established none).plan = negated ∧
    (failureToBuild.expected {p with requiredByRules := undetermined} established none).plan =
      undetermined := by decide

-- 仅拆除和阻挠，增补后续拒绝事实，分别检查赔偿、未定主体和罚款端点。
open FactStatus in
example :
    let c : Conduct := ⟨negated, negated, negated, established, negated, negated,
      established, negated, negated⟩
    let d := {c with refusedRebuild := established}
    let check := fun p n => (violations.expected d p negated (some n)).1.plan
    listed c = negated ∧ listed {c with refusedCorrection := undetermined} = undetermined ∧
    listed {c with refusedCorrection := established} = established ∧
    violations.expected d none established none = (⟨established, .correct, established⟩, established) ∧
    check none 500000 = undetermined ∧ check none 500001 = negated ∧
    [0, 1, 499999, 500000, 500001].map (check (some .individual)) =
      [negated, established, established, established, negated] ∧
    [999999, 1000000, 1000001, 4999999, 5000000, 5000001].map (check (some .unit)) =
      [negated, established, established, established, established, negated] := by decide

end CnLaw.Semantics.CivilAirDefense
