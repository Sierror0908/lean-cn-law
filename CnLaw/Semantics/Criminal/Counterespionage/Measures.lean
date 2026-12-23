import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国反间谍法》调查处置的程序条件
2023-04-26 修订，2023-07-01 施行。第25至27、30、31、33、35条。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202308/t20230804_3214261.html

依次核对查验与调取、传唤、调查财物措施、共同取证及出入境限制。
每次核同一对象、同一程序阶段。事实取三值，主体或记录一致性未确认时不作个案判断。
否定只涉及被问的条件。权限成立不证明已经行使，也不免除其他手续。
-/

namespace CnLaw.Semantics.Counterespionage.Measures
open CnLaw Organization Shared.ActionVocabulary

/-- 通用证据门槛。范围外、矛盾和缺证均不能据此给出适用结论。 -/
@[legal_auxiliary "三值计算的适用域保护，具体主体与证据要求由调用处给出"]
def inScope (domain result : FactStatus) : FactStatus :=
  match domain with
  | .established => result
  | _ => .undetermined

@[legal_model, legal_non_action] inductive ObjectKind where
  | device | facility | program | tool | file | data | material | item | site | property
  deriving DecidableEq

@[legal_model] def equipment : LegalModel (List ObjectKind) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 25, "1"⟩,
        "国家安全机关工作人员依法执行反间谍工作任务时，经设区的市级以上国家安全机关负责人批准，出示工作证件，可以查验有关个人和组织的电子设备、设施及有关程序、工具。查验中发现存在危害国家安全情形的，国家安全机关应当责令其采取措施立即整改。拒绝整改或者整改后仍存在危害国家安全隐患的，可以予以查封、扣押。"⟩
     methods := [.literal]
     conclusion := "查验限有关个人和组织的设备、设施及有关程序、工具。"
     scopeNote := "分类可交叉，按本次查验所据类别核定。" },
   [.device, .facility, .program, .tool]⟩

@[legal_model] def equipmentMapping : LegalModel.EnumerationMapping equipment :=
  { entries := [("电子设备", [.device]),
                ("设施", [.facility]),
                ("程序", [.program]),
                ("工具", [.tool])] }

@[legal_model, legal_action] inductive Measure where
  | read | obtain | summon | inspect | query | seal | seize | freeze
  deriving DecidableEq

@[legal_model] def remedies : LegalModel (List Measure) :=
  ⟨{ source := equipment.reading.source
     methods := [.literal]
     conclusion := "整改后续措施分别核定。"
     scopeNote := "本款未列冻结。" },
   [.seal, .seize]⟩

@[legal_model] def remediesMapping : LegalModel.EnumerationMapping remedies :=
  { entries := [("查封", [.seal]),
                ("扣押", [.seize])] }

/-- 负责人批准与其所在国家安全机关达到设区的市级分别核定，含本级。 -/
@[legal_model] structure Approval where
  chiefApproved : FactStatus
  cityOrAbove : FactStatus

@[legal_model] def Approval.sufficient (a : Approval) := a.chiefApproved.and a.cityOrAbove

@[legal_model] def inspection : LegalModel (FactStatus → ObjectKind → Approval → FactStatus → FactStatus) :=
  ⟨{ source := equipment.reading.source
     methods := [.literal]
     conclusion := "依法执行任务、有关对象、设区的市级以上负责人批准和出示工作证件共同支持查验。"
     scopeNote := "只判查验，未纳入整个后续处置。"
     externalFacts := ["依次核国家安全机关工作人员依法执行任务且对象相关、对象类别、批准、出示证件。"] },
   fun domain kind a shown =>
     inScope domain (.all [.ofBool (decide (kind ∈ equipment.expected)), a.sufficient, shown])⟩

theorem inspection_iff (k : ObjectKind) (a : Approval) (s : FactStatus) :
    inspection.expected .established k a s = .established ↔
      k ∈ equipment.expected ∧ a.chiefApproved = .established ∧
      a.cityOrAbove = .established ∧ s = .established := by
  by_cases h : k ∈ equipment.expected <;> simp [h, inspection, inScope, FactStatus.all, Approval.sufficient,
    FactStatus.and_eq_established_iff, FactStatus.ofBool, and_assoc]

@[legal_model] def correction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Measure → FactStatus × FactStatus) :=
  ⟨{ source := equipment.reading.source
     methods := [.literal]
     conclusion := "查验中发现危害触发责令立即整改。拒绝或整改后仍有隐患才满足后续措施条件。"
     scopeNote := "已发生的本款查验。第二项只核整改结果与措施种类，不以查验批准替代后续手续。"
     externalFacts := ["本款查验及记录一致性、发现危害、拒绝、整改后仍有隐患、所拟措施。按同一整改节点的当前状态输入，先拒绝后整改须分时核定。"] },
   fun domain danger refused residual m =>
     (inScope domain danger, inScope (if refused.and residual = .established ∨
         (danger = .negated ∧ refused.or residual = .established) then .negated else domain)
       (.all [danger, refused.or residual, .ofBool (decide (m ∈ remedies.expected))]))⟩

/-- 查验中的整改义务取决于危害，后续措施另查拒改或残余隐患，同一节点的矛盾记录待核。 -/
theorem correction_status (domain danger refused residual : FactStatus) (m : Measure) :
    correction.expected domain danger refused residual m =
      if domain = .established then
        (danger, if (refused = .established ∧ residual = .established) ∨
            (danger = .negated ∧ (refused = .established ∨ residual = .established)) then
          .undetermined
        else if m = .seal ∨ m = .seize then danger.and (refused.or residual)
        else .negated)
      else (.undetermined, .undetermined) := by
  have hm : m ∈ remedies.expected ↔ m = .seal ∨ m = .seize := by cases m <;> decide
  simp only [correction, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.all, FactStatus.and_established]
  by_cases h : m ∈ remedies.expected
  · simp [h, hm.mp h, FactStatus.ofBool, FactStatus.and_established]
    cases domain <;> split <;> simp_all [inScope]
  · simp [h, mt hm.mpr h, FactStatus.ofBool, FactStatus.and_negated]
    cases domain <;> split <;> simp_all [inScope]

theorem refusal_measures (m : Measure) :
    (correction.expected .established .established .established .negated m).2 = .established ↔
      m = .seal ∨ m = .seize := by
  cases m <;> decide

example : correction.expected .established .established .negated .established .seal =
    (.established, .established) := by decide

example : (correction.expected .established .established .established .established .seal).2 =
    .undetermined := by decide

@[legal_model] def releaseDue : LegalModel (FactStatus → Measure → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 25, "2"⟩,
        "对依照前款规定查封、扣押的电子设备、设施及有关程序、工具，在危害国家安全的情形消除后，国家安全机关应当及时解除查封、扣押。"⟩
     methods := [.literal]
     supporting := [⟨remedies.reading.source, .relatedProvision, "限定前款实际措施。"⟩]
     conclusion := "前款查封、扣押在危害情形消除后须及时解除。"
     scopeNote := "实际采取与可否采取分开核定。"
     externalFacts := ["国家安全机关依前款已采取措施、措施种类、危害情形消除。"] },
   fun actual m cleared =>
     inScope (actual.and (.ofBool (decide (m ∈ remedies.expected)))) cleared⟩

/-- 只有确认依前款实际查封或扣押时，解除义务才随危害消除状态确定。 -/
theorem releaseDue_status (actual : FactStatus) (m : Measure) (cleared : FactStatus) :
    releaseDue.expected actual m cleared =
      if actual = .established ∧ (m = .seal ∨ m = .seize) then cleared else .undetermined := by
  cases actual <;> cases m <;> rfl

theorem release_scope (c : FactStatus) :
    releaseDue.expected .established .seal c = c ∧
    releaseDue.expected .established .seize c = c ∧
    releaseDue.expected .established .freeze c = .undetermined := by cases c <;> decide

@[legal_model] def records : LegalModel (List ObjectKind) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 26, "1"⟩,
        "国家安全机关工作人员依法执行反间谍工作任务时，根据国家有关规定，经设区的市级以上国家安全机关负责人批准，可以查阅、调取有关的文件、数据、资料、物品，有关个人和组织应当予以配合。查阅、调取不得超出执行反间谍工作任务所需的范围和限度。"⟩
     methods := [.literal]
     conclusion := "按所查阅、调取的有关对象分别判断。"
     scopeNote := "关联性和任务所需限度另核。" },
   [.file, .data, .material, .item]⟩

@[legal_model] def recordsMapping : LegalModel.EnumerationMapping records :=
  { entries := [("文件", [.file]),
                ("数据", [.data]),
                ("资料", [.material]),
                ("物品", [.item])] }

@[legal_model] def accessModes : LegalModel (List Measure) :=
  ⟨{ source := records.reading.source
     methods := [.literal]
     conclusion := "两种方式均受任务限度约束。"
     scopeNote := "不扩及查询。" },
   [.read, .obtain]⟩

@[legal_model] def accessModesMapping : LegalModel.EnumerationMapping accessModes :=
  { entries := [("查阅", [.read]),
                ("调取", [.obtain])] }

@[legal_model] def access : LegalModel (FactStatus → Measure → ObjectKind → Approval → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := records.reading.source
     methods := [.literal]
     conclusion := "负责人批准不解除国家有关规定及所需范围、限度的约束。"
     scopeNote := "只核查阅、调取条件，不判配合义务履行。"
     externalFacts := ["工作人员依法执行任务且对象相关、方式、类别、批准、符合国家有关规定、未超所需范围和限度。"] },
   fun domain m k a rules within =>
     inScope domain (.all [.ofBool (decide (m ∈ accessModes.expected)),
       .ofBool (decide (k ∈ records.expected)), a.sufficient, rules, within])⟩

theorem access_iff (m : Measure) (k : ObjectKind) (a : Approval) (r w : FactStatus) :
    access.expected .established m k a r w = .established ↔
      m ∈ accessModes.expected ∧ k ∈ records.expected ∧ a.chiefApproved = .established ∧
      a.cityOrAbove = .established ∧ r = .established ∧ w = .established := by
  have ok (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp [access, inScope, FactStatus.all, FactStatus.and_eq_established_iff,
    Approval.sufficient, ok, and_assoc]

theorem excess_defeats_approval (m : Measure) (k : ObjectKind) (a : Approval) (r : FactStatus) :
    access.expected .established m k a r .negated = .negated := by
  have h (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  simp [access, inScope, FactStatus.all, FactStatus.and_established, h]

example : access.expected .established .obtain .data ⟨.established, .established⟩
    .established .established = .established := by decide

@[legal_model] def cooperation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := records.reading.source
     methods := [.literal]
     conclusion := "对已核定属于本条的查阅、调取，有关个人和组织应予配合。"
     scopeNote := "不从机关提出请求推定已符合本条。"
     externalFacts := ["有关个人或组织身份、本条查阅调取已经成立。"] },
   fun relevant lawful => inScope relevant lawful⟩

example : cooperation.expected .established .undetermined = .undetermined := by decide

/-- 同一传唤的手续。办案部门负责人批准不同于第25条机关负责人批准。 -/
@[legal_model] structure Summons where
  departmentApproval : FactStatus
  certificateUsed : FactStatus
  foundOnSite : FactStatus
  credentialsShown : FactStatus
  notedInTranscript : FactStatus
  reasonAndBasisTold : FactStatus

@[legal_model] def summons : LegalModel (FactStatus → Summons → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 27, "1"⟩,
        "需要传唤违反本法的人员接受调查的，经国家安全机关办案部门负责人批准，使用传唤证传唤。对现场发现的违反本法的人员，国家安全机关工作人员依照规定出示工作证件，可以口头传唤，但应当在询问笔录中注明。传唤的原因和依据应当告知被传唤人。对无正当理由拒不接受传唤或者逃避传唤的人，可以强制传唤。"⟩
     methods := [.literal]
     conclusion := "依次检查传唤证路径与现场口头路径的手续。告知原因和依据适用于两者，注明笔录是口头传唤后的要求。"
     scopeNote := "限国家安全机关工作人员需要传唤违反本法人员接受调查的场景。只查本款明示手续，不推导口头传唤免除其他审批。"
     externalFacts := ["主体与场景、办案部门负责人批准、使用传唤证、现场发现、依规出示工作证件、笔录注明、告知。"] },
   fun domain s =>
     (inScope domain (.all [s.departmentApproval, s.certificateUsed, s.reasonAndBasisTold]),
      inScope domain (.all [s.foundOnSite, s.credentialsShown, s.notedInTranscript,
        s.reasonAndBasisTold]))⟩

theorem routes (s : Summons) :
    ((summons.expected .established s).1 = .established ↔
      s.departmentApproval = .established ∧ s.certificateUsed = .established ∧
      s.reasonAndBasisTold = .established) ∧
    ((summons.expected .established s).2 = .established ↔
      s.foundOnSite = .established ∧ s.credentialsShown = .established ∧
      s.notedInTranscript = .established ∧ s.reasonAndBasisTold = .established) := by
  simp [summons, inScope, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] def compulsion : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := summons.reading.source
     methods := [.literal]
     conclusion := "无正当理由拒不接受传唤或逃避传唤，分别足以满足本款行为条件。"
     scopeNote := "只查行为，不裁定正当理由，也不替代强制传唤的另行审批。"
     externalFacts := ["本款传唤场景、无正当理由的拒不接受、逃避传唤。"] },
   fun domain unjustifiedRefusal evasion => inScope domain (unjustifiedRefusal.or evasion)⟩

/-- 在传唤场景内，无正当理由拒绝和逃避任一成立即满足强制传唤的行为条件。 -/
theorem compulsion_status (domain refusal evasion : FactStatus) :
    compulsion.expected domain refusal evasion =
      if domain = .established then
        if refusal = .established ∨ evasion = .established then .established
        else if refusal = .negated ∧ evasion = .negated then .negated else .undetermined
      else .undetermined := by
  cases domain <;> cases refusal <;> cases evasion <;> decide

example : compulsion.expected .established .negated .undetermined = .undetermined := by decide

@[legal_model] def venue : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 27, "2"⟩,
        "国家安全机关应当在被传唤人所在市、县内的指定地点或者其住所进行询问。"⟩
     methods := [.literal]
     conclusion := "所在市、县内的指定地点和本人住所为替代地点。"
     scopeNote := "仅询问地点，不推断住所必在该市县。"
     externalFacts := ["国家安全机关询问被传唤人、在所在市县内指定地点、在本人住所。"] },
   fun domain localDesignated home => inScope domain (localDesignated.or home)⟩

/-- 适用本款时，所在市县指定地点和住所都排除才否定询问地点合规。 -/
theorem venue_status (domain designated home : FactStatus) :
    venue.expected domain designated home =
      if domain = .established then
        if designated = .established ∨ home = .established then .established
        else if designated = .negated ∧ home = .negated then .negated else .undetermined
      else .undetermined := by
  cases domain <;> cases designated <;> cases home <;> decide

example : venue.expected .established .negated .established = .established := by decide

/-- 两种句法假设。分别让复杂性修饰两个分支或只修饰行政拘留分支。 -/

@[legal_model, legal_non_action] inductive ScopeReading where
  | both | detentionOnly
  deriving DecidableEq

@[legal_model] def readings : LegalModel (List ScopeReading) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 27, "3"⟩,
        "国家安全机关对被传唤人应当及时询问查证。询问查证的时间不得超过八小时；情况复杂，可能适用行政拘留或者涉嫌犯罪的，询问查证的时间不得超过二十四小时。国家安全机关应当为被传唤人提供必要的饮食和休息时间。严禁连续传唤。"⟩
     methods := [.literal]
     conclusion := "同一分句的两种修饰范围供复核，列出假设不表示有权解释已采纳。"
     scopeNote := "仅比较涉嫌犯罪能否单独触发较长上限。" },
   [.both, .detentionOnly]⟩

@[legal_model] def readingsMapping : LegalModel.EnumerationMapping readings :=
  { entries := [("情况复杂，可能适用行政拘留或者涉嫌犯罪的", [.both, .detentionOnly])] }

@[legal_model] def withinLimit : LegalModel (ScopeReading → FactStatus → FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := readings.reading.source
     methods := [.literal]
     conclusion := "不得超过包含本数。八小时以内两档均满足，超过二十四小时两档均不满足，中间段才取决于延长条件。"
     scopeNote := "仅核国家安全机关对被传唤人的单次询问查证用时。不能据此允许连续传唤。"
     externalFacts := ["情况复杂、可能适用行政拘留、涉嫌犯罪、依法计入的精确秒数。不能无损表示时不取整。"] },
   fun reading complex detention crime elapsed =>
     match elapsed with
     | none => .undetermined
     | some t =>
       if t ≤ 8 * 3600 then .established
       else if t ≤ 24 * 3600 then
         match reading with
         | .both => complex.and (detention.or crime)
         | .detentionOnly => (complex.and detention).or crime
       else .negated⟩

/-- 整个时间轴的分段，包含两个端点及两侧相邻秒。 -/
theorem clock_partition (r : ScopeReading) (c d f : FactStatus) (t : Nat) :
    withinLimit.expected r c d f (some t) =
      if t < 28801 then .established else if 86401 ≤ t then .negated else
        match r with
        | .both => c.and (d.or f)
        | .detentionOnly => (c.and d).or f := by
  simp only [withinLimit]
  cases r <;> simp only <;> (repeat' split) <;> first | rfl | omega

theorem no_clock (r : ScopeReading) (c d f : FactStatus) :
    withinLimit.expected r c d f none = .undetermined := by rfl

/-- 无复杂情况但涉嫌犯罪时，拘留可能性不影响分歧。 -/
theorem scope_difference (d : FactStatus) (t : Nat) (lo : 28800 < t) (hi : t ≤ 86400) :
    withinLimit.expected .both .negated d .established (some t) = .negated ∧
    withinLimit.expected .detentionOnly .negated d .established (some t) = .established := by
  rw [clock_partition, clock_partition]
  simp only [ite_eq_right (show ¬ t < 28801 by omega), ite_eq_right (show ¬ 86401 ≤ t by omega)]
  cases d <;> decide

example : withinLimit.expected .both .established .undetermined .negated (some 28801) =
    .undetermined := by decide

@[legal_model] def safeguards : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := readings.reading.source
     methods := [.literal]
     conclusion := "及时询问查证、必要饮食和休息以及禁止连续传唤独立于时间上限。"
     scopeNote := "核已发生的传唤，不以未超时替代其他保障。"
     externalFacts := ["及时性、必要饮食、必要休息时间、是否连续传唤。"] },
   fun timely food rest successive => .all [timely, food, rest, successive.not]⟩

example : safeguards.expected .established .established .established .established =
    .negated := by decide

@[legal_model] def familyNotice : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 27, "4"⟩,
        "除无法通知或者可能妨碍调查的情形以外，国家安全机关应当及时将传唤的原因通知被传唤人家属。在上述情形消失后，应当立即通知被传唤人家属。"⟩
     methods := [.literal]
     conclusion := "第一项核当前是否应通知原因，第二项核此前有例外而现已全部消失时的立即通知要求。"
     scopeNote := "国家安全机关对尚未通知家属的传唤，按当下情形核对。一般要求为及时。"
     externalFacts := ["当前无法通知、当前可能妨碍调查、此前曾有任一例外。"] },
   fun impossible obstructs previous =>
     let due := (impossible.or obstructs).not
     (due, previous.and due)⟩

theorem immediate_notice (i o p : FactStatus) :
    (familyNotice.expected i o p).2 = .established ↔
      p = .established ∧ i = .negated ∧ o = .negated := by
  cases i <;> cases o <;> cases p <;> decide

example : familyNotice.expected .negated .undetermined .established =
    (.undetermined, .undetermined) := by decide

@[legal_model] def investigationObjects : LegalModel (List ObjectKind) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 30, "1"⟩,
        "国家安全机关调查间谍行为，经设区的市级以上国家安全机关负责人批准，可以对涉嫌用于间谍行为的场所、设施或者财物依法查封、扣押、冻结；不得查封、扣押、冻结与被调查的间谍行为无关的场所、设施或者财物。"⟩
     methods := [.literal]
     conclusion := "分别核对场所、设施、财物。"
     scopeNote := "类别不证明涉嫌用途或关联性。" },
   [.site, .facility, .property]⟩

@[legal_model] def investigationObjectsMapping : LegalModel.EnumerationMapping investigationObjects :=
  { entries := [("场所", [.site]),
                ("设施", [.facility]),
                ("财物", [.property])] }

@[legal_model] def restraints : LegalModel (List Measure) :=
  ⟨{ source := investigationObjects.reading.source
     methods := [.literal]
     conclusion := "三项措施均须核对涉嫌用途与无关对象禁令。"
     scopeNote := "只列本条授权范围。" },
   [.seal, .seize, .freeze]⟩

@[legal_model] def restraintsMapping : LegalModel.EnumerationMapping restraints :=
  { entries := [("查封", [.seal]),
                ("扣押", [.seize]),
                ("冻结", [.freeze])] }

@[legal_model] def investigation : LegalModel (FactStatus → Measure → ObjectKind → Approval → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := investigationObjects.reading.source
     methods := [.literal]
     conclusion := "第一项核审批、涉嫌用途和对象关联，第二项独立核无关对象禁令。涉嫌用于同一行为却又确认无关时，综合权限未决。"
     scopeNote := "限国家安全机关调查该间谍行为的本条措施。其他依法要求另查。"
     externalFacts := ["调查主体与场景、措施、对象、批准、涉嫌用于该行为、与该行为无关。"] },
   fun domain m k a suspected unrelated =>
     let applies := FactStatus.all [domain, .ofBool (decide (m ∈ restraints.expected)),
       .ofBool (decide (k ∈ investigationObjects.expected))]
     (inScope applies (if suspected.and unrelated = .established then .undetermined
       else .all [a.sufficient, suspected, unrelated.not]), inScope applies unrelated)⟩

/-- 调查措施和对象均在范围内才分别核对批准与用途、无关对象禁令，关联证据冲突时权限待核。 -/
theorem investigation_status (domain : FactStatus) (m : Measure) (k : ObjectKind) (a : Approval)
    (suspected unrelated : FactStatus) :
    investigation.expected domain m k a suspected unrelated =
      if domain = .established ∧ (m = .seal ∨ m = .seize ∨ m = .freeze) ∧
          (k = .site ∨ k = .facility ∨ k = .property) then
        (if suspected = .established ∧ unrelated = .established then .undetermined
         else (a.chiefApproved.and a.cityOrAbove).and (suspected.and unrelated.not), unrelated)
      else (.undetermined, .undetermined) := by
  have hm : m ∈ restraints.expected ↔ m = .seal ∨ m = .seize ∨ m = .freeze := by cases m <;> decide
  have hk : k ∈ investigationObjects.expected ↔ k = .site ∨ k = .facility ∨ k = .property := by
    cases k <;> decide
  simp only [investigation, Approval.sufficient, FactStatus.all, FactStatus.and_established,
    FactStatus.and_eq_established_iff, ← hm, ← hk]
  cases domain <;> by_cases h : m ∈ restraints.expected <;>
    by_cases j : k ∈ investigationObjects.expected <;> simp [h, j, FactStatus.ofBool] <;> constructor <;> rfl

theorem unrelated_object (a : Approval) (s : FactStatus) :
    investigation.expected .established .seize .property a s .established =
      (if s = .established then .undetermined else .negated, .established) := by
  rcases a with ⟨x, y⟩
  cases s <;> cases x <;> cases y <;> decide

/-- 同一设施没有拒改、整改后也无残余隐患，仍须独立检验调查授权。 -/
theorem distinct_grounds (a : Approval) :
    (correction.expected .established .established .negated .negated .seal).2 = .negated ∧
    ((investigation.expected .established .seal .facility a .established .negated).1 =
      .established ↔ a.chiefApproved = .established ∧ a.cityOrAbove = .established) := by
  rcases a with ⟨x, y⟩
  cases x <;> cases y <;> decide

@[legal_model] def common : LegalModel (List Measure) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 31, "1"⟩,
        "国家安全机关工作人员在反间谍工作中采取查阅、调取、传唤、检查、查询、查封、扣押、冻结等措施，应当由二人以上进行，依照有关规定出示工作证件及相关法律文书，并由相关人员在有关笔录等书面材料上签名、盖章。"⟩
     methods := [.literal]
     conclusion := "八种明列措施适用共同要求。"
     scopeNote := "等字保留其他措施，由外部核定。" },
   [.read, .obtain, .summon, .inspect, .query, .seal, .seize, .freeze]⟩

@[legal_model] def commonMapping : LegalModel.EnumerationMapping common :=
  { entries := [("查阅", [.read]),
                ("调取", [.obtain]),
                ("传唤", [.summon]),
                ("检查", [.inspect]),
                ("查询", [.query]),
                ("查封", [.seal]),
                ("扣押", [.seize]),
                ("冻结", [.freeze])] }

@[legal_model] def important : LegalModel (List Measure) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 31, "2"⟩,
        "国家安全机关工作人员进行检查、查封、扣押等重要取证工作，应当对全过程进行录音录像，留存备查。"⟩
     methods := [.literal]
     conclusion := "三项明列重要取证须全程录音录像并留存。"
     scopeNote := "其他重要取证另核，不因未列举即排除。" },
   [.inspect, .seal, .seize]⟩

@[legal_model] def importantMapping : LegalModel.EnumerationMapping important :=
  { entries := [("检查", [.inspect]),
                ("查封", [.seal]),
                ("扣押", [.seize])] }

@[legal_model] def actions : LegalModel (Measure → List Action) :=
  ⟨{ source := common.reading.source
     methods := [.literal]
     supporting := [⟨equipment.reading.source, .relatedProvision, "整改后的两项措施。"⟩,
       ⟨records.reading.source, .relatedProvision, "查阅和调取。"⟩,
       ⟨restraints.reading.source, .relatedProvision, "调查时的三项措施。"⟩,
       ⟨important.reading.source, .relatedProvision, "重要取证明列措施。"⟩]
     conclusion := "查阅、检查与查询含审查成分，调取与传唤含请求成分，查封、扣押、冻结均属限制措施。"
     scopeNote := "仅作抽象动作关联，不能替代各项授权。" },
   fun m => match m with
    | .read | .inspect | .query => [.examine]
    | .obtain | .summon => [.request]
    | .seal | .seize | .freeze => [.takeMeasure, .constrain]⟩

@[legal_model] def staffing : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := common.reading.source
     methods := [.literal]
     conclusion := "二人以上含二人，按同次参与的不同工作人员计数。"
     scopeNote := "只核人数。"
     externalFacts := ["经核实的国家安全机关工作人员人数，名册不全则未决。"] },
   fun count => match count with
    | none => .undetermined
    | some n => .ofBool (decide (2 ≤ n))⟩

theorem staff_threshold (n : Nat) :
    staffing.expected (some n) = .established ↔ 1 < n := by
  cases n with
  | zero => decide
  | succ n => cases n <;> simp [staffing, FactStatus.ofBool]

@[legal_model] structure Evidence where
  workers : Option Nat
  credentials : FactStatus
  documents : FactStatus
  signedAndSealed : FactStatus
  fullRecording : FactStatus
  retained : FactStatus

@[legal_model] def evidence : LegalModel (FactStatus → Option Measure → FactStatus → FactStatus → Evidence → FactStatus × FactStatus) :=
  ⟨{ source := common.reading.source
     methods := [.literal]
     supporting := [⟨important.reading.source, .relatedProvision, "另核第二款全程记录。"⟩]
     conclusion := "分别检查共同手续和重要取证的录音录像留存。明列以外须另核适用范围，不能凭等字推定。"
     scopeNote := "未确认适用的分项返回未决。文书与签章按有关规定和相关人员身份核定。"
     externalFacts := ["工作人员及场景、明列措施或空值、其他共同措施和其他重要取证的适用证据、人数、证件、文书、书面签章、全程录音录像和留存。"] },
   fun domain m other otherImportant e =>
     let listed := fun (xs : List Measure) => FactStatus.ofBool (decide (∃ x ∈ xs, m = some x))
     (inScope (domain.and ((listed common.expected).or other))
       (.all [staffing.expected e.workers, e.credentials, e.documents, e.signedAndSealed]),
      inScope (domain.and ((listed important.expected).or otherImportant))
       (e.fullRecording.and e.retained))⟩

/-- 共同手续与重要取证录音录像分别按明列措施或另核依据判断，未确认适用的分项待核。 -/
theorem evidence_status (domain : FactStatus) (m : Option Measure) (other importantOther : FactStatus)
    (e : Evidence) :
    evidence.expected domain m other importantOther e =
      (if domain = .established ∧ (m.isSome ∨ other = .established) then
         (staffing.expected e.workers).and (e.credentials.and (e.documents.and e.signedAndSealed))
       else .undetermined,
       if domain = .established ∧
           (m = some .inspect ∨ m = some .seal ∨ m = some .seize ∨ importantOther = .established)
       then e.fullRecording.and e.retained else .undetermined) := by
  apply Prod.ext
  · cases m with
    | none => cases domain <;> cases other <;> simp [evidence, FactStatus.all,
        FactStatus.and_established, FactStatus.ofBool] <;> rfl
    | some m =>
      have h : FactStatus.ofBool (decide (∃ x ∈ common.expected, some m = some x)) =
          .established := by cases m <;> decide
      simp only [evidence, h, FactStatus.established_or, FactStatus.all, FactStatus.and_established]
      cases domain <;> rfl
  · cases m with
    | none => cases domain <;> cases importantOther <;> simp [evidence, FactStatus.ofBool] <;> rfl
    | some m => cases m <;> cases domain <;> cases importantOther <;> rfl

theorem common_steps (e : Evidence) (m : Measure) (o : FactStatus) :
    (evidence.expected .established (some m) o o e).1 = .established ↔
      staffing.expected e.workers = .established ∧ e.credentials = .established ∧
      e.documents = .established ∧ e.signedAndSealed = .established := by
  have h : FactStatus.ofBool (decide (∃ x ∈ common.expected, some m = some x)) =
      .established := by cases m <;> decide
  have ho : FactStatus.established.or o = .established := by cases o <;> rfl
  simp only [evidence, h, ho]
  simp [inScope, FactStatus.established_and, FactStatus.all, FactStatus.and_eq_established_iff]

theorem incomplete_roster (r t : FactStatus) :
    evidence.expected .established (some .seal) .negated .negated
      ⟨none, .established, .established, .established, r, t⟩ = (.undetermined, r.and t) := by
  cases r <;> cases t <;> decide

theorem recording_required (e : Evidence) (o : FactStatus) :
    (evidence.expected .established (some .inspect) o o e).2 = .established ↔
      e.fullRecording = .established ∧ e.retained = .established := by
  cases o <;> exact FactStatus.and_eq_established_iff _ _

theorem unlisted_evidence (e : Evidence) :
    evidence.expected .established none .undetermined .undetermined e =
      (.undetermined, .undetermined) := by rfl

example : evidence.expected .established none .undetermined .established
    ⟨some 2, .established, .established, .established, .established, .negated⟩ =
    (.undetermined, .negated) := by decide

@[legal_model] def citizenDecision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 33, "1"⟩,
        "对出境后可能对国家安全造成危害，或者对国家利益造成重大损失的中国公民，国务院国家安全主管部门可以决定其在一定期限内不准出境，并通知移民管理机构。"⟩
     methods := [.literal]
     conclusion := "出境后两种风险择一。分别核国务院国家安全主管部门对中国公民的限期决定条件与作出该决定后通知移民管理机构的手续。"
     scopeNote := "第二项在已作决定的假设下核验，不从具备条件推定已经决定。"
     externalFacts := ["主管部门身份、中国公民、可能危害国家安全、可能造成国家利益重大损失、限定期限、通知移民管理机构。"] },
   fun central citizen danger loss limited notified =>
     let eligible := inScope (central.and citizen) ((danger.or loss).and limited)
     (eligible, inScope eligible notified)⟩

/-- 主管部门和公民身份确认后核对风险及期限，决定条件成立才在已作决定的假设下核通知。 -/
theorem citizenDecision_status (central citizen danger loss limited notified : FactStatus) :
    citizenDecision.expected central citizen danger loss limited notified =
      if central = .established ∧ citizen = .established then
        ((danger.or loss).and limited,
         if (danger = .established ∨ loss = .established) ∧ limited = .established
         then notified else .undetermined)
      else (.undetermined, .undetermined) := by
  cases central <;> cases citizen <;> try rfl
  cases danger <;> cases loss <;> cases limited <;> rfl

@[legal_model] def suspectNotice : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 33, "2"⟩,
        "对涉嫌间谍行为人员，省级以上国家安全机关可以通知移民管理机构不准其出境。"⟩
     methods := [.literal]
     conclusion := "省级以上含省级，涉嫌间谍行为人员不以中国公民为限。"
     scopeNote := "仅判本款通知移民管理机构不准出境的条件，不推定第一款决定权限。"
     externalFacts := ["国家安全机关身份、达到省级、涉嫌间谍行为。"] },
   fun authority provincial suspect => inScope authority (provincial.and suspect)⟩

/-- 机关身份确认后，省级以上和涉嫌间谍行为缺一即否定通知条件，证据不足则待核。 -/
theorem suspectNotice_status (authority provincial suspect : FactStatus) :
    suspectNotice.expected authority provincial suspect =
      if authority = .established then
        if provincial = .negated ∨ suspect = .negated then .negated
        else if provincial = .established ∧ suspect = .established then .established else .undetermined
      else .undetermined := by
  cases authority <;> cases provincial <;> cases suspect <;> decide

/-- 省级机关并非国务院国家安全主管部门时，第一款不能直接适用。 -/
theorem provincial_route (citizen danger loss limited notified : FactStatus) :
    citizenDecision.expected .negated citizen danger loss limited notified =
      (.undetermined, .undetermined) ∧
    suspectNotice.expected .established .established .established = .established ∧
    suspectNotice.expected .established .negated .established = .negated := by
  cases citizen <;> exact ⟨rfl, rfl, rfl⟩

theorem limited_decision (d l t n : FactStatus) :
    (citizenDecision.expected .established .established d l t n).1 = .established ↔
      (d = .established ∨ l = .established) ∧ t = .established := by
  cases d <;> cases l <;> cases t <;> cases n <;> decide

@[legal_model, legal_non_action] inductive Direction where
  | exit | entry
  deriving DecidableEq

@[legal_model] def directions : LegalModel (List Direction) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 35, "1"⟩,
        "对国家安全机关通知不准出境或者不准入境的人员，移民管理机构应当按照国家有关规定执行；不准出境、入境情形消失的，国家安全机关应当及时撤销不准出境、入境决定，并通知移民管理机构。"⟩
     methods := [.literal]
     conclusion := "两方向逐项核对。"
     scopeNote := "不能以一个方向的情形消失推定另一个方向也消失。" },
   [.exit, .entry]⟩

@[legal_model] def directionsMapping : LegalModel.EnumerationMapping directions :=
  { entries := [("不准出境", [.exit]),
                ("不准入境", [.entry])] }

@[legal_model] def withdrawal : LegalModel (Direction → (Direction → FactStatus) → (Direction → FactStatus) → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := directions.reading.source
     methods := [.literal]
     conclusion := "分别核移民管理机构执行的通知前提、国家安全机关撤销义务的触发及触发后及时撤销并通知两项手续。"
     scopeNote := "同一既有决定，执行前提只记原通知，不判断当前仍应执行。情形消失不以曾通知为条件。"
     externalFacts := ["方向、分方向原通知、分方向情形消失、及时撤销、撤销通知移民管理机构。"] },
   fun dir original gone timely notified =>
     (original dir, gone dir, inScope (gone dir) (timely.and notified))⟩

theorem withdrawal_steps (dir : Direction) (original gone : Direction → FactStatus)
    (t n : FactStatus) :
    (withdrawal.expected dir original gone t n).2.2 = .established ↔
      gone dir = .established ∧ t = .established ∧ n = .established := by
  simp only [withdrawal, inScope]
  cases gone dir <;> simp [FactStatus.and_eq_established_iff]

example : withdrawal.expected .exit (fun _ => .established)
    (fun d => if d = .exit then .established else .negated) .established .negated =
    (.established, .established, .negated) := by decide

-- 同款规则共享引文。逐一核对十三处定位，防止条号偏移或跨款误挂。
example :
    [equipment.reading.source, releaseDue.reading.source, records.reading.source,
     summons.reading.source, venue.reading.source, readings.reading.source,
     familyNotice.reading.source, investigationObjects.reading.source, common.reading.source,
     important.reading.source, citizenDecision.reading.source, suspectNotice.reading.source,
     directions.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(25, "1"), (25, "2"), (26, "1"), (27, "1"), (27, "2"), (27, "3"), (27, "4"),
     (30, "1"), (31, "1"), (31, "2"), (33, "1"), (33, "2"), (35, "1")] := by decide

end CnLaw.Semantics.Counterespionage.Measures
