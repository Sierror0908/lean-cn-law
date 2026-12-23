import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国农村土地承包经营纠纷调解仲裁法》受案、调解与裁决
2009-06-27 通过，2010-01-01 施行。
https://xxgk.qinshui.gov.cn/xzf/qszrzyj/fdzdgknr/gzdt/202312/t20231208_1900079.shtml
第2、10、11、13、44、47、48条。逐个请求、逐份文书判断。
用三值区分成立、否定和未核定。日数是从相应事件起依法折算的用时。
-/

namespace CnLaw.Semantics.RuralLandArbitration.ScopeAward
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的确证条件"]
private theorem or_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的确证条件"]
private theorem not_yes (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 六类争议事由可重合。流转含其他流转，末项须有法律、法规依据。 -/
@[legal_model, legal_non_action] inductive Ground where
  | contract | transfer | recovery | confirmation | infringement | statutoryOther
  deriving DecidableEq, Repr

@[legal_model] def contractGround : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", 2, "2.1"⟩,
       "因订立、履行、变更、解除和终止农村土地承包合同发生的纠纷"⟩
     methods := [.literal]
     conclusion := "按承包合同关系归类，任一所列环节均可。"
     scopeNote := "仅第2款第1项，另查第3款。" },
   [.contract]⟩

@[legal_model] def contractTerms : LegalModel.EnumerationMapping contractGround :=
  { entries := [("因订立、履行、变更、解除和终止农村土地承包合同发生的纠纷", [.contract])] }

@[legal_model] def transferGround : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", 2, "2.2"⟩,
       "因农村土地承包经营权转包、出租、互换、转让、入股等流转发生的纠纷"⟩
     methods := [.literal]
     conclusion := "按流转关系归类，等字保留其他流转方式。"
     scopeNote := "仅第2款第2项，另查第3款。" },
   [.transfer]⟩

@[legal_model] def transferTerms : LegalModel.EnumerationMapping transferGround :=
  { entries := [("因农村土地承包经营权转包、出租、互换、转让、入股等流转发生的纠纷", [.transfer])] }

@[legal_model] def recoveryGround : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", 2, "2.3"⟩,
       "因收回、调整承包地发生的纠纷"⟩
     methods := [.literal]
     conclusion := "收回或调整任一即可。"
     scopeNote := "仅第2款第3项，另查第3款。" },
   [.recovery]⟩

@[legal_model] def recoveryTerms : LegalModel.EnumerationMapping recoveryGround :=
  { entries := [("因收回、调整承包地发生的纠纷", [.recovery])] }

@[legal_model] def confirmationGround : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", 2, "2.4"⟩,
       "因确认农村土地承包经营权发生的纠纷"⟩
     methods := [.literal]
     conclusion := "争议指向经营权确认。"
     scopeNote := "仅第2款第4项，另查第3款。" },
   [.confirmation]⟩

@[legal_model] def confirmationTerms : LegalModel.EnumerationMapping confirmationGround :=
  { entries := [("因确认农村土地承包经营权发生的纠纷", [.confirmation])] }

@[legal_model] def infringementGround : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", 2, "2.5"⟩,
       "因侵害农村土地承包经营权发生的纠纷"⟩
     methods := [.literal]
     conclusion := "争议指向经营权受侵害。"
     scopeNote := "仅第2款第5项，另查第3款。" },
   [.infringement]⟩

@[legal_model] def infringementTerms : LegalModel.EnumerationMapping infringementGround :=
  { entries := [("因侵害农村土地承包经营权发生的纠纷", [.infringement])] }

@[legal_model] def statutoryOtherGround : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", 2, "2.6"⟩,
       "法律、法规规定的其他农村土地承包经营纠纷"⟩
     methods := [.literal]
     conclusion := "其他纠纷须核实法律、法规依据。"
     scopeNote := "仅第2款第6项，另查第3款。" },
   [.statutoryOther]⟩

@[legal_model] def statutoryOtherTerms : LegalModel.EnumerationMapping statutoryOtherGround :=
  { entries := [("法律、法规规定的其他农村土地承包经营纠纷", [.statutoryOther])] }

/-- 第一个输入逐项核实争议事由，第二个输入核实征收及其补偿排除事由。 -/
@[legal_model] def scope : LegalModel ((Ground → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", 2, "3"⟩,
       "因征收集体所有的土地及其补偿发生的纠纷，不属于农村土地承包仲裁委员会的受理范围，可以通过行政复议或者诉讼等方式解决。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨contractGround.reading.source, .relatedProvision, "第2款第1项。"⟩,
       ⟨transferGround.reading.source, .relatedProvision, "第2款第2项。"⟩,
       ⟨recoveryGround.reading.source, .relatedProvision, "第2款第3项。"⟩,
       ⟨confirmationGround.reading.source, .relatedProvision, "第2款第4项。"⟩,
       ⟨infringementGround.reading.source, .relatedProvision, "第2款第5项。"⟩,
       ⟨statutoryOtherGround.reading.source, .relatedProvision, "第2款第6项。"⟩]
     conclusion := "至少一类成立且征收补偿排除事由已否定，才通过本条范围判断。"
     scopeNote := "仅查事项范围，不判地域管辖、最终受理或其他救济的可行性。"
     externalFacts := ["同一请求的争议原因及法律、法规依据。"] },
   fun hit excluded =>
     let grounds := contractGround.expected ++
       transferGround.expected ++
       recoveryGround.expected ++
       confirmationGround.expected ++
       infringementGround.expected ++
       statutoryOtherGround.expected
     excluded.not.and (grounds.foldr (fun g acc => (hit g).or acc) .negated)⟩

theorem scope_iff (f : Ground → FactStatus) (e : FactStatus) :
    scope.expected f e = .established ↔ e = .negated ∧
      (f .contract = .established ∨
       f .transfer = .established ∨
       f .recovery = .established ∨
       f .confirmation = .established ∨
       f .infringement = .established ∨
       f .statutoryOther = .established) := by
  change FactStatus.and e.not ((f .contract).or ((f .transfer).or ((f .recovery).or
    ((f .confirmation).or ((f .infringement).or ((f .statutoryOther).or (.negated))))))) = _ ↔ _
  simp only [FactStatus.and_eq_established_iff, not_yes, or_yes, reduceCtorEq, or_false]

theorem taking_overrides (f : Ground → FactStatus) :
    scope.expected f .established = .negated ∧
    scope.expected f .undetermined ≠ .established := by
  exact ⟨rfl, fun h => by cases ((scope_iff f _).mp h).1⟩

/-- 第10条每一方的三种签署方式。 -/
@[legal_model] structure Endorsement where
  signature : FactStatus
  partySeal : FactStatus
  fingerprint : FactStatus

@[legal_model] def agreement :
    LegalModel (Endorsement → Endorsement → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", 10, "2"⟩,
       "调解协议书由双方当事人签名、盖章或者按指印，经调解人员签名并加盖调解组织印章后生效。"⟩
     methods := [.literal]
     conclusion := "各方可分别选择签署方式，调解人员签名和组织盖章均须具备。"
     scopeNote := "限村民委员会或乡镇政府调解达成协议后的协议书形式生效条件。"
     externalFacts := ["双方各自的签署、调解人员签名、调解组织盖章。"] },
   fun a b mediator stamp =>
     let signed := fun p : Endorsement => p.signature.or (p.partySeal.or p.fingerprint)
     ((signed a).and (signed b)).and (mediator.and stamp)⟩

theorem agreement_iff (a b : Endorsement) (m s : FactStatus) :
    agreement.expected a b m s = .established ↔
      ((a.signature = .established ∨ a.partySeal = .established ∨ a.fingerprint = .established) ∧
       (b.signature = .established ∨ b.partySeal = .established ∨ b.fingerprint = .established)) ∧
      m = .established ∧ s = .established := by
  simp only [agreement, FactStatus.and_eq_established_iff, or_yes]

/-- 观察当事人表示反悔的时点。两项输出分别为双方签收条件和及时裁决义务。
individual 为真时按反悔者本人签收划界，为假时按双方签收完成划界。 -/
@[legal_model] def receipt :
    LegalModel (Bool → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", 11, "3"⟩,
       "调解书经双方当事人签收后，即发生法律效力。在调解书签收前当事人反悔的，仲裁庭应当及时作出裁决。"⟩
     methods := [.literal, .systematic]
     conclusion := "生效看双方。反悔时点分别按前句双方签收和后句当事人本人签收检验。"
     scopeNote := "仅比较仲裁调解书的两种时点读法，不裁断何者获采纳或事后效力。"
     externalFacts := ["反悔时本人和对方是否已签收。"] },
   fun individual self other =>
     let both := self.and other
     (both, (if individual then self else both).not)⟩

theorem receipt_effect (i : Bool) (a b : FactStatus) :
    (receipt.expected i a b).1 = .established ↔ a = .established ∧ b = .established :=
  FactStatus.and_eq_established_iff a b

/-- 仅本人已签收、对方明确未签收时，出现一肯定一否定。 -/
theorem reversal_divergence (a b : FactStatus) :
    ((receipt.expected false a b).2 = .established ∧
     (receipt.expected true a b).2 = .negated) ↔
    a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem before_own_receipt (i : Bool) (b : FactStatus) :
    receipt.expected i .negated b = (.negated, .established) := by
  cases i <;> cases b <;> decide

/-- 全体组成人数和两类人员去重合计数。缺数、空名单或超报均不作比例判断。 -/
@[legal_model] def composition : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", 13, "1"⟩,
       "农村土地承包仲裁委员会由当地人民政府及其有关部门代表、有关人民团体代表、农村集体经济组织代表、农民代表和法律、经济等相关专业人员兼任组成，其中农民代表和法律、经济等相关专业人员不得少于组成人员的二分之一。"⟩
     methods := [.literal]
     conclusion := "两类合计不得少于全体一半，倍数比较包含等号，奇数人数向上取整。"
     scopeNote := "仅核比例，不评价各界代表是否齐备或选举程序。"
     externalFacts := ["全体人数及农民代表和相关专业人员合计人数，同人只计一次。"] },
   fun counts => match counts with
   | none => .undetermined
   | some (n, k) =>
     if n = 0 ∨ k > n then .undetermined
     else if n ≤ 2 * k then .established else .negated⟩

theorem share_iff (n k : Nat) :
    composition.expected (some (n,k)) = .established ↔
      0 < n ∧ k ≤ n ∧ (n + 1) / 2 ≤ k := by
  simp [composition]
  grind

theorem share_unknown (c : Option (Nat × Nat)) :
    composition.expected c = .undetermined ↔ c = none ∨ ∃ p, c = some p ∧ (p.1 = 0 ∨ p.1 < p.2) := by
  rcases c with _ | ⟨n,k⟩
  · simp [composition]
  · simp [composition]
    grind

theorem half_boundary (k : Nat) :
    composition.expected (some (2*k+2,k)) = .negated ∧
    composition.expected (some (2*k+2,k+1)) = .established ∧
    composition.expected (some (2*k+2,k+2)) = .established ∧
    composition.expected (some (2*k+1,k)) = .negated ∧
    composition.expected (some (2*k+1,k+1)) = .established := by
  simp only [composition]
  grind

/-- 三人庭的意见编号只判断同异。两位非首席意见一致时即使首席意见未知也能确定多数。 -/
@[legal_model] def award : LegalModel (Option Nat → Option Nat → Option Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", 44, "2"⟩,
       "裁决应当按照多数仲裁员的意见作出，少数仲裁员的不同意见可以记入笔录。仲裁庭不能形成多数意见时，裁决应当按照首席仲裁员的意见作出。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_09_008", "2009-06-27", 27, "1"⟩,
       "仲裁庭由三名仲裁员组成"⟩, .relatedProvision, "三人庭人数。"⟩]
     conclusion := "另两人相同即构成多数，否则首席或在多数中，或在三种意见间决定。"
     scopeNote := "仅三人庭，意见不明时不推定无多数。不处理笔录。"
     externalFacts := ["首席及另两人各自意见的等价分类。"] },
   fun chief a b => match a, b with
   | some x, some y => if x = y then some x else chief
   | some x, none | none, some x => if chief = some x then chief else none
   | none, none => none⟩

theorem majority_or_chief (c x y : Nat) :
    award.expected (some c) (some x) (some y) = some (if x = y then y else c) := by
  by_cases h : x = y <;> simp [award,h]

theorem award_unknown (c a b : Option Nat) :
    award.expected c a b = none ↔
      (a = none ∧ b = none) ∨
      (a = none ∧ c ≠ b) ∨ (b = none ∧ c ≠ a) ∨ (c = none ∧ a ≠ b) := by
  cases a <;> cases b <;> cases c <;> simp [award] <;> grind

example (x y z : Nat) (h : y ≠ z) :
    award.expected (some x) (some y) (some z) = some x ∧
    award.expected (some x) (some y) (some y) = some y := by
  simp [majority_or_chief,h]

/-- 用时从受理仲裁申请起算。延期天数为实际决定的天数，零表示未延期。
输出分别检查用时、延期事由及批准、书面通知。 -/
@[legal_model] structure Timing where
  withinLimit : FactStatus
  authority : FactStatus
  writtenNotice : FactStatus

@[legal_model] def completion :
    LegalModel (Option Nat → Option Nat → FactStatus → FactStatus → FactStatus → Timing) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", 47, "1"⟩,
       "仲裁农村土地承包经营纠纷，应当自受理仲裁申请之日起六十日内结束；案情复杂需要延长的，经农村土地承包仲裁委员会主任批准可以延长，并书面通知当事人，但延长期限不得超过三十日。"⟩
     methods := [.literal]
     conclusion := "六十日内含本数。实际延期不得超过三十日，延期须因案情复杂确有需要且主任批准，另核书面通知。"
     scopeNote := "用时仅查原期限和实际延长量的数值限制。另两项在无延期时当然满足，不推断裁决效力。"
     externalFacts := ["依法计入的用时、实际延期日数、案情复杂需延长、主任批准、书面通知当事人。"] },
   fun days extra need approved notified =>
     match extra with
     | none => ⟨.undetermined, .undetermined, .undetermined⟩
     | some e =>
       let elapsed : FactStatus :=
         match days with
         | none => .undetermined
         | some d => if d ≤ 60 + e then .established else .negated
       let time := if e > 30 then FactStatus.negated else elapsed
       if e = 0 then ⟨time, .established, .established⟩
       else ⟨time, need.and approved, notified⟩⟩

/-- 延期日数不明时三项待核，已知时分别核对六十日加合法延长量、延期依据与书面通知。 -/
theorem completion_status (days extra : Option Nat) (need approved notified : FactStatus) :
    completion.expected days extra need approved notified =
      match extra with
      | none => ⟨.undetermined, .undetermined, .undetermined⟩
      | some e =>
        ⟨if e ≤ 30 then
           match days with
           | none => .undetermined
           | some d => if d ≤ 60 + e then .established else .negated
         else .negated,
         if e = 0 then .established else need.and approved,
         if e = 0 then .established else notified⟩ := by
  cases extra with
  | none => rfl
  | some e =>
    by_cases h : e = 0
    · subst e
      rfl
    · by_cases le : e ≤ 30
      · simp [completion, h, le, Nat.not_lt.mpr le]
      · simp [completion, h, le, Nat.lt_of_not_ge le]

theorem duration_iff (d e : Nat) (n p w : FactStatus) :
    (completion.expected (some d) (some e) n p w).withinLimit = .established ↔
      e ≤ 30 ∧ d ≤ 60 + e := by
  simp only [completion]
  grind

theorem extension_checks (d e : Nat) (n p w : FactStatus) :
    let r := completion.expected (some d) (some e) n p w
    (r.withinLimit = .established ∧ r.authority = .established ∧ r.writtenNotice = .established) ↔
      e ≤ 30 ∧ d ≤ 60 + e ∧
      (e = 0 ∨ (n = .established ∧ p = .established ∧ w = .established)) := by
  dsimp only
  rw [duration_iff]
  by_cases h : e = 0 <;> simp [completion,h,FactStatus.and_eq_established_iff,and_assoc]

theorem duration_unknown (d e : Option Nat) (n p w : FactStatus) :
    (completion.expected d e n p w).withinLimit = .undetermined ↔
      e = none ∨ (d = none ∧ ∃ k, e = some k ∧ k ≤ 30) := by
  cases e <;> cases d <;> simp [completion] <;> grind

theorem duration_edges (e : Nat) (h : e ≤ 30) (n p w : FactStatus) :
    let check := fun d k => (completion.expected (some d) (some k) n p w).withinLimit
    check (59+e) e = .established ∧ check (60+e) e = .established ∧
    check (61+e) e = .negated ∧ check 90 29 = .negated ∧
    check 90 30 = .established ∧ check 90 31 = .negated := by
  dsimp only
  simp only [duration_iff]
  simp only [completion]
  grind

/-- 分别核对每一方自收到裁决书起的日数。第二项仅为该方逾期未诉，
不能单独据此判断全案生效。 -/
@[legal_model] def challenge :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", 48, "1"⟩,
       "当事人不服仲裁裁决的，可以自收到裁决书之日起三十日内向人民法院起诉。逾期不起诉的，裁决书即发生法律效力。"⟩
     methods := [.literal]
     conclusion := "不服且在三十日内符合起诉事由和期间。逾期未诉条件独立于是否表示不服。"
     scopeNote := "仅核本条起诉条件及该方逾期未诉，不判断重复起诉、撤诉或法院是否受理。"
     externalFacts := ["自该方收件起依法计入的日数、不服裁决、该方是否已在期内起诉。"] },
   fun days dissatisfied filed =>
     match days with
     | none => (.undetermined, .undetermined)
     | some d => if d ≤ 30 then (dissatisfied, .negated) else (.negated, filed.not)⟩

theorem challenge_iff (d : Option Nat) (u f : FactStatus) :
    ((challenge.expected d u f).1 = .established ↔
      u = .established ∧ ∃ k, d = some k ∧ k ≤ 30) ∧
    ((challenge.expected d u f).2 = .established ↔
      f = .negated ∧ ∃ k, d = some k ∧ 30 < k) := by
  cases d with
  | none => simp [challenge]
  | some k =>
    by_cases h : k ≤ 30 <;> simp [challenge,h,not_yes, Nat.not_lt] <;> omega

theorem challenge_edges (u f : FactStatus) :
    challenge.expected (some 29) u f = (u, .negated) ∧
    challenge.expected (some 30) u f = (u, .negated) ∧
    challenge.expected (some 31) u f = (.negated, f.not) ∧
    challenge.expected none u f = (.undetermined, .undetermined) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- 两方各一名当事人的同一裁决。生效只取各自逾期未诉这一项。 -/
@[legal_model] def effective :
    LegalModel (Option Nat → FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := challenge.reading.source
     methods := [.literal, .systematic]
     conclusion := "各方期间分别起算，须双方均逾期未诉才能据此确认生效。"
     scopeNote := "仅两方均受同一裁决拘束、无其他起诉权人时的逾期生效条件。"
     externalFacts := ["各自收件后的计入日数及是否已在期内起诉。"] },
   fun a x b y =>
     (challenge.expected a .undetermined x).2.and (challenge.expected b .undetermined y).2⟩

theorem effective_iff (a b : Option Nat) (x y : FactStatus) :
    effective.expected a x b y = .established ↔
      (x = .negated ∧ ∃ k, a = some k ∧ 30 < k) ∧
      (y = .negated ∧ ∃ k, b = some k ∧ 30 < k) := by
  exact (FactStatus.and_eq_established_iff _ _).trans
    (and_congr (challenge_iff a .undetermined x).2 (challenge_iff b .undetermined y).2)

example :
    effective.expected (some 31) .negated (some 30) .negated = .negated ∧
    effective.expected (some 31) .negated (some 31) .negated = .established ∧
    effective.expected (some 31) .negated none .negated = .undetermined := by decide

-- 防止法源条号移位而计算结果不变，连同三人庭的辅助依据一起核对。
example :
    [contractGround.reading.source, transferGround.reading.source,
     recoveryGround.reading.source, confirmationGround.reading.source,
     infringementGround.reading.source, statutoryOtherGround.reading.source,
     scope.reading.source, agreement.reading.source, receipt.reading.source,
     composition.reading.source, award.reading.source, completion.reading.source,
     challenge.reading.source].map (fun s => s.provision.article) =
       [2,2,2,2,2,2,2,10,11,13,44,47,48] ∧
    award.reading.supporting.map (fun s => s.source.provision.article) = [27] := by decide

/-! ## 逐条原文—规则机器核验投影（第 2、10、11、13、44、47、48 条） -/

/-- 第 2、10、11、13、44、47、48 条规范分句与纠纷范围列举项。 -/
@[legal_model, legal_non_action] inductive ScopeAwardClause where
  | art2Para1ActScope
  | art2Para2DisputeStem
  | art2Para2Item1Contract
  | art2Para2Item2Transfer
  | art2Para2Item3Recovery
  | art2Para2Item4Confirmation
  | art2Para2Item5Infringement
  | art2Para2Item6Other
  | art2Para3ExpropriationExcluded
  | art10Para1DraftAgreement
  | art10Para2AgreementEffective
  | art11Para1TribunalMediation
  | art11Para2MediationInstrument
  | art11Para3ReceiptEffective
  | art11Para3WithdrawalAward
  | art13Para1CommitteeComposition
  | art13Para2CommitteeOfficers
  | art44Para1AwardBasis
  | art44Para2MajorityOpinion
  | art44Para2MinorityRecord
  | art44Para2ChiefOpinion
  | art47Para1SixtyDayLimit
  | art47Para1ThirtyDayExtension
  | art48Para1ThirtyDaySuit
  | art48Para1OverdueEffective
  deriving DecidableEq, Repr

@[legal_model] def art2Para1Model : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 2) "1"
    "农村土地承包经营纠纷调解和仲裁，适用本法。").literalModel
    "农村土地承包经营纠纷调解和仲裁适用本法。"
    "仅核对第 2 条第 1 款。"
    [.art2Para1ActScope]
@[legal_model] def art2Para1Map : LegalModel.EnumerationMapping art2Para1Model :=
  art2Para1Model.mapSingleExplicit "农村土地承包经营纠纷调解和仲裁，适用本法" [.art2Para1ActScope]
@[norm_projection] def art2Para1Projection : LegalModel.EnumerationProjection art2Para1Model :=
  art2Para1Map.statement .purpose "本法"
    (decode := art2Para1Map.decodeExact
      "农村土地承包经营纠纷调解和仲裁适用本法"
      "农村土地承包经营纠纷调解和仲裁，适用本法")
    (territorialScope := some "农村土地承包经营纠纷调解和仲裁")

@[legal_model] def art2Para2StemModel : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 2) "2"
    "农村土地承包经营纠纷包括：").literalModel
    "界定农村土地承包经营纠纷包括的六类纠纷。"
    "仅核对第 2 条第 2 款统领句。"
    [.art2Para2DisputeStem]
@[legal_model] def art2Para2StemMap : LegalModel.EnumerationMapping art2Para2StemModel :=
  art2Para2StemModel.mapSingleExplicit "农村土地承包经营纠纷包括" [.art2Para2DisputeStem]
@[norm_projection] def art2Para2StemProjection : LegalModel.EnumerationProjection art2Para2StemModel :=
  art2Para2StemMap.statement .composition "本法"
    (decode := art2Para2StemMap.decodeExact
      "界定农村土地承包经营纠纷的范围，包括六类纠纷"
      "农村土地承包经营纠纷包括")
    (territorialScope := some "农村土地承包经营纠纷")

@[legal_model] def art2Para2ItemsModel : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 2) "2"
    "农村土地承包经营纠纷包括：\n（一）因订立、履行、变更、解除和终止农村土地承包合同发生的纠纷；\n（二）因农村土地承包经营权转包、出租、互换、转让、入股等流转发生的纠纷；\n（三）因收回、调整承包地发生的纠纷；\n（四）因确认农村土地承包经营权发生的纠纷；\n（五）因侵害农村土地承包经营权发生的纠纷；\n（六）法律、法规规定的其他农村土地承包经营纠纷。").literalModel
    "第 2 条第 2 款六项农村土地承包经营纠纷范围全文。"
    "核对第 2 条第 2 款六项纠纷全文。"
    [.art2Para2Item1Contract, .art2Para2Item2Transfer, .art2Para2Item3Recovery,
     .art2Para2Item4Confirmation, .art2Para2Item5Infringement, .art2Para2Item6Other]
@[legal_model] def art2Para2ItemsMap : LegalModel.EnumerationMapping art2Para2ItemsModel :=
  art2Para2ItemsModel.mapAtoms [
    ("（一）因订立、履行、变更、解除和终止农村土地承包合同发生的纠纷", .art2Para2Item1Contract),
    ("（二）因农村土地承包经营权转包、出租、互换、转让、入股等流转发生的纠纷", .art2Para2Item2Transfer),
    ("（三）因收回、调整承包地发生的纠纷", .art2Para2Item3Recovery),
    ("（四）因确认农村土地承包经营权发生的纠纷", .art2Para2Item4Confirmation),
    ("（五）因侵害农村土地承包经营权发生的纠纷", .art2Para2Item5Infringement),
    ("（六）法律、法规规定的其他农村土地承包经营纠纷", .art2Para2Item6Other)
  ]

@[legal_model] def art2Para3Model : LegalModel (List ScopeAwardClause) :=
  scope.reading.source.literalModel
    "因征收集体所有的土地及其补偿发生的纠纷不属于仲裁委员会受理范围。"
    "仅核对第 2 条第 3 款。"
    [.art2Para3ExpropriationExcluded]
@[legal_model] def art2Para3Map : LegalModel.EnumerationMapping art2Para3Model :=
  art2Para3Model.mapSingleExplicit "因征收集体所有的土地及其补偿发生的纠纷，不属于农村土地承包仲裁委员会的受理范围，可以通过行政复议或者诉讼等方式解决"
  [.art2Para3ExpropriationExcluded]
@[norm_projection] def art2Para3Projection : LegalModel.EnumerationProjection art2Para3Model :=
  art2Para3Map.statement .exemption "农村土地承包仲裁委员会"
    (decode := art2Para3Map.decodeExact
      "因征收集体所有的土地及其补偿发生的纠纷不属于受理范围"
      "因征收集体所有的土地及其补偿发生的纠纷，不属于农村土地承包仲裁委员会的受理范围，可以通过行政复议或者诉讼等方式解决")
    (prerequisites := ["纠纷因征收集体所有的土地及其补偿发生"])

@[legal_model] def art10Para1Model : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 10) "1"
    "经调解达成协议的，村民委员会或者乡（镇）人民政府应当制作调解协议书。").literalModel
    "经调解达成协议的，村委会或乡镇人民政府应当制作调解协议书。"
    "仅核对第 10 条第 1 款。"
    [.art10Para1DraftAgreement]
@[legal_model] def art10Para1Map : LegalModel.EnumerationMapping art10Para1Model :=
  art10Para1Model.mapSingleExplicit "经调解达成协议的，村民委员会或者乡（镇）人民政府应当制作调解协议书" [.art10Para1DraftAgreement]
@[norm_projection] def art10Para1Projection : LegalModel.EnumerationProjection art10Para1Model :=
  art10Para1Map.statement .duty "村民委员会或者乡（镇）人民政府"
    (decode := art10Para1Map.decodeExact
      "制作调解协议书"
      "经调解达成协议的，村民委员会或者乡（镇）人民政府应当制作调解协议书")
    (prerequisites := ["经调解达成协议"])

@[legal_model] def art10Para2Model : LegalModel (List ScopeAwardClause) :=
  agreement.reading.source.literalModel
    "调解协议书由双方当事人签名、盖章或按指印并经调解人员签名和调解组织盖章后生效。"
    "仅核对第 10 条第 2 款。"
    [.art10Para2AgreementEffective]
@[legal_model] def art10Para2Map : LegalModel.EnumerationMapping art10Para2Model :=
  art10Para2Model.mapSingleExplicit "调解协议书由双方当事人签名、盖章或者按指印，经调解人员签名并加盖调解组织印章后生效" [.art10Para2AgreementEffective]
@[norm_projection] def art10Para2Projection : LegalModel.EnumerationProjection art10Para2Model :=
  art10Para2Map.statement .procedure "调解协议书"

@[legal_model] def art11Para1Model : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 11) "1"
    "仲裁庭对农村土地承包经营纠纷应当进行调解。调解达成协议的，仲裁庭应当制作调解书；调解不成的，应当及时作出裁决。").literalModel
    "仲裁庭应当调解，达成协议制作调解书，调解不成及时裁决。"
    "仅核对第 11 条第 1 款。"
    [.art11Para1TribunalMediation]
@[legal_model] def art11Para1Map : LegalModel.EnumerationMapping art11Para1Model :=
  art11Para1Model.mapSingleExplicit "仲裁庭对农村土地承包经营纠纷应当进行调解。调解达成协议的，仲裁庭应当制作调解书；调解不成的，应当及时作出裁决"
  [.art11Para1TribunalMediation]
@[norm_projection] def art11Para1Projection : LegalModel.EnumerationProjection art11Para1Model :=
  art11Para1Map.statement .duty "仲裁庭"
    (decode := art11Para1Map.decodeExact
      "对农村土地承包经营纠纷应当进行调解；调解达成协议的，应当制作调解书；调解不成的，应当及时作出裁决"
      "仲裁庭对农村土地承包经营纠纷应当进行调解。调解达成协议的，仲裁庭应当制作调解书；调解不成的，应当及时作出裁决")

@[legal_model] def art11Para2Model : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 11) "2"
    "调解书应当写明仲裁请求和当事人协议的结果。调解书由仲裁员签名，加盖农村土地承包仲裁委员会印章，送达双方当事人。").literalModel
    "调解书应当载明请求和协议结果，由仲裁员签名加盖仲裁委员会印章并送达双方。"
    "仅核对第 11 条第 2 款。"
    [.art11Para2MediationInstrument]
@[legal_model] def art11Para2Map : LegalModel.EnumerationMapping art11Para2Model :=
  art11Para2Model.mapSingleExplicit "调解书应当写明仲裁请求和当事人协议的结果。调解书由仲裁员签名，加盖农村土地承包仲裁委员会印章，送达双方当事人"
  [.art11Para2MediationInstrument]
@[norm_projection] def art11Para2Projection : LegalModel.EnumerationProjection art11Para2Model :=
  art11Para2Map.statement .duty "仲裁庭"
    (decode := art11Para2Map.decodeExact
      "调解书应当写明仲裁请求和当事人协议的结果，由仲裁员签名，加盖农村土地承包仲裁委员会印章，送达双方当事人"
      "调解书应当写明仲裁请求和当事人协议的结果。调解书由仲裁员签名，加盖农村土地承包仲裁委员会印章，送达双方当事人")

@[legal_model] def art11Para3FullModel : LegalModel (List ScopeAwardClause) :=
  receipt.reading.source.literalModel
    "调解书经双方签收即生效，签收前当事人反悔的仲裁庭应当及时作出裁决。"
    "核对第 11 条第 3 款两句全文。"
    [.art11Para3ReceiptEffective, .art11Para3WithdrawalAward]
@[legal_model] def art11Para3FullMap : LegalModel.EnumerationMapping art11Para3FullModel :=
  art11Para3FullModel.mapAtoms [
    ("调解书经双方当事人签收后，即发生法律效力", .art11Para3ReceiptEffective),
    ("在调解书签收前当事人反悔的，仲裁庭应当及时作出裁决", .art11Para3WithdrawalAward)
  ]

@[legal_model] def art11Para3WithdrawalModel : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 11) "3"
    "在调解书签收前当事人反悔的，仲裁庭应当及时作出裁决。").literalModel
    "在调解书签收前当事人反悔的，仲裁庭应当及时作出裁决。"
    "仅核对第 11 条第 3 款反悔裁决分句。"
    [.art11Para3WithdrawalAward]
@[legal_model] def art11Para3WithdrawalMap : LegalModel.EnumerationMapping art11Para3WithdrawalModel :=
  art11Para3WithdrawalModel.mapSingleExplicit "及时作出裁决" [.art11Para3WithdrawalAward]
@[norm_projection] def art11Para3WithdrawalProjection : LegalModel.EnumerationProjection art11Para3WithdrawalModel :=
  art11Para3WithdrawalMap.statement .duty "仲裁庭"
    (prerequisites := ["在调解书签收前当事人反悔"])

@[legal_model] def art13Para1Model : LegalModel (List ScopeAwardClause) :=
  composition.reading.source.literalModel
    "仲裁委员会组成人员中农民代表和法律、经济等相关专业人员不得少于二分之一。"
    "仅核对第 13 条第 1 款。"
    [.art13Para1CommitteeComposition]
@[legal_model] def art13Para1Map : LegalModel.EnumerationMapping art13Para1Model :=
  art13Para1Model.mapSingleExplicit "农村土地承包仲裁委员会由当地人民政府及其有关部门代表、有关人民团体代表、农村集体经济组织代表、农民代表和法律、经济等相关专业人员兼任组成，其中农民代表和法律、经济等相关专业人员不得少于组成人员的二分之一"
  [.art13Para1CommitteeComposition]
@[norm_projection] def art13Para1Projection : LegalModel.EnumerationProjection art13Para1Model :=
  art13Para1Map.statement .duty "农村土地承包仲裁委员会"
    (decode := art13Para1Map.decodeExact
      "由当地人民政府及其有关部门代表、有关人民团体代表、农村集体经济组织代表、农民代表和法律、经济等相关专业人员兼任组成，其中农民代表和法律、经济等相关专业人员不得少于组成人员的二分之一"
      "农村土地承包仲裁委员会由当地人民政府及其有关部门代表、有关人民团体代表、农村集体经济组织代表、农民代表和法律、经济等相关专业人员兼任组成，其中农民代表和法律、经济等相关专业人员不得少于组成人员的二分之一")
    (quantityConstraint := some "农民代表和法律、经济等相关专业人员不得少于组成人员的二分之一")

@[legal_model] def art13Para2Model : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 13) "2"
    "农村土地承包仲裁委员会设主任一人、副主任一至二人和委员若干人。主任、副主任由全体组成人员选举产生。").literalModel
    "仲裁委员会设主任一人、副主任一至二人和委员若干人，主任副主任由全体组成人员选举产生。"
    "仅核对第 13 条第 2 款。"
    [.art13Para2CommitteeOfficers]
@[legal_model] def art13Para2Map : LegalModel.EnumerationMapping art13Para2Model :=
  art13Para2Model.mapSingleExplicit "农村土地承包仲裁委员会设主任一人、副主任一至二人和委员若干人。主任、副主任由全体组成人员选举产生" [.art13Para2CommitteeOfficers]
@[norm_projection] def art13Para2Projection : LegalModel.EnumerationProjection art13Para2Model :=
  art13Para2Map.statement .procedure "农村土地承包仲裁委员会"
    (decode := art13Para2Map.decodeExact
      "设主任一人、副主任一至二人和委员若干人。主任、副主任由全体组成人员选举产生"
      "农村土地承包仲裁委员会设主任一人、副主任一至二人和委员若干人。主任、副主任由全体组成人员选举产生")
    (quantityConstraint := some "主任一人、副主任一至二人")

@[legal_model] def art44Para1Model : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 44) "1"
    "仲裁庭应当根据认定的事实和法律以及国家政策作出裁决并制作裁决书。").literalModel
    "仲裁庭应当根据认定的事实、法律和国家政策作出裁决并制作裁决书。"
    "仅核对第 44 条第 1 款。"
    [.art44Para1AwardBasis]
@[legal_model] def art44Para1Map : LegalModel.EnumerationMapping art44Para1Model :=
  art44Para1Model.mapSingleExplicit "仲裁庭应当根据认定的事实和法律以及国家政策作出裁决并制作裁决书" [.art44Para1AwardBasis]
@[norm_projection] def art44Para1Projection : LegalModel.EnumerationProjection art44Para1Model :=
  art44Para1Map.statement .duty "仲裁庭"
    (decode := art44Para1Map.decodeExact
      "根据认定的事实和法律以及国家政策作出裁决并制作裁决书"
      "仲裁庭应当根据认定的事实和法律以及国家政策作出裁决并制作裁决书")

@[legal_model] def art44Para2MajorityModel : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 44) "2"
    "裁决应当按照多数仲裁员的意见作出").literalModel
    "裁决应当按照多数仲裁员的意见作出。"
    "仅核对第 44 条第 2 款多数意见分句。"
    [.art44Para2MajorityOpinion]
@[legal_model] def art44Para2MajorityMap : LegalModel.EnumerationMapping art44Para2MajorityModel :=
  art44Para2MajorityModel.mapSingleExplicit "裁决应当按照多数仲裁员的意见作出" [.art44Para2MajorityOpinion]
@[norm_projection] def art44Para2MajorityProjection : LegalModel.EnumerationProjection art44Para2MajorityModel :=
  art44Para2MajorityMap.statement .procedure "仲裁庭"
    (decode := art44Para2MajorityMap.decodeExact "按照多数仲裁员的意见作出裁决" "裁决应当按照多数仲裁员的意见作出")

@[legal_model] def art44Para2MinorityModel : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 44) "2"
    "少数仲裁员的不同意见可以记入笔录。").literalModel
    "少数仲裁员的不同意见可以记入笔录。"
    "仅核对第 44 条第 2 款少数意见分句。"
    [.art44Para2MinorityRecord]
@[legal_model] def art44Para2MinorityMap : LegalModel.EnumerationMapping art44Para2MinorityModel :=
  art44Para2MinorityModel.mapSingleExplicit "少数仲裁员的不同意见可以记入笔录" [.art44Para2MinorityRecord]
@[norm_projection] def art44Para2MinorityProjection : LegalModel.EnumerationProjection art44Para2MinorityModel :=
  art44Para2MinorityMap.statement .permission "少数仲裁员"
    (decode := art44Para2MinorityMap.decodeExact "将不同意见记入笔录" "少数仲裁员的不同意见可以记入笔录")

@[legal_model] def art44Para2ChiefModel : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 44) "2"
    "仲裁庭不能形成多数意见时，裁决应当按照首席仲裁员的意见作出。").literalModel
    "仲裁庭不能形成多数意见时裁决应当按照首席仲裁员的意见作出。"
    "仅核对第 44 条第 2 款首席意见分句。"
    [.art44Para2ChiefOpinion]
@[legal_model] def art44Para2ChiefMap : LegalModel.EnumerationMapping art44Para2ChiefModel :=
  art44Para2ChiefModel.mapSingleExplicit "仲裁庭不能形成多数意见时，裁决应当按照首席仲裁员的意见作出" [.art44Para2ChiefOpinion]
@[norm_projection] def art44Para2ChiefProjection : LegalModel.EnumerationProjection art44Para2ChiefModel :=
  art44Para2ChiefMap.statement .procedure "仲裁庭"
    (decode := art44Para2ChiefMap.decodeExact "按照首席仲裁员的意见作出裁决" "仲裁庭不能形成多数意见时，裁决应当按照首席仲裁员的意见作出")
    (prerequisites := ["不能形成多数意见"])

@[legal_model] def art47Para1BaseModel : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 47) "1"
    "仲裁农村土地承包经营纠纷，应当自受理仲裁申请之日起六十日内结束").literalModel
    "仲裁应当自受理仲裁申请之日起六十日内结束。"
    "仅核对第 47 条第 1 款基础期限分句。"
    [.art47Para1SixtyDayLimit]
@[legal_model] def art47Para1BaseMap : LegalModel.EnumerationMapping art47Para1BaseModel :=
  art47Para1BaseModel.mapSingleExplicit "仲裁农村土地承包经营纠纷，应当自受理仲裁申请之日起六十日内结束" [.art47Para1SixtyDayLimit]
@[norm_projection] def art47Para1BaseProjection : LegalModel.EnumerationProjection art47Para1BaseModel :=
  art47Para1BaseMap.statement .procedure "仲裁庭"
    (decode := art47Para1BaseMap.decodeExact "自受理仲裁申请之日起六十日内结束仲裁" "仲裁农村土地承包经营纠纷，应当自受理仲裁申请之日起六十日内结束")
    (proceduralTiming := some "自受理仲裁申请之日起六十日内")
    (quantityConstraint := some "六十日")

@[legal_model] def art47Para1ExtModel : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 47) "1"
    "案情复杂需要延长的，经农村土地承包仲裁委员会主任批准可以延长，并书面通知当事人，但延长期限不得超过三十日。").literalModel
    "案情复杂经主任批准可以延长并书面通知当事人，延长期限不得超过三十日。"
    "仅核对第 47 条第 1 款延长期限分句。"
    [.art47Para1ThirtyDayExtension]
@[legal_model] def art47Para1ExtMap : LegalModel.EnumerationMapping art47Para1ExtModel :=
  art47Para1ExtModel.mapSingleExplicit "案情复杂需要延长的，经农村土地承包仲裁委员会主任批准可以延长，并书面通知当事人，但延长期限不得超过三十日"
  [.art47Para1ThirtyDayExtension]
@[norm_projection] def art47Para1ExtProjection : LegalModel.EnumerationProjection art47Para1ExtModel :=
  art47Para1ExtMap.statement .procedure "农村土地承包仲裁委员会主任"
    (decode := art47Para1ExtMap.decodeExact "批准延长仲裁期限，并书面通知当事人" "案情复杂需要延长的，经农村土地承包仲裁委员会主任批准可以延长，并书面通知当事人，但延长期限不得超过三十日")
    (prerequisites := ["案情复杂需要延长"])
    (quantityConstraint := some "延长期限不得超过三十日")

@[legal_model] def art48Para1SuitModel : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 48) "1"
    "当事人不服仲裁裁决的，可以自收到裁决书之日起三十日内向人民法院起诉。").literalModel
    "当事人不服仲裁裁决的可以自收到裁决书之日起三十日内向人民法院起诉。"
    "仅核对第 48 条第 1 款起诉权分句。"
    [.art48Para1ThirtyDaySuit]
@[legal_model] def art48Para1SuitMap : LegalModel.EnumerationMapping art48Para1SuitModel :=
  art48Para1SuitModel.mapSingleExplicit "当事人不服仲裁裁决的，可以自收到裁决书之日起三十日内向人民法院起诉" [.art48Para1ThirtyDaySuit]
@[norm_projection] def art48Para1SuitProjection : LegalModel.EnumerationProjection art48Para1SuitModel :=
  art48Para1SuitMap.statement .right "当事人"
    (decode := art48Para1SuitMap.decodeExact
      "向人民法院起诉"
      "当事人不服仲裁裁决的，可以自收到裁决书之日起三十日内向人民法院起诉")
    (prerequisites := ["不服仲裁裁决"])
    (proceduralTiming := some "自收到裁决书之日起三十日内")
    (quantityConstraint := some "三十日")

@[legal_model] def art48Para1EffectModel : LegalModel (List ScopeAwardClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 48) "1"
    "逾期不起诉的，裁决书即发生法律效力。").literalModel
    "逾期不起诉的，裁决书即发生法律效力。"
    "仅核对第 48 条第 1 款生效分句。"
    [.art48Para1OverdueEffective]
@[legal_model] def art48Para1EffectMap : LegalModel.EnumerationMapping art48Para1EffectModel :=
  art48Para1EffectModel.mapSingleExplicit "逾期不起诉的，裁决书即发生法律效力" [.art48Para1OverdueEffective]
@[norm_projection] def art48Para1EffectProjection : LegalModel.EnumerationProjection art48Para1EffectModel :=
  art48Para1EffectMap.statement .effect "裁决书"
    (decode := art48Para1EffectMap.decodeExact
      "发生法律效力"
      "逾期不起诉的，裁决书即发生法律效力")
    (prerequisites := ["逾期不起诉"])
    (proceduralTiming := some "逾期")

end CnLaw.Semantics.RuralLandArbitration.ScopeAward
