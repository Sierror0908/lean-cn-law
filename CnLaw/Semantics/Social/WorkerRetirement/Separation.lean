import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 国务院关于工人退休、退职的暂行办法（国发〔1978〕104号，通知落款 1978-06-02）
决议原则批准的历史文本，第1条第4项、第5、6条及第11、14条节选。
https://www.gd.gov.cn/zwgk/wjk/zcfgk/content/post_2531473.html （引文底本）
限已核定属于办法范围的工人。先判断退休、退职条件，再按实际办理状态核对待遇。
金额输入为整数分，月生活费保留分母5。不给出现行退休年龄、病残津贴或养老金结论。
-/

namespace CnLaw.Semantics.WorkerRetirement.Separation
open CnLaw CnLaw.Organization

@[legal_source] def approval : LawSource.SourceText where
  provision := ⟨.registered "cn_06_001", "1978-05-24", .body, "2"⟩
  quotation := "第五届全国人民代表大会常务委员会第二次会议决定：原则批准《国务院关于工人退休、退职的暂行办法》。"

/-- 同一工人的完全丧失劳动能力事实及两项证明手续。 -/
@[legal_model] structure Evidence where
  total : FactStatus
  hospital : FactStatus
  committee : FactStatus

@[legal_model] def certified (e : Evidence) : FactStatus :=
  e.total.and (e.hospital.and e.committee)

/-- 仅判断因工致残这一条退休路径。 -/
@[legal_model] def injuryRetirement : LegalModel (Evidence → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "guofa-1978-104-workers" "国务院关于工人退休、退职的暂行办法",
        "1978-06-02", 1, "1.4"⟩,
        "（四）因工致残，由医院证明，并经劳动鉴定委员会确认，完全丧失劳动能力的。"⟩
     methods := [.literal]
     supporting := [⟨approval, .relatedProvision, "决议原则批准本办法。"⟩,
       ⟨⟨⟨.pending "guofa-1978-104-workers" "国务院关于工人退休、退职的暂行办法",
          "1978-06-02", 1, "1"⟩,
          "全民所有制企业、事业单位和国家机关、人民团体的工人，符合下列条件之一的，应该退休："⟩,
        .relatedProvision, "统领句限定主体，任一项即足。"⟩]
     conclusion := "因工致残须同时满足完全失能及两项证明要求，本项未列年龄和工龄。"
     scopeNote := "仅第一条所列工人，不判断其他项或现行工伤待遇。"
     externalFacts := ["因工致残、完全失能、医院证明与劳动鉴定委员会确认。"] },
   fun e injury => injury.and (certified e)⟩

theorem injury_iff (e : Evidence) (i : FactStatus) :
    injuryRetirement.expected e i = .established ↔
      i = .established ∧ e.total = .established ∧
      e.hospital = .established ∧ e.committee = .established := by
  simp only [injuryRetirement, certified, FactStatus.and_eq_established_iff]

/-- 其他退休条件由外部合并核定，含特殊退休路径。不得以未办退休替代不具备退休条件。 -/
@[legal_model] def mustSeparate : LegalModel (Evidence → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := injuryRetirement.reading.source.atPosition 5 "1"
        "不具备退休条件，由医院证明，并经劳动鉴定委员会确认，完全丧失劳动能力的工人，应该退职。"
     methods := [.literal, .systematic]
     supporting := [⟨injuryRetirement.reading.source, .relatedProvision, "因工退休也排除退职。"⟩,
       ⟨approval, .relatedProvision, "原则批准的工人办法。"⟩]
     conclusion := "排除因工路径及所有其他退休条件后，仍须完全失能和两项证明。"
     scopeNote := "仅判断历史退职义务，不推定手续已办。"
     externalFacts := ["同一失能证据、因工致残、其余退休条件是否至少满足一项。"] },
   fun e injury other => (certified e).and ((injuryRetirement.expected e injury).or other).not⟩

theorem separation_iff (e : Evidence) (i o : FactStatus) :
    mustSeparate.expected e i o = .established ↔
      certified e = .established ∧ i = .negated ∧ o = .negated := by
  simp only [mustSeparate, injuryRetirement]
  cases certified e <;> cases i <;> cases o <;> decide

theorem injury_excludes_separation (e : Evidence) (i o : FactStatus)
    (h : injuryRetirement.expected e i = .established) :
    mustSeparate.expected e i o = .negated := by
  simp only [mustSeparate, h]
  cases certified e <;> rfl

theorem unresolved_routes (e : Evidence) (h : certified e = .established) :
    mustSeparate.expected e .undetermined .negated = .undetermined ∧
    mustSeparate.expected e .negated .undetermined = .undetermined := by
  simp only [mustSeparate, injuryRetirement, h]
  decide

example : mustSeparate.expected ⟨.established, .established, .undetermined⟩
    .negated .negated = .undetermined := by decide

/-- 已按本办法退职。返回月生活费（分）的分子，固定分母5，不作分以下舍入。 -/
@[legal_model] def monthlyNumerator : LegalModel (Nat → Nat) :=
  ⟨{ source := injuryRetirement.reading.source.atPosition 5 "1"
        "退职后，按月发给相当于本人标准工资百分之四十的生活费，低于二十元的，按二十元发给。"
     methods := [.literal]
     supporting := [⟨approval, .relatedProvision, "原则批准的工人办法。"⟩]
     conclusion := "先取工资的五分之二，再保底二千分。"
     scopeNote := "仅核退职后生活费，不核退休费。"
     assumptions := ["以五倍分值精确比较。"]
     externalFacts := ["本人月标准工资（分）。"] },
   fun wage => max (2 * wage) (5 * 2000)⟩

theorem floor_iff (w : Nat) :
    monthlyNumerator.expected w = 10000 ↔ w ≤ 5000 := by
  simp only [monthlyNumerator]
  omega

theorem above_floor (w : Nat) (h : 5000 < w) :
    monthlyNumerator.expected w = 2 * w ∧ 10000 < monthlyNumerator.expected w := by
  simp only [monthlyNumerator]
  omega

/-- 核对原已按规定退职者是否保留原待遇；旧额、工资都已核定时，即使身份未明，
两条路径金额相同仍可确定金额。结果为候选月额（五倍分值）是否符合。 -/
@[legal_model] def transition : LegalModel (FactStatus → Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := injuryRetirement.reading.source.atPosition 14 "1"
        "已按有关规定办理了退职的工人，其待遇一律不再变动。"
     methods := [.literal, .systematic]
     supporting := [⟨monthlyNumerator.reading.source, .relatedProvision, "新办退职的月额。"⟩,
       ⟨approval, .relatedProvision, "原则批准的工人办法。"⟩]
     conclusion := "原已退职者维持原待遇，不套退休调标或新办退职保底。"
     scopeNote := "限原已按规定退职与本办法新办退职两种情形，只比较生活费。"
     externalFacts := ["是否属原已退职、原月额（分）、工资（分）、待验月额分子。"] },
   fun prior old wage proposed =>
     let kept := FactStatus.ofBool (decide (proposed = 5 * old))
     let fresh := FactStatus.ofBool (decide (proposed = monthlyNumerator.expected wage))
     if kept = fresh then kept else (prior.and kept).or (prior.not.and fresh)⟩

theorem transition_cases (old w p : Nat) :
    transition.expected .established old w p = FactStatus.ofBool (decide (p = 5 * old)) ∧
    transition.expected .negated old w p =
      FactStatus.ofBool (decide (p = monthlyNumerator.expected w)) := by
  simp only [transition]
  cases decide (p = 5 * old) <;> cases decide (p = monthlyNumerator.expected w) <;> decide

theorem prior_below_floor (old w : Nat) (h : old < 2000) :
    transition.expected .established old w (monthlyNumerator.expected w) = .negated ∧
    transition.expected .undetermined old w (monthlyNumerator.expected w) = .undetermined := by
  have ne : monthlyNumerator.expected w ≠ 5 * old := by simp only [monthlyNumerator]; omega
  simp [transition, ne, FactStatus.ofBool, FactStatus.and, FactStatus.or, FactStatus.not]

/-- 已退休工人的一次性安家补助标准。路线事实为从大中城市到农村。
一般标准与特殊路线分别检验，不把未知路线默认为一般。 -/
@[legal_model] def retirementMove : LegalModel (FactStatus → FactStatus → Nat → FactStatus) :=
  ⟨{ source := injuryRetirement.reading.source.atPosition 6 "1"
        "退休工人易地安家的，一般由原工作单位一次发给一百五十元的安家补助费，从大中城市到农村安家的，发给三百元。"
     methods := [.literal]
     supporting := [⟨approval, .relatedProvision, "原则批准的工人办法。"⟩]
     conclusion := "特殊路线适用三百元，替代一般的一百五十元。"
     scopeNote := "仅查明示标准，不断言一般规则没有例外或已由原单位支付。"
     externalFacts := ["易地安家、特殊路线、拟发金额（分）。"] },
   fun moved rural amount => moved.and
     (if amount = 30000 then rural else if amount = 15000 then rural.not else .negated)⟩

/-- 已退职工人可以发给的金额，不推断必须发放。 -/
@[legal_model] def separationMove : LegalModel (FactStatus → Nat → Nat → FactStatus) :=
  ⟨{ source := injuryRetirement.reading.source.atPosition 6 "2"
        "退职工人易地安家的，可以发给相当于本人两个月标准工资的安家补助费。"
     methods := [.literal]
     supporting := [⟨retirementMove.reading.source, .relatedProvision, "第一款路线分档仅列退休工人。"⟩,
       ⟨approval, .relatedProvision, "原则批准的工人办法。"⟩]
     conclusion := "易地安家时可发两个月标准工资，路线不改变本款数额。"
     scopeNote := "仅第二款许可，不判断实际给付。"
     externalFacts := ["易地安家、月标准工资和拟发金额（分）。"] },
   fun moved wage amount => moved.and (FactStatus.ofBool (decide (amount = 2 * wage)))⟩

theorem retirement_routes (m r : FactStatus) (a : Nat) :
    retirementMove.expected m r a = .established ↔ m = .established ∧
      ((a = 30000 ∧ r = .established) ∨ (a = 15000 ∧ r = .negated)) := by
  simp only [retirementMove, FactStatus.and_eq_established_iff]
  by_cases h : a = 30000
  · simp [h]
  by_cases k : a = 15000 <;> cases r <;> simp [h, k, FactStatus.not]

theorem separation_move_iff (m : FactStatus) (w a : Nat) :
    separationMove.expected m w a = .established ↔ m = .established ∧ a = 2 * w := by
  simp only [separationMove, FactStatus.and_eq_established_iff]
  by_cases h : a = 2 * w <;> simp [h, FactStatus.ofBool]

example : retirementMove.expected .established .undetermined 15000 = .undetermined ∧
    separationMove.expected .established 5000 15000 = .negated ∧
    separationMove.expected .established 5000 10000 = .established := by decide

/-- 已退休或退职工人，同期金额。前两项分别是街道、社队集体所有制单位有用工需要、
工作力所能及。待遇分子按固定分母5输入，报酬和在职标准工资为分。 -/
@[legal_model] def payWithinLimit :
    LegalModel (FactStatus → FactStatus → Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := injuryRetirement.reading.source.atPosition 11 "1"
        "街道、社队集体所有制单位如果需要退休、退职工人从事力所能及的工作，可以付给一定的报酬，但连同本人退休费或退职生活费在内，不能超过本人在职时的标准工资。"
     methods := [.literal, .systematic]
     supporting := [⟨monthlyNumerator.reading.source, .relatedProvision, "新办退职时计入保底后的全额。"⟩,
       ⟨transition.reading.source, .relatedProvision, "原已退职者须取保留额。"⟩,
       ⟨approval, .relatedProvision, "原则批准的工人办法。"⟩]
     conclusion := "用工需要和能力范围均须满足，待遇与报酬之和可等于原工资。"
     scopeNote := "仅查本句许可条件和上限。零报酬仅作算术测试，不推论待遇应减发。"
     assumptions := ["统一为同一月比较，不把安家补助计入月待遇。"]
     externalFacts := ["单位及需要、工作能力、实际适用月待遇、拟付报酬和在职时标准工资。"] },
   fun need able benefit pay wage =>
     (need.and able).and (FactStatus.ofBool (decide (benefit + 5 * pay ≤ 5 * wage)))⟩

theorem pay_iff (n a : FactStatus) (b p w : Nat) :
    payWithinLimit.expected n a b p w = .established ↔
      (n = .established ∧ a = .established) ∧ b + 5 * p ≤ 5 * w := by
  simp only [payWithinLimit, FactStatus.and_eq_established_iff]
  by_cases h : b + 5 * p ≤ 5 * w <;> simp [h, FactStatus.ofBool]

/-- 新办退职者的可行区间同时受保底额与比例额限制，包括零工资。 -/
theorem feasible_pay (w p : Nat) :
    payWithinLimit.expected .established .established (monthlyNumerator.expected w) p w =
      .established ↔ 2000 + p ≤ w ∧ 5 * p ≤ 3 * w := by
  rw [pay_iff]
  simp only [monthlyNumerator, true_and]
  omega

/-- 若标准工资低于保底额，连零报酬也无法满足合计上限。仅为条件性反例。 -/
theorem floor_exceeds_cap (w p : Nat) (h : w < 2000) :
    payWithinLimit.expected .established .established (monthlyNumerator.expected w) p w =
      .negated := by
  have over : ¬ monthlyNumerator.expected w + 5 * p ≤ 5 * w := by
    simp only [monthlyNumerator]
    omega
  simp [payWithinLimit, over, FactStatus.ofBool, FactStatus.and]

theorem positive_pay_iff (w : Nat) :
    (∃ p, 0 < p ∧ payWithinLimit.expected .established .established
      (monthlyNumerator.expected w) p w = .established) ↔ 2000 < w := by
  simp only [feasible_pay]
  constructor
  · rintro ⟨p, hp, h, _⟩
    omega
  · intro h
    exact ⟨1, by omega, by omega, by omega⟩

example : monthlyNumerator.expected 4999 = 10000 ∧ monthlyNumerator.expected 5000 = 10000 ∧
    monthlyNumerator.expected 5001 = 10002 := by decide

-- 以批准决议和办法分列的位置回查引文，防止金额不变而误移条款。
example :
    approval.provision.article = .body ∧
    (injuryRetirement.reading.supporting.map fun t => t.source.provision.article) = [.body, 1] ∧
    ([injuryRetirement.reading.source, mustSeparate.reading.source, monthlyNumerator.reading.source,
      transition.reading.source, retirementMove.reading.source, separationMove.reading.source,
      payWithinLimit.reading.source].map fun s => (s.provision.article, s.provision.paragraph)) =
      [(1, "1.4"), (5, "1"), (5, "1"), (14, "1"), (6, "1"), (6, "2"), (11, "1")] := by decide

end CnLaw.Semantics.WorkerRetirement.Separation
