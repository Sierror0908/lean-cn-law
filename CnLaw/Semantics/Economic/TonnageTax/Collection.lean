import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国船舶吨税法》2018-10-26 修正版
https://gss.mof.gov.cn/gszhs/falvlagui/202012/t20201231_3638669.htm

第1、3、4、8条查入港、税率类别与申领，第10、14条分开查延期和继续有效，
第12、17条查缴清、补追征及海关发现多征后的通知。限同一船舶、同一笔税款。
第1条只识别征税范围。免税与实际应付余额另核，以下各程序以相应法定主体为限。
-/

namespace CnLaw.Semantics.Economic.TonnageTax.Collection
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] def taxable : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 1, "1"⟩,
        "自中华人民共和国境外港口进入境内港口的船舶（以下称应税船舶），应当依照本法缴纳船舶吨税（以下简称吨税）。"⟩
     methods := [.literal]
     conclusion := "同一航次必须兼具境外港口来源和境内港口进入事实。"
     scopeNote := "只判应税船舶身份，不排除免税。"
     externalFacts := ["起运港在境外、进入境内港口。"] },
   fun abroad entered => abroad.and entered⟩

theorem voyage_iff (a e : FactStatus) :
    taxable.expected a e = .established ↔ a = .established ∧ e = .established :=
  FactStatus.and_eq_established_iff a e

@[legal_model, legal_non_action] inductive Rate where
  | preferential
  | ordinary
  deriving DecidableEq

@[legal_model] def rates : LegalModel (List Rate) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 3, "1"⟩,
        "吨税设置优惠税率和普通税率。"⟩
     methods := [.literal]
     conclusion := "两类税率分别对应后两款。"
     scopeNote := "不计算具体税额。" },
   [.preferential, .ordinary]⟩

@[legal_model] def rateTerms : LegalModel.EnumerationMapping rates :=
  { entries := [("优惠税率", [.preferential]), ("普通税率", [.ordinary])] }

/-- 签约及互惠条款须对应同一船籍国（地区）的同一文件。 -/
@[legal_model] def rate : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Rate) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 3, "2"⟩,
        "中华人民共和国籍的应税船舶，船籍国（地区）与中华人民共和国签订含有相互给予船舶税费最惠国待遇条款的条约或者协定的应税船舶，适用优惠税率。"⟩
     supporting := [⟨⟨⟨.registered "cn_05_051", "2018-10-26", 3, "3"⟩,
        "其他应税船舶，适用普通税率。"⟩, .relatedProvision, "普通税率只覆盖其余应税船舶。"⟩]
     methods := [.literal, .systematic]
     conclusion := "中国籍独立满足优惠条件。另一途径须签有条约或协定且其中含相互给予船舶税费最惠国待遇条款。"
     scopeNote := "身份未确认为应税或优惠条件未定时不选税率。"
     externalFacts := ["应税身份、中国籍、船籍国（地区）与中国签约及相应条款，按全部有关文件核实。"] },
   fun subject chinese signed clause =>
     if subject = .established then
       match chinese.or (signed.and clause) with
       | .established => some .preferential
       | .negated => some .ordinary
       | .undetermined => none
     else none⟩

theorem rate_routes (s c t m : FactStatus) :
    (rate.expected s c t m = some .preferential ↔
      s = .established ∧ (c = .established ∨ (t = .established ∧ m = .established))) ∧
    (rate.expected s c t m = some .ordinary ↔
      s = .established ∧ c = .negated ∧ (t = .negated ∨ m = .negated)) := by
  cases s <;> cases c <;> cases t <;> cases m <;> decide

theorem rate_pending (s c t m : FactStatus) :
    rate.expected s c t m = none ↔
      s ≠ .established ∨ c.or (t.and m) = .undetermined := by
  cases s <;> cases c <;> cases t <;> cases m <;> decide

/-- 每次申报独立检查。每个不同的拟选期限对应一项是否符合附表的核定结果。 -/
@[legal_model] def choice : LegalModel (FactStatus → Option (List FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 4, "2"⟩,
        "应税船舶负责人在每次申报纳税时，可以按照《吨税税目税率表》选择申领一种期限的吨税执照。"⟩
     methods := [.literal]
     conclusion := "负责人每次可选一种表内期限。空选或同时选多种均不构成一次合格选择。"
     scopeNote := "只核选择是否符合授权，不从未选择推定违法。"
     externalFacts := ["本次是否为应税船舶负责人申报、完整去重选择及逐项附表核对结果。"] },
   fun actor terms =>
     if actor = .established then
       match terms with
       | none => .undetermined
       | some [listed] => listed
       | _ => .negated
     else .undetermined⟩

theorem one_only (a b : FactStatus) (xs : List FactStatus) :
    choice.expected .established (some [a]) = a ∧
    choice.expected .established (some (a :: b :: xs)) = .negated ∧
    choice.expected a none = .undetermined := by
  cases a <;> exact ⟨rfl, rfl, rfl⟩

theorem choice_subject (a : FactStatus) (terms : Option (List FactStatus))
    (h : a ≠ .established) : choice.expected a terms = .undetermined := by
  simp [choice, h]

example : choice.expected .established (some []) = .negated := rfl

@[legal_model] def accrual : LegalModel (FactStatus → FactStatus → Ymd → Option Ymd) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 8, "1"⟩,
        "吨税纳税义务发生时间为应税船舶进入港口的当日。"⟩
     supporting := [⟨taxable.reading.source, .relatedProvision, "进入港口的应税船舶。"⟩]
     methods := [.systematic]
     conclusion := "应税身份已确认时取实际入港当日。"
     scopeNote := "不据此确定缴款凭证填发日或免税后的税额。"
     externalFacts := ["航次起讫事实和入港日期。"] },
   fun a e d => if taxable.expected a e = .established ∧ d.valid then some d else none⟩

theorem entry_day (a e : FactStatus) (d : Ymd) :
    (accrual.expected a e d = some d ↔ a = .established ∧ e = .established ∧ d.valid) ∧
    (accrual.expected a e d = none ↔ a ≠ .established ∨ e ≠ .established ∨ d.valid = false) := by
  simp [accrual, voyage_iff, and_assoc]
  cases a <;> cases e <;> simp

example : accrual.expected .established .established ⟨2025, 2, 29⟩ = none := by decide

/-- 第10条第1项的四种事由，允许同一天并存。 -/
@[legal_model, legal_non_action] inductive Cause where
  | refuge
  | quarantine
  | repair
  | alteration
  deriving DecidableEq

@[legal_model] def causes : LegalModel (List Cause) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 10, "1.1"⟩,
        "（一）避难、防疫隔离、修理、改造，并不上下客货；"⟩
     methods := [.literal]
     conclusion := "四种情形共用不上下客货条件。"
     scopeNote := "仅第1项，不处理征用。" },
   [.refuge, .quarantine, .repair, .alteration]⟩

@[legal_model] def causeTerms : LegalModel.EnumerationMapping causes :=
  { entries := [("避难", [.refuge]), ("防疫隔离", [.quarantine]),
                ("修理", [.repair]), ("改造", [.alteration])] }

/-- 逐日判断该日是否计入海关批注延长的实际天数。 -/
@[legal_model] def extensionDay :
    LegalModel (FactStatus → (Cause → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 10, "1"⟩,
        "在吨税执照期限内，应税船舶发生下列情形之一的，海关按照实际发生的天数批注延长吨税执照期限："⟩
     supporting := [⟨causes.reading.source, .relatedProvision, "第1项事由和客货限制。"⟩]
     methods := [.systematic]
     conclusion := "在执照期限内，当日具备任一列明事由且既不上下客也不上下货，按本项计一天。"
     scopeNote := "仅应税船舶第1项路径。证明材料另核，同一天不按事由重复累计。"
     externalFacts := ["当日处于执照期内、各事由、是否上下客、是否上下货。"] },
   fun active facts passengers cargo =>
     let reason := (causes.expected.map facts).foldr FactStatus.or .negated
     active.and (reason.and (passengers.not.and cargo.not))⟩

theorem repair_day (a p c : FactStatus) :
    extensionDay.expected a (fun r => if r = .repair then .established else .undetermined) p c =
      .established ↔ a = .established ∧ p = .negated ∧ c = .negated := by
  cases a <;> cases p <;> cases c <;> decide

@[legal_model] def continuation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 14, "1"⟩,
        "应税船舶在吨税执照期限内，因修理、改造导致净吨位变化的，吨税执照继续有效。应税船舶办理出入境手续时，应当提供船舶经过修理、改造的证明文件。"⟩
     methods := [.literal]
     conclusion := "期内因修理或改造导致净吨位变化，执照继续有效。该情形办理出入境手续还应提供证明。"
     scopeNote := "仅判断本条所述情形，不触发不等于执照失效。"
     externalFacts := ["是否期内、净吨位变化是否由修理或改造导致、是否办理出入境手续。"] },
   fun active caused clearance =>
     let continues := active.and caused
     (continues, continues.and clearance)⟩

theorem proof_at_clearance (a n c : FactStatus) :
    (continuation.expected a n c).2 = .established ↔
      (a = .established ∧ n = .established) ∧ c = .established := by
  cases a <;> cases n <;> cases c <;> decide

/-- 即使修理改变净吨位，当日上下货也不计入第10条第1项延长天数。 -/
theorem valid_without_extension (f : Cause → FactStatus) (p c : FactStatus) :
    continuation.expected .established .established c = (.established, c) ∧
    extensionDay.expected .established f p .established = .negated := by
  constructor
  · cases c <;> rfl
  · change FactStatus.and .established
      (((causes.expected.map f).foldr FactStatus.or .negated).and (p.not.and .negated)) = _
    cases (causes.expected.map f).foldr FactStatus.or .negated <;> cases p <;> rfl

/-- 精确保存分的万分之一，避免预先取整。 -/
@[legal_auxiliary "将固定本金、万分率分子和计息天数相乘，不作舍入。"]
def scaledCharge (fen numerator days : Nat) := fen * numerator * days

/-- 以凭证填发起依法计入的日数核验一次缴清。第二项为滞纳金（万分之一分）。 -/
@[legal_model] def payment : LegalModel (Option Nat → Nat → Option (Bool × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 12, "1"⟩,
        "应税船舶负责人应当自海关填发吨税缴款凭证之日起十五日内缴清税款。未按期缴清税款的，自滞纳税款之日起至缴清税款之日止，按日加收滞纳税款万分之五的税款滞纳金。"⟩
     methods := [.literal]
     conclusion := "十五日内含末日。逾期从首个滞纳日计至缴清当日，每日计滞纳税款万分之五。"
     scopeNote := "应税船舶负责人一次缴清，滞纳本金不变。未决日数不推定为零。"
     assumptions := ["经核定的计日序号在末日为15，之后按实际滞纳日连续增加。"]
     externalFacts := ["海关填发凭证至缴清的计日结果（含起算与顺延核定）、本金（分）。"] },
   fun elapsed fen => elapsed.map fun d =>
     (decide (d ≤ 15), scaledCharge fen 5 (d - 15))⟩

theorem payment_limits (fen : Nat) :
    payment.expected none fen = none ∧
    payment.expected (some 14) fen = some (true, 0) ∧
    payment.expected (some 15) fen = some (true, 0) ∧
    payment.expected (some 16) fen = some (false, fen * 5) := by
  simp [payment, scaledCharge]

theorem timely_iff (fen d : Nat) :
    payment.expected (some d) fen = some (true, 0) ↔ d ≤ 15 := by
  by_cases h : d ≤ 15
  · simp [payment, h, Nat.sub_eq_zero_of_le h, scaledCharge]
  · simp [payment, h]

theorem late_amount (fen k : Nat) :
    payment.expected (some (16 + k)) fen = some (false, fen * 5 * (k + 1)) := by
  have h : ¬16 + k ≤ 15 := by omega
  simp [payment, scaledCharge, h, show 16 + k - 15 = k + 1 by omega]

example : payment.expected (some 17) 10000 = some (false, 100000) := by decide

/-- 从已确定的起点到拟实施日以自然日差表示。日差为零即起点当天。 -/
@[legal_auxiliary "比较起点加非负日差与日历计算结果，保留计算失败。"]
def byEnd (start : Ymd) (elapsed : Nat) (limit : TimeOutcome Ymd) : FactStatus :=
  match limit with
  | .unknown _ => .undetermined
  | .determined last => .ofBool (decide (start.toOrdinal + elapsed ≤ last.toOrdinal))

/-- 先核实海关发现少征或漏征，再按应税船舶违规与短征之间的因果关系分流。
依次输出期内应补征、期内可追征。逾期仅否定相应期间条件。 -/
@[legal_model] def recovery :
    LegalModel (FactStatus → FactStatus → Ymd → Nat → StartRule → HolidayPolicy →
      DaySchedule → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 17, "1"⟩,
        "海关发现少征或者漏征税款的，应当自应税船舶应当缴纳税款之日起一年内，补征税款。但因应税船舶违反规定造成少征或者漏征税款的，海关可以自应当缴纳税款之日起三年内追征税款，并自应当缴纳税款之日起按日加征少征或者漏征税款万分之五的税款滞纳金。"⟩
     methods := [.literal]
     conclusion := "一般补征义务限一年，违规造成短征则适用三年追征权限。两者均从应缴日算至实施日，含末日。"
     scopeNote := "仅核海关已发现的短征。事实未确认不判断权限，不以发现日重启期间。"
     assumptions := ["由外部核定起算日是否计入及节假日政策。按公历年计算。"]
     externalFacts := ["海关是否已发现少征或漏征、是否因应税船舶违规造成、应缴日、实施时日差、日历。"] },
   fun found violation due elapsed rule policy cal =>
     let withinYears := fun n => byEnd due elapsed (computePeriodEnd due (.years n) rule policy cal)
     if found = .established then
       (violation.not.and (withinYears 1), violation.and (withinYears 3))
     else (.undetermined, .undetermined)⟩

theorem recovery_pending (v : FactStatus) (d : Ymd) (k : Nat) (r : StartRule)
    (p : HolidayPolicy) (s : DaySchedule) :
    recovery.expected .undetermined v d k r p s = (.undetermined, .undetermined) ∧
    (d.valid = false → recovery.expected .established v d k r p s =
      (v.not.and .undetermined, v.and .undetermined)) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [recovery, computePeriodEnd, computeRawPeriodEnd, h, byEnd]


/-- 对两条路径同时验证末日前、当日、次日。n 为从应缴日至末日前一天的日差。 -/
theorem recovery_edges (d last : Ymd) (n : Nat) (r : StartRule) (p : HolidayPolicy)
    (s : DaySchedule) (v : Bool)
    (h : computePeriodEnd d (.years (if v then 3 else 1)) r p s = .determined last)
    (days : last.toOrdinal = d.toOrdinal + n + 1) :
    let test := fun k => recovery.expected .established (.ofBool v) d k r p s
    let inside : FactStatus × FactStatus :=
      if v then (.negated, .established) else (.established, .negated)
    test n = inside ∧ test (n + 1) = inside ∧ test (n + 2) = (.negated, .negated) := by
  have a : d.toOrdinal + n ≤ last.toOrdinal := by omega
  have b : d.toOrdinal + (n + 1) ≤ last.toOrdinal := by omega
  have c : ¬d.toOrdinal + (n + 2) ≤ last.toOrdinal := by omega
  cases v <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
    simp [recovery, h, byEnd, a, b, c, FactStatus.ofBool] <;> repeat' constructor

-- 跨闰日，同一日差下普通补征已过期，违规追征仍在期内。
example :
    let test := fun v => recovery.expected .established v ⟨2023, 3, 1⟩ 367
      .excludeStartDay .noRollover (fun _ => .unknown)
    test .negated = (.negated, .negated) ∧ test .established = (.negated, .established) ∧
    test .undetermined = (.negated, .undetermined) := by decide

/-- 仅对已依法实施的违规追征计算，自应缴日起的计征天数独立核定。 -/
@[legal_model] def recoveryCharge : LegalModel (FactStatus → Nat → Nat → Option Nat) :=
  ⟨{ source := recovery.reading.source
     methods := [.literal]
     conclusion := "违规追征按少征漏征税款每日万分之五加征，不再扣十五日。"
     scopeNote := "只算已核准的追征，未确认不输出金额。单位为万分之一分。"
     externalFacts := ["是否依法实施违规追征、少征漏征本金（分）、自应缴日起计征天数。"] },
   fun pursued fen days =>
     if pursued = .established then some (scaledCharge fen 5 days) else none⟩

theorem distinct_clocks (fen days : Nat) (v : FactStatus) :
    recoveryCharge.expected .established fen days = some (fen * 5 * days) ∧
    (recoveryCharge.expected v fen days = none ↔ v ≠ .established) ∧
    payment.expected (some 15) fen = some (true, 0) := by
  cases v <;> simp [recoveryCharge, scaledCharge, payment]

/-- 海关发现多征后，先核通知时限，再核及时通知和加算利息是否同时满足。 -/
@[legal_model] def refund : LegalModel (Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 17, "2"⟩,
        "海关发现多征税款的，应当在二十四小时内通知应税船舶办理退还手续，并加算银行同期活期存款利息。"⟩
     methods := [.literal]
     conclusion := "海关发现多征至通知办理退还手续不超过二十四小时，另须加算银行同期活期存款利息。"
     scopeNote := "只查海关主动发现路径，通知合时不证明已加息或已退款。"
     externalFacts := ["发现至通知的秒数（不明为未定）、法定利息是否已加算。"] },
   fun seconds interest =>
     let timely := match seconds with
       | none => FactStatus.undetermined
       | some t => .ofBool (decide (t ≤ 24 * 60 * 60))
     (timely, timely.and interest)⟩

theorem refund_edges (i : FactStatus) :
    refund.expected (some 86399) i = (.established, i) ∧
    refund.expected (some 86400) i = (.established, i) ∧
    refund.expected (some 86401) i = (.negated, .negated) ∧
    (refund.expected none i).1 = .undetermined := by
  cases i <;> decide

-- 法源定位回归。仅扰动条号不会改变计算结果，须另查主引、辅引及项号。
example :
    ([taxable.reading.source, rates.reading.source, rate.reading.source,
      choice.reading.source, accrual.reading.source, causes.reading.source,
      extensionDay.reading.source, continuation.reading.source, payment.reading.source,
      recovery.reading.source, recoveryCharge.reading.source, refund.reading.source] ++
      rate.reading.supporting.map (·.source)).map
        (fun x => (x.provision.article, x.provision.paragraph)) =
      [(1, "1"), (3, "1"), (3, "2"), (4, "2"), (8, "1"), (10, "1.1"),
       (10, "1"), (14, "1"), (12, "1"), (17, "1"), (17, "1"), (17, "2"), (3, "3")] := by
  decide


/-! ## 补齐所涉条款其余款项实体规则（第4条第1款、第8条第2款、第10条第1款第2项、第17条第3—4款） -/

/-- 第4条第1款：按船舶净吨位与吨税执照期限两项法定计税要素核验是否具备计征条件。 -/
@[legal_model] def levyBasis : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_051", "2018-10-26"⟩ 4 "1"
        "吨税按照船舶净吨位和吨税执照期限征收。"
     methods := [.literal]
     conclusion := "征收吨税须同时核定船舶净吨位与吨税执照期限两项法定依据。"
     scopeNote := "仅核两项法定计征基础是否具备且为正值，具体税率金额依附表另计。"
     externalFacts := ["经核定的船舶净吨位（正整数）、所申领吨税执照期限（正整数）。"] },
   fun netTonnage termDays =>
     match netTonnage, termDays with
     | some n, some d => FactStatus.ofBool (decide (0 < n ∧ 0 < d))
     | _, _ => .undetermined⟩

theorem levyBasis_iff (n d : Nat) :
    levyBasis.expected (some n) (some d) = .established ↔ 0 < n ∧ 0 < d := by
  by_cases hn : 0 < n <;> by_cases hd : 0 < d <;> simp [levyBasis, FactStatus.ofBool, hn, hd]

theorem levyBasis_missing (x : Option Nat) :
    levyBasis.expected none x = .undetermined ∧
    levyBasis.expected x none = .undetermined := by
  cases x <;> exact ⟨rfl, rfl⟩

/-- 第8条第2款：执照期满后尚未离港的应税船舶须申领新照并自上一次期满次日起续缴。 -/
@[legal_model] def licenseRenewal :
    LegalModel (FactStatus → FactStatus → Ymd → Option Ymd) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_051", "2018-10-26"⟩ 8 "2"
        "应税船舶在吨税执照期满后尚未离开港口的，应当申领新的吨税执照，自上一次执照期满的次日起续缴吨税。"
     methods := [.literal]
     conclusion := "执照已期满且船舶尚未离港时，触发申领新照义务并以上一次执照期满的次日为续缴起算日。"
     scopeNote := "限应税船舶；日历日期须为合法公历日期，无法确定时返回 none。"
     externalFacts := ["吨税执照已期满、船舶尚未离开港口、上一次执照期满日期。"] },
   fun expired stillInPort expiryDay =>
     if expired.and stillInPort = .established then
       expiryDay.nextDay?
     else none⟩

theorem licenseRenewal_next_day (d : Ymd) :
    licenseRenewal.expected .established .established d = d.nextDay? := by
  simp [licenseRenewal, FactStatus.and]

theorem licenseRenewal_left_port (d : Ymd) :
    licenseRenewal.expected .established .negated d = none := by
  simp [licenseRenewal, FactStatus.and]

/-- 第8条第2款全称刻画：对任意执照期满状态、尚未离港状态与日期，仅当两项事实均成立时返回期满次日，
任一项为否定或未定时均返回 `none`（删去期满门槛即违反本定理）。 -/
theorem licenseRenewal_eq (expired stillInPort : FactStatus) (d : Ymd) :
    licenseRenewal.expected expired stillInPort d =
      if expired = .established ∧ stillInPort = .established then d.nextDay? else none := by
  cases expired <;> cases stillInPort <;> simp [licenseRenewal, FactStatus.and]

theorem licenseRenewal_not_both_established (expired stillInPort : FactStatus) (d : Ymd)
    (h : expired ≠ .established ∨ stillInPort ≠ .established) :
    licenseRenewal.expected expired stillInPort d = none := by
  rcases h with h | h <;> simp [licenseRenewal_eq, h]

theorem licenseRenewal_may31_cases :
    licenseRenewal.expected .established .established ⟨2025, 5, 31⟩ = some ⟨2025, 6, 1⟩ ∧
    licenseRenewal.expected .established .negated ⟨2025, 5, 31⟩ = none ∧
    licenseRenewal.expected .negated .established ⟨2025, 5, 31⟩ = none ∧
    licenseRenewal.expected .undetermined .established ⟨2025, 5, 31⟩ = none := by
  decide

/-- 第10条第1款第（二）项：军队、武装警察部队征用独立触发批注延长，不附加“不上下客货”限制。 -/
@[legal_model] def requisitionExtension :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_051", "2018-10-26"⟩ 10 "1.2"
        "（二）军队、武装警察部队征用。"
     methods := [.literal, .systematic]
     supporting := [⟨extensionDay.reading.source, .relatedProvision, "第10条第1款统领句的批注延长规则。"⟩]
     conclusion := "执照期限内因军队或武装警察部队征用的，直接适用海关按实际天数批注延长规则。"
     scopeNote := "仅第10条第1款第（二）项路径，与第（一）项的客货限制相互独立。"
     externalFacts := ["当日处于执照期限内、是否被军队征用、是否被武装警察部队征用。"] },
   fun active military armedPolice => active.and (military.or armedPolice)⟩

theorem requisitionExtension_iff (a m p : FactStatus) :
    requisitionExtension.expected a m p = .established ↔
      a = .established ∧ (m = .established ∨ p = .established) := by
  cases a <;> cases m <;> cases p <;> decide

/-- 第17条第3款：应税船舶自缴纳税款之日起三年内书面要求退税，海关自受理之日起三十日内查实通知。 -/
@[legal_model] def taxpayerRefundClaim :
    LegalModel (FactStatus → FactStatus → Ymd → Nat → StartRule → HolidayPolicy → DaySchedule →
      Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_051", "2018-10-26"⟩ 17 "3"
        "应税船舶发现多缴税款的，可以自缴纳税款之日起三年内以书面形式要求海关退还多缴的税款并加算银行同期活期存款利息；海关应当自受理退税申请之日起三十日内查实并通知应税船舶办理退还手续。"
     methods := [.literal]
     conclusion := "发现多缴且书面申请须在缴纳税款之日起三年（公历年）内提出；海关受理后须在三十日内查实并通知。"
     scopeNote := "分别核验纳税人申请期限与海关三十日审核通知期限，按公历年计算三年期间。"
     assumptions := ["三年按公历年计算，三十日为经核定的起算日差，缺证保留未定。"]
     externalFacts := ["发现多缴税款、是否采用书面形式、缴纳税款日、申请日差、日历规则及海关受理至通知日数。"] },
   fun overpaid written paidDay claimElapsed rule policy cal reviewDays =>
     let within3Years := byEnd paidDay claimElapsed (computePeriodEnd paidDay (.years 3) rule policy cal)
     let customsTimely := match reviewDays with
       | none => FactStatus.undetermined
       | some d => .ofBool (decide (d ≤ 30))
     ((overpaid.and written).and within3Years, customsTimely)⟩

theorem taxpayerRefundClaim_customs_iff (o w : FactStatus) (p : Ymd) (e : Nat)
    (r : StartRule) (hp : HolidayPolicy) (cal : DaySchedule) (d : Nat) :
    (taxpayerRefundClaim.expected o w p e r hp cal (some d)).2 = .established ↔ d ≤ 30 := by
  by_cases h : d ≤ 30 <;> simp [taxpayerRefundClaim, FactStatus.ofBool, h]

/-- 第17条第3款前段全称刻画（三年末日确定）：对任意多缴状态、书面状态与日历参数，
申请分量等于多缴与书面两项事实合取再与三年末日比较结果（含末日）的合取。 -/
theorem taxpayerRefundClaim_claim_determined (o w : FactStatus) (p last : Ymd) (e : Nat)
    (r : StartRule) (hp : HolidayPolicy) (cal : DaySchedule) (rd : Option Nat)
    (h : computePeriodEnd p (.years 3) r hp cal = .determined last) :
    (taxpayerRefundClaim.expected o w p e r hp cal rd).1 =
      (o.and w).and (.ofBool (decide (p.toOrdinal + e ≤ last.toOrdinal))) := by
  simp [taxpayerRefundClaim, h, byEnd]

/-- 第17条第3款前段三年末日边界（含末日当日及次日）：发现多缴且书面申请成立时，
末日当日成立、次日即否定。 -/
theorem taxpayerRefundClaim_claim_edges (p last : Ymd) (n : Nat)
    (r : StartRule) (hp : HolidayPolicy) (cal : DaySchedule) (rd : Option Nat)
    (h : computePeriodEnd p (.years 3) r hp cal = .determined last)
    (days : last.toOrdinal = p.toOrdinal + n) :
    (taxpayerRefundClaim.expected .established .established p n r hp cal rd).1 = .established ∧
    (taxpayerRefundClaim.expected .established .established p (n + 1) r hp cal rd).1 = .negated := by
  have hle : p.toOrdinal + n ≤ last.toOrdinal := by omega
  have hgt : ¬ p.toOrdinal + (n + 1) ≤ last.toOrdinal := by omega
  simp [taxpayerRefundClaim, h, byEnd, hle, hgt, FactStatus.ofBool, FactStatus.and]

/-- 第17条第3款前段（三年末日未知）：保留强 Kleene 合取的否定优先——任一事实为否定则整体否定，
否则在末日未知时保持未定。 -/
theorem taxpayerRefundClaim_claim_unknown (o w : FactStatus) (p : Ymd) (e : Nat)
    (r : StartRule) (hp : HolidayPolicy) (cal : DaySchedule) (rd : Option Nat)
    (reason : TimeUnknownReason)
    (h : computePeriodEnd p (.years 3) r hp cal = .unknown reason) :
    (taxpayerRefundClaim.expected o w p e r hp cal rd).1 = (o.and w).and .undetermined ∧
    ((o = .negated ∨ w = .negated) →
      (taxpayerRefundClaim.expected o w p e r hp cal rd).1 = .negated) ∧
    ((o ≠ .negated ∧ w ≠ .negated) →
      (taxpayerRefundClaim.expected o w p e r hp cal rd).1 = .undetermined) := by
  refine ⟨by simp [taxpayerRefundClaim, h, byEnd], ?_, ?_⟩
  · intro hneg
    simp only [taxpayerRefundClaim, h, byEnd]
    rcases hneg with rfl | rfl
    · simp [FactStatus.negated_and]
    · simp [FactStatus.and_negated, FactStatus.negated_and]
  · intro ⟨ho, hw⟩
    simp only [taxpayerRefundClaim, h, byEnd]
    cases o <;> cases w <;> simp_all [FactStatus.and]

/-- 第17条第3款后段全称刻画：给出受理至通知日数时按不超过30日判定，缺失日数（`none`）时保留未定。 -/
theorem taxpayerRefundClaim_customs_eq (o w : FactStatus) (p : Ymd) (e : Nat)
    (r : StartRule) (hp : HolidayPolicy) (cal : DaySchedule) (rd : Option Nat) :
    (taxpayerRefundClaim.expected o w p e r hp cal rd).2 =
      match rd with
      | none => .undetermined
      | some d => .ofBool (decide (d ≤ 30)) := by
  cases rd <;> rfl

/-- 第17条第4款：应税船舶应当自收到第二、三款通知之日起三个月（公历月）内办理退还手续。 -/
@[legal_model] def refundProcedureDeadline :
    LegalModel (FactStatus → Ymd → Nat → StartRule → HolidayPolicy → DaySchedule → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_051", "2018-10-26"⟩ 17 "4"
        "应税船舶应当自收到本条第二款、第三款规定的通知之日起三个月内办理有关退还手续。"
     methods := [.literal]
     conclusion := "自收到第二款或第三款通知之日起三个公历月内办理退还手续，含末日。"
     scopeNote := "按公历月精确计算三个月期间，不以固定90日近似；未收到通知保持未定。"
     externalFacts := ["是否已收到第17条第2或3款通知、收到通知日期、办理日差及节假日顺延规则。"] },
   fun received noticeDay elapsed rule policy cal =>
     if received = .established then
       byEnd noticeDay elapsed (computePeriodEnd noticeDay (.months 3) rule policy cal)
     else .undetermined⟩

theorem refundProcedureDeadline_pending (d : Ymd) (e : Nat)
    (r : StartRule) (hp : HolidayPolicy) (cal : DaySchedule) :
    refundProcedureDeadline.expected .undetermined d e r hp cal = .undetermined := rfl

/-- 第17条第4款全称刻画（已确认收到通知且三个月末日确定）：办理时限成立当且仅当办理日差不超过三个月末日（含末日）。 -/
theorem refundProcedureDeadline_determined (d last : Ymd) (e : Nat)
    (r : StartRule) (hp : HolidayPolicy) (cal : DaySchedule)
    (h : computePeriodEnd d (.months 3) r hp cal = .determined last) :
    refundProcedureDeadline.expected .established d e r hp cal =
      .ofBool (decide (d.toOrdinal + e ≤ last.toOrdinal)) := by
  simp [refundProcedureDeadline, h, byEnd]

/-- 第17条第4款三个月末日边界（含末日当日及次日）：收到通知已确认且末日确定时，末日当日成立、次日否定。 -/
theorem refundProcedureDeadline_edges (d last : Ymd) (n : Nat)
    (r : StartRule) (hp : HolidayPolicy) (cal : DaySchedule)
    (h : computePeriodEnd d (.months 3) r hp cal = .determined last)
    (days : last.toOrdinal = d.toOrdinal + n) :
    refundProcedureDeadline.expected .established d n r hp cal = .established ∧
    refundProcedureDeadline.expected .established d (n + 1) r hp cal = .negated := by
  have hle : d.toOrdinal + n ≤ last.toOrdinal := by omega
  have hgt : ¬ d.toOrdinal + (n + 1) ≤ last.toOrdinal := by omega
  simp [refundProcedureDeadline, h, byEnd, hle, hgt, FactStatus.ofBool]

/-- 第17条第4款（未确认收到通知或三个月末日未知）：均保留未定。 -/
theorem refundProcedureDeadline_unknown (received : FactStatus) (d : Ymd) (e : Nat)
    (r : StartRule) (hp : HolidayPolicy) (cal : DaySchedule)
    (h : received ≠ .established ∨
      ∃ reason, computePeriodEnd d (.months 3) r hp cal = .unknown reason) :
    refundProcedureDeadline.expected received d e r hp cal = .undetermined := by
  rcases h with h | ⟨reason, h⟩
  · simp [refundProcedureDeadline, h]
  · by_cases hrec : received = .established <;> simp [refundProcedureDeadline, hrec, h, byEnd]

-- 第17条第3—4款代表性算例（2021-01-01 缴税 10 日 / 1500 日、海关 30 / 31 / 缺日数、2025-01-01 收到通知 10 日 / 130 日 / 未定）。
example :
    (taxpayerRefundClaim.expected .established .established ⟨2021, 1, 1⟩ 10
      .excludeStartDay .noRollover (fun _ => .unknown) (some 30)) = (.established, .established) ∧
    (taxpayerRefundClaim.expected .established .established ⟨2021, 1, 1⟩ 1500
      .excludeStartDay .noRollover (fun _ => .unknown) (some 31)) = (.negated, .negated) ∧
    (taxpayerRefundClaim.expected .established .established ⟨2021, 1, 1⟩ 10
      .excludeStartDay .noRollover (fun _ => .unknown) none) = (.established, .undetermined) ∧
    refundProcedureDeadline.expected .established ⟨2025, 1, 1⟩ 10
      .excludeStartDay .noRollover (fun _ => .unknown) = .established ∧
    refundProcedureDeadline.expected .established ⟨2025, 1, 1⟩ 130
      .excludeStartDay .noRollover (fun _ => .unknown) = .negated ∧
    refundProcedureDeadline.expected .undetermined ⟨2025, 1, 1⟩ 10
      .excludeStartDay .noRollover (fun _ => .unknown) = .undetermined := by
  decide

/-! ## NormVerify 逐条原文与抽取记录对照投影（第1、3、4、8、10、12、14、17条） -/

/-- 第1、3、4、8、10、12、14、17条逐句规范条目分类。 -/
@[legal_model, legal_non_action] inductive TonnageNormClause where
  | art1TaxableDuty
  | art3DualRate
  | art3PreferentialRate
  | art3OrdinaryRate
  | art4LevyBasis
  | art4TermChoice
  | art8AccrualTiming
  | art8RenewalDuty
  | art10ExtensionLead
  | art10Item1Clause
  | art10Item2Requisition
  | art12PaymentDeadline
  | art12LateFeePenalty
  | art14ContinuationEffect
  | art14ClearanceProofDuty
  | art17UnderpaymentDuty
  | art17ViolationRecoveryAuthority
  | art17CustomsRefundNoticeDuty
  | art17TaxpayerRefundRight
  | art17CustomsReviewDuty
  | art17RefundProcedureDuty
  deriving DecidableEq, Repr

@[legal_model] def art1Clause : LegalModel (List TonnageNormClause) :=
  taxable.withExpected [.art1TaxableDuty]
    (conclusion := "第1条：境外入港应税船舶应当依法缴纳船舶吨税。")
    (scopeNote := "对照第1条全文，实体判断见 taxable。")

@[legal_model] def art1Mapping : LegalModel.EnumerationMapping art1Clause :=
  art1Clause.mapSingleExplicit
    "自中华人民共和国境外港口进入境内港口的船舶（以下称应税船舶），应当依照本法缴纳船舶吨税（以下简称吨税）"
    [.art1TaxableDuty]

@[norm_projection] def art1Projection : LegalModel.EnumerationProjection art1Clause :=
  art1Mapping.statement .duty "应税船舶"
    (decode := art1Mapping.decodeWrapped
      "自中华人民共和国境外港口进入境内港口的船舶（以下称应税船舶），应当依照本法"
      "（以下简称吨税）")
    (prerequisites := ["自中华人民共和国境外港口进入境内港口"])

@[legal_model] def art3p1Clause : LegalModel (List TonnageNormClause) :=
  rates.withExpected [.art3DualRate]
    (conclusion := "第3条第1款：吨税设置优惠税率和普通税率两档。")
    (scopeNote := "对照第3条第1款全文，复用 Rate 集合。")

@[legal_model] def art3p1Mapping : LegalModel.EnumerationMapping art3p1Clause :=
  art3p1Clause.mapSingleExplicit "吨税设置优惠税率和普通税率" [.art3DualRate]

@[norm_projection] def art3p1Projection : LegalModel.EnumerationProjection art3p1Clause :=
  art3p1Mapping.statement .other "吨税"
    (decode := art3p1Mapping.decodeWrapped "吨税")

@[legal_model] def art3p2Clause : LegalModel (List TonnageNormClause) :=
  rate.withExpected [.art3PreferentialRate]
    (conclusion := "第3条第2款：中国籍或含互惠最惠国待遇条款的船籍国应税船舶适用优惠税率。")
    (scopeNote := "对照第3条第2款全文，实体路径见 rate。")

@[legal_model] def art3p2Mapping : LegalModel.EnumerationMapping art3p2Clause :=
  art3p2Clause.mapSingleExplicit
    "中华人民共和国籍的应税船舶，船籍国（地区）与中华人民共和国签订含有相互给予船舶税费最惠国待遇条款的条约或者协定的应税船舶，适用优惠税率"
    [.art3PreferentialRate]

@[norm_projection] def art3p2Projection : LegalModel.EnumerationProjection art3p2Clause :=
  art3p2Mapping.statement .other
    "中华人民共和国籍的应税船舶、与中华人民共和国签订含有相互给予船舶税费最惠国待遇条款的条约或者协定的船籍国（地区）的应税船舶"
    (decode := art3p2Mapping.decodeWrapped
      "中华人民共和国籍的应税船舶，船籍国（地区）与中华人民共和国签订含有相互给予船舶税费最惠国待遇条款的条约或者协定的应税船舶，")
    (prerequisites := ["中华人民共和国籍的应税船舶",
      "船籍国（地区）与中华人民共和国签订含有相互给予船舶税费最惠国待遇条款的条约或者协定"])

@[legal_model] def art3p3Clause : LegalModel (List TonnageNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_051", "2018-10-26"⟩ 3 "3" "其他应税船舶，适用普通税率。")
    "第3条第3款：其他应税船舶适用普通税率。"
    "对照第3条第3款全文，与 rate 普通税率分支一致。"
    [.art3OrdinaryRate]

@[legal_model] def art3p3Mapping : LegalModel.EnumerationMapping art3p3Clause :=
  art3p3Clause.mapSingleExplicit "其他应税船舶，适用普通税率" [.art3OrdinaryRate]

@[norm_projection] def art3p3Projection : LegalModel.EnumerationProjection art3p3Clause :=
  art3p3Mapping.statement .other "其他应税船舶"
    (decode := art3p3Mapping.decodeWrapped "其他应税船舶，")

@[legal_model] def art4p1Clause : LegalModel (List TonnageNormClause) :=
  levyBasis.withExpected [.art4LevyBasis]
    (conclusion := "第4条第1款：吨税按照船舶净吨位和吨税执照期限征收。")
    (scopeNote := "对照第4条第1款全文，实体判断见 levyBasis。")

@[legal_model] def art4p1Mapping : LegalModel.EnumerationMapping art4p1Clause :=
  art4p1Clause.mapSingleExplicit "吨税按照船舶净吨位和吨税执照期限征收" [.art4LevyBasis]

@[norm_projection] def art4p1Projection : LegalModel.EnumerationProjection art4p1Clause :=
  art4p1Mapping.statement .other "吨税"
    (decode := art4p1Mapping.decodeWrapped "吨税")

@[legal_model] def art4p2Clause : LegalModel (List TonnageNormClause) :=
  choice.withExpected [.art4TermChoice]
    (conclusion := "第4条第2款：应税船舶负责人每次申报纳税时可按税率表选择申领一种期限的吨税执照。")
    (scopeNote := "对照第4条第2款全文，实体判断见 choice。")

@[legal_model] def art4p2Mapping : LegalModel.EnumerationMapping art4p2Clause :=
  art4p2Clause.mapSingleExplicit "应税船舶负责人在每次申报纳税时，可以按照《吨税税目税率表》选择申领一种期限的吨税执照" [.art4TermChoice]

@[norm_projection] def art4p2Projection : LegalModel.EnumerationProjection art4p2Clause :=
  art4p2Mapping.statement .permission "应税船舶负责人"
    (decode := art4p2Mapping.decodeWrapped "应税船舶负责人在每次申报纳税时，可以按照《吨税税目税率表》")
    (prerequisites := ["每次申报纳税时"])

@[legal_model] def art8p1Clause : LegalModel (List TonnageNormClause) :=
  accrual.withExpected [.art8AccrualTiming]
    (conclusion := "第8条第1款：吨税纳税义务发生时间为应税船舶进入港口的当日。")
    (scopeNote := "对照第8条第1款全文，实体判断见 accrual。")

@[legal_model] def art8p1Mapping : LegalModel.EnumerationMapping art8p1Clause :=
  art8p1Clause.mapSingleExplicit "吨税纳税义务发生时间为应税船舶进入港口的当日" [.art8AccrualTiming]

@[norm_projection] def art8p1Projection : LegalModel.EnumerationProjection art8p1Clause :=
  art8p1Mapping.statement .other "吨税"
    (decode := art8p1Mapping.decodeWrapped "吨税")
    (proceduralTiming := some "应税船舶进入港口的当日")

@[legal_model] def art8p2Clause : LegalModel (List TonnageNormClause) :=
  licenseRenewal.withExpected [.art8RenewalDuty]
    (conclusion := "第8条第2款：期满未离港的应税船舶须申领新照并自上一次期满次日起续缴。")
    (scopeNote := "对照第8条第2款全文，实体判断见 licenseRenewal。")

@[legal_model] def art8p2Mapping : LegalModel.EnumerationMapping art8p2Clause :=
  art8p2Clause.mapSingleExplicit "应税船舶在吨税执照期满后尚未离开港口的，应当申领新的吨税执照，自上一次执照期满的次日起续缴吨税" [.art8RenewalDuty]

@[norm_projection] def art8p2Projection : LegalModel.EnumerationProjection art8p2Clause :=
  art8p2Mapping.statement .duty "应税船舶"
    (decode := art8p2Mapping.decodeWrapped "应税船舶在吨税执照期满后尚未离开港口的，应当")
    (prerequisites := ["吨税执照期满后尚未离开港口"])
    (proceduralTiming := some "自上一次执照期满的次日起")

@[legal_model] def art10LeadClause : LegalModel (List TonnageNormClause) :=
  extensionDay.withExpected [.art10ExtensionLead]
    (conclusion := "第10条第1款统领句：执照期限内发生法定情形之一的海关按实际天数批注延长。")
    (scopeNote := "对照第10条第1款统领句抽取记录，两项事由由下方项级映射补齐原文。")

@[legal_model] def art10LeadMapping : LegalModel.EnumerationMapping art10LeadClause :=
  art10LeadClause.mapSingleExplicit "在吨税执照期限内，应税船舶发生下列情形之一的，海关按照实际发生的天数批注延长吨税执照期限" [.art10ExtensionLead]

@[norm_projection] def art10LeadProjection : LegalModel.EnumerationProjection art10LeadClause :=
  art10LeadMapping.statement .authority "海关"
    (decode := art10LeadMapping.decodeWrapped "在吨税执照期限内，应税船舶发生下列情形之一的，海关")
    (prerequisites := ["在吨税执照期限内，应税船舶发生避难、防疫隔离、修理、改造，并不上下客货，或者军队、武装警察部队征用情形之一"])

@[legal_model] def art10Item1Clause : LegalModel (List TonnageNormClause) :=
  causes.withExpected [.art10Item1Clause]
    (conclusion := "第10条第1款第（一）项：四种事由及并不上下客货限制完整对应本项原文。")
    (scopeNote := "补足第10条第1款第（一）项“并不上下客货”全文覆盖。")

@[legal_model] def art10Item1Mapping : LegalModel.EnumerationMapping art10Item1Clause :=
  art10Item1Clause.mapSingleExplicit "避难、防疫隔离、修理、改造，并不上下客货" [.art10Item1Clause]

@[legal_model] def art10Item2Clause : LegalModel (List TonnageNormClause) :=
  requisitionExtension.withExpected [.art10Item2Requisition]
    (conclusion := "第10条第1款第（二）项：军队、武装警察部队征用。")
    (scopeNote := "覆盖第10条第1款第（二）项全部实质原文。")

@[legal_model] def art10Item2Mapping : LegalModel.EnumerationMapping art10Item2Clause :=
  art10Item2Clause.mapSingleExplicit "军队、武装警察部队征用" [.art10Item2Requisition]

@[legal_model] def art12p1DutyClause : LegalModel (List TonnageNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_051", "2018-10-26"⟩ 12 "1"
      "应税船舶负责人应当自海关填发吨税缴款凭证之日起十五日内缴清税款。")
    "第12条第1款前句：自填发缴款凭证之日起十五日内缴清税款。"
    "对照第12条第1款按期缴税义务句段，实体判断见 payment。"
    [.art12PaymentDeadline]

@[legal_model] def art12p1DutyMapping : LegalModel.EnumerationMapping art12p1DutyClause :=
  art12p1DutyClause.mapSingleExplicit "应税船舶负责人应当自海关填发吨税缴款凭证之日起十五日内缴清税款" [.art12PaymentDeadline]

@[norm_projection] def art12p1DutyProjection : LegalModel.EnumerationProjection art12p1DutyClause :=
  art12p1DutyMapping.statement .duty "应税船舶负责人"
    (decode := art12p1DutyMapping.decodeWrapped "应税船舶负责人应当自海关填发吨税缴款凭证之日起十五日内")
    (proceduralTiming := some "自海关填发吨税缴款凭证之日起十五日内")

@[legal_model] def art12p1PenaltyClause : LegalModel (List TonnageNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_051", "2018-10-26"⟩ 12 "1"
      "未按期缴清税款的，自滞纳税款之日起至缴清税款之日止，按日加收滞纳税款万分之五的税款滞纳金。")
    "第12条第1款后句：未按期缴清的按日加收滞纳税款万分之五滞纳金。"
    "对照第12条第1款滞纳金罚则句段，实体判断见 payment。"
    [.art12LateFeePenalty]

@[legal_model] def art12p1PenaltyMapping : LegalModel.EnumerationMapping art12p1PenaltyClause :=
  art12p1PenaltyClause.mapSingleExplicit "未按期缴清税款的，自滞纳税款之日起至缴清税款之日止，按日加收滞纳税款万分之五的税款滞纳金" [.art12LateFeePenalty]

@[norm_projection] def art12p1PenaltyProjection : LegalModel.EnumerationProjection art12p1PenaltyClause :=
  art12p1PenaltyMapping.statement .penalty "应税船舶负责人"
    (decode := art12p1PenaltyMapping.decodeWrapped "未按期缴清税款的，自滞纳税款之日起至缴清税款之日止，")
    (prerequisites := ["未按期缴清税款"])
    (proceduralTiming := some "自滞纳税款之日起至缴清税款之日止")
    (quantityConstraint := some "按日加收滞纳税款万分之五")

@[legal_model] def art14p1EffectClause : LegalModel (List TonnageNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_051", "2018-10-26"⟩ 14 "1"
      "应税船舶在吨税执照期限内，因修理、改造导致净吨位变化的，吨税执照继续有效。")
    "第14条第1款前句：期内因修理、改造致净吨位变化的，吨税执照继续有效。"
    "对照第14条第1款继续有效法律效果句段，实体判断见 continuation。"
    [.art14ContinuationEffect]

@[legal_model] def art14p1EffectMapping : LegalModel.EnumerationMapping art14p1EffectClause :=
  art14p1EffectClause.mapSingleExplicit "应税船舶在吨税执照期限内，因修理、改造导致净吨位变化的，吨税执照继续有效" [.art14ContinuationEffect]

@[norm_projection] def art14p1EffectProjection : LegalModel.EnumerationProjection art14p1EffectClause :=
  art14p1EffectMapping.statement .effect "吨税执照"
    (decode := art14p1EffectMapping.decodeWrapped "应税船舶在吨税执照期限内，因修理、改造导致净吨位变化的，")
    (prerequisites := ["应税船舶在吨税执照期限内", "因修理、改造导致净吨位变化"])
    (proceduralTiming := some "吨税执照期限内")

@[legal_model] def art14p1DutyClause : LegalModel (List TonnageNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_051", "2018-10-26"⟩ 14 "1"
      "应税船舶办理出入境手续时，应当提供船舶经过修理、改造的证明文件。")
    "第14条第1款后句：办理出入境手续时应当提供修理、改造证明文件。"
    "对照第14条第1款提交证明义务句段，实体判断见 continuation。"
    [.art14ClearanceProofDuty]

@[legal_model] def art14p1DutyMapping : LegalModel.EnumerationMapping art14p1DutyClause :=
  art14p1DutyClause.mapSingleExplicit "应税船舶办理出入境手续时，应当提供船舶经过修理、改造的证明文件" [.art14ClearanceProofDuty]

@[norm_projection] def art14p1DutyProjection : LegalModel.EnumerationProjection art14p1DutyClause :=
  art14p1DutyMapping.statement .duty "应税船舶"
    (decode := art14p1DutyMapping.decodeWrapped "应税船舶办理出入境手续时，应当")
    (prerequisites := ["办理出入境手续时"])
    (proceduralTiming := some "办理出入境手续时")

@[legal_model] def art17p1UnderpayClause : LegalModel (List TonnageNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_051", "2018-10-26"⟩ 17 "1"
      "海关发现少征或者漏征税款的，应当自应税船舶应当缴纳税款之日起一年内，补征税款。")
    "第17条第1款前句：海关发现少征或漏征的应当在一年内补征。"
    "对照第17条第1款普通补征句段，实体判断见 recovery。"
    [.art17UnderpaymentDuty]

@[legal_model] def art17p1UnderpayMapping : LegalModel.EnumerationMapping art17p1UnderpayClause :=
  art17p1UnderpayClause.mapSingleExplicit "海关发现少征或者漏征税款的，应当自应税船舶应当缴纳税款之日起一年内，补征税款" [.art17UnderpaymentDuty]

@[norm_projection] def art17p1UnderpayProjection : LegalModel.EnumerationProjection art17p1UnderpayClause :=
  art17p1UnderpayMapping.statement .duty "海关"
    (decode := art17p1UnderpayMapping.decodeWrapped "海关发现少征或者漏征税款的，应当自应税船舶应当缴纳税款之日起一年内，")
    (prerequisites := ["发现少征或者漏征税款"])
    (proceduralTiming := some "自应税船舶应当缴纳税款之日起一年内")

@[legal_model] def art17p1ViolationClause : LegalModel (List TonnageNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_051", "2018-10-26"⟩ 17 "1"
      "但因应税船舶违反规定造成少征或者漏征税款的，海关可以自应当缴纳税款之日起三年内追征税款，并自应当缴纳税款之日起按日加征少征或者漏征税款万分之五的税款滞纳金。")
    "第17条第1款后句：因违规短征的，海关可三年内追征并加征每日万分之五滞纳金。"
    "对照第17条第1款违规追征句段，实体判断见 recovery 与 recoveryCharge。"
    [.art17ViolationRecoveryAuthority]

@[legal_model] def art17p1ViolationMapping : LegalModel.EnumerationMapping art17p1ViolationClause :=
  art17p1ViolationClause.mapSingleExplicit
    "但因应税船舶违反规定造成少征或者漏征税款的，海关可以自应当缴纳税款之日起三年内追征税款，并自应当缴纳税款之日起按日加征少征或者漏征税款万分之五的税款滞纳金"
    [.art17ViolationRecoveryAuthority]

@[norm_projection] def art17p1ViolationProjection : LegalModel.EnumerationProjection art17p1ViolationClause :=
  art17p1ViolationMapping.statement .authority "海关"
    (decode := art17p1ViolationMapping.decodeWrapped
      "但因应税船舶违反规定造成少征或者漏征税款的，海关可以自应当缴纳税款之日起三年内")
    (prerequisites := ["因应税船舶违反规定造成少征或者漏征税款"])
    (proceduralTiming := some "自应当缴纳税款之日起三年内")
    (quantityConstraint := some "按日加征少征或者漏征税款万分之五的税款滞纳金")

@[legal_model] def art17p2Clause : LegalModel (List TonnageNormClause) :=
  refund.withExpected [.art17CustomsRefundNoticeDuty]
    (conclusion := "第17条第2款：海关发现多征税款的，应当在二十四小时内通知办理退还并加算活期利息。")
    (scopeNote := "对照第17条第2款全文，实体判断见 refund。")

@[legal_model] def art17p2Mapping : LegalModel.EnumerationMapping art17p2Clause :=
  art17p2Clause.mapSingleExplicit "海关发现多征税款的，应当在二十四小时内通知应税船舶办理退还手续，并加算银行同期活期存款利息" [.art17CustomsRefundNoticeDuty]

@[norm_projection] def art17p2Projection : LegalModel.EnumerationProjection art17p2Clause :=
  art17p2Mapping.statement .duty "海关"
    (decode := art17p2Mapping.decodeWrapped "海关发现多征税款的，应当在二十四小时内")
    (prerequisites := ["发现多征税款"])
    (proceduralTiming := some "二十四小时内")

@[legal_model] def art17p3ClaimClause : LegalModel (List TonnageNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_051", "2018-10-26"⟩ 17 "3"
      "应税船舶发现多缴税款的，可以自缴纳税款之日起三年内以书面形式要求海关退还多缴的税款并加算银行同期活期存款利息；")
    "第17条第3款前句：应税船舶发现多缴的，可三年内书面要求退税并加算活期利息。"
    "对照第17条第3款前句，实体判断见 taxpayerRefundClaim。"
    [.art17TaxpayerRefundRight]

@[legal_model] def art17p3ClaimMapping : LegalModel.EnumerationMapping art17p3ClaimClause :=
  art17p3ClaimClause.mapSingleExplicit
    "应税船舶发现多缴税款的，可以自缴纳税款之日起三年内以书面形式要求海关退还多缴的税款并加算银行同期活期存款利息"
    [.art17TaxpayerRefundRight]

@[norm_projection] def art17p3ClaimProjection : LegalModel.EnumerationProjection art17p3ClaimClause :=
  art17p3ClaimMapping.statement .right "应税船舶"
    (decode := art17p3ClaimMapping.decodeWrapped "应税船舶发现多缴税款的，可以自缴纳税款之日起三年内")
    (prerequisites := ["发现多缴税款"])
    (proceduralTiming := some "自缴纳税款之日起三年内")

@[legal_model] def art17p3ReviewClause : LegalModel (List TonnageNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_051", "2018-10-26"⟩ 17 "3"
      "海关应当自受理退税申请之日起三十日内查实并通知应税船舶办理退还手续。")
    "第17条第3款后句：海关应当自受理退税申请之日起三十日内查实并通知。"
    "对照第17条第3款后句，实体判断见 taxpayerRefundClaim。"
    [.art17CustomsReviewDuty]

@[legal_model] def art17p3ReviewMapping : LegalModel.EnumerationMapping art17p3ReviewClause :=
  art17p3ReviewClause.mapSingleExplicit "海关应当自受理退税申请之日起三十日内查实并通知应税船舶办理退还手续" [.art17CustomsReviewDuty]

@[norm_projection] def art17p3ReviewProjection : LegalModel.EnumerationProjection art17p3ReviewClause :=
  art17p3ReviewMapping.statement .duty "海关"
    (decode := art17p3ReviewMapping.decodeWrapped "海关应当自受理退税申请之日起三十日内")
    (prerequisites := ["受理退税申请"])
    (proceduralTiming := some "自受理退税申请之日起三十日内")

@[legal_model] def art17p4Clause : LegalModel (List TonnageNormClause) :=
  refundProcedureDeadline.withExpected [.art17RefundProcedureDuty]
    (conclusion := "第17条第4款：应税船舶自收到通知之日起三个月内办理退还手续。")
    (scopeNote := "对照第17条第4款全文，实体判断见 refundProcedureDeadline。")

@[legal_model] def art17p4Mapping : LegalModel.EnumerationMapping art17p4Clause :=
  art17p4Clause.mapSingleExplicit "应税船舶应当自收到本条第二款、第三款规定的通知之日起三个月内办理有关退还手续" [.art17RefundProcedureDuty]

@[norm_projection] def art17p4Projection : LegalModel.EnumerationProjection art17p4Clause :=
  art17p4Mapping.statement .duty "应税船舶"
    (decode := art17p4Mapping.decodeWrapped "应税船舶应当自收到本条第二款、第三款规定的通知之日起三个月内")
    (prerequisites := ["收到本条第二款、第三款规定的通知"])
    (proceduralTiming := some "自收到通知之日起三个月内")

end CnLaw.Semantics.Economic.TonnageTax.Collection
