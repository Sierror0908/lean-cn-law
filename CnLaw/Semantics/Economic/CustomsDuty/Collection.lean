import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国关税法》税率选择、征收程序与救济
2024-04-26 通过，2024-12-01 施行。第11–13、44、50、51、66条选段。
https://www.mof.gov.cn/jrttts/202404/t20240429_3933790.htm

先查原产地和各税率资格，再按已确定的适用路径比较同一计量基准的税率。
另按同一笔税款分别查担保、执行、退还与争议程序。均不直接决定个案。
-/

namespace CnLaw.Semantics.CustomsDuty.Collection
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取确证的通用证明"] private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

/-- 核对所主张的一个原产地。另规是否适用，与是否符合另规分开。
完全获得与多地生产同时被确认时，普通路径的事实冲突。 -/
@[legal_model] def origin :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 11, "2"⟩,
        "完全在一个国家或者地区获得的货物，以该国家或者地区为原产地；两个以上国家或者地区参与生产的货物，以最后完成实质性改变的国家或者地区为原产地。国务院根据中华人民共和国缔结或者共同参加的国际条约、协定对原产地的确定另有规定的，依照其规定。"⟩
     methods := [.literal]
     conclusion := "另有规定优先。否则按完全获得地或多地生产中最后完成实质性改变地核对。"
     scopeNote := "只比较候选地，不推断加工是否实质。完全获得指完全在所主张地获得。"
     externalFacts := ["国务院所定条约、协定另规及其结论，完全获得、多地参与、最后实质改变地。"] },
   fun special matchesSpecial wholly multiple lastChange =>
     match special with
     | .established => matchesSpecial
     | .undetermined => .undetermined
     | .negated =>
       match wholly, multiple with
       | .established, .negated => .established
       | .negated, .established => lastChange
       | .negated, .negated => .negated
       | _, _ => .undetermined⟩

theorem origin_priority (w m l x : FactStatus) :
    origin.expected .established x w m l = x ∧
    origin.expected .undetermined x w m l = .undetermined ∧
    origin.expected .negated x .negated .established l = l ∧
    origin.expected .negated x .established .established l = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/- 第12条逐款筛查，允许多项资格并存。前3款均以已确定原产地的进口货物为对象。 -/
@[legal_model] def mfnEligible : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 12, "1"⟩,
        "原产于共同适用最惠国待遇条款的世界贸易组织成员的进口货物，原产于与中华人民共和国缔结或者共同参加含有相互给予最惠国待遇条款的国际条约、协定的国家或者地区的进口货物，以及原产于中华人民共和国境内的进口货物，适用最惠国税率。"⟩
     methods := [.literal]
     conclusion := "共同适用最惠国待遇的世贸成员、相互给予该待遇的条约协定方、境内原产三者择一。"
     scopeNote := "不凭成员身份推定共同适用。"
     externalFacts := ["原产地与各类待遇依据的对应关系。"] },
   fun wto reciprocal domestic => (wto.or reciprocal).or domestic⟩

@[legal_model] def treatyEligible : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 12, "2"⟩,
        "原产于与中华人民共和国缔结或者共同参加含有关税优惠条款的国际条约、协定的国家或者地区且符合国际条约、协定有关规定的进口货物，适用协定税率。"⟩
     methods := [.literal]
     conclusion := "原产地属于优惠条约或协定范围，还须货物符合相应规定。"
     scopeNote := "只判协定税率资格，不排除其他待遇。"
     externalFacts := ["原产地所属缔约范围与货物合规性。"] },
   fun covered complies => covered.and complies⟩

@[legal_model] def preferenceEligible : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 12, "3"⟩,
        "原产于中华人民共和国给予特殊关税优惠安排的国家或者地区且符合国家原产地管理规定的进口货物，适用特惠税率。"⟩
     methods := [.literal]
     conclusion := "特殊优惠安排覆盖原产地且符合国家原产地管理规定。"
     scopeNote := "单有安排不足以确定特惠资格。"
     externalFacts := ["特殊安排与原产地管理合规性。"] },
   fun arranged compliant => arranged.and compliant⟩

/-- 已认定原产地不明与尚未查明能否认定分开。第二输入只用于已知原产地。 -/
@[legal_model] def ordinaryEligible : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 12, "4"⟩,
        "原产于本条第一款至第三款规定以外的国家或者地区的进口货物，以及原产地不明的进口货物，适用普通税率。"⟩
     methods := [.literal]
     conclusion := "经认定原产地不明即可适用普通税率。已知时另核地域是否在前三款以外。"
     scopeNote := "不把某一协定条件不符等同于地域在前三款之外。"
     externalFacts := ["原产地不明的认定，已知地的地域归属。"] },
   fun unclear outside =>
     match unclear with
     | .established => .established
     | .negated => outside
     | .undetermined => .undetermined⟩

theorem origin_grounds (w r d a b : FactStatus) :
    (mfnEligible.expected w r d = .established ↔
      (w = .established ∨ r = .established) ∨ d = .established) ∧
    (treatyEligible.expected a b = .established ↔ a = .established ∧ b = .established) ∧
    (preferenceEligible.expected a b = .established ↔ a = .established ∧ b = .established) := by
  simp only [mfnEligible, treatyEligible, preferenceEligible, either,
    FactStatus.and_eq_established_iff, and_self]

theorem origin_evidence (x : FactStatus) :
    ordinaryEligible.expected .undetermined x = .undetermined ∧
    ordinaryEligible.expected .established x = .established ∧
    ordinaryEligible.expected .negated x = x := by exact ⟨rfl, rfl, rfl⟩

/- 第13条。税率为共同正分母下的自然数分子。暂定税率外层 none 表示未核，
some none 表示已核实没有，some (some i) 表示已核实有。 -/
@[legal_model] def mfnRate :
    LegalModel (Nat → Option (Option Nat) → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 13, "1"⟩,
        "适用最惠国税率的进口货物有暂定税率的，适用暂定税率。"⟩
     methods := [.literal]
     conclusion := "有暂定即替代最惠国税率，不作高低比较。"
     scopeNote := "仅返回本款税率数值，同值不区分名义。"
     externalFacts := ["本款适用资格与可比税率，暂定税率在适用日的状态。"] },
   fun base interim =>
     match interim with
     | none => none
     | some none => some base
     | some (some i) => some i⟩

@[legal_model] def treatyRate :
    LegalModel (Nat → Nat → Option (Option Nat) → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 13, "2"⟩,
        "适用协定税率的进口货物有暂定税率的，从低适用税率；其最惠国税率低于协定税率且无暂定税率的，适用最惠国税率。"⟩
     methods := [.literal]
     conclusion := "有暂定时只比较协定与暂定。无暂定时最惠国更低才改变数值。"
     scopeNote := "仅返回本款税率数值，同值不区分名义。"
     externalFacts := ["本款适用资格与可比税率，暂定税率在适用日的状态。"] },
   fun base mfn interim =>
     match interim with
     | none => none
     | some none => some (min base mfn)
     | some (some i) => some (min base i)⟩

@[legal_model] def preferenceRate :
    LegalModel (Nat → Option (Option Nat) → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 13, "3"⟩,
        "适用特惠税率的进口货物有暂定税率的，从低适用税率。"⟩
     methods := [.literal]
     conclusion := "有暂定时与特惠从低。"
     scopeNote := "仅返回本款税率数值，同值不区分名义。"
     externalFacts := ["本款适用资格与可比税率，暂定税率在适用日的状态。"] },
   fun base interim =>
     match interim with
     | none => none
     | some none => some base
     | some (some i) => some (min base i)⟩

@[legal_model] def ordinaryRate :
    LegalModel (Nat → Option (Option Nat) → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 13, "4"⟩,
        "适用普通税率的进口货物，不适用暂定税率。"⟩
     methods := [.literal]
     conclusion := "普通税率排除暂定，暂定证据不足也不改变数值。"
     scopeNote := "仅返回本款税率数值，同值不区分名义。"
     externalFacts := ["本款适用资格与可比税率，暂定税率在适用日的状态。"] },
   fun base _ => some base⟩

@[legal_model] def exportRate :
    LegalModel (Nat → Option (Option Nat) → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 13, "5"⟩,
        "适用出口税率的出口货物有暂定税率的，适用暂定税率。"⟩
     methods := [.literal]
     conclusion := "有暂定即替代出口税率。"
     scopeNote := "仅返回本款税率数值，同值不区分名义。"
     externalFacts := ["本款适用资格与可比税率，暂定税率在适用日的状态。"] },
   fun base interim =>
     match interim with
     | none => none
     | some none => some base
     | some (some i) => some i⟩

theorem interim_paths (b m i : Nat) (e : Option (Option Nat)) :
    mfnRate.expected b (some (some i)) = some i ∧
    exportRate.expected b (some (some i)) = some i ∧
    ordinaryRate.expected b e = some b ∧
    treatyRate.expected b m (some (some i)) = some (if i < b then i else b) ∧
    preferenceRate.expected b (some (some i)) = some (if i < b then i else b) := by
  have h : min b i = (if i < b then i else b) := by split <;> omega
  simp [mfnRate, exportRate, ordinaryRate, treatyRate, preferenceRate, h]

theorem absent_or_unverified (b m : Nat) :
    mfnRate.expected b (some none) = some b ∧
    exportRate.expected b (some none) = some b ∧
    preferenceRate.expected b (some none) = some b ∧
    treatyRate.expected b m (some none) = some (if m < b then m else b) ∧
    mfnRate.expected b none = none ∧ exportRate.expected b none = none ∧
    preferenceRate.expected b none = none ∧ treatyRate.expected b m none = none := by
  have h : min b m = (if m < b then m else b) := by split <;> omega
  simp [mfnRate, exportRate, treatyRate, preferenceRate, h]

/-- 暂定与协定同值也能改变结果，反驳三者一律取最低的算法。 -/
theorem treaty_switch (n : Nat) :
    treatyRate.expected (n+1) n (some none) = some n ∧
    treatyRate.expected (n+1) n (some (some (n+1))) = some (n+1) ∧
    treatyRate.expected n n (some none) = some n ∧
    treatyRate.expected n (n+1) (some none) = some n := by
  simp [treatyRate, Nat.min_eq_right, Nat.min_eq_left]

/- 第44、50条均仅核对首款统领句的程序条件，措施内容另核。 -/
@[legal_model] structure Approval where
  regionalChief : FactStatus
  subordinateChief : FactStatus
  delegatedByRegional : FactStatus

@[legal_model] def approved (a : Approval) : FactStatus :=
  a.regionalChief.or (a.subordinateChief.and a.delegatedByRegional)

@[legal_model] structure Security where
  goodsTaxpayer : FactStatus
  withinTerm : FactStatus
  clearTransferOrConcealment : FactStatus
  otherRiskOfNonpayment : FactStatus
  ordered : FactStatus
  noSecurity : FactStatus
  approval : Approval

/-- 输出可责令提供担保、可采取强制措施。批准按担保未提供后、措施前的事实核定。 -/
@[legal_model] def security : LegalModel (Security → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 44, "1"⟩,
        "进出口货物的纳税人在规定的纳税期限内有转移、藏匿其应税货物以及其他财产的明显迹象，或者存在其他可能导致无法缴纳税款风险的，海关可以责令其提供担保；纳税人不提供担保的，经直属海关关长或者其授权的隶属海关关长批准，海关可以实施下列强制措施："⟩
     methods := [.literal]
     conclusion := "期限内两类风险任一可责令担保。已责令、未提供且取得法定批准才可采取措施。"
     scopeNote := "仅限进出口货物纳税人。无适格主体证据不作个案判断。"
     externalFacts := ["纳税期限、明显迹象或其他风险、责令与未提供事实、批准时间和授权。"] },
   fun f =>
     let risk := f.withinTerm.and (f.clearTransferOrConcealment.or f.otherRiskOfNonpayment)
     if f.goodsTaxpayer = .established then
       (risk, FactStatus.all [risk, f.ordered, f.noSecurity, approved f.approval])
     else (.undetermined, .undetermined)⟩

theorem security_iff (f : Security) :
    (security.expected f).2 = .established ↔
      f.goodsTaxpayer = .established ∧ f.withinTerm = .established ∧
      (f.clearTransferOrConcealment = .established ∨ f.otherRiskOfNonpayment = .established) ∧
      f.ordered = .established ∧ f.noSecurity = .established ∧
      (f.approval.regionalChief = .established ∨
        f.approval.subordinateChief = .established ∧ f.approval.delegatedByRegional = .established) := by
  by_cases h : f.goodsTaxpayer = .established <;>
    simp [security, h, approved, FactStatus.all, FactStatus.and_eq_established_iff, either, and_assoc]

theorem order_first (a : Approval) (x : FactStatus) :
    security.expected ⟨.established, .established, x, .established, .negated, .established, a⟩ =
      (.established, .negated) := by cases x <;> rfl

@[legal_model] structure CollectionFacts where
  taxpayerOrWithholder : FactStatus
  missedPaymentOrRemittance : FactStatus
  orderedToPay : FactStatus
  stillUnpaidAfterLimit : FactStatus
  justified : FactStatus
  approval : Approval

/-- 第一项为限期缴纳命令的义务，第二项仅为本条执行条件，不能替代配套催告审查。 -/
@[legal_model] def enforcement : LegalModel (CollectionFacts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 50, "1"⟩,
        "纳税人、扣缴义务人未按照规定的期限缴纳或者解缴税款的，由海关责令其限期缴纳；逾期仍未缴纳且无正当理由的，经直属海关关长或者其授权的隶属海关关长批准，海关可以实施下列强制执行措施："⟩
     methods := [.literal]
     conclusion := "原期限未缴或未解缴应责令限缴。限缴后仍逾期、无正当理由且获批准才可执行。"
     scopeNote := "只判本条统领句，未核实主体时不作结论。征税管理办法第73条另查催告。"
     externalFacts := ["主体、原期限、限缴命令、届满未缴、理由及执行前批准。"] },
   fun f =>
     if f.orderedToPay = .negated ∧ f.stillUnpaidAfterLimit = .established then
       (.undetermined, .undetermined)
     else if f.taxpayerOrWithholder = .established then
       (f.missedPaymentOrRemittance, FactStatus.all [f.missedPaymentOrRemittance,
        f.orderedToPay, f.stillUnpaidAfterLimit, f.justified.not, approved f.approval])
     else (.undetermined, .undetermined)⟩

theorem execution_iff (f : CollectionFacts) :
    (enforcement.expected f).2 = .established ↔
      f.taxpayerOrWithholder = .established ∧ f.missedPaymentOrRemittance = .established ∧
      f.orderedToPay = .established ∧ f.stillUnpaidAfterLimit = .established ∧
      f.justified = .negated ∧ (f.approval.regionalChief = .established ∨
        f.approval.subordinateChief = .established ∧ f.approval.delegatedByRegional = .established) := by
  have hj : f.justified.not = .established ↔ f.justified = .negated := by
    cases f.justified <;> decide
  by_cases conflict : f.orderedToPay = .negated ∧ f.stillUnpaidAfterLimit = .established
  · simp [enforcement, conflict.1, conflict.2]
  by_cases h : f.taxpayerOrWithholder = .established <;>
    simp [enforcement, conflict, h, approved, FactStatus.all, FactStatus.and_eq_established_iff,
      either, hj]

theorem inconsistent_order (f : CollectionFacts) :
    enforcement.expected { f with orderedToPay := .negated, stillUnpaidAfterLimit := .established } =
      (.undetermined, .undetermined) := by rfl

/-- 自各自起点到所查行为，输入为能覆盖该行为的最小法定单位数（向上取整）。
日历和顺延由外部核定，缺少起点或行为时间即未定。 -/
@[legal_model] def withinLimit (limit : Nat) (elapsed : Option Nat) : FactStatus :=
  match elapsed with
  | none => .undetermined
  | some n => .ofBool (decide (n ≤ limit))

/-- 三段各自取证。查实和通知必须都在受理后的期限内。 -/
@[legal_model] structure Refund where
  writtenToCustoms : FactStatus
  filingYearsFromPayment : Option Nat
  verificationDaysFromAcceptance : Option Nat
  noticeDaysFromAcceptance : Option Nat
  handlingMonthsFromReceipt : Option Nat

@[legal_model] def refund : LegalModel (Refund → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 51, "2"⟩,
        "纳税人发现多缴税款的，可以自缴纳税款之日起三年内，向海关书面申请退还多缴的税款。海关应当自受理申请之日起三十日内查实并通知纳税人办理退还手续，纳税人应当自收到通知之日起三个月内办理退还手续。"⟩
     methods := [.literal]
     conclusion := "书面申请、查实并通知、办理分别从缴款、受理、收通知起算。内含届满端点。"
     scopeNote := "纳税人发现多缴的退还路径。独立检查各段，不从申请推定受理或从通知推定收悉。"
     assumptions := ["按依法调整后的周年、日、月届满点计，超过端点即进入下一单位。"]
     externalFacts := ["主体及多缴事实已确定，书面形式、各起点与相应行为间依法计入的期间。"] },
   fun f =>
     (f.writtenToCustoms.and (withinLimit 3 f.filingYearsFromPayment),
      (withinLimit 30 f.verificationDaysFromAcceptance).and
        (withinLimit 30 f.noticeDaysFromAcceptance),
      withinLimit 3 f.handlingMonthsFromReceipt)⟩

theorem refund_limits (y v n m : Nat) (w : FactStatus) :
    refund.expected ⟨w, some y, some v, some n, some m⟩ =
      (.established, .established, .established) ↔
      w = .established ∧ y ≤ 3 ∧ v ≤ 30 ∧ n ≤ 30 ∧ m ≤ 3 := by
  have h (a b : Nat) : withinLimit a (some b) = .established ↔ b ≤ a := by
    by_cases he : b ≤ a <;> simp [withinLimit, he, FactStatus.ofBool]
  simp [refund, FactStatus.and_eq_established_iff, h, and_assoc]

theorem missing_clocks (f : Refund) :
    (refund.expected { f with writtenToCustoms := .established, filingYearsFromPayment := none }).1 = .undetermined ∧
    (refund.expected { f with verificationDaysFromAcceptance := none, noticeDaysFromAcceptance := some 30 }).2.1 = .undetermined ∧
    (refund.expected { f with verificationDaysFromAcceptance := some 30, noticeDaysFromAcceptance := none }).2.1 = .undetermined ∧
    (refund.expected { f with handlingMonthsFromReceipt := none }).2.2 = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : refund.expected ⟨.established, some 3, some 29, some 31, some 3⟩ =
    (.established, .negated, .established) := by decide

/-- 并列比较同一多缴事实的申请期间，不裁断跨法适用。 -/
@[legal_model] def customsWindow : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_010", "2021-04-29", 63, "1"⟩,
        "海关多征的税款，海关发现后应当立即退还；纳税义务人自缴纳税款之日起一年内，可以要求海关退还。"⟩
     methods := [.literal]
     conclusion := "只比较纳税义务人自缴纳税款起一年内提出退还要求的期限。"
     scopeNote := "《中华人民共和国海关法》2021年修正文本，不据此否定关税法上的申请。"
     externalFacts := ["与关税法比较时，同一人兼具两法所需资格，缴款后期间按相同周年口径核定。"] },
   withinLimit 1⟩

theorem different_windows (y : Nat) (v n m : Option Nat) :
    ((refund.expected ⟨.established, some y, v, n, m⟩).1 = .established ∧
      customsWindow.expected (some y) = .negated ↔ 2 ≤ y ∧ y ≤ 3) ∧
    (refund.expected ⟨.established, none, v, n, m⟩).1 = customsWindow.expected none := by
  by_cases h : y ≤ 3 <;> by_cases k : y ≤ 1 <;>
    simp [refund, customsWindow, withinLimit, h, k, FactStatus.ofBool, FactStatus.and] <;> omega

/- 第66条。仅就同一当事人不服同一海关行政行为的情形核对。 -/
@[legal_model, legal_non_action] inductive Party where
  | taxpayer | withholder | guarantor
  deriving DecidableEq

@[legal_model] def parties : LegalModel (List Party) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 66, "1"⟩,
        "纳税人、扣缴义务人、担保人对海关确定纳税人、商品归类、货物原产地、纳税地点、计征方式、计税价格、适用税率或者汇率，决定减征或者免征税款，确认应纳税额、补缴税款、退还税款以及加收滞纳金等征税事项有异议的，应当依法先向上一级海关申请行政复议；对行政复议决定不服的，可以依法向人民法院提起行政诉讼。"⟩
     methods := [.literal]
     conclusion := "征税异议明列三类主体，担保人也在内。"
     scopeNote := "不推断其他当事人的救济资格。" },
   [.taxpayer, .withholder, .guarantor]⟩

@[legal_model] def partyMapping : LegalModel.EnumerationMapping parties where
  entries := [("纳税人", [.taxpayer]), ("扣缴义务人", [.withholder]), ("担保人", [.guarantor])]

/-- 异议的事项类别，具体行为由外部核定。 -/
@[legal_model, legal_non_action] inductive Matter where
  | person | classification | origin | place | method | price | rate | exchange
  | reduction | exemption | due | supplement | refund | surcharge
  deriving DecidableEq

@[legal_model] def matters : LegalModel (List Matter) :=
  ⟨{ source := parties.reading.source
     methods := [.literal]
     conclusion := "各明列事项均属征税事项，等字保留未列举事项的归类空间。"
     scopeNote := "按确定、决定、确认或加收的对象分类，不扩张至所有海关行为。" },
   [.person, .classification, .origin, .place, .method, .price, .rate, .exchange,
    .reduction, .exemption, .due, .supplement, .refund, .surcharge]⟩

@[legal_model] def matterMapping : LegalModel.EnumerationMapping matters where
  entries := [("确定纳税人", [.person]),
    ("商品归类", [.classification]),
    ("货物原产地", [.origin]),
    ("纳税地点", [.place]),
    ("计征方式", [.method]),
    ("计税价格", [.price]),
    ("适用税率", [.rate]),
    ("汇率", [.exchange]),
    ("减征", [.reduction]),
    ("免征税款", [.exemption]),
    ("应纳税额", [.due]),
    ("补缴税款", [.supplement]),
    ("退还税款", [.refund]),
    ("加收滞纳金", [.surcharge])]

/-- 明列事项直接归类，其他事项以外部核定的征税性质为准。 -/
@[legal_model] def taxNature : LegalModel (Sum Matter FactStatus → FactStatus) :=
  ⟨{ source := parties.reading.source
     methods := [.literal]
     conclusion := "明列事项不依赖对兜底范围的解释，未列事项不默认转入第二款。"
     scopeNote := "左支输入明列类别，右支输入其余事项是否属于征税事项的核定结果。" },
   fun issue => match issue with
    | .inl m => if m ∈ matters.expected then .established else .undetermined
    | .inr status => status⟩

/-- 依次为须先向上一级海关复议、对复议决定不服可诉。
none 表示没有核定到明列身份；不得切换成第二款。 -/
@[legal_model] def taxReview :
    LegalModel (Option Party → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := parties.reading.source
     methods := [.literal]
     conclusion := "明列主体对征税事项有异议须先复议，对该复议决定不服才进入本款诉讼路径。"
     scopeNote := "征税事项含适用税率和退还税款，等字所及须另核。否定仅排除本款路径。"
     externalFacts := ["当事人身份、是否征税事项、上一级海关已作复议决定且当事人仍不服。"] },
   fun role tax dissatisfied =>
     match role with
     | none => (.undetermined, .undetermined)
     | some p =>
       if p ∈ parties.expected then (tax, tax.and dissatisfied)
       else (.undetermined, .undetermined)⟩

/-- 两项分别表示本款允许申请行政复议和直接提起行政诉讼。 -/
@[legal_model] def otherReview : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_066", "2024-12-01", 66, "2"⟩,
        "当事人对海关作出的前款规定以外的行政行为不服的，可以依法申请行政复议，也可以依法向人民法院提起行政诉讼。"⟩
     methods := [.literal]
     conclusion := "当事人不服其他海关行政行为时，本款并列提供复议和诉讼。"
     scopeNote := "仅核本条分流，其他法律规定的复议前置与受理条件另查。"
     externalFacts := ["是否为不服该行为的当事人，行为是否属于前款征税事项。"] },
   fun party tax =>
     if party = .established then (tax.not, tax.not) else (.undetermined, .undetermined)⟩

theorem listed_review (p : Party) (m : Matter) :
    taxReview.expected (some p) (taxNature.expected (.inl m)) .negated =
      (.established, .negated) ∧
    otherReview.expected .established (taxNature.expected (.inl m)) = (.negated, .negated) := by
  have h : taxNature.expected (.inl m) = .established := by cases m <;> decide
  rw [h]
  cases p <;> decide

theorem review_first (p : Party) (d : FactStatus) :
    taxReview.expected (some p) .established d = (.established, d) ∧
    otherReview.expected .established .established = (.negated, .negated) := by
  cases p <;> cases d <;> decide

theorem other_choice (p : Party) (d : FactStatus) :
    taxReview.expected (some p) .negated d = (.negated, .negated) ∧
    otherReview.expected .established .negated = (.established, .established) := by
  cases p <;> cases d <;> decide

theorem unresolved_review (t d : FactStatus) :
    taxReview.expected none t d = (.undetermined, .undetermined) ∧
    otherReview.expected .established (taxNature.expected (.inr .undetermined)) = (.undetermined, .undetermined) := by
  exact ⟨rfl, rfl⟩

-- 检查登记位置，防止调整相邻款时误移条号。
example : [origin.reading.source.provision.article,
    mfnEligible.reading.source.provision.article,
    treatyEligible.reading.source.provision.article,
    preferenceEligible.reading.source.provision.article,
    ordinaryEligible.reading.source.provision.article,
    mfnRate.reading.source.provision.article,
    treatyRate.reading.source.provision.article,
    preferenceRate.reading.source.provision.article,
    ordinaryRate.reading.source.provision.article,
    exportRate.reading.source.provision.article,
    security.reading.source.provision.article,
    enforcement.reading.source.provision.article,
    refund.reading.source.provision.article,
    customsWindow.reading.source.provision.article,
    parties.reading.source.provision.article,
    otherReview.reading.source.provision.article] =
    [11, 12, 12, 12, 12, 13, 13, 13, 13, 13, 44, 50, 51, 63, 66, 66] := by rfl

end CnLaw.Semantics.CustomsDuty.Collection
