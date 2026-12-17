import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import Init.Omega

/-!
# 《中华人民共和国企业所得税法》所得归属、扣缴、年度扣除与申报
2018-12-29 第二次修正施行。第2、3、37条逐笔查所得，第9、10、18条查年度限额
和结转，第54、55条查期间。金额输入为分，比例以百分之一分精确比较。
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193018/content.html
各判断分别适用于已核定的相应主体，不据单笔所得推定年度申报义务。
-/
namespace CnLaw.Semantics.EnterpriseIncomeTax.AnnualAssessment
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive Status where
  | resident
  | nonresident
  deriving DecidableEq, Repr

@[legal_model] def categories : LegalModel (List Status) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ 2 "1" "企业分为居民企业和非居民企业。"
     methods := [.literal]
     conclusion := "按本法区分两类身份。"
     scopeNote := "限本法企业，不能归类时另用空值。" },
   [.resident, .nonresident]⟩

@[legal_model] def categoryTerms : LegalModel.EnumerationMapping categories where
  entries := [("居民企业", [.resident]), ("非居民企业", [.nonresident])]

/-- 成立依据只核一次，肯定为依法境内成立，否定为依外国（地区）法律成立。
无法归入其一或证据冲突均用未定。 -/
@[legal_model] def resident : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ 2 "2"
        "本法所称居民企业，是指依法在中国境内成立，或者依照外国（地区）法律成立但实际管理机构在中国境内的企业。"
     methods := [.literal]
     conclusion := "境内依法成立即足，依境外法成立则再查实际管理机构。"
     scopeNote := "第1条适用主体。成立依据不明时暂不归类。"
     externalFacts := ["成立依据、实际管理机构是否在境内，按实施条例第3、4条核定。"] },
   fun formed managed => match formed with
     | .established => .established
     | .negated => managed
     | .undetermined => .undetermined⟩

@[legal_model] def classify :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Status) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ 2 "3"
        "本法所称非居民企业，是指依照外国（地区）法律成立且实际管理机构不在中国境内，但在中国境内设立机构、场所的，或者在中国境内未设立机构、场所，但有来源于中国境内所得的企业。"
     methods := [.literal, .systematic]
     supporting := [⟨resident.reading.source, .relatedProvision, "先核居民身份。"⟩]
     conclusion := "境外法成立且实际管理机构在境外，设境内机构场所或有境内来源所得即可归入非居民。"
     scopeNote := "未满足任一类或资料不足均不输出身份。"
     externalFacts := ["成立、管理、境内机构场所、境内来源所得。"] },
   fun formed managed office domestic => match resident.expected formed managed with
     | .established => some .resident
     | .negated => if office.or domestic = .established then some .nonresident else none
     | .undetermined => none⟩

theorem resident_iff (f m o d : FactStatus) :
    classify.expected f m o d = some .resident ↔
      f = .established ∨ (f = .negated ∧ m = .established) := by
  cases f <;> cases m <;> cases o <;> cases d <;> decide

theorem nonresident_iff (f m o d : FactStatus) :
    classify.expected f m o d = some .nonresident ↔
      f = .negated ∧ m = .negated ∧ (o = .established ∨ d = .established) := by
  cases f <;> cases m <;> cases o <;> cases d <;> decide

theorem unclassified_iff (f m o d : FactStatus) :
    classify.expected f m o d = none ↔
      f = .undetermined ∨ (f = .negated ∧ (m = .undetermined ∨
        (m = .negated ∧ o ≠ .established ∧ d ≠ .established))) := by
  cases f <;> cases m <;> cases o <;> cases d <;> decide

/-- 逐笔记录。境内机构取得和实际联系分别取证，不能由一项直接推另一项。 -/
@[legal_model] structure Income where
  formed : FactStatus
  managed : FactStatus
  office : FactStatus
  otherDomestic : FactStatus
  domestic : FactStatus
  acquiredByOffice : FactStatus
  connected : FactStatus

@[legal_model] def officeIncome : LegalModel (Income → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ 3 "2"
        "非居民企业在中国境内设立机构、场所的，应当就其所设机构、场所取得的来源于中国境内的所得，以及发生在中国境外但与其所设机构、场所有实际联系的所得，缴纳企业所得税。"
     methods := [.literal]
     conclusion := "境内看机构取得，境外看实际联系。"
     scopeNote := "仅核已设机构的非居民企业的所得条件，身份由总判断核实。"
     externalFacts := ["来源地、取得主体、实施条例第8条的实际联系。"] },
   fun x => (x.domestic.and x.acquiredByOffice).or (x.domestic.not.and x.connected)⟩

@[legal_model] def sourceIncome : LegalModel (Income → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ 3 "3"
        "非居民企业在中国境内未设立机构、场所的，或者虽设立机构、场所但取得的所得与其所设机构、场所没有实际联系的，应当就其来源于中国境内的所得缴纳企业所得税。"
     methods := [.literal]
     conclusion := "仅境内来源，未设机构或已设但无实际联系。"
     scopeNote := "仅核非居民所得条件，不单独判断身份或税款。"
     externalFacts := ["机构场所、所得来源和实际联系。"] },
   fun x => x.domestic.and (x.office.not.or (x.office.and x.connected.not))⟩

/-- 两项输出依次为第3条所得范围、第3款路径。无机构却称其取得或有联系时拒判。 -/
@[legal_model] def scope : LegalModel (Income → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ 3 "1" "居民企业应当就其来源于中国境内、境外的所得缴纳企业所得税。"
     methods := [.literal, .systematic]
     supporting := [⟨classify.reading.source, .relatedProvision, "按企业全部境内来源所得核身份。"⟩,
       ⟨officeIncome.reading.source, .relatedProvision, "第2款。"⟩,
       ⟨sourceIncome.reading.source, .relatedProvision, "第3款。"⟩]
     conclusion := "居民覆盖境内外，非居民合并两款范围并单列第3款。"
     scopeNote := "只核范围，免税和协定另核。"
     externalFacts := ["本笔以外有无境内来源所得，与本笔合并判断。"] },
   fun x =>
     if x.office = .negated ∧ (x.acquiredByOffice.or x.connected) = .established then
       (.undetermined, .undetermined)
     else match classify.expected x.formed x.managed x.office (x.domestic.or x.otherDomestic) with
       | none => (.undetermined, .undetermined)
       | some .resident => (.established, .negated)
       | some .nonresident =>
         let s := sourceIncome.expected x
         ((x.office.and (officeIncome.expected x)).or s, s)⟩

@[legal_model] def withholding : LegalModel (Income → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ 37 "1"
        "对非居民企业取得本法第三条第三款规定的所得应缴纳的所得税，实行源泉扣缴，以支付人为扣缴义务人。"
     methods := [.literal, .systematic]
     supporting := [⟨sourceIncome.reading.source, .relatedProvision, "限定第3款所得。"⟩]
     conclusion := "核实第3款路径后，查该笔是否有应缴税款，确定支付人的本条扣缴义务。"
     scopeNote := "不推算税额、扣缴时点或第38条指定扣缴。"
     externalFacts := ["减免和协定处理后是否仍有应缴税款。"] },
   fun x due => match (scope.expected x).2 with
     | .established => due
     | .negated => .negated
     | .undetermined => .undetermined⟩

-- 第37条只转引第3条第3款。防止改动条号后，计算不变却误引相邻条文。
example :
    [categories.reading.source, resident.reading.source, classify.reading.source,
     scope.reading.source, officeIncome.reading.source, sourceIncome.reading.source,
     withholding.reading.source].map (fun src => (src.provision.article, src.provision.paragraph)) =
    [(2, "1"), (2, "2"), (2, "3"), (3, "1"), (3, "2"), (3, "3"), (37, "1")] := by decide

theorem resident_worldwide (x : Income)
    (h : resident.expected x.formed x.managed = .established)
    (consistent : ¬ (x.office = .negated ∧ (x.acquiredByOffice.or x.connected) = .established)) :
    scope.expected x = (.established, .negated) := by
  simp [scope, consistent, classify, h]

theorem no_office (other due : FactStatus) :
    let x : Income := ⟨.negated, .negated, .negated, other, .established, .negated, .negated⟩
    scope.expected x = (.established, .established) ∧ withholding.expected x due = due := by
  cases other <;> cases due <;> decide

theorem foreign_connection (link acquired other : FactStatus) :
    let x : Income := ⟨.negated, .negated, .established, other, .negated, acquired, link⟩
    scope.expected x = (link, .negated) := by
  cases link <;> cases acquired <;> cases other <;> decide

theorem domestic_routes (acquired link due : FactStatus) :
    let x : Income := ⟨.negated, .negated, .established, .undetermined, .established, acquired, link⟩
    (scope.expected x).1 = acquired.or link.not ∧
    (withholding.expected x due = .established ↔ link = .negated ∧ due = .established) := by
  cases acquired <;> cases link <;> cases due <;> decide

theorem inconsistent_office (x : Income) (h : x.office = .negated)
    (hc : x.acquiredByOffice = .established ∨ x.connected = .established) :
    scope.expected x = (.undetermined, .undetermined) := by
  rcases hc with h' | h'
  · simp [scope, h, h', FactStatus.or]
  · cases ha : x.acquiredByOffice <;> simp [scope, h, h', ha, FactStatus.or]

/-- 年度会计利润（可负）、有效旧额、当年合格额均以分输入。
返回旧额和新额各自占用的限额，单位为百分之一分，不推定申报舍入。 -/
@[legal_model] def deduction : LegalModel (Int → Nat → Nat → Nat × Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ 9 "1"
        "企业发生的公益性捐赠支出，在年度利润总额12％以内的部分，准予在计算应纳税所得额时扣除；超过年度利润总额12％的部分，准予结转以后三年内在计算应纳税所得额时扣除。"
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "caishui-2018-15" "财政部 税务总局关于公益性捐赠支出企业所得税税前结转扣除有关政策的通知",
         "2018-02-11", 4, "1"⟩,
         "企业在对公益性捐赠支出计算扣除时，应先扣除以前年度结转的捐赠支出，再扣除当年发生的捐赠支出。"⟩,
         .companionNorm, "财税〔2018〕15号第四条，按以前年度优先分配共同限额。"⟩]
     conclusion := "12/100含本数，按实施条例第53条合并计算，非正利润无正额度。"
     scopeNote := "一般限额内尽量扣除，不含特殊全额扣除，不分配旧额内部顺序。"
     externalFacts := ["年度会计利润、经资格和期限核实的结转额与当年发生额。"] },
   fun profit old fresh =>
     let cap := profit.toNat * 12
     let prior := min (old * 100) cap
     (prior, min (fresh * 100) (cap - prior))⟩

theorem shared_cap (p : Int) (o n : Nat) :
    let used := deduction.expected p o n
    used.1 + used.2 = min ((o + n) * 100) (p.toNat * 12) ∧
      (used.2 = n * 100 ↔ n = 0 ∨ (o + n) * 100 ≤ p.toNat * 12) := by
  simp only [deduction]
  omega

theorem priority_and_fen (k o : Nat) (h : o < 12 * k) :
    let p : Int := ↑(100 * k)
    let room := 12 * k - o
    deduction.expected p o (room - 1) = (100 * o, 100 * (room - 1)) ∧
    deduction.expected p o room = (100 * o, 100 * room) ∧
    deduction.expected p o (room + 1) = (100 * o, 100 * room) := by
  simp only [deduction, Int.toNat_natCast, Prod.mk.injEq]
  omega

theorem no_room (p : Int) (o n : Nat) (h : p ≤ 0 ∨ p.toNat * 12 ≤ o * 100) :
    deduction.expected p o n = (p.toNat * 12, 0) := by
  simp only [deduction, Prod.mk.injEq]
  omega

example : deduction.expected 1 0 1 = (0, 12) := by decide

/-- 同一笔捐赠是否落在第9条范围，由外部查明。后续年度序号从1开始。 -/
@[legal_model] def donationWindow : LegalModel (FactStatus → Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ 10 "1.5" "（五）本法第九条规定以外的捐赠支出；"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_05_040", "2018-12-29"⟩ 10 "1" "在计算应纳税所得额时，下列支出不得扣除：",
         .relatedProvision, "第10条统领句。"⟩,
       ⟨deduction.reading.source, .relatedProvision, "超额部分可向以后3年结转。"⟩]
     conclusion := "分别判断第5项禁止扣除和未扣部分是否进入以后年度结转期。超过当年上限不改变捐赠性质。"
     scopeNote := "序号0为发生年度，结转期内仍受使用年度限额约束。"
     externalFacts := ["第9条资格、距发生年度的纳税年度数。"] },
   fun eligible age =>
     (eligible.not, eligible.and (.ofBool (decide (0 < age ∧ age ≤ 3))))⟩

theorem outside_donation (age : Nat) :
    donationWindow.expected .negated age = (.established, .negated) ∧
    (donationWindow.expected .undetermined age).1 = .undetermined := by
  simp [donationWindow, FactStatus.not, FactStatus.and]

theorem donation_years (age : Nat) :
    donationWindow.expected .established age = (.negated, .established) ↔
      age = 1 ∨ age = 2 ∨ age = 3 := by
  by_cases h : 0 < age ∧ age ≤ 3 <;>
    simp only [donationWindow, h, decide_false, FactStatus.not, FactStatus.ofBool,
      FactStatus.and] <;> simp <;> omega

/-- 对同一笔仍有余额的亏损，逐年核定是否具有任一资格。
输入为亏损年度、拟使用年度和逐年度资格，限连续普通公历纳税年度。 -/
@[legal_model] def lossWindow : LegalModel (Nat → Nat → (Nat → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ 18 "1"
        "企业纳税年度发生的亏损，准予向以后年度结转，用以后年度的所得弥补，但结转年限最长不得超过五年。"
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "caishui-2018-76" "财政部 税务总局关于延长高新技术企业和科技型中小企业亏损结转年限的通知",
         "2018-07-11", 1, "1"⟩,
         "自2018年1月1日起，当年具备高新技术企业或科技型中小企业资格（以下统称资格）的企业，其具备资格年度之前5个年度发生的尚未弥补完的亏损，准予结转以后年度弥补，最长结转年限由5年延长至10年。"⟩,
         .companionNorm, "财税〔2018〕76号第一条。资格年度回看5年，延长从亏损年度起算。"⟩]
     conclusion := "第1至5年不问资格，第6至10年只查亏损后5年内自2018年起的资格。"
     scopeNote := "本版施行后核定的结转期间，不计算可抵所得和实际余额，不含重组、搬迁及其他专项政策。"
     externalFacts := ["按实施条例第10条核实亏损，逐年核定高新技术企业或科技型中小企业资格。"] },
   fun loss use qualified =>
     if use ≤ loss ∨ loss + 10 < use then .negated
     else if use ≤ loss + 5 then .established
     else [1, 2, 3, 4, 5].foldl (fun (acc : FactStatus) i =>
       acc.or (if 2018 ≤ loss + i then qualified (loss + i) else .negated)) .negated⟩

theorem loss_limits (y t : Nat) (q : Nat → FactStatus) :
    (y < t ∧ t ≤ y + 5 → lossWindow.expected y t q = .established) ∧
    (t ≤ y ∨ y + 11 ≤ t → lossWindow.expected y t q = .negated) := by
  simp only [lossWindow]
  split
  · simp; omega
  · split <;> simp <;> omega

theorem extension_iff (y t : Nat) (q : Nat → FactStatus) (h : y + 5 < t) :
    lossWindow.expected y t q = .established ↔ t ≤ y + 10 ∧
      ∃ yr, y < yr ∧ yr ≤ y + 5 ∧ 2018 ≤ yr ∧ q yr = .established := by
  have hor (a b : FactStatus) : a.or b = .established ↔
      a = .established ∨ b = .established := by cases a <;> cases b <;> decide
  have hit (i : Nat) : (if 2018 ≤ y + i then q (y + i) else .negated) = .established ↔
      2018 ≤ y + i ∧ q (y + i) = .established := by split <;> simp_all <;> omega
  by_cases ht : t ≤ y + 10
  · have hn : ¬ (t ≤ y ∨ y + 10 < t) := by omega
    simp only [lossWindow, ite_eq_right hn, ite_eq_right (Nat.not_le.mpr h), List.foldl_cons,
      List.foldl_nil, hor, hit, ht, true_and, reduceCtorEq, false_or]
    constructor
    · rintro ((((h₁ | h₂) | h₃) | h₄) | h₅)
      · exact ⟨y+1, by omega, by omega, by assumption⟩
      · exact ⟨y+2, by omega, by omega, by assumption⟩
      · exact ⟨y+3, by omega, by omega, by assumption⟩
      · exact ⟨y+4, by omega, by omega, by assumption⟩
      · exact ⟨y+5, by omega, by omega, by assumption⟩
    · rintro ⟨yr, lo, hi, date, qual⟩
      have e : yr = y+1 ∨ yr = y+2 ∨ yr = y+3 ∨ yr = y+4 ∨ yr = y+5 := by omega
      rcases e with rfl | rfl | rfl | rfl | rfl <;> simp [date, qual]
  · simp [lossWindow, ht, Nat.lt_of_not_le ht]

theorem missing_qualification (y t : Nat) (hy : 2017 ≤ y) (h : y + 5 < t) (ht : t ≤ y + 10) :
    lossWindow.expected y t (fun _ => .undetermined) = .undetermined := by
  have hn : ¬ (t ≤ y ∨ y + 10 < t) := by omega
  simp only [lossWindow, ite_eq_right hn, ite_eq_right (Nat.not_le.mpr h), List.foldl_cons, List.foldl_nil, show 2018 ≤ y+1 by omega,
    show 2018 ≤ y+2 by omega, show 2018 ≤ y+3 by omega, show 2018 ≤ y+4 by omega,
    show 2018 ≤ y+5 by omega, ite_true, FactStatus.or]

example : lossWindow.expected 2019 2024 (fun _ => .negated) = .established := by decide
example : lossWindow.expected 2019 2025 (fun _ => .negated) = .negated := by decide
example : lossWindow.expected 2012 2022 (fun _ => .established) = .negated := by decide
example : lossWindow.expected 2013 2023 (fun _ => .established) = .established := by decide

@[legal_model, legal_non_action] inductive Cycle where
  | monthly
  | quarterly
  deriving DecidableEq, Repr

@[legal_model] def cycles : LegalModel (List Cycle) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ 54 "1" "企业所得税分月或者分季预缴。"
     methods := [.literal]
     conclusion := "区分月末和季末两个起算事件。"
     scopeNote := "按实施条例第127条由税务机关核定。" },
   [.monthly, .quarterly]⟩

@[legal_model] def cycleTerms : LegalModel.EnumerationMapping cycles where
  entries := [("分月", [.monthly]), ("分季", [.quarterly])]

/-- 已办妥申报和预缴时，取两者较晚者的法定日序。分别从月末、季末起算。 -/
@[legal_model] def advance :
    LegalModel (Option Cycle → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ 54 "2"
        "企业应当自月份或者季度终了之日起十五日内，向税务机关报送预缴企业所得税纳税申报表，预缴税款。"
     methods := [.literal]
     supporting := [⟨cycles.reading.source, .relatedProvision, "按核定周期选择起点。"⟩]
     conclusion := "选定周期后检查完成日是否在第15日以内。"
     scopeNote := "仅核已完成事项的期间，未核周期或相应日序不判。"
     externalFacts := ["核定周期、含顺延处理的法定计入日序。"] },
   fun cycle month quarter =>
     match cycle.bind (fun c => match c with | .monthly => month | .quarterly => quarter) with
     | none => .undetermined
     | some d => .ofBool (decide (d ≤ 15))⟩

/-- 序号指完成时所处的法定月份，进入下一月即递增，不以已满月数截尾。 -/
@[legal_model] def annual : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ 54 "3"
        "企业应当自年度终了之日起五个月内，向税务机关报送年度企业所得税纳税申报表，并汇算清缴，结清应缴应退税款。"
     methods := [.literal]
     conclusion := "年度申报、汇缴和结清全部完成的最迟时点须在第5个月结束前或届满时。"
     scopeNote := "普通年度，按日历月，未将月份折算为固定日数。"
     externalFacts := ["自年度终了起的法定月序，含顺延处理。"] },
   fun month => match month with
     | none => .undetermined
     | some m => .ofBool (decide (m ≤ 5))⟩

@[legal_model] def settlement :
    LegalModel (FactStatus → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_040", "2018-12-29"⟩ 55 "1"
        "企业在年度中间终止经营活动的，应当自实际经营终止之日起六十日内，向税务机关办理当期企业所得税汇算清缴。"
     methods := [.literal, .systematic]
     supporting := [⟨annual.reading.source, .relatedProvision, "普通年度适用5个月。"⟩]
     conclusion := "年度中间终止经营时，改查实际终止后第60日上限。"
     scopeNote := "只选当期汇算清缴期间，不判断清算所得申报或注销条件。"
     externalFacts := ["是否年中终止、普通年度完成月序、实际终止后汇缴完成日序。"] },
   fun ended month day => match ended with
     | .negated => annual.expected month
     | .undetermined => .undetermined
     | .established => match day with
       | none => .undetermined
       | some d => .ofBool (decide (d ≤ 60))⟩

theorem advance_limits (d : Nat) (other : Option Nat) :
    (advance.expected (some .monthly) (some d) other = .established ↔ d < 16) ∧
    (advance.expected (some .quarterly) other (some d) = .negated ↔ 16 ≤ d) := by
  change (FactStatus.ofBool (decide (d ≤ 15)) = _ ↔ _) ∧
    (FactStatus.ofBool (decide (d ≤ 15)) = _ ↔ _)
  by_cases h : d ≤ 15 <;> simp [h, FactStatus.ofBool] <;> omega

theorem settlement_limits (m d : Nat) :
    (settlement.expected .negated (some m) (some d) = .established ↔ m < 6) ∧
    (settlement.expected .established (some m) (some d) = .established ↔ d < 61) := by
  by_cases hm : m ≤ 5 <;> by_cases hd : d ≤ 60 <;>
    simp [settlement, annual, hm, hd, FactStatus.ofBool] <;> omega

theorem missing_period (a b : Option Nat) :
    advance.expected none a b = .undetermined ∧
    advance.expected (some .monthly) none b = .undetermined ∧
    advance.expected (some .quarterly) a none = .undetermined ∧
    settlement.expected .undetermined a b = .undetermined ∧
    settlement.expected .negated none b = .undetermined ∧
    settlement.expected .established a none = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example : advance.expected (some .monthly) (some 15) (some 16) = .established ∧
    advance.expected (some .quarterly) (some 15) (some 16) = .negated := by decide

example : settlement.expected .established (some 2) (some 61) = .negated := by decide

end CnLaw.Semantics.EnterpriseIncomeTax.AnnualAssessment
