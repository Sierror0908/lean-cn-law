import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 个人独资企业解散时的债权申报与清偿

《中华人民共和国个人独资企业法》（1999-08-30 通过，2000-01-01 施行）第 27、29、31 条，
对应全国层 CivilCommercial.S014 的 i_35、i_36、i_38、i_40。
另核法释〔2012〕16 号批复（2012-12-18 施行）的程序入口与终结后未受偿额。

以依法解散、适用本法的个人独资企业为限。程序类型和送达事实由外部查明。
申报时间与债权是否存续分别处理，不能从申报期经过直接推出实体权利消灭。
-/
namespace CnLaw.Semantics.SoleProprietorshipLiquidation
open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 指定清算人为债权人申请、法院指定。实际参照破产清算时另列。 -/
@[legal_model, legal_non_action] inductive Route where
  | investor
  | appointed
  | bankruptcy
  deriving DecidableEq, Repr

/-- 已核实收到书面通知，或确认未收到通知但有有效公告，或尚未核实起算依据。 -/
@[legal_model, legal_non_action] inductive Service where
  | received
  | publicationOnly
  | unverified
  deriving DecidableEq, Repr

attribute [legal_auxiliary "尚未核实是否收到书面通知或有效公告的外部证据状态，非第27条第2款原文明列词项。"] Service.unverified

@[legal_auxiliary "申报窗口核验输出状态枚举（含未核实送达、法院指定与参照破产分流），非原文明列清单。"]
inductive Filing where
  | notPastInvestorLimit
  | pastInvestorLimit
  | checkService
  | checkCourtDirections
  | useBankruptcyRules
  deriving DecidableEq, Repr

/-- 第 27 条第 2 款。日序从已核实的起算事件计，事件当天为 0。
    只核超过通常申报日数与否，不判断当日申报效力，不换算日历、节假日或展期。 -/
@[legal_model] def filing (route : Route) (service : Service) (day : Nat) : Filing :=
  match route, service with
  | .bankruptcy, _ => .useBankruptcyRules
  | .appointed, _ => .checkCourtDirections
  | .investor, .unverified => .checkService
  | .investor, .received =>
      if day ≤ 30 then .notPastInvestorLimit else .pastInvestorLimit
  | .investor, .publicationOnly =>
      if day ≤ 60 then .notPastInvestorLimit else .pastInvestorLimit

theorem not_past_iff (route : Route) (s : Service) (d : Nat) :
    filing route s d = .notPastInvestorLimit ↔ route = .investor ∧
      ((s = .received ∧ d ≤ 30) ∨ (s = .publicationOnly ∧ d ≤ 60)) := by
  cases route <;> cases s <;> simp [filing]

theorem after_iff (route : Route) (s : Service) (d : Nat) :
    filing route s d = .pastInvestorLimit ↔ route = .investor ∧
      ((s = .received ∧ 30 < d) ∨ (s = .publicationOnly ∧ 60 < d)) := by
  cases route <;> cases s <;> simp [filing]

/-- 同一日序下两种起算依据产生不同窗口判断的精确区间。 -/
theorem windows_differ_iff (d : Nat) :
    filing .investor .received d ≠ filing .investor .publicationOnly d ↔
      30 < d ∧ d ≤ 60 := by
  simp only [filing]
  split <;> split <;> simp <;> omega

theorem no_inferred_recipient (s : Service) (d : Nat) :
    filing .appointed s d = .checkCourtDirections ∧
    filing .bankruptcy s d = .useBankruptcyRules ∧
    filing .investor .unverified d = .checkService := by
  exact ⟨rfl, rfl, rfl⟩

/-- 批复第一段。第一项是不能清偿到期债务，逾期本身不足以确定这一事实。
    满足条件只说明可以参照，不代替法院作程序选择。 -/
@[legal_model] def mayRefer (unableToPayDue insufficientAssets manifestInability : Bool) : Bool :=
  unableToPayDue && (insufficientAssets || manifestInability)

theorem referral_iff (due insufficient manifest : Bool) :
    mayRefer due insufficient manifest = true ↔
      due = true ∧ (insufficient = true ∨ manifest = true) := by
  simp [mayRefer]

/-- 普通解散清算中核定的第 29 条各组债务总额，单位为分。
    第一组包含所欠职工工资和社会保险费用，不为同组内部另设顺位。 -/
@[legal_model] structure Debts where
  labor : Nat
  tax : Nat
  other : Nat
  deriving DecidableEq, Repr

@[legal_auxiliary "三组债务总额的纯算术求和辅助函数，用于守恒与清偿顺位表达。"]
def Debts.total (d : Debts) : Nat := d.labor + d.tax + d.other

@[legal_model] structure Plan where
  paid : Debts
  surplus : Nat
  shortfall : Nat
  deriving DecidableEq, Repr

/-- 仅以可按第 29 条分配的企业净财产为限。第 31 条对应尚待投资人清偿的缺口，
    不预设实际能够追回的金额。 -/
@[legal_auxiliary "普通三顺位按序分配内部计算辅助，供公开规则 allocate 调用。"]
private def ordinary (d : Debts) (assets : Nat) : Plan :=
  let first := min assets d.labor
  let second := min (assets - first) d.tax
  let third := min (assets - first - second) d.other
  ⟨⟨first, second, third⟩, assets - d.total, d.total - assets⟩

/-- 清算人由法院指定不当然等于参照破产程序。后者不套用本模型的普通三顺位。 -/
@[legal_model] def allocate (route : Route) (d : Debts) (assets : Nat) : Option Plan :=
  if route = .bankruptcy then none else some (ordinary d assets)

theorem allocate_none_iff (route : Route) (d : Debts) (a : Nat) :
    allocate route d a = none ↔ route = .bankruptcy := by
  simp [allocate]

theorem ordinary_routes_agree (d : Debts) (a : Nat) :
    allocate .appointed d a = allocate .investor d a := rfl

private theorem ordinary_of_some {route : Route} {d : Debts} {a : Nat} {p : Plan}
    (h : allocate route d a = some p) : p = ordinary d a := by
  unfold allocate at h
  split at h
  · contradiction
  · exact (Option.some.inj h).symm

/-- 逐顺位前缀合计均等于可分财产与该前缀债务的较小者。 -/
theorem priority_totals (route : Route) (d : Debts) (a : Nat) (p : Plan)
    (h : allocate route d a = some p) :
    p.paid.labor = min a d.labor ∧
    p.paid.labor + p.paid.tax = min a (d.labor + d.tax) ∧
    p.paid.total = min a d.total := by
  rw [ordinary_of_some h]
  simp [ordinary, Debts.total]
  have addTier (a b c : Nat) :
      min a b + min (a - min a b) c = min a (b + c) := by omega
  rw [Nat.sub_sub, addTier, addTier]
  exact ⟨rfl, rfl⟩

theorem no_overpayment (route : Route) (d : Debts) (a : Nat) (p : Plan)
    (h : allocate route d a = some p) :
    p.paid.labor ≤ d.labor ∧ p.paid.tax ≤ d.tax ∧ p.paid.other ≤ d.other := by
  rw [ordinary_of_some h]
  exact ⟨Nat.min_le_right _ _, Nat.min_le_right _ _, Nat.min_le_right _ _⟩

theorem lower_tier_iff (route : Route) (d : Debts) (a : Nat) (p : Plan)
    (h : allocate route d a = some p) :
    (0 < p.paid.tax ↔ 0 < d.tax ∧ d.labor < a) ∧
    (0 < p.paid.other ↔ 0 < d.other ∧ d.labor + d.tax < a) := by
  obtain ⟨h₁, h₂, h₃⟩ := priority_totals _ _ _ _ h
  unfold Debts.total at h₃
  omega

theorem conservation (route : Route) (d : Debts) (a : Nat) (p : Plan)
    (h : allocate route d a = some p) :
    p.paid.total + p.surplus = a ∧ p.paid.total + p.shortfall = d.total ∧
    (0 < p.shortfall ↔ a < d.total) ∧ (0 < p.surplus ↔ d.total < a) := by
  obtain ⟨_, _, ht⟩ := priority_totals _ _ _ _ h
  rw [ht, ordinary_of_some h]
  simp only [ordinary]
  omega

@[legal_auxiliary "三顺位两段追加分配的纯算术合并辅助定理。"]
private theorem add_tranches (a b d x y z : Nat) (hx : x = min a d)
    (hy : y = min b (d - x)) (hz : z = min (a + b) d) : x + y = z := by
  omega

/-- 两份可分财产依次加入时，先清偿再用追加财产清偿余额，等于一次合并清偿。 -/
theorem successive_payments (route : Route) (d : Debts) (a b : Nat) (x y z : Plan)
    (hx : allocate route d a = some x)
    (hy : allocate route
      ⟨d.labor - x.paid.labor, d.tax - x.paid.tax, d.other - x.paid.other⟩ b = some y)
    (hz : allocate route d (a + b) = some z) :
    x.paid.labor + y.paid.labor = z.paid.labor ∧
    x.paid.tax + y.paid.tax = z.paid.tax ∧
    x.paid.other + y.paid.other = z.paid.other ∧
    x.surplus + y.surplus = z.surplus ∧ y.shortfall = z.shortfall := by
  obtain ⟨x₁, x₂, x₃⟩ := priority_totals _ _ _ _ hx
  obtain ⟨y₁, y₂, y₃⟩ := priority_totals _ _ _ _ hy
  obtain ⟨z₁, z₂, z₃⟩ := priority_totals _ _ _ _ hz
  have hbounds := no_overpayment _ _ _ _ hx
  have residual {u v w k : Nat} (hu : w ≤ u) (hv : k ≤ v) :
      (u - w) + (v - k) = (u + v) - (w + k) := by omega
  have l := add_tranches _ _ _ _ _ _ x₁ y₁ z₁
  have lt : x.paid.labor + x.paid.tax + (y.paid.labor + y.paid.tax) =
      z.paid.labor + z.paid.tax := by
    apply add_tranches _ _ _ _ _ _ x₂ _ z₂
    rw [y₂]
    exact congrArg (min b) (residual hbounds.1 hbounds.2.1)
  have all : x.paid.total + y.paid.total = z.paid.total := by
    apply add_tranches _ _ _ _ _ _ x₃ _ z₃
    rw [y₃]
    simp only [Debts.total]
    rw [residual hbounds.1 hbounds.2.1,
        residual (Nat.add_le_add hbounds.1 hbounds.2.1) hbounds.2.2]
  clear x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃
  obtain ⟨xa, _, _⟩ := conservation _ _ _ _ hx
  obtain ⟨yb, yd, _⟩ := conservation _ _ _ _ hy
  obtain ⟨zc, zd, _⟩ := conservation _ _ _ _ hz
  simp only [Debts.total] at *
  omega

/-- 批复第二段。参照破产清算且法院已裁定终结，核对单笔仍可主张的未受偿额。
    债权须另经核定且仍存续。超收或终结未经确认，均不据本段推算。 -/
@[legal_model] def afterClosure (route : Route) (closed : Bool) (claim paid : Nat) : Option Nat :=
  if route = .bankruptcy ∧ closed = true ∧ paid ≤ claim then some (claim - paid) else none

theorem closure_none_iff (route : Route) (closed : Bool) (c p : Nat) :
    afterClosure route closed c p = none ↔ route ≠ .bankruptcy ∨ closed = false ∨ c < p := by
  cases route <;> cases closed <;> simp [afterClosure]

theorem closure_amount_iff (route : Route) (closed : Bool) (c p r : Nat) :
    afterClosure route closed c p = some r ↔
      route = .bankruptcy ∧ closed = true ∧ p + r = c := by
  cases route <;> cases closed <;> simp [afterClosure] <;> omega

example : filing .investor .received 30 = .notPastInvestorLimit := by decide
example : filing .investor .received 31 = .pastInvestorLimit := by decide
example : filing .investor .publicationOnly 60 = .notPastInvestorLimit := by decide
example : filing .investor .publicationOnly 61 = .pastInvestorLimit := by decide
example : filing .investor .unverified 0 = .checkService := by decide
example : filing .appointed .received 31 = .checkCourtDirections := by decide
example : mayRefer false true true = false := by decide
example : mayRefer true false true = true := by decide

example : allocate .investor ⟨50, 20, 30⟩ 0 = some ⟨⟨0, 0, 0⟩, 0, 100⟩ := by decide
example : allocate .investor ⟨50, 20, 30⟩ 50 = some ⟨⟨50, 0, 0⟩, 0, 50⟩ := by decide
example : allocate .appointed ⟨50, 20, 30⟩ 71 = some ⟨⟨50, 20, 1⟩, 0, 29⟩ := by decide
example : allocate .investor ⟨50, 20, 30⟩ 100 = some ⟨⟨50, 20, 30⟩, 0, 0⟩ := by decide
example : allocate .investor ⟨50, 20, 30⟩ 101 = some ⟨⟨50, 20, 30⟩, 1, 0⟩ := by decide
example : allocate .bankruptcy ⟨50, 20, 30⟩ 71 = none := by decide
example : afterClosure .appointed true 100 71 = none := by decide
example : afterClosure .bankruptcy false 100 71 = none := by decide
example : afterClosure .bankruptcy true 100 101 = none := by decide
example : afterClosure .bankruptcy true 100 100 = some 0 := by decide
example : afterClosure .bankruptcy true 100 71 = some 29 := by decide

/-! ## 法源—解释绑定与 NormVerify 逐条核验投影（第 27、29、31 条） -/

@[legal_model] def filingRule : LegalModel (Route → Service → Nat → Filing) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 27 "2"
    "投资人自行清算的，应当在清算前十五日内书面通知债权人，无法通知的，应当予以公告。债权人应当在接到通知之日起三十日内，未接到通知的应当在公告之日起六十日内，向投资人申报其债权。").literalModel
    "投资人自行清算时，债权人接到通知起三十日内或未接到通知自公告起六十日内申报债权；其他清算路径与送达未核实保留分流。"
    "限第27条第2款申报日数窗口核验，不推定实体债权消灭。"
    filing
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 27 "1" "个人独资企业解散，由投资人自行清算或者由债权人申请人民法院指定清算人进行清算。")
        "第27条第1款区分投资人自行清算与法院指定清算人。",
      .companion ((fun p q => LawSource.SourceText.mk ⟨.pending "spc_fashi_2012_16" "最高人民法院关于个人独资企业清算是否可以参照适用企业破产法规定的破产清算程序的批复", "2012-12-18", ArticleId.body, p⟩ q) "1" "在个人独资企业不能清偿到期债务，并且资产不足以清偿全部债务或者明显缺乏清偿能力的情况下，可以参照适用企业破产法规定的破产清算程序进行清算。")
        "法释〔2012〕16号批复允许满足条件时参照破产清算程序。"
    ])

@[legal_model] def mayReferRule : LegalModel (Bool → Bool → Bool → Bool) :=
  ((fun p q => LawSource.SourceText.mk ⟨.pending "spc_fashi_2012_16" "最高人民法院关于个人独资企业清算是否可以参照适用企业破产法规定的破产清算程序的批复", "2012-12-18", ArticleId.body, p⟩ q) "1"
    "在个人独资企业不能清偿到期债务，并且资产不足以清偿全部债务或者明显缺乏清偿能力的情况下，可以参照适用企业破产法规定的破产清算程序进行清算。").literalModel
    "不能清偿到期债务且资产不足以清偿全部债务或明显缺乏清偿能力时，可以参照适用破产清算程序。"
    "限法释〔2012〕16号批复第一段参照入口条件，不替代法院裁量。"
    mayRefer

@[legal_model] def allocateRule : LegalModel (Route → Debts → Nat → Option Plan) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 29 "1"
    "个人独资企业解散的，财产应当按照下列顺序清偿：").literalModel
    "非破产参照路径下按职工工资社保、税款、其他债务三顺位清偿，剩余缺口对应第31条投资人补充清偿基础。"
    "限第29条普通三顺位与第31条不足清偿缺口计算，不涵盖破产程序分配。"
    allocate
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 29 "1.1" "（一）所欠职工工资和社会保险费用；") "第一顺位。",
      .related (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 29 "1.2" "（二）所欠税款；") "第二顺位。",
      .related (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 29 "1.3" "（三）其他债务。") "第三顺位。",
      .related (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 31 "1" "个人独资企业财产不足以清偿债务的，投资人应当以其个人的其他财产予以清偿。") "不足清偿缺口由投资人个人其他财产清偿。"
    ])

@[legal_model] def afterClosureRule : LegalModel (Route → Bool → Nat → Nat → Option Nat) :=
  ((fun p q => LawSource.SourceText.mk ⟨.pending "spc_fashi_2012_16" "最高人民法院关于个人独资企业清算是否可以参照适用企业破产法规定的破产清算程序的批复", "2012-12-18", ArticleId.body, p⟩ q) "2"
    "根据《中华人民共和国个人独资企业法》第三十一条的规定，人民法院参照适用破产清算程序裁定终结个人独资企业的清算程序后，个人独资企业的债权人仍然可以就其未获清偿的部分向投资人主张权利。").literalModel
    "人民法院参照适用破产清算程序裁定终结后，债权人仍可就未获清偿部分向投资人主张权利。"
    "限法释〔2012〕16号批复第二段，超收或法院裁定终结未经确认均不推算。"
    afterClosure
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 31 "1" "个人独资企业财产不足以清偿债务的，投资人应当以其个人的其他财产予以清偿。")
        "批复第二段明示援引个人独资企业法第三十一条。"
    ])

/-- 第27条第1款：投资人自行清算与债权人申请法院指定清算人。 -/
@[legal_model] def art27p1SelfScope : LegalModel (List Route) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 27 "1" "个人独资企业解散，由投资人自行清算").literalModel
    "个人独资企业解散时由投资人自行清算。"
    "对应第27条第1款前段。"
    [.investor]

@[legal_model] def art27p1SelfMapping : EnumerationMapping art27p1SelfScope :=
  art27p1SelfScope.mapSingleExplicit "个人独资企业解散，由投资人自行清算" [.investor]

@[norm_projection] def art27p1SelfProjection : EnumerationProjection art27p1SelfScope :=
  art27p1SelfMapping.statement .procedure "投资人"
    (decode := art27p1SelfMapping.decodeWrapped "个人独资企业解散，由投资人")
    (prerequisites := ["个人独资企业解散"])

@[legal_model] def art27p1AppointedScope : LegalModel (List Route) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 27 "1" "或者由债权人申请人民法院指定清算人进行清算。").literalModel
    "个人独资企业解散时由债权人申请人民法院指定清算人进行清算。"
    "对应第27条第1款后段。"
    [.appointed]

@[legal_model] def art27p1AppointedMapping : EnumerationMapping art27p1AppointedScope :=
  art27p1AppointedScope.mapSingleExplicit "或者由债权人申请人民法院指定清算人进行清算" [.appointed]

@[norm_projection] def art27p1AppointedProjection : EnumerationProjection art27p1AppointedScope :=
  art27p1AppointedMapping.statement .procedure "债权人"
    (decode := art27p1AppointedMapping.decodeWrapped "或者由债权人")
    (prerequisites := ["个人独资企业解散"])

@[legal_model] def replyBankruptcyRouteScope : LegalModel (List Route) :=
  ((fun p q => LawSource.SourceText.mk ⟨.pending "spc_fashi_2012_16" "最高人民法院关于个人独资企业清算是否可以参照适用企业破产法规定的破产清算程序的批复", "2012-12-18", ArticleId.body, p⟩ q) "1"
    "在个人独资企业不能清偿到期债务，并且资产不足以清偿全部债务或者明显缺乏清偿能力的情况下，可以参照适用企业破产法规定的破产清算程序进行清算。").literalModel
    "满足破产原因时可参照破产清算程序。"
    "对应 Route.bankruptcy 构造子法源映射。"
    [.bankruptcy]

@[legal_model] def replyBankruptcyRouteMapping : EnumerationMapping replyBankruptcyRouteScope :=
  replyBankruptcyRouteScope.mapSingleExplicit "参照适用企业破产法规定的破产清算程序进行清算" [.bankruptcy]

/-- 第27条第2款前句：投资人清算前十五日内通知或公告义务。 -/
@[legal_model, legal_non_action] inductive Art27NoticeDuty where
  | notifyOrAnnounceBeforeLiquidation
  deriving DecidableEq, Repr

@[legal_model] def art27p2NoticeScope : LegalModel (List Art27NoticeDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 27 "2"
    "投资人自行清算的，应当在清算前十五日内书面通知债权人，无法通知的，应当予以公告。").literalModel
    "投资人自行清算的，应当在清算前十五日内书面通知债权人，无法通知的应当予以公告。"
    "对应第27条第2款前句。"
    [.notifyOrAnnounceBeforeLiquidation]

@[legal_model] def art27p2NoticeMapping : EnumerationMapping art27p2NoticeScope :=
  art27p2NoticeScope.mapSingle "投资人自行清算的，应当在清算前十五日内书面通知债权人，无法通知的，应当予以公告"

@[norm_projection] def art27p2NoticeProjection : EnumerationProjection art27p2NoticeScope :=
  art27p2NoticeMapping.statement .duty "投资人"
    (decode := art27p2NoticeMapping.decodeWrapped "投资人自行清算的，应当")
    (prerequisites := ["投资人自行清算"])
    (exceptions := ["无法通知的，应当予以公告"])
    (proceduralTiming := some "清算前十五日内")

/-- 第27条第2款后句：债权人申报债权期限与送达类型映射。 -/
@[legal_model] def art27p2ServiceScope : LegalModel (List Service) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 27 "2"
    "债权人应当在接到通知之日起三十日内，未接到通知的应当在公告之日起六十日内，向投资人申报其债权。").literalModel
    "按接到通知与未接到通知公告两类起算依据及未核实留白刻画债权申报窗口。"
    "对应第27条第2款后句；Service.unverified 为防御性留白，另以辅助说明界定。"
    [.received, .publicationOnly]

@[legal_model] def art27p2ServiceMapping : EnumerationMapping art27p2ServiceScope :=
  art27p2ServiceScope.mapAtoms
    [("债权人应当在接到通知之日起三十日内", .received),
     ("未接到通知的应当在公告之日起六十日内，向投资人申报其债权", .publicationOnly)]

theorem art27p2ServiceMapping_decode_pinned :
    art27p2ServiceMapping.decode "债权人应当在接到通知之日起三十日内" = some [.received] ∧
    art27p2ServiceMapping.decode "未接到通知的应当在公告之日起六十日内，向投资人申报其债权" = some [.publicationOnly] := by
  simp [art27p2ServiceMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]

example : art27p2ServiceMapping.decode "接到通知" = none := by
  simp [art27p2ServiceMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]

@[norm_projection] def art27p2ServiceProjection : EnumerationProjection art27p2ServiceScope :=
  art27p2ServiceMapping.statement .duty "债权人"
    (decode := fun text => do
      guard (text == "向投资人申报其债权")
      let a ← art27p2ServiceMapping.decode "债权人应当在接到通知之日起三十日内"
      let b ← art27p2ServiceMapping.decode "未接到通知的应当在公告之日起六十日内，向投资人申报其债权"
      return a ++ b)
    (proceduralTiming := some "接到通知之日起三十日内；未接到通知的，公告之日起六十日内")

/-- 第29条：解散财产三顺位清偿（上游 N 截断子项，正文与三项全部映射）。 -/
@[legal_model, legal_non_action] inductive Art29OrderItem where
  | orderLead
  | laborAndSocialSecurity
  | taxesOwed
  | otherDebts
  deriving DecidableEq, Repr

@[legal_model] def art29LeadScope : LegalModel (List Art29OrderItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 29 "1" "个人独资企业解散的，财产应当按照下列顺序清偿：").literalModel
    "个人独资企业解散时财产须按法定顺序清偿。"
    "对应第29条统领句与三项法定顺位。"
    [.orderLead, .laborAndSocialSecurity, .taxesOwed, .otherDebts]
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 29 "1.1" "（一）所欠职工工资和社会保险费用；") "第一顺位。",
      .related (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 29 "1.2" "（二）所欠税款；") "第二顺位。",
      .related (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 29 "1.3" "（三）其他债务。") "第三顺位。"
    ])

@[legal_model] def art29LeadMapping : EnumerationMapping art29LeadScope :=
  art29LeadScope.mapAtoms
    [("个人独资企业解散的，财产应当按照下列顺序清偿", .orderLead),
     ("所欠职工工资和社会保险费用", .laborAndSocialSecurity),
     ("所欠税款", .taxesOwed),
     ("其他债务", .otherDebts)]

theorem art29LeadMapping_decode_pinned :
    art29LeadMapping.decode "个人独资企业解散的，财产应当按照下列顺序清偿" = some [.orderLead] ∧
    art29LeadMapping.decode "所欠职工工资和社会保险费用" = some [.laborAndSocialSecurity] ∧
    art29LeadMapping.decode "所欠税款" = some [.taxesOwed] ∧
    art29LeadMapping.decode "其他债务" = some [.otherDebts] := by
  simp [art29LeadMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art29LeadProjection : EnumerationProjection art29LeadScope :=
  art29LeadMapping.statement .procedure "个人独资企业"
    (decode := fun text => do
      guard (text == "财产按照法定顺序清偿")
      let a ← art29LeadMapping.decode "个人独资企业解散的，财产应当按照下列顺序清偿"
      let b ← art29LeadMapping.decode "所欠职工工资和社会保险费用"
      let c ← art29LeadMapping.decode "所欠税款"
      let d ← art29LeadMapping.decode "其他债务"
      return a ++ b ++ c ++ d)
    (prerequisites := ["个人独资企业解散"])

/-- 第29条全文三项清偿顺位完整法源词项映射（覆盖完整官方条文）。 -/
@[legal_model] def art29FullItemsScope : LegalModel (List Art29OrderItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 29 "1"
    "个人独资企业解散的，财产应当按照下列顺序清偿：\n（一）所欠职工工资和社会保险费用；\n（二）所欠税款；\n（三）其他债务。").literalModel
    "个人独资企业解散的，财产应当按照三项法定顺序清偿。"
    "对应第29条完整官方正文。"
    [.orderLead, .laborAndSocialSecurity, .taxesOwed, .otherDebts]

@[legal_model] def art29FullItemsMapping : EnumerationMapping art29FullItemsScope :=
  art29FullItemsScope.mapAtoms
    [("个人独资企业解散的，财产应当按照下列顺序清偿", .orderLead),
     ("所欠职工工资和社会保险费用", .laborAndSocialSecurity),
     ("所欠税款", .taxesOwed),
     ("其他债务", .otherDebts)]

/-- 第31条：企业财产不足清偿时投资人以个人其他财产清偿义务。 -/
@[legal_model, legal_non_action] inductive Art31ShortfallDuty where
  | payWithOtherPersonalProperty
  deriving DecidableEq, Repr

@[legal_model] def art31Scope : LegalModel (List Art31ShortfallDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 31 "1"
    "个人独资企业财产不足以清偿债务的，投资人应当以其个人的其他财产予以清偿。").literalModel
    "企业财产不足以清偿债务的，投资人应当以其个人的其他财产予以清偿。"
    "对应第31条补充清偿义务。"
    [.payWithOtherPersonalProperty]

@[legal_model] def art31Mapping : EnumerationMapping art31Scope :=
  art31Scope.mapSingle "个人独资企业财产不足以清偿债务的，投资人应当以其个人的其他财产予以清偿"

@[norm_projection] def art31Projection : EnumerationProjection art31Scope :=
  art31Mapping.statement .duty "投资人"
    (decode := art31Mapping.decodeWrapped "个人独资企业财产不足以清偿债务的，投资人应当")
    (prerequisites := ["个人独资企业财产不足以清偿债务"])

end CnLaw.Semantics.SoleProprietorshipLiquidation
