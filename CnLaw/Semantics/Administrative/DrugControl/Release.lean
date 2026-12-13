import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国禁毒法》第四章第47条及第48条第1款
2007年12月29日通过，2008年6月1日施行（全国目录按施行日定位）。
https://www.sz.gov.cn/cn/xxgk/zfxxgj/zcfg/content/post_8979670.html
配套《戒毒条例》用2026年10月29日修订文本，国家行政法规库编号1852。
https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1852

依次核对基本期限、提前解除、延长、解除后社区康复。仅检查列明要件。
年按十二个日历月比较，不换算为固定天数。起算日、实际届满、扣除期间和
评估结论由外部核定。未定事实用 FactStatus 保留，已知不满足的条件优先。
-/
namespace CnLaw.Semantics.DrugControl
open CnLaw CnLaw.Organization

@[legal_source] def ordinarySource : LawSource.SourceText where
  provision := ⟨.registered "cn_04_051", "2008-06-01", ⟨47,0⟩, "1"⟩
  quotation := "强制隔离戒毒的期限为二年。"

/-- 未作提前解除或延长调整的基本期限（月）。 -/
@[legal_model] def ordinaryMonths : Nat := 24

@[legal_model] def ordinaryBinding : LegalModel Nat :=
  ⟨{ source := ordinarySource, methods := [.literal]
     conclusion := "二年为基本期限，另两款分别处理提前解除和延长。"
     scopeNote := "不直接确定个人的解除日。"
     assumptions := ["一年计十二个日历月。"] }, ordinaryMonths⟩

/-! ## 提前解除：分别核对场所提议条件与批准、禁止提前解除的事由。 -/

@[legal_source] def earlySource : LawSource.SourceText where
  provision := ⟨.registered "cn_04_051", "2008-06-01", ⟨47,0⟩, "2"⟩
  quotation := "执行强制隔离戒毒一年后，经诊断评估，对于戒毒情况良好的戒毒人员，强制隔离戒毒场所可以提出提前解除强制隔离戒毒的意见，报强制隔离戒毒的决定机关批准。"

@[legal_source] def recaptureSource : LawSource.SourceText where
  provision := ⟨.pending "moj-1852" "戒毒条例", "2026-10-29", ⟨32,0⟩, "1"⟩
  quotation := "被追回的强制隔离戒毒人员不得提前解除强制隔离戒毒。"

@[legal_source] def relapseSource : LawSource.SourceText where
  provision := ⟨.pending "moj-1852" "戒毒条例", "2026-10-29", ⟨38,0⟩, "2"⟩
  quotation := "被责令接受社区康复的人员拒绝接受社区康复或者严重违反社区康复协议，并再次吸食、注射毒品被决定强制隔离戒毒的，强制隔离戒毒不得提前解除。"

/-- 本次提前解除审查。两个禁止事由只限制解除结果，不改写主法的提议条件。 -/
@[legal_model] structure EarlyReview where
  /-- 截至拟提议时实际计入执行的完整月数，脱逃期间不计。 -/
  served : Nat
  /-- 经诊断评估认定戒毒情况良好。 -/
  assessedGood : FactStatus
  /-- 本次强制隔离戒毒场所已提出对应意见。 -/
  proposed : FactStatus
  /-- 作出本次强制隔离戒毒决定的机关已批准该意见。 -/
  approved : FactStatus
  /-- 本次执行中脱逃后被追回。 -/
  recaptured : FactStatus
  /-- 已被责令接受社区康复。 -/
  ordered : FactStatus
  /-- 拒绝接受该社区康复。 -/
  refused : FactStatus
  /-- 严重违反该社区康复协议。 -/
  seriousBreach : FactStatus
  /-- 因再次吸食、注射毒品被决定本次强制隔离戒毒。 -/
  newDecisionForReuse : FactStatus

/-- 主法允许场所提议的时间与评估条件，限尚在执行中的审查。 -/
@[legal_model] def mayPropose (r : EarlyReview) : FactStatus :=
  if 12 ≤ r.served then r.assessedGood else .negated

/-- 已具备列明的提前解除条件，不推断实际解除。 -/
@[legal_model] def earlyClearance (r : EarlyReview) : FactStatus :=
  let barred := r.recaptured.or
    (FactStatus.all [r.ordered, r.refused.or r.seriousBreach, r.newDecisionForReuse])
  FactStatus.all [mayPropose r, r.proposed, r.approved, barred.not]

@[legal_model] def earlyBinding :=
  LegalModel.mk
    { source := earlySource, methods := [.literal, .systematic]
      conclusion := "执行满一年且评估良好才进入可提议范围。提议与批准分列，任一禁止事由成立均排除提前解除。"
      scopeNote := "仅核对执行中案件的列明要件，不推出必须提议、批准或已经解除。"
      supporting := [⟨recaptureSource, .companionNorm, "本次执行脱逃被追回的禁止效果。"⟩,
        ⟨relapseSource, .companionNorm, "拒绝或严重违约均须结合再次吸食、注射毒品而被决定强制隔离戒毒。"⟩]
      assumptions := ["一年后按已经完整执行十二个月比较。"]
      externalFacts := ["计入执行月数、评估、场所意见、决定机关批准、追回及社区康复相关事实。"] }
    (mayPropose, earlyClearance)

private theorem noBar (a b c d e : FactStatus) :
    (a.or (FactStatus.all [b, c.or d, e])).not = .established ↔
      a = .negated ∧ (b = .negated ∨ (c = .negated ∧ d = .negated) ∨ e = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 对任意审查记录，不能把未证实禁止事由直接当作已排除。 -/
theorem earlyClearance_iff (r : EarlyReview) :
    earlyClearance r = .established ↔
      12 ≤ r.served ∧ r.assessedGood = .established ∧ r.proposed = .established ∧
      r.approved = .established ∧ r.recaptured = .negated ∧
      (r.ordered = .negated ∨ (r.refused = .negated ∧ r.seriousBreach = .negated) ∨
        r.newDecisionForReuse = .negated) := by
  unfold earlyClearance
  dsimp only
  rw [FactStatus.all, FactStatus.and_eq_established_iff, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.all, FactStatus.and_eq_established_iff, noBar]
  unfold mayPropose
  by_cases h : 12 ≤ r.served <;> simp [h, FactStatus.all]

/-- 即使批准记录为肯定，追回仍排除提前解除。 -/
theorem recapture_blocks (r : EarlyReview) :
    earlyClearance { r with recaptured := .established } = .negated := by
  have absorb (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  have last : FactStatus.negated.and .established = .negated := rfl
  simp [earlyClearance, FactStatus.all, FactStatus.or, FactStatus.not, last, absorb]

/-- 合成对照。只改变执行量、批准或法定禁止事由，分别检查未满、缺证、拒绝和严重违反。 -/
theorem earlyExamples :
    let r : EarlyReview := ⟨12, .established, .established, .established, .negated,
      .established, .negated, .negated, .established⟩
    earlyClearance r = .established ∧
    earlyClearance { r with served := 11 } = .negated ∧
    earlyClearance { r with approved := .undetermined } = .undetermined ∧
    earlyClearance { r with proposed := .negated } = .negated ∧
    earlyClearance { r with recaptured := .undetermined } = .undetermined ∧
    earlyClearance { r with refused := .established } = .negated ∧
    earlyClearance { r with seriousBreach := .established } = .negated ∧
    earlyClearance { r with refused := .established, newDecisionForReuse := .negated } =
      .established := by decide

/-! ## 延长：在当期届满前审查，按拟延长后的累计量检查上限。 -/

@[legal_source] def extensionSource : LawSource.SourceText where
  provision := ⟨.registered "cn_04_051", "2008-06-01", ⟨47,0⟩, "3"⟩
  quotation := "强制隔离戒毒期满前，经诊断评估，对于需要延长戒毒期限的戒毒人员，由强制隔离戒毒场所提出延长戒毒期限的意见，报强制隔离戒毒的决定机关批准。强制隔离戒毒的期限最长可以延长一年。"

/-- extra 为拟延长后累计延长期间的月数上取整，有余日即进一，仅用于整年上限比较。
beforeExpiry 指评估与提议在当期届满前，needed 指诊断评估认定需要延长。 -/
@[legal_model] def extension (extra : Nat) (beforeExpiry needed proposed approved : FactStatus) :
    FactStatus :=
  if 0 < extra ∧ extra ≤ 12 then
    FactStatus.all [beforeExpiry, needed, proposed, approved]
  else .negated

@[legal_model] def extensionBinding :=
  LegalModel.mk
    { source := extensionSource, methods := [.literal, .systematic]
      conclusion := "期满前经评估需要延长，由场所提出意见报决定机关批准。最长一年约束累计延长量。"
      scopeNote := "核对拟增加期限的方案，不判断能否分次报批、批准时限或自动续期。"
      supporting := [⟨ordinarySource, .relatedProvision, "延长量另加于基本期限。"⟩]
      assumptions := ["零表示无延长。累计期间以日历月上取整比较，不舍去超过整年的余日。"]
      externalFacts := ["当期届满时点、评估及提议时间、需要延长的结论、场所意见、决定机关批准与累计量。"] }
    extension

/-- 无论材料如何，超过一年或没有延长量都不能作为通过审查的延长方案。 -/
theorem extension_iff (n : Nat) (b d p a : FactStatus) :
    extension n b d p a = .established ↔ 0 < n ∧ n ≤ 12 ∧ b = .established ∧
      d = .established ∧ p = .established ∧ a = .established := by
  simp [extension, apply_ite (· = FactStatus.established), FactStatus.all,
    FactStatus.and_eq_established_iff, and_assoc]

/-- 上限比较所用的基本期加累计延长量至多三年，不含后续社区康复。 -/
theorem extendedCeiling (n : Nat) (b d p a : FactStatus)
    (h : extension n b d p a = .established) : ordinaryMonths + n ≤ 36 := by
  have := (extension_iff n b d p a).mp h
  unfold ordinaryMonths
  omega

/-! ## 第48条第1款：另核解除事实和责令主体。 -/

@[legal_source] def communitySource : LawSource.SourceText where
  provision := ⟨.registered "cn_04_051", "2008-06-01", ⟨48,0⟩, "1"⟩
  quotation := "对于被解除强制隔离戒毒的人员，强制隔离戒毒的决定机关可以责令其接受不超过三年的社区康复。"

/-- released 为实际被解除，competent 为原决定机关，months 为拟责令期间的上取整月数。 -/
@[legal_model] def mayOrder (released competent : FactStatus) (months : Nat) : FactStatus :=
  if 0 < months ∧ months ≤ 36 then released.and competent else .negated

@[legal_model] def communityBinding :=
  LegalModel.mk
    { source := communitySource, methods := [.literal]
      conclusion := "解除后原决定机关有权责令社区康复，三年为独立上限，不因强制隔离戒毒已延长而扣减。"
      scopeNote := "不推定实际责令，不判断第二款的参照实施程序。"
      assumptions := ["零表示没有拟执行期间，不增设整月下限。对正期间按日历月上取整比较。"]
      externalFacts := ["实际解除事实、拟责令机关身份与拟定期间。"] }
    mayOrder

theorem mayOrder_iff (r c : FactStatus) (n : Nat) :
    mayOrder r c n = .established ↔ 0 < n ∧ n ≤ 36 ∧ r = .established ∧ c = .established := by
  simp [mayOrder, apply_ite (· = FactStatus.established), FactStatus.and_eq_established_iff, and_assoc]

/-- 任意有效长度均不能补足解除事实缺证。 -/
theorem release_unknown (n : Nat) (pos : 0 < n) (cap : n ≤ 36) :
    mayOrder .undetermined .established n = .undetermined := by
  simp [mayOrder, pos, cap, FactStatus.and]

/-- 两项上限相互独立。延长获批本身不等于已解除。 -/
theorem durationExamples :
    extension 0 .established .established .established .established = .negated ∧
    extension 12 .established .established .established .established = .established ∧
    extension 13 .established .established .established .established = .negated ∧
    extension 12 .negated .established .established .established = .negated ∧
    extension 12 .established .established .established .undetermined = .undetermined ∧
    mayOrder .negated .established 36 = .negated ∧
    mayOrder .established .negated 36 = .negated ∧
    mayOrder .established .established 0 = .negated ∧
    mayOrder .established .established 1 = .established ∧
    mayOrder .established .established 36 = .established ∧
    mayOrder .established .established 37 = .negated := by decide

end CnLaw.Semantics.DrugControl
