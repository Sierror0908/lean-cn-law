import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 铁路旅客退票与改乘、无票乘车与多收票款
《中华人民共和国铁路法》2015-04-24 第二次修正并施行，第12、14、69条。
https://source.nra.gov.cn/xxgk/gkml/ztjg/gfzd/fl/202111/t20211111_261214.shtml
另查《铁路旅客运输规程》（交通运输部令2022年第37号，2023-01-01 施行）
第27条第1款前两项。一次核验同一旅客的一次境内铁路行程。金额为整数分。
https://xxgk.mot.gov.cn/jigou/fgs/202211/t20221117_3710710.html
-/
namespace CnLaw.Semantics.Economic.Railway.PassengerFares
open CnLaw CnLaw.Organization

@[legal_source] def serviceText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_009", "2015-04-24", 12, "1"⟩
  quotation := "铁路运输企业应当保证旅客按车票载明的日期、车次乘车，并到达目的站。因铁路运输企业的责任造成旅客不能按车票载明的日期、车次乘车的，铁路运输企业应当按照旅客的要求，退还全部票款或者安排改乘到达相同目的站的其他列车。"

/-- 查询第12条第二句的救济义务，以及该义务已按旅客明确选择履行的事实。
some true 表示选择全退，some false 表示选择改乘，none 表示尚无明确选择证据。
金额仅计该票票款，不计其他赔偿。 -/
@[legal_model] def response (cannotRide carrierCause : FactStatus) (refund : Option Bool)
    (fare returned : Nat) (otherTrain sameStation : FactStatus) : FactStatus × FactStatus :=
  let due := cannotRide.and carrierCause
  let performed := match refund with
    | some true => FactStatus.ofBool (decide (returned = fare))
    | some false => otherTrain.and sameStation
    | none => .undetermined
  (due, due.and performed)

@[legal_model] def serviceRule := LegalModel.mk
  { source := serviceText
    methods := [.literal]
    conclusion := "企业责任造成旅客不能按票载日期、车次乘车，企业按旅客要求全额退票款或安排改乘至相同目的站的其他列车。"
    scopeNote := "只查第二句。第二项成立要求该句适用且按选择履行，否定不单独表示违约。"
    assumptions := ["两种选择按本次明确要求择一核对。全退只计退还的原票款本金。"]
    externalFacts := ["不能按票乘车及可归责因果关系、旅客选择、票款与实退本金、是否安排改乘其他列车及目的站是否相同。"] }
  response

theorem full_refund_iff (c a : FactStatus) (p r : Nat) (t s : FactStatus) :
    (response c a (some true) p r t s).2 = .established ↔
      (c = .established ∧ a = .established) ∧ r = p := by
  by_cases h : r = p <;> simp [response, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

theorem rerouting_iff (c a : FactStatus) (p r : Nat) (t s : FactStatus) :
    (response c a (some false) p r t s).2 = .established ↔
      (c = .established ∧ a = .established) ∧ t = .established ∧ s = .established := by
  simp only [response, FactStatus.and_eq_established_iff]

theorem choice_pending (p r : Nat) (t s : FactStatus) :
    response .established .established none p r t s = (.established, .undetermined) := rfl

example :
    let check := response .established .established
    check (some true) 100 99 .established .established = (.established, .negated) ∧
    check (some false) 100 100 .established .negated = (.established, .negated) ∧
    check (some false) 100 0 .established .established = (.established, .established) ∧
    response .established .undetermined (some true) 100 100 .negated .negated =
      (.undetermined, .undetermined) := by decide

@[legal_source] def fareText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_009", "2015-04-24", 14, "1"⟩
  quotation := "旅客乘车应当持有效车票。对无票乘车或者持失效车票乘车的，应当补收票款，并按照规定加收票款；拒不交付的，铁路运输企业可以责令下车。"

/-- 第一项为第14条补收并依规定处理加收的入口，第二项为可责令下车。
拒不交付独立核实，不据暂未付款作肯定推断。 -/
@[legal_model] def fareChecks (ticketless expired refused : FactStatus) : FactStatus × FactStatus :=
  let grounds := ticketless.or expired
  (grounds, grounds.and refused)

@[legal_model] def fareRule := LegalModel.mk
  { source := fareText
    methods := [.literal]
    conclusion := "无票或持失效车票乘车，应补收并按照规定加收。拒不交付的，铁路运输企业可以责令下车。"
    scopeNote := "不由本条入口直接推出加收金额或必然下车。不把遗失凭证直接认作无票，不把越站直接认作车票失效。"
    externalFacts := ["依法核定的无票、持失效车票乘车以及拒不交付依法应付款项。免票等另核。"] }
  fareChecks

theorem order_off_iff (n x r : FactStatus) :
    (fareChecks n x r).2 = .established ↔
      (n = .established ∨ x = .established) ∧ r = .established := by
  cases n <;> cases x <;> cases r <;> decide

theorem expired_ticket (n r : FactStatus) :
    fareChecks n .established r = (.established, r) := by
  cases n <;> cases r <;> decide

theorem no_refusal (n x : FactStatus) : (fareChecks n x .negated).2 = .negated := by
  cases n <;> cases x <;> decide

@[legal_source] def regulationText : LawSource.SourceText where
  provision := ⟨.pending "mot-railway-passenger-2022" "铁路旅客运输规程", "2023-01-01", 27, "1"⟩
  quotation := "未经铁路运输企业同意，有下列情形之一的，铁路运输企业应当补收票款，可以加收50%已乘区间应补票款：\n（一）无票乘车未主动补票的；\n（二）在车票到站不下车，且继续乘车的；\n（三）持低等级席位的车票乘坐高等级席位的;\n（四）持不符合减价条件的优惠、优待车票乘车的。"

/-- 只查规程前两项。stayed 指在车票到站不下车，continued 另查是否继续乘车。 -/
@[legal_model] def firstTwo (ticketless voluntary stayed continued consent : FactStatus) :
    FactStatus :=
  consent.not.and ((ticketless.and voluntary.not).or (stayed.and continued))

@[legal_model] def regulationRule := LegalModel.mk
  { source := regulationText
    methods := [.literal, .systematic]
    supporting := [⟨fareText, .relatedProvision, "补收和按照规定加收的法律背景，适用范围分别核定。"⟩]
    conclusion := "未经铁路运输企业同意，无票未主动补票或在票载到站不下车且继续乘车，规程要求补收并允许加收已乘区间应补票款的50%。"
    scopeNote := "仅回答前两项能否提供依据。其余两项、第26条及其他收费规则另核，不裁断加收是否必须。"
    externalFacts := ["企业同意、无票、主动补票、到站未下车和继续乘车各自的证据。"] }
  firstTwo

theorem regulation_iff (n v s c a : FactStatus) :
    firstTwo n v s c a = .established ↔
      a = .negated ∧ ((n = .established ∧ v = .negated) ∨
                      (s = .established ∧ c = .established)) := by
  have any (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  have no (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [firstTwo, FactStatus.and_eq_established_iff, any, no]

/-- 主动补票而无越站事实。补收入口和规程这两项的加收依据不同。 -/
theorem proactive_payment (c a : FactStatus) :
    (fareChecks .established .negated .negated).1 = .established ∧
    firstTwo .established .established .negated c a = .negated := by
  cases c <;> cases a <;> decide

/-- 仅凭越站事实，不向法律中的两项补收事由反填肯定值。 -/
theorem overrun_comparison (a r : FactStatus) :
    fareChecks .negated .undetermined r = (.undetermined, FactStatus.undetermined.and r) ∧
    firstTwo .negated .negated .established .established a = a.not := by
  cases a <;> cases r <;> decide

example : firstTwo .negated .negated .established .negated .negated = .negated ∧
    firstTwo .negated .negated .established .established .negated = .established ∧
    firstTwo .negated .negated .established .established .undetermined = .undetermined ∧
    fareChecks .undetermined .established .undetermined = (.established, .undetermined) := by
  decide

@[legal_source] def excessText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_009", "2015-04-24", 69, "1"⟩
  quotation := "铁路运输企业违反本法规定，多收运费、票款或者旅客、货物运输杂费的，必须将多收的费用退还付款人，无法退还的上缴国库。将多收的费用据为己有或者侵吞私分的，依照刑法有关规定追究刑事责任。"

/-- 已核实属于违反本法的收费行为。仅分配票款多收额，分别列出退还付款人、上缴国库的金额（分）。
无法退还的事实待核时，若确有多收则保留未定。 -/
@[legal_model] def excess (paid due : Nat) (impossible : FactStatus) : Option (Nat × Nat) :=
  if paid ≤ due then some (0, 0)
  else match impossible with
    | .established => some (0, paid - due)
    | .negated => some (paid - due, 0)
    | .undetermined => none

@[legal_model] def excessRule := LegalModel.mk
  { source := excessText
    methods := [.literal]
    conclusion := "铁路运输企业违反本法多收票款的，应把多收部分退还付款人，无法退还的上缴国库。"
    scopeNote := "仅查票款分支。无正差额表示本次无须分配，不处理低收票款和刑事责任。"
    assumptions := ["收费违反本法已经核实。按同一笔可整体退还或整体无法退还的票款差额计算。"]
    externalFacts := ["实际收取和依法应收票款、能否退还付款人。尚未退还不等于无法退还。"] }
  excess

theorem allocation_pending_iff (p d : Nat) (i : FactStatus) :
    excess p d i = none ↔ d < p ∧ i = .undetermined := by
  by_cases h : p ≤ d
  · simp [excess, h, Nat.not_lt.mpr h]
  · cases i <;> simp [excess, h, Nat.lt_of_not_ge h]

theorem whole_excess (p d : Nat) (h : d < p) :
    excess p d .negated = some (p - d, 0) ∧
    excess p d .established = some (0, p - d) := by
  simp [excess, Nat.not_le.mpr h]

theorem no_double_allocation (p d r t : Nat) (i : FactStatus)
    (h : excess p d i = some (r, t)) :
    r + t = p - d ∧ (r = 0 ∨ t = 0) := by
  unfold excess at h
  split at h
  · simp at h
    omega
  · cases i <;> simp at h <;> omega

example :
    excess 99 100 .undetermined = some (0, 0) ∧
    excess 100 100 .undetermined = some (0, 0) ∧
    excess 101 100 .undetermined = none ∧
    excess 101 100 .negated = some (1, 0) ∧
    excess 101 100 .established = some (0, 1) := by decide

/-! ## 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive PassengerFaresClause where
  | art12p1GuaranteeRide
  | art12p1RefundOrReroute
  | art14p1ValidTicket
  | art14p1CollectFare
  | art14p1OrderOffTrain
  | art69p1RefundOrTreasury
  | art69p1CriminalLiability
  deriving DecidableEq, Repr

@[legal_model] def art12p1S1Model : LegalModel (List PassengerFaresClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 12 "1"
    "铁路运输企业应当保证旅客按车票载明的日期、车次乘车，并到达目的站。").literalModel
    "铁路运输企业应当保证旅客按车票载明的日期、车次乘车，并到达目的站。"
    "仅核对第 12 条第 1 款第 1 句。"
    [.art12p1GuaranteeRide]
@[legal_model] def art12p1S1Map : LegalModel.EnumerationMapping art12p1S1Model :=
  art12p1S1Model.mapSingleExplicit "铁路运输企业应当保证旅客按车票载明的日期、车次乘车，并到达目的站" [.art12p1GuaranteeRide]
@[norm_projection] def art12p1S1Projection : LegalModel.EnumerationProjection art12p1S1Model :=
  art12p1S1Map.statement .duty "铁路运输企业"
    (decode := art12p1S1Map.decodeExact
      "应当保证旅客按车票载明的日期、车次乘车，并到达目的站"
      "铁路运输企业应当保证旅客按车票载明的日期、车次乘车，并到达目的站")

@[legal_model] def art12p1S2Model : LegalModel (List PassengerFaresClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 12 "1"
    "因铁路运输企业的责任造成旅客不能按车票载明的日期、车次乘车的，铁路运输企业应当按照旅客的要求，退还全部票款或者安排改乘到达相同目的站的其他列车。").literalModel
    "因铁路运输企业责任致旅客不能按票乘车的，应按旅客要求全退票款或改乘相同目的站其他列车。"
    "仅核对第 12 条第 1 款第 2 句。"
    [.art12p1RefundOrReroute]
@[legal_model] def art12p1S2Map : LegalModel.EnumerationMapping art12p1S2Model :=
  art12p1S2Model.mapSingleExplicit "因铁路运输企业的责任造成旅客不能按车票载明的日期、车次乘车的，铁路运输企业应当按照旅客的要求，退还全部票款或者安排改乘到达相同目的站的其他列车"
  [.art12p1RefundOrReroute]
@[norm_projection] def art12p1S2Projection : LegalModel.EnumerationProjection art12p1S2Model :=
  art12p1S2Map.statement .duty "铁路运输企业"
    (decode := art12p1S2Map.decodeExact
      "因铁路运输企业的责任造成旅客不能按车票载明的日期、车次乘车的，应当按照旅客的要求，退还全部票款或者安排改乘到达相同目的站的其他列车"
      "因铁路运输企业的责任造成旅客不能按车票载明的日期、车次乘车的，铁路运输企业应当按照旅客的要求，退还全部票款或者安排改乘到达相同目的站的其他列车")
    (prerequisites := ["因铁路运输企业的责任造成旅客不能按车票载明的日期、车次乘车"])

@[legal_model] def art14p1S1Model : LegalModel (List PassengerFaresClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 14 "1"
    "旅客乘车应当持有效车票。").literalModel
    "旅客乘车应当持有效车票。"
    "仅核对第 14 条第 1 款第 1 句。"
    [.art14p1ValidTicket]
@[legal_model] def art14p1S1Map : LegalModel.EnumerationMapping art14p1S1Model :=
  art14p1S1Model.mapSingleExplicit "旅客乘车应当持有效车票" [.art14p1ValidTicket]
@[norm_projection] def art14p1S1Projection : LegalModel.EnumerationProjection art14p1S1Model :=
  art14p1S1Map.statement .duty "旅客"
    (decode := art14p1S1Map.decodeExact
      "持有效车票乘车"
      "旅客乘车应当持有效车票")

/-- 第 14 条第 1 款第 2 句前段原文映射（暂不附 `@[norm_projection]`）：
    上游抽取记录 `CnLawNational/N/Economic/S009.lean` (`i_20`) 误将「补收票款，并按照规定加收票款」的
    主体 `who` 记为「无票乘车或者持失效车票乘车的旅客」，与《铁路法》第 14 条第 1 款及《铁路旅客运输规程》
    第 27 条由铁路运输企业补收、旅客交付的法定收付角色倒置。为避免把错误主体作为已核基准，本段仅保留
    原文字符映射并将该记录隔离为待核，待上游抽取修正后再补接类型化投影。 -/
@[legal_model] def art14p1S2Model : LegalModel (List PassengerFaresClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 14 "1"
    "对无票乘车或者持失效车票乘车的，应当补收票款，并按照规定加收票款；").literalModel
    "对无票或持失效车票乘车的，由铁路运输企业补收票款并按规定加收票款（旅客承担交付义务）。"
    "仅保留第 14 条第 1 款第 2 句前段原文字符映射，因上游抽取记录 i_20 主体倒置（误将补收主体记为旅客而非铁路运输企业）暂不声明类型化投影，待上游修复后补接。"
    [.art14p1CollectFare]
@[legal_model] def art14p1S2Map : LegalModel.EnumerationMapping art14p1S2Model :=
  art14p1S2Model.mapSingleExplicit "对无票乘车或者持失效车票乘车的，应当补收票款，并按照规定加收票款" [.art14p1CollectFare]

@[legal_model] def art14p1S3Model : LegalModel (List PassengerFaresClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 14 "1"
    "拒不交付的，铁路运输企业可以责令下车。").literalModel
    "拒不交付票款的，铁路运输企业可以责令下车。"
    "仅核对第 14 条第 1 款第 2 句后段。"
    [.art14p1OrderOffTrain]
@[legal_model] def art14p1S3Map : LegalModel.EnumerationMapping art14p1S3Model :=
  art14p1S3Model.mapSingleExplicit "拒不交付的，铁路运输企业可以责令下车" [.art14p1OrderOffTrain]
@[norm_projection] def art14p1S3Projection : LegalModel.EnumerationProjection art14p1S3Model :=
  art14p1S3Map.statement .authority "铁路运输企业"
    (decode := art14p1S3Map.decodeExact
      "责令下车"
      "拒不交付的，铁路运输企业可以责令下车")
    (prerequisites := ["拒不交付票款"])

@[legal_model] def art69p1S1Model : LegalModel (List PassengerFaresClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 69 "1"
    "铁路运输企业违反本法规定，多收运费、票款或者旅客、货物运输杂费的，必须将多收的费用退还付款人，无法退还的上缴国库。").literalModel
    "铁路运输企业违反本法多收运费、票款或杂费的，必须退还付款人，无法退还的上缴国库。"
    "仅核对第 69 条第 1 款第 1 句。"
    [.art69p1RefundOrTreasury]
@[legal_model] def art69p1S1Map : LegalModel.EnumerationMapping art69p1S1Model :=
  art69p1S1Model.mapSingleExplicit "铁路运输企业违反本法规定，多收运费、票款或者旅客、货物运输杂费的，必须将多收的费用退还付款人，无法退还的上缴国库"
  [.art69p1RefundOrTreasury]
@[norm_projection] def art69p1S1Projection : LegalModel.EnumerationProjection art69p1S1Model :=
  art69p1S1Map.statement .duty "铁路运输企业"
    (decode := art69p1S1Map.decodeExact
      "必须将多收的费用退还付款人，无法退还的上缴国库"
      "铁路运输企业违反本法规定，多收运费、票款或者旅客、货物运输杂费的，必须将多收的费用退还付款人，无法退还的上缴国库")
    (prerequisites := ["违反本法规定，多收运费、票款或者旅客、货物运输杂费"])
    (exceptions := ["无法退还的"])

@[legal_model] def art69p1S2Model : LegalModel (List PassengerFaresClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 69 "1"
    "将多收的费用据为己有或者侵吞私分的，依照刑法有关规定追究刑事责任。").literalModel
    "将多收费用据为己有或者侵吞私分的，依照刑法有关规定追究刑事责任。"
    "仅核对第 69 条第 1 款第 2 句。"
    [.art69p1CriminalLiability]
@[legal_model] def art69p1S2Map : LegalModel.EnumerationMapping art69p1S2Model :=
  art69p1S2Model.mapSingleExplicit "将多收的费用据为己有或者侵吞私分的，依照刑法有关规定追究刑事责任" [.art69p1CriminalLiability]
@[norm_projection] def art69p1S2Projection : LegalModel.EnumerationProjection art69p1S2Model :=
  art69p1S2Map.statement .penalty "铁路运输企业"
    (decode := art69p1S2Map.decodeExact
      "将多收的费用据为己有或者侵吞私分的，依照刑法有关规定追究刑事责任"
      "将多收的费用据为己有或者侵吞私分的，依照刑法有关规定追究刑事责任")
    (prerequisites := ["将多收的费用据为己有或者侵吞私分"])

end CnLaw.Semantics.Economic.Railway.PassengerFares
