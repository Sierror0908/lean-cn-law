import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Economic.MarketDuties.Supervision

/-!
# 《中华人民共和国中国人民银行法》决定程序、人民币管理与检查权限
2003年修正，2004-02-01施行。第5、18、20、26、30、32至34条选段。
先查决定与公告，再查流通和业务限制，最后区分按行为检查、建议检查和风险检查。
同一次判断只查同一事项。事实未核用未定，否定某条依据不排除其他依据。
-/

namespace CnLaw.Semantics.CentralBank.PolicyAndInspection
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Shared.ActionVocabulary
open CnLaw.Semantics.MarketDuties.CentralBank

/-- 年度供应量、利率、汇率和另经国务院规定的重要事项。 -/
@[legal_model, legal_non_action] inductive Matter where
  | annualSupply | interest | exchange | designated
  deriving DecidableEq

@[legal_model] def priorMatters : LegalModel (List Matter) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 5, "1"⟩,
       "年度货币供应量、利率、汇率和国务院规定的其他重要事项"⟩
     methods := [.literal]
     conclusion := "前三类直接列明。其他事项须查国务院规定，不能自行认定重要即可纳入。"
     scopeNote := "只列须报批的事项类别，不列国务院历次规定。" },
   [.annualSupply, .interest, .exchange, .designated]⟩

@[legal_model] def priorMapping : LegalModel.EnumerationMapping priorMatters :=
  { entries := [("年度货币供应量", [.annualSupply]), ("利率", [.interest]),
                ("汇率", [.exchange]), ("国务院规定的其他重要事项", [.designated])] }

@[legal_model, legal_organization_use] def designatingAuthority :
    OrganizationReferences priorMapping :=
  ⟨fun m => match m with
    | .designated => some (.organization stateCouncilOrgId)
    | _ => none⟩

/-- 对人民银行已作的货币政策决定，分别查报批范围和执行前批准条件是否满足。 -/
@[legal_model] def prior :
    LegalModel ((Matter → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 5, "1"⟩,
       "中国人民银行就年度货币供应量、利率、汇率和国务院规定的其他重要事项作出的决定，报国务院批准后执行。"⟩
     methods := [.literal]
     conclusion := "任一类别命中即须报批。仅在属于本款且执行前已获国务院批准时确认本款执行依据。"
     scopeNote := "只查第一款路径，事后批准不能充作事前批准。"
     externalFacts := ["各类事项的归属、执行前报国务院获准的事实。"] },
   fun covers approved =>
     let required := (priorMatters.expected.map covers).foldr FactStatus.or .negated
     (required, required.and approved)⟩

/-- 剩余事项的即予执行义务与仍须备案的状态。 -/
@[legal_model] def immediate :
    LegalModel ((Matter → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 5, "2"⟩,
       "中国人民银行就前款规定以外的其他有关货币政策事项作出决定后，即予执行，并报国务院备案。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨prior.reading.source, .relatedProvision, "先排除第一款事项。"⟩]
     conclusion := "作出决定即予执行，备案另查，未备案不阻断即予执行义务。"
     scopeNote := "限人民银行已作的货币政策决定，不认定实际执行是否及时。"
     externalFacts := ["各类事项的归属、是否已报国务院备案。"] },
   fun covers filed =>
     let duty := (prior.expected covers .undetermined).1.not
     (duty, duty.and filed.not)⟩

theorem approval_iff (c : Matter → FactStatus) (a : FactStatus) :
    (prior.expected c a).2 = .established ↔
      (c .annualSupply = .established ∨ c .interest = .established ∨
       c .exchange = .established ∨ c .designated = .established) ∧ a = .established := by
  have disj (x y : FactStatus) :
      x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp [prior, priorMatters, FactStatus.and_eq_established_iff, disj]

theorem immediate_iff (c : Matter → FactStatus) (f : FactStatus) :
    (immediate.expected c f).1 = .established ↔ ∀ m, c m = .negated := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [immediate, prior, priorMatters, neg, FactStatus.or_eq_negated_iff]
  constructor
  · rintro ⟨h,i,e,d⟩ m
    cases m <;> assumption
  · exact fun h => ⟨h _, h _, h _, h _⟩

theorem residual_filing (d : FactStatus) :
    immediate.expected (fun m => if m = .designated then d else .negated) .negated =
      (d.not, d.not) := by cases d <;> decide

/-- 分别核对印制和发行是否归于人民银行统一管理下的法定行为。 -/
@[legal_model] def unified : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 18, "1"⟩,
        "人民币由中国人民银行统一印制、发行。"⟩
     methods := [.literal]
     conclusion := "同一批人民币须同时符合人民银行统一印制与统一发行的要求。"
     scopeNote := "查两环节的法定归属，不以实际承印单位的名称判定。"
     externalFacts := ["是否由人民银行统一印制、是否由人民银行统一发行。"] },
   fun printed issued => printed.and issued⟩

theorem unified_iff (p i : FactStatus) :
    unified.expected p i = .established ↔ p = .established ∧ i = .established :=
  FactStatus.and_eq_established_iff p i

/-- 新版人民币的发行时间、面额、图案、式样和规格须分别核对。 -/
@[legal_model, legal_non_action] inductive Detail where
  | issueTime | denomination | pattern | style | specification
  deriving DecidableEq

@[legal_model] def details : LegalModel (List Detail) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 18, "2"⟩,
        "发行时间、面额、图案、式样、规格"⟩
     methods := [.literal]
     conclusion := "图案与式样分列，不能互代。"
     scopeNote := "仅列本款公告内容。" },
   [.issueTime, .denomination, .pattern, .style, .specification]⟩

@[legal_model] def detailMapping : LegalModel.EnumerationMapping details :=
  { entries := [("发行时间", [.issueTime]), ("面额", [.denomination]), ("图案", [.pattern]),
                ("式样", [.style]), ("规格", [.specification])] }

@[legal_model] def disclosure :
    LegalModel (FactStatus → (Detail → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 18, "2"⟩,
        "中国人民银行发行新版人民币，应当将发行时间、面额、图案、式样、规格予以公告。"⟩
     methods := [.literal]
     conclusion := "查人民银行发行新版人民币且公告缺项，已知一项遗漏即可确认缺项。"
     scopeNote := "不推定普通增印构成新版，不评判公告时间。"
     externalFacts := ["是否发行新版、逐项公告情况。"] },
   fun fresh announced => fresh.and (FactStatus.all (details.expected.map announced)).not⟩

theorem missing_detail (fresh : FactStatus) (a : Detail → FactStatus) :
    disclosure.expected fresh a = .established ↔
      fresh = .established ∧ ∃ d, a d = .negated := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  have miss (x y : FactStatus) : x.and y = .negated ↔ x = .negated ∨ y = .negated := by
    cases x <;> cases y <;> decide
  simp [disclosure, details, FactStatus.and_eq_established_iff, neg, FactStatus.all, miss]
  intro _
  constructor
  · rintro (h | h | h | h | h)
    all_goals exact ⟨_, h⟩
  · rintro ⟨d,h⟩
    cases d <;> simp [h]

/-- 第20条对代币票券的印制和发售分别取证。 -/
@[legal_model, legal_action] inductive VoucherAct where
  | print | sell
  deriving DecidableEq

@[legal_model] def acts : LegalModel (List VoucherAct) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 20, "1"⟩, "印制、发售代币票券"⟩
     methods := [.literal]
     conclusion := "印制和发售分别列举，可由不同主体实施。"
     scopeNote := "仅指代币票券。" }, [.print, .sell]⟩

@[legal_model] def actMapping : LegalModel.EnumerationMapping acts :=
  { entries := [("印制", [.print]), ("发售", [.sell])] }

@[legal_model] def voucherActions : LegalModel (VoucherAct → List Action) :=
  ⟨{ acts.reading with
     conclusion := "印制对应制备，发售对应分发。具体印制与销售事实仍按本条核实。"
     scopeNote := "只对齐抽象动作，不把一般准备和分发纳入禁止。" },
   fun | .print => [.prepare] | .sell => [.distribute]⟩

@[legal_model] def substitute :
    LegalModel ((VoucherAct → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 20, "1"⟩,
        "任何单位和个人不得印制、发售代币票券，以代替人民币在市场上流通。"⟩
     methods := [.literal]
     conclusion := "同一单位或个人实施任一行为且具备市场流通替代目的，命中禁止。"
     scopeNote := "不要求已经成功替代，不处理第45条处罚。"
     externalFacts := ["该主体对同一代币票券的行为及其替代目的。"] },
   fun did purpose => purpose.and ((acts.expected.map did).foldr FactStatus.or .negated)⟩

theorem substitution_iff (did : VoucherAct → FactStatus) (p : FactStatus) :
    substitute.expected did p = .established ↔ p = .established ∧
      (did .print = .established ∨ did .sell = .established) := by
  simp only [substitute, acts, List.map, List.foldr, FactStatus.and_eq_established_iff]
  cases did .print <;> cases did .sell <;> simp [FactStatus.or]

/-- 第52条适用资格与开户需要。输出开户依据、账户透支禁令的适用状态。 -/
@[legal_model] def account :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 26, "1"⟩,
        "中国人民银行可以根据需要，为银行业金融机构开立账户，但不得对银行业金融机构的账户透支。"⟩
     methods := [.literal]
     conclusion := "需要只限制开户权限。对适格机构的账户，透支始终受禁。"
     scopeNote := "不判断账户实际存在或是否透支。对象不符时不判断其他业务权限。"
     externalFacts := ["按第52条核定适用资格，包括第二款适用情形。", "开户需要。"] },
   fun covered need =>
     match covered with
     | .established => (need, .established)
     | _ => (.undetermined, .undetermined)⟩

theorem account_limits (c n : FactStatus) :
    ((account.expected c n).1 = .established ↔ c = .established ∧ n = .established) ∧
    ((account.expected c n).2 = .established ↔ c = .established) := by
  cases c <;> cases n <;> decide

/-- 旧模型已区分整月商业贷款、财政透支及地方政府贷款。此处只作衔接回归。 -/
example : assess (.commercialLoan 11 true) = .discretionary ∧
    assess (.commercialLoan 12 true) = .discretionary ∧
    assess (.commercialLoan 13 true) = .barred ∧
    assess .fiscalOverdraft = .barred ∧ assess .localGovernmentOrDepartmentLoan = .barred := by
  decide

/-- 对已核为非银行金融机构的借款人，分别检查国务院决定指定的对象和许可范围。 -/
@[legal_model] def exceptionApplies : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 30, "1"⟩,
        "不得向非银行金融机构以及其他单位和个人提供贷款，但国务院决定中国人民银行可以向特定的非银行金融机构提供贷款的除外。"⟩
     methods := [.literal]
     conclusion := "同一国务院决定须指定该机构，且允许人民银行提供所查贷款。欠缺任一要件不能援引该决定。"
     scopeNote := "逐份决定查本款例外，不判断其他决定、担保或特种贷款资格。"
     externalFacts := ["决定是否指向该非银行金融机构、其许可的贷款范围是否覆盖本笔业务。"] },
   fun designated covered => match designated.and covered with
     | .undetermined => .undetermined
     | status => FactStatus.ofBool (decide
         (assess (.nonbankLoan (decide (status = .established))) = .specificException))⟩

theorem exception_iff (named covered : FactStatus) :
    exceptionApplies.expected named covered = .established ↔
      named = .established ∧ covered = .established := by
  cases named <;> cases covered <;> decide

/-- 特种贷款定义中的决定、贷款人及借款人、特定目的分别取证。 -/
@[legal_model] def special :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 32, "2"⟩,
        "前款所称中国人民银行特种贷款，是指国务院决定的由中国人民银行向金融机构发放的用于特定目的的贷款。"⟩
     methods := [.literal]
     conclusion := "国务院决定、人民银行向金融机构发放及特定用途缺一不可。"
     scopeNote := "仅作本条定义判断，不计算贷款期限。"
     externalFacts := ["本笔贷款是否由国务院决定、是否由人民银行向金融机构发放、是否用于特定目的。"] },
   fun decided issued purpose => (decided.and issued).and purpose⟩

@[legal_model] def inspectLoan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 32, "1.2"⟩,
        "（二）与中国人民银行特种贷款有关的行为；"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_023", "2004-02-01", 32, "1"⟩,
          "中国人民银行有权对金融机构以及其他单位和个人的下列行为进行检查监督："⟩,
          .relatedProvision, "行为人不限于借款人。"⟩,
       ⟨special.reading.source, .relatedProvision, "先按第二款识别特种贷款。"⟩]
     conclusion := "贷款符合定义且所查行为与该笔贷款有关，人民银行具有本项检查依据。"
     scopeNote := "只查第二项，不排除其他检查依据。"
     externalFacts := ["特种贷款三项事实及行为与本笔贷款的关联。"] },
   fun decided issued purpose related => (special.expected decided issued purpose).and related⟩

theorem inspection_iff (d i p r : FactStatus) :
    inspectLoan.expected d i p r = .established ↔
      ((d = .established ∧ i = .established) ∧ p = .established) ∧ r = .established := by
  simp only [inspectLoan, special, FactStatus.and_eq_established_iff]

/-- 即使国务院已许可该笔非银行贷款，缺少特定目的也不能依本项检查。 -/
theorem permission_without_purpose (r : FactStatus) :
    exceptionApplies.expected .established .established = .established ∧
    inspectLoan.expected .established .established .negated r = .negated ∧
    inspectLoan.expected .established .established .established r = r := by
  cases r <;> decide

example : exceptionApplies.expected .established .undetermined = .undetermined ∧
    exceptionApplies.expected .negated .established = .negated := by decide

/-- 第33条第一句只判建议权。需要按法条整体核实，不把两个政策目标自行拆为替代条件。 -/
@[legal_model] def recommend : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 33, "1"⟩,
       "中国人民银行根据执行货币政策和维护金融稳定的需要，可以建议国务院银行业监督管理机构对银行业金融机构进行检查监督。"⟩
     methods := [.literal]
     conclusion := "适格对象且有法定需要时，人民银行可向国务院银行业监督管理机构建议检查。"
     scopeNote := "对象不符或未核时不判断。建议不直接授权人民银行自行检查。"
     externalFacts := ["第52条适用资格、执行货币政策和维护金融稳定的需要。"] },
   fun covered need => if covered = .established then need else .undetermined⟩

theorem recommendation_iff (c n : FactStatus) :
    recommend.expected c n = .established ↔ c = .established ∧ n = .established := by
  cases c <;> cases n <;> decide

/-- 已收到本条建议且已回复。日数取依法计入的期间，不以发出建议或完成检查起算。 -/
@[legal_model] def timelyReply : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 33, "1"⟩,
        "国务院银行业监督管理机构应当自收到建议之日起三十日内予以回复。"⟩
     methods := [.literal]
     conclusion := "由适格收件机关自收到建议起计，三十日内包括第三十日。"
     scopeNote := "只核已作回复，不以检查完成替代回复。主体不符或日数未核均未定。"
     externalFacts := ["收件并回复者是否为当时主管机关、依法核定起算及顺延后计至回复的日数。"] },
   fun competent elapsed => match competent, elapsed with
     | .established, some days => FactStatus.ofBool (decide (days ≤ 30))
     | _, _ => .undetermined⟩

theorem reply_iff (c : FactStatus) (n : Nat) :
    timelyReply.expected c (some n) = .established ↔ c = .established ∧ n ≤ 30 := by
  cases c <;> by_cases h : n ≤ 30 <;> simp [timelyReply, h, FactStatus.ofBool] <;> omega

theorem late_iff (c : FactStatus) (n : Nat) :
    timelyReply.expected c (some n) = .negated ↔ c = .established ∧ 30 < n := by
  cases c <;> by_cases h : n ≤ 30 <;> simp [timelyReply, h, FactStatus.ofBool] <;> omega

theorem reply_edges (c : FactStatus) :
    timelyReply.expected c none = .undetermined ∧
    timelyReply.expected c (some 0) = timelyReply.expected c (some 29) ∧
    timelyReply.expected c (some 29) = timelyReply.expected c (some 30) ∧
    timelyReply.expected c (some 30) = (if c = .established then .established else .undetermined) ∧
    timelyReply.expected c (some 31) = (if c = .established then .negated else .undetermined) := by
  cases c <;> decide

/-- 依次核对第52条资格、支付困难、可能引发金融风险、维稳目的、国务院批准。 -/
@[legal_model] def direct :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2004-02-01", 34, "1"⟩,
        "当银行业金融机构出现支付困难，可能引发金融风险时，为了维护金融稳定，中国人民银行经国务院批准，有权对银行业金融机构进行检查监督。"⟩
     methods := [.literal]
     conclusion := "对适格机构同时核对困难、风险可能性、维稳目的及国务院批准，不要求风险已发生。"
     scopeNote := "仅查本条直接检查权。对象不符或未核时不判断。"
     externalFacts := ["第52条适用资格、支付困难及其风险、检查目的和事前批准。"] },
   fun covered distress risk stability approval =>
     if covered = .established then ((distress.and risk).and stability).and approval
     else .undetermined⟩

theorem direct_iff (c d r s a : FactStatus) :
    direct.expected c d r s a = .established ↔
      c = .established ∧ ((d = .established ∧ r = .established) ∧ s = .established) ∧
        a = .established := by
  cases c <;> simp [direct, FactStatus.and_eq_established_iff]

theorem outside_scope (c n d r s a : FactStatus) (h : c ≠ .established) :
    account.expected c n = (.undetermined, .undetermined) ∧
    recommend.expected c n = .undetermined ∧ direct.expected c d r s a = .undetermined := by
  cases c <;> simp_all [account, recommend, direct]

theorem recommendation_without_approval (d r s : FactStatus) :
    recommend.expected .established .established = .established ∧
    direct.expected .established d r s .negated = .negated := by
  cases d <;> cases r <;> cases s <;> decide

/-- 核对分款、项号与统领句，避免计算保持不变时引文被错挂到相邻条。 -/
example :
    [priorMatters.reading.source, prior.reading.source, immediate.reading.source,
     unified.reading.source, details.reading.source, disclosure.reading.source,
     acts.reading.source, substitute.reading.source, account.reading.source,
     exceptionApplies.reading.source, special.reading.source, inspectLoan.reading.source,
     recommend.reading.source, timelyReply.reading.source, direct.reading.source].map
       (fun src => (src.provision.article, src.provision.paragraph)) =
      [(5, "1"), (5, "1"), (5, "2"), (18, "1"), (18, "2"), (18, "2"),
       (20, "1"), (20, "1"), (26, "1"), (30, "1"), (32, "2"), (32, "1.2"),
       (33, "1"), (33, "1"), (34, "1")] := by decide

example : inspectLoan.reading.supporting.map (fun s =>
    (s.source.provision.article, s.source.provision.paragraph)) =
    [(32, "1"), (32, "2")] := by decide

example : designatingAuthority.referent .designated = some (.organization stateCouncilOrgId) := by
  decide

end CnLaw.Semantics.CentralBank.PolicyAndInspection
