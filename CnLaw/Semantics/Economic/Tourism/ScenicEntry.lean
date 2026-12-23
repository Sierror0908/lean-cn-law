import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.NumericBounds

/-!
# 旅游法 · 景区门票、流量预警与超量接待

cn_05_045，2018-10-26 第二次修正并施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_55b4bbc9a30547a9912e7ed61ffa7e20.html
第43、44条区分听证与提前公告，分开核验合票价格和单项选择；
第45、105条区分预警义务、实际超量、责令改正与严重情形的停业整顿。
-/
namespace CnLaw.Semantics.ScenicEntry
open CnLaw CnLaw.Organization CnLaw.Semantics.ComparisonConditions

inductive Revision where | v2018 deriving DecidableEq
@[legal_auxiliary "全国目录固定正文及本次修正版的施行起点，个案适用另查"]
def edition : Edition.Version :=
  ⟨"cn_05_045", "lexifina/china-law@8cfb75cf/法律/旅游法",
   "5eb66cb2652e1de6322268c16083cf4fcbbc5d1127bda881352c89a0ebbbb1f7", 20181026, none⟩

@[legal_edition_family] def family : Edition.Family Revision :=
  let r : Edition.Reference := ⟨edition.instrument, "2018-10-26"⟩
  ⟨r.instrument, [(.v2018, ⟨r, "中华人民共和国旅游法"⟩)], by decide, by decide,
   by decide, by decide, [(.v2018, ⟨r, edition⟩)]⟩

/-! ## 拟收费听证与门票涨价公告 -/

@[legal_source] def art43p1 : LawSource.SourceText where
  provision := .fromFamily family .v2018 43 "1"
  quotation := "利用公共资源建设的景区的门票以及景区内的游览场所、交通工具等另行收费项目，实行政府定价或者政府指导价，严格控制价格上涨。拟收费或者提高价格的，应当举行听证会，征求旅游者、经营者和有关方面的意见，论证其必要性、可行性。"

/-- 输入限定为景区门票，另行收费项目不在本模型。 -/
@[legal_model] def hearing : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art43p1
     methods := [.literal]
     conclusion := "利用公共资源建设的景区拟就门票收费或涨价，触发听证义务。"
     scopeNote := "仅核验本款听证的触发条件，不判断定价、征求意见及论证是否合规。"
     externalFacts := ["利用公共资源建设、拟收费、拟提高门票价格。"] },
   fun publicBuilt charge increase => publicBuilt.and (charge.or increase)⟩

theorem hearing_iff (p c i : FactStatus) :
    hearing.expected p c i = .established ↔
    p = .established ∧ (c = .established ∨ i = .established) := by
  cases p <;> cases c <;> cases i <;> decide

theorem proposal_pending (c : FactStatus) :
    hearing.expected .undetermined c .established = .undetermined := by
  cases c <;> decide

@[legal_source] def art44p1 : LawSource.SourceText where
  provision := .fromFamily family .v2018 44 "1"
  quotation := "景区应当在醒目位置公示门票价格、另行收费项目的价格及团体收费价格。景区提高门票价格应当提前六个月公布。"

/-- 只核验门票涨价。已认定未公布或公告过晚时第二个参数为否定。
月份按适用日历核定，不换算为固定天数。 -/
@[legal_model] def announcementBreach : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art44p1
     supporting := [⟨art43p1, .relatedProvision, "第43条第1款的公共资源限制仅用于对照。"⟩]
     methods := [.literal, .systematic]
     conclusion := "提高门票价格却未提前六个月公布，违反本款后句。听证不能替代公告。"
     scopeNote := "只核验涨价公告，不推定首次收费等同涨价，也不评价一般价格公示。"
     externalFacts := ["已提高景区门票价格、是否符合提前六个月公布的要求。"] },
   fun raised timely => raised.and timely.not⟩

theorem announcement_iff (raised timely : FactStatus) :
    announcementBreach.expected raised timely = .established ↔
      raised = .established ∧ timely = .negated := by
  cases raised <;> cases timely <;> decide

/-- 同一项拟涨价后已实际提价。即使无本款听证义务，公告仍须核对。 -/
theorem separate_duties (p c timely : FactStatus) :
    hearing.expected p c .established = p ∧
    announcementBreach.expected .established timely = timely.not := by
  cases p <;> cases c <;> cases timely <;> decide

/-! ## 合并售票的两项独立约束 -/

@[legal_source] def art44p2 : LawSource.SourceText where
  provision := .fromFamily family .v2018 44 "2"
  quotation := "将不同景区的门票或者同一景区内不同游览场所的门票合并出售的，合并后的价格不得高于各单项门票的价格之和，且旅游者有权选择购买其中的单项票。"

/-- 一份已核齐的同口径报价，单位分。前两项确保至少两张单项票。
其余票价可含零，整体报价资料不全时使用外层 none。 -/
@[legal_model] structure Quote where
  first : Nat
  second : Nat
  rest : List Nat
  combined : Nat

@[legal_model] structure BundleCheck where
  overPrice : FactStatus
  choiceDenied : FactStatus
  deriving DecidableEq

@[legal_model] def bundle : LegalModel (FactStatus → Option Quote → FactStatus → BundleCheck) :=
  ⟨{ source := art44p2
     methods := [.literal]
     conclusion := "合票不得超过各单项价格之和，且须保留单买选择。无溢价不排除选择权受侵害。"
     scopeNote := "对同一份合票报价分别核验两种违反，不决定罚款。"
     externalFacts := ["是否合并出售不同景区门票或同一景区内不同游览场所门票、可比报价、能否选择单买。"] },
   fun covered prices freeChoice =>
     let excess := match prices with
       | none => FactStatus.undetermined
       | some q => FactStatus.ofBool (decide (q.first + q.second + q.rest.sum < q.combined))
     ⟨covered.and excess, covered.and freeChoice.not⟩⟩

theorem excess_iff (c f : FactStatus) (q : Quote) :
    (bundle.expected c (some q) f).overPrice = .established ↔
      c = .established ∧ q.first + q.second + q.rest.sum < q.combined := by
  by_cases h : q.first + q.second + q.rest.sum < q.combined <;>
    simp [bundle, FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem choice_iff (c f : FactStatus) (q : Option Quote) :
    (bundle.expected c q f).choiceDenied = .established ↔
      c = .established ∧ f = .negated := by
  cases f <;> cases c <;> simp [bundle, FactStatus.and, FactStatus.not]

theorem exact_and_next_fen (x y : Nat) (xs : List Nat) :
    let total := x + y + xs.sum
    bundle.expected .established (some ⟨x, y, xs, total⟩) .negated = ⟨.negated, .established⟩ ∧
    bundle.expected .established (some ⟨x, y, xs, total + 1⟩) .established =
      ⟨.established, .negated⟩ := by
  simp [bundle, FactStatus.ofBool, FactStatus.not, FactStatus.and]

theorem missing_prices (f : FactStatus) :
    bundle.expected .established none f = ⟨.undetermined, f.not⟩ ∧
    bundle.expected .negated none f = ⟨.negated, .negated⟩ := by
  cases f <;> decide

/-! ## 实际接待与预警分开核定 -/

@[legal_source] def art45p1 : LawSource.SourceText where
  provision := .fromFamily family .v2018 45 "1"
  quotation := "景区接待旅游者不得超过景区主管部门核定的最大承载量。景区应当公布景区主管部门核定的最大承载量，制定和实施旅游者流量控制方案，并可以采取门票预约等方式，对景区接待旅游者的数量进行控制。"

@[legal_model] def excess : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := art45p1
     methods := [.literal]
     conclusion := "按相同统计口径核对，实际接待人数严格大于核定量才构成本项超量。"
     scopeNote := "仅核验第一句，不将预约当作强制的唯一控流方式。"
     externalFacts := ["景区主管部门核定的最大承载量、同一景区同一统计口径内实际接待人数。"] },
   fun cap actual => match cap, actual with
     | some m, some n =>
       let bound : Bound := ⟨.gt, m, .count, ⟨"景区接待人数", "与核定最大承载量同口径"⟩⟩
       FactStatus.ofBool (bound.holds n)
     | _, _ => .undetermined⟩

@[legal_source] def art45p2 : LawSource.SourceText where
  provision := .fromFamily family .v2018 45 "2"
  quotation := "旅游者数量可能达到最大承载量时，景区应当提前公告并同时向当地人民政府报告，景区和当地人民政府应当及时采取疏导、分流等措施。"

@[legal_model] structure Warning where
  missingNotice : FactStatus
  missingReport : FactStatus
  deriving DecidableEq

@[legal_model] def warning : LegalModel (FactStatus → FactStatus → FactStatus → Warning) :=
  ⟨{ source := art45p2
     methods := [.literal]
     conclusion := "可能达到最大承载量时须提前公告并同时向当地人民政府报告，两项缺失分别判断。"
     scopeNote := "只核验前段，未判断景区和当地人民政府的及时疏导、分流等措施。"
     externalFacts := ["是否可能达到核定量、是否已提前公告、是否符合同时报告的要求。"] },
   fun risk announced reported => ⟨risk.and announced.not, risk.and reported.not⟩⟩

theorem excess_criterion (m n : Nat) :
    excess.expected (some m) (some n) = .established ↔ m < n := by
  by_cases h : m < n <;> simp [excess, Bound.holds, FactStatus.ofBool, h]

theorem missing_counts (m n : Option Nat) :
    excess.expected m n = .undetermined ↔ m = none ∨ n = none := by
  cases m <;> cases n <;> simp [excess, Bound.holds, FactStatus.ofBool]
  split <;> decide

theorem warning_iff (r a b : FactStatus) :
    let w := warning.expected r a b
    (w.missingNotice = .established ↔ r = .established ∧ a = .negated) ∧
    (w.missingReport = .established ↔ r = .established ∧ b = .negated) := by
  cases r <;> cases a <;> cases b <;> decide

/-- 达到上限但未超过，仍可能违反报告义务。 -/
theorem at_capacity (m : Nat) (report : FactStatus) :
    excess.expected (some m) (some m) = .negated ∧
      warning.expected .established .established report = ⟨.negated, report.not⟩ := by
  cases report <;> simp [excess, Bound.holds, FactStatus.ofBool, warning, FactStatus.and, FactStatus.not]

/-! ## 只取第105条第2款末一项“超过最大承载量接待旅游者” -/

@[legal_source] def art105p2 : LawSource.SourceText where
  provision := .fromFamily family .v2018 105 "2"
  quotation := "景区在旅游者数量可能达到最大承载量时，未依照本法规定公告或者未向当地人民政府报告，未及时采取疏导、分流等措施，或者超过最大承载量接待旅游者的，由景区主管部门责令改正，情节严重的，责令停业整顿一个月至六个月。"

@[legal_model] structure Orders where
  correct : FactStatus
  suspend : FactStatus
  deriving DecidableEq

@[legal_model] def overCapacityOrders :
    LegalModel (Option Nat → Option Nat → FactStatus → Orders) :=
  ⟨{ source := art105p2
     supporting := [⟨art45p1, .relatedProvision, "最大承载量由景区主管部门核定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "实际超量是独立事由，景区主管部门责令改正。情节严重还触发责令停业整顿。"
     scopeNote := "仅核验超量路径，不对公告、报告、疏导等违规之间如何组合得出处罚结论，不裁量期限。"
     externalFacts := ["核定人数、实际接待人数、是否情节严重。"] },
   fun cap actual serious =>
     let over := excess.expected cap actual
     ⟨over, over.and serious⟩⟩

theorem order_iff (m n : Nat) (s : FactStatus) :
    let orders := overCapacityOrders.expected (some m) (some n) s
    (orders.correct = .established ↔ m < n) ∧
    (orders.suspend = .established ↔ m < n ∧ s = .established) := by
  simp only [overCapacityOrders, FactStatus.and_eq_established_iff, excess_criterion, iff_self, and_self]

theorem one_over (m : Nat) (s : FactStatus) :
    overCapacityOrders.expected (some m) (some (m + 1)) s = ⟨.established, s⟩ := by
  cases s <;> simp [overCapacityOrders, excess, Bound.holds, FactStatus.ofBool, FactStatus.and]

/-- 缺核定量不能据此认定超量。情节严重已排除时，本项停业整顿可独立排除。 -/
theorem missing_cap (n : Option Nat) :
    overCapacityOrders.expected none n .negated = ⟨.undetermined, .negated⟩ := by
  rfl

open FactStatus in
example :
    bundle.expected established (some ⟨2000, 3000, [1000], 6000⟩) negated =
      ⟨negated, established⟩ ∧
    bundle.expected established (some ⟨2000, 3000, [1000], 6001⟩) established =
      ⟨established, negated⟩ ∧
    warning.expected established established negated = ⟨negated, established⟩ ∧
    overCapacityOrders.expected (some 100) (some 100) established = ⟨negated, negated⟩ ∧
    overCapacityOrders.expected (some 100) (some 101) undetermined =
      ⟨established, undetermined⟩ := by decide

/-! ## NormVerify 逐条逐款结构化对照投影（第 43、44、45、105 条） -/

/-- 第 43 条第 2 款：公共资源建设景区不得变相涨价；另行收费项目收回投资成本后应当降价或取消收费。 -/
@[legal_model] def disguisedPriceIncreaseControl :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (family.source .v2018 43 "2"
      "利用公共资源建设的景区，不得通过增加另行收费项目等方式变相涨价；另行收费项目已收回投资成本的，应当相应降低价格或者取消收费。")
    "公共资源景区不得通过增加另行收费项目变相涨价；收回投资成本后应当降价或取消收费。"
    "限第 43 条第 2 款，不自行界定投资成本回收口径。"
    (fun publicBuilt disguisedIncrease costRecovered =>
      (publicBuilt.and disguisedIncrease, publicBuilt.and costRecovered))
    (externalFacts := ["是否利用公共资源建设、是否通过增加另行收费项目变相涨价、是否已收回投资成本。"])

/-- 第 43 条第 3 款：公益性城市公园、博物馆、纪念馆等除两类保护收藏单位外应当逐步免费开放。 -/
@[legal_model] def publicVenueFreeOpening : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (family.source .v2018 43 "3"
      "公益性的城市公园、博物馆、纪念馆等，除重点文物保护单位和珍贵文物收藏单位外，应当逐步免费开放。")
    "公益性城市公园、博物馆、纪念馆等在排除重点文物保护与珍贵文物收藏单位后应当逐步免费开放。"
    "限第 43 条第 3 款逐步免费开放义务，不设定具体开放时间表。"
    (fun publicWelfareVenue heritageExempt => publicWelfareVenue.and heritageExempt.not)
    (externalFacts := ["是否属于公益性城市公园、博物馆、纪念馆等、是否属于重点文物保护单位或珍贵文物收藏单位。"])

/-- 第 44 条第 3 款：核心游览项目因故暂停开放或停止服务的，应当公示并相应减少收费。 -/
@[legal_model] def coreAttractionSuspension : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (family.source .v2018 44 "3"
      "景区内的核心游览项目因故暂停向旅游者开放或者停止提供服务的，应当公示并相应减少收费。")
    "景区核心游览项目因故暂停开放或停服时须同时履行公示和相应减费义务。"
    "限第 44 条第 3 款，不自行决定具体减费比例。"
    (fun suspended disclosed feeReduced =>
      match suspended with
      | .established => disclosed.and feeReduced
      | .negated => .negated
      | .undetermined => .undetermined)
    (externalFacts := ["核心游览项目是否因故暂停开放或停止服务、是否公示、是否相应减少收费。"])

/-- 第 105 条第 1 款：景区不符合开放条件接待旅游者的，由景区主管部门责令停业整顿并处二万元以上二十万元以下罚款。 -/
@[legal_model] def unqualifiedOpeningPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (family.source .v2018 105 "1"
      "景区不符合本法规定的开放条件而接待旅游者的，由景区主管部门责令停业整顿直至符合开放条件，并处二万元以上二十万元以下罚款。")
    "景区不符合法定开放条件而接待旅游者时，触发责令停业整顿与二万元至二十万元罚款。"
    "限第 105 条第 1 款处罚触发条件，不裁量具体罚款数额。"
    (fun meetsConditions admitsTourists => meetsConditions.not.and admitsTourists)
    (externalFacts := ["景区是否符合本法开放条件、是否接待旅游者。"])

/-- 《旅游法》景区门票与承载量专题逐款对照条款标记。 -/
@[legal_model, legal_non_action] inductive ScenicEntryNormClause where
  | art43p1PricingHearing
  | art43p2NoDisguisedHike
  | art43p2CostRecovered
  | art43p3FreeOpening
  | art44p1DisplayPrices
  | art44p1SixMonthNotice
  | art44p2BundlePrefix
  | art44p2NoOverprice
  | art44p2Conjunction
  | art44p2SingleTicketRight
  | art44p3SuspensionDuty
  | art45p1CapacityCap
  | art45p1PublishAndPlan
  | art45p1Reservation
  | art45p2WarnReport
  | art45p2DivertCrowd
  | art105p1UnqualifiedOpen
  | art105p2OverCapacity
  deriving DecidableEq

@[legal_model] def art43p1Clause : LegalModel (List ScenicEntryNormClause) :=
  hearing.withExpected [.art43p1PricingHearing]
    (conclusion := "第 43 条第 1 款：公共资源景区实行政府定价或指导价，拟收费或提价应当举行听证会。")
    (scopeNote := "对照第 43 条第 1 款全文，实体判断见 hearing。")

@[legal_model] def art43p1Mapping : LegalModel.EnumerationMapping art43p1Clause :=
  art43p1Clause.mapSingleExplicit
    "利用公共资源建设的景区的门票以及景区内的游览场所、交通工具等另行收费项目，实行政府定价或者政府指导价，严格控制价格上涨。拟收费或者提高价格的，应当举行听证会，征求旅游者、经营者和有关方面的意见，论证其必要性、可行性"
    [.art43p1PricingHearing]

@[norm_projection] def art43p1Projection : LegalModel.EnumerationProjection art43p1Clause :=
  art43p1Mapping.statement .duty "利用公共资源建设的景区"
    (decode := art43p1Mapping.decodeExact
      "实行政府定价或者政府指导价，严格控制价格上涨；拟收费或者提高价格的，应当举行听证会，征求旅游者、经营者和有关方面的意见，论证其必要性、可行性"
      "利用公共资源建设的景区的门票以及景区内的游览场所、交通工具等另行收费项目，实行政府定价或者政府指导价，严格控制价格上涨。拟收费或者提高价格的，应当举行听证会，征求旅游者、经营者和有关方面的意见，论证其必要性、可行性")
    (prerequisites := [
      "利用公共资源建设的景区的门票以及景区内的游览场所、交通工具等另行收费项目",
      "拟收费或者提高价格"
    ])

@[legal_model] def art43p2BanClause : LegalModel (List ScenicEntryNormClause) :=
  LegalModel.literal
    (family.source .v2018 43 "2" "利用公共资源建设的景区，不得通过增加另行收费项目等方式变相涨价")
    "第 43 条第 2 款前分句：公共资源景区不得变相涨价。"
    "对照第 43 条第 2 款前分句，实体判断见 disguisedPriceIncreaseControl。"
    [.art43p2NoDisguisedHike]

@[legal_model] def art43p2BanMapping : LegalModel.EnumerationMapping art43p2BanClause :=
  art43p2BanClause.mapSingleExplicit "利用公共资源建设的景区，不得通过增加另行收费项目等方式变相涨价" [.art43p2NoDisguisedHike]

@[norm_projection] def art43p2BanProjection : LegalModel.EnumerationProjection art43p2BanClause :=
  art43p2BanMapping.statement .prohibition "利用公共资源建设的景区"
    (decode := art43p2BanMapping.decodeWrapped "利用公共资源建设的景区，不得")

@[legal_model] def art43p2CostClause : LegalModel (List ScenicEntryNormClause) :=
  LegalModel.literal
    (family.source .v2018 43 "2" "另行收费项目已收回投资成本的，应当相应降低价格或者取消收费。")
    "第 43 条第 2 款后分句：已收回投资成本的应当相应降低价格或取消收费。"
    "对照第 43 条第 2 款后分句，实体判断见 disguisedPriceIncreaseControl。"
    [.art43p2CostRecovered]

@[legal_model] def art43p2CostMapping : LegalModel.EnumerationMapping art43p2CostClause :=
  art43p2CostClause.mapSingleExplicit "另行收费项目已收回投资成本的，应当相应降低价格或者取消收费" [.art43p2CostRecovered]

@[norm_projection] def art43p2CostProjection : LegalModel.EnumerationProjection art43p2CostClause :=
  art43p2CostMapping.statement .duty "利用公共资源建设的景区"
    (decode := art43p2CostMapping.decodeWrapped "另行收费项目已收回投资成本的，应当")
    (prerequisites := ["另行收费项目已收回投资成本"])

@[legal_model] def art43p3Clause : LegalModel (List ScenicEntryNormClause) :=
  publicVenueFreeOpening.withExpected [.art43p3FreeOpening]
    (conclusion := "第 43 条第 3 款：公益性城市公园、博物馆、纪念馆等除法定例外外逐步免费开放。")
    (scopeNote := "对照第 43 条第 3 款全文，实体判断见 publicVenueFreeOpening。")

@[legal_model] def art43p3Mapping : LegalModel.EnumerationMapping art43p3Clause :=
  art43p3Clause.mapSingleExplicit "公益性的城市公园、博物馆、纪念馆等，除重点文物保护单位和珍贵文物收藏单位外，应当逐步免费开放" [.art43p3FreeOpening]

@[norm_projection] def art43p3Projection : LegalModel.EnumerationProjection art43p3Clause :=
  art43p3Mapping.statement .duty "公益性的城市公园、博物馆、纪念馆等"
    (decode := art43p3Mapping.decodeWrapped
      "公益性的城市公园、博物馆、纪念馆等，除重点文物保护单位和珍贵文物收藏单位外，应当")
    (exceptions := ["重点文物保护单位和珍贵文物收藏单位除外"])

@[legal_model] def art44p1DisplayClause : LegalModel (List ScenicEntryNormClause) :=
  LegalModel.literal
    (family.source .v2018 44 "1" "景区应当在醒目位置公示门票价格、另行收费项目的价格及团体收费价格。")
    "第 44 条第 1 款首句：景区应当在醒目位置公示各类收费价格。"
    "对照第 44 条第 1 款首句。"
    [.art44p1DisplayPrices]

@[legal_model] def art44p1DisplayMapping : LegalModel.EnumerationMapping art44p1DisplayClause :=
  art44p1DisplayClause.mapSingleExplicit "景区应当在醒目位置公示门票价格、另行收费项目的价格及团体收费价格" [.art44p1DisplayPrices]

@[norm_projection] def art44p1DisplayProjection : LegalModel.EnumerationProjection art44p1DisplayClause :=
  art44p1DisplayMapping.statement .duty "景区"
    (decode := art44p1DisplayMapping.decodeWrapped "景区应当")

@[legal_model] def art44p1NoticeClause : LegalModel (List ScenicEntryNormClause) :=
  LegalModel.literal
    (family.source .v2018 44 "1" "景区提高门票价格应当提前六个月公布。")
    "第 44 条第 1 款次句：景区提高门票价格应当提前六个月公布。"
    "对照第 44 条第 1 款次句，实体判断见 announcementBreach。"
    [.art44p1SixMonthNotice]

@[legal_model] def art44p1NoticeMapping : LegalModel.EnumerationMapping art44p1NoticeClause :=
  art44p1NoticeClause.mapSingleExplicit "景区提高门票价格应当提前六个月公布" [.art44p1SixMonthNotice]

@[norm_projection] def art44p1NoticeProjection : LegalModel.EnumerationProjection art44p1NoticeClause :=
  art44p1NoticeMapping.statement .duty "景区"
    (decode := art44p1NoticeMapping.decodeExact "提前六个月公布提高门票价格" "景区提高门票价格应当提前六个月公布")
    (prerequisites := ["提高门票价格"])
    (proceduralTiming := some "提前六个月")

@[legal_model] def art44p2PrefixClause : LegalModel (List ScenicEntryNormClause) :=
  LegalModel.literal
    (family.source .v2018 44 "2" "将不同景区的门票或者同一景区内不同游览场所的门票合并出售的，")
    "第 44 条第 2 款前提分句：合并出售不同景区或同景区不同游览场所门票。"
    "映射第 44 条第 2 款前缀（实体判断见 bundle）；上游 N 抽取未在 quote 中保留本前提，诚实保留待补。"
    [.art44p2BundlePrefix]

@[legal_model] def art44p2PrefixMapping : LegalModel.EnumerationMapping art44p2PrefixClause :=
  art44p2PrefixClause.mapSingleExplicit "将不同景区的门票或者同一景区内不同游览场所的门票合并出售的" [.art44p2BundlePrefix]

@[legal_model] def art44p2OverpriceClause : LegalModel (List ScenicEntryNormClause) :=
  LegalModel.literal
    (family.source .v2018 44 "2" "合并后的价格不得高于各单项门票的价格之和")
    "第 44 条第 2 款前规制：合并后价格不得高于各单项门票价格之和。"
    "对照第 44 条第 2 款首条记录，实体判断见 bundle。"
    [.art44p2NoOverprice]

@[legal_model] def art44p2OverpriceMapping : LegalModel.EnumerationMapping art44p2OverpriceClause :=
  art44p2OverpriceClause.mapSingleExplicit "合并后的价格不得高于各单项门票的价格之和" [.art44p2NoOverprice]

@[norm_projection] def art44p2OverpriceProjection : LegalModel.EnumerationProjection art44p2OverpriceClause :=
  art44p2OverpriceMapping.statement .prohibition "景区"
    (decode := art44p2OverpriceMapping.decodeExact
      "合并后的价格高于各单项门票的价格之和"
      "合并后的价格不得高于各单项门票的价格之和")
    (prerequisites := ["将不同景区的门票或者同一景区内不同游览场所的门票合并出售"])

@[legal_model] def art44p2ConjClause : LegalModel (List ScenicEntryNormClause) :=
  LegalModel.literal
    (family.source .v2018 44 "2" "，且")
    "第 44 条第 2 款并列连接词：两项要求同时适用。"
    "映射第 44 条第 2 款并列连接词（实体判断见 bundle）；上游 N 抽取未在 quote 中保留本词，诚实保留待补。"
    [.art44p2Conjunction]

@[legal_model] def art44p2ConjMapping : LegalModel.EnumerationMapping art44p2ConjClause :=
  art44p2ConjClause.mapSingleExplicit "且" [.art44p2Conjunction]

@[legal_model] def art44p2ChoiceClause : LegalModel (List ScenicEntryNormClause) :=
  LegalModel.literal
    (family.source .v2018 44 "2" "旅游者有权选择购买其中的单项票。")
    "第 44 条第 2 款后规制：旅游者有权选择购买其中的单项票。"
    "对照第 44 条第 2 款第二条记录，实体判断见 bundle。"
    [.art44p2SingleTicketRight]

@[legal_model] def art44p2ChoiceMapping : LegalModel.EnumerationMapping art44p2ChoiceClause :=
  art44p2ChoiceClause.mapSingleExplicit "旅游者有权选择购买其中的单项票" [.art44p2SingleTicketRight]

@[norm_projection] def art44p2ChoiceProjection : LegalModel.EnumerationProjection art44p2ChoiceClause :=
  art44p2ChoiceMapping.statement .right "旅游者"
    (decode := art44p2ChoiceMapping.decodeWrapped "旅游者有权")
    (prerequisites := ["将不同景区的门票或者同一景区内不同游览场所的门票合并出售"])

@[legal_model] def art44p3Clause : LegalModel (List ScenicEntryNormClause) :=
  coreAttractionSuspension.withExpected [.art44p3SuspensionDuty]
    (conclusion := "第 44 条第 3 款：核心游览项目因故暂停开放或停服的应当公示并相应减少收费。")
    (scopeNote := "对照第 44 条第 3 款全文，实体判断见 coreAttractionSuspension。")

@[legal_model] def art44p3Mapping : LegalModel.EnumerationMapping art44p3Clause :=
  art44p3Clause.mapSingleExplicit "景区内的核心游览项目因故暂停向旅游者开放或者停止提供服务的，应当公示并相应减少收费" [.art44p3SuspensionDuty]

@[norm_projection] def art44p3Projection : LegalModel.EnumerationProjection art44p3Clause :=
  art44p3Mapping.statement .duty "景区"
    (decode := art44p3Mapping.decodeWrapped "景区内的核心游览项目因故暂停向旅游者开放或者停止提供服务的，应当")
    (prerequisites := ["景区内的核心游览项目因故暂停向旅游者开放或者停止提供服务"])

@[legal_model] def art45p1CapClause : LegalModel (List ScenicEntryNormClause) :=
  LegalModel.literal
    (family.source .v2018 45 "1" "景区接待旅游者不得超过景区主管部门核定的最大承载量。")
    "第 45 条第 1 款首句：景区接待旅游者不得超过核定最大承载量。"
    "对照第 45 条第 1 款首句，实体判断见 excess。"
    [.art45p1CapacityCap]

@[legal_model] def art45p1CapMapping : LegalModel.EnumerationMapping art45p1CapClause :=
  art45p1CapClause.mapSingleExplicit "景区接待旅游者不得超过景区主管部门核定的最大承载量" [.art45p1CapacityCap]

@[norm_projection] def art45p1CapProjection : LegalModel.EnumerationProjection art45p1CapClause :=
  art45p1CapMapping.statement .prohibition "景区"
    (decode := art45p1CapMapping.decodeExact
      "接待旅游者超过景区主管部门核定的最大承载量"
      "景区接待旅游者不得超过景区主管部门核定的最大承载量")

@[legal_model] def art45p1PlanClause : LegalModel (List ScenicEntryNormClause) :=
  LegalModel.literal
    (family.source .v2018 45 "1" "景区应当公布景区主管部门核定的最大承载量，制定和实施旅游者流量控制方案")
    "第 45 条第 1 款中分句：景区应当公布最大承载量并制定实施流量控制方案。"
    "对照第 45 条第 1 款第二条记录。"
    [.art45p1PublishAndPlan]

@[legal_model] def art45p1PlanMapping : LegalModel.EnumerationMapping art45p1PlanClause :=
  art45p1PlanClause.mapSingleExplicit "景区应当公布景区主管部门核定的最大承载量，制定和实施旅游者流量控制方案" [.art45p1PublishAndPlan]

@[norm_projection] def art45p1PlanProjection : LegalModel.EnumerationProjection art45p1PlanClause :=
  art45p1PlanMapping.statement .duty "景区"
    (decode := art45p1PlanMapping.decodeWrapped "景区应当")

@[legal_model] def art45p1ReserveClause : LegalModel (List ScenicEntryNormClause) :=
  LegalModel.literal
    (family.source .v2018 45 "1" "并可以采取门票预约等方式，对景区接待旅游者的数量进行控制。")
    "第 45 条第 1 款末分句：可以采取门票预约等方式控制接待数量。"
    "对照第 45 条第 1 款第三条记录。"
    [.art45p1Reservation]

@[legal_model] def art45p1ReserveMapping : LegalModel.EnumerationMapping art45p1ReserveClause :=
  art45p1ReserveClause.mapSingleExplicit "并可以采取门票预约等方式，对景区接待旅游者的数量进行控制" [.art45p1Reservation]

@[norm_projection] def art45p1ReserveProjection : LegalModel.EnumerationProjection art45p1ReserveClause :=
  art45p1ReserveMapping.statement .permission "景区"
    (decode := art45p1ReserveMapping.decodeWrapped "并可以")

@[legal_model] def art45p2WarnClause : LegalModel (List ScenicEntryNormClause) :=
  LegalModel.literal
    (family.source .v2018 45 "2" "旅游者数量可能达到最大承载量时，景区应当提前公告并同时向当地人民政府报告")
    "第 45 条第 2 款前分句：可能达到最大承载量时景区应当提前公告并同时向当地政府报告。"
    "对照第 45 条第 2 款首条记录，实体判断见 warning。"
    [.art45p2WarnReport]

@[legal_model] def art45p2WarnMapping : LegalModel.EnumerationMapping art45p2WarnClause :=
  art45p2WarnClause.mapSingleExplicit "旅游者数量可能达到最大承载量时，景区应当提前公告并同时向当地人民政府报告" [.art45p2WarnReport]

@[norm_projection] def art45p2WarnProjection : LegalModel.EnumerationProjection art45p2WarnClause :=
  art45p2WarnMapping.statement .duty "景区"
    (decode := art45p2WarnMapping.decodeWrapped "旅游者数量可能达到最大承载量时，景区应当")
    (prerequisites := ["旅游者数量可能达到最大承载量"])

@[legal_model] def art45p2DivertClause : LegalModel (List ScenicEntryNormClause) :=
  LegalModel.literal
    (family.source .v2018 45 "2" "景区和当地人民政府应当及时采取疏导、分流等措施。")
    "第 45 条第 2 款后分句：景区和当地人民政府应当及时采取疏导、分流等措施。"
    "对照第 45 条第 2 款第二条记录。"
    [.art45p2DivertCrowd]

@[legal_model] def art45p2DivertMapping : LegalModel.EnumerationMapping art45p2DivertClause :=
  art45p2DivertClause.mapSingleExplicit "景区和当地人民政府应当及时采取疏导、分流等措施" [.art45p2DivertCrowd]

@[norm_projection] def art45p2DivertProjection : LegalModel.EnumerationProjection art45p2DivertClause :=
  art45p2DivertMapping.statement .duty "景区和当地人民政府"
    (decode := art45p2DivertMapping.decodeWrapped "景区和当地人民政府应当")
    (prerequisites := ["旅游者数量可能达到最大承载量"])

@[legal_model] def art105p1Clause : LegalModel (List ScenicEntryNormClause) :=
  unqualifiedOpeningPenalty.withExpected [.art105p1UnqualifiedOpen]
    (conclusion := "第 105 条第 1 款：景区不符开放条件接待旅游者责令停业整顿并处二万元至二十万元罚款。")
    (scopeNote := "对照第 105 条第 1 款全文，实体判断见 unqualifiedOpeningPenalty。")

@[legal_model] def art105p1Mapping : LegalModel.EnumerationMapping art105p1Clause :=
  art105p1Clause.mapSingleExplicit
    "景区不符合本法规定的开放条件而接待旅游者的，由景区主管部门责令停业整顿直至符合开放条件，并处二万元以上二十万元以下罚款"
    [.art105p1UnqualifiedOpen]

@[norm_projection] def art105p1Projection : LegalModel.EnumerationProjection art105p1Clause :=
  art105p1Mapping.statement .penalty "景区"
    (decode := art105p1Mapping.decodeWrapped "景区不符合本法规定的开放条件而接待旅游者的，由景区主管部门")
    (prerequisites := ["景区不符合本法规定的开放条件而接待旅游者"])
    (quantityConstraint := some "二万元以上二十万元以下")

@[legal_model] def art105p2Clause : LegalModel (List ScenicEntryNormClause) :=
  overCapacityOrders.withExpected [.art105p2OverCapacity]
    (conclusion := "第 105 条第 2 款：未按规定公告报告疏导或超量接待的责令改正，情节严重停业整顿一至六个月。")
    (scopeNote := "对照第 105 条第 2 款全文，实体判断见 overCapacityOrders。")

@[legal_model] def art105p2Mapping : LegalModel.EnumerationMapping art105p2Clause :=
  art105p2Clause.mapSingleExplicit
    "景区在旅游者数量可能达到最大承载量时，未依照本法规定公告或者未向当地人民政府报告，未及时采取疏导、分流等措施，或者超过最大承载量接待旅游者的，由景区主管部门责令改正，情节严重的，责令停业整顿一个月至六个月"
    [.art105p2OverCapacity]

@[norm_projection] def art105p2Projection : LegalModel.EnumerationProjection art105p2Clause :=
  art105p2Mapping.statement .penalty "景区"
    (decode := art105p2Mapping.decodeWrapped
      "景区在旅游者数量可能达到最大承载量时，未依照本法规定公告或者未向当地人民政府报告，未及时采取疏导、分流等措施，或者超过最大承载量接待旅游者的，由景区主管部门")
    (prerequisites := [
      "景区在旅游者数量可能达到最大承载量时，未依照本法规定公告或者未向当地人民政府报告，未及时采取疏导、分流等措施，或者超过最大承载量接待旅游者"
    ])
    (quantityConstraint := some "停业整顿一个月至六个月")

end CnLaw.Semantics.ScenicEntry
