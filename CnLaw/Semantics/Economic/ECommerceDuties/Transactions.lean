import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子商务法》经营、平台保存与支付义务
2018-08-31 通过，2019-01-01 施行。第10、18、19、21、31、53至57条节选。
https://www.samr.gov.cn/wljys/gzzd/art/2023/art_3e75434c954b4cb9bd14867dacff26d1.html

逐笔、逐主体核验。首参数核定本项主体及适用场景，范围不符、待核或证据冲突填否或未定，
两者均不输出实体结论。其余参数为同一场景内分别核定的事实。否定只针对所问命题。
第38条沿用 MarketRegulation.ECommercePlatform 中对已核事实的证明。
-/

namespace CnLaw.Semantics.Economic.ECommerceDuties.Transactions
open CnLaw CnLaw.Organization

@[legal_auxiliary "通用三值计算，输入域未确认时屏蔽计算结果"]
private def scopedResult : FactStatus → FactStatus → FactStatus
  | .established, x => x
  | _, _ => .undetermined

/-- 第10条登记例外，按经营活动及其他法定依据分组。 -/
@[legal_model, legal_non_action] inductive ExceptionGround where
  | ownProduce | householdCraft | skilledService | occasionalSmall | statutory
  deriving DecidableEq, Repr

@[legal_model] def grounds : LegalModel (List ExceptionGround) :=
  ⟨{ source := .inEdition ⟨"cn_05_052", "2018-08-31"⟩ 10 "1"
       "个人销售自产农副产品、家庭手工业产品，个人利用自己的技能从事依法无须取得许可的便民劳务活动和零星小额交易活动，以及依照法律、行政法规不需要进行登记的除外。"
     methods := [.literal]
     conclusion := "个人销售的两类产品分列，便民劳务与零星小额交易分别核定，末项须有法律或行政法规依据。"
     scopeNote := "仅为本条登记例外分类。"
     externalFacts := ["各活动性质及其他规范的适用。"] },
   [.ownProduce, .householdCraft, .skilledService, .occasionalSmall, .statutory]⟩

@[legal_model] def groundTerms : LegalModel.EnumerationMapping grounds :=
  { entries := [("个人销售自产农副产品", [.ownProduce]), ("家庭手工业产品", [.householdCraft]),
      ("个人利用自己的技能从事依法无须取得许可的便民劳务活动", [.skilledService]),
      ("零星小额交易活动", [.occasionalSmall]), ("依照法律、行政法规不需要进行登记的除外", [.statutory])] }

@[legal_model] def registration : LegalModel (FactStatus → FactStatus → (ExceptionGround → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_052", "2018-08-31"⟩ 10 "1"
       "电子商务经营者应当依法办理市场主体登记。但是，个人销售自产农副产品、家庭手工业产品，个人利用自己的技能从事依法无须取得许可的便民劳务活动和零星小额交易活动，以及依照法律、行政法规不需要进行登记的除外。"
     methods := [.literal]
     conclusion := "先查其他法定免登记依据。活动例外要求个人身份，任一适用即排除本条的一般登记要求。"
     scopeNote := "针对所查经营活动，不推及同一人其他业务或免税。"
     externalFacts := ["电子商务经营者、个人身份、销售类别、自有技能且依法无须许可的便民劳务、依法核定的零星小额活动及其他法定依据。"] },
   fun operator individual applies =>
     let sales := (applies .ownProduce).or (applies .householdCraft)
     let activities := sales.or ((applies .skilledService).or (applies .occasionalSmall))
     scopedResult operator ((applies .statutory).or (individual.and activities)).not⟩

theorem personal_registration_iff (f : ExceptionGround → FactStatus) :
    registration.expected .established .established f = .established ↔
      f .statutory = .negated ∧ (f .ownProduce = .negated ∧ f .householdCraft = .negated) ∧
      f .skilledService = .negated ∧ f .occasionalSmall = .negated := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [registration, scopedResult, FactStatus.established_and, hn, FactStatus.or_eq_negated_iff]

theorem nonindividual (f : ExceptionGround → FactStatus) :
    registration.expected .established .negated f = (f .statutory).not := by
  cases h : f .statutory <;> simp [registration, scopedResult, h, FactStatus.and, FactStatus.or]

example : registration.expected .established .established
    (fun g => if g = .occasionalSmall then .undetermined else .negated) = .undetermined := by decide

@[legal_model] def missingChoice : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_052", "2018-08-31"⟩ 18 "1"
       "电子商务经营者根据消费者的兴趣爱好、消费习惯等特征向其提供商品或者服务的搜索结果的，应当同时向该消费者提供不针对其个人特征的选项"
     methods := [.literal]
     conclusion := "按个人特征提供搜索结果时，缺少同时提供的非个性化选项即不满足该要求。"
     scopeNote := "只查搜索选项，不判广告或其他权益保护。"
     externalFacts := ["经营者向消费者提供搜索结果、使用个人特征、同时给出非个性化选项。"] },
   fun search personalized simultaneous => scopedResult search (personalized.and simultaneous.not)⟩

theorem search_breach (s p c : FactStatus) :
    missingChoice.expected s p c = .established ↔
      s = .established ∧ p = .established ∧ c = .negated := by
  cases s <;> cases p <;> cases c <;> decide

@[legal_model] def tieBreach : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_052", "2018-08-31"⟩ 19 "1"
       "电子商务经营者搭售商品或者服务，应当以显著方式提请消费者注意，不得将搭售商品或者服务作为默认同意的选项。"
     methods := [.literal]
     conclusion := "未显著提示和预设同意可以分别违反搭售要求。"
     scopeNote := "仅核对经营者面向消费者的搭售。"
     externalFacts := ["主体、搭售事实、显著提示、默认同意。"] },
   fun operator tied prominent preset =>
     scopedResult operator (tied.and (prominent.not.or preset))⟩

theorem tie_breach (t p d : FactStatus) :
    tieBreach.expected .established t p d = .established ↔
      t = .established ∧ (p = .negated ∨ d = .established) := by
  cases t <;> cases p <;> cases d <;> decide

@[legal_model] def deposit : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_052", "2018-08-31"⟩ 21 "1"
       "电子商务经营者按照约定向消费者收取押金的，应当明示押金退还的方式、程序，不得对押金退还设置不合理条件。消费者申请退还押金，符合押金退还条件的，电子商务经营者应当及时退还。"
     methods := [.literal]
     conclusion := "分别查收取约定押金时的规则违反和及时退还义务的触发。"
     scopeNote := "第二项不以第一项合规为条件。退还条件按合法有效的要求核定。"
     externalFacts := ["经营者按约向消费者收取押金、明示方式、明示程序、不合理条件、消费者申请、符合退还条件。"] },
   fun collected method procedure unreasonable applied eligible =>
     (scopedResult collected ((method.and procedure).not.or unreasonable),
      scopedResult collected (applied.and eligible))⟩

theorem refund_independent (m p u a e : FactStatus) :
    (deposit.expected .established m p u a e).2 = .established ↔
      a = .established ∧ e = .established := by
  exact FactStatus.and_eq_established_iff a e

theorem deposit_breach (m p u a e : FactStatus) :
    (deposit.expected .established m p u a e).1 = .established ↔
      (m = .negated ∨ p = .negated) ∨ u = .established := by
  simp only [deposit, scopedResult]
  cases m <;> cases p <;> cases u <;> decide

/-- 第31条首句。所查对象是平台发布的商品和服务信息或交易信息。 -/
@[legal_model] def preserve : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_052", "2018-08-31"⟩ 31 "1"
       "电子商务平台经营者应当记录、保存平台上发布的商品和服务信息、交易信息"
     methods := [.literal]
     conclusion := "任一类信息即触发记录保存义务，首句没有成交条件。"
     scopeNote := "只查义务是否触发，不查信息质量。"
     externalFacts := ["平台经营者、平台上发布的商品和服务信息、交易信息。"] },
   fun platform published transaction => scopedResult platform (published.or transaction)⟩

/-- 第二句核对拟停止保存时是否达到一般下限。年数按交易完成日起连续保存满的周年数计。
无成交、起点不明、期限不明分别由 completed 和 years 表示。 -/
@[legal_model] def retention : LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_052", "2018-08-31"⟩ 31 "1"
       "商品和服务信息、交易信息保存时间自交易完成之日起不少于三年；法律、行政法规另有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "不少于包含本数。另有适用规定时转查该规定，不能仅按三年作答。"
     scopeNote := "只比较一般期限，不授权删除。成交被否定而仍报年数时不采信年数。"
     externalFacts := ["适格平台及信息、法律或行政法规另有规定、交易完成、从完成日起已保存的完整年数。"] },
   fun covered special completed years =>
     scopedResult covered (scopedResult special.not (scopedResult completed
       (match years with
        | none => .undetermined
        | some n => FactStatus.ofBool (decide (3 ≤ n)))))⟩

theorem retention_iff (s c : FactStatus) (n : Nat) :
    retention.expected .established s c (some n) = .established ↔
      s = .negated ∧ c = .established ∧ 3 ≤ n := by
  cases s <;> cases c <;> by_cases h : 3 ≤ n <;>
    simp [retention, scopedResult, FactStatus.not, FactStatus.ofBool, h]

/-- 任意已核年数都落入一个确定区间，少于三年确认为不足。 -/
theorem anniversary (n : Nat) :
    (n < 3 → retention.expected .established .negated .established (some n) = .negated) ∧
    (3 ≤ n → retention.expected .established .negated .established (some n) = .established) := by
  by_cases h : 3 ≤ n <;>
    simp [retention, scopedResult, FactStatus.not, FactStatus.ofBool, h, Nat.not_lt_of_ge]

example : [0, 1, 2, 3, 4].map (fun n =>
    retention.expected .established .negated .established (some n)) =
    [.negated, .negated, .negated, .established, .established] := by decide

theorem missing_period (p s c : FactStatus) :
    retention.expected p s c none = .undetermined := by
  cases p <;> cases s <;> cases c <;> decide

theorem referred (c : FactStatus) (n : Option Nat) :
    retention.expected .established .established c n = .undetermined ∧
    retention.expected .established .undetermined c n = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 已发布但从未成交。即使填入所谓保存年数，也没有本句要求的起点。 -/
theorem unsold (n : Option Nat) :
    preserve.expected .established .established .negated = .established ∧
    retention.expected .established .negated .negated n = .undetermined := by
  exact ⟨rfl, rfl⟩

@[legal_model] def instruction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_052", "2018-08-31"⟩ 53 "2"
       "电子支付服务提供者应当确保电子支付指令的完整性、一致性、可跟踪稽核和不可篡改。"
     methods := [.literal]
     conclusion := "指令保障要求必须同时满足。可跟踪稽核作为一项整体核定。"
     scopeNote := "限电子支付服务提供者的指令保障，不判告知和对账。"
     externalFacts := ["服务提供者及支付场景、完整性、一致性、可跟踪稽核、不可篡改。"] },
   fun provider intact consistent auditable immutable =>
     scopedResult provider ((intact.and consistent).and (auditable.and immutable))⟩

theorem safeguards (i c a m : FactStatus) :
    instruction.expected .established i c a m = .established ↔
      (i = .established ∧ c = .established) ∧ a = .established ∧ m = .established := by
  simp only [instruction, scopedResult, FactStatus.and_eq_established_iff]

@[legal_model] def security : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_052", "2018-08-31"⟩ 54 "1"
       "电子支付服务提供者提供电子支付服务不符合国家有关支付安全管理要求，造成用户损失的，应当承担赔偿责任。"
     methods := [.literal]
     conclusion := "服务不符合国家支付安全管理要求且由此造成用户损失，产生本条赔偿责任。"
     scopeNote := "不以指令属性直接推定违反国家要求。"
     externalFacts := ["电子支付服务提供者、违反安全管理要求、该违反所致用户损失。"] },
   fun provider violation causalLoss =>
     scopedResult provider (match violation, causalLoss with
       | .negated, .established => .undetermined
       | v, l => v.and l)⟩

theorem security_iff (p v l : FactStatus) :
    security.expected p v l = .established ↔
      p = .established ∧ v = .established ∧ l = .established := by
  cases p <;> cases v <;> cases l <;> decide

example : security.expected .established .negated .established = .undetermined := by decide

/-- 第55条第2款。首项查及时查因并采取纠正措施的义务，次项查赔偿。
已确认有错误时才进入损失及抗辩的判断。 -/
@[legal_model] def paymentError : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_052", "2018-08-31"⟩ 55 "2"
       "支付指令发生错误的，电子支付服务提供者应当及时查找原因，并采取相关措施予以纠正。造成用户损失的，电子支付服务提供者应当承担赔偿责任，但能够证明支付错误非自身原因造成的除外。"
     methods := [.literal]
     conclusion := "纠错不以损失为要件。因错误致损时由提供者证明非自身原因，未能证明则不能援用例外。"
     scopeNote := "举证结果待核保留未定。错误被否定却报有因果损失或已证明错误原因时，赔偿判断未定。"
     externalFacts := ["提供者、指令错误、错误致用户损失、提供者证明错误非自身原因。"] },
   fun provider error loss proved =>
     (scopedResult provider error, scopedResult provider (match error with
       | .established => loss.and proved.not
       | .undetermined => .undetermined
       | .negated => match loss.or proved with
         | .established => .undetermined
         | _ => .negated))⟩

theorem error_compensation (e l b : FactStatus) :
    (paymentError.expected .established e l b).2 = .established ↔
      e = .established ∧ l = .established ∧ b = .negated := by
  cases e <;> cases l <;> cases b <;> decide

theorem correction_survives (b : FactStatus) :
    paymentError.expected .established .established .negated b = (.established, .negated) ∧
    paymentError.expected .established .established .established b = (.established, b.not) := by
  cases b <;> decide

example : paymentError.expected .established .negated .established .negated =
    (.negated, .undetermined) := by decide

@[legal_model] def confirmation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_052", "2018-08-31"⟩ 56 "1"
       "电子支付服务提供者完成电子支付后，应当及时准确地向用户提供符合约定方式的确认支付的信息。"
     methods := [.literal]
     conclusion := "完成支付后，提供的确认信息须同时及时、准确且方式符合约定。"
     scopeNote := "只核查已向用户提供的确认信息是否满足这些要求，尚未完成不作合规判断。"
     externalFacts := ["服务提供者向用户提供确认信息、已完成支付、完成后及时、准确、方式符合约定。"] },
   fun provider completed timely accurate agreed =>
     scopedResult provider (scopedResult completed (timely.and (accurate.and agreed)))⟩

theorem confirmation_iff (c t a w : FactStatus) :
    confirmation.expected .established c t a w = .established ↔
      c = .established ∧ t = .established ∧ a = .established ∧ w = .established := by
  cases c <;> simp [confirmation, scopedResult, FactStatus.and_eq_established_iff]

@[legal_model] def unauthorized : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_052", "2018-08-31"⟩ 57 "2"
       "未经授权的支付造成的损失，由电子支付服务提供者承担；电子支付服务提供者能够证明未经授权的支付是因用户的过错造成的，不承担责任。"
     methods := [.literal]
     conclusion := "未经授权支付造成损失时，由提供者证明该支付因用户过错造成，才适用本款免责。"
     scopeNote := "仅查本款损失承担，不从用户有过错直接推定因果关系。"
     externalFacts := ["涉未经授权支付的服务提供者、该支付造成损失、提供者证明用户过错造成该支付。"] },
   fun provider loss provedFault => scopedResult provider (loss.and provedFault.not)⟩

theorem unauthorized_iff (p l b : FactStatus) :
    unauthorized.expected p l b = .established ↔
      p = .established ∧ l = .established ∧ b = .negated := by
  cases p <;> cases l <;> cases b <;> decide

/-- 第57条第3款。最后一项专指触发后未及时采取措施导致损失扩大这一因果事实。 -/
@[legal_model] def mitigation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_052", "2018-08-31"⟩ 57 "3"
       "电子支付服务提供者发现支付指令未经授权，或者收到用户支付指令未经授权的通知时，应当立即采取措施防止损失扩大。电子支付服务提供者未及时采取措施导致损失扩大的，对损失扩大部分承担责任。"
     methods := [.literal]
     conclusion := "自行发现或收到用户通知即须立即采取措施。另查迟延或不作为导致的扩大部分。"
     scopeNote := "无触发却报触发后迟延致损时，扩大部分责任待核。不算赔偿金额。"
     externalFacts := ["提供者、发现指令未经授权、收到用户关于指令未经授权的通知、触发后未及时采取措施致损失扩大。"] },
   fun provider discovered notified growth =>
     let trigger := discovered.or notified
     (scopedResult provider trigger, scopedResult provider (match trigger, growth with
       | .negated, .established => .undetermined
       | t, g => t.and g))⟩

theorem enlargement_iff (d n g : FactStatus) :
    (mitigation.expected .established d n g).2 = .established ↔
      (d = .established ∨ n = .established) ∧ g = .established := by
  cases d <;> cases n <;> cases g <;> decide

/-- 已通知而未及时止损致损失扩大。即使用户过错抗辩成立，也不能据此消去第3款判断。 -/
theorem notice_and_fault (d : FactStatus) :
    unauthorized.expected .established .established .established = .negated ∧
    mitigation.expected .established d .established .established = (.established, .established) := by
  cases d <;> decide

theorem discovery_without_notice (g : FactStatus) :
    mitigation.expected .established .established .negated g = (.established, g) := by
  cases g <;> decide

example : mitigation.expected .established .negated .negated .established =
    (.negated, .undetermined) := by decide

example : unauthorized.expected .established .established .undetermined = .undetermined := by decide

/-- 对照专题条款清单，防止规则内容不变而误移主法源。 -/
example :
    [grounds.reading.source, registration.reading.source, missingChoice.reading.source,
     tieBreach.reading.source, deposit.reading.source, preserve.reading.source,
     retention.reading.source, instruction.reading.source, security.reading.source,
     paymentError.reading.source, confirmation.reading.source, unauthorized.reading.source,
     mitigation.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(10, "1"), (10, "1"), (18, "1"), (19, "1"), (21, "1"), (31, "1"), (31, "1"),
     (53, "2"), (54, "1"), (55, "2"), (56, "1"), (57, "2"), (57, "3")] := by decide

/-! ## NormVerify 逐条核验投影（第 10、18、19、21、31、53、54、55、56、57 条） -/

/-- 第10条市场主体登记义务及法定例外。 -/
@[legal_model, legal_non_action] inductive Art10RegistrationRule where
  | registerSubjectWithExceptions
  deriving DecidableEq, Repr

@[legal_model] def art10Scope : LegalModel (List Art10RegistrationRule) :=
  registration.withExpected [.registerSubjectWithExceptions]

@[legal_model] def art10Mapping : LegalModel.EnumerationMapping art10Scope :=
  art10Scope.mapSingle "电子商务经营者应当依法办理市场主体登记。但是，个人销售自产农副产品、家庭手工业产品，个人利用自己的技能从事依法无须取得许可的便民劳务活动和零星小额交易活动，以及依照法律、行政法规不需要进行登记的除外"

@[norm_projection] def art10Projection : LegalModel.EnumerationProjection art10Scope :=
  art10Mapping.statement .duty "电子商务经营者"
    (decode := art10Mapping.decodeExact
      "应当依法办理市场主体登记"
      "电子商务经营者应当依法办理市场主体登记。但是，个人销售自产农副产品、家庭手工业产品，个人利用自己的技能从事依法无须取得许可的便民劳务活动和零星小额交易活动，以及依照法律、行政法规不需要进行登记的除外")
    (exceptions := [
      "个人销售自产农副产品、家庭手工业产品",
      "个人利用自己的技能从事依法无须取得许可的便民劳务活动和零星小额交易活动",
      "依照法律、行政法规不需要进行登记的"
    ])

/-- 第18条两款个性化搜索非针对选项义务与广告合规义务。 -/
@[legal_model, legal_non_action] inductive Art18SearchAndAdDuty where
  | provideNonPersonalizedOption
  | complyWithAdvertisingLaw
  deriving DecidableEq, Repr

@[legal_model] def art18p1Scope : LegalModel (List Art18SearchAndAdDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 18 "1"
    "电子商务经营者根据消费者的兴趣爱好、消费习惯等特征向其提供商品或者服务的搜索结果的，应当同时向该消费者提供不针对其个人特征的选项，尊重和平等保护消费者合法权益。").literalModel
    "按个人特征提供搜索结果时应当同时提供不针对个人特征的选项并平等保护消费者权益。"
    "对应第18条第1款。"
    [.provideNonPersonalizedOption]

@[legal_model] def art18p1Mapping : LegalModel.EnumerationMapping art18p1Scope :=
  art18p1Scope.mapSingleExplicit "电子商务经营者根据消费者的兴趣爱好、消费习惯等特征向其提供商品或者服务的搜索结果的，应当同时向该消费者提供不针对其个人特征的选项，尊重和平等保护消费者合法权益"
  [.provideNonPersonalizedOption]

@[norm_projection] def art18p1Projection : LegalModel.EnumerationProjection art18p1Scope :=
  art18p1Mapping.statement .duty "电子商务经营者"
    (decode := art18p1Mapping.decodeWrapped "电子商务经营者根据消费者的兴趣爱好、消费习惯等特征向其提供商品或者服务的搜索结果的，应当")
    (prerequisites := ["根据消费者的兴趣爱好、消费习惯等特征向其提供商品或者服务的搜索结果"])

@[legal_model] def art18p2Scope : LegalModel (List Art18SearchAndAdDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 18 "2"
    "电子商务经营者向消费者发送广告的，应当遵守《中华人民共和国广告法》的有关规定。").literalModel
    "向消费者发送广告应当遵守广告法有关规定。"
    "对应第18条第2款。"
    [.complyWithAdvertisingLaw]

@[legal_model] def art18p2Mapping : LegalModel.EnumerationMapping art18p2Scope :=
  art18p2Scope.mapSingleExplicit "电子商务经营者向消费者发送广告的，应当遵守《中华人民共和国广告法》的有关规定" [.complyWithAdvertisingLaw]

@[norm_projection] def art18p2Projection : LegalModel.EnumerationProjection art18p2Scope :=
  art18p2Mapping.statement .duty "电子商务经营者"
    (decode := art18p2Mapping.decodeWrapped "电子商务经营者向消费者发送广告的，应当")
    (prerequisites := ["向消费者发送广告"])

/-- 第19条搭售显著提示义务与禁止默认同意。 -/
@[legal_model, legal_non_action] inductive Art19TyingRule where
  | prominentNoticeDuty
  | noDefaultConsentOption
  deriving DecidableEq, Repr

@[legal_model] def art19NoticeScope : LegalModel (List Art19TyingRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 19 "1"
    "电子商务经营者搭售商品或者服务，应当以显著方式提请消费者注意").literalModel
    "搭售商品或服务应当以显著方式提请消费者注意。"
    "对应第19条前段。"
    [.prominentNoticeDuty]

@[legal_model] def art19NoticeMapping : LegalModel.EnumerationMapping art19NoticeScope :=
  art19NoticeScope.mapSingleExplicit "电子商务经营者搭售商品或者服务，应当以显著方式提请消费者注意" [.prominentNoticeDuty]

@[norm_projection] def art19NoticeProjection : LegalModel.EnumerationProjection art19NoticeScope :=
  art19NoticeMapping.statement .duty "电子商务经营者"
    (decode := art19NoticeMapping.decodeWrapped "电子商务经营者搭售商品或者服务，应当")
    (prerequisites := ["搭售商品或者服务"])

@[legal_model] def art19NoDefaultScope : LegalModel (List Art19TyingRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 19 "1"
    "不得将搭售商品或者服务作为默认同意的选项。").literalModel
    "不得将搭售商品或者服务作为默认同意的选项。"
    "对应第19条后段。"
    [.noDefaultConsentOption]

@[legal_model] def art19NoDefaultMapping : LegalModel.EnumerationMapping art19NoDefaultScope :=
  art19NoDefaultScope.mapSingleExplicit "不得将搭售商品或者服务作为默认同意的选项" [.noDefaultConsentOption]

@[norm_projection] def art19NoDefaultProjection : LegalModel.EnumerationProjection art19NoDefaultScope :=
  art19NoDefaultMapping.statement .prohibition "电子商务经营者"

/-- 第21条押金明示、禁止不合理条件与及时退还三项规范。 -/
@[legal_model, legal_non_action] inductive Art21DepositRule where
  | discloseRefundProcedure
  | noUnreasonableRefundCondition
  | timelyDepositRefund
  deriving DecidableEq, Repr

@[legal_model] def art21DiscloseScope : LegalModel (List Art21DepositRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 21 "1"
    "电子商务经营者按照约定向消费者收取押金的，应当明示押金退还的方式、程序").literalModel
    "收取押金应当明示押金退还方式和程序。"
    "对应第21条第1段。"
    [.discloseRefundProcedure]

@[legal_model] def art21DiscloseMapping : LegalModel.EnumerationMapping art21DiscloseScope :=
  art21DiscloseScope.mapSingleExplicit "电子商务经营者按照约定向消费者收取押金的，应当明示押金退还的方式、程序" [.discloseRefundProcedure]

@[norm_projection] def art21DiscloseProjection : LegalModel.EnumerationProjection art21DiscloseScope :=
  art21DiscloseMapping.statement .duty "电子商务经营者"
    (decode := art21DiscloseMapping.decodeWrapped "电子商务经营者按照约定向消费者收取押金的，应当")
    (prerequisites := ["按照约定向消费者收取押金"])

@[legal_model] def art21NoUnreasonableScope : LegalModel (List Art21DepositRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 21 "1" "不得对押金退还设置不合理条件。").literalModel
    "不得对押金退还设置不合理条件。"
    "对应第21条第2段。"
    [.noUnreasonableRefundCondition]

@[legal_model] def art21NoUnreasonableMapping : LegalModel.EnumerationMapping art21NoUnreasonableScope :=
  art21NoUnreasonableScope.mapSingleExplicit "不得对押金退还设置不合理条件" [.noUnreasonableRefundCondition]

@[norm_projection] def art21NoUnreasonableProjection : LegalModel.EnumerationProjection art21NoUnreasonableScope :=
  art21NoUnreasonableMapping.statement .prohibition "电子商务经营者"

@[legal_model] def art21RefundScope : LegalModel (List Art21DepositRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 21 "1"
    "消费者申请退还押金，符合押金退还条件的，电子商务经营者应当及时退还。").literalModel
    "消费者申请且符合退还条件的应当及时退还押金。"
    "对应第21条第3段。"
    [.timelyDepositRefund]

@[legal_model] def art21RefundMapping : LegalModel.EnumerationMapping art21RefundScope :=
  art21RefundScope.mapSingleExplicit "消费者申请退还押金，符合押金退还条件的，电子商务经营者应当及时退还" [.timelyDepositRefund]

@[norm_projection] def art21RefundProjection : LegalModel.EnumerationProjection art21RefundScope :=
  art21RefundMapping.statement .duty "电子商务经营者"
    (decode := art21RefundMapping.decodeExact
      "及时退还押金"
      "消费者申请退还押金，符合押金退还条件的，电子商务经营者应当及时退还")
    (prerequisites := ["消费者申请退还押金", "符合押金退还条件"])
    (proceduralTiming := some "及时")

/-- 第31条平台记录保存商品服务及交易信息三年下限义务。 -/
@[legal_model, legal_non_action] inductive Art31RetentionDuty where
  | recordPreserveThreeYears
  deriving DecidableEq, Repr

@[legal_model] def art31Scope : LegalModel (List Art31RetentionDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 31 "1"
    "电子商务平台经营者应当记录、保存平台上发布的商品和服务信息、交易信息，并确保信息的完整性、保密性、可用性。商品和服务信息、交易信息保存时间自交易完成之日起不少于三年；法律、行政法规另有规定的，依照其规定。").literalModel
    "平台应当记录保存商品服务及交易信息确保完整保密可用且自交易完成起不少于三年。"
    "对应第31条全文。"
    [.recordPreserveThreeYears]

@[legal_model] def art31Mapping : LegalModel.EnumerationMapping art31Scope :=
  art31Scope.mapSingle "电子商务平台经营者应当记录、保存平台上发布的商品和服务信息、交易信息，并确保信息的完整性、保密性、可用性。商品和服务信息、交易信息保存时间自交易完成之日起不少于三年；法律、行政法规另有规定的，依照其规定"

@[norm_projection] def art31Projection : LegalModel.EnumerationProjection art31Scope :=
  art31Mapping.statement .duty "电子商务平台经营者"
    (decode := art31Mapping.decodeExact
      "记录、保存平台上发布的商品和服务信息、交易信息，并确保信息的完整性、保密性、可用性"
      "电子商务平台经营者应当记录、保存平台上发布的商品和服务信息、交易信息，并确保信息的完整性、保密性、可用性。商品和服务信息、交易信息保存时间自交易完成之日起不少于三年；法律、行政法规另有规定的，依照其规定")
    (exceptions := ["法律、行政法规另有规定的，依照其规定"])
    (proceduralTiming := some "自交易完成之日起不少于三年")
    (quantityConstraint := some "不少于三年")

/-- 第53条电子支付约定、告知合规、指令保障与免费对账记录。 -/
@[legal_model, legal_non_action] inductive Art53PaymentServiceRule where
  | agreeElectronicPayment
  | complyDiscloseNoUnreasonableTerms
  | ensureInstructionIntegrity
  | freeReconciliationAndThreeYearRecords
  deriving DecidableEq, Repr

@[legal_model] def art53p1Scope : LegalModel (List Art53PaymentServiceRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 53 "1" "电子商务当事人可以约定采用电子支付方式支付价款。").literalModel
    "电子商务当事人可约定采用电子支付方式支付价款。"
    "对应第53条第1款。"
    [.agreeElectronicPayment]

@[legal_model] def art53p1Mapping : LegalModel.EnumerationMapping art53p1Scope :=
  art53p1Scope.mapSingleExplicit "电子商务当事人可以约定采用电子支付方式支付价款" [.agreeElectronicPayment]

@[norm_projection] def art53p1Projection : LegalModel.EnumerationProjection art53p1Scope :=
  art53p1Mapping.statement .permission "电子商务当事人"
    (decode := art53p1Mapping.decodeWrapped "电子商务当事人")

@[legal_model] def art53p2ComplianceScope : LegalModel (List Art53PaymentServiceRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 53 "2"
    "电子支付服务提供者为电子商务提供电子支付服务，应当遵守国家规定，告知用户电子支付服务的功能、使用方法、注意事项、相关风险和收费标准等事项，不得附加不合理交易条件。").literalModel
    "电子支付服务提供者应当遵守国家规定并告知相关事项、不得附加不合理条件。"
    "对应第53条第2款前句。"
    [.complyDiscloseNoUnreasonableTerms]

@[legal_model] def art53p2ComplianceMapping : LegalModel.EnumerationMapping art53p2ComplianceScope :=
  art53p2ComplianceScope.mapSingleExplicit "电子支付服务提供者为电子商务提供电子支付服务，应当遵守国家规定，告知用户电子支付服务的功能、使用方法、注意事项、相关风险和收费标准等事项，不得附加不合理交易条件"
  [.complyDiscloseNoUnreasonableTerms]

@[norm_projection] def art53p2ComplianceProjection : LegalModel.EnumerationProjection art53p2ComplianceScope :=
  art53p2ComplianceMapping.statement .duty "电子支付服务提供者"
    (decode := art53p2ComplianceMapping.decodeWrapped "电子支付服务提供者为电子商务提供电子支付服务，应当")
    (prerequisites := ["为电子商务提供电子支付服务"])

@[legal_model] def art53p2SafeguardScope : LegalModel (List Art53PaymentServiceRule) :=
  instruction.withExpected [.ensureInstructionIntegrity]

@[legal_model] def art53p2SafeguardMapping : LegalModel.EnumerationMapping art53p2SafeguardScope :=
  art53p2SafeguardScope.mapSingleExplicit "电子支付服务提供者应当确保电子支付指令的完整性、一致性、可跟踪稽核和不可篡改" [.ensureInstructionIntegrity]

@[norm_projection] def art53p2SafeguardProjection : LegalModel.EnumerationProjection art53p2SafeguardScope :=
  art53p2SafeguardMapping.statement .duty "电子支付服务提供者"
    (decode := art53p2SafeguardMapping.decodeWrapped "电子支付服务提供者应当")

@[legal_model] def art53p3Scope : LegalModel (List Art53PaymentServiceRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 53 "3"
    "电子支付服务提供者应当向用户免费提供对账服务以及最近三年的交易记录。").literalModel
    "电子支付服务提供者应当向用户免费提供对账服务及最近三年交易记录。"
    "对应第53条第3款。"
    [.freeReconciliationAndThreeYearRecords]

@[legal_model] def art53p3Mapping : LegalModel.EnumerationMapping art53p3Scope :=
  art53p3Scope.mapSingleExplicit "电子支付服务提供者应当向用户免费提供对账服务以及最近三年的交易记录" [.freeReconciliationAndThreeYearRecords]

@[norm_projection] def art53p3Projection : LegalModel.EnumerationProjection art53p3Scope :=
  art53p3Mapping.statement .duty "电子支付服务提供者"
    (decode := art53p3Mapping.decodeWrapped "电子支付服务提供者应当")
    (quantityConstraint := some "最近三年")

/-- 第54条支付安全不合规赔偿责任。 -/
@[legal_model, legal_non_action] inductive Art54SecurityLiability where
  | compensateUserLoss
  deriving DecidableEq, Repr

@[legal_model] def art54Scope : LegalModel (List Art54SecurityLiability) :=
  security.withExpected [.compensateUserLoss]

@[legal_model] def art54Mapping : LegalModel.EnumerationMapping art54Scope :=
  art54Scope.mapSingle "电子支付服务提供者提供电子支付服务不符合国家有关支付安全管理要求，造成用户损失的，应当承担赔偿责任"

@[norm_projection] def art54Projection : LegalModel.EnumerationProjection art54Scope :=
  art54Mapping.statement .penalty "电子支付服务提供者"
    (decode := art54Mapping.decodeWrapped "电子支付服务提供者提供电子支付服务不符合国家有关支付安全管理要求，造成用户损失的，应当")
    (prerequisites := ["提供电子支付服务不符合国家有关支付安全管理要求", "造成用户损失"])

/-- 第55条用户核对支付指令义务与服务提供者错误纠正及赔偿责任。 -/
@[legal_model, legal_non_action] inductive Art55PaymentErrorRule where
  | userVerifyInstruction
  | providerInvestigateAndCorrect
  | providerCompensateErrorLoss
  deriving DecidableEq, Repr

@[legal_model] def art55p1Scope : LegalModel (List Art55PaymentErrorRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 55 "1"
    "用户在发出支付指令前，应当核对支付指令所包含的金额、收款人等完整信息。").literalModel
    "用户在发出支付指令前应当核对金额、收款人等完整信息。"
    "对应第55条第1款。"
    [.userVerifyInstruction]

@[legal_model] def art55p1Mapping : LegalModel.EnumerationMapping art55p1Scope :=
  art55p1Scope.mapSingleExplicit "用户在发出支付指令前，应当核对支付指令所包含的金额、收款人等完整信息" [.userVerifyInstruction]

@[norm_projection] def art55p1Projection : LegalModel.EnumerationProjection art55p1Scope :=
  art55p1Mapping.statement .duty "用户"
    (decode := art55p1Mapping.decodeWrapped "用户在发出支付指令前，应当")
    (prerequisites := ["发出支付指令前"])
    (proceduralTiming := some "发出支付指令前")

@[legal_model] def art55p2CorrectScope : LegalModel (List Art55PaymentErrorRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 55 "2"
    "支付指令发生错误的，电子支付服务提供者应当及时查找原因，并采取相关措施予以纠正。").literalModel
    "支付指令发生错误时服务提供者应当及时查找原因并纠正。"
    "对应第55条第2款前句。"
    [.providerInvestigateAndCorrect]

@[legal_model] def art55p2CorrectMapping : LegalModel.EnumerationMapping art55p2CorrectScope :=
  art55p2CorrectScope.mapSingleExplicit "支付指令发生错误的，电子支付服务提供者应当及时查找原因，并采取相关措施予以纠正" [.providerInvestigateAndCorrect]

@[norm_projection] def art55p2CorrectProjection : LegalModel.EnumerationProjection art55p2CorrectScope :=
  art55p2CorrectMapping.statement .duty "电子支付服务提供者"
    (decode := art55p2CorrectMapping.decodeWrapped "支付指令发生错误的，电子支付服务提供者应当")
    (prerequisites := ["支付指令发生错误"])

@[legal_model] def art55p2LossScope : LegalModel (List Art55PaymentErrorRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 55 "2"
    "造成用户损失的，电子支付服务提供者应当承担赔偿责任，但能够证明支付错误非自身原因造成的除外。").literalModel
    "造成用户损失的应当承担赔偿责任，但证明非自身原因造成的除外。"
    "对应第55条第2款后句。"
    [.providerCompensateErrorLoss]

@[legal_model] def art55p2LossMapping : LegalModel.EnumerationMapping art55p2LossScope :=
  art55p2LossScope.mapSingleExplicit "造成用户损失的，电子支付服务提供者应当承担赔偿责任，但能够证明支付错误非自身原因造成的除外" [.providerCompensateErrorLoss]

@[norm_projection] def art55p2LossProjection : LegalModel.EnumerationProjection art55p2LossScope :=
  art55p2LossMapping.statement .penalty "电子支付服务提供者"
    (decode := art55p2LossMapping.decodeExact
      "承担赔偿责任"
      "造成用户损失的，电子支付服务提供者应当承担赔偿责任，但能够证明支付错误非自身原因造成的除外")
    (prerequisites := ["造成用户损失"])
    (exceptions := ["能够证明支付错误非自身原因造成"])

/-- 第56条支付完成后及时准确提供确认信息义务。 -/
@[legal_model, legal_non_action] inductive Art56ConfirmDuty where
  | provideTimelyAccurateConfirmation
  deriving DecidableEq, Repr

@[legal_model] def art56Scope : LegalModel (List Art56ConfirmDuty) :=
  confirmation.withExpected [.provideTimelyAccurateConfirmation]

@[legal_model] def art56Mapping : LegalModel.EnumerationMapping art56Scope :=
  art56Scope.mapSingle "电子支付服务提供者完成电子支付后，应当及时准确地向用户提供符合约定方式的确认支付的信息"

@[norm_projection] def art56Projection : LegalModel.EnumerationProjection art56Scope :=
  art56Mapping.statement .duty "电子支付服务提供者"
    (decode := art56Mapping.decodeWrapped "电子支付服务提供者完成电子支付后，应当")
    (prerequisites := ["完成电子支付后"])
    (proceduralTiming := some "完成电子支付后")

/-- 第57条安全工具保管通知、未经授权支付损失承担与止损扩大部分责任。 -/
@[legal_model, legal_non_action] inductive Art57UnauthorizedPaymentRule where
  | userSafeguardCredentials
  | userNotifyLossOrUnauthorized
  | providerBearUnauthorizedLoss
  | providerMitigateImmediately
  | providerBearExpandedLoss
  deriving DecidableEq, Repr

@[legal_model] def art57p1GuardScope : LegalModel (List Art57UnauthorizedPaymentRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 57 "1" "用户应当妥善保管交易密码、电子签名数据等安全工具。").literalModel
    "用户应当妥善保管安全工具。"
    "对应第57条第1款前句。"
    [.userSafeguardCredentials]

@[legal_model] def art57p1GuardMapping : LegalModel.EnumerationMapping art57p1GuardScope :=
  art57p1GuardScope.mapSingleExplicit "用户应当妥善保管交易密码、电子签名数据等安全工具" [.userSafeguardCredentials]

@[norm_projection] def art57p1GuardProjection : LegalModel.EnumerationProjection art57p1GuardScope :=
  art57p1GuardMapping.statement .duty "用户"
    (decode := art57p1GuardMapping.decodeWrapped "用户应当")

@[legal_model] def art57p1NotifyScope : LegalModel (List Art57UnauthorizedPaymentRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 57 "1"
    "用户发现安全工具遗失、被盗用或者未经授权的支付的，应当及时通知电子支付服务提供者。").literalModel
    "用户发现安全工具遗失被盗用或未经授权支付应当及时通知。"
    "对应第57条第1款后句。"
    [.userNotifyLossOrUnauthorized]

@[legal_model] def art57p1NotifyMapping : LegalModel.EnumerationMapping art57p1NotifyScope :=
  art57p1NotifyScope.mapSingleExplicit "用户发现安全工具遗失、被盗用或者未经授权的支付的，应当及时通知电子支付服务提供者" [.userNotifyLossOrUnauthorized]

@[norm_projection] def art57p1NotifyProjection : LegalModel.EnumerationProjection art57p1NotifyScope :=
  art57p1NotifyMapping.statement .duty "用户"
    (decode := art57p1NotifyMapping.decodeWrapped "用户发现安全工具遗失、被盗用或者未经授权的支付的，应当")
    (prerequisites := ["发现安全工具遗失、被盗用或者未经授权的支付"])
    (proceduralTiming := some "发现时")

@[legal_model] def art57p2Scope : LegalModel (List Art57UnauthorizedPaymentRule) :=
  unauthorized.withExpected [.providerBearUnauthorizedLoss]

@[legal_model] def art57p2Mapping : LegalModel.EnumerationMapping art57p2Scope :=
  art57p2Scope.mapSingleExplicit "未经授权的支付造成的损失，由电子支付服务提供者承担；电子支付服务提供者能够证明未经授权的支付是因用户的过错造成的，不承担责任"
  [.providerBearUnauthorizedLoss]

@[norm_projection] def art57p2Projection : LegalModel.EnumerationProjection art57p2Scope :=
  art57p2Mapping.statement .penalty "电子支付服务提供者"
    (decode := art57p2Mapping.decodeExact
      "承担未经授权支付造成的损失"
      "未经授权的支付造成的损失，由电子支付服务提供者承担；电子支付服务提供者能够证明未经授权的支付是因用户的过错造成的，不承担责任")
    (prerequisites := ["未经授权的支付造成损失"])
    (exceptions := ["能够证明未经授权的支付是因用户的过错造成"])

@[legal_model] def art57p3MitigateScope : LegalModel (List Art57UnauthorizedPaymentRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 57 "3"
    "电子支付服务提供者发现支付指令未经授权，或者收到用户支付指令未经授权的通知时，应当立即采取措施防止损失扩大。").literalModel
    "服务提供者发现或收到未经授权支付通知时应当立即采取措施防止损失扩大。"
    "对应第57条第3款前句。"
    [.providerMitigateImmediately]

@[legal_model] def art57p3MitigateMapping : LegalModel.EnumerationMapping art57p3MitigateScope :=
  art57p3MitigateScope.mapSingleExplicit "电子支付服务提供者发现支付指令未经授权，或者收到用户支付指令未经授权的通知时，应当立即采取措施防止损失扩大"
  [.providerMitigateImmediately]

@[norm_projection] def art57p3MitigateProjection : LegalModel.EnumerationProjection art57p3MitigateScope :=
  art57p3MitigateMapping.statement .duty "电子支付服务提供者"
    (decode := art57p3MitigateMapping.decodeWrapped "电子支付服务提供者发现支付指令未经授权，或者收到用户支付指令未经授权的通知时，应当")
    (prerequisites := ["发现支付指令未经授权", "收到用户支付指令未经授权的通知"])
    (proceduralTiming := some "立即")

@[legal_model] def art57p3ExpandScope : LegalModel (List Art57UnauthorizedPaymentRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 57 "3"
    "电子支付服务提供者未及时采取措施导致损失扩大的，对损失扩大部分承担责任。").literalModel
    "服务提供者未及时采取措施导致损失扩大的对扩大部分承担责任。"
    "对应第57条第3款后句。"
    [.providerBearExpandedLoss]

@[legal_model] def art57p3ExpandMapping : LegalModel.EnumerationMapping art57p3ExpandScope :=
  art57p3ExpandScope.mapSingleExplicit "电子支付服务提供者未及时采取措施导致损失扩大的，对损失扩大部分承担责任" [.providerBearExpandedLoss]

@[norm_projection] def art57p3ExpandProjection : LegalModel.EnumerationProjection art57p3ExpandScope :=
  art57p3ExpandMapping.statement .penalty "电子支付服务提供者"
    (decode := art57p3ExpandMapping.decodeWrapped "电子支付服务提供者未及时采取措施导致损失扩大的，")
    (prerequisites := ["未及时采取措施导致损失扩大"])

end CnLaw.Semantics.Economic.ECommerceDuties.Transactions
