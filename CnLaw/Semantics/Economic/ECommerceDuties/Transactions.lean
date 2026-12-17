import CnLaw.Kernel.LegalModel.Attributes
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
  ⟨{ source := .inEdition ⟨"cn_05_052", "2019-01-01"⟩ 10 "1"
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
  ⟨{ source := .inEdition ⟨"cn_05_052", "2019-01-01"⟩ 10 "1"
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
  ⟨{ source := .inEdition ⟨"cn_05_052", "2019-01-01"⟩ 18 "1"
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
  ⟨{ source := .inEdition ⟨"cn_05_052", "2019-01-01"⟩ 19 "1"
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
  ⟨{ source := .inEdition ⟨"cn_05_052", "2019-01-01"⟩ 21 "1"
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
  ⟨{ source := .inEdition ⟨"cn_05_052", "2019-01-01"⟩ 31 "1"
       "电子商务平台经营者应当记录、保存平台上发布的商品和服务信息、交易信息"
     methods := [.literal]
     conclusion := "任一类信息即触发记录保存义务，首句没有成交条件。"
     scopeNote := "只查义务是否触发，不查信息质量。"
     externalFacts := ["平台经营者、平台上发布的商品和服务信息、交易信息。"] },
   fun platform published transaction => scopedResult platform (published.or transaction)⟩

/-- 第二句核对拟停止保存时是否达到一般下限。年数按交易完成日起连续保存满的周年数计。
无成交、起点不明、期限不明分别由 completed 和 years 表示。 -/
@[legal_model] def retention : LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_052", "2019-01-01"⟩ 31 "1"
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
  ⟨{ source := .inEdition ⟨"cn_05_052", "2019-01-01"⟩ 53 "2"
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
  ⟨{ source := .inEdition ⟨"cn_05_052", "2019-01-01"⟩ 54 "1"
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
  ⟨{ source := .inEdition ⟨"cn_05_052", "2019-01-01"⟩ 55 "2"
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
  ⟨{ source := .inEdition ⟨"cn_05_052", "2019-01-01"⟩ 56 "1"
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
  ⟨{ source := .inEdition ⟨"cn_05_052", "2019-01-01"⟩ 57 "2"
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
  ⟨{ source := .inEdition ⟨"cn_05_052", "2019-01-01"⟩ 57 "3"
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

end CnLaw.Semantics.Economic.ECommerceDuties.Transactions
