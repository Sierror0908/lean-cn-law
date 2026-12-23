import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国农产品质量安全法》从产地到监督复检
2022-09-02 修订，2023-01-01 施行。第21、27、29、34、37、39、47、51条选段。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f5a0c2c6c3724a6aad91645043b012ce.html

按同一产品、同一环节核对。事实矛盾时将争议输入记为未定。否定仅针对所问条件。
期限输入由外部按相应起点核算，保存期用已满公历年，工作日不换成自然日。
-/

namespace CnLaw.Semantics.AgriProductQuality.SafetyControls
open CnLaw CnLaw.Organization

/-- 同一行为涉及的特定产品或其生产基地。 -/
@[legal_model, legal_action] inductive Activity where
  | plant | raise | fish | gather | establishBase
  deriving DecidableEq

@[legal_model] def activities : LegalModel (List Activity) :=
  ⟨{ source := .inEdition ⟨"cn_05_038", "2022-09-02"⟩ 21 "2"
       "任何单位和个人不得在特定农产品禁止生产区域种植、养殖、捕捞、采集特定农产品和建立特定农产品生产基地。"
     methods := [.literal]
     conclusion := "逐项列出四类生产活动和建立基地，后者无需已有收成。"
     scopeNote := "不把其他产品的基地列入。" },
   [.plant, .raise, .fish, .gather, .establishBase]⟩

@[legal_model] def activityTerms : LegalModel.EnumerationMapping activities :=
  { entries := [("种植", [.plant]), ("养殖", [.raise]), ("捕捞", [.fish]),
                ("采集", [.gather]), ("建立特定农产品生产基地", [.establishBase])] }

@[legal_model] def actionMeaning : LegalModel (Activity → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := activities.reading.source
     methods := [.literal]
     conclusion := "前四项抽象为开展活动，建基地为设立。具体行为仍按原词区分。"
     scopeNote := "不由抽象动作扩大禁令。" },
   fun a => if a = .establishBase then [.establish] else [.conduct]⟩

/-- 按每一项行为取证，未核定的行为不排除已查明的另一项。 -/
@[legal_model] def zoneBan :
    LegalModel (FactStatus → FactStatus → (Activity → FactStatus) → FactStatus) :=
  ⟨{ source := activities.reading.source
     methods := [.literal, .systematic]
     conclusion := "区域和产品须同时对应，列举行为各自足以触发禁令。"
     scopeNote := "划定建议本身不证明禁区已实施，不计算处罚。"
     supporting := [⟨activities.reading.source.atPosition 21 "1"
       "报本级人民政府批准后实施。", .relatedProvision, "区分建议和实施。"⟩]
     externalFacts := ["已实施区域内的位置、禁产产品对应性、各行为是否发生。"] },
   fun inside product acts =>
     (inside.and product).and (activities.expected.foldr (fun a rest => (acts a).or rest) .negated)⟩

@[legal_auxiliary "三值析取的逻辑展开"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem zone_iff (z p : FactStatus) (f : Activity → FactStatus) :
    zoneBan.expected z p f = .established ↔
      (z = .established ∧ p = .established) ∧
      (f .plant = .established ∨ f .raise = .established ∨ f .fish = .established ∨
       f .gather = .established ∨ f .establishBase = .established) := by
  simp [zoneBan, activities, FactStatus.and_eq_established_iff, either]

/-- 每次按生产环节的一种已核身份判断，收购身份另查。 -/
@[legal_model, legal_non_action] inductive Producer where
  | enterprise | cooperative | service | household
  deriving DecidableEq

@[legal_model] def keepers : LegalModel (List Producer) :=
  ⟨{ source := activities.reading.source.atPosition 27 "1"
       "农产品生产企业、农民专业合作社、农业社会化服务组织应当建立农产品生产记录"
     methods := [.literal]
     conclusion := "三类主体均须建档，包括提供农业社会化服务的组织。"
     scopeNote := "只核建档主体，记录内容另查。" },
   [.enterprise, .cooperative, .service]⟩

@[legal_model] def keeperTerms : LegalModel.EnumerationMapping keepers :=
  { entries := [("农产品生产企业", [.enterprise]), ("农民专业合作社", [.cooperative]),
                ("农业社会化服务组织", [.service])] }

/-- 第一项只看保存期，第二项查明列主体终止保存时是否不足期。 -/
@[legal_model] def retention :
    LegalModel (Option Producer → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 27 "2" "农产品生产记录应当至少保存二年。"
     methods := [.literal, .systematic]
     conclusion := "至少含满二年。其他主体的记录也可比较时长，不据此判其违反强制建档义务。"
     supporting := [⟨keepers.reading.source, .relatedProvision, "强制建档主体。"⟩,
       ⟨activities.reading.source.atPosition 27 "3" "国家鼓励其他农产品生产者建立农产品生产记录。",
         .relatedProvision, "鼓励建档与强制建档分开。"⟩]
     scopeNote := "不判断起算事件或仍在保存中的记录是否违规。"
     externalFacts := ["身份及终止保存时连续保存已满的公历年数，缺证用空值。"] },
   fun who years =>
     let enough := match years with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (2 ≤ n))
     (enough, match who with
       | some p => if p ∈ keepers.expected then enough.not else .undetermined
       | none => .undetermined)⟩

theorem retention_short_iff (who : Option Producer) (n : Nat) :
    (retention.expected who (some n)).2 = .established ↔
      (who = some .enterprise ∨ who = some .cooperative ∨ who = some .service) ∧ n < 2 := by
  cases who with
  | none => simp [retention]
  | some p =>
    by_cases h : 2 ≤ n <;> cases p <;>
      simp [retention, keepers, h, FactStatus.ofBool, FactStatus.not] <;> omega

theorem years_boundary (p : Option Producer) :
    (retention.expected p (some 1)).1 = .negated ∧
    (retention.expected p (some 2)).1 = .established ∧
    (retention.expected p (some 3)).1 = .established ∧
    retention.expected p none = (.undetermined, .undetermined) := by
  cases p with
  | none => decide
  | some p => cases p <;> decide

theorem outside_keepers (n : Option Nat) :
    (retention.expected none n).2 = .undetermined ∧
    (retention.expected (some .household) n).2 = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 使用禁物和违反适用间隔期分别输出，不能相互抵销。 -/
@[legal_model] def inputs :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 29 "2"
       "禁止在农产品生产经营过程中使用国家禁止使用的农业投入品以及其他有毒有害物质。"
     methods := [.literal, .systematic]
     supporting := [⟨activities.reading.source.atPosition 29 "1"
       "严格执行农业投入品使用安全间隔期或者休药期的规定", .relatedProvision, "另核适用期间。"⟩]
     conclusion := "任一类禁物的使用独立触发禁令，适用期间未满另列。"
     scopeNote := "限已核定的农产品生产经营者在生产经营过程中，不推定统一天数。"
     externalFacts := ["使用禁用投入品、使用其他有毒有害物质、有适用期间、该期间已满。"] },
   fun banned toxic applies elapsed => (banned.or toxic, applies.and elapsed.not)⟩

theorem input_risks (b t a e : FactStatus) :
    inputs.expected b t a e = (.established, .established) ↔
      (b = .established ∨ t = .established) ∧ a = .established ∧ e = .negated := by
  simp only [inputs, Prod.mk.injEq, either, FactStatus.and_eq_established_iff]
  cases e <;> simp [FactStatus.not]

theorem expiry_no_cure (a e : FactStatus) :
    (inputs.expected .established .undetermined a e).1 = .established := by rfl

/-- 第34条自行检测或委托检测的主体。 -/
@[legal_model] def testers : LegalModel (List Producer) :=
  ⟨{ source := activities.reading.source.atPosition 34 "2"
       "农产品生产企业、农民专业合作社应当根据质量安全控制要求自行或者委托检测机构对农产品质量安全进行检测"
     methods := [.literal]
     conclusion := "两类主体负检测义务。"
     scopeNote := "不把第27条的服务组织自动纳入。" },
   [.enterprise, .cooperative]⟩

@[legal_model] def testerTerms : LegalModel.EnumerationMapping testers :=
  { entries := [("农产品生产企业", [.enterprise]), ("农民专业合作社", [.cooperative])] }

/-- 第一项核两种检测途径。第二项核经检测不达标后未及时管控或仍销售的事实。 -/
@[legal_model] def productionTest :
    LegalModel (Option Producer → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 34 "2"
       "经检测不符合农产品质量安全标准的农产品，应当及时采取管控措施，且不得销售。"
     methods := [.literal]
     supporting := [⟨testers.reading.source, .relatedProvision, "检测主体及两种途径。"⟩]
     conclusion := "检测途径任一满足即可。即使前项未证实，另有检测证实不达标时仍须管控并禁售。"
     scopeNote := "后项只判断产品处置事实，不判销售许可或责任归属。"
     externalFacts := ["身份、按要求自检、按要求委托检测、经检测确认产品不达标、及时管控、其后销售。"] },
   fun who own delegated failed controlled sold =>
     (match who with
      | some p => if p ∈ testers.expected then own.or delegated else .undetermined
      | none => .undetermined, failed.and (controlled.not.or sold))⟩

theorem test_routes (who : Option Producer) (o d f c s : FactStatus) :
    ((productionTest.expected who o d f c s).1 = .established ↔
      (who = some .enterprise ∨ who = some .cooperative) ∧
      (o = .established ∨ d = .established)) ∧
    (productionTest.expected none o d f c s).1 = .undetermined := by
  cases who with
  | none => simp [productionTest]
  | some p => cases p <;> simp [productionTest, testers, either]

theorem failed_response (p : Option Producer) (o d f c s : FactStatus) :
    (productionTest.expected p o d f c s).2 = .established ↔
      f = .established ∧ (c = .negated ∨ s = .established) := by
  simp only [productionTest, FactStatus.and_eq_established_iff, either]
  cases c <;> simp [FactStatus.not]

/-- 分查检测安排和发现不达标后的响应。第二项问是否已发现且至少漏一项处置。 -/
@[legal_model] def market :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 37 "1"
       "农产品批发市场应当按照规定设立或者委托检测机构，对进场销售的农产品质量安全状况进行抽查检测；发现不符合农产品质量安全标准的，应当要求销售者立即停止销售，并向所在地市场监督管理、农业农村等部门报告。"
     methods := [.literal]
     conclusion := "设立或委托还须实际抽检。发现后要求立即停售和报告须并行履行。"
     scopeNote := "限已核批发市场和进场销售产品。报告对象依所在地及适用规定外核，不封闭列举。"
     externalFacts := ["依规设立、委托、抽检、发现不达标、要求销售者立即停售、向应报部门报告。"] },
   fun own delegated sampled found stop reported =>
     ((own.or delegated).and sampled, found.and (stop.and reported).not)⟩

theorem sampling_iff (o d s f t r : FactStatus) :
    (market.expected o d s f t r).1 = .established ↔
      (o = .established ∨ d = .established) ∧ s = .established := by
  simp only [market, FactStatus.and_eq_established_iff, either]

theorem response_omission (o d s f t r : FactStatus) :
    (market.expected o d s f t r).2 = .established ↔
      f = .established ∧ (t = .negated ∨ r = .negated) := by
  simp only [market]
  cases f <;> cases t <;> cases r <;> decide

/-- 销售自产农产品时的两类强制主体，另列受鼓励的农户。 -/
@[legal_model] def issuers : LegalModel (List Producer) :=
  ⟨{ source := activities.reading.source.atPosition 39 "1"
       "农产品生产企业、农民专业合作社应当执行法律、法规的规定和国家有关强制性标准，保证其销售的农产品符合农产品质量安全标准，并根据质量安全控制、检测结果等开具承诺达标合格证"
     methods := [.literal]
     conclusion := "一般开证义务指向生产企业和合作社。"
     scopeNote := "开证依据及具体承诺内容另核。" },
   [.enterprise, .cooperative]⟩

@[legal_model] def issuerTerms : LegalModel.EnumerationMapping issuers :=
  { entries := [("农产品生产企业", [.enterprise]), ("农民专业合作社", [.cooperative])] }

@[legal_model] def encouraged : LegalModel (List Producer) :=
  ⟨{ source := activities.reading.source.atPosition 39 "1"
       "鼓励和支持农户销售农产品时开具承诺达标合格证。"
     methods := [.literal]
     conclusion := "农户作为生产者销售时列入鼓励范围。"
     scopeNote := "不覆盖另以收购者身份销售。" },
   [.household]⟩

@[legal_model] def householdTerm : LegalModel.EnumerationMapping encouraged :=
  { entries := [("农户", [.household])] }

/-- 在一般规则适用时分别输出强制开证和鼓励开证。 -/
@[legal_model] def certificate :
    LegalModel (Option Producer → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 39 "1"
       "法律、行政法规对畜禽产品的质量安全合格证明有特别规定的，应当遵守其规定。"
     methods := [.literal, .systematic]
     supporting := [⟨issuers.reading.source, .relatedProvision, "强制开具。"⟩,
                    ⟨encouraged.reading.source, .relatedProvision, "鼓励开具。"⟩]
     conclusion := "畜禽特别规定须先核。不能排除时，个案开证要求待查。"
     scopeNote := "只核已在一般开证产品范围内的自产销售场景，不推定未开证即违法。"
     externalFacts := ["生产者身份、是否适用畜禽特别规定。"] },
   fun who special =>
     match who, special with
     | some p, .negated =>
       if p ∈ issuers.expected then (.established, .negated)
       else if p ∈ encouraged.expected then (.negated, .established)
       else (.undetermined, .undetermined)
     | _, _ => (.undetermined, .undetermined)⟩

theorem certificate_split (p : Option Producer) (s : FactStatus) :
    (certificate.expected p s = (.established, .negated) ↔
      (p = some .enterprise ∨ p = some .cooperative) ∧ s = .negated) ∧
    (certificate.expected p s = (.negated, .established) ↔
      p = some .household ∧ s = .negated) ∧
    (certificate.expected p s = (.undetermined, .undetermined) ↔
      p = none ∨ p = some .service ∨ s ≠ .negated) := by
  cases p with
  | none => cases s <;> decide
  | some p => cases p <;> cases s <;> decide

/-- 收购者的收存履行与混装或分装后销售的开证条件。 -/
@[legal_model] def repacking :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 39 "2"
       "从事农产品收购的单位或者个人应当按照规定收取、保存承诺达标合格证或者其他质量安全合格证明，对其收购的农产品进行混装或者分装后销售的，应当按照规定开具承诺达标合格证。"
     methods := [.literal]
     conclusion := "收取与保存均须满足，收存原证明不替代混装或分装后销售时的开证。"
     scopeNote := "限已核定的收购单位或个人及同一批收购产品，适用范围另核。"
     externalFacts := ["收取适格证明、保存该证明、混装、分装、在所核包装环节之后销售。"] },
   fun received kept mixed split sold => (received.and kept, (mixed.or split).and sold)⟩

theorem buyer_iff (r k m d s : FactStatus) :
    repacking.expected r k m d s = (.established, .established) ↔
      (r = .established ∧ k = .established) ∧
      (m = .established ∨ d = .established) ∧ s = .established := by
  simp only [repacking, Prod.mk.injEq, FactStatus.and_eq_established_iff, either]

example : repacking.expected .negated .negated .negated .established .established =
    (.negated, .established) := by decide

/-- 对拟另行抽查的下级农业农村主管部门，核对上级抽查与批次同一性。 -/
@[legal_model] def duplicate :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 47 "3"
       "上级农业农村主管部门监督抽查的同批次农产品，下级农业农村主管部门不得另行重复抽查。"
     methods := [.literal]
     conclusion := "上级监督抽查与同批次缺一不可，批发市场自行抽检不能替代前项。"
     scopeNote := "只判断重复抽查禁令的条件，不等同于复检限制或对其他抽查的授权。"
     externalFacts := ["上级已监督抽查、拟另抽产品与之同批。"] },
   fun prior same => prior.and same⟩

theorem batch_boundary (p b : FactStatus) :
    (duplicate.expected p b = .established ↔ p = .established ∧ b = .established) ∧
    (duplicate.expected p b = .undetermined ↔
      (p = .undetermined ∧ b ≠ .negated) ∨ (b = .undetermined ∧ p ≠ .negated)) := by
  cases p <;> cases b <;> decide

/-- 普通程序按收到结果之日起的工作日计，快检按收到时起的经过秒数计。
外部按已核方法提供相应单位的非负计数，有不足一秒的尾数向上取整。
第一项仅比期限，第二项再看对应主体和异议。 -/
@[legal_model] def application :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 51 "1"
       "农产品生产经营者对监督抽查检测结果有异议的，可以自收到检测结果之日起五个工作日内，向实施农产品质量安全监督抽查的农业农村主管部门或者其上一级农业农村主管部门申请复检。"
     methods := [.literal, .systematic]
     supporting := [⟨activities.reading.source.atPosition 51 "2"
       "采用快速检测方法进行农产品质量安全监督抽查检测，被抽查人对检测结果有异议的，可以自收到检测结果时起四小时内申请复检。",
       .relatedProvision, "快检另定起点、单位和申请人。"⟩]
     conclusion := "快检适用四小时专门期限，其他监督抽查用五个工作日。内含终点。"
     scopeNote := "仅核主体、异议和时间，不判受理机关、实际受理或最终处理。"
     assumptions := ["计数零表示收到时或尚未计入首个工作日。收到前、计数冲突或缺证用空值。"]
     externalFacts := ["是否快检、对应计数、普通程序是否为农产品生产经营者或快检程序是否为被抽查人、是否有异议。"] },
   fun rapid count eligible objects =>
     let timely := match rapid, count with
       | .negated, some days => FactStatus.ofBool (decide (days ≤ 5))
       | .established, some seconds => FactStatus.ofBool (decide (seconds ≤ 14400))
       | _, _ => .undetermined
     (timely, if eligible = .established then objects.and timely else .undetermined)⟩

theorem ordinary_iff (n : Nat) (a o : FactStatus) :
    (application.expected .negated (some n) a o).2 = .established ↔
      a = .established ∧ o = .established ∧ n ≤ 5 := by
  by_cases h : n ≤ 5 <;> cases a <;> cases o <;>
    simp [application, h, FactStatus.ofBool, FactStatus.and]

theorem rapid_iff (n : Nat) (a o : FactStatus) :
    (application.expected .established (some n) a o).2 = .established ↔
      a = .established ∧ o = .established ∧ n ≤ 4 * 60 * 60 := by
  by_cases h : n ≤ 14400 <;> cases a <;> cases o <;>
    simp [application, h, FactStatus.ofBool, FactStatus.and]

theorem application_edges (a o : FactStatus) :
    (application.expected .negated (some 4) a o).1 = .established ∧
    (application.expected .negated (some 5) a o).1 = .established ∧
    (application.expected .negated (some 6) a o).1 = .negated ∧
    (application.expected .established (some 14399) a o).1 = .established ∧
    (application.expected .established (some 14400) a o).1 = .established ∧
    (application.expected .established (some 14401) a o).1 = .negated := by
  cases a <;> cases o <;> decide

theorem unresolved_application (r a o : FactStatus) (n : Option Nat) :
    (application.expected r none a o).1 = .undetermined ∧
    (application.expected .undetermined n a o).1 = .undetermined ∧
    (application.expected r n .negated o).2 = .undetermined ∧
    (application.expected r n .undetermined o).2 = .undetermined := by
  cases r <;> cases n <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- 同一机构、初检快速、复检快速，按此顺序输入。分别按末句独立和承接前句计算禁令。 -/
@[legal_model] def retest :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 51 "2" "复检不得采用快速检测方法。"
     methods := [.literal, .systematic]
     supporting := [⟨activities.reading.source.atPosition 51 "1" "复检机构与初检机构不得为同一机构。",
                     .relatedProvision, "机构分离要求。"⟩,
       ⟨activities.reading.source.atPosition 51 "2"
          "采用快速检测方法进行农产品质量安全监督抽查检测，被抽查人对检测结果有异议的，", .relatedProvision, "本款前句明列快速初检。"⟩,
       ⟨⟨⟨.pending "moa-monitoring" "农产品质量安全监测管理办法", "2022-01-07", 30, "2"⟩,
          "复检不得采用快速检测方法。"⟩, .companionNorm, "2022年修订文本独立规定，支持一般禁用。"⟩]
     conclusion := "第一项按末句无条件限制全部复检。第二项仅测试承接快检前提的读法。同机构均禁止。"
     scopeNote := "第二项只作文本对照，不表示准许快检，不替代配套规定适用审查。"
     externalFacts := ["是否同机构、两次检测各自采用的方法。"] },
   fun same firstFast againFast => (same.or againFast, same.or (firstFast.and againFast))⟩

/-- 将两种文本读法关联同一事实和同一计算。第二种未核定，不作为个案授权。 -/
@[legal_model] def candidates :
    LegalModel (Interpretation.Candidate (FactStatus × FactStatus × FactStatus) ×
      Interpretation.Candidate (FactStatus × FactStatus × FactStatus)) :=
  ⟨{ source := retest.reading.source
     methods := [.literal, .systematic]
     supporting := retest.reading.supporting
     conclusion := "分别考察独立句义与所在款的上下文，保留支持强度差别。"
     scopeNote := "仅比较本法第51条的禁止条件。" },
   ({ id := "independent"
      provisionId := "cn_05_038#art51.2"
      methods := [.literal, .systematic]
      basis := { kind := .statutoryText, sourceTitle := "中华人民共和国农产品质量安全法",
                 scopeNote := "末句未限定初检方法，监测管理办法第30条亦单列禁令。" }
      status := .admissibleOpen
      applies := fun x => x.1 ≠ .undetermined ∧ x.2.2 ≠ .undetermined
      holds := fun x => (retest.expected x.1 x.2.1 x.2.2).1 = .established },
    { id := "context"
      provisionId := "cn_05_038#art51.2"
      methods := [.systematic]
      basis := { kind := .statutoryText, sourceTitle := "中华人民共和国农产品质量安全法",
                 scopeNote := "测试第二款首句的快速初检前提是否延伸至末句。" }
      status := .unverified
      applies := fun x => x.1 ≠ .undetermined ∧ x.2.1 ≠ .undetermined ∧ x.2.2 ≠ .undetermined
      holds := fun x => (retest.expected x.1 x.2.1 x.2.2).2 = .established })⟩

/-- 初检方法缺证时，只有独立句义仍可在其余事实已核的范围内作比较。 -/
theorem comparison_domain (s f r : FactStatus) :
    (candidates.expected.1.applies (s, f, r) ∧ ¬ candidates.expected.2.applies (s, f, r)) ↔
      s ≠ .undetermined ∧ f = .undetermined ∧ r ≠ .undetermined := by
  simp only [candidates]
  cases s <;> cases f <;> cases r <;> decide

theorem retest_bar (s f r : FactStatus) :
    (retest.expected s f r = (.established, .established) ↔
      s = .established ∨ f = .established ∧ r = .established) ∧
    (retest.expected s f r = (.established, .negated) ↔
      s = .negated ∧ f = .negated ∧ r = .established) := by
  cases s <;> cases f <;> cases r <;> decide

/-- 从收到复检样品之日起，到出具报告的工作日计数。 -/
@[legal_model] def report : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 51 "3"
       "复检机构应当自收到复检样品之日起七个工作日内出具检测报告。"
     methods := [.literal]
     conclusion := "从收样而非收到初检结果计，七个工作日内含第七个工作日。"
     scopeNote := "只核已出具报告是否及时。"
     externalFacts := ["外核工作日计数，先后矛盾或未查明用空值。"] },
   fun days => match days with
     | some n => FactStatus.ofBool (decide (n ≤ 7))
     | none => .undetermined⟩

theorem report_iff (days : Option Nat) :
    (report.expected days = .established ↔ ∃ n, days = some n ∧ n ≤ 7) ∧
    (report.expected days = .undetermined ↔ days = none) := by
  cases days with
  | none => simp [report]
  | some n =>
    by_cases h : n ≤ 7 <;> simp [report, FactStatus.ofBool, h]

example : report.expected (some 6) = .established ∧ report.expected (some 7) = .established ∧
    report.expected (some 8) = .negated := by decide

-- 交叉引用较多，独立锁定主条及支持条的顺序，防止改错相邻条号。
example :
    ([zoneBan.reading, retention.reading, inputs.reading, productionTest.reading,
      market.reading, certificate.reading, repacking.reading, duplicate.reading,
      application.reading, retest.reading, report.reading].map fun r =>
        r.source.provision.article :: r.supporting.map fun b => b.source.provision.article) =
    [[21,21], [27,27,27], [29,29], [34,34], [37], [39,39,39], [39], [47],
     [51,51], [51,51,51,30], [51]] := by decide

example : activities.expected.map actionMeaning.expected =
    [[.conduct], [.conduct], [.conduct], [.conduct], [.establish]] := by decide

/-! ## NormVerify 逐条原文—规则机器对照投影（第21、27、29、34、37、39、47、51条） -/

@[legal_model, legal_non_action] inductive SafetyControlRuleClause where
  | art21p1ProposeProhibitedZone
  | art21p2ProhibitedActivities
  | art21p3ZoneManagementRules
  | art27Item1InputRecords
  | art27Item2DiseaseRecords
  | art27Item3HarvestRecords
  | art27p2KeepTwoYears
  | art27p2ForbidFalsification
  | art27p3EncourageOtherRecords
  | art29p1RationalInputUse
  | art29p1ForbidExcessInput
  | art29p2ForbidBannedInputs
  | art34p1MeetQualityStandard
  | art34p2ControlAndNoSale
  | art34p3TechExtensionService
  | art37p1WholesaleSampling
  | art37p1WholesaleStopAndReport
  | art37p2RetailAcceptanceSystem
  | art37p2RetailNoNoncompliantSale
  | art37p3FoodProducerVerifyCert
  | art37p3FoodProducerInspect
  | art39p1IssueComplianceCert
  | art39p1LivestockSpecialRules
  | art39p2CollectKeepCert
  | art39p2RepackIssueCert
  | art39p3WholesaleVerifyCert
  | art39p4DeptGuidanceSupervision
  | art39p5CertManagementRules
  | art47p1RandomInspectionMechanism
  | art47p2EntrustQualifiedLab
  | art47p2NoInspectionFee
  | art47p2PayMarketPriceSampleCap
  | art47p3NoDuplicateInspection
  | art51p1FiveWorkdayRetestRight
  | art51p1DifferentRetestLabBar
  | art51p2FourHourRapidRetestRight
  | art51p2NoRapidRetestMethodBar
  | art51p3SevenWorkdayReportDuty
  | art51p4WrongResultCompensation
  deriving DecidableEq, Repr

@[legal_model] def art21p1Scope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 21) "1"
    "县级以上地方人民政府农业农村主管部门应当会同同级生态环境、自然资源等部门按照保障农产品质量安全的要求，根据农产品品种特性和产地安全调查、监测、评价结果，依照土壤污染防治等法律、法规的规定提出划定特定农产品禁止生产区域的建议，报本级人民政府批准后实施。").literalModel
    "划定特定农产品禁止生产区域建议与批准实施程序。"
    "对应第21条第1款。"
    [.art21p1ProposeProhibitedZone]

@[legal_model] def art21p1Map : LegalModel.EnumerationMapping art21p1Scope :=
  art21p1Scope.mapSingleExplicit
    "县级以上地方人民政府农业农村主管部门应当会同同级生态环境、自然资源等部门按照保障农产品质量安全的要求，根据农产品品种特性和产地安全调查、监测、评价结果，依照土壤污染防治等法律、法规的规定提出划定特定农产品禁止生产区域的建议，报本级人民政府批准后实施"
    [.art21p1ProposeProhibitedZone]

@[norm_projection] def art21p1Proj : LegalModel.EnumerationProjection art21p1Scope :=
  art21p1Map.statement .procedure "县级以上地方人民政府农业农村主管部门"
    (decode := art21p1Map.decodeExact
      "会同同级生态环境、自然资源等部门提出划定特定农产品禁止生产区域的建议，报本级人民政府批准后实施"
      "县级以上地方人民政府农业农村主管部门应当会同同级生态环境、自然资源等部门按照保障农产品质量安全的要求，根据农产品品种特性和产地安全调查、监测、评价结果，依照土壤污染防治等法律、法规的规定提出划定特定农产品禁止生产区域的建议，报本级人民政府批准后实施")
    (prerequisites :=
      ["按照保障农产品质量安全的要求",
       "根据农产品品种特性和产地安全调查、监测、评价结果",
       "依照土壤污染防治等法律、法规的规定"])

@[legal_model] def art21p2Scope : LegalModel (List SafetyControlRuleClause) :=
  ⟨activities.reading, [.art21p2ProhibitedActivities]⟩

@[legal_model] def art21p2Map : LegalModel.EnumerationMapping art21p2Scope :=
  art21p2Scope.mapSingleExplicit "任何单位和个人不得在特定农产品禁止生产区域种植、养殖、捕捞、采集特定农产品和建立特定农产品生产基地" [.art21p2ProhibitedActivities]

@[norm_projection] def art21p2Proj : LegalModel.EnumerationProjection art21p2Scope :=
  art21p2Map.statement .prohibition "任何单位和个人"
    (decode := art21p2Map.decodeWrapped "任何单位和个人不得")

@[legal_model] def art21p3Scope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 21) "3"
    "特定农产品禁止生产区域划定和管理的具体办法由国务院农业农村主管部门商国务院生态环境、自然资源等部门制定。").literalModel
    "特定农产品禁止生产区域划定和管理具体办法制定程序。"
    "对应第21条第3款。"
    [.art21p3ZoneManagementRules]

@[legal_model] def art21p3Map : LegalModel.EnumerationMapping art21p3Scope :=
  art21p3Scope.mapSingleExplicit
    "特定农产品禁止生产区域划定和管理的具体办法由国务院农业农村主管部门商国务院生态环境、自然资源等部门制定"
    [.art21p3ZoneManagementRules]

@[norm_projection] def art21p3Proj : LegalModel.EnumerationProjection art21p3Scope :=
  art21p3Map.statement .procedure "国务院农业农村主管部门"
    (decode := art21p3Map.decodeExact
      "商国务院生态环境、自然资源等部门制定特定农产品禁止生产区域划定和管理的具体办法"
      "特定农产品禁止生产区域划定和管理的具体办法由国务院农业农村主管部门商国务院生态环境、自然资源等部门制定")

@[legal_model] def art27p1LeadScope : LegalModel (List Producer) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 27) "1"
    "农产品生产企业、农民专业合作社、农业社会化服务组织应当建立农产品生产记录，如实记载下列事项：").literalModel
    "三类主体应当建立农产品生产记录并如实记载法定事项。"
    "对应第27条第1款统领句义务。"
    [.enterprise, .cooperative, .service]

@[legal_model] def art27p1LeadMap : LegalModel.EnumerationMapping art27p1LeadScope :=
  art27p1LeadScope.mapAtoms
    [("农产品生产企业", .enterprise),
     ("农民专业合作社", .cooperative),
     ("农业社会化服务组织应当建立农产品生产记录，如实记载下列事项", .service)]

theorem art27p1LeadMap_decode_pinned :
    art27p1LeadMap.decode "农产品生产企业" = some [.enterprise] ∧
    art27p1LeadMap.decode "农民专业合作社" = some [.cooperative] ∧
    art27p1LeadMap.decode "农业社会化服务组织应当建立农产品生产记录，如实记载下列事项" = some [.service] := by
  simp [art27p1LeadMap, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art27p1LeadProj : LegalModel.EnumerationProjection art27p1LeadScope :=
  art27p1LeadMap.statement .duty "农产品生产企业、农民专业合作社、农业社会化服务组织"
    (decode := fun text => do
      guard (text == "建立农产品生产记录，如实记载下列事项：（一）使用农业投入品的名称、来源、用法、用量和使用、停用的日期；（二）动物疫病、农作物病虫害的发生和防治情况；（三）收获、屠宰或者捕捞的日期")
      return art27p1LeadScope.expected)

@[legal_model] def art27Item1Scope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 27) "1.1"
    "（一）使用农业投入品的名称、来源、用法、用量和使用、停用的日期；").literalModel
    "第27条第1款第（一）项记载事项。" "对应第27条第1款第（一）项。" [.art27Item1InputRecords]
@[legal_model] def art27Item1Map : LegalModel.EnumerationMapping art27Item1Scope :=
  art27Item1Scope.mapSingleExplicit "使用农业投入品的名称、来源、用法、用量和使用、停用的日期" [.art27Item1InputRecords]

@[legal_model] def art27Item2Scope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 27) "1.2"
    "（二）动物疫病、农作物病虫害的发生和防治情况；").literalModel
    "第27条第1款第（二）项记载事项。" "对应第27条第1款第（二）项。" [.art27Item2DiseaseRecords]
@[legal_model] def art27Item2Map : LegalModel.EnumerationMapping art27Item2Scope :=
  art27Item2Scope.mapSingleExplicit "动物疫病、农作物病虫害的发生和防治情况" [.art27Item2DiseaseRecords]

@[legal_model] def art27Item3Scope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 27) "1.3"
    "（三）收获、屠宰或者捕捞的日期。").literalModel
    "第27条第1款第（三）项记载事项。" "对应第27条第1款第（三）项。" [.art27Item3HarvestRecords]
@[legal_model] def art27Item3Map : LegalModel.EnumerationMapping art27Item3Scope :=
  art27Item3Scope.mapSingleExplicit "收获、屠宰或者捕捞的日期" [.art27Item3HarvestRecords]

@[legal_model] def art27p2KeepScope : LegalModel (List SafetyControlRuleClause) :=
  ⟨retention.reading, [.art27p2KeepTwoYears]⟩

@[legal_model] def art27p2KeepMap : LegalModel.EnumerationMapping art27p2KeepScope :=
  art27p2KeepScope.mapSingleExplicit "农产品生产记录应当至少保存二年" [.art27p2KeepTwoYears]

@[norm_projection] def art27p2KeepProj : LegalModel.EnumerationProjection art27p2KeepScope :=
  art27p2KeepMap.statement .duty "农产品生产企业、农民专业合作社、农业社会化服务组织"
    (proceduralTiming := some "至少二年")
    (quantityConstraint := some "二年")

@[legal_model] def art27p2BarScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 27) "2"
    "禁止伪造、变造农产品生产记录。").literalModel
    "禁止伪造、变造农产品生产记录。" "对应第27条第2款后句。" [.art27p2ForbidFalsification]

@[legal_model] def art27p2BarMap : LegalModel.EnumerationMapping art27p2BarScope :=
  art27p2BarScope.mapSingleExplicit "禁止伪造、变造农产品生产记录" [.art27p2ForbidFalsification]

@[norm_projection] def art27p2BarProj : LegalModel.EnumerationProjection art27p2BarScope :=
  art27p2BarMap.statement .prohibition "任何单位和个人"

@[legal_model] def art27p3Scope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 27) "3"
    "国家鼓励其他农产品生产者建立农产品生产记录。").literalModel
    "国家鼓励其他农产品生产者建立农产品生产记录。" "对应第27条第3款。" [.art27p3EncourageOtherRecords]

@[legal_model] def art27p3Map : LegalModel.EnumerationMapping art27p3Scope :=
  art27p3Scope.mapSingleExplicit "国家鼓励其他农产品生产者建立农产品生产记录" [.art27p3EncourageOtherRecords]

@[norm_projection] def art27p3Proj : LegalModel.EnumerationProjection art27p3Scope :=
  art27p3Map.statement .purpose "国家"
    (decode := art27p3Map.decodeWrapped "国家")

@[legal_model] def art29p1DutyScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 29) "1"
    "农产品生产经营者应当依照有关法律、行政法规和国家有关强制性标准、国务院农业农村主管部门的规定，科学合理使用农药、兽药、饲料和饲料添加剂、肥料等农业投入品，严格执行农业投入品使用安全间隔期或者休药期的规定；").literalModel
    "科学合理使用农业投入品并严格执行安全间隔期或休药期义务。" "对应第29条第1款前句。" [.art29p1RationalInputUse]

@[legal_model] def art29p1DutyMap : LegalModel.EnumerationMapping art29p1DutyScope :=
  art29p1DutyScope.mapSingleExplicit
    "农产品生产经营者应当依照有关法律、行政法规和国家有关强制性标准、国务院农业农村主管部门的规定，科学合理使用农药、兽药、饲料和饲料添加剂、肥料等农业投入品，严格执行农业投入品使用安全间隔期或者休药期的规定"
    [.art29p1RationalInputUse]

@[norm_projection] def art29p1DutyProj : LegalModel.EnumerationProjection art29p1DutyScope :=
  art29p1DutyMap.statement .duty "农产品生产经营者"
    (decode := art29p1DutyMap.decodeWrapped "农产品生产经营者应当")

@[legal_model] def art29p1BarScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 29) "1"
    "不得超范围、超剂量使用农业投入品危及农产品质量安全。").literalModel
    "禁止超范围、超剂量使用农业投入品危及农产品质量安全。" "对应第29条第1款后句。" [.art29p1ForbidExcessInput]

@[legal_model] def art29p1BarMap : LegalModel.EnumerationMapping art29p1BarScope :=
  art29p1BarScope.mapSingleExplicit "不得超范围、超剂量使用农业投入品危及农产品质量安全" [.art29p1ForbidExcessInput]

@[norm_projection] def art29p1BarProj : LegalModel.EnumerationProjection art29p1BarScope :=
  art29p1BarMap.statement .prohibition "农产品生产经营者"

@[legal_model] def art29p2Scope : LegalModel (List SafetyControlRuleClause) :=
  ⟨inputs.reading, [.art29p2ForbidBannedInputs]⟩

@[legal_model] def art29p2Map : LegalModel.EnumerationMapping art29p2Scope :=
  art29p2Scope.mapSingleExplicit "禁止在农产品生产经营过程中使用国家禁止使用的农业投入品以及其他有毒有害物质" [.art29p2ForbidBannedInputs]

@[norm_projection] def art29p2Proj : LegalModel.EnumerationProjection art29p2Scope :=
  art29p2Map.statement .prohibition "任何单位和个人"

@[legal_model] def art34p1Scope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 34) "1"
    "销售的农产品应当符合农产品质量安全标准。").literalModel
    "销售的农产品应当符合农产品质量安全标准。" "对应第34条第1款。" [.art34p1MeetQualityStandard]

@[legal_model] def art34p1Map : LegalModel.EnumerationMapping art34p1Scope :=
  art34p1Scope.mapSingleExplicit "销售的农产品应当符合农产品质量安全标准" [.art34p1MeetQualityStandard]

@[norm_projection] def art34p1Proj : LegalModel.EnumerationProjection art34p1Scope :=
  art34p1Map.statement .duty "销售者"

@[legal_model] def art34p2TestScope : LegalModel (List Producer) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 34) "2"
    "农产品生产企业、农民专业合作社应当根据质量安全控制要求自行或者委托检测机构对农产品质量安全进行检测；").literalModel
    "农产品生产企业、农民专业合作社自行或者委托检测义务。" "对应第34条第2款前句。" [.enterprise, .cooperative]

@[legal_model] def art34p2TestMap : LegalModel.EnumerationMapping art34p2TestScope :=
  art34p2TestScope.mapAtoms
    [("农产品生产企业", .enterprise),
     ("农民专业合作社应当根据质量安全控制要求自行或者委托检测机构对农产品质量安全进行检测", .cooperative)]

theorem art34p2TestMap_decode_pinned :
    art34p2TestMap.decode "农产品生产企业" = some [.enterprise] ∧
    art34p2TestMap.decode "农民专业合作社应当根据质量安全控制要求自行或者委托检测机构对农产品质量安全进行检测" = some [.cooperative] := by
  simp [art34p2TestMap, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art34p2TestProj : LegalModel.EnumerationProjection art34p2TestScope :=
  art34p2TestMap.statement .duty "农产品生产企业、农民专业合作社"
    (decode := fun text => do
      guard (text == "根据质量安全控制要求自行或者委托检测机构对农产品质量安全进行检测")
      return art34p2TestScope.expected)

@[legal_model] def art34p2CtrlScope : LegalModel (List SafetyControlRuleClause) :=
  ⟨productionTest.reading, [.art34p2ControlAndNoSale]⟩

@[legal_model] def art34p2CtrlMap : LegalModel.EnumerationMapping art34p2CtrlScope :=
  art34p2CtrlScope.mapSingleExplicit "经检测不符合农产品质量安全标准的农产品，应当及时采取管控措施，且不得销售" [.art34p2ControlAndNoSale]

@[norm_projection] def art34p2CtrlProj : LegalModel.EnumerationProjection art34p2CtrlScope :=
  art34p2CtrlMap.statement .duty "农产品生产企业、农民专业合作社"
    (prerequisites := ["经检测不符合农产品质量安全标准"])

@[legal_model] def art34p3Scope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 34) "3"
    "农业技术推广等机构应当为农户等农产品生产经营者提供农产品检测技术服务。").literalModel
    "农业技术推广等机构提供检测技术服务义务。" "对应第34条第3款。" [.art34p3TechExtensionService]

@[legal_model] def art34p3Map : LegalModel.EnumerationMapping art34p3Scope :=
  art34p3Scope.mapSingleExplicit "农业技术推广等机构应当为农户等农产品生产经营者提供农产品检测技术服务" [.art34p3TechExtensionService]

@[norm_projection] def art34p3Proj : LegalModel.EnumerationProjection art34p3Scope :=
  art34p3Map.statement .duty "农业技术推广等机构"
    (decode := art34p3Map.decodeWrapped "农业技术推广等机构应当")

@[legal_model] def art37p1SampScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 37) "1"
    "农产品批发市场应当按照规定设立或者委托检测机构，对进场销售的农产品质量安全状况进行抽查检测").literalModel
    "批发市场设立或委托检测机构抽查检测义务。" "对应第37条第1款前句。" [.art37p1WholesaleSampling]

@[legal_model] def art37p1SampMap : LegalModel.EnumerationMapping art37p1SampScope :=
  art37p1SampScope.mapSingleExplicit "农产品批发市场应当按照规定设立或者委托检测机构，对进场销售的农产品质量安全状况进行抽查检测" [.art37p1WholesaleSampling]

@[norm_projection] def art37p1SampProj : LegalModel.EnumerationProjection art37p1SampScope :=
  art37p1SampMap.statement .duty "农产品批发市场"
    (decode := art37p1SampMap.decodeWrapped "农产品批发市场应当")

@[legal_model] def art37p1StopScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 37) "1"
    "发现不符合农产品质量安全标准的，应当要求销售者立即停止销售，并向所在地市场监督管理、农业农村等部门报告。").literalModel
    "发现不达标要求立即停售并报告义务。" "对应第37条第1款后句。" [.art37p1WholesaleStopAndReport]

@[legal_model] def art37p1StopMap : LegalModel.EnumerationMapping art37p1StopScope :=
  art37p1StopScope.mapSingleExplicit "发现不符合农产品质量安全标准的，应当要求销售者立即停止销售，并向所在地市场监督管理、农业农村等部门报告"
  [.art37p1WholesaleStopAndReport]

@[norm_projection] def art37p1StopProj : LegalModel.EnumerationProjection art37p1StopScope :=
  art37p1StopMap.statement .duty "农产品批发市场"
    (decode := art37p1StopMap.decodeWrapped "发现不符合农产品质量安全标准的，应当")
    (prerequisites := ["发现不符合农产品质量安全标准的"])

@[legal_model] def art37p2SysScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 37) "2"
    "农产品销售企业对其销售的农产品，应当建立健全进货检查验收制度").literalModel
    "农产品销售企业建立健全进货检查验收制度义务。" "对应第37条第2款前句。" [.art37p2RetailAcceptanceSystem]

@[legal_model] def art37p2SysMap : LegalModel.EnumerationMapping art37p2SysScope :=
  art37p2SysScope.mapSingleExplicit "农产品销售企业对其销售的农产品，应当建立健全进货检查验收制度" [.art37p2RetailAcceptanceSystem]

@[norm_projection] def art37p2SysProj : LegalModel.EnumerationProjection art37p2SysScope :=
  art37p2SysMap.statement .duty "农产品销售企业"
    (decode := art37p2SysMap.decodeWrapped "农产品销售企业对其销售的农产品，应当")

@[legal_model] def art37p2BarScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 37) "2"
    "经查验不符合农产品质量安全标准的，不得销售。").literalModel
    "经查验不达标农产品不得销售禁令。" "对应第37条第2款后句。" [.art37p2RetailNoNoncompliantSale]

@[legal_model] def art37p2BarMap : LegalModel.EnumerationMapping art37p2BarScope :=
  art37p2BarScope.mapSingleExplicit "经查验不符合农产品质量安全标准的，不得销售" [.art37p2RetailNoNoncompliantSale]

@[norm_projection] def art37p2BarProj : LegalModel.EnumerationProjection art37p2BarScope :=
  art37p2BarMap.statement .prohibition "农产品销售企业"
    (decode := art37p2BarMap.decodeWrapped "经查验不符合农产品质量安全标准的，")
    (prerequisites := ["经查验不符合农产品质量安全标准的"])

@[legal_model] def art37p3VerScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 37) "3"
    "食品生产者采购农产品等食品原料，应当依照《中华人民共和国食品安全法》的规定查验许可证和合格证明").literalModel
    "食品生产者采购农产品原料查验许可证和合格证明义务。" "对应第37条第3款前句。" [.art37p3FoodProducerVerifyCert]

@[legal_model] def art37p3VerMap : LegalModel.EnumerationMapping art37p3VerScope :=
  art37p3VerScope.mapSingleExplicit "食品生产者采购农产品等食品原料，应当依照《中华人民共和国食品安全法》的规定查验许可证和合格证明" [.art37p3FoodProducerVerifyCert]

@[norm_projection] def art37p3VerProj : LegalModel.EnumerationProjection art37p3VerScope :=
  art37p3VerMap.statement .duty "食品生产者"
    (decode := art37p3VerMap.decodeWrapped "食品生产者采购农产品等食品原料，应当依照《中华人民共和国食品安全法》的规定")
    (prerequisites := ["采购农产品等食品原料"])

@[legal_model] def art37p3InspScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 37) "3"
    "对无法提供合格证明的，应当按照规定进行检验。").literalModel
    "无法提供合格证明时按规定检验义务。" "对应第37条第3款后句。" [.art37p3FoodProducerInspect]

@[legal_model] def art37p3InspMap : LegalModel.EnumerationMapping art37p3InspScope :=
  art37p3InspScope.mapSingleExplicit "对无法提供合格证明的，应当按照规定进行检验" [.art37p3FoodProducerInspect]

@[norm_projection] def art37p3InspProj : LegalModel.EnumerationProjection art37p3InspScope :=
  art37p3InspMap.statement .duty "食品生产者"
    (decode := art37p3InspMap.decodeWrapped "对无法提供合格证明的，应当")
    (prerequisites := ["对无法提供合格证明的"])

@[legal_model] def art39p1StdScope : LegalModel (List Producer) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 39) "1"
    "农产品生产企业、农民专业合作社应当执行法律、法规的规定和国家有关强制性标准，保证其销售的农产品符合农产品质量安全标准").literalModel
    "生产企业与合作社执行法规强标保证农产品达标义务。" "对应第39条第1款第1句前半。" [.enterprise, .cooperative]

@[legal_model] def art39p1StdMap : LegalModel.EnumerationMapping art39p1StdScope :=
  art39p1StdScope.mapAtoms
    [("农产品生产企业", .enterprise),
     ("农民专业合作社应当执行法律、法规的规定和国家有关强制性标准，保证其销售的农产品符合农产品质量安全标准", .cooperative)]

theorem art39p1StdMap_decode_pinned :
    art39p1StdMap.decode "农产品生产企业" = some [.enterprise] ∧
    art39p1StdMap.decode "农民专业合作社应当执行法律、法规的规定和国家有关强制性标准，保证其销售的农产品符合农产品质量安全标准" = some [.cooperative] := by
  simp [art39p1StdMap, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art39p1StdProj : LegalModel.EnumerationProjection art39p1StdScope :=
  art39p1StdMap.statement .duty "农产品生产企业、农民专业合作社"
    (decode := fun text => do
      guard (text == "执行法律、法规的规定和国家有关强制性标准，保证其销售的农产品符合农产品质量安全标准")
      return art39p1StdScope.expected)

@[legal_model] def art39p1CertScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 39) "1"
    "并根据质量安全控制、检测结果等开具承诺达标合格证，承诺不使用禁用的农药、兽药及其他化合物且使用的常规农药、兽药残留不超标等。").literalModel
    "开具承诺达标合格证及承诺内容义务。" "对应第39条第1款第1句后半。" [.art39p1IssueComplianceCert]

@[legal_model] def art39p1CertMap : LegalModel.EnumerationMapping art39p1CertScope :=
  art39p1CertScope.mapSingleExplicit
    "并根据质量安全控制、检测结果等开具承诺达标合格证，承诺不使用禁用的农药、兽药及其他化合物且使用的常规农药、兽药残留不超标等"
    [.art39p1IssueComplianceCert]

@[norm_projection] def art39p1CertProj : LegalModel.EnumerationProjection art39p1CertScope :=
  art39p1CertMap.statement .duty "农产品生产企业、农民专业合作社"
    (decode := art39p1CertMap.decodeWrapped "并")

@[legal_model] def art39p1HouseScope : LegalModel (List Producer) :=
  ⟨encouraged.reading, [.household]⟩

@[legal_model] def art39p1HouseMap : LegalModel.EnumerationMapping art39p1HouseScope :=
  art39p1HouseScope.mapSingleExplicit "鼓励和支持农户销售农产品时开具承诺达标合格证" [.household]

@[norm_projection] def art39p1HouseProj : LegalModel.EnumerationProjection art39p1HouseScope :=
  art39p1HouseMap.statement .permission "农户"
    (decode := art39p1HouseMap.decodeWrapped "鼓励和支持农户")

@[legal_model] def art39p1SpecScope : LegalModel (List SafetyControlRuleClause) :=
  ⟨certificate.reading, [.art39p1LivestockSpecialRules]⟩

@[legal_model] def art39p1SpecMap : LegalModel.EnumerationMapping art39p1SpecScope :=
  art39p1SpecScope.mapSingleExplicit "法律、行政法规对畜禽产品的质量安全合格证明有特别规定的，应当遵守其规定" [.art39p1LivestockSpecialRules]

@[norm_projection] def art39p1SpecProj : LegalModel.EnumerationProjection art39p1SpecScope :=
  art39p1SpecMap.statement .duty "农产品生产企业、农民专业合作社"
    (decode := art39p1SpecMap.decodeExact
      "遵守法律、行政法规对畜禽产品的质量安全合格证明的特别规定"
      "法律、行政法规对畜禽产品的质量安全合格证明有特别规定的，应当遵守其规定")
    (prerequisites := ["法律、行政法规对畜禽产品的质量安全合格证明有特别规定的"])

@[legal_model] def art39p2CollectScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 39) "2"
    "从事农产品收购的单位或者个人应当按照规定收取、保存承诺达标合格证或者其他质量安全合格证明").literalModel
    "收购者收取、保存合格证明义务。" "对应第39条第2款前句。" [.art39p2CollectKeepCert]

@[legal_model] def art39p2CollectMap : LegalModel.EnumerationMapping art39p2CollectScope :=
  art39p2CollectScope.mapSingleExplicit "从事农产品收购的单位或者个人应当按照规定收取、保存承诺达标合格证或者其他质量安全合格证明" [.art39p2CollectKeepCert]

@[norm_projection] def art39p2CollectProj : LegalModel.EnumerationProjection art39p2CollectScope :=
  art39p2CollectMap.statement .duty "从事农产品收购的单位或者个人"
    (decode := art39p2CollectMap.decodeWrapped "从事农产品收购的单位或者个人应当")

@[legal_model] def art39p2RepackScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 39) "2"
    "对其收购的农产品进行混装或者分装后销售的，应当按照规定开具承诺达标合格证。").literalModel
    "收购者混装或分装后销售开具承诺达标合格证义务。" "对应第39条第2款后句。" [.art39p2RepackIssueCert]

@[legal_model] def art39p2RepackMap : LegalModel.EnumerationMapping art39p2RepackScope :=
  art39p2RepackScope.mapSingleExplicit "对其收购的农产品进行混装或者分装后销售的，应当按照规定开具承诺达标合格证" [.art39p2RepackIssueCert]

@[norm_projection] def art39p2RepackProj : LegalModel.EnumerationProjection art39p2RepackScope :=
  art39p2RepackMap.statement .duty "从事农产品收购的单位或者个人"
    (decode := art39p2RepackMap.decodeWrapped "对其收购的农产品进行混装或者分装后销售的，应当")
    (prerequisites := ["对其收购的农产品进行混装或者分装后销售的"])

@[legal_model] def art39p3Scope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 39) "3"
    "农产品批发市场应当建立健全农产品承诺达标合格证查验等制度。").literalModel
    "批发市场建立健全承诺达标合格证查验制度义务。" "对应第39条第3款。" [.art39p3WholesaleVerifyCert]

@[legal_model] def art39p3Map : LegalModel.EnumerationMapping art39p3Scope :=
  art39p3Scope.mapSingleExplicit "农产品批发市场应当建立健全农产品承诺达标合格证查验等制度" [.art39p3WholesaleVerifyCert]

@[norm_projection] def art39p3Proj : LegalModel.EnumerationProjection art39p3Scope :=
  art39p3Map.statement .duty "农产品批发市场"
    (decode := art39p3Map.decodeWrapped "农产品批发市场应当")

@[legal_model] def art39p4Scope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 39) "4"
    "县级以上人民政府农业农村主管部门应当做好承诺达标合格证有关工作的指导服务，加强日常监督检查。").literalModel
    "农业农村主管部门指导服务与日常监督检查义务。" "对应第39条第4款。" [.art39p4DeptGuidanceSupervision]

@[legal_model] def art39p4Map : LegalModel.EnumerationMapping art39p4Scope :=
  art39p4Scope.mapSingleExplicit "县级以上人民政府农业农村主管部门应当做好承诺达标合格证有关工作的指导服务，加强日常监督检查" [.art39p4DeptGuidanceSupervision]

@[norm_projection] def art39p4Proj : LegalModel.EnumerationProjection art39p4Scope :=
  art39p4Map.statement .duty "县级以上人民政府农业农村主管部门"
    (decode := art39p4Map.decodeWrapped "县级以上人民政府农业农村主管部门应当")

@[legal_model] def art39p5Scope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 39) "5"
    "农产品质量安全承诺达标合格证管理办法由国务院农业农村主管部门会同国务院有关部门制定。").literalModel
    "承诺达标合格证管理办法制定程序。" "对应第39条第5款。" [.art39p5CertManagementRules]

@[legal_model] def art39p5Map : LegalModel.EnumerationMapping art39p5Scope :=
  art39p5Scope.mapSingleExplicit "农产品质量安全承诺达标合格证管理办法由国务院农业农村主管部门会同国务院有关部门制定" [.art39p5CertManagementRules]

@[norm_projection] def art39p5Proj : LegalModel.EnumerationProjection art39p5Scope :=
  art39p5Map.statement .procedure "国务院农业农村主管部门会同国务院有关部门"
    (decode := art39p5Map.decodeExact
      "制定农产品质量安全承诺达标合格证管理办法"
      "农产品质量安全承诺达标合格证管理办法由国务院农业农村主管部门会同国务院有关部门制定")

@[legal_model] def art47p1Scope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 47) "1"
    "县级以上人民政府农业农村主管部门应当建立健全随机抽查机制，按照监督抽查计划，组织开展农产品质量安全监督抽查。").literalModel
    "建立健全随机抽查机制并组织开展监督抽查义务。" "对应第47条第1款。" [.art47p1RandomInspectionMechanism]

@[legal_model] def art47p1Map : LegalModel.EnumerationMapping art47p1Scope :=
  art47p1Scope.mapSingleExplicit "县级以上人民政府农业农村主管部门应当建立健全随机抽查机制，按照监督抽查计划，组织开展农产品质量安全监督抽查"
  [.art47p1RandomInspectionMechanism]

@[norm_projection] def art47p1Proj : LegalModel.EnumerationProjection art47p1Scope :=
  art47p1Map.statement .duty "县级以上人民政府农业农村主管部门"
    (decode := art47p1Map.decodeWrapped "县级以上人民政府农业农村主管部门应当")

@[legal_model] def art47p2LabScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 47) "2"
    "农产品质量安全监督抽查检测应当委托符合本法规定条件的农产品质量安全检测机构进行。").literalModel
    "监督抽查检测委托符合条件检测机构义务。" "对应第47条第2款第1句。" [.art47p2EntrustQualifiedLab]

@[legal_model] def art47p2LabMap : LegalModel.EnumerationMapping art47p2LabScope :=
  art47p2LabScope.mapSingleExplicit "农产品质量安全监督抽查检测应当委托符合本法规定条件的农产品质量安全检测机构进行" [.art47p2EntrustQualifiedLab]

@[norm_projection] def art47p2LabProj : LegalModel.EnumerationProjection art47p2LabScope :=
  art47p2LabMap.statement .duty "县级以上人民政府农业农村主管部门"
    (decode := art47p2LabMap.decodeExact
      "委托符合本法规定条件的农产品质量安全检测机构进行监督抽查检测"
      "农产品质量安全监督抽查检测应当委托符合本法规定条件的农产品质量安全检测机构进行")

@[legal_model] def art47p2FeeScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 47) "2"
    "监督抽查不得向被抽查人收取费用").literalModel
    "监督抽查不得向被抽查人收取费用禁令。" "对应第47条第2款第2句前半。" [.art47p2NoInspectionFee]

@[legal_model] def art47p2FeeMap : LegalModel.EnumerationMapping art47p2FeeScope :=
  art47p2FeeScope.mapSingleExplicit "监督抽查不得向被抽查人收取费用" [.art47p2NoInspectionFee]

@[norm_projection] def art47p2FeeProj : LegalModel.EnumerationProjection art47p2FeeScope :=
  art47p2FeeMap.statement .prohibition "监督抽查部门"
    (decode := art47p2FeeMap.decodeWrapped "监督抽查不得")

@[legal_model] def art47p2SampleScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 47) "2"
    "抽取的样品应当按照市场价格支付费用，并不得超过国务院农业农村主管部门规定的数量。").literalModel
    "抽样按市场价付费且不超规定数量义务。" "对应第47条第2款第2句后半。" [.art47p2PayMarketPriceSampleCap]

@[legal_model] def art47p2SampleMap : LegalModel.EnumerationMapping art47p2SampleScope :=
  art47p2SampleScope.mapSingleExplicit "抽取的样品应当按照市场价格支付费用，并不得超过国务院农业农村主管部门规定的数量" [.art47p2PayMarketPriceSampleCap]

@[norm_projection] def art47p2SampleProj : LegalModel.EnumerationProjection art47p2SampleScope :=
  art47p2SampleMap.statement .duty "监督抽查部门"
    (decode := art47p2SampleMap.decodeWrapped "抽取的样品应当")
    (quantityConstraint := some "按照市场价格支付费用；不得超过国务院农业农村主管部门规定的数量")

@[legal_model] def art47p3Scope : LegalModel (List SafetyControlRuleClause) :=
  ⟨duplicate.reading, [.art47p3NoDuplicateInspection]⟩

@[legal_model] def art47p3Map : LegalModel.EnumerationMapping art47p3Scope :=
  art47p3Scope.mapSingleExplicit "上级农业农村主管部门监督抽查的同批次农产品，下级农业农村主管部门不得另行重复抽查" [.art47p3NoDuplicateInspection]

@[norm_projection] def art47p3Proj : LegalModel.EnumerationProjection art47p3Scope :=
  art47p3Map.statement .prohibition "下级农业农村主管部门"
    (decode := art47p3Map.decodeWrapped "上级农业农村主管部门监督抽查的同批次农产品，下级农业农村主管部门不得")
    (prerequisites := ["上级农业农村主管部门监督抽查的同批次农产品"])

@[legal_model] def art51p1RightScope : LegalModel (List SafetyControlRuleClause) :=
  ⟨application.reading, [.art51p1FiveWorkdayRetestRight]⟩

@[legal_model] def art51p1RightMap : LegalModel.EnumerationMapping art51p1RightScope :=
  art51p1RightScope.mapSingleExplicit
    "农产品生产经营者对监督抽查检测结果有异议的，可以自收到检测结果之日起五个工作日内，向实施农产品质量安全监督抽查的农业农村主管部门或者其上一级农业农村主管部门申请复检"
    [.art51p1FiveWorkdayRetestRight]

@[norm_projection] def art51p1RightProj : LegalModel.EnumerationProjection art51p1RightScope :=
  art51p1RightMap.statement .right "农产品生产经营者"
    (decode := art51p1RightMap.decodeWrapped "农产品生产经营者对监督抽查检测结果有异议的，")
    (prerequisites := ["对监督抽查检测结果有异议"])
    (proceduralTiming := some "自收到检测结果之日起五个工作日内")
    (quantityConstraint := some "五个工作日")

@[legal_model] def art51p1LabScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 51) "1"
    "复检机构与初检机构不得为同一机构。").literalModel
    "复检机构与初检机构不得为同一机构禁令。" "对应第51条第1款后句。" [.art51p1DifferentRetestLabBar]

@[legal_model] def art51p1LabMap : LegalModel.EnumerationMapping art51p1LabScope :=
  art51p1LabScope.mapSingleExplicit "复检机构与初检机构不得为同一机构" [.art51p1DifferentRetestLabBar]

@[norm_projection] def art51p1LabProj : LegalModel.EnumerationProjection art51p1LabScope :=
  art51p1LabMap.statement .prohibition "复检机构"

@[legal_model] def art51p2RightScope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 51) "2"
    "采用快速检测方法进行农产品质量安全监督抽查检测，被抽查人对检测结果有异议的，可以自收到检测结果时起四小时内申请复检。").literalModel
    "快检结果四小时内申请复检权利。" "对应第51条第2款前句。" [.art51p2FourHourRapidRetestRight]

@[legal_model] def art51p2RightMap : LegalModel.EnumerationMapping art51p2RightScope :=
  art51p2RightScope.mapSingleExplicit
    "采用快速检测方法进行农产品质量安全监督抽查检测，被抽查人对检测结果有异议的，可以自收到检测结果时起四小时内申请复检"
    [.art51p2FourHourRapidRetestRight]

@[norm_projection] def art51p2RightProj : LegalModel.EnumerationProjection art51p2RightScope :=
  art51p2RightMap.statement .right "被抽查人"
    (decode := art51p2RightMap.decodeWrapped "采用快速检测方法进行农产品质量安全监督抽查检测，被抽查人对检测结果有异议的，")
    (prerequisites := ["采用快速检测方法进行农产品质量安全监督抽查检测", "对检测结果有异议"])
    (proceduralTiming := some "自收到检测结果时起四小时内")
    (quantityConstraint := some "四小时")

@[legal_model] def art51p2BarScope : LegalModel (List SafetyControlRuleClause) :=
  ⟨retest.reading, [.art51p2NoRapidRetestMethodBar]⟩

@[legal_model] def art51p2BarMap : LegalModel.EnumerationMapping art51p2BarScope :=
  art51p2BarScope.mapSingleExplicit "复检不得采用快速检测方法" [.art51p2NoRapidRetestMethodBar]

@[norm_projection] def art51p2BarProj : LegalModel.EnumerationProjection art51p2BarScope :=
  art51p2BarMap.statement .prohibition "复检机构"

@[legal_model] def art51p3Scope : LegalModel (List SafetyControlRuleClause) :=
  ⟨report.reading, [.art51p3SevenWorkdayReportDuty]⟩

@[legal_model] def art51p3Map : LegalModel.EnumerationMapping art51p3Scope :=
  art51p3Scope.mapSingleExplicit "复检机构应当自收到复检样品之日起七个工作日内出具检测报告" [.art51p3SevenWorkdayReportDuty]

@[norm_projection] def art51p3Proj : LegalModel.EnumerationProjection art51p3Scope :=
  art51p3Map.statement .duty "复检机构"
    (decode := art51p3Map.decodeWrapped "复检机构")
    (proceduralTiming := some "自收到复检样品之日起七个工作日内")
    (quantityConstraint := some "七个工作日")

@[legal_model] def art51p4Scope : LegalModel (List SafetyControlRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 51) "4"
    "因检测结果错误给当事人造成损害的，依法承担赔偿责任。").literalModel
    "检测结果错误致损依法赔偿责任。" "对应第51条第4款。" [.art51p4WrongResultCompensation]

@[legal_model] def art51p4Map : LegalModel.EnumerationMapping art51p4Scope :=
  art51p4Scope.mapSingleExplicit "因检测结果错误给当事人造成损害的，依法承担赔偿责任" [.art51p4WrongResultCompensation]

@[norm_projection] def art51p4Proj : LegalModel.EnumerationProjection art51p4Scope :=
  art51p4Map.statement .penalty "检测机构"
    (prerequisites := ["检测结果错误给当事人造成损害"])

end CnLaw.Semantics.AgriProductQuality.SafetyControls
