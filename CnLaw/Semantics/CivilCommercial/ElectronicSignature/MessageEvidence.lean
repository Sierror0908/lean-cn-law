import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第9至12条的事实待核情形
2019-04-23 修正施行。https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_4ed0e4a46946479c90a9e0f2c76a11ef.html

对同一份适用本法的数据电文，逐事项查明有无有效特别约定。
既有 DataMessage 模块处理事实已核定时的归属、确认、系统日志及地点。
这里检验缺证时能否取用默认依据，避免把尚未查明当作不存在。
-/
namespace CnLaw.Semantics.ElectronicSignature.MessageEvidence
open CnLaw CnLaw.Organization

/-- 依次输入另有约定的事实、依约结果、第1款三种情形的综合核定结果。
后两项是条件分支内的结果，不是对约定存在与否的第二次认定。 -/
@[legal_model] def attribution : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 9, "2"⟩,
       "当事人对前款规定的事项另有约定的，从其约定。"⟩
     supporting := [⟨⟨⟨.registered "cn_03_019", "2019-04-23", 9, "1"⟩,
       "数据电文有下列情形之一的，视为发件人发送："⟩, .relatedProvision, "无约定时核查三项择一。"⟩]
     methods := [.literal]
     conclusion := "已知有约定而约定内容不清，不能直接回用法定归属。"
     assumptions := ["约定有无不明时，保留依据待核状态。"]
     scopeNote := "核验可据哪一规则认定发送，不判断实际发送人。"
     externalFacts := ["有无约定、依约结论、授权或自动发送或按认可方法验证相符的综合结果。"] },
   fun agreed contractual statutory =>
     match agreed with
     | .established => contractual
     | .negated => statutory
     | .undetermined => .undetermined⟩

theorem unresolved_attribution (s c : FactStatus) :
    attribution.expected .undetermined c s = .undetermined ∧
    attribution.expected .established .undetermined s = .undetermined ∧
    attribution.expected .negated c s = s ∧
    attribution.expected .established c s = c := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 前三项分别为法律、行政法规、当事人约定的要求，末项为发件人是否已收到收件人的确认。
输出为确认义务和本句视为收到的依据是否具备。 -/
@[legal_model] def acknowledgement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 10, "1"⟩,
       "法律、行政法规规定或者当事人约定数据电文需要确认收讫的，应当确认收讫。发件人收到收件人的收讫确认时，数据电文视为已经收到。"⟩
     methods := [.literal]
     conclusion := "任一依据可触发义务。第二句单列收到确认这一事实，不从义务成立推定确认到达。"
     scopeNote := "按同一核验时点分列两句，不以第二句未获证实反推尚未收到电文。"
     externalFacts := ["三种要求各自是否成立、发件人是否收到对应确认。"] },
   fun law regulation agreement reached => (law.or (regulation.or agreement), reached)⟩

theorem obligation_without_confirmation (r a : FactStatus) :
    acknowledgement.expected .established r a .undetermined = (.established, .undetermined) ∧
    acknowledgement.expected r .established a .negated = (.established, .negated) ∧
    acknowledgement.expected r a .established .undetermined = (.established, .undetermined) ∧
    acknowledgement.expected .negated .undetermined .negated .established =
      (.undetermined, .established) := by
  cases r <;> cases a <;> decide

/-- 优先依据的三种证据状态。外层缺值为待核，内层缺值为确定不存在，
双层有值为已核定适用且已知其结果。存在但结果不明也填外层缺值。 -/
@[legal_auxiliary "按嵌套可选值选择数据，只有明确空值才使用备用值"]
private def selectKnown (preferred : Option (Option Nat)) (fallback : Option Nat) : Option Nat :=
  match preferred with
  | none => none
  | some none => fallback
  | some (some n) => some n

/-- 依次为接收时间约定、指定系统及其进入时间、任何系统首次进入时间。
时间为同一时基的非负整数刻度。指定系统的进入不可能早于任何系统首次进入。
存在这种矛盾时仅停止采用默认日志，不否定独立的约定时间。 -/
@[legal_model] def receiptTime :
    LegalModel (Option (Option Nat) → Option (Option Nat) → Option Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 11, "3"⟩,
       "当事人对数据电文的发送时间、接收时间另有约定的，从其约定。"⟩
     supporting := [⟨⟨⟨.registered "cn_03_019", "2019-04-23", 11, "2"⟩,
       "收件人指定特定系统接收数据电文的，数据电文进入该特定系统的时间，视为该数据电文的接收时间；未指定特定系统的，数据电文进入收件人的任何系统的首次时间，视为该数据电文的接收时间。"⟩,
       .relatedProvision, "无约定时区分指定与未指定。"⟩]
     methods := [.literal]
     conclusion := "只有明确无接收时间约定且未指定系统才取任一系统首次时间。"
     scopeNote := "仅查接收时间。约定、指定情况或所需时间未核定时不猜测。"
     assumptions := ["比较同一电文，指定系统属于此处收件人系统集合。日志次序冲突出于证据一致性考虑返回待核。"]
     externalFacts := ["接收时间约定、是否指定系统以及各项进入时间。"] },
   fun agreed designated first =>
     selectKnown agreed (match designated, first with
       | some (some d), some f => if d < f then none else some d
       | _, _ => selectKnown designated first)⟩

theorem receipt_pending_iff (a s : Option (Option Nat)) (f : Option Nat) :
    receiptTime.expected a s f = none ↔ a = none ∨
      (a = some none ∧ (s = none ∨ (s = some none ∧ f = none) ∨
        ∃ d t, s = some (some d) ∧ f = some t ∧ d < t)) := by
  rcases a with _ | (_ | a) <;> rcases s with _ | (_ | s) <;> cases f <;>
    simp [receiptTime, selectKnown]

theorem receipt_boundary (t : Nat) :
    receiptTime.expected (some none) (some (some t)) (some t) = some t ∧
    receiptTime.expected (some none) (some (some t)) (some (t+1)) = none ∧
    receiptTime.expected (some none) (some (some (t+1))) (some t) = some (t+1) ∧
    receiptTime.expected (some none) (some none) (some t) = some t := by
  simp [receiptTime, selectKnown]

/-- 收发双方分别调用。输入为该方的地点约定、主营业地、经常居住地，地点用编号表示。 -/
@[legal_model] def location :
    LegalModel (Option (Option Nat) → Option (Option Nat) → Option Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 12, "2"⟩,
       "当事人对数据电文的发送地点、接收地点另有约定的，从其约定。"⟩
     supporting := [⟨⟨⟨.registered "cn_03_019", "2019-04-23", 12, "1"⟩,
       "发件人的主营业地为数据电文的发送地点，收件人的主营业地为数据电文的接收地点。没有主营业地的，其经常居住地为发送或者接收地点。"⟩,
       .relatedProvision, "经常居住地须在没有主营业地时使用。"⟩]
     methods := [.literal]
     conclusion := "约定优先，只有确认没有主营业地时才可依默认规则使用经常居住地。"
     scopeNote := "不预设任何主体一定具有经常居住地。"
     externalFacts := ["适用约定与约定地点、主营业地有无及位置、经常居住地能否确定。"] },
   fun agreed primary habitual => selectKnown agreed (selectKnown primary habitual)⟩

theorem location_pending_iff (a p : Option (Option Nat)) (h : Option Nat) :
    location.expected a p h = none ↔
      a = none ∨ (a = some none ∧ (p = none ∨ (p = some none ∧ h = none))) := by
  rcases a with _ | (_ | a) <;> rcases p with _ | (_ | p) <;> simp [location, selectKnown]

theorem missing_primary (h k : Nat) :
    location.expected (some none) none (some h) = none ∧
    location.expected (some none) (some none) (some h) = some h ∧
    location.expected (some (some k)) none (some h) = some k := by
  exact ⟨rfl, rfl, rfl⟩

-- 单独检查引文位置。只改变条号不会改变计算结果。
example :
    let sources :=
      (attribution.reading.source :: attribution.supporting) ++
      (acknowledgement.reading.source :: acknowledgement.supporting) ++
      (receiptTime.reading.source :: receiptTime.supporting) ++
      (location.reading.source :: location.supporting)
    sources.map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(9, "2"), (9, "1"), (10, "1"), (11, "3"),
       (11, "2"), (12, "2"), (12, "1")] := by decide

/-! ## NormVerify 逐条逐款结构化对照投影（第 9、10、11、12 条） -/

/-- 第 11 条第 1 款：数据电文进入发件人控制之外的某个信息系统的时间视为发送时间。 -/
@[legal_model] def dispatchTime : LegalModel (Option (Option Nat) → Option Nat → Option Nat) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_019", "2019-04-23", 11, "1"⟩,
     "数据电文进入发件人控制之外的某个信息系统的时间，视为该数据电文的发送时间。"⟩
    "无特别约定时，数据电文进入发件人控制之外某个信息系统的时间视为发送时间。"
    "与第 11 条第 3 款衔接，未核定约定有无或进入时间时返回待核。"
    (fun agreed outsideSystem => selectKnown agreed outsideSystem)
    (supporting := [receiptTime.asRelatedSupport "另有约定从其约定。"])
    (externalFacts := ["发送时间约定、数据电文进入发件人控制之外系统的时间。"])

/-- 第 9 条第 1 款三项法定视为发件人发送情形。 -/
@[legal_model, legal_non_action] inductive AttributionGround where
  | authorized | automatedSystem | verifiedMethod
  deriving DecidableEq

@[legal_model] def art9p1Grounds : LegalModel (List AttributionGround) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_019", "2019-04-23", 9, "1"⟩,
     "数据电文有下列情形之一的，视为发件人发送：\n（一）经发件人授权发送的；\n（二）发件人的信息系统自动发送的；\n（三）收件人按照发件人认可的方法对数据电文进行验证后结果相符的。"⟩
    "第 9 条第 1 款列举三项法定视为发件人发送情形。"
    "完整覆盖第 9 条第 1 款统领句及三项内容，与第 2 款约定优先衔接。"
    [.authorized, .automatedSystem, .verifiedMethod]

@[legal_model] def art9p1GroundsMapping : LegalModel.EnumerationMapping art9p1Grounds :=
  art9p1Grounds.mapAtoms [
    ("经发件人授权发送的", .authorized),
    ("发件人的信息系统自动发送的", .automatedSystem),
    ("收件人按照发件人认可的方法对数据电文进行验证后结果相符的", .verifiedMethod)
  ]

/-- 《电子签名法》第 9–12 条逐款对照条款标记。 -/
@[legal_model, legal_non_action] inductive MessageEvidenceNormClause where
  | art9p1Intro
  | art9p2Agreement
  | art10AckDuty
  | art10DeemedReceived
  | art11p1Dispatch
  | art11p2Designated
  | art11p2Undesignated
  | art11p3Agreement
  | art12p1Primary
  | art12p1Habitual
  | art12p2Agreement
  deriving DecidableEq

@[legal_model] def art9p1IntroClause : LegalModel (List MessageEvidenceNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_019", "2019-04-23", 9, "1"⟩,
     "数据电文有下列情形之一的，视为发件人发送："⟩
    "第 9 条第 1 款统领句：具备所列三项情形之一的视为发件人发送。"
    "对照第 9 条第 1 款统领句，三项明细见 art9p1GroundsMapping。"
    [.art9p1Intro]

@[legal_model] def art9p1IntroMapping : LegalModel.EnumerationMapping art9p1IntroClause :=
  art9p1IntroClause.mapSingleExplicit "数据电文有下列情形之一的，视为发件人发送" [.art9p1Intro]

@[norm_projection] def art9p1IntroProjection : LegalModel.EnumerationProjection art9p1IntroClause :=
  art9p1IntroMapping.statement .composition "数据电文"
    (decode := art9p1IntroMapping.decodeWrapped "数据电文有下列情形之一的，")
    (prerequisites := ["有下列情形之一：经发件人授权发送的；发件人的信息系统自动发送的；收件人按照发件人认可的方法对数据电文进行验证后结果相符的"])

@[legal_model] def art9p2Clause : LegalModel (List MessageEvidenceNormClause) :=
  attribution.withExpected [.art9p2Agreement]
    (conclusion := "第 9 条第 2 款：当事人另有约定的从其约定。")
    (scopeNote := "对照第 9 条第 2 款全文，实体判断见 attribution。")

@[legal_model] def art9p2Mapping : LegalModel.EnumerationMapping art9p2Clause :=
  art9p2Clause.mapSingleExplicit "当事人对前款规定的事项另有约定的，从其约定" [.art9p2Agreement]

@[norm_projection] def art9p2Projection : LegalModel.EnumerationProjection art9p2Clause :=
  art9p2Mapping.statement .permission "当事人"
    (decode := art9p2Mapping.decodeWrapped "当事人")

@[legal_model] def art10AckDutyClause : LegalModel (List MessageEvidenceNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_019", "2019-04-23", 10, "1"⟩,
     "法律、行政法规规定或者当事人约定数据电文需要确认收讫的，应当确认收讫。"⟩
    "第 10 条首句：法定或约定需确认收讫的应当确认收讫。"
    "对照第 10 条首句，实体判断见 acknowledgement。"
    [.art10AckDuty]

@[legal_model] def art10AckDutyMapping : LegalModel.EnumerationMapping art10AckDutyClause :=
  art10AckDutyClause.mapSingleExplicit "法律、行政法规规定或者当事人约定数据电文需要确认收讫的，应当确认收讫" [.art10AckDuty]

@[norm_projection] def art10AckDutyProjection : LegalModel.EnumerationProjection art10AckDutyClause :=
  art10AckDutyMapping.statement .duty "数据电文发送方"
    (decode := art10AckDutyMapping.decodeWrapped "法律、行政法规规定或者当事人约定数据电文需要确认收讫的，应当")
    (prerequisites := ["法律、行政法规规定或者当事人约定数据电文需要确认收讫"])

@[legal_model] def art10ReceivedClause : LegalModel (List MessageEvidenceNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_019", "2019-04-23", 10, "1"⟩,
     "发件人收到收件人的收讫确认时，数据电文视为已经收到。"⟩
    "第 10 条次句：发件人收到收件人收讫确认时视为已收到。"
    "对照第 10 条次句，实体判断见 acknowledgement。"
    [.art10DeemedReceived]

@[legal_model] def art10ReceivedMapping : LegalModel.EnumerationMapping art10ReceivedClause :=
  art10ReceivedClause.mapSingleExplicit "发件人收到收件人的收讫确认时，数据电文视为已经收到" [.art10DeemedReceived]

@[norm_projection] def art10ReceivedProjection : LegalModel.EnumerationProjection art10ReceivedClause :=
  art10ReceivedMapping.statement .composition "数据电文"
    (decode := art10ReceivedMapping.decodeWrapped "发件人收到收件人的收讫确认时，数据电文")
    (prerequisites := ["发件人收到收件人的收讫确认"])
    (proceduralTiming := some "发件人收到收件人的收讫确认时")

@[legal_model] def art11p1Clause : LegalModel (List MessageEvidenceNormClause) :=
  dispatchTime.withExpected [.art11p1Dispatch]
    (conclusion := "第 11 条第 1 款：进入发件人控制之外信息系统的时间视为发送时间。")
    (scopeNote := "对照第 11 条第 1 款全文，实体判断见 dispatchTime。")

@[legal_model] def art11p1Mapping : LegalModel.EnumerationMapping art11p1Clause :=
  art11p1Clause.mapSingleExplicit "数据电文进入发件人控制之外的某个信息系统的时间，视为该数据电文的发送时间" [.art11p1Dispatch]

@[norm_projection] def art11p1Projection : LegalModel.EnumerationProjection art11p1Clause :=
  art11p1Mapping.statement .composition "数据电文"
    (decode := art11p1Mapping.decodeWrapped "数据电文进入发件人控制之外的某个信息系统的时间，")
    (prerequisites := ["数据电文进入发件人控制之外的某个信息系统"])
    (proceduralTiming := some "数据电文进入发件人控制之外的某个信息系统的时间")

@[legal_model] def art11p2DesignatedClause : LegalModel (List MessageEvidenceNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_019", "2019-04-23", 11, "2"⟩,
     "收件人指定特定系统接收数据电文的，数据电文进入该特定系统的时间，视为该数据电文的接收时间；"⟩
    "第 11 条第 2 款前句：指定特定系统时，进入该特定系统的时间视为接收时间。"
    "对照第 11 条第 2 款前句，实体判断见 receiptTime。"
    [.art11p2Designated]

@[legal_model] def art11p2DesignatedMapping : LegalModel.EnumerationMapping art11p2DesignatedClause :=
  art11p2DesignatedClause.mapSingleExplicit
    "收件人指定特定系统接收数据电文的，数据电文进入该特定系统的时间，视为该数据电文的接收时间"
    [.art11p2Designated]

@[norm_projection] def art11p2DesignatedProjection : LegalModel.EnumerationProjection art11p2DesignatedClause :=
  art11p2DesignatedMapping.statement .composition "数据电文"
    (decode := art11p2DesignatedMapping.decodeWrapped
      "收件人指定特定系统接收数据电文的，数据电文进入该特定系统的时间，")
    (prerequisites := ["收件人指定特定系统接收数据电文", "数据电文进入该特定系统"])
    (proceduralTiming := some "数据电文进入该特定系统的时间")

@[legal_model] def art11p2UndesignatedClause : LegalModel (List MessageEvidenceNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_019", "2019-04-23", 11, "2"⟩,
     "未指定特定系统的，数据电文进入收件人的任何系统的首次时间，视为该数据电文的接收时间。"⟩
    "第 11 条第 2 款后句：未指定特定系统时，进入收件人任何系统的首次时间视为接收时间。"
    "对照第 11 条第 2 款后句，实体判断见 receiptTime。"
    [.art11p2Undesignated]

@[legal_model] def art11p2UndesignatedMapping : LegalModel.EnumerationMapping art11p2UndesignatedClause :=
  art11p2UndesignatedClause.mapSingleExplicit
    "未指定特定系统的，数据电文进入收件人的任何系统的首次时间，视为该数据电文的接收时间"
    [.art11p2Undesignated]

@[norm_projection] def art11p2UndesignatedProjection : LegalModel.EnumerationProjection art11p2UndesignatedClause :=
  art11p2UndesignatedMapping.statement .composition "数据电文"
    (decode := art11p2UndesignatedMapping.decodeWrapped
      "未指定特定系统的，数据电文进入收件人的任何系统的首次时间，")
    (prerequisites := ["未指定特定系统", "数据电文进入收件人的任何系统"])
    (proceduralTiming := some "数据电文进入收件人的任何系统的首次时间")

@[legal_model] def art11p3Clause : LegalModel (List MessageEvidenceNormClause) :=
  receiptTime.withExpected [.art11p3Agreement]
    (conclusion := "第 11 条第 3 款：当事人对发送、接收时间另有约定的从其约定。")
    (scopeNote := "对照第 11 条第 3 款全文，实体判断见 receiptTime。")

@[legal_model] def art11p3Mapping : LegalModel.EnumerationMapping art11p3Clause :=
  art11p3Clause.mapSingleExplicit "当事人对数据电文的发送时间、接收时间另有约定的，从其约定" [.art11p3Agreement]

@[norm_projection] def art11p3Projection : LegalModel.EnumerationProjection art11p3Clause :=
  art11p3Mapping.statement .permission "当事人"
    (decode := art11p3Mapping.decodeWrapped "当事人")

@[legal_model] def art12p1PrimaryClause : LegalModel (List MessageEvidenceNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_019", "2019-04-23", 12, "1"⟩,
     "发件人的主营业地为数据电文的发送地点，收件人的主营业地为数据电文的接收地点。"⟩
    "第 12 条第 1 款首句：发件人与收件人的主营业地分别为发送地点和接收地点。"
    "对照第 12 条第 1 款首句，实体判断见 location。"
    [.art12p1Primary]

@[legal_model] def art12p1PrimaryMapping : LegalModel.EnumerationMapping art12p1PrimaryClause :=
  art12p1PrimaryClause.mapSingleExplicit "发件人的主营业地为数据电文的发送地点，收件人的主营业地为数据电文的接收地点" [.art12p1Primary]

@[norm_projection] def art12p1PrimaryProjection : LegalModel.EnumerationProjection art12p1PrimaryClause :=
  art12p1PrimaryMapping.statement .composition "发件人"
    (decode := art12p1PrimaryMapping.decodeExact
      "主营业地为数据电文的发送地点"
      "发件人的主营业地为数据电文的发送地点，收件人的主营业地为数据电文的接收地点")

@[legal_model] def art12p1HabitualClause : LegalModel (List MessageEvidenceNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_019", "2019-04-23", 12, "1"⟩,
     "没有主营业地的，其经常居住地为发送或者接收地点。"⟩
    "第 12 条第 1 款次句：没有主营业地的，经常居住地为发送或接收地点。"
    "对照第 12 条第 1 款次句，实体判断见 location。"
    [.art12p1Habitual]

@[legal_model] def art12p1HabitualMapping : LegalModel.EnumerationMapping art12p1HabitualClause :=
  art12p1HabitualClause.mapSingleExplicit "没有主营业地的，其经常居住地为发送或者接收地点" [.art12p1Habitual]

@[norm_projection] def art12p1HabitualProjection : LegalModel.EnumerationProjection art12p1HabitualClause :=
  art12p1HabitualMapping.statement .composition "发件人、收件人"
    (decode := art12p1HabitualMapping.decodeWrapped "没有主营业地的，其")
    (prerequisites := ["没有主营业地"])

@[legal_model] def art12p2Clause : LegalModel (List MessageEvidenceNormClause) :=
  location.withExpected [.art12p2Agreement]
    (conclusion := "第 12 条第 2 款：当事人对发送、接收地点另有约定的从其约定。")
    (scopeNote := "对照第 12 条第 2 款全文，实体判断见 location。")

@[legal_model] def art12p2Mapping : LegalModel.EnumerationMapping art12p2Clause :=
  art12p2Clause.mapSingleExplicit "当事人对数据电文的发送地点、接收地点另有约定的，从其约定" [.art12p2Agreement]

@[norm_projection] def art12p2Projection : LegalModel.EnumerationProjection art12p2Clause :=
  art12p2Mapping.statement .permission "当事人"
    (decode := art12p2Mapping.decodeWrapped "当事人")

end CnLaw.Semantics.ElectronicSignature.MessageEvidence
