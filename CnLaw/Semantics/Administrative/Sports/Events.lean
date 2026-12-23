import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国体育法》赛事活动组织者
2022年6月24日修订，2023年1月1日起施行（第122条）。
国家体育总局 https://www.sport.gov.cn/n10503/c24405484/content.html

依次核对第90条投保、第106条申请与办理、第102条中止及第113条责任。
每次查询同一赛事的组织者。第90条的高危险性与第106条目录许可范围分别核定，
不把赛事活动等同于第105、116条的项目经营。事实未明保留待定。
-/
namespace CnLaw.Semantics.Sports.Events
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

@[legal_source] def consultText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 90, "2"⟩
  quotation := "大型体育赛事活动组织者应当和参与者协商投保体育意外伤害保险。"

@[legal_source] def insureText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 90, "3"⟩
  quotation := "高危险性体育赛事活动组织者应当投保体育意外伤害保险。"

/-- 分别检查尚未履行的协商、投保义务。 -/
@[legal_model] def insuranceGaps (large hazardous consulted insured : FactStatus) :=
  (large.and consulted.not, hazardous.and insured.not)

@[legal_model] def insuranceBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := consultText, methods := [.literal]
     supporting := [⟨insureText, .relatedProvision, "第三款直接要求投保，与第二款协商义务可并存。"⟩]
     conclusion := "大型赛事未与参与者协商和高危险性赛事未投保分别构成履行缺口，可同时成立。"
     scopeNote := "仅查体育意外伤害保险，不含项目经营者的场所责任保险。"
     externalFacts := ["赛事规模、危险性、协商及投保事实。"] }, insuranceGaps⟩

theorem insurance_iff (l h c i : FactStatus) :
    ((insuranceGaps l h c i).1 = .established ↔ l = .established ∧ c = .negated) ∧
    ((insuranceGaps l h c i).2 = .established ↔ h = .established ∧ i = .negated) := by
  cases c <;> cases i <;> simp [insuranceGaps, FactStatus.and_eq_established_iff, FactStatus.not]

-- 协商与投保分别核对，只改变赛事的高危险性。
example :
    insuranceGaps .established .established .established .negated = (.negated, .established) ∧
    insuranceGaps .established .negated .established .negated = (.negated, .negated) := by decide

@[legal_source] def applicationText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 106, "1"⟩
  quotation := "举办高危险性体育赛事活动，应当符合下列条件，并向县级以上地方人民政府体育行政部门提出申请：\n（一）配备具有相应资格或者资质的专业技术人员；\n（二）配置符合相关标准和要求的场地、器材和设施；\n（三）制定通信、安全、交通、卫生健康、食品、应急救援等相关保障措施。"

@[legal_source] def catalogueText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 106, "3"⟩
  quotation := "国务院体育行政部门会同有关部门制定、调整高危险性体育赛事活动目录并予以公布。"

/-- 第106条第一款三项条件的核定栏位，依次为人员、场地器材设施、保障措施。 -/
@[legal_model, legal_non_action] inductive Requirement where
  | staffing | facilities | safeguards
  deriving DecidableEq

@[legal_model] def requirements : LegalModel (List Requirement) :=
  ⟨{ source := applicationText, methods := [.literal]
     conclusion := "三项条件须同时满足，提出申请是列举之外的并列要求。"
     scopeNote := "每项整体核定，保障措施中的“等”不作封闭列举。" },
   [.staffing, .facilities, .safeguards]⟩

@[legal_model] def requirementsMapping : LegalModel.EnumerationMapping requirements where
  entries := [("配备具有相应资格或者资质的专业技术人员", [.staffing]),
      ("配置符合相关标准和要求的场地、器材和设施", [.facilities]),
      ("制定通信、安全、交通、卫生健康、食品、应急救援等相关保障措施", [.safeguards])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 在目录许可范围内检查三项条件及申请是否全部满足。 -/
@[legal_model] def requirementsMet (staff facilities safeguards applied : FactStatus) :=
  let status : Requirement → FactStatus
    | .staffing => staff
    | .facilities => facilities
    | .safeguards => safeguards
  requirements.expected.foldr (fun item rest => (status item).and rest) applied

@[legal_model] def requirementsBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := applicationText, methods := [.literal]
     supporting := [⟨catalogueText, .relatedProvision, "按适用目录核定许可范围，不能仅凭项目名称判断。"⟩]
     conclusion := "三项条件并列，另须向县级以上地方人民政府体育行政部门申请。"
     scopeNote := "在本条适用范围内核对，不从申请推定许可。"
     assumptions := ["每项整体核定，第三项保留等字范围。"]
     externalFacts := ["适用目录及排除情形、人员资格或资质、场地器材设施、保障措施和向有权机关申请的事实。"] },
    requirementsMet⟩

theorem requirements_iff (s f g a : FactStatus) :
    requirementsMet s f g a = .established ↔
      s = .established ∧ f = .established ∧ g = .established ∧ a = .established := by
  simp only [requirementsMet, requirements, List.foldr, FactStatus.and_eq_established_iff]

@[legal_source] def reviewText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 106, "2"⟩
  quotation := "县级以上地方人民政府体育行政部门应当自收到申请之日起三十日内进行实地核查，并作出批准或者不予批准的决定。"

/-- 两个已完成行为各自的法定计日数，从收到申请这一事件统一计量。 -/
@[legal_model] def timelyReview (inspection decision : Nat) : Bool :=
  decide (inspection ≤ 30 ∧ decision ≤ 30)

@[legal_model] def reviewBinding : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := reviewText, methods := [.literal]
     conclusion := "同一三十日上限约束实地核查与决定，批准和不予批准均属决定。"
     scopeNote := "仅检查有权机关已完成两行为的期限，不判定顺序、未完成状态或逾期效果。"
     assumptions := ["输入为依法折算的非负计日数，零表示收件当日完成，不以零代缺失。"]
     externalFacts := ["收到申请、实地核查、作出决定的日期及适用计日、扣除和顺延规则。"] }, timelyReview⟩

theorem timely_iff (i d : Nat) :
    timelyReview i d = true ↔ i ≤ 30 ∧ d ≤ 30 := by simp [timelyReview]

-- 收件当日及三十日上限两侧，分别改变核查和决定日。
example :
    timelyReview 0 0 ∧ timelyReview 29 30 ∧ timelyReview 30 30 ∧
    timelyReview 30 31 = false ∧ timelyReview 31 30 = false := by decide

@[legal_source] def stopText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 102, "4"⟩
  quotation := "体育赛事活动因发生极端天气、自然灾害、公共卫生事件等突发事件，不具备办赛条件的，体育赛事活动组织者应当及时予以中止；未中止的，县级以上人民政府应当责令其中止。"

/-- 第一分量为组织者及时中止义务，第二分量为当前政府责令中止义务。 -/
@[legal_model] def suspension (emergency causedLoss stopped : FactStatus) :=
  let duty := emergency.and causedLoss
  (duty, duty.and stopped.not)

@[legal_model] def suspensionBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := stopText, methods := [.literal]
     conclusion := "突发事件致不具备办赛条件才要求及时中止，未中止时县级以上人民政府应责令中止。"
     scopeNote := "按观察时点判断是否仍须责令中止，不抹去此前的迟延。"
     externalFacts := ["突发事件、该事件与办赛条件丧失的因果关系、当前中止状态。"] }, suspension⟩

theorem suspension_iff (e l s : FactStatus) :
    ((suspension e l s).1 = .established ↔ e = .established ∧ l = .established) ∧
    ((suspension e l s).2 = .established ↔
      (e = .established ∧ l = .established) ∧ s = .negated) := by
  cases s <;> simp [suspension, FactStatus.and_eq_established_iff, FactStatus.not]

@[legal_source] def liabilityText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 113, "1"⟩
  quotation := "体育赛事活动组织者有下列行为之一的，由县级以上地方人民政府体育行政部门责令改正，处五万元以上五十万元以下的罚款；有违法所得的，没收违法所得；情节严重的，给予一年以上三年以下禁止组织体育赛事活动的处罚：\n（一）未经许可举办高危险性体育赛事活动的；\n（二）体育赛事活动因突发事件不具备办赛条件时，未及时中止的；\n（三）安全条件不符合要求的；\n（四）有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的；\n（五）未按要求采取风险防范及应急处置预案等保障措施的。"

/-- 第113条各项成立与否的判断依据，依次为许可缺失、中止迟延或遗漏、安全不达标、违规舞弊及保障不足。可同时成立。 -/
@[legal_model, legal_non_action] inductive LiabilityGround where
  | permit | suspension | safety | misconduct | measures
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List LiabilityGround) :=
  ⟨{ source := liabilityText, methods := [.literal]
     conclusion := "“之一”表示五项责任事由中任一成立即可，逐项核定后取析取。"
     scopeNote := "只区分触发条件，不将第四、五项中的例示细分为穷尽的行为类别。" },
   [.permit, .suspension, .safety, .misconduct, .measures]⟩

@[legal_model] def groundsMapping : LegalModel.EnumerationMapping grounds where
  entries := [("未经许可举办高危险性体育赛事活动的", [.permit]),
      ("体育赛事活动因突发事件不具备办赛条件时，未及时中止的", [.suspension]),
      ("安全条件不符合要求的", [.safety]),
      ("有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的", [.misconduct]),
      ("未按要求采取风险防范及应急处置预案等保障措施的", [.measures])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第一项须已经举办且属于许可范围。第二项取及时性，后三项分别整体核定。 -/
@[legal_model] def violation (heldInScope licensed emergency causedLoss timely
    substandard misconduct missingMeasures : FactStatus) : FactStatus :=
  let status : LiabilityGround → FactStatus
    | .permit => heldInScope.and licensed.not
    | .suspension => (suspension emergency causedLoss .undetermined).1.and timely.not
    | .safety => substandard
    | .misconduct => misconduct
    | .measures => missingMeasures
  grounds.expected.foldr (fun item rest => (status item).or rest) .negated

@[legal_model] def violationBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
     FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := liabilityText, methods := [.literal, .systematic]
     supporting := [⟨applicationText, .relatedProvision, "第一项查实际许可，申请不能代替许可。"⟩,
       ⟨stopText, .relatedProvision, "第二项复用中止条件，判断是否及时中止。"⟩]
     conclusion := "任一项即触发县级以上地方人民政府体育行政部门责令改正和罚款，无须先逾期未改。"
     scopeNote := "仅第一项要求高危险性，后四项不以需要许可为限。"
     assumptions := ["逐项判断，数项同时成立也不在此合并或叠加罚款。"]
     externalFacts := ["已举办且落入许可范围、许可状态、突发事件及其后果、中止是否及时、第三至五项完整事实。"] },
    violation⟩

@[legal_auxiliary "三值析取的真值表，仅分解成立条件，与具体违法事由无关。"]
private theorem eitherEstablished (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的真值表，仅将否定成立化为原事实已否定。"]
private theorem absence (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取折叠的初值为否定，消去末项右侧的单位元。"]
private theorem or_negated (a : FactStatus) : a.or .negated = a := by
  cases a <;> rfl

theorem violation_iff (h p e l t s m r : FactStatus) :
    violation h p e l t s m r = .established ↔
      (h = .established ∧ p = .negated) ∨
      ((e = .established ∧ l = .established) ∧ t = .negated) ∨
      s = .established ∨ m = .established ∨ r = .established := by
  simp only [violation, grounds, List.foldr, or_negated, suspension, eitherEstablished, FactStatus.and_eq_established_iff, absence]

theorem no_violation_iff (h p e l t s m r : FactStatus) :
    violation h p e l t s m r = .negated ↔
      (h.and p.not) = .negated ∧ ((e.and l).and t.not) = .negated ∧
      s = .negated ∧ m = .negated ∧ r = .negated := by
  simp only [violation, grounds, List.foldr, or_negated, suspension, FactStatus.or_eq_negated_iff]

open FactStatus in
-- 迟延后已经中止，分别观察当前命令和此前迟延。
example :
    (suspension established established established).2 = negated ∧
    violation negated negated established established negated negated negated negated = established ∧
    violation negated negated established established established negated negated negated = negated := by
  decide

open FactStatus in
-- 申请条件齐备时仍须另核许可，其他事由可独立成立。
example :
    requirementsMet established established established established = established ∧
    violation established negated negated negated negated negated negated negated = established ∧
    violation established undetermined negated negated negated negated negated negated = undetermined ∧
    violation established undetermined negated negated negated established negated negated = established := by
  decide

/-- 已核定的第113条触发状态接入普通罚款、违法所得没收和禁办期限三个独立查询。
罚款按分，禁办方案按整月表示，查询的是该方案能否依本条成立。 -/
@[legal_model] def sanctions (trigger proceeds serious : FactStatus) (fen months : Nat) :=
  (trigger.and (.ofBool (accepts (.band false 50000 500000) fen)),
   trigger.and proceeds,
   (trigger.and serious).and (.ofBool (decide (12 ≤ months ∧ months ≤ 36))))

@[legal_model] def sanctionsBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → Nat → Nat → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := liabilityText, methods := [.literal]
     conclusion := "触发即须处五万至五十万元罚款。有违法所得即没收，情节严重另禁办一年至三年，各有独立条件。"
     scopeNote := "普通罚款与禁办方案分别检验，不选择具体裁量值，不计算起止日期或减免。"
     assumptions := ["trigger 接 violation 的结果。零分表示省略罚款，整月方案以每年十二个月换算，含两端。"]
     externalFacts := ["各项违法事实、有无违法所得及情节严重性。"] }, sanctions⟩

theorem fine_iff (v g s : FactStatus) (n k : Nat) :
    (sanctions v g s n k).1 = .established ↔
      v = .established ∧ 5000000 ≤ n ∧ n ≤ 50000000 := by
  have hb (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp [sanctions, FactStatus.and_eq_established_iff, hb, accepts_band]

theorem additional_iff (v g s : FactStatus) (n k : Nat) :
    ((sanctions v g s n k).2.1 = .established ↔ v = .established ∧ g = .established) ∧
    ((sanctions v g s n k).2.2 = .established ↔
      (v = .established ∧ s = .established) ∧ 12 ≤ k ∧ k ≤ 36) := by
  have hb (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp [sanctions, FactStatus.and_eq_established_iff, hb]

open FactStatus in
-- 普通罚款按分、禁办按整月检查端点及相邻值。
example :
    (sanctions established negated negated 0 0).1 = negated ∧
    (sanctions established negated negated 1 0).1 = negated ∧
    sanctions established established established 4999999 11 = (negated, established, negated) ∧
    sanctions established negated established 5000000 12 = (established, negated, established) ∧
    sanctions established established negated 5000001 12 = (established, established, negated) ∧
    sanctions established established established 49999999 36 = (established, established, established) ∧
    sanctions established undetermined undetermined 50000000 36 = (established, undetermined, undetermined) ∧
    sanctions established negated established 50000001 37 = (negated, negated, negated) := by decide


/-! ## NormVerify 逐条原文—规则对照投影（第 90、102、106、113 条） -/

/-- 第 90、102、106、113 条逐条机器核验规范项。 -/
@[legal_model, legal_non_action] inductive SportsEventsNormClause where
  | art90p1r0
  | art90p2r0
  | art90p3r0
  | art90p4r0
  | art102p1r0
  | art102p2r0
  | art102p3r0
  | art102p4r0
  | art102p4r1
  | art106p1r0
  | art106p2r0
  | art106p3r0
  | art106p1i1TruncItem
  | art106p1i2TruncItem
  | art106p1i3TruncItem
  | art113p1r0
  | art113p1i1TruncItem
  | art113p1i2TruncItem
  | art113p1i3TruncItem
  | art113p1i4TruncItem
  | art113p1i5TruncItem
  deriving DecidableEq

-- 第 90 条
@[legal_model] def nvart90p1r0Model : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 90 "1" "国家鼓励建立健全运动员伤残保险、体育意外伤害保险和场所责任保险制度。").literalModel
    "第 90 条第 1 款/项规范（记录 0）。"
    "仅核对第 90 条第 1 款/项对应规范。"
    [.art90p1r0]

@[legal_model] def nvart90p1r0Mapping : LegalModel.EnumerationMapping nvart90p1r0Model :=
  nvart90p1r0Model.mapSingleExplicit "国家鼓励建立健全运动员伤残保险、体育意外伤害保险和场所责任保险制度" [.art90p1r0]

@[norm_projection] def nvart90p1r0Projection : LegalModel.EnumerationProjection nvart90p1r0Model :=
  nvart90p1r0Mapping.statement .purpose "国家"
    (decode := nvart90p1r0Mapping.decodeExact "鼓励建立健全运动员伤残保险、体育意外伤害保险和场所责任保险制度" "国家鼓励建立健全运动员伤残保险、体育意外伤害保险和场所责任保险制度")

@[legal_model] def nvart90p2r0Model : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 90 "2" "大型体育赛事活动组织者应当和参与者协商投保体育意外伤害保险。").literalModel
    "第 90 条第 2 款/项规范（记录 0）。"
    "仅核对第 90 条第 2 款/项对应规范。"
    [.art90p2r0]

@[legal_model] def nvart90p2r0Mapping : LegalModel.EnumerationMapping nvart90p2r0Model :=
  nvart90p2r0Model.mapSingleExplicit "大型体育赛事活动组织者应当和参与者协商投保体育意外伤害保险" [.art90p2r0]

@[norm_projection] def nvart90p2r0Projection : LegalModel.EnumerationProjection nvart90p2r0Model :=
  nvart90p2r0Mapping.statement .duty "大型体育赛事活动组织者"
    (decode := nvart90p2r0Mapping.decodeExact "应当和参与者协商投保体育意外伤害保险" "大型体育赛事活动组织者应当和参与者协商投保体育意外伤害保险")

@[legal_model] def nvart90p3r0Model : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 90 "3" "高危险性体育赛事活动组织者应当投保体育意外伤害保险。").literalModel
    "第 90 条第 3 款/项规范（记录 0）。"
    "仅核对第 90 条第 3 款/项对应规范。"
    [.art90p3r0]

@[legal_model] def nvart90p3r0Mapping : LegalModel.EnumerationMapping nvart90p3r0Model :=
  nvart90p3r0Model.mapSingleExplicit "高危险性体育赛事活动组织者应当投保体育意外伤害保险" [.art90p3r0]

@[norm_projection] def nvart90p3r0Projection : LegalModel.EnumerationProjection nvart90p3r0Model :=
  nvart90p3r0Mapping.statement .duty "高危险性体育赛事活动组织者"
    (decode := nvart90p3r0Mapping.decodeExact "应当投保体育意外伤害保险" "高危险性体育赛事活动组织者应当投保体育意外伤害保险")

@[legal_model] def nvart90p4r0Model : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 90 "4" "高危险性体育项目经营者应当投保体育意外伤害保险和场所责任保险。").literalModel
    "第 90 条第 4 款/项规范（记录 0）。"
    "仅核对第 90 条第 4 款/项对应规范。"
    [.art90p4r0]

@[legal_model] def nvart90p4r0Mapping : LegalModel.EnumerationMapping nvart90p4r0Model :=
  nvart90p4r0Model.mapSingleExplicit "高危险性体育项目经营者应当投保体育意外伤害保险和场所责任保险" [.art90p4r0]

@[norm_projection] def nvart90p4r0Projection : LegalModel.EnumerationProjection nvart90p4r0Model :=
  nvart90p4r0Mapping.statement .duty "高危险性体育项目经营者"
    (decode := nvart90p4r0Mapping.decodeExact "应当投保体育意外伤害保险和场所责任保险" "高危险性体育项目经营者应当投保体育意外伤害保险和场所责任保险")

-- 第 102 条
@[legal_model] def nvart102p1r0Model : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 102 "1" "县级以上人民政府体育行政部门对体育赛事活动依法进行监管，对赛事活动场地实施现场检查，查阅、复制有关合同、票据、账簿，检查赛事活动组织方案、安全应急预案等材料。").literalModel
    "第 102 条第 1 款/项规范（记录 0）。"
    "仅核对第 102 条第 1 款/项对应规范。"
    [.art102p1r0]

@[legal_model] def nvart102p1r0Mapping : LegalModel.EnumerationMapping nvart102p1r0Model :=
  nvart102p1r0Model.mapSingleExplicit "县级以上人民政府体育行政部门对体育赛事活动依法进行监管，对赛事活动场地实施现场检查，查阅、复制有关合同、票据、账簿，检查赛事活动组织方案、安全应急预案等材料"
  [.art102p1r0]

@[norm_projection] def nvart102p1r0Projection : LegalModel.EnumerationProjection nvart102p1r0Model :=
  nvart102p1r0Mapping.statement .authority "县级以上人民政府体育行政部门"
    (decode := nvart102p1r0Mapping.decodeExact "对体育赛事活动依法进行监管，对赛事活动场地实施现场检查，查阅、复制有关合同、票据、账簿，检查赛事活动组织方案、安全应急预案等材料" "县级以上人民政府体育行政部门对体育赛事活动依法进行监管，对赛事活动场地实施现场检查，查阅、复制有关合同、票据、账簿，检查赛事活动组织方案、安全应急预案等材料")

@[legal_model] def nvart102p2r0Model : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 102 "2" "县级以上人民政府公安、市场监管、应急管理等部门按照各自职责对体育赛事活动进行监督管理。").literalModel
    "第 102 条第 2 款/项规范（记录 0）。"
    "仅核对第 102 条第 2 款/项对应规范。"
    [.art102p2r0]

@[legal_model] def nvart102p2r0Mapping : LegalModel.EnumerationMapping nvart102p2r0Model :=
  nvart102p2r0Model.mapSingleExplicit "县级以上人民政府公安、市场监管、应急管理等部门按照各自职责对体育赛事活动进行监督管理" [.art102p2r0]

@[norm_projection] def nvart102p2r0Projection : LegalModel.EnumerationProjection nvart102p2r0Model :=
  nvart102p2r0Mapping.statement .authority "县级以上人民政府公安、市场监管、应急管理等部门"
    (decode := nvart102p2r0Mapping.decodeExact "按照各自职责对体育赛事活动进行监督管理" "县级以上人民政府公安、市场监管、应急管理等部门按照各自职责对体育赛事活动进行监督管理")

@[legal_model] def nvart102p3r0Model : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 102 "3" "体育赛事活动组织者应当履行安全保障义务，提供符合要求的安全条件，制定风险防范及应急处置预案等保障措施，维护体育赛事活动的安全。").literalModel
    "第 102 条第 3 款/项规范（记录 0）。"
    "仅核对第 102 条第 3 款/项对应规范。"
    [.art102p3r0]

@[legal_model] def nvart102p3r0Mapping : LegalModel.EnumerationMapping nvart102p3r0Model :=
  nvart102p3r0Model.mapSingleExplicit "体育赛事活动组织者应当履行安全保障义务，提供符合要求的安全条件，制定风险防范及应急处置预案等保障措施，维护体育赛事活动的安全" [.art102p3r0]

@[norm_projection] def nvart102p3r0Projection : LegalModel.EnumerationProjection nvart102p3r0Model :=
  nvart102p3r0Mapping.statement .duty "体育赛事活动组织者"
    (decode := nvart102p3r0Mapping.decodeExact "履行安全保障义务，提供符合要求的安全条件，制定风险防范及应急处置预案等保障措施，维护体育赛事活动的安全" "体育赛事活动组织者应当履行安全保障义务，提供符合要求的安全条件，制定风险防范及应急处置预案等保障措施，维护体育赛事活动的安全")

@[legal_model] def nvart102p4r0Model : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 102 "4" "体育赛事活动因发生极端天气、自然灾害、公共卫生事件等突发事件，不具备办赛条件的，体育赛事活动组织者应当及时予以中止；未中止的，县级以上人民政府应当责令其中止。").literalModel
    "第 102 条第 4 款/项规范（记录 0）。"
    "仅核对第 102 条第 4 款/项对应规范。"
    [.art102p4r0]

@[legal_model] def nvart102p4r0Mapping : LegalModel.EnumerationMapping nvart102p4r0Model :=
  nvart102p4r0Model.mapSingleExplicit "体育赛事活动因发生极端天气、自然灾害、公共卫生事件等突发事件，不具备办赛条件的，体育赛事活动组织者应当及时予以中止；未中止的，县级以上人民政府应当责令其中止"
  [.art102p4r0]

@[norm_projection] def nvart102p4r0Projection : LegalModel.EnumerationProjection nvart102p4r0Model :=
  nvart102p4r0Mapping.statement .duty "体育赛事活动组织者"
    (decode := nvart102p4r0Mapping.decodeExact "及时予以中止" "体育赛事活动因发生极端天气、自然灾害、公共卫生事件等突发事件，不具备办赛条件的，体育赛事活动组织者应当及时予以中止；未中止的，县级以上人民政府应当责令其中止")
    (prerequisites := ["因发生极端天气、自然灾害、公共卫生事件等突发事件，不具备办赛条件"])

@[legal_model] def nvart102p4r1Model : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 102 "4" "未中止的，县级以上人民政府应当责令其中止。").literalModel
    "第 102 条第 4 款/项规范（记录 1）。"
    "仅核对第 102 条第 4 款/项对应规范。"
    [.art102p4r1]

@[legal_model] def nvart102p4r1Mapping : LegalModel.EnumerationMapping nvart102p4r1Model :=
  nvart102p4r1Model.mapSingleExplicit "未中止的，县级以上人民政府应当责令其中止" [.art102p4r1]

@[norm_projection] def nvart102p4r1Projection : LegalModel.EnumerationProjection nvart102p4r1Model :=
  nvart102p4r1Mapping.statement .authority "县级以上人民政府"
    (decode := nvart102p4r1Mapping.decodeExact "责令其中止" "未中止的，县级以上人民政府应当责令其中止")
    (prerequisites := ["未中止的"])

-- 第 106 条
@[legal_model] def nvart106p1r0Model : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 106 "1" "举办高危险性体育赛事活动，应当符合下列条件，并向县级以上地方人民政府体育行政部门提出申请：").literalModel
    "第 106 条第 1 款/项规范（记录 0）。"
    "仅核对第 106 条第 1 款/项对应规范。"
    [.art106p1r0]

@[legal_model] def nvart106p1r0Mapping : LegalModel.EnumerationMapping nvart106p1r0Model :=
  nvart106p1r0Model.mapSingleExplicit "举办高危险性体育赛事活动，应当符合下列条件，并向县级以上地方人民政府体育行政部门提出申请" [.art106p1r0]

@[norm_projection] def nvart106p1r0Projection : LegalModel.EnumerationProjection nvart106p1r0Model :=
  nvart106p1r0Mapping.statement .duty "举办高危险性体育赛事活动的组织者"
    (decode := nvart106p1r0Mapping.decodeExact "符合法定条件，并向县级以上地方人民政府体育行政部门提出申请" "举办高危险性体育赛事活动，应当符合下列条件，并向县级以上地方人民政府体育行政部门提出申请")
    (prerequisites := ["举办高危险性体育赛事活动"])

@[legal_model] def nvart106p2r0Model : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 106 "2" "县级以上地方人民政府体育行政部门应当自收到申请之日起三十日内进行实地核查，并作出批准或者不予批准的决定。").literalModel
    "第 106 条第 2 款/项规范（记录 0）。"
    "仅核对第 106 条第 2 款/项对应规范。"
    [.art106p2r0]

@[legal_model] def nvart106p2r0Mapping : LegalModel.EnumerationMapping nvart106p2r0Model :=
  nvart106p2r0Model.mapSingleExplicit "县级以上地方人民政府体育行政部门应当自收到申请之日起三十日内进行实地核查，并作出批准或者不予批准的决定" [.art106p2r0]

@[norm_projection] def nvart106p2r0Projection : LegalModel.EnumerationProjection nvart106p2r0Model :=
  nvart106p2r0Mapping.statement .procedure "县级以上地方人民政府体育行政部门"
    (decode := nvart106p2r0Mapping.decodeExact "自收到申请之日起三十日内进行实地核查，并作出批准或者不予批准的决定" "县级以上地方人民政府体育行政部门应当自收到申请之日起三十日内进行实地核查，并作出批准或者不予批准的决定")
    (prerequisites := ["收到申请"])
    (proceduralTiming := some "自收到申请之日起三十日内")
    (quantityConstraint := some "三十日")

@[legal_model] def nvart106p3r0Model : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 106 "3" "国务院体育行政部门会同有关部门制定、调整高危险性体育赛事活动目录并予以公布。").literalModel
    "第 106 条第 3 款/项规范（记录 0）。"
    "仅核对第 106 条第 3 款/项对应规范。"
    [.art106p3r0]

@[legal_model] def nvart106p3r0Mapping : LegalModel.EnumerationMapping nvart106p3r0Model :=
  nvart106p3r0Model.mapSingleExplicit "国务院体育行政部门会同有关部门制定、调整高危险性体育赛事活动目录并予以公布" [.art106p3r0]

@[norm_projection] def nvart106p3r0Projection : LegalModel.EnumerationProjection nvart106p3r0Model :=
  nvart106p3r0Mapping.statement .authority "国务院体育行政部门会同有关部门"
    (decode := nvart106p3r0Mapping.decodeExact "制定、调整高危险性体育赛事活动目录并予以公布" "国务院体育行政部门会同有关部门制定、调整高危险性体育赛事活动目录并予以公布")

@[legal_model] def nvart106p1i1TruncItemModel : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 106 "1.1" "（一）配备具有相应资格或者资质的专业技术人员；").literalModel
    "第 106 条第 1.1 项上游抽取截断原文的本地完整映射。"
    "仅核对第 106 条第 1.1 项上游抽取截断正文。"
    [.art106p1i1TruncItem]

@[legal_model] def nvart106p1i1TruncItemMapping : LegalModel.EnumerationMapping nvart106p1i1TruncItemModel :=
  nvart106p1i1TruncItemModel.mapSingleExplicit "配备具有相应资格或者资质的专业技术人员" [.art106p1i1TruncItem]

@[legal_model] def nvart106p1i2TruncItemModel : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 106 "1.2" "（二）配置符合相关标准和要求的场地、器材和设施；").literalModel
    "第 106 条第 1.2 项上游抽取截断原文的本地完整映射。"
    "仅核对第 106 条第 1.2 项上游抽取截断正文。"
    [.art106p1i2TruncItem]

@[legal_model] def nvart106p1i2TruncItemMapping : LegalModel.EnumerationMapping nvart106p1i2TruncItemModel :=
  nvart106p1i2TruncItemModel.mapSingleExplicit "配置符合相关标准和要求的场地、器材和设施" [.art106p1i2TruncItem]

@[legal_model] def nvart106p1i3TruncItemModel : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 106 "1.3" "（三）制定通信、安全、交通、卫生健康、食品、应急救援等相关保障措施。").literalModel
    "第 106 条第 1.3 项上游抽取截断原文的本地完整映射。"
    "仅核对第 106 条第 1.3 项上游抽取截断正文。"
    [.art106p1i3TruncItem]

@[legal_model] def nvart106p1i3TruncItemMapping : LegalModel.EnumerationMapping nvart106p1i3TruncItemModel :=
  nvart106p1i3TruncItemModel.mapSingleExplicit "制定通信、安全、交通、卫生健康、食品、应急救援等相关保障措施" [.art106p1i3TruncItem]

-- 第 113 条
@[legal_model] def nvart113p1r0Model : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 113 "1" "体育赛事活动组织者有下列行为之一的，由县级以上地方人民政府体育行政部门责令改正，处五万元以上五十万元以下的罚款；有违法所得的，没收违法所得；情节严重的，给予一年以上三年以下禁止组织体育赛事活动的处罚：").literalModel
    "第 113 条第 1 款/项规范（记录 0）。"
    "仅核对第 113 条第 1 款/项对应规范。"
    [.art113p1r0]

@[legal_model] def nvart113p1r0Mapping : LegalModel.EnumerationMapping nvart113p1r0Model :=
  nvart113p1r0Model.mapSingleExplicit "体育赛事活动组织者有下列行为之一的，由县级以上地方人民政府体育行政部门责令改正，处五万元以上五十万元以下的罚款；有违法所得的，没收违法所得；情节严重的，给予一年以上三年以下禁止组织体育赛事活动的处罚"
  [.art113p1r0]

@[norm_projection] def nvart113p1r0Projection : LegalModel.EnumerationProjection nvart113p1r0Model :=
  nvart113p1r0Mapping.statement .penalty "体育赛事活动组织者"
    (decode := nvart113p1r0Mapping.decodeExact "由县级以上地方人民政府体育行政部门责令改正，处五万元以上五十万元以下的罚款；有违法所得的，没收违法所得；情节严重的，给予一年以上三年以下禁止组织体育赛事活动的处罚" "体育赛事活动组织者有下列行为之一的，由县级以上地方人民政府体育行政部门责令改正，处五万元以上五十万元以下的罚款；有违法所得的，没收违法所得；情节严重的，给予一年以上三年以下禁止组织体育赛事活动的处罚")
    (prerequisites := ["有下列行为之一：未经许可举办高危险性体育赛事活动；体育赛事活动因突发事件不具备办赛条件时未及时中止；安全条件不符合要求；有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为；未按要求采取风险防范及应急处置预案等保障措施"])
    (quantityConstraint := some "五万元以上五十万元以下；一年以上三年以下禁止组织体育赛事活动")

@[legal_model] def nvart113p1i1TruncItemModel : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 113 "1.1" "（一）未经许可举办高危险性体育赛事活动的；").literalModel
    "第 113 条第 1.1 项上游抽取截断原文的本地完整映射。"
    "仅核对第 113 条第 1.1 项上游抽取截断正文。"
    [.art113p1i1TruncItem]

@[legal_model] def nvart113p1i1TruncItemMapping : LegalModel.EnumerationMapping nvart113p1i1TruncItemModel :=
  nvart113p1i1TruncItemModel.mapSingleExplicit "未经许可举办高危险性体育赛事活动的" [.art113p1i1TruncItem]

@[legal_model] def nvart113p1i2TruncItemModel : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 113 "1.2" "（二）体育赛事活动因突发事件不具备办赛条件时，未及时中止的；").literalModel
    "第 113 条第 1.2 项上游抽取截断原文的本地完整映射。"
    "仅核对第 113 条第 1.2 项上游抽取截断正文。"
    [.art113p1i2TruncItem]

@[legal_model] def nvart113p1i2TruncItemMapping : LegalModel.EnumerationMapping nvart113p1i2TruncItemModel :=
  nvart113p1i2TruncItemModel.mapSingleExplicit "体育赛事活动因突发事件不具备办赛条件时，未及时中止的" [.art113p1i2TruncItem]

@[legal_model] def nvart113p1i3TruncItemModel : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 113 "1.3" "（三）安全条件不符合要求的；").literalModel
    "第 113 条第 1.3 项上游抽取截断原文的本地完整映射。"
    "仅核对第 113 条第 1.3 项上游抽取截断正文。"
    [.art113p1i3TruncItem]

@[legal_model] def nvart113p1i3TruncItemMapping : LegalModel.EnumerationMapping nvart113p1i3TruncItemModel :=
  nvart113p1i3TruncItemModel.mapSingleExplicit "安全条件不符合要求的" [.art113p1i3TruncItem]

@[legal_model] def nvart113p1i4TruncItemModel : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 113 "1.4" "（四）有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的；").literalModel
    "第 113 条第 1.4 项上游抽取截断原文的本地完整映射。"
    "仅核对第 113 条第 1.4 项上游抽取截断正文。"
    [.art113p1i4TruncItem]

@[legal_model] def nvart113p1i4TruncItemMapping : LegalModel.EnumerationMapping nvart113p1i4TruncItemModel :=
  nvart113p1i4TruncItemModel.mapSingleExplicit "有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的" [.art113p1i4TruncItem]

@[legal_model] def nvart113p1i5TruncItemModel : LegalModel (List SportsEventsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_025", "2022-06-24"⟩ 113 "1.5" "（五）未按要求采取风险防范及应急处置预案等保障措施的。").literalModel
    "第 113 条第 1.5 项上游抽取截断原文的本地完整映射。"
    "仅核对第 113 条第 1.5 项上游抽取截断正文。"
    [.art113p1i5TruncItem]

@[legal_model] def nvart113p1i5TruncItemMapping : LegalModel.EnumerationMapping nvart113p1i5TruncItemModel :=
  nvart113p1i5TruncItemModel.mapSingleExplicit "未按要求采取风险防范及应急处置预案等保障措施的" [.art113p1i5TruncItem]

end CnLaw.Semantics.Sports.Events
