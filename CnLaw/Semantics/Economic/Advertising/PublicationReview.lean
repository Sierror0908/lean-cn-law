import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国广告法》广告内容、发布前审查和制止义务
2021-04-29 第二次修正并施行。https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_5474cf75173c45d6a0379730fb4e8d97.html
第15、16、18、22、28、34、38、45、46条的部分规则。每次检查同一广告、同一主体及同一发布时点。
各项事实须先核对，冲突证据记未定。否定仅表示所问条件不成立，不能据此推论可发布。
-/

namespace CnLaw.Semantics.Economic.Advertising.PublicationReview
open CnLaw CnLaw.Organization

@[legal_auxiliary "对有限列表逐项取三值析取"]
private def anyFact {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_auxiliary "三值析取的通用成立条件"]
private theorem or_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "有限列表上三值析取的存在性刻画"]
private theorem any_yes {α : Type} (xs : List α) (f : α → FactStatus) :
    anyFact xs f = .established ↔ ∃ x ∈ xs, f x = .established := by
  induction xs with
  | nil => simp [anyFact]
  | cons x xs ih =>
    simp [anyFact, or_yes] at ih ⊢
    exact or_congr Iff.rfl ih

@[legal_model, legal_non_action] inductive Restricted where
  | narcotic | psychotropic | toxic | radioactive | otherSpecial | precursor | treatmentDrug | treatmentDevice | treatmentMethod
  deriving DecidableEq

@[legal_model] def absolute : LegalModel (List Restricted) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 15, "1"⟩,
        "麻醉药品、精神药品、医疗用毒性药品、放射性药品等特殊药品，药品类易制毒化学品，以及戒毒治疗的药品、医疗器械和治疗方法，不得作广告。"⟩
     methods := [.literal]
     conclusion := "特殊药品保留其他同类，戒毒治疗限定末组三类。"
     scopeNote := "不将一般医疗器械纳入戒毒治疗范围。"
     externalFacts := ["各类别是否命中须逐一核实。"] },
   [.narcotic, .psychotropic, .toxic, .radioactive, .otherSpecial, .precursor, .treatmentDrug, .treatmentDevice, .treatmentMethod]⟩

@[legal_model] def absoluteMapping : LegalModel.EnumerationMapping absolute where
  entries := [("麻醉药品", [.narcotic]),
              ("精神药品", [.psychotropic]),
              ("医疗用毒性药品", [.toxic]),
              ("放射性药品", [.radioactive]),
              ("等特殊药品", [.otherSpecial]),
              ("药品类易制毒化学品", [.precursor]),
              ("戒毒治疗的药品", [.treatmentDrug]),
              ("医疗器械", [.treatmentDevice]),
              ("治疗方法", [.treatmentMethod])]

@[legal_model] def placement : LegalModel ((Restricted → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 15, "2"⟩,
        "前款规定以外的处方药，只能在国务院卫生行政部门和国务院药品监督管理部门共同指定的医学、药学专业刊物上作广告。"⟩
     methods := [.literal]
     supporting := [⟨absolute.reading.source, .relatedProvision, "第一款禁类优先。"⟩]
     conclusion := "第一款命中即禁止。其余处方药须在两部门共同指定的医学、药学专业刊物上刊登。"
     scopeNote := "只问第15条是否禁止本次广告，专业刊物不能排除第一款。"
     externalFacts := ["各禁类、是否处方药、刊物专业范围和共同指定均已满足与否。"] },
   fun hit prescription designated =>
     (anyFact absolute.expected hit).or (prescription.and designated.not)⟩

theorem placement_iff (hit : Restricted → FactStatus) (rx journal : FactStatus) :
    placement.expected hit rx journal = .established ↔
      (∃ x ∈ absolute.expected, hit x = .established) ∨
      (rx = .established ∧ journal = .negated) := by
  change (anyFact absolute.expected hit).or (rx.and journal.not) = _ ↔ _
  rw [or_yes, any_yes, FactStatus.and_eq_established_iff]
  cases journal <;> simp [FactStatus.not]

@[legal_model, legal_non_action] inductive ClinicalContent where
  | assurance | rate | comparison | endorsement | other
  deriving DecidableEq

@[legal_model] def clinical : LegalModel (List ClinicalContent) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 16, "1"⟩,
        "医疗、药品、医疗器械广告不得含有下列内容："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_022", "2021-04-29", 16, "1.1"⟩,
        "（一）表示功效、安全性的断言或者保证；"⟩, .relatedProvision, "第1项的完整内容条件。"⟩,
       ⟨⟨⟨.registered "cn_05_022", "2021-04-29", 16, "1.2"⟩,
        "（二）说明治愈率或者有效率；"⟩, .relatedProvision, "第2项的完整内容条件。"⟩,
       ⟨⟨⟨.registered "cn_05_022", "2021-04-29", 16, "1.3"⟩,
        "（三）与其他药品、医疗器械的功效和安全性或者其他医疗机构比较；"⟩, .relatedProvision, "第3项的完整内容条件。"⟩,
       ⟨⟨⟨.registered "cn_05_022", "2021-04-29", 16, "1.4"⟩,
        "（四）利用广告代言人作推荐、证明；"⟩, .relatedProvision, "第4项的完整内容条件。"⟩,
       ⟨⟨⟨.registered "cn_05_022", "2021-04-29", 16, "1.5"⟩,
        "（五）法律、行政法规规定禁止的其他内容。"⟩, .relatedProvision, "第5项的完整内容条件。"⟩]
     conclusion := "按各项完整构成核实，比较对象限本项所列，兜底须有法律或行政法规依据。"
     scopeNote := "限医疗、药品、医疗器械广告。"
     externalFacts := ["各类别是否命中须逐一核实。"] },
   [.assurance, .rate, .comparison, .endorsement, .other]⟩

@[legal_model] def clinicalMapping : LegalModel.EnumerationMapping clinical where
  entries := [("断言或者保证", [.assurance]),
              ("治愈率或者有效率", [.rate]),
              ("比较", [.comparison]),
              ("利用广告代言人", [.endorsement]),
              ("法律、行政法规规定禁止的其他内容", [.other])]

@[legal_model, legal_non_action] inductive HealthContent where
  | assurance | disease | essential | comparison | endorsement | other
  deriving DecidableEq

@[legal_model] def health : LegalModel (List HealthContent) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 18, "1"⟩,
        "保健食品广告不得含有下列内容："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_022", "2021-04-29", 18, "1.1"⟩,
        "（一）表示功效、安全性的断言或者保证；"⟩, .relatedProvision, "第1项的完整内容条件。"⟩,
       ⟨⟨⟨.registered "cn_05_022", "2021-04-29", 18, "1.2"⟩,
        "（二）涉及疾病预防、治疗功能；"⟩, .relatedProvision, "第2项的完整内容条件。"⟩,
       ⟨⟨⟨.registered "cn_05_022", "2021-04-29", 18, "1.3"⟩,
        "（三）声称或者暗示广告商品为保障健康所必需；"⟩, .relatedProvision, "第3项的完整内容条件。"⟩,
       ⟨⟨⟨.registered "cn_05_022", "2021-04-29", 18, "1.4"⟩,
        "（四）与药品、其他保健食品进行比较；"⟩, .relatedProvision, "第4项的完整内容条件。"⟩,
       ⟨⟨⟨.registered "cn_05_022", "2021-04-29", 18, "1.5"⟩,
        "（五）利用广告代言人作推荐、证明；"⟩, .relatedProvision, "第5项的完整内容条件。"⟩,
       ⟨⟨⟨.registered "cn_05_022", "2021-04-29", 18, "1.6"⟩,
        "（六）法律、行政法规规定禁止的其他内容。"⟩, .relatedProvision, "第6项的完整内容条件。"⟩]
     conclusion := "按各项完整构成核实，比较对象限本项所列，兜底须有法律或行政法规依据。"
     scopeNote := "限保健食品广告。"
     externalFacts := ["各类别是否命中须逐一核实。"] },
   [.assurance, .disease, .essential, .comparison, .endorsement, .other]⟩

@[legal_model] def healthMapping : LegalModel.EnumerationMapping health where
  entries := [("断言或者保证", [.assurance]),
              ("疾病预防、治疗功能", [.disease]),
              ("保障健康所必需", [.essential]),
              ("比较", [.comparison]),
              ("利用广告代言人", [.endorsement]),
              ("法律、行政法规规定禁止的其他内容", [.other])]

@[legal_model] def rxContent : LegalModel ((ClinicalContent → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 16, "2"⟩,
        "药品广告的内容不得与国务院药品监督管理部门批准的说明书不一致，并应当显著标明禁忌、不良反应。处方药广告应当显著标明“本广告仅供医学药学专业人士阅读”，非处方药广告应当显著标明“请按药品说明书或者在药师指导下购买和使用”。"⟩
     methods := [.literal]
     supporting := [⟨clinical.reading.source, .relatedProvision, "处方药属于药品。"⟩]
     conclusion := "处方药同受第一款限制，另核说明书一致性、禁忌与不良反应的显著标示及专业阅读提示。"
     scopeNote := "只问处方药广告的内容障碍，不含非处方药及第三款。"
     externalFacts := ["逐项禁载内容、说明书是否一致、三处法定标示是否分别显著且符合原文。"] },
   fun hit consistent contra adverse notice =>
     (anyFact clinical.expected hit).or (FactStatus.all [consistent, contra, adverse, notice]).not⟩

theorem journal_not_sufficient (a b c d : FactStatus) :
    placement.expected (fun _ => .negated) .established .established = .negated ∧
    rxContent.expected (fun x => .ofBool (decide (x = .endorsement))) a b c d = .established :=
  ⟨rfl, rfl⟩

theorem rx_warning (a b c d : FactStatus) :
    rxContent.expected (fun _ => .negated) a b c d = .negated ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

@[legal_model] def deviceBarrier : LegalModel ((ClinicalContent → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 16, "3"⟩,
        "推荐给个人自用的医疗器械的广告，应当显著标明“请仔细阅读产品说明书或者在医务人员的指导下购买和使用”。医疗器械产品注册证明文件中有禁忌内容、注意事项的，广告中应当显著标明“禁忌内容或者注意事项详见说明书”。"⟩
     methods := [.literal]
     supporting := [⟨clinical.reading.source, .relatedProvision, "医疗器械广告也受第一款限制。"⟩]
     conclusion := "个人自用推荐与注册证明文件载有禁忌内容、注意事项分别触发对应的显著提示。"
     scopeNote := "只核医疗器械广告，第二个触发条件按注册文件外部核定。"
     externalFacts := ["各项禁载内容、是否推荐个人自用及相应提示、注册文件是否触发及相应提示。"] },
   fun hit personal instructions registered caution =>
     (anyFact clinical.expected hit).or
       ((personal.and instructions.not).or (registered.and caution.not))⟩

theorem device_warnings (p i r c : FactStatus) :
    deviceBarrier.expected (fun _ => .negated) p i r c = .established ↔
      (p = .established ∧ i = .negated) ∨ (r = .established ∧ c = .negated) := by
  cases p <;> cases i <;> cases r <;> cases c <;> decide

@[legal_model] def healthBarrier : LegalModel ((HealthContent → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 18, "2"⟩,
        "保健食品广告应当显著标明“本品不能代替药物”。"⟩
     methods := [.literal]
     supporting := [⟨health.reading.source, .relatedProvision, "第一款各项独立适用。"⟩]
     conclusion := "显著警示与不含禁载内容两项要求并行。"
     scopeNote := "限保健食品广告。"
     externalFacts := ["逐项禁载事实及法定警示是否显著标明。"] },
   fun hit warning => (anyFact health.expected hit).or warning.not⟩

theorem health_iff (hit : HealthContent → FactStatus) (w : FactStatus) :
    healthBarrier.expected hit w = .established ↔
      (∃ x ∈ health.expected, hit x = .established) ∨ w = .negated := by
  change (anyFact health.expected hit).or w.not = _ ↔ _
  rw [or_yes, any_yes]
  cases w <;> simp [FactStatus.not]

@[legal_model, legal_non_action] inductive Channel where
  | media | place | transport | outdoors
  deriving DecidableEq

@[legal_model] def channels : LegalModel (List Channel) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 22, "1"⟩,
        "禁止在大众传播媒介或者公共场所、公共交通工具、户外发布烟草广告。禁止向未成年人发送任何形式的烟草广告。"⟩
     methods := [.literal]
     conclusion := "四类发布渠道可同时命中。"
     scopeNote := "仅核烟草广告。"
     externalFacts := ["各类别是否命中须逐一核实。"] },
   [.media, .place, .transport, .outdoors]⟩

@[legal_model] def channelsMapping : LegalModel.EnumerationMapping channels where
  entries := [("大众传播媒介", [.media]),
              ("公共场所", [.place]),
              ("公共交通工具", [.transport]),
              ("户外", [.outdoors])]

@[legal_model] def tobacco : LegalModel ((Channel → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := channels.reading.source
     methods := [.literal]
     conclusion := "发布渠道禁令与向未成年人发送禁令任一即足。"
     scopeNote := "限第一款，变相宣传和启事另核。"
     externalFacts := ["各渠道发布事实、是否向未成年人发送。"] },
   fun published sentToMinor => sentToMinor.or (anyFact channels.expected published)⟩

theorem tobacco_iff (p : Channel → FactStatus) (minor : FactStatus) :
    tobacco.expected p minor = .established ↔
      minor = .established ∨ ∃ x ∈ channels.expected, p x = .established := by
  exact (or_yes _ _).trans (or_congr Iff.rfl (any_yes _ _))

@[legal_model, legal_non_action] inductive Ground where
  | absent | discrepancy | proof | effect | residual
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 28, "2"⟩,
        "广告有下列情形之一的，为虚假广告："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_022", "2021-04-29", 28, "2.1"⟩,
        "（一）商品或者服务不存在的；"⟩, .relatedProvision, "第1项范围及其条件。"⟩,
       ⟨⟨⟨.registered "cn_05_022", "2021-04-29", 28, "2.2"⟩,
        "（二）商品的性能、功能、产地、用途、质量、规格、成分、价格、生产者、有效期限、销售状况、曾获荣誉等信息，或者服务的内容、提供者、形式、质量、价格、销售状况、曾获荣誉等信息，以及与商品或者服务有关的允诺等信息与实际情况不符，对购买行为有实质性影响的；"⟩, .relatedProvision, "第2项范围及其条件。"⟩,
       ⟨⟨⟨.registered "cn_05_022", "2021-04-29", 28, "2.3"⟩,
        "（三）使用虚构、伪造或者无法验证的科研成果、统计资料、调查结果、文摘、引用语等信息作证明材料的；"⟩, .relatedProvision, "第3项范围及其条件。"⟩,
       ⟨⟨⟨.registered "cn_05_022", "2021-04-29", 28, "2.4"⟩,
        "（四）虚构使用商品或者接受服务的效果的；"⟩, .relatedProvision, "第4项范围及其条件。"⟩,
       ⟨⟨⟨.registered "cn_05_022", "2021-04-29", 28, "2.5"⟩,
        "（五）以虚假或者引人误解的内容欺骗、误导消费者的其他情形。"⟩, .relatedProvision, "第5项范围及其条件。"⟩]
     conclusion := "各项独立，第二项中的实质影响仅修饰本项信息不符。"
     scopeNote := "第五项按其他欺骗、误导情形另核。"
     externalFacts := ["各类别是否命中须逐一核实。"] },
   [.absent, .discrepancy, .proof, .effect, .residual]⟩

@[legal_model] def groundsMapping : LegalModel.EnumerationMapping grounds where
  entries := [("不存在", [.absent]),
              ("对购买行为有实质性影响", [.discrepancy]),
              ("作证明材料", [.proof]),
              ("虚构使用商品或者接受服务的效果", [.effect]),
              ("其他情形", [.residual])]

/-- 第二项按同一不符信息核定影响。第三项核对所列或同类信息的瑕疵及其证明用途。
末项仅收前四项以外的虚假或引人误解内容欺骗、误导消费者的情形。 -/
@[legal_model] structure Claims where
  absent : FactStatus
  mismatch : FactStatus
  material : FactStatus
  defectiveInformation : FactStatus
  usedAsProof : FactStatus
  fabricatedEffect : FactStatus
  residual : FactStatus

@[legal_model] def falseAd : LegalModel (Claims → FactStatus) :=
  ⟨{ source := grounds.reading.source
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_022", "2021-04-29", 28, "1"⟩,
        "广告以虚假或者引人误解的内容欺骗、误导消费者的，构成虚假广告。"⟩, .relatedProvision, "虚假或引人误解内容与欺骗、误导消费者的关系。"⟩]
     conclusion := "任一项成立即命中。第三项的虚构、伪造或无法验证与证明用途须指向同一材料。"
     scopeNote := "只判第二款，第一款帮助理解第五项，不额外要求各项均证明实际购买。"
     externalFacts := ["不存在、信息不符与影响、材料瑕疵与用途、虚构效果及兜底事实。"] },
   fun x => anyFact grounds.expected fun
     | .absent => x.absent
     | .discrepancy => x.mismatch.and x.material
     | .proof => x.defectiveInformation.and x.usedAsProof
     | .effect => x.fabricatedEffect
     | .residual => x.residual⟩

theorem false_ad_iff (x : Claims) :
    falseAd.expected x = .established ↔
      x.absent = .established ∨
      (x.mismatch = .established ∧ x.material = .established) ∨
      (x.defectiveInformation = .established ∧ x.usedAsProof = .established) ∨
      x.fabricatedEffect = .established ∨ x.residual = .established := by
  simp [falseAd, anyFact, grounds, or_yes, FactStatus.and_eq_established_iff]

theorem material_only_second (impact : FactStatus) :
    falseAd.expected ⟨.negated, .established, impact, .negated, .negated, .negated, .negated⟩ =
      impact ∧
    falseAd.expected ⟨.negated, .negated, impact, .established, .established, .negated, .negated⟩ =
      .established := by
  cases impact <;> exact ⟨rfl, rfl⟩

@[legal_model, legal_non_action] inductive Business where
  | operator | publisher
  deriving DecidableEq

@[legal_model] def roles : LegalModel (List Business) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 34, "2"⟩,
        "广告经营者、广告发布者依据法律、行政法规查验有关证明文件，核对广告内容。对内容不符或者证明文件不全的广告，广告经营者不得提供设计、制作、代理服务，广告发布者不得发布。"⟩
     methods := [.literal]
     conclusion := "分别核经营者的服务和发布者的发布，同一主体兼任时分别适用。"
     scopeNote := "不推断身份，须先核定所查业务。"
     externalFacts := ["各类别是否命中须逐一核实。"] },
   [.operator, .publisher]⟩

@[legal_model] def rolesMapping : LegalModel.EnumerationMapping roles where
  entries := [("广告经营者", [.operator]),
              ("广告发布者", [.publisher])]

@[legal_model] def defect : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := roles.reading.source
     methods := [.literal]
     conclusion := "内容不符或证明不全任一即足。"
     scopeNote := "仅判客观广告瑕疵，不由未履行查验推断证明不全。"
     externalFacts := ["内容是否不符、证明文件是否不全。"] },
   fun mismatch incomplete => mismatch.or incomplete⟩

/-- 按角色分别查验。结果依次为双项核验已完成、禁止设计制作代理、禁止发布。
后两列只回答该角色在本款下对应的禁令。未核实身份或所问行为不属该角色时留未定。 -/

@[legal_model] def businessCheck : LegalModel (Business → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := roles.reading.source
     methods := [.literal]
     conclusion := "两类主体均须查验证明并核对内容。客观瑕疵依身份阻却服务或发布。"
     scopeNote := "仅第二款，第一款制度建设与行政机关事前审查另核。"
     externalFacts := ["所查角色确属该主体、两项履行事实、内容不符及证明不全。"] },
   fun role verified documentsChecked contentChecked mismatch incomplete =>
     if verified = .established then
       let done := documentsChecked.and contentChecked
       let blocked := defect.expected mismatch incomplete
       match role with
       | .operator => (done, blocked, .undetermined)
       | .publisher => (done, .undetermined, blocked)
     else (.undetermined, .undetermined, .undetermined)⟩

theorem checks_complete (r : Business) (d c x y : FactStatus) :
    (businessCheck.expected r .established d c x y).1 = .established ↔
      d = .established ∧ c = .established := by
  cases r <;> exact FactStatus.and_eq_established_iff d c

theorem business_split (d c x : FactStatus) :
    businessCheck.expected .operator .established d c x .established =
      (d.and c, .established, .undetermined) ∧
    businessCheck.expected .publisher .established d c .established x =
      (d.and c, .undetermined, .established) := by
  cases x <;> exact ⟨rfl, rfl⟩

theorem role_required (r : Business) (v d c x y : FactStatus) (h : v ≠ .established) :
    businessCheck.expected r v d c x y = (.undetermined, .undetermined, .undetermined) := by
  simp [businessCheck, h]

example : businessCheck.expected .publisher .established .established .negated .negated .negated =
    (.negated, .undetermined, .negated) := rfl

@[legal_model] def ageBar : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 38, "2"⟩,
        "不得利用不满十周岁的未成年人作为广告代言人。"⟩
     methods := [.literal]
     conclusion := "不满以已满周岁严格小于十计算。"
     scopeNote := "只核自然人的年龄禁用条件，周岁未核定保留未定。"
     externalFacts := ["拟用作代言人时已满周岁。"] },
   fun age => match age with
     | none => .undetermined
     | some years => .ofBool (decide (years < 10))⟩

@[legal_model, legal_non_action] inductive Person where
  | individual | legalEntity | other
  deriving DecidableEq

@[legal_model] def persons : LegalModel (List Person) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 38, "3"⟩,
        "对在虚假广告中作推荐、证明受到行政处罚未满三年的自然人、法人或者其他组织，不得利用其作为广告代言人。"⟩
     methods := [.literal]
     conclusion := "三类主体均可能受处罚期间限制。"
     scopeNote := "法人和其他组织不适用自然人年龄条件。"
     externalFacts := ["各类别是否命中须逐一核实。"] },
   [.individual, .legalEntity, .other]⟩

@[legal_model] def personsMapping : LegalModel.EnumerationMapping persons where
  entries := [("自然人", [.individual]),
              ("法人", [.legalEntity]),
              ("其他组织", [.other])]

@[legal_model] def penaltyBar : LegalModel (Option (Option Nat) → FactStatus) :=
  ⟨{ source := persons.reading.source
     methods := [.literal]
     conclusion := "仅计在虚假广告中作推荐、证明所受行政处罚。最近一次距拟用时未满三整年即命中。"
     scopeNote := "外层无值为记录或期间未核定，内层无值为查明无此处罚。不将三年折算成固定天数。"
     externalFacts := ["处罚事由、起算与届满已核定的整年数。"] },
   fun history => match history with
     | none => .undetermined
     | some none => .negated
     | some (some years) => .ofBool (decide (years < 3))⟩

theorem age_cutoff (n : Nat) :
    ageBar.expected (some n) = .established ↔ n ≤ 9 := by
  by_cases h : n < 10 <;> simp [ageBar, h, FactStatus.ofBool] <;> omega

theorem penalty_cutoff (n : Nat) :
    penaltyBar.expected (some (some n)) = .negated ↔ 3 ≤ n := by
  by_cases h : n < 3 <;> simp [penaltyBar, h, FactStatus.ofBool] <;> omega

@[legal_model] def endorser : LegalModel (Option Person → Option Nat → Option (Option Nat) → FactStatus) :=
  ⟨{ source := persons.reading.source
     methods := [.literal]
     supporting := [⟨ageBar.reading.source, .relatedProvision, "自然人另查年龄。"⟩]
     conclusion := "自然人两项择一禁用，法人和其他组织只核处罚期间。"
     scopeNote := "未核主体或非自然人却填年龄属不可判输入。只问第二、三款。"
     externalFacts := ["候选人类别、周岁和处罚记录。"] },
   fun person age history =>
     match person, age with
     | some .individual, a => (ageBar.expected a).or (penaltyBar.expected history)
     | some .legalEntity, none | some .other, none => penaltyBar.expected history
     | _, _ => .undetermined⟩

theorem endorsement_edges (h : Option (Option Nat)) (a : Option Nat) :
    endorser.expected (some .individual) (some 9) h = .established ∧
    endorser.expected (some .individual) (some 10) h = penaltyBar.expected h ∧
    endorser.expected (some .individual) (some 11) h = penaltyBar.expected h ∧
    endorser.expected (some .individual) a (some (some 2)) = .established ∧
    endorser.expected (some .individual) a (some (some 3)) = ageBar.expected a ∧
    endorser.expected (some .individual) a (some (some 4)) = ageBar.expected a := by
  generalize hp : penaltyBar.expected h = p
  generalize ha : ageBar.expected a = q
  change _ ∧ FactStatus.negated.or (penaltyBar.expected h) = p ∧
    FactStatus.negated.or (penaltyBar.expected h) = p ∧
    (ageBar.expected a).or .established = _ ∧ (ageBar.expected a).or .negated = q ∧
    (ageBar.expected a).or .negated = q
  rw [hp, ha]
  cases p <;> cases q <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem endorsement_unknown (h : Option (Option Nat)) (a : Option Nat) (n : Nat) :
    endorser.expected none a h = .undetermined ∧
    endorser.expected (some .legalEntity) (some n) h = .undetermined ∧
    endorser.expected (some .other) (some n) h = .undetermined ∧
    endorser.expected (some .individual) none h =
      FactStatus.undetermined.or (penaltyBar.expected h) ∧
    endorser.expected (some .individual) a none = (ageBar.expected a).or .undetermined ∧
    endorser.expected (some .individual) a (some none) = ageBar.expected a := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  change (ageBar.expected a).or .negated = _
  cases ageBar.expected a <;> rfl

@[legal_model, legal_non_action] inductive Host where
  | manager | telecom | internet
  deriving DecidableEq

@[legal_model] def hosts : LegalModel (List Host) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 45, "1"⟩,
        "公共场所的管理者或者电信业务经营者、互联网信息服务提供者对其明知或者应知的利用其场所或者信息传输、发布平台发送、发布违法广告的，应当予以制止。"⟩
     methods := [.literal]
     conclusion := "三类主体均须另核其场所或平台被利用的关联。"
     scopeNote := "不能仅凭平台名称推定主体资格。"
     externalFacts := ["各类别是否命中须逐一核实。"] },
   [.manager, .telecom, .internet]⟩

@[legal_model] def hostsMapping : LegalModel.EnumerationMapping hosts where
  entries := [("公共场所的管理者", [.manager]),
              ("电信业务经营者", [.telecom]),
              ("互联网信息服务提供者", [.internet])]

@[legal_model] def stopDuty : LegalModel ((Host → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := hosts.reading.source
     methods := [.literal]
     conclusion := "须利用该主体场所或信息传输、发布平台发送、发布违法广告，明知或应知任一即可。"
     scopeNote := "仅对已确认属于至少一类的主体判断，其他主体留未定。"
     externalFacts := ["各法定身份、利用关联、广告违法性、明知及应知。"] },
   fun role connected unlawful knows shouldKnow =>
     if anyFact hosts.expected role = .established then
       connected.and (unlawful.and (knows.or shouldKnow))
     else .undetermined⟩

theorem stop_iff (r : Host → FactStatus) (c u k s : FactStatus) :
    stopDuty.expected r c u k s = .established ↔
      (∃ x ∈ hosts.expected, r x = .established) ∧ c = .established ∧ u = .established ∧
        (k = .established ∨ s = .established) := by
  change (if anyFact hosts.expected r = .established then c.and (u.and (k.or s))
    else FactStatus.undetermined) = _ ↔ _
  split <;> simp_all [any_yes, FactStatus.and_eq_established_iff, or_yes]

example : stopDuty.expected (fun _ => .negated) .negated .negated .negated .negated =
    .undetermined := rfl

@[legal_model, legal_non_action] inductive Subject where
  | medical | drug | device | pesticide | veterinary | healthFood | otherRequired
  deriving DecidableEq

@[legal_model] def reviewScope : LegalModel (List Subject) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 46, "1"⟩,
        "发布医疗、药品、医疗器械、农药、兽药和保健食品广告，以及法律、行政法规规定应当进行审查的其他广告，应当在发布前由有关部门（以下称广告审查机关）对广告内容进行审查；未经审查，不得发布。"⟩
     methods := [.literal]
     conclusion := "六类及有法律、行政法规依据的其他广告，按每一广告对象分别查。"
     scopeNote := "其他广告须先查应审依据，未确认范围不得直接当作免审。"
     externalFacts := ["各类别是否命中须逐一核实。"] },
   [.medical, .drug, .device, .pesticide, .veterinary, .healthFood, .otherRequired]⟩

@[legal_model] def reviewScopeMapping : LegalModel.EnumerationMapping reviewScope where
  entries := [("医疗", [.medical]),
              ("药品", [.drug]),
              ("医疗器械", [.device]),
              ("农药", [.pesticide]),
              ("兽药", [.veterinary]),
              ("保健食品", [.healthFood]),
              ("法律、行政法规规定应当进行审查的其他广告", [.otherRequired])]

@[legal_model] def priorBarrier : LegalModel (Option Subject → FactStatus → FactStatus) :=
  ⟨{ source := reviewScope.reading.source
     methods := [.literal]
     conclusion := "应审广告未经有关机关事前内容审查即不得发布，事后补审不改变发布时状态。"
     scopeNote := "只核未经审查这一障碍，已审不代表批准。未知或未归入应审范围留未定。"
     externalFacts := ["已核定的应审类别、有关部门是否在发布前审查本次内容。"] },
   fun subject reviewedBefore => match subject with
     | none => .undetermined
     | some _ => reviewedBefore.not⟩

theorem prior_review (s : Subject) (r : FactStatus) :
    priorBarrier.expected (some s) .negated = .established ∧
    priorBarrier.expected (some s) .established = .negated ∧
    priorBarrier.expected (some s) .undetermined = .undetermined ∧
    priorBarrier.expected none r = .undetermined := ⟨rfl, rfl, rfl, rfl⟩

theorem checks_do_not_replace_review (s : Subject) :
    (businessCheck.expected .publisher .established .established .established
      .negated .negated).1 = .established ∧
    priorBarrier.expected (some s) .negated = .established := ⟨rfl, rfl⟩

@[legal_model] def nameScope : LegalModel (List Subject) :=
  ⟨{ source := ⟨⟨.pending "samr-order-21" "药品、医疗器械、保健食品、特殊医学用途配方食品广告审查管理暂行办法", "2020-03-01", 23, "1"⟩,
        "药品、医疗器械、保健食品和特殊医学用途配方食品广告中只宣传产品名称（含药品通用名称和药品商品名称）的，不再对其内容进行审查。"⟩
     methods := [.literal]
     supporting := [⟨reviewScope.reading.source, .relatedProvision, "只比较直接列名重合的类别。"⟩]
     conclusion := "取与第四十六条六类直接列名广告的交集，药名含通用名称和商品名称。"
     scopeNote := "特殊医学用途配方食品不在本交集，不据此否定其规章地位。"
     externalFacts := ["各类别是否命中须逐一核实。"] },
   [.drug, .device, .healthFood]⟩

@[legal_model] def nameScopeMapping : LegalModel.EnumerationMapping nameScope where
  entries := [("药品", [.drug]),
              ("医疗器械", [.device]),
              ("保健食品", [.healthFood])]

@[legal_model] def reviewComparison : LegalModel (Subject → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := reviewScope.reading.source
     methods := [.literal]
     supporting := [⟨nameScope.reading.source, .companionNorm, "市场监管总局令第21号第23条只宣传名称的特别处理。"⟩]
     conclusion := "首项只按法律一般文字，次项在直接重合类别中扣除规章明确不再审查内容的情形。"
     scopeNote := "两项均只问缺少事前内容审查的障碍。交集外不作第二项判断，不裁断规范适用或批准文号。"
     externalFacts := ["应审类别、是否只宣传名称、是否已由有关机关事前审查。"] },
   fun subject nameOnly reviewedBefore =>
     let general := priorBarrier.expected (some subject) reviewedBefore
     (general, if subject ∈ nameScope.expected then general.and nameOnly.not else .undetermined)⟩

theorem name_only_difference (s : Subject) (h : s ∈ nameScope.expected) :
    reviewComparison.expected s .established .negated = (.established, .negated) ∧
    reviewComparison.expected s .negated .negated = (.established, .established) ∧
    reviewComparison.expected s .undetermined .negated = (.established, .undetermined) := by
  simp only [reviewComparison, h, ite_true]
  exact ⟨rfl, rfl, rfl⟩

example : reviewComparison.expected .device .established .negated =
    (.established, .negated) := by decide

example : reviewComparison.expected .medical .established .negated =
    (.established, .undetermined) := by decide

-- 防止主法源与编号列项在调整引文时错挂到相邻条款。
example :
    [absolute.reading.source, placement.reading.source, clinical.reading.source,
     rxContent.reading.source, deviceBarrier.reading.source, health.reading.source,
     healthBarrier.reading.source, channels.reading.source, grounds.reading.source,
     roles.reading.source, ageBar.reading.source, persons.reading.source,
     hosts.reading.source, reviewScope.reading.source, nameScope.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(15,"1"), (15,"2"), (16,"1"), (16,"2"), (16,"3"), (18,"1"), (18,"2"),
     (22,"1"), (28,"2"), (34,"2"), (38,"2"), (38,"3"), (45,"1"), (46,"1"), (23,"1")] := rfl

example :
    (clinical.reading.supporting ++ health.reading.supporting ++
      grounds.reading.supporting ++ falseAd.reading.supporting).map
      (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
    [(16,"1.1"), (16,"1.2"), (16,"1.3"), (16,"1.4"), (16,"1.5"),
     (18,"1.1"), (18,"1.2"), (18,"1.3"), (18,"1.4"), (18,"1.5"), (18,"1.6"),
     (28,"2.1"), (28,"2.2"), (28,"2.3"), (28,"2.4"), (28,"2.5"), (28,"1")] := rfl

/-! ## NormVerify 法条对照投影（第15、16、18、22、28、34、38、45、46条） -/

@[legal_model, legal_non_action] inductive PublicationReviewNormClause where
  | art15p1AbsoluteProhibition
  | art15p2PrescriptionJournalOnly
  | art16p1IntroProhibitedContent
  | art16p1Item1Assurance
  | art16p1Item2CureRate
  | art16p1Item3Comparison
  | art16p1Item4Endorsement
  | art16p1Item5OtherStatutory
  | art16p2s1DrugInsertAndWarnings
  | art16p2s2PrescriptionAndOtcNotice
  | art16p3s1PersonalDeviceNotice
  | art16p3s2RegisteredDeviceCaution
  | art18p1IntroProhibitedContent
  | art18p1Item1Assurance
  | art18p1Item2DiseaseFunction
  | art18p1Item3HealthEssential
  | art18p1Item4Comparison
  | art18p1Item5Endorsement
  | art18p1Item6OtherStatutory
  | art18p2HealthFoodWarning
  | art22p1TobaccoChannelsAndMinors
  | art22p2DisguisedTobaccoPromotion
  | art22p3TobaccoNoticeProhibition
  | art28p1FalseAdDefinition
  | art28p2IntroFalseAdList
  | art28p2Item1Nonexistent
  | art28p2Item2MaterialMismatch
  | art28p2Item3FabricatedProof
  | art28p2Item4FabricatedEffect
  | art28p2Item5ResidualDeception
  | art34p1ManagementSystems
  | art34p2s1VerifyDocumentsAndContent
  | art34p2s2OperatorProhibition
  | art34p2s3PublisherProhibition
  | art38p1s1EndorserFactBasisDuty
  | art38p1s2EndorserPriorUseProhibition
  | art38p2UnderTenEndorserProhibition
  | art38p3ThreeYearPenaltyEndorserProhibition
  | art45p1HostStopUnlawfulAdDuty
  | art46p1s1PriorReviewProcedure
  | art46p1s2UnreviewedPublishProhibition
  deriving DecidableEq

@[legal_model] def art15p1Model : LegalModel (List PublicationReviewNormClause) :=
  absolute.reading.source.literalModel
    "麻醉药品等特殊药品、药品类易制毒化学品以及戒毒治疗药品、医疗器械和治疗方法不得作广告。"
    "仅核对第15条第1款。"
    [.art15p1AbsoluteProhibition]

@[legal_model] def art15p1Mapping : LegalModel.EnumerationMapping art15p1Model :=
  art15p1Model.mapSingleExplicit "麻醉药品、精神药品、医疗用毒性药品、放射性药品等特殊药品，药品类易制毒化学品，以及戒毒治疗的药品、医疗器械和治疗方法，不得作广告"
  [.art15p1AbsoluteProhibition]

@[norm_projection] def art15p1Projection : LegalModel.EnumerationProjection art15p1Model :=
  art15p1Mapping.statement .prohibition
    "麻醉药品、精神药品、医疗用毒性药品、放射性药品等特殊药品，药品类易制毒化学品，以及戒毒治疗的药品、医疗器械和治疗方法"
    (decode := art15p1Mapping.decodeExact
      "作广告"
      "麻醉药品、精神药品、医疗用毒性药品、放射性药品等特殊药品，药品类易制毒化学品，以及戒毒治疗的药品、医疗器械和治疗方法，不得作广告")

@[legal_model] def art15p2Model : LegalModel (List PublicationReviewNormClause) :=
  placement.reading.source.literalModel
    "前款规定以外的处方药只能在两部门共同指定的医学、药学专业刊物上作广告。"
    "仅核对第15条第2款。"
    [.art15p2PrescriptionJournalOnly]

@[legal_model] def art15p2Mapping : LegalModel.EnumerationMapping art15p2Model :=
  art15p2Model.mapSingleExplicit "前款规定以外的处方药，只能在国务院卫生行政部门和国务院药品监督管理部门共同指定的医学、药学专业刊物上作广告"
  [.art15p2PrescriptionJournalOnly]

@[norm_projection] def art15p2Projection : LegalModel.EnumerationProjection art15p2Model :=
  art15p2Mapping.statement .permission "前款规定以外的处方药"
    (decode := art15p2Mapping.decodeExact
      "在国务院卫生行政部门和国务院药品监督管理部门共同指定的医学、药学专业刊物上作广告"
      "前款规定以外的处方药，只能在国务院卫生行政部门和国务院药品监督管理部门共同指定的医学、药学专业刊物上作广告")
    (prerequisites := ["属于前款规定以外的处方药"])
    (territorialScope := some "国务院卫生行政部门和国务院药品监督管理部门共同指定的医学、药学专业刊物")

@[legal_model] def art16p1IntroModel : LegalModel (List PublicationReviewNormClause) :=
  clinical.reading.source.literalModel
    "医疗、药品、医疗器械广告不得含有第16条第1款所列内容。"
    "仅核对第16条第1款主干句。"
    [.art16p1IntroProhibitedContent]

@[legal_model] def art16p1IntroMapping : LegalModel.EnumerationMapping art16p1IntroModel :=
  art16p1IntroModel.mapSingleExplicit "医疗、药品、医疗器械广告不得含有下列内容：" [.art16p1IntroProhibitedContent]

@[norm_projection] def art16p1IntroProjection : LegalModel.EnumerationProjection art16p1IntroModel :=
  art16p1IntroMapping.statement .prohibition "医疗、药品、医疗器械广告"
    (decode := art16p1IntroMapping.decodeExact
      "含有下列内容：（一）表示功效、安全性的断言或者保证；（二）说明治愈率或者有效率；（三）与其他药品、医疗器械的功效和安全性或者其他医疗机构比较；（四）利用广告代言人作推荐、证明；（五）法律、行政法规规定禁止的其他内容"
      "医疗、药品、医疗器械广告不得含有下列内容：")

@[legal_model] def art16p1Item1Model : LegalModel (List PublicationReviewNormClause) :=
  (clinical.reading.source.atPosition 16 "1.1"
    "（一）表示功效、安全性的断言或者保证；").literalModel
    "第16条第1款第1项禁载表示功效、安全性的断言或者保证。"
    "逐项覆盖第16条第1款第1项原文。"
    [.art16p1Item1Assurance]

@[legal_model] def art16p1Item1Mapping : LegalModel.EnumerationMapping art16p1Item1Model :=
  art16p1Item1Model.mapSingleExplicit "（一）表示功效、安全性的断言或者保证；" [.art16p1Item1Assurance]

@[legal_model] def art16p1Item2Model : LegalModel (List PublicationReviewNormClause) :=
  (clinical.reading.source.atPosition 16 "1.2"
    "（二）说明治愈率或者有效率；").literalModel
    "第16条第1款第2项禁载说明治愈率或者有效率。"
    "逐项覆盖第16条第1款第2项原文。"
    [.art16p1Item2CureRate]

@[legal_model] def art16p1Item2Mapping : LegalModel.EnumerationMapping art16p1Item2Model :=
  art16p1Item2Model.mapSingleExplicit "（二）说明治愈率或者有效率；" [.art16p1Item2CureRate]

@[legal_model] def art16p1Item3Model : LegalModel (List PublicationReviewNormClause) :=
  (clinical.reading.source.atPosition 16 "1.3"
    "（三）与其他药品、医疗器械的功效和安全性或者其他医疗机构比较；").literalModel
    "第16条第1款第3项禁载与其他药品、医疗器械的功效和安全性或者其他医疗机构比较。"
    "逐项覆盖第16条第1款第3项原文。"
    [.art16p1Item3Comparison]

@[legal_model] def art16p1Item3Mapping : LegalModel.EnumerationMapping art16p1Item3Model :=
  art16p1Item3Model.mapSingleExplicit "（三）与其他药品、医疗器械的功效和安全性或者其他医疗机构比较；" [.art16p1Item3Comparison]

@[legal_model] def art16p1Item4Model : LegalModel (List PublicationReviewNormClause) :=
  (clinical.reading.source.atPosition 16 "1.4"
    "（四）利用广告代言人作推荐、证明；").literalModel
    "第16条第1款第4项禁载利用广告代言人作推荐、证明。"
    "逐项覆盖第16条第1款第4项原文。"
    [.art16p1Item4Endorsement]

@[legal_model] def art16p1Item4Mapping : LegalModel.EnumerationMapping art16p1Item4Model :=
  art16p1Item4Model.mapSingleExplicit "（四）利用广告代言人作推荐、证明；" [.art16p1Item4Endorsement]

@[legal_model] def art16p1Item5Model : LegalModel (List PublicationReviewNormClause) :=
  (clinical.reading.source.atPosition 16 "1.5"
    "（五）法律、行政法规规定禁止的其他内容。").literalModel
    "第16条第1款第5项禁载法律、行政法规规定禁止的其他内容。"
    "逐项覆盖第16条第1款第5项原文。"
    [.art16p1Item5OtherStatutory]

@[legal_model] def art16p1Item5Mapping : LegalModel.EnumerationMapping art16p1Item5Model :=
  art16p1Item5Model.mapSingleExplicit "（五）法律、行政法规规定禁止的其他内容。" [.art16p1Item5OtherStatutory]

@[legal_model] def art16p2s1Model : LegalModel (List PublicationReviewNormClause) :=
  (rxContent.reading.source.atPosition 16 "2"
    "药品广告的内容不得与国务院药品监督管理部门批准的说明书不一致，并应当显著标明禁忌、不良反应。").literalModel
    "药品广告内容不得与批准说明书不一致，并应显著标明禁忌、不良反应。"
    "仅核对第16条第2款第1句。"
    [.art16p2s1DrugInsertAndWarnings]

@[legal_model] def art16p2s1Mapping : LegalModel.EnumerationMapping art16p2s1Model :=
  art16p2s1Model.mapSingleExplicit "药品广告的内容不得与国务院药品监督管理部门批准的说明书不一致，并应当显著标明禁忌、不良反应" [.art16p2s1DrugInsertAndWarnings]

@[norm_projection] def art16p2s1Projection : LegalModel.EnumerationProjection art16p2s1Model :=
  art16p2s1Mapping.statement .duty "药品广告"
    (decode := art16p2s1Mapping.decodeExact
      "内容不得与国务院药品监督管理部门批准的说明书不一致，并应当显著标明禁忌、不良反应"
      "药品广告的内容不得与国务院药品监督管理部门批准的说明书不一致，并应当显著标明禁忌、不良反应")

@[legal_model] def art16p2s2Model : LegalModel (List PublicationReviewNormClause) :=
  (rxContent.reading.source.atPosition 16 "2"
    "处方药广告应当显著标明“本广告仅供医学药学专业人士阅读”，非处方药广告应当显著标明“请按药品说明书或者在药师指导下购买和使用”。").literalModel
    "处方药广告与非处方药广告应当分别显著标明法定提示语。"
    "仅核对第16条第2款第2句。"
    [.art16p2s2PrescriptionAndOtcNotice]

@[legal_model] def art16p2s2Mapping : LegalModel.EnumerationMapping art16p2s2Model :=
  art16p2s2Model.mapSingleExplicit "处方药广告应当显著标明“本广告仅供医学药学专业人士阅读”，非处方药广告应当显著标明“请按药品说明书或者在药师指导下购买和使用”"
  [.art16p2s2PrescriptionAndOtcNotice]

@[norm_projection] def art16p2s2Projection : LegalModel.EnumerationProjection art16p2s2Model :=
  art16p2s2Mapping.statement .duty "处方药广告"
    (decode := art16p2s2Mapping.decodeExact
      "显著标明“本广告仅供医学药学专业人士阅读”"
      "处方药广告应当显著标明“本广告仅供医学药学专业人士阅读”，非处方药广告应当显著标明“请按药品说明书或者在药师指导下购买和使用”")

@[legal_model] def art16p3s1Model : LegalModel (List PublicationReviewNormClause) :=
  (deviceBarrier.reading.source.atPosition 16 "3"
    "推荐给个人自用的医疗器械的广告，应当显著标明“请仔细阅读产品说明书或者在医务人员的指导下购买和使用”。").literalModel
    "推荐给个人自用的医疗器械广告应当显著标明阅读说明书或在医务人员指导下购买和使用提示。"
    "仅核对第16条第3款第1句。"
    [.art16p3s1PersonalDeviceNotice]

@[legal_model] def art16p3s1Mapping : LegalModel.EnumerationMapping art16p3s1Model :=
  art16p3s1Model.mapSingleExplicit "推荐给个人自用的医疗器械的广告，应当显著标明“请仔细阅读产品说明书或者在医务人员的指导下购买和使用”"
  [.art16p3s1PersonalDeviceNotice]

@[norm_projection] def art16p3s1Projection : LegalModel.EnumerationProjection art16p3s1Model :=
  art16p3s1Mapping.statement .duty "推荐给个人自用的医疗器械的广告"
    (decode := art16p3s1Mapping.decodeExact
      "显著标明“请仔细阅读产品说明书或者在医务人员的指导下购买和使用”"
      "推荐给个人自用的医疗器械的广告，应当显著标明“请仔细阅读产品说明书或者在医务人员的指导下购买和使用”")

@[legal_model] def art16p3s2Model : LegalModel (List PublicationReviewNormClause) :=
  (deviceBarrier.reading.source.atPosition 16 "3"
    "医疗器械产品注册证明文件中有禁忌内容、注意事项的，广告中应当显著标明“禁忌内容或者注意事项详见说明书”。").literalModel
    "注册证明文件载有禁忌内容、注意事项的医疗器械广告应当显著标明详见说明书提示。"
    "仅核对第16条第3款第2句。"
    [.art16p3s2RegisteredDeviceCaution]

@[legal_model] def art16p3s2Mapping : LegalModel.EnumerationMapping art16p3s2Model :=
  art16p3s2Model.mapSingleExplicit "医疗器械产品注册证明文件中有禁忌内容、注意事项的，广告中应当显著标明“禁忌内容或者注意事项详见说明书”"
  [.art16p3s2RegisteredDeviceCaution]

@[norm_projection] def art16p3s2Projection : LegalModel.EnumerationProjection art16p3s2Model :=
  art16p3s2Mapping.statement .duty "医疗器械广告"
    (decode := art16p3s2Mapping.decodeExact
      "显著标明“禁忌内容或者注意事项详见说明书”"
      "医疗器械产品注册证明文件中有禁忌内容、注意事项的，广告中应当显著标明“禁忌内容或者注意事项详见说明书”")
    (prerequisites := ["医疗器械产品注册证明文件中有禁忌内容、注意事项"])

@[legal_model] def art18p1IntroModel : LegalModel (List PublicationReviewNormClause) :=
  health.reading.source.literalModel
    "保健食品广告不得含有第18条第1款所列内容。"
    "仅核对第18条第1款主干句。"
    [.art18p1IntroProhibitedContent]

@[legal_model] def art18p1IntroMapping : LegalModel.EnumerationMapping art18p1IntroModel :=
  art18p1IntroModel.mapSingleExplicit "保健食品广告不得含有下列内容：" [.art18p1IntroProhibitedContent]

@[norm_projection] def art18p1IntroProjection : LegalModel.EnumerationProjection art18p1IntroModel :=
  art18p1IntroMapping.statement .prohibition "保健食品广告"
    (decode := art18p1IntroMapping.decodeExact
      "含有下列内容：（一）表示功效、安全性的断言或者保证；（二）涉及疾病预防、治疗功能；（三）声称或者暗示广告商品为保障健康所必需；（四）与药品、其他保健食品进行比较；（五）利用广告代言人作推荐、证明；（六）法律、行政法规规定禁止的其他内容"
      "保健食品广告不得含有下列内容：")

@[legal_model] def art18p1Item1Model : LegalModel (List PublicationReviewNormClause) :=
  (health.reading.source.atPosition 18 "1.1"
    "（一）表示功效、安全性的断言或者保证；").literalModel
    "第18条第1款第1项禁载表示功效、安全性的断言或者保证。"
    "逐项覆盖第18条第1款第1项原文。"
    [.art18p1Item1Assurance]

@[legal_model] def art18p1Item1Mapping : LegalModel.EnumerationMapping art18p1Item1Model :=
  art18p1Item1Model.mapSingleExplicit "（一）表示功效、安全性的断言或者保证；" [.art18p1Item1Assurance]

@[legal_model] def art18p1Item2Model : LegalModel (List PublicationReviewNormClause) :=
  (health.reading.source.atPosition 18 "1.2"
    "（二）涉及疾病预防、治疗功能；").literalModel
    "第18条第1款第2项禁载涉及疾病预防、治疗功能。"
    "逐项覆盖第18条第1款第2项原文。"
    [.art18p1Item2DiseaseFunction]

@[legal_model] def art18p1Item2Mapping : LegalModel.EnumerationMapping art18p1Item2Model :=
  art18p1Item2Model.mapSingleExplicit "（二）涉及疾病预防、治疗功能；" [.art18p1Item2DiseaseFunction]

@[legal_model] def art18p1Item3Model : LegalModel (List PublicationReviewNormClause) :=
  (health.reading.source.atPosition 18 "1.3"
    "（三）声称或者暗示广告商品为保障健康所必需；").literalModel
    "第18条第1款第3项禁载声称或者暗示广告商品为保障健康所必需。"
    "逐项覆盖第18条第1款第3项原文。"
    [.art18p1Item3HealthEssential]

@[legal_model] def art18p1Item3Mapping : LegalModel.EnumerationMapping art18p1Item3Model :=
  art18p1Item3Model.mapSingleExplicit "（三）声称或者暗示广告商品为保障健康所必需；" [.art18p1Item3HealthEssential]

@[legal_model] def art18p1Item4Model : LegalModel (List PublicationReviewNormClause) :=
  (health.reading.source.atPosition 18 "1.4"
    "（四）与药品、其他保健食品进行比较；").literalModel
    "第18条第1款第4项禁载与药品、其他保健食品进行比较。"
    "逐项覆盖第18条第1款第4项原文。"
    [.art18p1Item4Comparison]

@[legal_model] def art18p1Item4Mapping : LegalModel.EnumerationMapping art18p1Item4Model :=
  art18p1Item4Model.mapSingleExplicit "（四）与药品、其他保健食品进行比较；" [.art18p1Item4Comparison]

@[legal_model] def art18p1Item5Model : LegalModel (List PublicationReviewNormClause) :=
  (health.reading.source.atPosition 18 "1.5"
    "（五）利用广告代言人作推荐、证明；").literalModel
    "第18条第1款第5项禁载利用广告代言人作推荐、证明。"
    "逐项覆盖第18条第1款第5项原文。"
    [.art18p1Item5Endorsement]

@[legal_model] def art18p1Item5Mapping : LegalModel.EnumerationMapping art18p1Item5Model :=
  art18p1Item5Model.mapSingleExplicit "（五）利用广告代言人作推荐、证明；" [.art18p1Item5Endorsement]

@[legal_model] def art18p1Item6Model : LegalModel (List PublicationReviewNormClause) :=
  (health.reading.source.atPosition 18 "1.6"
    "（六）法律、行政法规规定禁止的其他内容。").literalModel
    "第18条第1款第6项禁载法律、行政法规规定禁止的其他内容。"
    "逐项覆盖第18条第1款第6项原文。"
    [.art18p1Item6OtherStatutory]

@[legal_model] def art18p1Item6Mapping : LegalModel.EnumerationMapping art18p1Item6Model :=
  art18p1Item6Model.mapSingleExplicit "（六）法律、行政法规规定禁止的其他内容。" [.art18p1Item6OtherStatutory]

@[legal_model] def art18p2Model : LegalModel (List PublicationReviewNormClause) :=
  healthBarrier.reading.source.literalModel
    "保健食品广告应当显著标明本品不能代替药物。"
    "仅核对第18条第2款。"
    [.art18p2HealthFoodWarning]

@[legal_model] def art18p2Mapping : LegalModel.EnumerationMapping art18p2Model :=
  art18p2Model.mapSingleExplicit "保健食品广告应当显著标明“本品不能代替药物”" [.art18p2HealthFoodWarning]

@[norm_projection] def art18p2Projection : LegalModel.EnumerationProjection art18p2Model :=
  art18p2Mapping.statement .duty "保健食品广告"
    (decode := art18p2Mapping.decodeExact
      "显著标明“本品不能代替药物”"
      "保健食品广告应当显著标明“本品不能代替药物”")

@[legal_model] def art22p1Model : LegalModel (List PublicationReviewNormClause) :=
  channels.reading.source.literalModel
    "禁止在大众传播媒介、公共场所、公共交通工具、户外发布烟草广告，禁止向未成年人发送任何形式的烟草广告。"
    "仅核对第22条第1款。"
    [.art22p1TobaccoChannelsAndMinors]

@[legal_model] def art22p1Mapping : LegalModel.EnumerationMapping art22p1Model :=
  art22p1Model.mapSingleExplicit "禁止在大众传播媒介或者公共场所、公共交通工具、户外发布烟草广告。禁止向未成年人发送任何形式的烟草广告"
  [.art22p1TobaccoChannelsAndMinors]

@[norm_projection] def art22p1Projection : LegalModel.EnumerationProjection art22p1Model :=
  art22p1Mapping.statement .prohibition "任何单位或个人"
    (decode := art22p1Mapping.decodeExact
      "在大众传播媒介或者公共场所、公共交通工具、户外发布烟草广告；向未成年人发送任何形式的烟草广告"
      "禁止在大众传播媒介或者公共场所、公共交通工具、户外发布烟草广告。禁止向未成年人发送任何形式的烟草广告")
    (territorialScope := some "大众传播媒介或者公共场所、公共交通工具、户外；未成年人")

@[legal_model] def art22p2Model : LegalModel (List PublicationReviewNormClause) :=
  (channels.reading.source.atPosition 22 "2"
    "禁止利用其他商品或者服务的广告、公益广告，宣传烟草制品名称、商标、包装、装潢以及类似内容。").literalModel
    "禁止利用其他商品或服务广告、公益广告变相宣传烟草制品名称、商标、包装、装潢及类似内容。"
    "仅核对第22条第2款。"
    [.art22p2DisguisedTobaccoPromotion]

@[legal_model] def art22p2Mapping : LegalModel.EnumerationMapping art22p2Model :=
  art22p2Model.mapSingleExplicit "禁止利用其他商品或者服务的广告、公益广告，宣传烟草制品名称、商标、包装、装潢以及类似内容" [.art22p2DisguisedTobaccoPromotion]

@[norm_projection] def art22p2Projection : LegalModel.EnumerationProjection art22p2Model :=
  art22p2Mapping.statement .prohibition "任何单位或个人"
    (decode := art22p2Mapping.decodeExact
      "利用其他商品或者服务的广告、公益广告，宣传烟草制品名称、商标、包装、装潢以及类似内容"
      "禁止利用其他商品或者服务的广告、公益广告，宣传烟草制品名称、商标、包装、装潢以及类似内容")

@[legal_model] def art22p3Model : LegalModel (List PublicationReviewNormClause) :=
  (channels.reading.source.atPosition 22 "3"
    "烟草制品生产者或者销售者发布的迁址、更名、招聘等启事中，不得含有烟草制品名称、商标、包装、装潢以及类似内容。").literalModel
    "烟草制品生产者或销售者发布的迁址、更名、招聘等启事中不得含有烟草制品名称、商标、包装、装潢及类似内容。"
    "仅核对第22条第3款。"
    [.art22p3TobaccoNoticeProhibition]

@[legal_model] def art22p3Mapping : LegalModel.EnumerationMapping art22p3Model :=
  art22p3Model.mapSingleExplicit "烟草制品生产者或者销售者发布的迁址、更名、招聘等启事中，不得含有烟草制品名称、商标、包装、装潢以及类似内容"
  [.art22p3TobaccoNoticeProhibition]

@[norm_projection] def art22p3Projection : LegalModel.EnumerationProjection art22p3Model :=
  art22p3Mapping.statement .prohibition "烟草制品生产者或者销售者"
    (decode := art22p3Mapping.decodeExact
      "在发布的迁址、更名、招聘等启事中含有烟草制品名称、商标、包装、装潢以及类似内容"
      "烟草制品生产者或者销售者发布的迁址、更名、招聘等启事中，不得含有烟草制品名称、商标、包装、装潢以及类似内容")
    (prerequisites := ["发布迁址、更名、招聘等启事"])

@[legal_model] def art28p1Model : LegalModel (List PublicationReviewNormClause) :=
  (grounds.reading.source.atPosition 28 "1"
    "广告以虚假或者引人误解的内容欺骗、误导消费者的，构成虚假广告。").literalModel
    "广告以虚假或者引人误解的内容欺骗、误导消费者的构成虚假广告。"
    "仅核对第28条第1款。"
    [.art28p1FalseAdDefinition]

@[legal_model] def art28p1Mapping : LegalModel.EnumerationMapping art28p1Model :=
  art28p1Model.mapSingleExplicit "广告以虚假或者引人误解的内容欺骗、误导消费者的，构成虚假广告" [.art28p1FalseAdDefinition]

@[norm_projection] def art28p1Projection : LegalModel.EnumerationProjection art28p1Model :=
  art28p1Mapping.statement .composition "广告"
    (decode := art28p1Mapping.decodeExact
      "以虚假或者引人误解的内容欺骗、误导消费者的，构成虚假广告"
      "广告以虚假或者引人误解的内容欺骗、误导消费者的，构成虚假广告")

@[legal_model] def art28p2IntroModel : LegalModel (List PublicationReviewNormClause) :=
  grounds.reading.source.literalModel
    "广告有第28条第2款所列情形之一的为虚假广告。"
    "仅核对第28条第2款主干句。"
    [.art28p2IntroFalseAdList]

@[legal_model] def art28p2IntroMapping : LegalModel.EnumerationMapping art28p2IntroModel :=
  art28p2IntroModel.mapSingleExplicit "广告有下列情形之一的，为虚假广告：" [.art28p2IntroFalseAdList]

@[norm_projection] def art28p2IntroProjection : LegalModel.EnumerationProjection art28p2IntroModel :=
  art28p2IntroMapping.statement .composition "广告"
    (decode := art28p2IntroMapping.decodeExact
      "有下列情形之一的，为虚假广告"
      "广告有下列情形之一的，为虚假广告：")

@[legal_model] def art28p2Item1Model : LegalModel (List PublicationReviewNormClause) :=
  (grounds.reading.source.atPosition 28 "2.1"
    "（一）商品或者服务不存在的；").literalModel
    "第28条第2款第1项规定商品或者服务不存在的为虚假广告。"
    "仅核对第28条第2款第1项。"
    [.art28p2Item1Nonexistent]

@[legal_model] def art28p2Item1Mapping : LegalModel.EnumerationMapping art28p2Item1Model :=
  art28p2Item1Model.mapSingleExplicit "（一）商品或者服务不存在的；" [.art28p2Item1Nonexistent]

@[norm_projection] def art28p2Item1Projection : LegalModel.EnumerationProjection art28p2Item1Model :=
  art28p2Item1Mapping.statement .composition "广告"
    (decode := art28p2Item1Mapping.decodeExact
      "商品或者服务不存在的，为虚假广告"
      "（一）商品或者服务不存在的；")

@[legal_model] def art28p2Item2Model : LegalModel (List PublicationReviewNormClause) :=
  (grounds.reading.source.atPosition 28 "2.2"
    "（二）商品的性能、功能、产地、用途、质量、规格、成分、价格、生产者、有效期限、销售状况、曾获荣誉等信息，或者服务的内容、提供者、形式、质量、价格、销售状况、曾获荣誉等信息，以及与商品或者服务有关的允诺等信息与实际情况不符，对购买行为有实质性影响的；").literalModel
    "第28条第2款第2项规定商品或服务信息及允诺与实际不符且对购买行为有实质影响的为虚假广告。"
    "仅核对第28条第2款第2项。"
    [.art28p2Item2MaterialMismatch]

@[legal_model] def art28p2Item2Mapping : LegalModel.EnumerationMapping art28p2Item2Model :=
  art28p2Item2Model.mapSingleExplicit "（二）商品的性能、功能、产地、用途、质量、规格、成分、价格、生产者、有效期限、销售状况、曾获荣誉等信息，或者服务的内容、提供者、形式、质量、价格、销售状况、曾获荣誉等信息，以及与商品或者服务有关的允诺等信息与实际情况不符，对购买行为有实质性影响的；"
  [.art28p2Item2MaterialMismatch]

@[norm_projection] def art28p2Item2Projection : LegalModel.EnumerationProjection art28p2Item2Model :=
  art28p2Item2Mapping.statement .composition "广告"
    (decode := art28p2Item2Mapping.decodeExact
      "商品或者服务的相关信息与实际情况不符，对购买行为有实质性影响的，为虚假广告"
      "（二）商品的性能、功能、产地、用途、质量、规格、成分、价格、生产者、有效期限、销售状况、曾获荣誉等信息，或者服务的内容、提供者、形式、质量、价格、销售状况、曾获荣誉等信息，以及与商品或者服务有关的允诺等信息与实际情况不符，对购买行为有实质性影响的；")

@[legal_model] def art28p2Item3Model : LegalModel (List PublicationReviewNormClause) :=
  (grounds.reading.source.atPosition 28 "2.3"
    "（三）使用虚构、伪造或者无法验证的科研成果、统计资料、调查结果、文摘、引用语等信息作证明材料的；").literalModel
    "第28条第2款第3项规定使用虚构、伪造或无法验证材料作证明材料的为虚假广告。"
    "仅核对第28条第2款第3项。"
    [.art28p2Item3FabricatedProof]

@[legal_model] def art28p2Item3Mapping : LegalModel.EnumerationMapping art28p2Item3Model :=
  art28p2Item3Model.mapSingleExplicit "（三）使用虚构、伪造或者无法验证的科研成果、统计资料、调查结果、文摘、引用语等信息作证明材料的；"
  [.art28p2Item3FabricatedProof]

@[norm_projection] def art28p2Item3Projection : LegalModel.EnumerationProjection art28p2Item3Model :=
  art28p2Item3Mapping.statement .composition "广告"
    (decode := art28p2Item3Mapping.decodeExact
      "使用虚构、伪造或者无法验证的科研成果、统计资料、调查结果、文摘、引用语等信息作证明材料的，为虚假广告"
      "（三）使用虚构、伪造或者无法验证的科研成果、统计资料、调查结果、文摘、引用语等信息作证明材料的；")

@[legal_model] def art28p2Item4Model : LegalModel (List PublicationReviewNormClause) :=
  (grounds.reading.source.atPosition 28 "2.4"
    "（四）虚构使用商品或者接受服务的效果的；").literalModel
    "第28条第2款第4项规定虚构使用商品或者接受服务效果的为虚假广告。"
    "仅核对第28条第2款第4项。"
    [.art28p2Item4FabricatedEffect]

@[legal_model] def art28p2Item4Mapping : LegalModel.EnumerationMapping art28p2Item4Model :=
  art28p2Item4Model.mapSingleExplicit "（四）虚构使用商品或者接受服务的效果的；" [.art28p2Item4FabricatedEffect]

@[norm_projection] def art28p2Item4Projection : LegalModel.EnumerationProjection art28p2Item4Model :=
  art28p2Item4Mapping.statement .composition "广告"
    (decode := art28p2Item4Mapping.decodeExact
      "虚构使用商品或者接受服务的效果的，为虚假广告"
      "（四）虚构使用商品或者接受服务的效果的；")

@[legal_model] def art28p2Item5Model : LegalModel (List PublicationReviewNormClause) :=
  (grounds.reading.source.atPosition 28 "2.5"
    "（五）以虚假或者引人误解的内容欺骗、误导消费者的其他情形。").literalModel
    "第28条第2款第5项规定以虚假或引人误解内容欺骗、误导消费者的其他情形为虚假广告。"
    "仅核对第28条第2款第5项。"
    [.art28p2Item5ResidualDeception]

@[legal_model] def art28p2Item5Mapping : LegalModel.EnumerationMapping art28p2Item5Model :=
  art28p2Item5Model.mapSingleExplicit "（五）以虚假或者引人误解的内容欺骗、误导消费者的其他情形。" [.art28p2Item5ResidualDeception]

@[norm_projection] def art28p2Item5Projection : LegalModel.EnumerationProjection art28p2Item5Model :=
  art28p2Item5Mapping.statement .composition "广告"
    (decode := art28p2Item5Mapping.decodeExact
      "以虚假或者引人误解的内容欺骗、误导消费者的其他情形，为虚假广告"
      "（五）以虚假或者引人误解的内容欺骗、误导消费者的其他情形。")

@[legal_model] def art34p1Model : LegalModel (List PublicationReviewNormClause) :=
  (roles.reading.source.atPosition 34 "1"
    "广告经营者、广告发布者应当按照国家有关规定，建立、健全广告业务的承接登记、审核、档案管理制度。").literalModel
    "广告经营者、广告发布者应当按规定建立、健全广告业务承接登记、审核、档案管理制度。"
    "仅核对第34条第1款。"
    [.art34p1ManagementSystems]

@[legal_model] def art34p1Mapping : LegalModel.EnumerationMapping art34p1Model :=
  art34p1Model.mapSingleExplicit "广告经营者、广告发布者应当按照国家有关规定，建立、健全广告业务的承接登记、审核、档案管理制度" [.art34p1ManagementSystems]

@[norm_projection] def art34p1Projection : LegalModel.EnumerationProjection art34p1Model :=
  art34p1Mapping.statement .duty "广告经营者、广告发布者"
    (decode := art34p1Mapping.decodeExact
      "建立、健全广告业务的承接登记、审核、档案管理制度"
      "广告经营者、广告发布者应当按照国家有关规定，建立、健全广告业务的承接登记、审核、档案管理制度")
    (prerequisites := ["按照国家有关规定"])

@[legal_model] def art34p2s1Model : LegalModel (List PublicationReviewNormClause) :=
  (roles.reading.source.atPosition 34 "2"
    "广告经营者、广告发布者依据法律、行政法规查验有关证明文件，核对广告内容。").literalModel
    "广告经营者、广告发布者依据法律、行政法规查验有关证明文件并核对广告内容。"
    "仅核对第34条第2款第1句。"
    [.art34p2s1VerifyDocumentsAndContent]

@[legal_model] def art34p2s1Mapping : LegalModel.EnumerationMapping art34p2s1Model :=
  art34p2s1Model.mapSingleExplicit "广告经营者、广告发布者依据法律、行政法规查验有关证明文件，核对广告内容" [.art34p2s1VerifyDocumentsAndContent]

@[norm_projection] def art34p2s1Projection : LegalModel.EnumerationProjection art34p2s1Model :=
  art34p2s1Mapping.statement .duty "广告经营者、广告发布者"
    (decode := art34p2s1Mapping.decodeExact
      "依据法律、行政法规查验有关证明文件，核对广告内容"
      "广告经营者、广告发布者依据法律、行政法规查验有关证明文件，核对广告内容")

@[legal_model] def art34p2s2Model : LegalModel (List PublicationReviewNormClause) :=
  (roles.reading.source.atPosition 34 "2"
    "对内容不符或者证明文件不全的广告，广告经营者不得提供设计、制作、代理服务").literalModel
    "对内容不符或者证明文件不全的广告，广告经营者不得提供设计、制作、代理服务。"
    "仅核对第34条第2款第2句前半段。"
    [.art34p2s2OperatorProhibition]

@[legal_model] def art34p2s2Mapping : LegalModel.EnumerationMapping art34p2s2Model :=
  art34p2s2Model.mapSingleExplicit "对内容不符或者证明文件不全的广告，广告经营者不得提供设计、制作、代理服务" [.art34p2s2OperatorProhibition]

@[norm_projection] def art34p2s2Projection : LegalModel.EnumerationProjection art34p2s2Model :=
  art34p2s2Mapping.statement .prohibition "广告经营者"
    (decode := art34p2s2Mapping.decodeExact
      "对内容不符或者证明文件不全的广告提供设计、制作、代理服务"
      "对内容不符或者证明文件不全的广告，广告经营者不得提供设计、制作、代理服务")
    (prerequisites := ["广告内容不符或者证明文件不全"])

@[legal_model] def art34p2s3Model : LegalModel (List PublicationReviewNormClause) :=
  (roles.reading.source.atPosition 34 "2"
    "广告发布者不得发布。").literalModel
    "对内容不符或者证明文件不全的广告，广告发布者不得发布。"
    "仅核对第34条第2款第2句后半段。"
    [.art34p2s3PublisherProhibition]

@[legal_model] def art34p2s3Mapping : LegalModel.EnumerationMapping art34p2s3Model :=
  art34p2s3Model.mapSingleExplicit "广告发布者不得发布" [.art34p2s3PublisherProhibition]

@[norm_projection] def art34p2s3Projection : LegalModel.EnumerationProjection art34p2s3Model :=
  art34p2s3Mapping.statement .prohibition "广告发布者"
    (decode := art34p2s3Mapping.decodeExact
      "发布内容不符或者证明文件不全的广告"
      "广告发布者不得发布")
    (prerequisites := ["广告内容不符或者证明文件不全"])

@[legal_model] def art38p1s1Model : LegalModel (List PublicationReviewNormClause) :=
  (ageBar.reading.source.atPosition 38 "1"
    "广告代言人在广告中对商品、服务作推荐、证明，应当依据事实，符合本法和有关法律、行政法规规定").literalModel
    "广告代言人作推荐、证明应当依据事实并符合本法和有关法律、行政法规规定。"
    "仅核对第38条第1款前半段。"
    [.art38p1s1EndorserFactBasisDuty]

@[legal_model] def art38p1s1Mapping : LegalModel.EnumerationMapping art38p1s1Model :=
  art38p1s1Model.mapSingleExplicit "广告代言人在广告中对商品、服务作推荐、证明，应当依据事实，符合本法和有关法律、行政法规规定" [.art38p1s1EndorserFactBasisDuty]

@[norm_projection] def art38p1s1Projection : LegalModel.EnumerationProjection art38p1s1Model :=
  art38p1s1Mapping.statement .duty "广告代言人"
    (decode := art38p1s1Mapping.decodeExact
      "在广告中对商品、服务作推荐、证明应当依据事实，符合本法和有关法律、行政法规规定"
      "广告代言人在广告中对商品、服务作推荐、证明，应当依据事实，符合本法和有关法律、行政法规规定")
    (prerequisites := ["在广告中对商品、服务作推荐、证明"])

@[legal_model] def art38p1s2Model : LegalModel (List PublicationReviewNormClause) :=
  (ageBar.reading.source.atPosition 38 "1"
    "并不得为其未使用过的商品或者未接受过的服务作推荐、证明。").literalModel
    "广告代言人不得为其未使用过的商品或者未接受过的服务作推荐、证明。"
    "仅核对第38条第1款后半段。"
    [.art38p1s2EndorserPriorUseProhibition]

@[legal_model] def art38p1s2Mapping : LegalModel.EnumerationMapping art38p1s2Model :=
  art38p1s2Model.mapSingleExplicit "并不得为其未使用过的商品或者未接受过的服务作推荐、证明" [.art38p1s2EndorserPriorUseProhibition]

@[norm_projection] def art38p1s2Projection : LegalModel.EnumerationProjection art38p1s2Model :=
  art38p1s2Mapping.statement .prohibition "广告代言人"
    (decode := art38p1s2Mapping.decodeExact
      "为其未使用过的商品或者未接受过的服务作推荐、证明"
      "并不得为其未使用过的商品或者未接受过的服务作推荐、证明")

@[legal_model] def art38p2Model : LegalModel (List PublicationReviewNormClause) :=
  ageBar.reading.source.literalModel
    "不得利用不满十周岁的未成年人作为广告代言人。"
    "仅核对第38条第2款。"
    [.art38p2UnderTenEndorserProhibition]

@[legal_model] def art38p2Mapping : LegalModel.EnumerationMapping art38p2Model :=
  art38p2Model.mapSingleExplicit "不得利用不满十周岁的未成年人作为广告代言人" [.art38p2UnderTenEndorserProhibition]

@[norm_projection] def art38p2Projection : LegalModel.EnumerationProjection art38p2Model :=
  art38p2Mapping.statement .prohibition "任何单位或者个人"
    (decode := art38p2Mapping.decodeExact
      "利用不满十周岁的未成年人作为广告代言人"
      "不得利用不满十周岁的未成年人作为广告代言人")
    (quantityConstraint := some "不满十周岁")

@[legal_model] def art38p3Model : LegalModel (List PublicationReviewNormClause) :=
  persons.reading.source.literalModel
    "对在虚假广告中作推荐、证明受到行政处罚未满三年的自然人、法人或者其他组织不得利用其作为广告代言人。"
    "仅核对第38条第3款。"
    [.art38p3ThreeYearPenaltyEndorserProhibition]

@[legal_model] def art38p3Mapping : LegalModel.EnumerationMapping art38p3Model :=
  art38p3Model.mapSingleExplicit "对在虚假广告中作推荐、证明受到行政处罚未满三年的自然人、法人或者其他组织，不得利用其作为广告代言人"
  [.art38p3ThreeYearPenaltyEndorserProhibition]

@[norm_projection] def art38p3Projection : LegalModel.EnumerationProjection art38p3Model :=
  art38p3Mapping.statement .prohibition "任何单位或者个人"
    (decode := art38p3Mapping.decodeExact
      "利用在虚假广告中作推荐、证明受到行政处罚未满三年的自然人、法人或者其他组织作为广告代言人"
      "对在虚假广告中作推荐、证明受到行政处罚未满三年的自然人、法人或者其他组织，不得利用其作为广告代言人")
    (prerequisites := ["该自然人、法人或者其他组织在虚假广告中作推荐、证明受到行政处罚未满三年"])
    (proceduralTiming := some "未满三年")
    (quantityConstraint := some "三年")

@[legal_model] def art45p1Model : LegalModel (List PublicationReviewNormClause) :=
  hosts.reading.source.literalModel
    "公共场所管理者、电信业务经营者、互联网信息服务提供者对明知或应知的违法广告发送、发布应当予以制止。"
    "仅核对第45条第1款。"
    [.art45p1HostStopUnlawfulAdDuty]

@[legal_model] def art45p1Mapping : LegalModel.EnumerationMapping art45p1Model :=
  art45p1Model.mapSingleExplicit "公共场所的管理者或者电信业务经营者、互联网信息服务提供者对其明知或者应知的利用其场所或者信息传输、发布平台发送、发布违法广告的，应当予以制止"
  [.art45p1HostStopUnlawfulAdDuty]

@[norm_projection] def art45p1Projection : LegalModel.EnumerationProjection art45p1Model :=
  art45p1Mapping.statement .duty "公共场所的管理者或者电信业务经营者、互联网信息服务提供者"
    (decode := art45p1Mapping.decodeExact
      "对其明知或者应知的利用其场所或者信息传输、发布平台发送、发布违法广告的行为予以制止"
      "公共场所的管理者或者电信业务经营者、互联网信息服务提供者对其明知或者应知的利用其场所或者信息传输、发布平台发送、发布违法广告的，应当予以制止")
    (prerequisites := ["明知或者应知利用其场所或者信息传输、发布平台发送、发布违法广告"])

@[legal_model] def art46p1s1Model : LegalModel (List PublicationReviewNormClause) :=
  (reviewScope.reading.source.atPosition 46 "1"
    "发布医疗、药品、医疗器械、农药、兽药和保健食品广告，以及法律、行政法规规定应当进行审查的其他广告，应当在发布前由有关部门（以下称广告审查机关）对广告内容进行审查；").literalModel
    "发布六类法定广告及法律、行政法规规定应审的其他广告须在发布前由广告审查机关审查。"
    "仅核对第46条第1款前半段。"
    [.art46p1s1PriorReviewProcedure]

@[legal_model] def art46p1s1Mapping : LegalModel.EnumerationMapping art46p1s1Model :=
  art46p1s1Model.mapSingleExplicit "发布医疗、药品、医疗器械、农药、兽药和保健食品广告，以及法律、行政法规规定应当进行审查的其他广告，应当在发布前由有关部门（以下称广告审查机关）对广告内容进行审查；"
  [.art46p1s1PriorReviewProcedure]

@[norm_projection] def art46p1s1Projection : LegalModel.EnumerationProjection art46p1s1Model :=
  art46p1s1Mapping.statement .procedure "广告审查机关"
    (decode := art46p1s1Mapping.decodeExact
      "对广告内容进行审查"
      "发布医疗、药品、医疗器械、农药、兽药和保健食品广告，以及法律、行政法规规定应当进行审查的其他广告，应当在发布前由有关部门（以下称广告审查机关）对广告内容进行审查；")
    (prerequisites := ["发布医疗、药品、医疗器械、农药、兽药和保健食品广告，以及法律、行政法规规定应当进行审查的其他广告"])
    (proceduralTiming := some "发布前")

@[legal_model] def art46p1s2Model : LegalModel (List PublicationReviewNormClause) :=
  (reviewScope.reading.source.atPosition 46 "1"
    "未经审查，不得发布。").literalModel
    "未经广告审查机关审查的应审广告不得发布。"
    "仅核对第46条第1款后半段。"
    [.art46p1s2UnreviewedPublishProhibition]

@[legal_model] def art46p1s2Mapping : LegalModel.EnumerationMapping art46p1s2Model :=
  art46p1s2Model.mapSingleExplicit "未经审查，不得发布" [.art46p1s2UnreviewedPublishProhibition]

@[norm_projection] def art46p1s2Projection : LegalModel.EnumerationProjection art46p1s2Model :=
  art46p1s2Mapping.statement .prohibition "任何单位或者个人"
    (decode := art46p1s2Mapping.decodeExact
      "发布未经审查的医疗、药品、医疗器械、农药、兽药和保健食品广告，以及法律、行政法规规定应当进行审查的其他广告"
      "未经审查，不得发布")
    (prerequisites := ["未经审查"])

end CnLaw.Semantics.Economic.Advertising.PublicationReview
