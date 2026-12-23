import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国农业机械化促进法》农机选购、推广、作业与质量责任
2018-10-26 修正施行。https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_9871703936d2418bb4a931fd52d463b6.html

第4、15条分别查强迫购买和认证。第16、18条区分公布检测结果与推广目录申请。
第20、21条核对作业防护和有偿服务。第14、32条分别追踪销售者追偿和鉴定致损。
每次只问列出的条件，否定不表示全面免责。证据不足或冲突的单项事实输入未定。
-/

namespace CnLaw.Semantics.Economic.AgriculturalMechanization.QualityAndUse
open CnLaw CnLaw.Organization

/-- 分别记录农民和农业生产经营组织身份。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | farmer | enterprise
  deriving DecidableEq, Repr

@[legal_model] def buyers : LegalModel (List Recipient) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 4, "1"⟩,
        "任何单位和个人不得强迫农民和农业生产经营组织购买其指定的农业机械产品。"⟩
     methods := [.literal]
     conclusion := "两类购买者分别受保护。"
     scopeNote := "仅列本句明示范围，事实认定另核。" },
   [.farmer, .enterprise]⟩

@[legal_model] def buyersMapping : LegalModel.EnumerationMapping buyers :=
  { entries := [("农民", [.farmer]), ("农业生产经营组织", [.enterprise])] }

@[legal_model] def forcedPurchase : LegalModel ((Recipient → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 4, "1"⟩,
        "任何单位和个人不得强迫农民和农业生产经营组织购买其指定的农业机械产品。"⟩
     methods := [.literal]
     conclusion := "任何单位或个人强迫受保护者购买其指定产品，才符合本句禁止情形。"
     scopeNote := "仅查强迫指定购买。购买是否成交不作条件。"
     externalFacts := ["购买者身份、是否强迫购买、产品是否由强迫者指定。"] },
   fun buyer forced designated =>
     if buyers.expected.any (fun r => buyer r == .established) then forced.and designated
     else .undetermined⟩


@[legal_auxiliary "仅化简带未定默认值的条件表达式"]
private theorem guard_yes (p : Prop) [Decidable p] (x : FactStatus) :
    (if p then x else FactStatus.undetermined) = .established ↔
      p ∧ x = .established := by
  by_cases h : p <;> simp [h]

theorem coercion_iff (b : Recipient → FactStatus) (f d : FactStatus) :
    forcedPurchase.expected b f d = .established ↔
      (b .farmer = .established ∨ b .enterprise = .established) ∧
      f = .established ∧ d = .established := by
  simp [forcedPurchase, buyers, guard_yes, FactStatus.and_eq_established_iff]

theorem outside_buyer (f d : FactStatus) :
    forcedPurchase.expected (fun _ => .negated) f d = .undetermined := by rfl

@[legal_model] def certificationBar : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 15, "1"⟩,
        "列入依法必须经过认证的产品目录的农业机械产品，未经认证并标注认证标志，禁止出厂、销售和进口。"⟩
     methods := [.literal]
     conclusion := "出厂、销售和进口共用同一禁止条件。列入强制认证目录后，认证与标志缺一即触及本款。"
     scopeNote := "只核对本款文字条件。免办、特殊进口及实际处罚另查，不从标志倒推已认证。"
     externalFacts := ["强制认证目录归属、已认证、已标注认证标志。"] },
   fun listed certified marked => listed.and (certified.and marked).not⟩

theorem certification_iff (l c m : FactStatus) :
    certificationBar.expected l c m = .established ↔
      l = .established ∧ (c = .negated ∨ m = .negated) := by
  cases l <;> cases c <;> cases m <;> decide

theorem missing_mark (c : FactStatus) :
    certificationBar.expected .established c .negated = .established ∧
    certificationBar.expected .established .established .undetermined = .undetermined := by
  cases c <;> decide

@[legal_model] def saleBars : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 15, "2"⟩,
        "禁止生产、销售不符合国家技术规范强制性要求的农业机械产品。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨certificationBar.reading.source, .relatedProvision, "第十五条第一款的销售限制。"⟩]
     conclusion := "销售同时检查第一款认证条件和第二款强制技术要求，任一禁止事由成立即可。"
     scopeNote := "仅汇总两款文字上的销售禁止事由，认证目录外仍查强制性要求。"
     externalFacts := ["第一款的三项事实及是否符合国家技术规范强制性要求。"] },
   fun listed certified marked conforms =>
     (certificationBar.expected listed certified marked).or conforms.not⟩

theorem sale_iff (l c m t : FactStatus) :
    saleBars.expected l c m t = .established ↔
      (l = .established ∧ (c = .negated ∨ m = .negated)) ∨ t = .negated := by
  cases l <;> cases c <;> cases m <;> cases t <;> decide

theorem unlisted_sale (c m t : FactStatus) :
    saleBars.expected .negated c m t = t.not := by
  cases t <;> rfl

/-- 同一指标在不同程序中分别取证。先进性、适用性、安全性、可靠性依次列出。 -/
@[legal_model, legal_non_action] inductive Criterion where
  | advanced | suitable | safe | reliable
  deriving DecidableEq, Repr

@[legal_model] def publicationTests : LegalModel (List Criterion) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 16, "2"⟩,
        "农业机械试验鉴定机构应当公布具有适用性、安全性和可靠性的农业机械产品的检测结果，为农民和农业生产经营组织选购先进适用的农业机械提供信息。"⟩
     methods := [.literal]
     conclusion := "公布检测结果所指产品须同时具有三项性质。"
     scopeNote := "仅列本句明示范围，事实认定另核。" },
   [.suitable, .safe, .reliable]⟩

@[legal_model] def publicationTestsMapping : LegalModel.EnumerationMapping publicationTests :=
  { entries := [("适用性", [.suitable]), ("安全性", [.safe]), ("可靠性", [.reliable])] }

@[legal_model] def publication : LegalModel ((Criterion → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 16, "2"⟩,
        "农业机械试验鉴定机构应当公布具有适用性、安全性和可靠性的农业机械产品的检测结果，为农民和农业生产经营组织选购先进适用的农业机械提供信息。"⟩
     methods := [.literal]
     conclusion := "逐项核实检测结果公布义务的产品条件。"
     scopeNote := "限农业机械试验鉴定机构已经检测的产品。未满足不表示禁止公布。"
     externalFacts := ["该次检测对各指标的认定。"] },
   fun test => FactStatus.all (publicationTests.expected.map test)⟩

@[legal_model] def catalogueTests : LegalModel (List Criterion) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 18, "2"⟩,
        "并通过农业机械试验鉴定机构进行的先进性、适用性、安全性和可靠性鉴定。"⟩
     methods := [.literal]
     conclusion := "入目录的鉴定范围还包括先进性。"
     scopeNote := "仅列本句明示范围，事实认定另核。" },
   [.advanced, .suitable, .safe, .reliable]⟩

@[legal_model] def catalogueTestsMapping : LegalModel.EnumerationMapping catalogueTests :=
  { entries := [("先进性", [.advanced]), ("适用性", [.suitable]), ("安全性", [.safe]), ("可靠性", [.reliable])] }

@[legal_model] def catalogue : LegalModel (FactStatus → FactStatus → (Criterion → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 18, "2"⟩,
        "列入前款目录的产品，应当由农业机械生产者自愿提出申请，并通过农业机械试验鉴定机构进行的先进性、适用性、安全性和可靠性鉴定。"⟩
     methods := [.literal]
     conclusion := "国家和省级支持推广目录均要求生产者自愿申请且通过四项鉴定。"
     scopeNote := "只核对本款必要条件，不推出已入目录、强制认证或补贴资格。"
     externalFacts := ["生产者已申请、生产者有无自主申请意愿（不代表已经递交）、农业机械试验鉴定机构各项鉴定是否通过。"] },
   fun applied voluntary assessed =>
     (applied.and voluntary).and (FactStatus.all (catalogueTests.expected.map assessed))⟩

theorem publication_iff (t : Criterion → FactStatus) :
    publication.expected t = .established ↔
      t .suitable = .established ∧ t .safe = .established ∧ t .reliable = .established := by
  simp [publication, publicationTests, FactStatus.all_eq_established_iff]

theorem catalogue_iff (a v : FactStatus) (t : Criterion → FactStatus) :
    catalogue.expected a v t = .established ↔
      (a = .established ∧ v = .established) ∧ t .advanced = .established ∧
      t .suitable = .established ∧ t .safe = .established ∧ t .reliable = .established := by
  simp [catalogue, catalogueTests, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff]

/-- 合成对照仅令两次评定的共同指标相同，不推定两份证据通用。 -/
theorem advanced_matters (x : FactStatus) :
    let t : Criterion → FactStatus := fun c => if c = .advanced then x else .established
    publication.expected t = .established ∧
    catalogue.expected .established .established t = x := by
  cases x <;> decide

theorem involuntary_application (t : Criterion → FactStatus) :
    catalogue.expected .established .negated t = .negated := by rfl

/-- 按危险部位及作业现场分别核对。每个位置均可选择装置或标志。 -/
@[legal_model, legal_non_action] inductive Place where
  | hazard | site
  deriving DecidableEq, Repr

@[legal_model] def places : LegalModel (List Place) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 20, "2"⟩,
        "在有危险的部位和作业现场设置防护装置或者警示标志。"⟩
     methods := [.literal]
     conclusion := "两处均须检查。"
     scopeNote := "仅列本句明示范围，事实认定另核。" },
   [.hazard, .site]⟩

@[legal_model] def placesMapping : LegalModel.EnumerationMapping places :=
  { entries := [("有危险的部位", [.hazard]), ("作业现场", [.site])] }

@[legal_model] def operation : LegalModel (FactStatus → (Place → FactStatus) → (Place → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 20, "2"⟩,
        "农业机械使用者作业时，应当按照安全操作规程操作农业机械，在有危险的部位和作业现场设置防护装置或者警示标志。"⟩
     methods := [.literal]
     conclusion := "遵守规程与防护并行。按位置检查装置或警示，允许不同位置采用不同措施。"
     scopeNote := "限农业机械使用者正在作业。危险部位逐处代入，不以一处结果代表其余部位。"
     externalFacts := ["操作是否符合规程，所查危险部位和现场各自有无防护装置、警示标志。"] },
   fun follows guard sign =>
     follows.and (FactStatus.all (places.expected.map fun p => (guard p).or (sign p)))⟩

@[legal_auxiliary "三值析取的通用化简引理"]
private theorem either_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem operation_iff (f : FactStatus) (g s : Place → FactStatus) :
    operation.expected f g s = .established ↔ f = .established ∧
      (g .hazard = .established ∨ s .hazard = .established) ∧
      (g .site = .established ∨ s .site = .established) := by
  simp [operation, places, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff, either_yes]

theorem site_sign_decisive (x : FactStatus) :
    operation.expected .established
      (fun p => if p = .hazard then .established else .negated)
      (fun p => if p = .site then x else .negated) = x := by
  cases x <;> decide

/-- 提供服务的农民与农业机械作业组织，不能把作业组织等同于受服务的生产经营组织。 -/
@[legal_model, legal_non_action] inductive Provider where
  | farmer | operator
  deriving DecidableEq, Repr

@[legal_model] def providers : LegalModel (List Provider) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 21, "1"⟩,
        "农民、农业机械作业组织可以按照双方自愿、平等协商的原则，为本地或者外地的农民和农业生产经营组织提供各项有偿农业机械作业服务。"⟩
     methods := [.literal]
     conclusion := "按提供方核对两种身份。"
     scopeNote := "仅列本句明示范围，事实认定另核。" },
   [.farmer, .operator]⟩

@[legal_model] def providersMapping : LegalModel.EnumerationMapping providers :=
  { entries := [("农民、", [.farmer]), ("农业机械作业组织", [.operator])] }

@[legal_model] def clients : LegalModel (List Recipient) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 21, "1"⟩,
        "农民、农业机械作业组织可以按照双方自愿、平等协商的原则，为本地或者外地的农民和农业生产经营组织提供各项有偿农业机械作业服务。"⟩
     methods := [.literal]
     conclusion := "本地、外地均适用，受服务者另核身份。"
     scopeNote := "仅列本句明示范围，事实认定另核。" },
   [.farmer, .enterprise]⟩

@[legal_model] def clientsMapping : LegalModel.EnumerationMapping clients :=
  { entries := [("本地或者外地的农民", [.farmer]), ("农业生产经营组织", [.enterprise])] }

@[legal_model] def service : LegalModel ((Provider → FactStatus) → (Recipient → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 21, "1"⟩,
        "农民、农业机械作业组织可以按照双方自愿、平等协商的原则，为本地或者外地的农民和农业生产经营组织提供各项有偿农业机械作业服务。"⟩
     methods := [.literal]
     conclusion := "双方身份各至少确认一类，才核对双方自愿和平等协商。"
     scopeNote := "只查有偿作业服务首句，身份未匹配时未决，作业质量标准另核。"
     externalFacts := ["双方各自身份、是否双方自愿、是否平等协商。"] },
   fun provider client willing equal =>
     if providers.expected.any (fun p => provider p == .established) then
       if clients.expected.any (fun r => client r == .established) then willing.and equal
       else .undetermined
     else .undetermined⟩

theorem service_iff (p : Provider → FactStatus) (c : Recipient → FactStatus) (w e : FactStatus) :
    service.expected p c w e = .established ↔
      (p .farmer = .established ∨ p .operator = .established) ∧
      (c .farmer = .established ∨ c .enterprise = .established) ∧
      w = .established ∧ e = .established := by
  simp [service, providers, clients, guard_yes, FactStatus.and_eq_established_iff]

theorem unmatched_service (p : Provider → FactStatus) (c : Recipient → FactStatus)
    (w e : FactStatus) :
    service.expected (fun _ => .negated) c w e = .undetermined ∧
    service.expected p (fun _ => .negated) w e = .undetermined := by
  simp [service, clients, providers]

@[legal_model] def recourse : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 14, "1"⟩,
        "农业机械销售者赔偿后，属于农业机械生产者的责任的，农业机械销售者有权向农业机械生产者追偿。"⟩
     methods := [.literal]
     conclusion := "销售者已经赔偿且该损失属生产者责任，才满足向生产者追偿的条件。"
     scopeNote := "限本款质量不合格损失的同一赔偿事项。仅收到使用者先赔请求不算已赔。"
     externalFacts := ["销售者实际赔偿、该项生产者责任。"] },
   fun paid liable => paid.and liable⟩

theorem recourse_iff (p l : FactStatus) :
    recourse.expected p l = .established ↔ p = .established ∧ l = .established :=
  FactStatus.and_eq_established_iff p l

theorem before_payment (l : FactStatus) :
    recourse.expected .negated l = .negated ∧
    recourse.expected .established l = l := by cases l <;> decide

@[legal_model] def appraisalLoss : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 32, "1"⟩,
        "农业机械试验鉴定机构在鉴定工作中不按照规定为农业机械生产者、销售者进行鉴定，或者伪造鉴定结果、出具虚假证明，给农业机械使用者造成损失的，依法承担赔偿责任。"⟩
     methods := [.literal]
     conclusion := "不按规定鉴定、伪造鉴定结果或出具虚假证明均须另查对使用者损失的因果关系。"
     scopeNote := "限农业机械试验鉴定机构的同一鉴定事件。损失须由所查行为造成，行为全否而致损为真时未定，不计算赔偿额。"
     externalFacts := ["不按规定为生产者或销售者鉴定、伪造结果、出具虚假证明、上述行为致使用者损失。"] },
   fun improper forged falseProof caused =>
     let act := (improper.or forged).or falseProof
     if act = .negated ∧ caused = .established then .undetermined else act.and caused⟩

theorem appraisal_iff (i f p c : FactStatus) :
    appraisalLoss.expected i f p c = .established ↔
      ((i = .established ∨ f = .established) ∨ p = .established) ∧ c = .established := by
  cases i <;> cases f <;> cases p <;> cases c <;> decide

theorem inconsistent_cause (i f p : FactStatus)
    (h : (i.or f).or p = .negated) :
    appraisalLoss.expected i f p .established = .undetermined := by
  simp [appraisalLoss, h]

theorem false_proof_alone (c : FactStatus) :
    appraisalLoss.expected .negated .negated .established c = c := by cases c <;> decide

example : service.expected (fun p => if p = .operator then .established else .negated)
    (fun r => if r = .enterprise then .established else .negated)
    .established .negated = .negated := by decide

-- 法源定位回归。防止条号或款号改变而计算结果恰好不变。
example :
    [forcedPurchase.reading.source, buyers.reading.source, recourse.reading.source,
     certificationBar.reading.source, saleBars.reading.source,
     publicationTests.reading.source, publication.reading.source,
     catalogueTests.reading.source, catalogue.reading.source,
     places.reading.source, operation.reading.source,
     providers.reading.source, clients.reading.source, service.reading.source,
     appraisalLoss.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(4, "1"), (4, "1"), (14, "1"), (15, "1"), (15, "2"),
     (16, "2"), (16, "2"), (18, "2"), (18, "2"), (20, "2"), (20, "2"),
     (21, "1"), (21, "1"), (21, "1"), (32, "1")] := by decide


/-! ## 补齐所涉条款其余款项实体规则及第4、14—16、18、20—21、32条 NormVerify 逐条对照投影 -/

/-- 第4条第1款前句：农民与农业生产经营组织自主选择先进适用农业机械的保护范围。 -/
@[legal_model] def voluntaryChoice : LegalModel ((Recipient → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 4 "1"
        "国家引导、支持农民和农业生产经营组织自主选择先进适用的农业机械。"
     methods := [.literal]
     conclusion := "受保护主体自主选择先进适用农业机械受国家引导与支持。"
     scopeNote := "限农民或农业生产经营组织，具体引导支持措施由配套政策确定。"
     externalFacts := ["主体身份、所选农业机械是否先进适用且系自主选择。"] },
   fun buyer autonomous =>
     if buyers.expected.any (fun r => buyer r == .established) then autonomous else .undetermined⟩

theorem voluntaryChoice_iff (b : Recipient → FactStatus) (a : FactStatus) :
    voluntaryChoice.expected b a = .established ↔
      (b .farmer = .established ∨ b .enterprise = .established) ∧ a = .established := by
  simp [voluntaryChoice, buyers, guard_yes]

/-- 第14条第1款前两句与第2款：质量三包与赔偿、销售者先予赔偿请求权及缺陷致损赔偿。 -/
@[legal_model] def qualityAndDefectLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 14 "1"
        "农业机械产品不符合质量要求的，农业机械生产者、销售者应当负责修理、更换、退货；给农业机械使用者造成农业生产损失或者其他损失的，应当依法赔偿损失。农业机械使用者有权要求农业机械销售者先予赔偿。"
     supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 14 "2"
        "因农业机械存在缺陷造成人身伤害、财产损失的，农业机械生产者、销售者应当依法赔偿损失。",
        .relatedProvision, "第14条第2款产品缺陷致人身伤害或财产损失的赔偿责任。"⟩]
     methods := [.literal, .systematic]
     conclusion := "质量不合要求触发三包义务，致损并触发赔偿及向销售者先予求偿权；存在缺陷致人身或财产损失独立触发赔偿责任。"
     scopeNote := "分别输出三包义务、质量损失先予求偿及缺陷致损赔偿三项状态。"
     externalFacts := ["产品不符合质量要求、造成生产或其他损失、产品存在缺陷、造成人身伤害或财产损失。"] },
   fun nonConforming qualityLoss hasDefect defectHarm =>
     (nonConforming, nonConforming.and qualityLoss, hasDefect.and defectHarm)⟩

theorem qualityAndDefectLiability_iff (nc ql d dh : FactStatus) :
    ((qualityAndDefectLiability.expected nc ql d dh).1 = .established ↔ nc = .established) ∧
    ((qualityAndDefectLiability.expected nc ql d dh).2.1 = .established ↔
      nc = .established ∧ ql = .established) ∧
    ((qualityAndDefectLiability.expected nc ql d dh).2.2 = .established ↔
      d = .established ∧ dh = .established) := by
  simp [qualityAndDefectLiability, FactStatus.and_eq_established_iff]

/-- 第15条第3款：禁止利用残次零配件和报废机具部件拼装农业机械产品。 -/
@[legal_model] def scrappedAssemblyBan : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 15 "3"
        "禁止利用残次零配件和报废机具的部件拼装农业机械产品。"
     methods := [.literal]
     conclusion := "利用残次零配件或报废机具部件拼装农业机械产品即触及本款禁止。"
     scopeNote := "不以产品是否已流入销售环节为前提。"
     externalFacts := ["是否实施拼装农业机械产品行为、是否使用残次零配件或报废机具部件。"] },
   fun assembled defectiveOrScrappedParts => assembled.and defectiveOrScrappedParts⟩

theorem scrappedAssemblyBan_iff (a p : FactStatus) :
    scrappedAssemblyBan.expected a p = .established ↔ a = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff a p

/-- 第16条第1款与第2款前句：推广须适应当地并经试验验证，生产者或销售者可自愿委托检测评价。 -/
@[legal_model] def promotionAndTesting :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 16 "1"
        "推广农业机械产品，应当适应当地农业发展的需要，并依照农业技术推广法的规定，在推广地区经过试验证明具有先进性和适用性。"
     supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 16 "2"
        "农业机械生产者或者销售者，可以委托农业机械试验鉴定机构，对其定型生产或者销售的农业机械产品进行适用性、安全性和可靠性检测，作出技术评价。",
        .relatedProvision, "第16条第2款前句自愿委托试验鉴定机构检测评价权限。"⟩]
     methods := [.literal, .systematic]
     conclusion := "推广须同时满足适应当地农业发展需要及在推广地区经试验证明具有先进性和适用性；委托检测适用于定型生产或销售的农机产品。"
     scopeNote := "分别输出推广法定要件与委托检测权限条件。"
     externalFacts := ["适应当地农业发展需要、推广地区试验证明先进性与适用性、生产者或销售者身份、产品已定型生产或销售。"] },
   fun localNeed localTrial producerOrSeller finalizedProduct =>
     (localNeed.and localTrial, producerOrSeller.and finalizedProduct)⟩

theorem promotionAndTesting_iff (n t ps fp : FactStatus) :
    ((promotionAndTesting.expected n t ps fp).1 = .established ↔
      n = .established ∧ t = .established) ∧
    ((promotionAndTesting.expected n t ps fp).2 = .established ↔
      ps = .established ∧ fp = .established) := by
  simp [promotionAndTesting, FactStatus.and_eq_established_iff]

/-- 第18条第1款：国家与省级支持推广的先进适用农业机械产品目录确定、公布与定期调整。 -/
@[legal_model] def cataloguePromulgation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 18 "1"
        "国务院农业行政主管部门会同国务院财政部门、经济综合宏观调控部门，根据促进农业结构调整、保护自然资源与生态环境、推广农业新技术与加快农机具更新的原则，确定、公布国家支持推广的先进适用的农业机械产品目录，并定期调整。省级人民政府主管农业机械化工作的部门会同同级财政部门、经济综合宏观调控部门根据上述原则，确定、公布省级人民政府支持推广的先进适用的农业机械产品目录，并定期调整。"
     methods := [.literal]
     conclusion := "国家与省级目录均须由农业机械化主管部门会同同级财政、经济综合宏观调控部门依四项法定原则确定、公布并定期调整。"
     scopeNote := "仅核目录制定主体会同与遵循原则要件，具体目录内容由官方公告确定。"
     externalFacts := ["是否三部门会同、是否遵循本款四项原则。"] },
   fun jointDepartments followsPrinciples => jointDepartments.and followsPrinciples⟩

theorem cataloguePromulgation_iff (j p : FactStatus) :
    cataloguePromulgation.expected j p = .established ↔ j = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff j p

/-- 第20条第1款、第21条第1款后句及第2款：安全宣教管理、作业质量标准及跨区作业服务保障。 -/
@[legal_model] def safetyAndCrossRegionSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 20 "1"
        "国务院农业行政主管部门和县级以上地方人民政府主管农业机械化工作的部门，应当按照安全生产、预防为主的方针，加强对农业机械安全使用的宣传、教育和管理。"
     supporting := [
       ⟨LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 21 "1"
          "有偿农业机械作业应当符合国家或者地方规定的农业机械作业质量标准。",
          .relatedProvision, "第21条第1款后句有偿作业质量标准要求。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 21 "2"
          "各级人民政府及其有关部门应当支持农业机械跨行政区域作业，维护作业秩序，提供便利和服务，并依法实施安全监督管理。",
          .relatedProvision, "第21条第2款跨行政区域作业政府保障职责。"⟩]
     methods := [.literal, .systematic]
     conclusion := "分别核验农机主管部门安全宣教管理职责、有偿作业质量标准合规以及政府跨区作业保障职责。"
     scopeNote := "三项职责分列核验，互不替代。"
     externalFacts := ["安全宣教管理履行情况、作业是否符合国家或地方质量标准、政府跨区支持与安全监管履行情况。"] },
   fun safetyAdmin qualityStd crossRegionDuty => (safetyAdmin, qualityStd, crossRegionDuty)⟩

theorem safetyAndCrossRegionSupport_iff (a q c : FactStatus) :
    safetyAndCrossRegionSupport.expected a q c = (a, q, c) := rfl

/-- 农业机械化促进法第4、14—16、18、20—21、32条逐句规范条目分类。 -/
@[legal_model, legal_non_action] inductive AgriMechQualityClause where
  | art4VoluntaryChoice
  | art4ForcedPurchaseBan
  | art14QualityRemedyDuty
  | art14PriorClaimRight
  | art14SellerRecourseRight
  | art14DefectLiabilityDuty
  | art15CertificationBan
  | art15MandatoryStandardBan
  | art15ScrappedAssemblyBan
  | art16PromotionSupportPurpose
  | art16LocalTrialDuty
  | art16VoluntaryTestingPermission
  | art16PublishResultsDuty
  | art18NationalCatalogueAuthority
  | art18ProvincialCatalogueAuthority
  | art18CatalogueApplicationProcedure
  | art20SafetyEducationDuty
  | art20OperatorSafetyDuty
  | art21PaidServicePermission
  | art21QualityStandardDuty
  | art21CrossRegionPurpose
  | art21GovernmentSupportDuty
  | art32AppraisalLiabilityPenalty
  deriving DecidableEq, Repr

@[legal_model] def art4ChoiceClause : LegalModel (List AgriMechQualityClause) :=
  voluntaryChoice.withExpected [.art4VoluntaryChoice]
    (conclusion := "第4条前句：国家引导、支持农民和农业生产经营组织自主选择先进适用的农业机械。")
    (scopeNote := "对照第4条第1款前句，实体判断见 voluntaryChoice。")

@[legal_model] def art4ChoiceMapping : LegalModel.EnumerationMapping art4ChoiceClause :=
  art4ChoiceClause.mapSingleExplicit "国家引导、支持农民和农业生产经营组织自主选择先进适用的农业机械" [.art4VoluntaryChoice]

@[norm_projection] def art4ChoiceProjection : LegalModel.EnumerationProjection art4ChoiceClause :=
  art4ChoiceMapping.statement .permission "农民和农业生产经营组织"
    (decode := art4ChoiceMapping.decodeWrapped "国家引导、支持农民和农业生产经营组织")

@[legal_model] def art4BanClause : LegalModel (List AgriMechQualityClause) :=
  forcedPurchase.withExpected [.art4ForcedPurchaseBan]
    (conclusion := "第4条后句：任何单位和个人不得强迫农民和农业生产经营组织购买其指定农机。")
    (scopeNote := "对照第4条第1款后句，实体判断见 forcedPurchase。")

@[legal_model] def art4BanMapping : LegalModel.EnumerationMapping art4BanClause :=
  art4BanClause.mapSingleExplicit "任何单位和个人不得强迫农民和农业生产经营组织购买其指定的农业机械产品" [.art4ForcedPurchaseBan]

@[norm_projection] def art4BanProjection : LegalModel.EnumerationProjection art4BanClause :=
  art4BanMapping.statement .prohibition "任何单位和个人"
    (decode := art4BanMapping.decodeWrapped "任何单位和个人不得")

@[legal_model] def art14p1RemedyClause : LegalModel (List AgriMechQualityClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 14 "1"
      "农业机械产品不符合质量要求的，农业机械生产者、销售者应当负责修理、更换、退货；给农业机械使用者造成农业生产损失或者其他损失的，应当依法赔偿损失。")
    "第14条第1款首句：质量不合格产品须三包，致损须依法赔偿。"
    "对照第14条第1款首句，实体判断见 qualityAndDefectLiability。"
    [.art14QualityRemedyDuty]

@[legal_model] def art14p1RemedyMapping : LegalModel.EnumerationMapping art14p1RemedyClause :=
  art14p1RemedyClause.mapSingleExplicit
    "农业机械产品不符合质量要求的，农业机械生产者、销售者应当负责修理、更换、退货；给农业机械使用者造成农业生产损失或者其他损失的，应当依法赔偿损失"
    [.art14QualityRemedyDuty]

@[norm_projection] def art14p1RemedyProjection : LegalModel.EnumerationProjection art14p1RemedyClause :=
  art14p1RemedyMapping.statement .duty "农业机械生产者、销售者"
    (decode := art14p1RemedyMapping.decodeWrapped "农业机械产品不符合质量要求的，农业机械生产者、销售者应当")
    (prerequisites := ["农业机械产品不符合质量要求"])

@[legal_model] def art14p1PriorClause : LegalModel (List AgriMechQualityClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 14 "1"
      "农业机械使用者有权要求农业机械销售者先予赔偿。")
    "第14条第1款次句：农业机械使用者有权要求销售者先予赔偿。"
    "对照第14条第1款次句，实体判断见 qualityAndDefectLiability。"
    [.art14PriorClaimRight]

@[legal_model] def art14p1PriorMapping : LegalModel.EnumerationMapping art14p1PriorClause :=
  art14p1PriorClause.mapSingleExplicit "农业机械使用者有权要求农业机械销售者先予赔偿" [.art14PriorClaimRight]

@[norm_projection] def art14p1PriorProjection : LegalModel.EnumerationProjection art14p1PriorClause :=
  art14p1PriorMapping.statement .right "农业机械使用者"
    (decode := art14p1PriorMapping.decodeWrapped "农业机械使用者")

@[legal_model] def art14p1RecourseClause : LegalModel (List AgriMechQualityClause) :=
  recourse.withExpected [.art14SellerRecourseRight]
    (conclusion := "第14条第1款末句：销售者赔偿后属生产者责任的，有权向生产者追偿。")
    (scopeNote := "对照第14条第1款末句，实体判断见 recourse。")

@[legal_model] def art14p1RecourseMapping : LegalModel.EnumerationMapping art14p1RecourseClause :=
  art14p1RecourseClause.mapSingleExplicit "农业机械销售者赔偿后，属于农业机械生产者的责任的，农业机械销售者有权向农业机械生产者追偿" [.art14SellerRecourseRight]

@[norm_projection] def art14p1RecourseProjection : LegalModel.EnumerationProjection art14p1RecourseClause :=
  art14p1RecourseMapping.statement .right "农业机械销售者"
    (decode := art14p1RecourseMapping.decodeWrapped "农业机械销售者赔偿后，属于农业机械生产者的责任的，农业机械销售者")
    (prerequisites := ["销售者赔偿后，属于农业机械生产者的责任"])

@[legal_model] def art14p2Clause : LegalModel (List AgriMechQualityClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 14 "2"
      "因农业机械存在缺陷造成人身伤害、财产损失的，农业机械生产者、销售者应当依法赔偿损失。")
    "第14条第2款：因农业机械存在缺陷造成人身伤害、财产损失的依法赔偿。"
    "对照第14条第2款全文，实体判断见 qualityAndDefectLiability。"
    [.art14DefectLiabilityDuty]

@[legal_model] def art14p2Mapping : LegalModel.EnumerationMapping art14p2Clause :=
  art14p2Clause.mapSingleExplicit "因农业机械存在缺陷造成人身伤害、财产损失的，农业机械生产者、销售者应当依法赔偿损失" [.art14DefectLiabilityDuty]

@[norm_projection] def art14p2Projection : LegalModel.EnumerationProjection art14p2Clause :=
  art14p2Mapping.statement .duty "农业机械生产者、销售者"
    (decode := art14p2Mapping.decodeWrapped "因农业机械存在缺陷造成人身伤害、财产损失的，农业机械生产者、销售者应当")
    (prerequisites := ["因农业机械存在缺陷造成人身伤害、财产损失"])

@[legal_model] def art15p1Clause : LegalModel (List AgriMechQualityClause) :=
  certificationBar.withExpected [.art15CertificationBan]
    (conclusion := "第15条第1款：列入强制认证目录的农机未经认证并标注标志禁止出厂、销售和进口。")
    (scopeNote := "对照第15条第1款全文，实体判断见 certificationBar。")

@[legal_model] def art15p1Mapping : LegalModel.EnumerationMapping art15p1Clause :=
  art15p1Clause.mapSingleExplicit "列入依法必须经过认证的产品目录的农业机械产品，未经认证并标注认证标志，禁止出厂、销售和进口" [.art15CertificationBan]

@[norm_projection] def art15p1Projection : LegalModel.EnumerationProjection art15p1Clause :=
  art15p1Mapping.statement .prohibition "任何单位或个人"
    (decode := art15p1Mapping.decodeExact
      "禁止出厂、销售和进口未经认证并标注认证标志的农业机械产品"
      "列入依法必须经过认证的产品目录的农业机械产品，未经认证并标注认证标志，禁止出厂、销售和进口")
    (prerequisites := ["列入依法必须经过认证的产品目录的农业机械产品"])

@[legal_model] def art15p2Clause : LegalModel (List AgriMechQualityClause) :=
  saleBars.withExpected [.art15MandatoryStandardBan]
    (conclusion := "第15条第2款：禁止生产、销售不符合国家技术规范强制性要求的农业机械产品。")
    (scopeNote := "对照第15条第2款全文，实体判断见 saleBars。")

@[legal_model] def art15p2Mapping : LegalModel.EnumerationMapping art15p2Clause :=
  art15p2Clause.mapSingleExplicit "禁止生产、销售不符合国家技术规范强制性要求的农业机械产品" [.art15MandatoryStandardBan]

@[norm_projection] def art15p2Projection : LegalModel.EnumerationProjection art15p2Clause :=
  art15p2Mapping.statement .prohibition "任何单位或个人"

@[legal_model] def art15p3Clause : LegalModel (List AgriMechQualityClause) :=
  scrappedAssemblyBan.withExpected [.art15ScrappedAssemblyBan]
    (conclusion := "第15条第3款：禁止利用残次零配件和报废机具部件拼装农业机械产品。")
    (scopeNote := "对照第15条第3款全文，实体判断见 scrappedAssemblyBan。")

@[legal_model] def art15p3Mapping : LegalModel.EnumerationMapping art15p3Clause :=
  art15p3Clause.mapSingleExplicit "禁止利用残次零配件和报废机具的部件拼装农业机械产品" [.art15ScrappedAssemblyBan]

@[norm_projection] def art15p3Projection : LegalModel.EnumerationProjection art15p3Clause :=
  art15p3Mapping.statement .prohibition "任何单位或个人"

@[legal_model] def art16p1SupportClause : LegalModel (List AgriMechQualityClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 16 "1"
      "国家支持向农民和农业生产经营组织推广先进适用的农业机械产品。")
    "第16条第1款前句：国家支持向农民和农业生产经营组织推广先进适用的农业机械产品。"
    "对照第16条第1款政策支持句段。"
    [.art16PromotionSupportPurpose]

@[legal_model] def art16p1SupportMapping : LegalModel.EnumerationMapping art16p1SupportClause :=
  art16p1SupportClause.mapSingleExplicit "国家支持向农民和农业生产经营组织推广先进适用的农业机械产品" [.art16PromotionSupportPurpose]

@[norm_projection] def art16p1SupportProjection : LegalModel.EnumerationProjection art16p1SupportClause :=
  art16p1SupportMapping.statement .purpose "国家"
    (decode := art16p1SupportMapping.decodeWrapped "国家")

@[legal_model] def art16p1TrialClause : LegalModel (List AgriMechQualityClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 16 "1"
      "推广农业机械产品，应当适应当地农业发展的需要，并依照农业技术推广法的规定，在推广地区经过试验证明具有先进性和适用性。")
    "第16条第1款后句：推广农机产品须适应当地需要并在推广地区经试验证明具有先进性和适用性。"
    "对照第16条第1款后句，实体判断见 promotionAndTesting。"
    [.art16LocalTrialDuty]

@[legal_model] def art16p1TrialMapping : LegalModel.EnumerationMapping art16p1TrialClause :=
  art16p1TrialClause.mapSingleExplicit "推广农业机械产品，应当适应当地农业发展的需要，并依照农业技术推广法的规定，在推广地区经过试验证明具有先进性和适用性"
  [.art16LocalTrialDuty]

@[norm_projection] def art16p1TrialProjection : LegalModel.EnumerationProjection art16p1TrialClause :=
  art16p1TrialMapping.statement .duty "推广农业机械产品的单位"
    (decode := art16p1TrialMapping.decodeWrapped "推广农业机械产品，")
    (prerequisites := ["推广农业机械产品"])

@[legal_model] def art16p2TestClause : LegalModel (List AgriMechQualityClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 16 "2"
      "农业机械生产者或者销售者，可以委托农业机械试验鉴定机构，对其定型生产或者销售的农业机械产品进行适用性、安全性和可靠性检测，作出技术评价。")
    "第16条第2款前句：生产者或销售者可委托试验鉴定机构检测评价。"
    "对照第16条第2款前句，实体判断见 promotionAndTesting。"
    [.art16VoluntaryTestingPermission]

@[legal_model] def art16p2TestMapping : LegalModel.EnumerationMapping art16p2TestClause :=
  art16p2TestClause.mapSingleExplicit
    "农业机械生产者或者销售者，可以委托农业机械试验鉴定机构，对其定型生产或者销售的农业机械产品进行适用性、安全性和可靠性检测，作出技术评价"
    [.art16VoluntaryTestingPermission]

@[norm_projection] def art16p2TestProjection : LegalModel.EnumerationProjection art16p2TestClause :=
  art16p2TestMapping.statement .permission "农业机械生产者或者销售者"
    (decode := art16p2TestMapping.decodeWrapped "农业机械生产者或者销售者，")

@[legal_model] def art16p2PubClause : LegalModel (List AgriMechQualityClause) :=
  publication.withExpected [.art16PublishResultsDuty]
    (conclusion := "第16条第2款后句：试验鉴定机构应当公布具有适用性、安全性和可靠性产品的检测结果。")
    (scopeNote := "对照第16条第2款后句，三项指标集合见 publicationTests。")

@[legal_model] def art16p2PubMapping : LegalModel.EnumerationMapping art16p2PubClause :=
  art16p2PubClause.mapSingleExplicit
    "农业机械试验鉴定机构应当公布具有适用性、安全性和可靠性的农业机械产品的检测结果，为农民和农业生产经营组织选购先进适用的农业机械提供信息"
    [.art16PublishResultsDuty]

@[norm_projection] def art16p2PubProjection : LegalModel.EnumerationProjection art16p2PubClause :=
  art16p2PubMapping.statement .duty "农业机械试验鉴定机构"
    (decode := art16p2PubMapping.decodeWrapped "农业机械试验鉴定机构")

@[legal_model] def art18p1NationalClause : LegalModel (List AgriMechQualityClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 18 "1"
      "国务院农业行政主管部门会同国务院财政部门、经济综合宏观调控部门，根据促进农业结构调整、保护自然资源与生态环境、推广农业新技术与加快农机具更新的原则，确定、公布国家支持推广的先进适用的农业机械产品目录，并定期调整。")
    "第18条第1款前句：国家层面三部门会同确定、公布并定期调整支持推广目录。"
    "对照第18条第1款前句，实体判断见 cataloguePromulgation。"
    [.art18NationalCatalogueAuthority]

@[legal_model] def art18p1NationalMapping : LegalModel.EnumerationMapping art18p1NationalClause :=
  art18p1NationalClause.mapSingleExplicit
    "国务院农业行政主管部门会同国务院财政部门、经济综合宏观调控部门，根据促进农业结构调整、保护自然资源与生态环境、推广农业新技术与加快农机具更新的原则，确定、公布国家支持推广的先进适用的农业机械产品目录，并定期调整"
    [.art18NationalCatalogueAuthority]

@[norm_projection] def art18p1NationalProjection : LegalModel.EnumerationProjection art18p1NationalClause :=
  art18p1NationalMapping.statement .authority "国务院农业行政主管部门会同国务院财政部门、经济综合宏观调控部门"
    (decode := art18p1NationalMapping.decodeWrapped
      "国务院农业行政主管部门会同国务院财政部门、经济综合宏观调控部门，根据促进农业结构调整、保护自然资源与生态环境、推广农业新技术与加快农机具更新的原则，")
    (prerequisites := ["根据促进农业结构调整、保护自然资源与生态环境、推广农业新技术与加快农机具更新的原则"])

@[legal_model] def art18p1ProvincialClause : LegalModel (List AgriMechQualityClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 18 "1"
      "省级人民政府主管农业机械化工作的部门会同同级财政部门、经济综合宏观调控部门根据上述原则，确定、公布省级人民政府支持推广的先进适用的农业机械产品目录，并定期调整。")
    "第18条第1款后句：省级三部门会同确定、公布并定期调整省级支持推广目录。"
    "对照第18条第1款后句，实体判断见 cataloguePromulgation。"
    [.art18ProvincialCatalogueAuthority]

@[legal_model] def art18p1ProvincialMapping : LegalModel.EnumerationMapping art18p1ProvincialClause :=
  art18p1ProvincialClause.mapSingleExplicit
    "省级人民政府主管农业机械化工作的部门会同同级财政部门、经济综合宏观调控部门根据上述原则，确定、公布省级人民政府支持推广的先进适用的农业机械产品目录，并定期调整"
    [.art18ProvincialCatalogueAuthority]

@[norm_projection] def art18p1ProvincialProjection : LegalModel.EnumerationProjection art18p1ProvincialClause :=
  art18p1ProvincialMapping.statement .authority "省级人民政府主管农业机械化工作的部门会同同级财政部门、经济综合宏观调控部门"
    (decode := art18p1ProvincialMapping.decodeWrapped
      "省级人民政府主管农业机械化工作的部门会同同级财政部门、经济综合宏观调控部门根据上述原则，")
    (prerequisites := ["根据上述原则"])

@[legal_model] def art18p2Clause : LegalModel (List AgriMechQualityClause) :=
  catalogue.withExpected [.art18CatalogueApplicationProcedure]
    (conclusion := "第18条第2款：列入目录产品须由生产者自愿申请并通过四项鉴定。")
    (scopeNote := "对照第18条第2款全文，四项鉴定指标见 catalogueTests。")

@[legal_model] def art18p2Mapping : LegalModel.EnumerationMapping art18p2Clause :=
  art18p2Clause.mapSingleExplicit "列入前款目录的产品，应当由农业机械生产者自愿提出申请，并通过农业机械试验鉴定机构进行的先进性、适用性、安全性和可靠性鉴定"
  [.art18CatalogueApplicationProcedure]

@[norm_projection] def art18p2Projection : LegalModel.EnumerationProjection art18p2Clause :=
  art18p2Mapping.statement .procedure "农业机械生产者"
    (decode := art18p2Mapping.decodeWrapped "列入前款目录的产品，")
    (prerequisites := ["列入前款目录的产品"])

@[legal_model] def art20p1Clause : LegalModel (List AgriMechQualityClause) :=
  safetyAndCrossRegionSupport.withExpected [.art20SafetyEducationDuty]
    (conclusion := "第20条第1款：国务院农业行政主管部门和县级以上农机主管部门加强安全使用宣教管理。")
    (scopeNote := "对照第20条第1款全文，实体判断见 safetyAndCrossRegionSupport。")

@[legal_model] def art20p1Mapping : LegalModel.EnumerationMapping art20p1Clause :=
  art20p1Clause.mapSingleExplicit
    "国务院农业行政主管部门和县级以上地方人民政府主管农业机械化工作的部门，应当按照安全生产、预防为主的方针，加强对农业机械安全使用的宣传、教育和管理"
    [.art20SafetyEducationDuty]

@[norm_projection] def art20p1Projection : LegalModel.EnumerationProjection art20p1Clause :=
  art20p1Mapping.statement .duty "国务院农业行政主管部门和县级以上地方人民政府主管农业机械化工作的部门"
    (decode := art20p1Mapping.decodeWrapped "国务院农业行政主管部门和县级以上地方人民政府主管农业机械化工作的部门，")

@[legal_model] def art20p2Clause : LegalModel (List AgriMechQualityClause) :=
  operation.withExpected [.art20OperatorSafetyDuty]
    (conclusion := "第20条第2款：农机使用者作业时须按安全操作规程操作并设置防护装置或警示标志。")
    (scopeNote := "对照第20条第2款全文，防护位置集合见 places。")

@[legal_model] def art20p2Mapping : LegalModel.EnumerationMapping art20p2Clause :=
  art20p2Clause.mapSingleExplicit "农业机械使用者作业时，应当按照安全操作规程操作农业机械，在有危险的部位和作业现场设置防护装置或者警示标志" [.art20OperatorSafetyDuty]

@[norm_projection] def art20p2Projection : LegalModel.EnumerationProjection art20p2Clause :=
  art20p2Mapping.statement .duty "农业机械使用者"
    (decode := art20p2Mapping.decodeWrapped "农业机械使用者作业时，")
    (prerequisites := ["作业时"])

@[legal_model] def art21p1ServiceClause : LegalModel (List AgriMechQualityClause) :=
  service.withExpected [.art21PaidServicePermission]
    (conclusion := "第21条第1款前句：农民、农机作业组织可依自愿平等协商原则提供有偿农机作业服务。")
    (scopeNote := "对照第21条第1款前句全文，双方身份与原则判断见 service。")

@[legal_model] def art21p1ServiceMapping : LegalModel.EnumerationMapping art21p1ServiceClause :=
  art21p1ServiceClause.mapSingleExplicit
    "农民、农业机械作业组织可以按照双方自愿、平等协商的原则，为本地或者外地的农民和农业生产经营组织提供各项有偿农业机械作业服务"
    [.art21PaidServicePermission]

@[norm_projection] def art21p1ServiceProjection : LegalModel.EnumerationProjection art21p1ServiceClause :=
  art21p1ServiceMapping.statement .permission "农民、农业机械作业组织"
    (decode := art21p1ServiceMapping.decodeWrapped "农民、农业机械作业组织")

@[legal_model] def art21p1QualityClause : LegalModel (List AgriMechQualityClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 21 "1"
      "有偿农业机械作业应当符合国家或者地方规定的农业机械作业质量标准。")
    "第21条第1款后句：有偿农业机械作业应当符合国家或者地方规定的农业机械作业质量标准。"
    "对照第21条第1款后句，实体判断见 safetyAndCrossRegionSupport。"
    [.art21QualityStandardDuty]

@[legal_model] def art21p1QualityMapping : LegalModel.EnumerationMapping art21p1QualityClause :=
  art21p1QualityClause.mapSingleExplicit "有偿农业机械作业应当符合国家或者地方规定的农业机械作业质量标准" [.art21QualityStandardDuty]

@[norm_projection] def art21p1QualityProjection : LegalModel.EnumerationProjection art21p1QualityClause :=
  art21p1QualityMapping.statement .duty "提供有偿农业机械作业服务的组织或个人"
    (decode := art21p1QualityMapping.decodeWrapped "有偿农业机械作业")
    (prerequisites := ["有偿农业机械作业"])

@[legal_model] def art21p2PurposeClause : LegalModel (List AgriMechQualityClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 21 "2"
      "国家鼓励跨行政区域开展农业机械作业服务。")
    "第21条第2款前句：国家鼓励跨行政区域开展农业机械作业服务。"
    "对照第21条第2款政策鼓励句段。"
    [.art21CrossRegionPurpose]

@[legal_model] def art21p2PurposeMapping : LegalModel.EnumerationMapping art21p2PurposeClause :=
  art21p2PurposeClause.mapSingleExplicit "国家鼓励跨行政区域开展农业机械作业服务" [.art21CrossRegionPurpose]

@[norm_projection] def art21p2PurposeProjection : LegalModel.EnumerationProjection art21p2PurposeClause :=
  art21p2PurposeMapping.statement .purpose "国家"
    (decode := art21p2PurposeMapping.decodeWrapped "国家")

@[legal_model] def art21p2SupportClause : LegalModel (List AgriMechQualityClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ 21 "2"
      "各级人民政府及其有关部门应当支持农业机械跨行政区域作业，维护作业秩序，提供便利和服务，并依法实施安全监督管理。")
    "第21条第2款后句：各级人民政府及其有关部门支持跨区作业、维护秩序、提供便利服务并依法安全监管。"
    "对照第21条第2款后句，实体判断见 safetyAndCrossRegionSupport。"
    [.art21GovernmentSupportDuty]

@[legal_model] def art21p2SupportMapping : LegalModel.EnumerationMapping art21p2SupportClause :=
  art21p2SupportClause.mapSingleExplicit "各级人民政府及其有关部门应当支持农业机械跨行政区域作业，维护作业秩序，提供便利和服务，并依法实施安全监督管理"
  [.art21GovernmentSupportDuty]

@[norm_projection] def art21p2SupportProjection : LegalModel.EnumerationProjection art21p2SupportClause :=
  art21p2SupportMapping.statement .duty "各级人民政府及其有关部门"
    (decode := art21p2SupportMapping.decodeWrapped "各级人民政府及其有关部门")

@[legal_model] def art32Clause : LegalModel (List AgriMechQualityClause) :=
  appraisalLoss.withExpected [.art32AppraisalLiabilityPenalty]
    (conclusion := "第32条：农机试验鉴定机构违规鉴定或造假致损的依法承担赔偿责任。")
    (scopeNote := "对照第32条全文，实体判断见 appraisalLoss。")

@[legal_model] def art32Mapping : LegalModel.EnumerationMapping art32Clause :=
  art32Clause.mapSingleExplicit
    "农业机械试验鉴定机构在鉴定工作中不按照规定为农业机械生产者、销售者进行鉴定，或者伪造鉴定结果、出具虚假证明，给农业机械使用者造成损失的，依法承担赔偿责任"
    [.art32AppraisalLiabilityPenalty]

@[norm_projection] def art32Projection : LegalModel.EnumerationProjection art32Clause :=
  art32Mapping.statement .penalty "农业机械试验鉴定机构"
    (decode := art32Mapping.decodeWrapped
      "农业机械试验鉴定机构在鉴定工作中不按照规定为农业机械生产者、销售者进行鉴定，或者伪造鉴定结果、出具虚假证明，给农业机械使用者造成损失的，")
    (prerequisites := ["在鉴定工作中不按照规定为农业机械生产者、销售者进行鉴定，或者伪造鉴定结果、出具虚假证明，给农业机械使用者造成损失"])

end CnLaw.Semantics.Economic.AgriculturalMechanization.QualityAndUse
