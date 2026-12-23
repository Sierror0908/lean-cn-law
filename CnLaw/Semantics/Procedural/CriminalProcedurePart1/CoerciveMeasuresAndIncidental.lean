import CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-!
# 《中华人民共和国刑事诉讼法》第一编第六章（后段）及第七至九章（第 92–108 条）

本模块基于 2018 年 10 月 26 日修正施行的《中华人民共和国刑事诉讼法》（`cn_09_001`）官方原文，
对第一编第六章逮捕执行与监督（第 92–100 条）、第七章附带民事诉讼（第 101–104 条）、
第八章期间与送达（第 105–107 条）及第九章法定用语定义（第 108 条）共 17 条进行纯内核三态建模与全称双向验证。

## 阅读导航与核心特性
- 第 92–100 条：不批捕复议复核且必须立即释放、出示逮捕证与 24 小时通知家属（仅“无法通知”唯一例外，无有碍侦查例外）、逮捕后 24 小时讯问、羁押必要性审查与 10 日反馈、强制措施不当撤销及通知原批捕检察院、3 日内决定变更申请及不同意说明理由、超期羁押释放或变更、期限届满解除与要求解除权、批捕审查监督纠正违法。
- 第 101–104 条：被害人/法定代理人/近亲属及检察院提起附带民事诉讼、财产保全、调解与裁判、一并审判原则与防止过分迟延的同一审判组织后审例外。
- 第 105–107 条：直接复用 `CnLaw.Kernel.TimePeriod` 精确公历运算建模按日、按月的期满日计算（不含按时计算，按时部分另列未覆盖）、起算日排除、交邮不过期、节假日顺延与在押期间禁止顺延但书，并以 `CnLaw.Interpretation.Candidate`（状态 `.unverified`）并列呈现“节假日”仅指法定节假日与含公休日/普通周末两项非重言待核候选读法及其精确分歧域；障碍消除后 5 日内申请恢复期间与法院裁定；直接送达、代收与留置送达四要件。
- 第 108 条：刑诉法专属法定用语（侦查、当事人、法定代理人、诉讼参与人、诉讼代理人、近亲属）明列与作用域限定（遵循法律术语相对性，不与民法典近亲属外延混同）。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart1.CoerciveMeasuresAndIncidental

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-! ## 第九十二条至第一百条：不批捕复议、逮捕执行、羁押必要性审查与超期释放 -/

/-- 第九十二条：不批捕复议、立即释放与提请上级复核。返回（可要求复议，必须立即释放被拘留人，意见不被接受可向上一级检察院提请复核）。 -/
@[legal_model] def art92DisapprovalReviewModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 92) "1"
      "公安机关对人民检察院不批准逮捕的决定，认为有错误的时候，可以要求复议，但是必须将被拘留的人立即释放。如果意见不被接受，可以向上一级人民检察院提请复核。上级人民检察院应当立即复核，作出是否变更的决定，通知下级人民检察院和公安机关执行。")
    "检察院作出不批捕决定且公安认为有错误时可要求复议，但复议期间不得继续羁押，必须立即释放被拘留人；复议意见不被接受的可向上一级检察院提请复核。"
    "第二输出确保只要检察院不批准逮捕即须立即释放，绝不因公安要求复议而暂缓释放。"
    (fun arrestDisapproved policeBelievesError reconsiderationRejected =>
      let canReconsider := arrestDisapproved.and policeBelievesError
      (canReconsider, arrestDisapproved, canReconsider.and reconsiderationRejected))
    (externalFacts := ["检察院是否作出不批准逮捕决定、公安机关是否认为决定有错误、复议意见是否不被接受。"])

/-- 第九十二条：不批捕复议、立即释放与上级复核三输出全称充要条件。 -/
theorem art92_disapproval_review_iff (disapp err rej : FactStatus) :
    ((art92DisapprovalReviewModel.expected disapp err rej).1 = .established ↔
      disapp = .established ∧ err = .established) ∧
    ((art92DisapprovalReviewModel.expected disapp err rej).1 = .negated ↔
      disapp = .negated ∨ err = .negated) ∧
    ((art92DisapprovalReviewModel.expected disapp err rej).2.1 = .established ↔
      disapp = .established) ∧
    ((art92DisapprovalReviewModel.expected disapp err rej).2.1 = .negated ↔
      disapp = .negated) ∧
    ((art92DisapprovalReviewModel.expected disapp err rej).2.2 = .established ↔
      disapp = .established ∧ err = .established ∧ rej = .established) ∧
    ((art92DisapprovalReviewModel.expected disapp err rej).2.2 = .negated ↔
      disapp = .negated ∨ err = .negated ∨ rej = .negated) := by
  simp [art92DisapprovalReviewModel, LegalModel.literal, and_est_iff, and_neg_iff,
    and_assoc, or_assoc]

/-- 第九十三条第一、二款：逮捕出示逮捕证、立即送押与 24 小时通知家属（仅无法通知例外）。 -/
@[legal_model] def art93ArrestExecutionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 93) "1" "公安机关逮捕人的时候，必须出示逮捕证。")
    "执行逮捕必须出示逮捕证并立即送看守所羁押；除无法通知的以外，必须在逮捕后 24 小时以内通知家属（本条不设“有碍侦查”不通知例外）。"
    "与第八十五条拘留通知不同，第九十三条逮捕后 24 小时通知家属仅存在无法通知一项例外。"
    (fun showedArrestWarrant sentImmediatelyToDetention unableToNotifyFamily noticeHours =>
      (showedArrestWarrant.and sentImmediatelyToDetention,
       (withinLimit 24 noticeHours).or unableToNotifyFamily))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 93) "2"
          "逮捕后，应当立即将被逮捕人送看守所羁押。除无法通知的以外，应当在逮捕后二十四小时以内，通知被逮捕人的家属。")
        "第九十三条第二款：立即送看守所羁押及 24 小时通知家属唯一例外。"])
    (externalFacts := ["是否出示逮捕证、是否立即送看守所羁押、是否无法通知家属、逮捕后至通知家属计入小时数。"])

/-- 第九十三条：逮捕证与送押合规、24 小时通知家属或无法通知例外双输出全称充要条件。 -/
theorem art93_arrest_execution_iff (warrant sent unable : FactStatus) (hrs : Option Nat) :
    ((art93ArrestExecutionModel.expected warrant sent unable hrs).1 = .established ↔
      warrant = .established ∧ sent = .established) ∧
    ((art93ArrestExecutionModel.expected warrant sent unable hrs).1 = .negated ↔
      warrant = .negated ∨ sent = .negated) ∧
    ((art93ArrestExecutionModel.expected warrant sent unable hrs).2 = .established ↔
      (∃ h, hrs = some h ∧ h ≤ 24) ∨ unable = .established) ∧
    ((art93ArrestExecutionModel.expected warrant sent unable hrs).2 = .negated ↔
      (∃ h, hrs = some h ∧ 24 < h) ∧ unable = .negated) := by
  simp [art93ArrestExecutionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, withinLimit_est_iff, withinLimit_neg_iff]

/-- 第九十四条：逮捕后 24 小时以内讯问及发现不应逮捕立即释放。 -/
@[legal_model] def art94PostArrestInterrogationModel :
    LegalModel (Option Nat → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 94) "1"
      "人民法院、人民检察院对于各自决定逮捕的人，公安机关对于经人民检察院批准逮捕的人，都必须在逮捕后的二十四小时以内进行讯问。在发现不应当逮捕的时候，必须立即释放，发给释放证明。")
    "对决定逮捕或批准逮捕的人员均须在逮捕后 24 小时以内进行讯问；发现不应当逮捕的必须立即释放并发给释放证明。"
    "第一输出检验 24 小时闭上界，第二输出检验发现不应逮捕时的立即释放义务。"
    (fun interrogationHours foundUnwarranted =>
      (withinLimit 24 interrogationHours, foundUnwarranted))
    (externalFacts := ["逮捕后至讯问计入小时数（未知传 none）、是否发现不应当逮捕。"])

/-- 第九十四条：逮捕后 24 小时讯问与立即释放双输出全称充要条件。 -/
theorem art94_post_arrest_interrogation_iff (hrs : Option Nat) (unwar : FactStatus) :
    ((art94PostArrestInterrogationModel.expected hrs unwar).1 = .established ↔
      ∃ h, hrs = some h ∧ h ≤ 24) ∧
    ((art94PostArrestInterrogationModel.expected hrs unwar).1 = .negated ↔
      ∃ h, hrs = some h ∧ 24 < h) ∧
    ((art94PostArrestInterrogationModel.expected hrs unwar).2 = .established ↔
      unwar = .established) ∧
    ((art94PostArrestInterrogationModel.expected hrs unwar).2 = .negated ↔
      unwar = .negated) := by
  simp [art94PostArrestInterrogationModel, LegalModel.literal,
    withinLimit_est_iff, withinLimit_neg_iff]

/-- 第九十五条：捕后羁押必要性审查与十日反馈期限。返回（应当建议释放或变更，有关机关 10 日内通知处理情况合限）。 -/
@[legal_model] def art95CustodyNecessityReviewModel :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 95) "1"
      "犯罪嫌疑人、被告人被逮捕后，人民检察院仍应当对羁押的必要性进行审查。对不需要继续羁押的，应当建议予以释放或者变更强制措施。有关机关应当在十日以内将处理情况通知人民检察院。")
    "被逮捕后经审查不需要继续羁押的，检察院应当建议释放或变更强制措施；有关机关须在十日以内将处理情况通知人民检察院。"
    "两项输出区分检察院建议释放/变更义务与有关机关十日内反馈合限。"
    (fun isArrested continuedCustodyNecessary responseDays =>
      (isArrested.and continuedCustodyNecessary.not,
       withinLimit 10 responseDays))
    (externalFacts := ["是否已被逮捕、是否需要继续羁押、有关机关通知处理情况计入日数（未知传 none）。"])

/-- 第九十五条：羁押必要性审查建议与十日反馈期限双输出全称充要条件。 -/
theorem art95_custody_necessity_review_iff (arrested nec : FactStatus) (days : Option Nat) :
    ((art95CustodyNecessityReviewModel.expected arrested nec days).1 = .established ↔
      arrested = .established ∧ nec = .negated) ∧
    ((art95CustodyNecessityReviewModel.expected arrested nec days).1 = .negated ↔
      arrested = .negated ∨ nec = .established) ∧
    ((art95CustodyNecessityReviewModel.expected arrested nec days).2 = .established ↔
      ∃ d, days = some d ∧ d ≤ 10) ∧
    ((art95CustodyNecessityReviewModel.expected arrested nec days).2 = .negated ↔
      ∃ d, days = some d ∧ 10 < d) := by
  simp [art95CustodyNecessityReviewModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff, withinLimit_est_iff, withinLimit_neg_iff]

/-- 第九十六条：发现强制措施不当及时撤销变更及公安通知原批捕检察院。 -/
@[legal_model] def art96ImproperMeasureRevocationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 96) "1"
      "人民法院、人民检察院和公安机关如果发现对犯罪嫌疑人、被告人采取强制措施不当的，应当及时撤销或者变更。公安机关释放被逮捕的人或者变更逮捕措施的，应当通知原批准的人民检察院。")
    "发现强制措施不当应当及时撤销或变更；公安机关释放被逮捕人或变更逮捕措施时，须通知原批准逮捕的人民检察院。"
    "两项输出分别核验撤销变更义务与公安对原批捕检察院的通知义务。"
    (fun measureImproper policeReleasesOrChangesArrest originallyApprovedByProc =>
      (measureImproper,
       policeReleasesOrChangesArrest.and originallyApprovedByProc))
    (externalFacts := ["强制措施是否不当、公安机关是否释放被逮捕人或变更逮捕措施、该逮捕是否由人民检察院原批准。"])

/-- 第九十六条：不当强制措施撤销变更与通知原批捕检察院双输出全称充要条件。 -/
theorem art96_improper_measure_revocation_iff (improp polRel origProc : FactStatus) :
    ((art96ImproperMeasureRevocationModel.expected improp polRel origProc).1 = .established ↔
      improp = .established) ∧
    ((art96ImproperMeasureRevocationModel.expected improp polRel origProc).1 = .negated ↔
      improp = .negated) ∧
    ((art96ImproperMeasureRevocationModel.expected improp polRel origProc).2 = .established ↔
      polRel = .established ∧ origProc = .established) ∧
    ((art96ImproperMeasureRevocationModel.expected improp polRel origProc).2 = .negated ↔
      polRel = .negated ∨ origProc = .negated) := by
  simp [art96ImproperMeasureRevocationModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第九十七条：申请变更强制措施、三日内决定与不同意须告知并说明理由。 -/
@[legal_model] def art97ChangeApplicationModel :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 97) "1"
      "犯罪嫌疑人、被告人及其法定代理人、近亲属或者辩护人有权申请变更强制措施。人民法院、人民检察院和公安机关收到申请后，应当在三日以内作出决定；不同意变更强制措施的，应当告知申请人，并说明不同意的理由。")
    "适格申请人有权申请变更强制措施；办案机关收到申请后须在三日以内作出决定；不同意变更的必须同时告知申请人并说明理由。"
    "三项输出分别核验申请主体资格、三日决定期限与不同意时的告知释明双重义务。"
    (fun isEligibleApplicant decisionDays changeAgreed informedApplicant statedReasons =>
      (isEligibleApplicant,
       withinLimit 3 decisionDays,
       changeAgreed.or (informedApplicant.and statedReasons)))
    (externalFacts := ["申请人是否属犯罪嫌疑人/被告人/法定代理人/近亲属/辩护人、收到申请至作出决定日数、是否同意变更、不同意时是否告知申请人并说明理由。"])

/-- 第九十七条：变更申请资格、三日决定与不同意告知说理三输出全称充要条件。 -/
theorem art97_change_application_iff (elig : FactStatus) (days : Option Nat)
    (agreed inf reas : FactStatus) :
    ((art97ChangeApplicationModel.expected elig days agreed inf reas).1 = .established ↔
      elig = .established) ∧
    ((art97ChangeApplicationModel.expected elig days agreed inf reas).1 = .negated ↔
      elig = .negated) ∧
    ((art97ChangeApplicationModel.expected elig days agreed inf reas).2.1 = .established ↔
      ∃ d, days = some d ∧ d ≤ 3) ∧
    ((art97ChangeApplicationModel.expected elig days agreed inf reas).2.1 = .negated ↔
      ∃ d, days = some d ∧ 3 < d) ∧
    ((art97ChangeApplicationModel.expected elig days agreed inf reas).2.2 = .established ↔
      agreed = .established ∨ (inf = .established ∧ reas = .established)) ∧
    ((art97ChangeApplicationModel.expected elig days agreed inf reas).2.2 = .negated ↔
      agreed = .negated ∧ (inf = .negated ∨ reas = .negated)) := by
  simp [art97ChangeApplicationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, withinLimit_est_iff, withinLimit_neg_iff]

/-- 第九十八条：羁押案件超期未办结应当释放，需继续查证审理可取保或监视居住。 -/
@[legal_model] def art98OverdueCustodyReleaseModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 98) "1"
      "犯罪嫌疑人、被告人被羁押的案件，不能在本法规定的侦查羁押、审查起诉、一审、二审期限内办结的，对犯罪嫌疑人、被告人应当予以释放；需要继续查证、审理的，对犯罪嫌疑人、被告人可以取保候审或者监视居住。")
    "被羁押案件不能在各阶段法定期限内办结的应当释放；需要继续查证或审理的可变更适用取保候审或监视居住。"
    "两项输出区分期满释放义务与继续查证审理时的非羁押措施转换资格。"
    (fun inCustody cannotConcludeWithinStageLimit needsContinuedInquiryOrTrial =>
      let overdue := inCustody.and cannotConcludeWithinStageLimit
      (overdue, overdue.and needsContinuedInquiryOrTrial))
    (externalFacts := ["是否被羁押、是否不能在侦查羁押/审查起诉/一审/二审法定期限内办结、是否需要继续查证审理。"])

/-- 第九十八条：超期羁押释放与转取保/监视居住双输出全称充要条件。 -/
theorem art98_overdue_custody_release_iff (cust over cont : FactStatus) :
    ((art98OverdueCustodyReleaseModel.expected cust over cont).1 = .established ↔
      cust = .established ∧ over = .established) ∧
    ((art98OverdueCustodyReleaseModel.expected cust over cont).1 = .negated ↔
      cust = .negated ∨ over = .negated) ∧
    ((art98OverdueCustodyReleaseModel.expected cust over cont).2 = .established ↔
      cust = .established ∧ over = .established ∧ cont = .established) ∧
    ((art98OverdueCustodyReleaseModel.expected cust over cont).2 = .negated ↔
      cust = .negated ∨ over = .negated ∨ cont = .negated) := by
  simp [art98OverdueCustodyReleaseModel, LegalModel.literal, and_est_iff, and_neg_iff,
    and_assoc, or_assoc]

/-- 第九十九条：强制措施法定期限届满应当释放/解除/变更及当事人方有权要求解除。 -/
@[legal_model] def art99MeasureExpiryModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 99) "1"
      "人民法院、人民检察院或者公安机关对被采取强制措施法定期限届满的犯罪嫌疑人、被告人，应当予以释放、解除取保候审、监视居住或者依法变更强制措施。犯罪嫌疑人、被告人及其法定代理人、近亲属或者辩护人对于人民法院、人民检察院或者公安机关采取强制措施法定期限届满的，有权要求解除强制措施。")
    "强制措施法定期限届满时，办案机关应当释放、解除或依法变更；犯罪嫌疑人、被告人及其法定代理人、近亲属或辩护人享有要求解除强制措施的权利。"
    "两项输出区分机关法定解除义务与当事人方要求解除权。"
    (fun underCoerciveMeasure statutoryTermExpired isEligibleRequester =>
      let expired := underCoerciveMeasure.and statutoryTermExpired
      (expired, expired.and isEligibleRequester))
    (externalFacts := ["是否处于强制措施状态、法定期限是否届满、请求人是否属犯罪嫌疑人/被告人/法定代理人/近亲属/辩护人。"])

/-- 第九十九条：强制措施期满解除义务与请求权双输出全称充要条件。 -/
theorem art99_measure_expiry_iff (under exp req : FactStatus) :
    ((art99MeasureExpiryModel.expected under exp req).1 = .established ↔
      under = .established ∧ exp = .established) ∧
    ((art99MeasureExpiryModel.expected under exp req).1 = .negated ↔
      under = .negated ∨ exp = .negated) ∧
    ((art99MeasureExpiryModel.expected under exp req).2 = .established ↔
      under = .established ∧ exp = .established ∧ req = .established) ∧
    ((art99MeasureExpiryModel.expected under exp req).2 = .negated ↔
      under = .negated ∨ exp = .negated ∨ req = .negated) := by
  simp [art99MeasureExpiryModel, LegalModel.literal, and_est_iff, and_neg_iff,
    and_assoc, or_assoc]

/-- 第一百条：检察院在审查批捕中发现公安侦查违法应当通知纠正，公安应当反馈纠正情况。 -/
@[legal_model] def art100ArrestReviewSupervisionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 100) "1"
      "人民检察院在审查批准逮捕工作中，如果发现公安机关的侦查活动有违法情况，应当通知公安机关予以纠正，公安机关应当将纠正情况通知人民检察院。")
    "审查批准逮捕工作中发现公安侦查活动违法的，检察院应当通知纠正；公安机关接到纠正通知后应当反馈纠正情况。"
    "两项输出区分检察院通知纠正义务与公安机关回复纠正情况义务。"
    (fun inArrestReview foundIllegalPoliceActivity correctionNoticeSent =>
      let mustNotify := inArrestReview.and foundIllegalPoliceActivity
      (mustNotify, mustNotify.and correctionNoticeSent))
    (externalFacts := ["是否处于审查批准逮捕工作中、是否发现公安侦查活动违法、检察院是否已通知公安机关纠正。"])

/-- 第一百条：批捕审查违法监督与反馈双输出全称充要条件。 -/
theorem art100_arrest_review_supervision_iff (rev ill sent : FactStatus) :
    ((art100ArrestReviewSupervisionModel.expected rev ill sent).1 = .established ↔
      rev = .established ∧ ill = .established) ∧
    ((art100ArrestReviewSupervisionModel.expected rev ill sent).1 = .negated ↔
      rev = .negated ∨ ill = .negated) ∧
    ((art100ArrestReviewSupervisionModel.expected rev ill sent).2 = .established ↔
      rev = .established ∧ ill = .established ∧ sent = .established) ∧
    ((art100ArrestReviewSupervisionModel.expected rev ill sent).2 = .negated ↔
      rev = .negated ∨ ill = .negated ∨ sent = .negated) := by
  simp [art100ArrestReviewSupervisionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    and_assoc, or_assoc]

/-! ## 第一百零一条至第一百零四条：附带民事诉讼 -/

/-- 第一百零一条：附带民事诉讼提起权输入。 -/
@[legal_model] structure Art101IncidentalCivilFacts where
  inCriminalProceeding : FactStatus
  materialLossFromCrime : FactStatus
  isVictim : FactStatus
  victimDeceasedOrIncapacitated : FactStatus
  isStatutoryAgentOrCloseRelative : FactStatus
  stateOrCollectivePropertyLoss : FactStatus
  procuratorateFilingPublicProsecution : FactStatus

/-- 第一百零一条第一、二款：返回（被害人本人有权提起，法定代理人/近亲属代为提起，检察院提起公诉时可提起）。 -/
@[legal_model] def art101IncidentalCivilStandingModel :
    LegalModel (Art101IncidentalCivilFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 101) "1"
      "被害人由于被告人的犯罪行为而遭受物质损失的，在刑事诉讼过程中，有权提起附带民事诉讼。被害人死亡或者丧失行为能力的，被害人的法定代理人、近亲属有权提起附带民事诉讼。")
    "第一款限定附带民事诉讼须在刑事诉讼过程中因犯罪行为遭受物质损失方得提起，且法定代理人/近亲属诉权以被害人死亡或丧失行为能力为前提；第二款赋予检察院在国家或集体财产受损时于提起公诉之际提起附带民事诉讼的权限。"
    "三路诉权分别独立判定，明确物质损失要件与被害人死亡/失能前提。"
    (fun f =>
      let base := f.inCriminalProceeding.and f.materialLossFromCrime
      (base.and f.isVictim,
       base.and (f.victimDeceasedOrIncapacitated.and f.isStatutoryAgentOrCloseRelative),
       f.stateOrCollectivePropertyLoss.and f.procuratorateFilingPublicProsecution))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 101) "2"
          "如果是国家财产、集体财产遭受损失的，人民检察院在提起公诉的时候，可以提起附带民事诉讼。")
        "第一百零一条第二款：国家财产、集体财产受损时检察院附带民事诉权。"])
    (externalFacts := ["是否处于刑事诉讼过程、是否因被告人犯罪行为遭受物质损失、主体身份、被害人是否死亡或丧失行为能力、是否涉及国家/集体财产损失及检察院提起公诉。"])

/-- 第一百零一条：附带民事诉讼三路诉权全称充要条件。 -/
theorem art101_incidental_civil_standing_iff (f : Art101IncidentalCivilFacts) :
    ((art101IncidentalCivilStandingModel.expected f).1 = .established ↔
      f.inCriminalProceeding = .established ∧ f.materialLossFromCrime = .established ∧
      f.isVictim = .established) ∧
    ((art101IncidentalCivilStandingModel.expected f).1 = .negated ↔
      f.inCriminalProceeding = .negated ∨ f.materialLossFromCrime = .negated ∨
      f.isVictim = .negated) ∧
    ((art101IncidentalCivilStandingModel.expected f).2.1 = .established ↔
      f.inCriminalProceeding = .established ∧ f.materialLossFromCrime = .established ∧
      f.victimDeceasedOrIncapacitated = .established ∧
      f.isStatutoryAgentOrCloseRelative = .established) ∧
    ((art101IncidentalCivilStandingModel.expected f).2.1 = .negated ↔
      f.inCriminalProceeding = .negated ∨ f.materialLossFromCrime = .negated ∨
      f.victimDeceasedOrIncapacitated = .negated ∨
      f.isStatutoryAgentOrCloseRelative = .negated) ∧
    ((art101IncidentalCivilStandingModel.expected f).2.2 = .established ↔
      f.stateOrCollectivePropertyLoss = .established ∧
      f.procuratorateFilingPublicProsecution = .established) ∧
    ((art101IncidentalCivilStandingModel.expected f).2.2 = .negated ↔
      f.stateOrCollectivePropertyLoss = .negated ∨
      f.procuratorateFilingPublicProsecution = .negated) := by
  simp [art101IncidentalCivilStandingModel, LegalModel.literal, and_est_iff, and_neg_iff,
    and_assoc, or_assoc]

/-- 第一百零二条：附带民事诉讼财产保全。返回（法院可采取保全且适用民诉法，原告人或检察院有权申请保全）。 -/
@[legal_model] def art102PropertyPreservationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 102) "1"
      "人民法院在必要的时候，可以采取保全措施，查封、扣押或者冻结被告人的财产。附带民事诉讼原告人或者人民检察院可以申请人民法院采取保全措施。人民法院采取保全措施，适用民事诉讼法的有关规定。")
    "法院在必要时可查封、扣押或冻结被告人财产并适用民事诉讼法有关规定；附带民事诉讼原告人或人民检察院有权提出保全申请。"
    "两项输出区分法院保全程序合规与原告/检察院申请权。"
    (fun necessary followsCivilProcedureLaw isIncidentalPlaintiff isProcuratorate =>
      (necessary.and followsCivilProcedureLaw,
       isIncidentalPlaintiff.or isProcuratorate))
    (externalFacts := ["是否必要采取保全、是否适用民事诉讼法有关规定、申请人是否附带民事原告人或人民检察院。"])

/-- 第一百零二条：财产保全合规与申请主体双输出全称充要条件。 -/
theorem art102_property_preservation_iff (nec civPl pl proc : FactStatus) :
    ((art102PropertyPreservationModel.expected nec civPl pl proc).1 = .established ↔
      nec = .established ∧ civPl = .established) ∧
    ((art102PropertyPreservationModel.expected nec civPl pl proc).1 = .negated ↔
      nec = .negated ∨ civPl = .negated) ∧
    ((art102PropertyPreservationModel.expected nec civPl pl proc).2 = .established ↔
      pl = .established ∨ proc = .established) ∧
    ((art102PropertyPreservationModel.expected nec civPl pl proc).2 = .negated ↔
      pl = .negated ∧ proc = .negated) := by
  simp [art102PropertyPreservationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-- 第一百零三条：附带民事诉讼调解或依物质损失裁判。 -/
@[legal_model] def art103IncidentalAdjudicationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 103) "1"
      "人民法院审理附带民事诉讼案件，可以进行调解，或者根据物质损失情况作出判决、裁定。")
    "法院审理附带民事诉讼案件，可经调解结案，或者根据查明的物质损失情况作出判决或裁定。"
    "任一法定结案路径成立即符合本条审理方式要求。"
    (fun isIncidentalCase mediated adjudicatedBasedOnMaterialLoss =>
      isIncidentalCase.and (mediated.or adjudicatedBasedOnMaterialLoss))
    (externalFacts := ["是否附带民事诉讼案件、是否进行调解、是否根据物质损失情况作出判决或裁定。"])

/-- 第一百零三条：附带民事调解或依物质损失裁判全称充要条件。 -/
theorem art103_incidental_adjudication_iff (inc med adj : FactStatus) :
    (art103IncidentalAdjudicationModel.expected inc med adj = .established ↔
      inc = .established ∧ (med = .established ∨ adj = .established)) ∧
    (art103IncidentalAdjudicationModel.expected inc med adj = .negated ↔
      inc = .negated ∨ (med = .negated ∧ adj = .negated)) := by
  simp [art103IncidentalAdjudicationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-- 第一百零四条：一并审判原则与防止过分迟延后由同一审判组织继续审理例外。 -/
@[legal_model] def art104JointOrDeferredTrialModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 104) "1"
      "附带民事诉讼应当同刑事案件一并审判，只有为了防止刑事案件审判的过分迟延，才可以在刑事案件审判后，由同一审判组织继续审理附带民事诉讼。")
    "附带民事诉讼原则上与刑事案件一并审判；仅在为防止刑事审判过分迟延且仍由同一审判组织继续审理时，方允许刑先民后分开审理。"
    "分开审理必须同时满足防止过分迟延目的与同一审判组织主体双重约束。"
    (fun triedJointly toPreventExcessiveCriminalDelay sameAdjudicationPanel =>
      (triedJointly,
       toPreventExcessiveCriminalDelay.and sameAdjudicationPanel))
    (externalFacts := ["是否与刑事案件一并审判、是否仅为防止刑事案件审判过分迟延、刑后是否由同一审判组织继续审理。"])

/-- 第一百零四条：一并审判与同一审判组织刑后审理双输出全称充要条件。 -/
theorem art104_joint_or_deferred_trial_iff (joint delay samePanel : FactStatus) :
    ((art104JointOrDeferredTrialModel.expected joint delay samePanel).1 = .established ↔
      joint = .established) ∧
    ((art104JointOrDeferredTrialModel.expected joint delay samePanel).1 = .negated ↔
      joint = .negated) ∧
    ((art104JointOrDeferredTrialModel.expected joint delay samePanel).2 = .established ↔
      delay = .established ∧ samePanel = .established) ∧
    ((art104JointOrDeferredTrialModel.expected joint delay samePanel).2 = .negated ↔
      delay = .negated ∨ samePanel = .negated) := by
  simp [art104JointOrDeferredTrialModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第一百零五条至第一百零七条：精确公历期间计算、候选解释分歧、恢复期间与送达 -/

/-- 第一百零五条第一、二、四款：复用内核 `TimePeriod.computePeriodEnd` 的按日、按月精确公历期满日计算（不含按时计算，按时部分另列未覆盖）。
第二款对按日、按月期间固定排除起算当日（`StartRule.excludeStartDay`）；第四款区分在押期间（`.noRollover`）与非在押期间（`.rolloverToNextWorkday`）。 -/
@[legal_model] def art105PeriodEndModel :
    LegalModel (Ymd → PeriodSpec → Bool → DaySchedule → TimeOutcome Ymd) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 105) "1" "期间以时、日、月计算。")
    "本次仅覆盖按日、按月的精确公历期满日计算，起算当日不计入期间以内；非在押期间最后一日为节假日的顺延至节假日后第一日，在押期间至期满之日为止且不得因节假日延长。法条中的按时计算及起算时排除因本模型仅使用 `PeriodSpec` 与 `Ymd` 日级接口而另列未覆盖。"
    "调用内核 `TimePeriod.computePeriodEnd` 精确处理按日、按月期间的闰年、大小月与节假日顺延，杜绝 30/365 天近似；本专题未另设按时入口，按时部分显性留作未覆盖。"
    (fun start spec isCustodyPeriod sched =>
      let policy := if isCustodyPeriod then HolidayPolicy.noRollover else HolidayPolicy.rolloverToNextWorkday
      computePeriodEnd start spec .excludeStartDay policy sched)
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 105) "2" "期间开始的时和日不算在期间以内。")
        "第一百零五条第二款：起算时和日不算在期间以内（本次仅覆盖起算日排除，起算时排除随按时计算另列未覆盖）。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 105) "4"
          "期间的最后一日为节假日的，以节假日后的第一日为期满日期，但犯罪嫌疑人、被告人或者罪犯在押期间，应当至期满之日为止，不得因节假日而延长。")
        "第一百零五条第四款：节假日顺延原则与在押期间禁止顺延但书。"])
    (assumptions := ["本模型仅覆盖第 105 条按日、按月的期满日计算（`PeriodSpec` 与 `Ymd` 不含小时维度）；按时计算与起算时排除另列未覆盖，本专题无另设按时入口。"])
    (externalFacts := ["起算公历日期（Ymd，不含小时）、按日/按月期间规格（PeriodSpec，不含按时）、是否属在押期间、适用节假日日历表。"])

/-- 第一百零五条第三款：法定期间不计路途时间，且期满前交邮不算过期。 -/
@[legal_model] def art105PostalTimelinessModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 105) "3"
      "法定期间不包括路途上的时间。上诉状或者其他文件在期满前已经交邮的，不算过期。")
    "文件在期满前已到达或已交邮的，均不算过期；唯二者均否定方构成过期。"
    "直接刻画交邮主义豁免路途延误规则。"
    (fun arrivedBeforeExpiry postedBeforeExpiry =>
      arrivedBeforeExpiry.or postedBeforeExpiry)
    (externalFacts := ["文件是否在期满前送达、是否在期满前交邮。"])

/-- 第一百零五条第三款：交邮不过期全称充要条件。 -/
theorem art105_postal_timeliness_iff (arr post : FactStatus) :
    (art105PostalTimelinessModel.expected arr post = .established ↔
      arr = .established ∨ post = .established) ∧
    (art105PostalTimelinessModel.expected arr post = .negated ↔
      arr = .negated ∧ post = .negated) := by
  simp [art105PostalTimelinessModel, LegalModel.literal, or_est_iff, or_neg_iff]

/-- 第一百零五条第一、二、四款（按日、按月期满日部分）：在押期间禁止顺延与非在押期间允许顺延的全称精确刻画（不含按时计算）。 -/
theorem art105_period_end_spec (start : Ymd) (spec : PeriodSpec) (sched : DaySchedule) :
    art105PeriodEndModel.expected start spec true sched =
      computePeriodEnd start spec .excludeStartDay .noRollover sched ∧
    art105PeriodEndModel.expected start spec false sched =
      computePeriodEnd start spec .excludeStartDay .rolloverToNextWorkday sched := by
  exact ⟨rfl, rfl⟩

/-- 第一百零五条第四款解释分歧场景：普通周末（非国家法定节假日）是否归入“节假日”触发顺延。 -/
@[legal_model] structure Art105HolidayScopeCase where
  isCustodyPeriod : Bool
  lastDayIsStatutoryPublicHoliday : Bool
  lastDayIsOrdinaryWeekend : Bool
  deriving DecidableEq, Repr

/-- 第一百零五条第四款双候选判定：广义读法（含公休日/普通周末）vs 狭义文义读法（仅国家法定节假日，不含普通周末）；两项均为待核候选，哪一项获得外部规范支持需单独核对。 -/
@[legal_model] def art105HolidayRolloverDualModel :
    LegalModel (Art105HolidayScopeCase → Bool × Bool) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 105) "4"
      "期间的最后一日为节假日的，以节假日后的第一日为期满日期，但犯罪嫌疑人、被告人或者罪犯在押期间，应当至期满之日为止，不得因节假日而延长。")
    "本款条文单就字面仅写“节假日”而未区分国家法定节假日与公休日/普通周末：广义读法将普通周末一并顺延，狭义字面读法仅对法定节假日顺延；但二者对在押期间均严格禁止顺延。"
    "两项布尔输出分别为（广义读法是否顺延，狭义读法是否顺延），仅刻画分歧条件，哪一项获外部配套规范支持留交法学复核。"
    (fun c =>
      (!c.isCustodyPeriod && (c.lastDayIsStatutoryPublicHoliday || c.lastDayIsOrdinaryWeekend),
       !c.isCustodyPeriod && c.lastDayIsStatutoryPublicHoliday))
    (assumptions := ["输入区分国家法定节假日与公休日/普通周末；模型仅刻画两项未核验候选读法及其精确分歧条件，不对外部配套规范归因作确定性断言。"])

/-- 第一百零五条第四款候选解释甲（未核验）：广义“节假日”包含公休日/普通周末。 -/
@[legal_auxiliary "第一百零五条第四款节假日范围的未核验候选解释（广义含公休日/普通周末）"]
def art105HolidayBroadCandidate : Candidate Art105HolidayScopeCase where
  id := "cpl_art105_p4_holiday_includes_weekend"
  provisionId := "cn_09_001#105.4"
  methods := [.purposive, .systematic]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国刑事诉讼法》（2018-10-26）第一百零五条第四款（广义含公休日/普通周末待核读法，外部规范支持待法学核对）"
    effectiveDate := some 20181026
    scopeNote := "适用于非在押法定期间期满日顺延判断。"
  }
  status := .unverified
  applies := fun _ => True
  holds := fun c => (art105HolidayRolloverDualModel.expected c).1 = true

/-- 第一百零五条第四款候选解释乙（未核验）：狭义“节假日”仅指国家法定节假日。 -/
@[legal_auxiliary "第一百零五条第四款节假日范围的未核验候选解释（狭义仅法定节假日）"]
def art105HolidayNarrowCandidate : Candidate Art105HolidayScopeCase where
  id := "cpl_art105_p4_holiday_statutory_only"
  provisionId := "cn_09_001#105.4"
  methods := [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国刑事诉讼法》（2018-10-26）第一百零五条第四款（狭义仅法定节假日待核读法，外部规范支持待法学核对）"
    effectiveDate := some 20181026
    scopeNote := "适用于非在押法定期间期满日顺延判断。"
  }
  status := .unverified
  applies := fun _ => True
  holds := fun c => (art105HolidayRolloverDualModel.expected c).2 = true

/-- 第一百零五条第四款：双候选读法全称精确分歧域定理与具体非重言见证。
两者严格当且仅当“非在押期间、期满日非国家法定节假日且恰为普通周末”时发生分歧；对在押期间及法定节假日完全一致。 -/
theorem art105_holiday_candidates_disagreement_iff (c : Art105HolidayScopeCase) :
    (art105HolidayBroadCandidate.holds c ↔ ¬ art105HolidayNarrowCandidate.holds c) ↔
      c.isCustodyPeriod = false ∧
      c.lastDayIsStatutoryPublicHoliday = false ∧
      c.lastDayIsOrdinaryWeekend = true := by
  cases c with
  | mk cust pub wknd =>
    cases cust <;> cases pub <;> cases wknd <;>
      simp [art105HolidayBroadCandidate, art105HolidayNarrowCandidate,
        art105HolidayRolloverDualModel, LegalModel.literal]

/-- 第一百零五条第四款：双候选均为 `.unverified` 且在普通周末非在押场景构成实质 `DisagreeOn`。 -/
theorem art105_holiday_candidates_unverified_and_disagree :
    art105HolidayBroadCandidate.status = .unverified ∧
    art105HolidayNarrowCandidate.status = .unverified ∧
    DisagreeOn (fun _ => True) art105HolidayBroadCandidate.holds art105HolidayNarrowCandidate.holds := by
  refine ⟨rfl, rfl, ⟨⟨false, false, true⟩, trivial, Or.inl ?_⟩⟩
  simp [art105HolidayBroadCandidate, art105HolidayNarrowCandidate,
    art105HolidayRolloverDualModel, LegalModel.literal]

/-- 第一百零六条第一、二款申请恢复期间输入（连读第一百零五条第一、二、四款：以障碍消除日、申请日与适用节假日日历表经 `art105PeriodEndModel` 计算非在押五日期满日，自然承接法定节假日顺延）。 -/
@[legal_model] structure Art106PeriodRestorationFacts where
  isParty : FactStatus
  forceMajeureOrGoodCause : FactStatus
  missedDeadline : FactStatus
  obstacleClearedDate : Ymd
  applicationDate : Ymd
  schedule : DaySchedule
  courtRuledGrant : FactStatus

/-- 第一百零六条第一、二款：障碍消除后五日以内（连读第一百零五条不计起算当日且非在押期间末日遇节假日顺延至节假日后第一日）申请恢复期间及法院裁定。返回（五日内申请资格成立，经人民法院裁定准许恢复）。 -/
@[legal_model] def art106PeriodRestorationModel :
    LegalModel (Art106PeriodRestorationFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 106) "1"
      "当事人由于不能抗拒的原因或者有其他正当理由而耽误期限的，在障碍消除后五日以内，可以申请继续进行应当在期满以前完成的诉讼活动。")
    "当事人因不可抗力或其他正当理由耽误期限，且在障碍消除后依法计算的五日期间以内（连读第 105 条不计起算当日，非在押期间最后一日为节假日的顺延至节假日后第一日）提出申请的，具备申请资格；是否准许由人民法院独立裁定。"
    "两项输出区分依法顺延后五日内申请资格与第二款人民法院裁定准许结果；无效日期、申请日早于障碍消除日或节假日日历缺失时失败关闭返回 `.undetermined`。"
    (fun f =>
      let withinFiveDayWindow : FactStatus :=
        if !f.obstacleClearedDate.valid || !f.applicationDate.valid ||
            f.applicationDate.toOrdinal < f.obstacleClearedDate.toOrdinal then
          .undetermined
        else
          match art105PeriodEndModel.expected f.obstacleClearedDate (.days 5) false f.schedule with
          | .determined endDay =>
              if endDay.valid then
                FactStatus.ofBool (decide (f.applicationDate.toOrdinal ≤ endDay.toOrdinal))
              else
                .undetermined
          | .unknown _ => .undetermined
      let eligible :=
        f.isParty.and
          (f.forceMajeureOrGoodCause.and
            (f.missedDeadline.and withinFiveDayWindow))
      (eligible, eligible.and f.courtRuledGrant))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 106) "2" "前款申请是否准许，由人民法院裁定。")
        "第一百零六条第二款：恢复期间申请由人民法院裁定是否准许。",
       art105PeriodEndModel.asRelatedSupport
        "连读第一百零五条第一、二款：按日计算期间不计起算当日。",
       art105HolidayRolloverDualModel.asRelatedSupport
        "连读第一百零五条第四款：非在押期间最后一日为节假日的，以节假日后的第一日为期满日期。"])
    (externalFacts := ["是否当事人、是否因不可抗力或其他正当理由、是否耽误期限、障碍消除公历日、提出申请公历日、适用节假日日历表、人民法院是否裁定准许。"])

/-- 第一百零六条：承接第一百零五条节假日顺延的五日内申请恢复期间与法院裁定准许双输出全称充要条件。 -/
theorem art106_period_restoration_iff (f : Art106PeriodRestorationFacts) :
    ((art106PeriodRestorationModel.expected f).1 = .established ↔
      f.isParty = .established ∧ f.forceMajeureOrGoodCause = .established ∧
      f.missedDeadline = .established ∧
      ∃ endDay,
        art105PeriodEndModel.expected f.obstacleClearedDate (.days 5) false f.schedule = .determined endDay ∧
        f.obstacleClearedDate.valid = true ∧ f.applicationDate.valid = true ∧ endDay.valid = true ∧
        f.obstacleClearedDate.toOrdinal ≤ f.applicationDate.toOrdinal ∧
        f.applicationDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art106PeriodRestorationModel.expected f).1 = .negated ↔
      f.isParty = .negated ∨ f.forceMajeureOrGoodCause = .negated ∨
      f.missedDeadline = .negated ∨
      ∃ endDay,
        art105PeriodEndModel.expected f.obstacleClearedDate (.days 5) false f.schedule = .determined endDay ∧
        f.obstacleClearedDate.valid = true ∧ f.applicationDate.valid = true ∧ endDay.valid = true ∧
        f.obstacleClearedDate.toOrdinal ≤ f.applicationDate.toOrdinal ∧
        endDay.toOrdinal < f.applicationDate.toOrdinal) ∧
    ((art106PeriodRestorationModel.expected f).2 = .established ↔
      f.isParty = .established ∧ f.forceMajeureOrGoodCause = .established ∧
      f.missedDeadline = .established ∧
      (∃ endDay,
        art105PeriodEndModel.expected f.obstacleClearedDate (.days 5) false f.schedule = .determined endDay ∧
        f.obstacleClearedDate.valid = true ∧ f.applicationDate.valid = true ∧ endDay.valid = true ∧
        f.obstacleClearedDate.toOrdinal ≤ f.applicationDate.toOrdinal ∧
        f.applicationDate.toOrdinal ≤ endDay.toOrdinal) ∧
      f.courtRuledGrant = .established) ∧
    ((art106PeriodRestorationModel.expected f).2 = .negated ↔
      f.isParty = .negated ∨ f.forceMajeureOrGoodCause = .negated ∨
      f.missedDeadline = .negated ∨
      (∃ endDay,
        art105PeriodEndModel.expected f.obstacleClearedDate (.days 5) false f.schedule = .determined endDay ∧
        f.obstacleClearedDate.valid = true ∧ f.applicationDate.valid = true ∧ endDay.valid = true ∧
        f.obstacleClearedDate.toOrdinal ≤ f.applicationDate.toOrdinal ∧
        endDay.toOrdinal < f.applicationDate.toOrdinal) ∨
      f.courtRuledGrant = .negated) := by
  have hWinEst :
      (if !f.obstacleClearedDate.valid || !f.applicationDate.valid ||
          f.applicationDate.toOrdinal < f.obstacleClearedDate.toOrdinal then
        FactStatus.undetermined
      else
        match art105PeriodEndModel.expected f.obstacleClearedDate (.days 5) false f.schedule with
        | .determined endDay =>
            if endDay.valid then
              FactStatus.ofBool (decide (f.applicationDate.toOrdinal ≤ endDay.toOrdinal))
            else
              .undetermined
        | .unknown _ => .undetermined) = .established ↔
      ∃ endDay,
        art105PeriodEndModel.expected f.obstacleClearedDate (.days 5) false f.schedule = .determined endDay ∧
        f.obstacleClearedDate.valid = true ∧ f.applicationDate.valid = true ∧ endDay.valid = true ∧
        f.obstacleClearedDate.toOrdinal ≤ f.applicationDate.toOrdinal ∧
        f.applicationDate.toOrdinal ≤ endDay.toOrdinal := by
    by_cases hpre : (!f.obstacleClearedDate.valid || !f.applicationDate.valid ||
        f.applicationDate.toOrdinal < f.obstacleClearedDate.toOrdinal) = true
    · simp only [hpre, ↓reduceIte, reduceCtorEq, false_iff, not_exists]
      intro endDay ⟨_, h1, h2, _, hle, _⟩
      have hnotlt : ¬ f.applicationDate.toOrdinal < f.obstacleClearedDate.toOrdinal := Nat.not_lt.mpr hle
      simp [h1, h2, hnotlt] at hpre
    · simp only [hpre, Bool.false_eq_true, ↓reduceIte]
      have hvalid1 : f.obstacleClearedDate.valid = true := by
        cases hv : f.obstacleClearedDate.valid <;> simp_all
      have hvalid2 : f.applicationDate.valid = true := by
        cases hv : f.applicationDate.valid <;> simp_all
      have hle : f.obstacleClearedDate.toOrdinal ≤ f.applicationDate.toOrdinal := by
        have hnotlt : ¬ f.applicationDate.toOrdinal < f.obstacleClearedDate.toOrdinal := by
          intro hlt; apply hpre; simp [hlt]
        exact Nat.le_of_not_lt hnotlt
      cases hend : art105PeriodEndModel.expected f.obstacleClearedDate (.days 5) false f.schedule with
      | unknown r => simp
      | determined endDay =>
        cases hve : endDay.valid
        · simp [hve]
        · by_cases hleEnd : f.applicationDate.toOrdinal ≤ endDay.toOrdinal <;>
            simp [FactStatus.ofBool, hvalid1, hvalid2, hve, hle, hleEnd]
  have hWinNeg :
      (if !f.obstacleClearedDate.valid || !f.applicationDate.valid ||
          f.applicationDate.toOrdinal < f.obstacleClearedDate.toOrdinal then
        FactStatus.undetermined
      else
        match art105PeriodEndModel.expected f.obstacleClearedDate (.days 5) false f.schedule with
        | .determined endDay =>
            if endDay.valid then
              FactStatus.ofBool (decide (f.applicationDate.toOrdinal ≤ endDay.toOrdinal))
            else
              .undetermined
        | .unknown _ => .undetermined) = .negated ↔
      ∃ endDay,
        art105PeriodEndModel.expected f.obstacleClearedDate (.days 5) false f.schedule = .determined endDay ∧
        f.obstacleClearedDate.valid = true ∧ f.applicationDate.valid = true ∧ endDay.valid = true ∧
        f.obstacleClearedDate.toOrdinal ≤ f.applicationDate.toOrdinal ∧
        endDay.toOrdinal < f.applicationDate.toOrdinal := by
    by_cases hpre : (!f.obstacleClearedDate.valid || !f.applicationDate.valid ||
        f.applicationDate.toOrdinal < f.obstacleClearedDate.toOrdinal) = true
    · simp only [hpre, ↓reduceIte, reduceCtorEq, false_iff, not_exists]
      intro endDay ⟨_, h1, h2, _, hle, _⟩
      have hnotlt : ¬ f.applicationDate.toOrdinal < f.obstacleClearedDate.toOrdinal := Nat.not_lt.mpr hle
      simp [h1, h2, hnotlt] at hpre
    · simp only [hpre, Bool.false_eq_true, ↓reduceIte]
      have hvalid1 : f.obstacleClearedDate.valid = true := by
        cases hv : f.obstacleClearedDate.valid <;> simp_all
      have hvalid2 : f.applicationDate.valid = true := by
        cases hv : f.applicationDate.valid <;> simp_all
      have hle : f.obstacleClearedDate.toOrdinal ≤ f.applicationDate.toOrdinal := by
        have hnotlt : ¬ f.applicationDate.toOrdinal < f.obstacleClearedDate.toOrdinal := by
          intro hlt; apply hpre; simp [hlt]
        exact Nat.le_of_not_lt hnotlt
      cases hend : art105PeriodEndModel.expected f.obstacleClearedDate (.days 5) false f.schedule with
      | unknown r => simp
      | determined endDay =>
        cases hve : endDay.valid
        · simp [hve]
        · by_cases hleEnd : f.applicationDate.toOrdinal ≤ endDay.toOrdinal
          · have hnotlt : ¬ endDay.toOrdinal < f.applicationDate.toOrdinal := Nat.not_lt.mpr hleEnd
            simp [FactStatus.ofBool, hvalid1, hvalid2, hve, hle, hleEnd, hnotlt]
          · have hlt : endDay.toOrdinal < f.applicationDate.toOrdinal := Nat.lt_of_not_ge hleEnd
            simp [FactStatus.ofBool, hvalid1, hvalid2, hve, hle, hleEnd, hlt]
  simp only [art106PeriodRestorationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    hWinEst, hWinNeg, and_assoc, or_assoc, iff_self, and_self]

/-- 第一百零六条连读第一百零五条国庆法定节假日顺延与同 12 日间隔对照定理：
- 2026-09-26 障碍消除，不计起算日第五日为 2026-10-01，依国务院办公厅 2026 年国庆节放假安排（10 月 1 日至 7 日）顺延至 2026-10-08；
- 2026-10-08 申请（相隔 12 日）仍在期内，资格成立且与法院裁定待核/准许/不准许三态分离；2026-10-09 申请已超期，返回（否，否）；
- 对照 2026-08-05 障碍消除、2026-08-17 申请（同样相隔 12 日，但第五日 8 月 10 日非节假日不顺延），精确区分返回（否，否）。 -/
theorem art106_national_day_2026_rollover_and_same_gap_contrast :
    let sched2026 : DaySchedule := fun d =>
      if !d.valid then .unknown
      else if d.year == 2026 && d.month == 10 && 1 ≤ d.day && d.day ≤ 7 then .statutoryHoliday
      else .workday
    (Ymd.mk 2026 10 8).toOrdinal - (Ymd.mk 2026 9 26).toOrdinal = 12 ∧
    (Ymd.mk 2026 8 17).toOrdinal - (Ymd.mk 2026 8 5).toOrdinal = 12 ∧
    art105PeriodEndModel.expected ⟨2026, 9, 26⟩ (.days 5) false sched2026 = .determined ⟨2026, 10, 8⟩ ∧
    art106PeriodRestorationModel.expected
      ⟨.established, .established, .established, ⟨2026, 9, 26⟩, ⟨2026, 10, 8⟩, sched2026, .undetermined⟩ =
      (.established, .undetermined) ∧
    art106PeriodRestorationModel.expected
      ⟨.established, .established, .established, ⟨2026, 9, 26⟩, ⟨2026, 10, 8⟩, sched2026, .established⟩ =
      (.established, .established) ∧
    art106PeriodRestorationModel.expected
      ⟨.established, .established, .established, ⟨2026, 9, 26⟩, ⟨2026, 10, 8⟩, sched2026, .negated⟩ =
      (.established, .negated) ∧
    art106PeriodRestorationModel.expected
      ⟨.established, .established, .established, ⟨2026, 9, 26⟩, ⟨2026, 10, 9⟩, sched2026, .undetermined⟩ =
      (.negated, .negated) ∧
    art105PeriodEndModel.expected ⟨2026, 8, 5⟩ (.days 5) false sched2026 = .determined ⟨2026, 8, 10⟩ ∧
    art106PeriodRestorationModel.expected
      ⟨.established, .established, .established, ⟨2026, 8, 5⟩, ⟨2026, 8, 17⟩, sched2026, .undetermined⟩ =
      (.negated, .negated) := by
  decide

/-- 第一百零七条：诉讼文件直接送达、代收与留置送达输入。 -/
@[legal_model] structure Art107ServiceFacts where
  deliveredToRecipientPersonally : FactStatus
  recipientAbsent : FactStatus
  deliveredToAdultFamilyOrUnitLead : FactStatus
  recipientOrProxyRefused : FactStatus
  witnessPresentAndExplained : FactStatus
  leftAtResidenceAndNotedReceiptSigned : FactStatus

/-- 第一百零七条第一、二款：返回（直接或代收送达有效，留置送达有效，整体视为有效送达）。 -/
@[legal_model] def art107ServiceOfProcessModel :
    LegalModel (Art107ServiceFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 107) "1"
      "送达传票、通知书和其他诉讼文件应当交给收件人本人；如果本人不在，可以交给他的成年家属或者所在单位的负责人员代收。")
    "直接送达本人或在本人不在时交成年家属/所在单位负责人员代收均有效；本人或代收人拒收或拒签盖章时，经邀请邻居或其他见证人到场说明情况、留置住处并在送达证记明拒绝事由与日期由送达人签名即视为送达。"
    "三项输出分别刻画直接/代收送达、留置送达与综合送达效力，确保代收须以本人不在为前提。"
    (fun f =>
      let directOrProxy :=
        f.deliveredToRecipientPersonally.or
          (f.recipientAbsent.and f.deliveredToAdultFamilyOrUnitLead)
      let depositService :=
        f.recipientOrProxyRefused.and
          (f.witnessPresentAndExplained.and f.leftAtResidenceAndNotedReceiptSigned)
      (directOrProxy, depositService, directOrProxy.or depositService))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 107) "2"
          "收件人本人或者代收人拒绝接收或者拒绝签名、盖章的时候，送达人可以邀请他的邻居或者其他见证人到场，说明情况，把文件留在他的住处，在送达证上记明拒绝的事由、送达的日期，由送达人签名，即认为已经送达。")
        "第一百零七条第二款：留置送达的法定程序要件。"])
    (externalFacts := ["是否交给本人、本人是否不在、是否交成年家属或所在单位负责人员代收、是否拒收或拒签盖章、是否邀请邻居或见证人到场说明、是否留置住处并记明事由日期且由送达人签名。"])

/-- 第一百零七条：直接/代收送达、留置送达与综合有效送达三输出全称充要条件。 -/
theorem art107_service_of_process_iff (f : Art107ServiceFacts) :
    ((art107ServiceOfProcessModel.expected f).1 = .established ↔
      f.deliveredToRecipientPersonally = .established ∨
      (f.recipientAbsent = .established ∧ f.deliveredToAdultFamilyOrUnitLead = .established)) ∧
    ((art107ServiceOfProcessModel.expected f).1 = .negated ↔
      f.deliveredToRecipientPersonally = .negated ∧
      (f.recipientAbsent = .negated ∨ f.deliveredToAdultFamilyOrUnitLead = .negated)) ∧
    ((art107ServiceOfProcessModel.expected f).2.1 = .established ↔
      f.recipientOrProxyRefused = .established ∧
      f.witnessPresentAndExplained = .established ∧
      f.leftAtResidenceAndNotedReceiptSigned = .established) ∧
    ((art107ServiceOfProcessModel.expected f).2.1 = .negated ↔
      f.recipientOrProxyRefused = .negated ∨
      f.witnessPresentAndExplained = .negated ∨
      f.leftAtResidenceAndNotedReceiptSigned = .negated) ∧
    ((art107ServiceOfProcessModel.expected f).2.2 = .established ↔
      (f.deliveredToRecipientPersonally = .established ∨
       (f.recipientAbsent = .established ∧ f.deliveredToAdultFamilyOrUnitLead = .established)) ∨
      (f.recipientOrProxyRefused = .established ∧
       f.witnessPresentAndExplained = .established ∧
       f.leftAtResidenceAndNotedReceiptSigned = .established)) ∧
    ((art107ServiceOfProcessModel.expected f).2.2 = .negated ↔
      (f.deliveredToRecipientPersonally = .negated ∧
       (f.recipientAbsent = .negated ∨ f.deliveredToAdultFamilyOrUnitLead = .negated)) ∧
      (f.recipientOrProxyRefused = .negated ∨
       f.witnessPresentAndExplained = .negated ∨
       f.leftAtResidenceAndNotedReceiptSigned = .negated)) := by
  simp [art107ServiceOfProcessModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-! ## 第一百零八条：刑诉法专属法定用语定义 -/

/-- 第一百零八条第（二）项明列的六类“当事人”。 -/
@[legal_model, legal_non_action] inductive Art108PartyRole where
  | victim
  | privateProsecutor
  | criminalSuspect
  | defendant
  | incidentalCivilPlaintiff
  | incidentalCivilDefendant
  deriving DecidableEq, Repr

/-- 第一百零八条第（二）项：六类“当事人”明列模型。 -/
@[legal_model] def art108PartyRolesModel : LegalModel (List Art108PartyRole) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 108) "1.2"
      "（二）“当事人”是指被害人、自诉人、犯罪嫌疑人、被告人、附带民事诉讼的原告人和被告人；")
    "明确限定刑事诉讼法中“当事人”的六类闭合主体范围。"
    "遵循法律术语相对性，本枚举仅限刑事诉讼法语境。"
    [.victim, .privateProsecutor, .criminalSuspect, .defendant,
     .incidentalCivilPlaintiff, .incidentalCivilDefendant]

/-- 第一百零八条第（二）项当事人词项映射。 -/
@[legal_model] def art108PartyRolesMapping :
    LegalModel.EnumerationMapping art108PartyRolesModel :=
  art108PartyRolesModel.mapAtoms
    [("被害人", .victim),
     ("自诉人", .privateProsecutor),
     ("犯罪嫌疑人", .criminalSuspect),
     ("被告人", .defendant),
     ("附带民事诉讼的原告人", .incidentalCivilPlaintiff),
     ("附带民事诉讼的原告人和被告人", .incidentalCivilDefendant)]

/-- 第一百零八条第（四）项明列的七类“诉讼参与人”。 -/
@[legal_model, legal_non_action] inductive Art108ParticipantRole where
  | party
  | statutoryAgent
  | litigationAgent
  | defender
  | witness
  | appraiser
  | interpreter
  deriving DecidableEq, Repr

/-- 第一百零八条第（四）项：七类“诉讼参与人”明列模型。 -/
@[legal_model] def art108ParticipantRolesModel : LegalModel (List Art108ParticipantRole) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 108) "1.4"
      "（四）“诉讼参与人”是指当事人、法定代理人、诉讼代理人、辩护人、证人、鉴定人和翻译人员；")
    "明确限定刑事诉讼法中“诉讼参与人”的七类主体范围，不包含办案机关工作人员。"
    "遵循法律术语相对性，仅限刑事诉讼法语境。"
    [.party, .statutoryAgent, .litigationAgent, .defender, .witness, .appraiser, .interpreter]

/-- 第一百零八条第（四）项诉讼参与人词项映射。 -/
@[legal_model] def art108ParticipantRolesMapping :
    LegalModel.EnumerationMapping art108ParticipantRolesModel :=
  art108ParticipantRolesModel.mapAtoms
    [("当事人", .party),
     ("法定代理人", .statutoryAgent),
     ("诉讼代理人", .litigationAgent),
     ("辩护人", .defender),
     ("证人", .witness),
     ("鉴定人", .appraiser),
     ("翻译人员", .interpreter)]

/-- 第一百零八条第（六）项明列的七类刑事诉讼法专属“近亲属”（不含祖父母、外祖父母、孙子女、外孙子女）。 -/
@[legal_model, legal_non_action] inductive Art108CloseRelative where
  | husband
  | wife
  | father
  | mother
  | son
  | daughter
  | fullSibling
  deriving DecidableEq, Repr

/-- 第一百零八条第（六）项：刑事诉讼法专属七类“近亲属”明列模型。 -/
@[legal_model] def art108CloseRelativesModel : LegalModel (List Art108CloseRelative) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 108) "1.6" "（六）“近亲属”是指夫、妻、父、母、子、女、同胞兄弟姊妹。")
    "明确限定刑事诉讼法中的“近亲属”仅为夫、妻、父、母、子、女、同胞兄弟姊妹七类，范围窄于民法典近亲属定义。"
    "严格遵循法律术语相对性，不与民法典第 1045 条近亲属外延合并。"
    [.husband, .wife, .father, .mother, .son, .daughter, .fullSibling]

/-- 第一百零八条第（六）项近亲属词项映射。 -/
@[legal_model] def art108CloseRelativesMapping :
    LegalModel.EnumerationMapping art108CloseRelativesModel :=
  art108CloseRelativesModel.mapAtoms
    [("夫", .husband),
     ("妻", .wife),
     ("父", .father),
     ("母", .mother),
     ("子", .son),
     ("女", .daughter),
     ("同胞兄弟姊妹", .fullSibling)]

/-- 第一百零八条第（一）至（六）项：刑诉法核心法定用语主体归属判定。
返回（构成“当事人”，构成“诉讼参与人”，构成刑诉法专属“近亲属”）。 -/
@[legal_model] def art108StatutoryDefinitionsModel :
    LegalModel ((Art108PartyRole → FactStatus) → (Art108ParticipantRole → FactStatus) →
      (Art108CloseRelative → FactStatus) → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 108) "1" "本法下列用语的含意是：")
    "综合第（一）至（六）项定义：第（二）项六类构成当事人，第（四）项七类构成诉讼参与人，第（六）项七类构成刑诉法专属近亲属；第（一）（三）（五）项同步固定侦查、法定代理人与诉讼代理人法源界定。"
    "三项输出严格按本法法定列举范围判定，拒绝越域套用其他部门法定义。"
    (fun partyFn partFn relFn =>
      (anyOf (art108PartyRolesModel.expected.map partyFn),
       anyOf (art108ParticipantRolesModel.expected.map partFn),
       anyOf (art108CloseRelativesModel.expected.map relFn)))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 108) "1.1"
          "（一）“侦查”是指公安机关、人民检察院对于刑事案件，依照法律进行的收集证据、查明案情的工作和有关的强制性措施；")
        "第一项：侦查定义。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 108) "1.3"
          "（三）“法定代理人”是指被代理人的父母、养父母、监护人和负有保护责任的机关、团体的代表；")
        "第三项：法定代理人定义。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 108) "1.5"
          "（五）“诉讼代理人”是指公诉案件的被害人及其法定代理人或者近亲属、自诉案件的自诉人及其法定代理人委托代为参加诉讼的人和附带民事诉讼的当事人及其法定代理人委托代为参加诉讼的人；")
        "第五项：诉讼代理人定义。"])
    (externalFacts := ["主体是否符合当事人、诉讼参与人或近亲属各自法定列举类别。"])

/-- 第一百零八条：当事人、诉讼参与人与刑诉法专属近亲属三输出全称充要条件。 -/
theorem art108_statutory_definitions_iff (p : Art108PartyRole → FactStatus)
    (q : Art108ParticipantRole → FactStatus) (r : Art108CloseRelative → FactStatus) :
    ((art108StatutoryDefinitionsModel.expected p q r).1 = .established ↔
      p .victim = .established ∨ p .privateProsecutor = .established ∨
      p .criminalSuspect = .established ∨ p .defendant = .established ∨
      p .incidentalCivilPlaintiff = .established ∨ p .incidentalCivilDefendant = .established) ∧
    ((art108StatutoryDefinitionsModel.expected p q r).1 = .negated ↔
      p .victim = .negated ∧ p .privateProsecutor = .negated ∧
      p .criminalSuspect = .negated ∧ p .defendant = .negated ∧
      p .incidentalCivilPlaintiff = .negated ∧ p .incidentalCivilDefendant = .negated) ∧
    ((art108StatutoryDefinitionsModel.expected p q r).2.1 = .established ↔
      q .party = .established ∨ q .statutoryAgent = .established ∨
      q .litigationAgent = .established ∨ q .defender = .established ∨
      q .witness = .established ∨ q .appraiser = .established ∨
      q .interpreter = .established) ∧
    ((art108StatutoryDefinitionsModel.expected p q r).2.1 = .negated ↔
      q .party = .negated ∧ q .statutoryAgent = .negated ∧
      q .litigationAgent = .negated ∧ q .defender = .negated ∧
      q .witness = .negated ∧ q .appraiser = .negated ∧
      q .interpreter = .negated) ∧
    ((art108StatutoryDefinitionsModel.expected p q r).2.2 = .established ↔
      r .husband = .established ∨ r .wife = .established ∨
      r .father = .established ∨ r .mother = .established ∨
      r .son = .established ∨ r .daughter = .established ∨
      r .fullSibling = .established) ∧
    ((art108StatutoryDefinitionsModel.expected p q r).2.2 = .negated ↔
      r .husband = .negated ∧ r .wife = .negated ∧
      r .father = .negated ∧ r .mother = .negated ∧
      r .son = .negated ∧ r .daughter = .negated ∧
      r .fullSibling = .negated) := by
  simp [art108StatutoryDefinitionsModel, art108PartyRolesModel, art108ParticipantRolesModel,
    art108CloseRelativesModel, LegalModel.literal, anyOf, or_est_iff, or_neg_iff]

/-! ## 公历月/节假日边界与三态未决验证例 -/

-- 2024-05-01 为劳动节法定假日：非在押期间起算于 2024-04-21 的 10 日期间顺延至 2024-05-02，
-- 而在押期间不得因节假日延长，仍严格止于 2024-05-01。
example :
    let sched : DaySchedule := fun d =>
      if d = ⟨2024, 5, 1⟩ then .statutoryHoliday else .workday
    art105PeriodEndModel.expected ⟨2024, 4, 21⟩ (.days 10) false sched = .determined ⟨2024, 5, 2⟩ ∧
    art105PeriodEndModel.expected ⟨2024, 4, 21⟩ (.days 10) true sched = .determined ⟨2024, 5, 1⟩ ∧
    art105PeriodEndModel.expected ⟨2024, 1, 31⟩ (.months 1) true sched = .determined ⟨2024, 2, 29⟩ := by
  decide

end CnLaw.Semantics.Procedural.CriminalProcedurePart1.CoerciveMeasuresAndIncidental
