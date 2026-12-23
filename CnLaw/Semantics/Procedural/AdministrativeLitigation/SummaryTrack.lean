import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 行政诉讼法第82–84条 · 简易程序准入、独任审限与转普通程序
版本施行日 2017-07-01，核对日期 2026-12-15。
https://ipc.court.gov.cn/zh-cn/news/view-396.html
行诉法解释（2018-02-08施行）第102、105条 https://www.court.gov.cn/zixun/xiangqing/80342.html
繁简分流意见（2021-06-01施行）第8、12条 https://www.court.gov.cn/shenpan/xiangqing/306061.html
按同一案件分阶段核对。区分第82条第1款、第2款的准入根据与法院是否实际适用。
-/

namespace CnLaw.Semantics.AdministrativeLitigation.SummaryTrack
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的纯逻辑消去引理"]
private theorem or_pos (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值否定的纯逻辑消去引理"]
private theorem not_pos (x : FactStatus) :
    x.not = .established ↔ x = .negated := by cases x <;> decide

@[legal_source] def amount : LawSource.SourceText where
  provision := ⟨.registered "cn_09_002", "2017-06-27", 82, "1.2"⟩
  quotation := "（二）案件涉及款额二千元以下的；"

/-- 是否涉及款额与数额的证据分开，未涉款不能按零元纳入。 -/
@[legal_model] def smallAmount : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := amount
     methods := [.literal]
     conclusion := "案件涉及款额且不超过200000分，才满足本项。"
     scopeNote := "以下含本数，款额待查不填零，不据此单独决定程序。"
     externalFacts := ["是否涉及款额、依法核定的本案款额，单位为分。"] },
   fun monetary fen => monetary.and
     (match fen with
      | none => .undetermined
      | some n => .ofBool (decide (n ≤ 200000)))⟩

theorem amount_iff (m : FactStatus) (a : Option Nat) :
    smallAmount.expected m a = .established ↔
      m = .established ∧ ∃ n, a = some n ∧ n ≤ 200000 := by
  simp only [smallAmount, FactStatus.and_eq_established_iff]
  cases a with
  | none => simp
  | some n => by_cases h : n ≤ 200000 <;> simp [h, FactStatus.ofBool]

theorem cent_boundary :
    let s := smallAmount.expected .established
    s (some 0) = .established ∧ s (some 1) = .established ∧
      s (some 199999) = .established ∧ s (some 200000) = .established ∧
      s (some 200001) = .negated ∧ s none = .undetermined ∧
      smallAmount.expected .negated none = .negated := by decide

@[legal_source] def onSite : LawSource.SourceText where
  provision := ⟨.registered "cn_09_002", "2017-06-27", 82, "1.1"⟩
  quotation := "（一）被诉行政行为是依法当场作出的；"

@[legal_source] def disclosure : LawSource.SourceText where
  provision := ⟨.registered "cn_09_002", "2017-06-27", 82, "1.3"⟩
  quotation := "（三）属于政府信息公开案件的。"

@[legal_source] def clarity : LawSource.SourceText where
  provision := ⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释",
    "2018-02-08", 102, "1"⟩
  quotation := "行政诉讼法第八十二条规定的行政案件中的“事实清楚”，是指当事人对争议的事实陈述基本一致，并能提供相应的证据，无须人民法院调查收集证据即可查明事实；“权利义务关系明确”，是指行政法律关系中权利和义务能够明确区分；“争议不大”，是指当事人对行政行为的合法性、责任承担等没有实质分歧。"

@[legal_model] structure Merits where
  lawfulOnSite : FactStatus
  monetary : FactStatus
  fen : Option Nat
  informationDisclosure : FactStatus
  accountsAgree : FactStatus
  evidenceAvailable : FactStatus
  courtInvestigationUnneeded : FactStatus
  rightsDutiesClear : FactStatus
  noSubstantiveDisagreement : FactStatus

@[legal_model] def listed : LegalModel (Merits → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-06-27", 82, "1"⟩,
       "人民法院审理下列第一审行政案件，认为事实清楚、权利义务关系明确、争议不大的，可以适用简易程序："⟩
     methods := [.literal, .systematic]
     supporting := [⟨onSite, .relatedProvision, "依法当场作出。"⟩,
       ⟨amount, .relatedProvision, "涉款额门槛。"⟩,
       ⟨disclosure, .relatedProvision, "政府信息公开。"⟩,
       ⟨clarity, .relatedProvision, "分别核对法院对事实、权利义务和争议的评价。"⟩]
     conclusion := "三类之一且法院认为事实清楚、权利义务关系明确、争议不大，才通过第一款的案情筛查。"
     scopeNote := "只核对案情。审级及排除项另由准入规则统一核对。"
     externalFacts := ["案件分类和款额、法院对当事人事实陈述、证据、调查需要、权义及实质分歧的判断。"] },
   fun m =>
     (m.lawfulOnSite.or ((smallAmount.expected m.monetary m.fen).or m.informationDisclosure)).and
       ((m.accountsAgree.and (m.evidenceAvailable.and m.courtInvestigationUnneeded)).and
        (m.rightsDutiesClear.and m.noSubstantiveDisagreement))⟩

theorem merits_iff (m : Merits) :
    listed.expected m = .established ↔
      (m.lawfulOnSite = .established ∨ smallAmount.expected m.monetary m.fen = .established ∨
        m.informationDisclosure = .established) ∧
      (m.accountsAgree = .established ∧ m.evidenceAvailable = .established ∧
        m.courtInvestigationUnneeded = .established) ∧
      m.rightsDutiesClear = .established ∧ m.noSubstantiveDisagreement = .established := by
  simp only [listed, FactStatus.and_eq_established_iff, or_pos]

theorem disclosure_and_investigation :
    let m : Merits := ⟨.negated, .established, some 200001, .established, .established,
      .established, .established, .established, .established⟩
    listed.expected m = .established ∧
      listed.expected {m with courtInvestigationUnneeded := .negated} = .negated ∧
      listed.expected {m with informationDisclosure := .negated} = .negated := by decide

@[legal_source] def consent : LawSource.SourceText where
  provision := ⟨.registered "cn_09_002", "2017-06-27", 82, "2"⟩
  quotation := "除前款规定以外的第一审行政案件，当事人各方同意适用简易程序的，可以适用简易程序。"

@[legal_source] def consultation : LawSource.SourceText where
  provision := ⟨.pending "admin-case-flow-2021" "最高人民法院关于推进行政诉讼程序繁简分流改革的意见",
    "2021-06-01", 8, "2"⟩
  quotation := "人民法院依照行政诉讼法第八十二条第二款规定审理其他第一审行政案件，应当征求当事人意见。征求意见可以通过诉讼平台、电话、手机短信、即时通讯账号等简便方式进行。当事人不同意适用简易程序的，应当自收到通知之日起五日内向人民法院提出。期限内未提出异议的，人民法院可以按照简易程序进行审理。"

@[legal_source] def noReturn : LawSource.SourceText where
  provision := ⟨.pending "admin-case-flow-2021" "最高人民法院关于推进行政诉讼程序繁简分流改革的意见",
    "2021-06-01", 12, "2"⟩
  quotation := "由简易程序转为普通程序的案件，不得再转为简易程序审理。"

@[legal_model] structure Consultation where
  canvassed : FactStatus
  allAgreed : FactStatus
  allReceived : FactStatus
  allWindowsExpired : FactStatus
  timelyObjection : FactStatus

/-- 明示同意路径和意见第8条的期内无异议路径。 -/
@[legal_model] def otherCases : LegalModel (Consultation → FactStatus) :=
  ⟨{ source := consent
     methods := [.systematic]
     supporting := [⟨consultation, .relatedProvision, "其他一审案件须征求意见，逐方核实五日异议期。"⟩]
     conclusion := "征求意见后，各方同意或各方均已收通知、各自五日期满且均未按期异议，可走本路径。"
     scopeNote := "限已认定为前款以外的案件。无异议路径不推定当事人作出明示同意，证据矛盾须先核实。"
     externalFacts := ["已征求意见、各方明确同意、全体收悉、逐一核定五日届满、任一方是否按期反对。"] },
   fun c => c.canvassed.and (c.allAgreed.or
     (c.allReceived.and (c.allWindowsExpired.and c.timelyObjection.not)))⟩

theorem consultation_iff (c : Consultation) :
    otherCases.expected c = .established ↔
      c.canvassed = .established ∧ (c.allAgreed = .established ∨
        c.allReceived = .established ∧ c.allWindowsExpired = .established ∧
          c.timelyObjection = .negated) := by
  simp only [otherCases, FactStatus.and_eq_established_iff, or_pos, not_pos]

theorem silence_requires_expiry :
    let c : Consultation := ⟨.established, .negated, .established, .established, .negated⟩
    otherCases.expected c = .established ∧
      otherCases.expected {c with allWindowsExpired := .negated} = .negated ∧
      otherCases.expected {c with allReceived := .undetermined} = .undetermined ∧
      otherCases.expected {c with timelyObjection := .established} = .negated ∧
      otherCases.expected {c with allAgreed := .established, allWindowsExpired := .negated} =
        .established := by decide

@[legal_model] structure Stage where
  firstInstance : FactStatus
  remanded : FactStatus
  retrial : FactStatus
  alreadyConverted : FactStatus
  outsideFirstParagraph : FactStatus

@[legal_model] def access : LegalModel (Stage → Merits → Consultation → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-06-27", 82, "3"⟩, "发回重审、按照审判监督程序再审的案件不适用简易程序。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨consent, .relatedProvision, "仅前款以外案件适用协商途径。"⟩,
       ⟨noReturn, .relatedProvision, "已经转普不得转回。"⟩]
     conclusion := "第一审符合第一款案情或其他案件的协商路径可以准入。发回重审、审判监督再审及转普后转回均排除。"
     scopeNote := "准入不等于必须适用。前款范围由法院独立核定，不以第一款缺证推导第二款适用。"
     externalFacts := ["审级、发回重审、审判监督再审、转普历史、是否属前款以外的案件。"] },
   fun s m c =>
     (s.firstInstance.and (s.remanded.not.and (s.retrial.not.and s.alreadyConverted.not))).and
       ((listed.expected m).or (s.outsideFirstParagraph.and (otherCases.expected c)))⟩

theorem access_iff (s : Stage) (m : Merits) (c : Consultation) :
    access.expected s m c = .established ↔
      (s.firstInstance = .established ∧ s.remanded = .negated ∧ s.retrial = .negated ∧
        s.alreadyConverted = .negated) ∧
      (listed.expected m = .established ∨ s.outsideFirstParagraph = .established ∧
        otherCases.expected c = .established) := by
  simp only [access, FactStatus.and_eq_established_iff, or_pos, not_pos]

theorem exclusions_override (s : Stage) (m : Merits) (c : Consultation) :
    access.expected {s with remanded := .established} m c = .negated ∧
    access.expected {s with retrial := .established} m c = .negated ∧
    access.expected {s with alreadyConverted := .established} m c = .negated := by
  cases s.firstInstance <;> cases s.remanded <;> cases s.retrial <;>
    simp [access, FactStatus.not, FactStatus.and]

@[legal_model] def completion : LegalModel (Nat → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-06-27", 83, "1"⟩,
       "适用简易程序审理的行政案件，由审判员一人独任审理，并应当在立案之日起四十五日内审结。"⟩
     methods := [.literal]
     conclusion := "适用简易程序审结须一名审判员独任，立案起不超过四十五日。"
     scopeNote := "核验保持简易程序至审结的案件。计入的法定用时由期间规则核准，非原始日期差。"
     externalFacts := ["实际审理人数、独任者审判员资格、按第101条等核定的立案起算用时，0含当日。"] },
   fun n judge days =>
     ((FactStatus.ofBool (decide (n = 1))).and judge).and
       (match days with
        | none => .undetermined
        | some d => .ofBool (decide (d ≤ 45)))⟩

theorem completion_iff (n : Nat) (j : FactStatus) (days : Option Nat) :
    completion.expected n j days = .established ↔
      (n = 1 ∧ j = .established) ∧ ∃ d, days = some d ∧ d ≤ 45 := by
  simp only [completion, FactStatus.and_eq_established_iff]
  by_cases hn : n = 1
  · cases days with
    | none => simp [hn, FactStatus.ofBool]
    | some d => by_cases h : d ≤ 45 <;> simp [hn, h, FactStatus.ofBool]
  · simp [hn, FactStatus.ofBool]

theorem time_and_seats :
    let f := completion.expected 1 .established
    f (some 0) = .established ∧ f (some 44) = .established ∧
      f (some 45) = .established ∧ f (some 46) = .negated ∧ f none = .undetermined ∧
      completion.expected 2 .established (some 1) = .negated ∧
      completion.expected 1 .negated (some 45) = .negated := by decide

@[legal_source] def complexity : LawSource.SourceText where
  provision := ⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释",
    "2018-02-08", 105, "1"⟩
  quotation := "人民法院发现案情复杂，需要转为普通程序审理的，应当在审理期限届满前作出裁定并将合议庭组成人员及相关事项书面通知双方当事人。"

@[legal_model] structure Conversion where
  pendingSummary : FactStatus
  unsuitable : FactStatus
  complexityRequiresTransfer : FactStatus
  ruled : FactStatus
  beforeExpiry : FactStatus
  writtenPanelNoticeToBoth : FactStatus

@[legal_model] def transfer : LegalModel (Conversion → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-06-27", 84, "1"⟩, "人民法院在审理过程中，发现案件不宜适用简易程序的，裁定转为普通程序。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨complexity, .relatedProvision, "案情复杂需转普时须及时裁定及书面通知双方。"⟩]
     conclusion := "第一项查应当裁定转普，第二项仅查因案情复杂需转普时及时裁定及书面告知是否均已履行。"
     scopeNote := "以转普前在审状态为基点，另查履行。第二项否定也可能因不属复杂案件情形，不能单凭此推定违法。"
     externalFacts := ["简易在审、不宜适用的发现、因复杂而须转普、转普裁定及届满前作出、向双方书面通知合议庭组成及相关事项。"] },
   fun f => (f.pendingSummary.and (f.unsuitable.or f.complexityRequiresTransfer),
     (f.pendingSummary.and f.complexityRequiresTransfer).and
       (f.ruled.and (f.beforeExpiry.and f.writtenPanelNoticeToBoth)))⟩

theorem transfer_iff (f : Conversion) :
    (transfer.expected f).1 = .established ↔
      f.pendingSummary = .established ∧
        (f.unsuitable = .established ∨ f.complexityRequiresTransfer = .established) := by
  simp only [transfer, FactStatus.and_eq_established_iff, or_pos]

theorem complex_performance (f : Conversion) :
    (transfer.expected f).2 = .established ↔
      (f.pendingSummary = .established ∧ f.complexityRequiresTransfer = .established) ∧
        f.ruled = .established ∧ f.beforeExpiry = .established ∧
          f.writtenPanelNoticeToBoth = .established := by
  simp only [transfer, FactStatus.and_eq_established_iff]

theorem ruling_alone :
    let f : Conversion := ⟨.established, .established, .established, .established,
      .established, .negated⟩
    transfer.expected f = (.established, .negated) ∧
    transfer.expected {f with writtenPanelNoticeToBoth := .established} =
      (.established, .established) ∧
    transfer.expected {f with complexityRequiresTransfer := .negated} =
      (.established, .negated) := by decide


/-! ## NormVerify 逐条原文—规则机器对照投影（第82、83、84条） -/

/-- 第82条第1.1款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt82p1_1Item1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt82p1_1Item1Scope : LegalModel (List NvArt82p1_1Item1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_002", "2017-06-27"⟩ (.ordinary 82) "1.1"
    "（一）被诉行政行为是依法当场作出的；").literalModel
    "对应第82条第1.1款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt82p1_1Item1Mapping : LegalModel.EnumerationMapping nvArt82p1_1Item1Scope :=
  nvArt82p1_1Item1Scope.mapSingle "（一）被诉行政行为是依法当场作出的；"

/-- 第82条第1.2款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt82p1_2Item2Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt82p1_2Item2Scope : LegalModel (List NvArt82p1_2Item2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_002", "2017-06-27"⟩ (.ordinary 82) "1.2"
    "（二）案件涉及款额二千元以下的；").literalModel
    "对应第82条第1.2款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt82p1_2Item2Mapping : LegalModel.EnumerationMapping nvArt82p1_2Item2Scope :=
  nvArt82p1_2Item2Scope.mapSingle "（二）案件涉及款额二千元以下的；"

/-- 第82条第1.3款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt82p1_3Item3Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt82p1_3Item3Scope : LegalModel (List NvArt82p1_3Item3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_002", "2017-06-27"⟩ (.ordinary 82) "1.3"
    "（三）属于政府信息公开案件的。").literalModel
    "对应第82条第1.3款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt82p1_3Item3Mapping : LegalModel.EnumerationMapping nvArt82p1_3Item3Scope :=
  nvArt82p1_3Item3Scope.mapSingle "（三）属于政府信息公开案件的。"

/-- 第82条第1款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt82p1Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt82p1Scope : LegalModel (List NvArt82p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_002", "2017-06-27"⟩ (.ordinary 82) "1"
    "人民法院审理下列第一审行政案件，认为事实清楚、权利义务关系明确、争议不大的，可以适用简易程序：").literalModel
    "对应第82条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt82p1Mapping : LegalModel.EnumerationMapping nvArt82p1Scope :=
  nvArt82p1Scope.mapSingle "人民法院审理下列第一审行政案件，认为事实清楚、权利义务关系明确、争议不大的，可以适用简易程序："

@[norm_projection] def nvArt82p1Projection :
    LegalModel.EnumerationProjection nvArt82p1Scope :=
  nvArt82p1Mapping.statement .permission "人民法院"
    (decode := nvArt82p1Mapping.decodeExact
      "可以适用简易程序"
      "人民法院审理下列第一审行政案件，认为事实清楚、权利义务关系明确、争议不大的，可以适用简易程序：")
    (prerequisites := ["审理第一审行政案件", "认为事实清楚、权利义务关系明确、争议不大", "被诉行政行为是依法当场作出的", "案件涉及款额二千元以下的", "属于政府信息公开案件的"])
    (quantityConstraint := some "二千元以下")

/-- 第82条第2款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt82p2Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt82p2Scope : LegalModel (List NvArt82p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_002", "2017-06-27"⟩ (.ordinary 82) "2"
    "除前款规定以外的第一审行政案件，当事人各方同意适用简易程序的，可以适用简易程序。").literalModel
    "对应第82条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt82p2Mapping : LegalModel.EnumerationMapping nvArt82p2Scope :=
  nvArt82p2Scope.mapSingle "除前款规定以外的第一审行政案件，当事人各方同意适用简易程序的，可以适用简易程序。"

@[norm_projection] def nvArt82p2Projection :
    LegalModel.EnumerationProjection nvArt82p2Scope :=
  nvArt82p2Mapping.statement .permission "人民法院"
    (decode := nvArt82p2Mapping.decodeExact
      "可以适用简易程序"
      "除前款规定以外的第一审行政案件，当事人各方同意适用简易程序的，可以适用简易程序。")
    (prerequisites := ["除前款规定以外的第一审行政案件", "当事人各方同意适用简易程序的"])

/-- 第82条第3款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt82p3Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt82p3Scope : LegalModel (List NvArt82p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_002", "2017-06-27"⟩ (.ordinary 82) "3"
    "发回重审、按照审判监督程序再审的案件不适用简易程序。").literalModel
    "对应第82条第3款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt82p3Mapping : LegalModel.EnumerationMapping nvArt82p3Scope :=
  nvArt82p3Scope.mapSingle "发回重审、按照审判监督程序再审的案件不适用简易程序。"

@[norm_projection] def nvArt82p3Projection :
    LegalModel.EnumerationProjection nvArt82p3Scope :=
  nvArt82p3Mapping.statement .prohibition "人民法院"
    (decode := nvArt82p3Mapping.decodeExact
      "不适用简易程序"
      "发回重审、按照审判监督程序再审的案件不适用简易程序。")
    (prerequisites := ["发回重审、按照审判监督程序再审的案件"])

/-- 第83条第1款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt83p1Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt83p1Scope : LegalModel (List NvArt83p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_002", "2017-06-27"⟩ (.ordinary 83) "1"
    "适用简易程序审理的行政案件，由审判员一人独任审理，并应当在立案之日起四十五日内审结。").literalModel
    "对应第83条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt83p1Mapping : LegalModel.EnumerationMapping nvArt83p1Scope :=
  nvArt83p1Scope.mapSingle "适用简易程序审理的行政案件，由审判员一人独任审理，并应当在立案之日起四十五日内审结。"

@[norm_projection] def nvArt83p1Projection :
    LegalModel.EnumerationProjection nvArt83p1Scope :=
  nvArt83p1Mapping.statement .procedure "人民法院"
    (decode := nvArt83p1Mapping.decodeExact
      "由审判员一人独任审理，并应当在立案之日起四十五日内审结"
      "适用简易程序审理的行政案件，由审判员一人独任审理，并应当在立案之日起四十五日内审结。")
    (prerequisites := ["适用简易程序审理的行政案件"])
    (proceduralTiming := some "立案之日起四十五日内")
    (quantityConstraint := some "四十五日")

/-- 第84条第1款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt84p1Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt84p1Scope : LegalModel (List NvArt84p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_002", "2017-06-27"⟩ (.ordinary 84) "1"
    "人民法院在审理过程中，发现案件不宜适用简易程序的，裁定转为普通程序。").literalModel
    "对应第84条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt84p1Mapping : LegalModel.EnumerationMapping nvArt84p1Scope :=
  nvArt84p1Scope.mapSingle "人民法院在审理过程中，发现案件不宜适用简易程序的，裁定转为普通程序。"

@[norm_projection] def nvArt84p1Projection :
    LegalModel.EnumerationProjection nvArt84p1Scope :=
  nvArt84p1Mapping.statement .procedure "人民法院"
    (decode := nvArt84p1Mapping.decodeExact
      "裁定转为普通程序"
      "人民法院在审理过程中，发现案件不宜适用简易程序的，裁定转为普通程序。")
    (prerequisites := ["在审理过程中发现案件不宜适用简易程序的"])

end CnLaw.Semantics.AdministrativeLitigation.SummaryTrack
