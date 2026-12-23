import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerLicensingAndFirms
import CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPracticeAndBar

/-!
# 《中华人民共和国律师法》法律责任体系与纯内核缺陷反例证明

正式法名：《中华人民共和国律师法》（`cn_04_027`，2026 年 8 月 28 日第四次修正，2026 年 9 月 1 日施行）。
权威文本依据：全国人大网公布文本与仓库固定镜像 `china-law-mirror/法律/律师法`。

## 阅读导航
本模块完整形式化第六章法律责任（第 51–60 条），并严格遵循《反隐藏冲突铁律》（No-Hiding Rule），
以纯内核确定性证明揭示六项实质条文边界冲突、算术断崖与多解释分歧：
1. **第 51–54 条四级阶梯罚则与机关层级**：全部金额采用精确整数“分”（`Nat`），停业/停业整顿采用自然月数；区分设区的市级/直辖市区司法行政部门与省级司法行政部门的吊证权限；
2. **第 55 条累犯升级规则**：调用 `CnLaw.Kernel.TimePeriod` 精确按 1 公历年与“期满后 2 公历年”计算；
3. **第 56–60 条**：县级日常监管与处罚建议权、六个月以上停业满三年内禁任合伙人、被吊证者诉讼代理禁令与监护人/近亲属例外、律所对外赔偿与仅限故意或重大过失之追偿权、无证以律师名义执业违法所得 1–5 倍罚款、司法行政人员渎职追责；
4. **纯内核缺陷与分歧证明**：
   - `art42_vs_art51_item3_literal_discrepancy`：第 42 条“本人或者其近亲属”（析取）与第 51 条第（三）项“本人及其近亲属”（字面合取）在单方冲突时的漏罚分歧；
   - `art59_zero_gain_forces_zero_fine`：第 59 条无证执业仅按违法所得 1–5 倍罚款且无定额兜底，零违法所得时罚款恒为 0 分；
   - `art16_vs_art59_unlicensed_litigation_without_title_gap`：无证者未冒用“律师”名义违法代理诉讼违背第 16 条后段却落空于第 59 条罚则；
   - `art52_art53_art57_six_month_boundary_and_start_point_divergence`：第 52/53 条在 6 个月停业端点重叠并触发第 57 条 3 年禁任合伙人；5 个月停业阻断第 17 条第（三）项设立人资格却不阻断第 57 条合伙人资格；12 个月停业在“处罚日起 3 年”与“期满日起 3 年”之间存在整整 1 年解释分歧；
   - `art55_active_suspension_textual_gap`：第 55 条第 1 款字面仅覆及“期满后二年内”，停业执行期间再犯在字面口径下出现覆盖空白；
   - `art56_art59_county_competence_and_art57_revocation_asymmetry`：县级司法行政部门无权直接处罚执业律师（第 56 条）却可直接处罚无证执业者（第 59 条）；第 57 条第 2 款字面仅指“被吊销”，未提及第 12 条“撤销并注销”。
-/

namespace CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerLiabilityAndDefects
open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerLicensingAndFirms
open CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPracticeAndBar

@[legal_auxiliary "三值否定成立的充要条件，不涉及具体法条判断"]
private theorem fs_not_eq_established (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取成立的充要条件，不涉及具体法条判断"]
private theorem fs_or_eq_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "按纯公历年计算届满日（不含节假日顺延），用于检验法定期间起止边界"]
private def calendarPeriodEnd (start : Ymd) (spec : PeriodSpec) : TimeOutcome Ymd :=
  computePeriodEnd start spec .excludeStartDay .noRollover (fun _ => .workday)

/-- 律师法行政监管与处罚的司法行政部门层级。 -/
@[legal_model, legal_non_action] inductive JusticeAdminLevel where
  | county | municipalOrDistrict | provincial
  deriving DecidableEq, Repr

@[legal_model] def justiceAdminLevels : LegalModel (List JusticeAdminLevel) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 56 "1"
        "县级人民政府司法行政部门对律师和律师事务所的执业活动实施日常监督管理，对检查发现的问题，责令改正；对当事人的投诉，应当及时进行调查。县级人民政府司法行政部门认为律师和律师事务所的违法行为应当给予行政处罚的，应当向上级司法行政部门提出处罚建议。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 53 "1"
        "律师有下列行为之一的，由设区的市级或者直辖市的区人民政府司法行政部门给予停止执业六个月以上一年以下的处罚，可以处五万元以下的罚款；有违法所得的，没收违法所得；情节严重的，由省、自治区、直辖市人民政府司法行政部门吊销其律师执业证书；构成犯罪的，依法追究刑事责任：",
        .relatedProvision, "第六章按县级、设区的市级/直辖市区级、省级三级划分监管与处罚权限。"⟩]
     conclusion := "第六章划分县级、设区的市级/直辖市区级与省级三类地方司法行政部门层级。"
     scopeNote := "仅表征第六章行政层级划分，不替代具体机关设立档案。" },
   [.county, .municipalOrDistrict, .provincial]⟩

@[legal_model] def justiceAdminLevelsTerms :
    LegalModel.EnumerationMapping justiceAdminLevels :=
  { entries := [
      ("县级人民政府司法行政部门", [.county]),
      ("设区的市级或者直辖市的区人民政府司法行政部门", [.municipalOrDistrict]),
      ("省、自治区、直辖市人民政府司法行政部门", [.provincial])] }

/-! ## 第 51 条：轻度违法五项情形、罚则幅度与第 42/51(3) 多解释对照 -/

/-- 第 51 条律师轻度违法行为五项法定情形。 -/
@[legal_model, legal_non_action] inductive Art51Violation where
  | twoOrMoreFirms | unfairSolicitation | conflictOfInterest | postDepartureTwoYears | refuseLegalAid
  deriving DecidableEq, Repr

@[legal_model] def art51Violations : LegalModel (List Art51Violation) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 51 "1"
        "律师有下列行为之一的，由设区的市级或者直辖市的区人民政府司法行政部门给予警告，可以处五千元以下的罚款；有违法所得的，没收违法所得；情节严重的，给予停止执业三个月以下的处罚："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 51 "1.1"
        "（一）同时在两个以上律师事务所执业的；", .relatedProvision, "同时在两所以上执业。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 51 "1.2"
        "（二）以不正当手段承揽业务的；", .relatedProvision, "不正当承揽业务。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 51 "1.3"
        "（三）在同一案件中为双方当事人担任代理人，或者代理与本人及其近亲属有利益冲突的法律事务的；",
        .relatedProvision, "双方代理及“本人及其近亲属”利益冲突。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 51 "1.4"
        "（四）从人民法院、人民检察院离任后二年内担任诉讼代理人或者辩护人的；",
        .relatedProvision, "法院/检察院离任后二年内代理或辩护。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 51 "1.5"
        "（五）拒绝履行法律援助义务的。", .relatedProvision, "拒绝履行法律援助义务。"⟩]
     conclusion := "明列第 51 条五项可罚情形：市/区司法行政部门给予警告、可处 5000 元以下（≤ 500000 分）罚款、没收违法所得；情节严重给予 3 个月以下停止执业。"
     scopeNote := "罚款金额以分为单位精确表达；停止执业月数以自然月计且不含 0 月。" },
   [.twoOrMoreFirms, .unfairSolicitation, .conflictOfInterest,
    .postDepartureTwoYears, .refuseLegalAid]⟩

@[legal_model] def art51ViolationsTerms : LegalModel.EnumerationMapping art51Violations :=
  { entries := [
      ("同时在两个以上律师事务所执业的", [.twoOrMoreFirms]),
      ("以不正当手段承揽业务的", [.unfairSolicitation]),
      ("在同一案件中为双方当事人担任代理人，或者代理与本人及其近亲属有利益冲突的法律事务的", [.conflictOfInterest]),
      ("从人民法院、人民检察院离任后二年内担任诉讼代理人或者辩护人的", [.postDepartureTwoYears]),
      ("拒绝履行法律援助义务的", [.refuseLegalAid])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

/-- 第 51 条第（三）项“本人及其近亲属”与第 42 条“本人或者其近亲属”的两种法律解释读法。 -/
@[legal_model, legal_non_action] inductive ConflictPunishmentReading where
  | literalConjunctive | systematicDisjunctive
  deriving DecidableEq, Repr

@[legal_model] def conflictPunishmentReadings : LegalModel (List ConflictPunishmentReading) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 51 "1.3"
        "（三）在同一案件中为双方当事人担任代理人，或者代理与本人及其近亲属有利益冲突的法律事务的；"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 42 "1"
        "律师不得在同一案件中为双方当事人担任代理人，不得代理与本人或者其近亲属有利益冲突的法律事务。",
        .relatedProvision, "第 42 条行为规范采用析取词“或者”，第 51 条第（三）项罚则却写成“及其”。"⟩]
     conclusion := "并列保留按“及其”字面合取与依第 42 条体系析取两种解释分支，不擅自替法学复核择一。"
     scopeNote := "仅对照利益冲突处罚构成要件，不判定个案裁量结果。" },
   [.literalConjunctive, .systematicDisjunctive]⟩

@[legal_model] def conflictPunishmentReadingsTerms :
    LegalModel.EnumerationMapping conflictPunishmentReadings :=
  { entries := [
      ("本人及其近亲属", [.literalConjunctive]),
      ("本人或者其近亲属", [.systematicDisjunctive])] }

@[legal_model] def art51ConflictSanction :
    LegalModel (ConflictPunishmentReading → ConflictOfInterestFacts → FactStatus) :=
  ⟨{ source := conflictPunishmentReadings.reading.source
     methods := [.literal, .systematic]
     supporting := conflictPunishmentReadings.reading.supporting
     conclusion := "字面读法将“本人及其近亲属”作合取理解，体系读法对齐第 42 条作析取理解。"
     scopeNote := "仅核第 51 条第（三）项利益冲突分支的触发条件。"
     externalFacts := ["律师身份、是否同案双方代理、是否与本人有利益冲突、是否与近亲属有利益冲突。"] },
   fun reading f =>
     match f.isLawyer with
     | .established =>
       let conflict := match reading with
         | .literalConjunctive => f.conflictWithSelf.and f.conflictWithCloseRelative
         | .systematicDisjunctive => f.conflictWithSelf.or f.conflictWithCloseRelative
       f.representsBothSidesInSameCase.or conflict
     | _ => .undetermined⟩

/-- 缺陷证明 L1（对应审计线索 `4ad788346184`）：仅与律师本人或仅与近亲属存在利益冲突时，
第 42 条明确禁止，但按第 51 条第（三）项“本人及其近亲属”字面合取读法竟不落入处罚，而体系读法下二者一致。 -/
theorem art42_vs_art51_item3_literal_discrepancy :
    let selfOnly : ConflictOfInterestFacts :=
      ⟨.established, .negated, .established, .negated⟩
    let relativeOnly : ConflictOfInterestFacts :=
      ⟨.established, .negated, .negated, .established⟩
    (conflictOfInterestProhibited.expected selfOnly = .established ∧
     art51ConflictSanction.expected .literalConjunctive selfOnly = .negated ∧
     art51ConflictSanction.expected .systematicDisjunctive selfOnly = .established) ∧
    (conflictOfInterestProhibited.expected relativeOnly = .established ∧
     art51ConflictSanction.expected .literalConjunctive relativeOnly = .negated ∧
     art51ConflictSanction.expected .systematicDisjunctive relativeOnly = .established) := by
  decide

/-- 第 51 条处罚幅度合法性核验（罚款以分为单位，上限 500000 分 = 5000 元；停业上限 3 个月）。 -/
@[legal_model] structure LawyerPenaltyProposal where
  organ : JusticeAdminLevel
  severe : Bool
  warningGiven : Bool
  fineFen : Nat
  suspensionMonths : Nat
  revocationOrdered : Bool
  illegalGainFen : Nat
  confiscatedGainFen : Nat

@[legal_model] def art51PenaltyValid : LegalModel (LawyerPenaltyProposal → Bool) :=
  ⟨{ source := art51Violations.reading.source
     methods := [.literal]
     conclusion := "市/区司法行政部门给予警告、不超过 5000 元（500000 分）罚款，有违法所得须全额没收；情节严重时可并处 1–3 个月停止执业，不适用吊证。"
     scopeNote := "以自然月整数表达停止执业期限；0 月表示未处停业。"
     externalFacts := ["处罚机关层级、情节严重认定、实际罚没数额及停止执业月数。"] },
   fun p =>
     p.organ == .municipalOrDistrict &&
     !p.revocationOrdered &&
     p.warningGiven &&
     p.fineFen ≤ 500_000 &&
     p.confiscatedGainFen == p.illegalGainFen &&
     (if p.severe then 1 ≤ p.suspensionMonths && p.suspensionMonths ≤ 3 else p.suspensionMonths == 0)⟩

/-! ## 第 52 条：中度违法四项情形与 3–6 个月停止执业 -/

/-- 第 52 条律师中度违法行为四项法定情形。 -/
@[legal_model, legal_non_action] inductive Art52Violation where
  | privateEngagementOrFee | unjustifiedRefusalOrAbsence
  | seekDisputedInterest | leakTradeSecretOrPrivacy
  deriving DecidableEq, Repr

@[legal_model] def art52Violations : LegalModel (List Art52Violation) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 52 "1"
        "律师有下列行为之一的，由设区的市级或者直辖市的区人民政府司法行政部门给予警告，可以处一万元以下的罚款；有违法所得的，没收违法所得；情节严重的，给予停止执业三个月以上六个月以下的处罚："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 52 "1.1"
        "（一）私自接受委托、收取费用，接受委托人财物或者其他利益的；", .relatedProvision, "私自接案收费。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 52 "1.2"
        "（二）接受委托后，无正当理由，拒绝辩护或者代理，不按时出庭参加诉讼或者仲裁的；", .relatedProvision, "无正当理由拒辩或迟延出庭。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 52 "1.3"
        "（三）利用提供法律服务的便利牟取当事人争议的权益的；", .relatedProvision, "牟取争议权益。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 52 "1.4"
        "（四）泄露商业秘密或者个人隐私的。", .relatedProvision, "泄密商业秘密或个人隐私。"⟩]
     conclusion := "市/区司法行政部门给予警告、可处 1 万元以下（≤ 1000000 分）罚款、没收违法所得；情节严重给予 3–6 个月停止执业（含 3、6 两端点）。"
     scopeNote := "第 52 条无吊销执业证书档次；6 个月端点与第 53 条下限及第 57 条合伙人禁令相交。" },
   [.privateEngagementOrFee, .unjustifiedRefusalOrAbsence,
    .seekDisputedInterest, .leakTradeSecretOrPrivacy]⟩

@[legal_model] def art52ViolationsTerms : LegalModel.EnumerationMapping art52Violations :=
  { entries := [
      ("私自接受委托、收取费用，接受委托人财物或者其他利益的", [.privateEngagementOrFee]),
      ("接受委托后，无正当理由，拒绝辩护或者代理，不按时出庭参加诉讼或者仲裁的", [.unjustifiedRefusalOrAbsence]),
      ("利用提供法律服务的便利牟取当事人争议的权益的", [.seekDisputedInterest]),
      ("泄露商业秘密或者个人隐私的", [.leakTradeSecretOrPrivacy])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

@[legal_model] def art52PenaltyValid : LegalModel (LawyerPenaltyProposal → Bool) :=
  ⟨{ source := art52Violations.reading.source
     methods := [.literal]
     conclusion := "核验第 52 条处罚机关、警告、≤ 1000000 分罚款、全额没收违法所得及情节严重时 3–6 个月停止执业。"
     scopeNote := "不含吊证权限。"
     externalFacts := ["处罚机关层级、情节严重认定、罚没金额及停止执业月数。"] },
   fun p =>
     p.organ == .municipalOrDistrict &&
     !p.revocationOrdered &&
     p.warningGiven &&
     p.fineFen ≤ 1_000_000 &&
     p.confiscatedGainFen == p.illegalGainFen &&
     (if p.severe then 3 ≤ p.suspensionMonths && p.suspensionMonths ≤ 6 else p.suspensionMonths == 0)⟩

theorem art52_penalty_iff (p : LawyerPenaltyProposal) :
    art52PenaltyValid.expected p = true ↔
      p.organ = .municipalOrDistrict ∧ p.revocationOrdered = false ∧ p.warningGiven = true ∧
      p.fineFen ≤ 1_000_000 ∧ p.confiscatedGainFen = p.illegalGainFen ∧
      (if p.severe then 3 ≤ p.suspensionMonths ∧ p.suspensionMonths ≤ 6 else p.suspensionMonths = 0) := by
  cases hs : p.severe <;> simp [art52PenaltyValid, hs, and_assoc]

/-! ## 第 53 条：重度违法九项情形、6–12 个月停业与省级吊证 -/

/-- 第 53 条第 1 款律师重度违法行为九项法定情形。 -/
@[legal_model, legal_non_action] inductive Art53Violation where
  | improperContactOrInfluence | bribery | falseMaterialsToJusticeAdmin
  | falseEvidenceOrObstruction | colludeWithOpponent | disruptHearingOrder
  | inciteUnlawfulDisputeMeans | unlawfulCourtSpeech | leakStateSecret
  deriving DecidableEq, Repr

@[legal_model] def art53Violations : LegalModel (List Art53Violation) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 53 "1"
        "律师有下列行为之一的，由设区的市级或者直辖市的区人民政府司法行政部门给予停止执业六个月以上一年以下的处罚，可以处五万元以下的罚款；有违法所得的，没收违法所得；情节严重的，由省、自治区、直辖市人民政府司法行政部门吊销其律师执业证书；构成犯罪的，依法追究刑事责任："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 53 "1.1"
        "（一）违反规定会见法官、检察官、仲裁员以及其他有关工作人员，或者以其他不正当方式影响依法办理案件的；", .relatedProvision, "违规会见或不当影响办案。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 53 "1.2"
        "（二）向法官、检察官、仲裁员以及其他有关工作人员行贿，介绍贿赂或者指使、诱导当事人行贿的；", .relatedProvision, "行贿、介绍贿赂或诱导行贿。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 53 "1.3"
        "（三）向司法行政部门提供虚假材料或者有其他弄虚作假行为的；", .relatedProvision, "向司法行政部门弄虚作假。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 53 "1.4"
        "（四）故意提供虚假证据或者威胁、利诱他人提供虚假证据，妨碍对方当事人合法取得证据的；", .relatedProvision, "虚假证据或妨碍取证。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 53 "1.5"
        "（五）接受对方当事人财物或者其他利益，与对方当事人或者第三人恶意串通，侵害委托人权益的；", .relatedProvision, "收受对方财物恶意串通。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 53 "1.6"
        "（六）扰乱法庭、仲裁庭秩序，干扰诉讼、仲裁活动的正常进行的；", .relatedProvision, "扰乱法庭仲裁庭秩序。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 53 "1.7"
        "（七）煽动、教唆当事人采取扰乱公共秩序、危害公共安全等非法手段解决争议的；", .relatedProvision, "煽动教唆非法手段。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 53 "1.8"
        "（八）发表危害国家安全、恶意诽谤他人、严重扰乱法庭秩序的言论的；", .relatedProvision, "三类禁止言论。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 53 "1.9"
        "（九）泄露国家秘密的。", .relatedProvision, "泄露国家秘密。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 53 "2"
        "律师因故意犯罪受到刑事处罚的，由省、自治区、直辖市人民政府司法行政部门吊销其律师执业证书。",
        .relatedProvision, "第二款规定故意犯罪受刑罚强制由省级司法行政部门吊证。"⟩]
     conclusion := "一般情形由市/区部门处 6–12 个月停业、可处 5 万元以下（≤ 5000000 分）罚款并没收违法所得；情节严重或因故意犯罪受刑罚的，由省级部门吊销律师执业证书。"
     scopeNote := "第二款仅限故意犯罪，过失犯罪受刑事处罚不落入本款强制吊证（呼应第 10 条第（二）项）。" },
   [.improperContactOrInfluence, .bribery, .falseMaterialsToJusticeAdmin,
    .falseEvidenceOrObstruction, .colludeWithOpponent, .disruptHearingOrder,
    .inciteUnlawfulDisputeMeans, .unlawfulCourtSpeech, .leakStateSecret]⟩

@[legal_model] def art53ViolationsTerms : LegalModel.EnumerationMapping art53Violations :=
  { entries := [
      ("违反规定会见法官、检察官、仲裁员以及其他有关工作人员，或者以其他不正当方式影响依法办理案件的", [.improperContactOrInfluence]),
      ("向法官、检察官、仲裁员以及其他有关工作人员行贿，介绍贿赂或者指使、诱导当事人行贿的", [.bribery]),
      ("向司法行政部门提供虚假材料或者有其他弄虚作假行为的", [.falseMaterialsToJusticeAdmin]),
      ("故意提供虚假证据或者威胁、利诱他人提供虚假证据，妨碍对方当事人合法取得证据的", [.falseEvidenceOrObstruction]),
      ("接受对方当事人财物或者其他利益，与对方当事人或者第三人恶意串通，侵害委托人权益的", [.colludeWithOpponent]),
      ("扰乱法庭、仲裁庭秩序，干扰诉讼、仲裁活动的正常进行的", [.disruptHearingOrder]),
      ("煽动、教唆当事人采取扰乱公共秩序、危害公共安全等非法手段解决争议的", [.inciteUnlawfulDisputeMeans]),
      ("发表危害国家安全、恶意诽谤他人、严重扰乱法庭秩序的言论的", [.unlawfulCourtSpeech]),
      ("泄露国家秘密的", [.leakStateSecret])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

@[legal_model] def art53PenaltyValid : LegalModel (LawyerPenaltyProposal → Bool) :=
  ⟨{ source := art53Violations.reading.source
     methods := [.literal]
     conclusion := "非情节严重由市/区部门处 6–12 个月停业、≤ 5000000 分罚款并没收违法所得；情节严重由省级部门吊销律师执业证书、没收违法所得，且方案所列罚款亦不得超过 5000000 分法定上限。"
     scopeNote := "仅核第 53 条第 1 款行政处罚权限与幅度，刑事责任另依刑法；情节严重吊证分支不再要求警告或停业月数，但仍拒绝超过 5000000 分（5 万元）的超限罚款。"
     externalFacts := ["处罚机关层级、情节严重认定、罚没金额、停业月数及是否吊证。"] },
   fun p =>
     if p.severe then
       p.organ == .provincial && p.revocationOrdered &&
       p.fineFen ≤ 5_000_000 && p.confiscatedGainFen == p.illegalGainFen
     else
       p.organ == .municipalOrDistrict && !p.revocationOrdered &&
       6 ≤ p.suspensionMonths && p.suspensionMonths ≤ 12 &&
       p.fineFen ≤ 5_000_000 && p.confiscatedGainFen == p.illegalGainFen⟩

/-- 第 53 条第 1 款全称充要定理：分别锁定情节严重（省级吊证 + 罚款 ≤ 5000000 分 + 全额没收）与
一般情节（市/区级 + 不吊证 + 6–12 月停业 + 罚款 ≤ 5000000 分 + 全额没收）两支，
并附严重分支零罚款通过与 5,000,001 分超限拒绝、一般分支市/区级合格与超限拒绝的正反对照。 -/
theorem art53_penalty_iff (p : LawyerPenaltyProposal) :
    (art53PenaltyValid.expected p = true ↔
      if p.severe then
        p.organ = .provincial ∧ p.revocationOrdered = true ∧
        p.fineFen ≤ 5_000_000 ∧ p.confiscatedGainFen = p.illegalGainFen
      else
        p.organ = .municipalOrDistrict ∧ p.revocationOrdered = false ∧
        6 ≤ p.suspensionMonths ∧ p.suspensionMonths ≤ 12 ∧
        p.fineFen ≤ 5_000_000 ∧ p.confiscatedGainFen = p.illegalGainFen) ∧
    art53PenaltyValid.expected ⟨.provincial, true, false, 0, 0, true, 0, 0⟩ = true ∧
    art53PenaltyValid.expected ⟨.provincial, true, false, 5_000_001, 0, true, 0, 0⟩ = false ∧
    art53PenaltyValid.expected ⟨.municipalOrDistrict, false, false, 5_000_000, 6, false, 0, 0⟩ = true ∧
    art53PenaltyValid.expected ⟨.municipalOrDistrict, false, false, 5_000_001, 6, false, 0, 0⟩ = false := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  cases hs : p.severe <;> simp [art53PenaltyValid, hs, and_assoc]

@[legal_model] def art53IntentionalCrimeRevocation :
    LegalModel (FactStatus → FactStatus → FactStatus → JusticeAdminLevel → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 53 "2"
        "律师因故意犯罪受到刑事处罚的，由省、自治区、直辖市人民政府司法行政部门吊销其律师执业证书。"
     methods := [.literal]
     conclusion := "律师因故意犯罪受刑事处罚时触发省级司法行政部门强制吊证；过失犯罪或非省级机关不成立本款职权。"
     scopeNote := "与《公证法》第 42 条第 2 款包含“职务过失犯罪”形成跨法不对称。"
     externalFacts := ["律师身份、受刑事处罚事实、是否属故意犯罪及作出吊证决定的机关层级。"] },
   fun isLawyer criminalPenalty isIntentional organ =>
     FactStatus.all [isLawyer, criminalPenalty, isIntentional, .ofBool (organ == .provincial)]⟩

theorem art53_intentional_crime_revocation_iff (l c i : FactStatus) (o : JusticeAdminLevel) :
    art53IntentionalCrimeRevocation.expected l c i o = .established ↔
      l = .established ∧ c = .established ∧ i = .established ∧ o = .provincial := by
  cases o <;> simp [art53IntentionalCrimeRevocation, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.ofBool, BEq.beq]

/-! ## 第 54 条：律师事务所八项违法与负责人连带罚则 -/

/-- 第 54 条第 1 款律师事务所八项违法行为枚举。 -/
@[legal_model, legal_non_action] inductive Art54Violation where
  | improperEngagementOrFee | illegalMajorChange | nonLegalCommercialActivity
  | unfairSolicitation | conflictCaseAcceptance | refuseLegalAid
  | falseMaterialsToJusticeAdmin | negligentManagementSeriousConsequence
  deriving DecidableEq, Repr

@[legal_model] def art54Violations : LegalModel (List Art54Violation) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 54 "1"
        "律师事务所有下列行为之一的，由设区的市级或者直辖市的区人民政府司法行政部门视其情节给予警告、停业整顿一个月以上六个月以下的处罚，可以处十万元以下的罚款；有违法所得的，没收违法所得；情节特别严重的，由省、自治区、直辖市人民政府司法行政部门吊销律师事务所执业证书："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 54 "1.1"
        "（一）违反规定接受委托、收取费用的；", .relatedProvision, "违规收案收费。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 54 "1.2"
        "（二）违反法定程序办理变更名称、负责人、章程、合伙协议、住所、合伙人等重大事项的；", .relatedProvision, "违规办理重大事项变更。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 54 "1.3"
        "（三）从事法律服务以外的经营活动的；", .relatedProvision, "从事非法律经营活动。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 54 "1.4"
        "（四）以诋毁其他律师事务所、律师或者支付介绍费等不正当手段承揽业务的；", .relatedProvision, "不正当承揽业务。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 54 "1.5"
        "（五）违反规定接受有利益冲突的案件的；", .relatedProvision, "违规接受利益冲突案件。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 54 "1.6"
        "（六）拒绝履行法律援助义务的；", .relatedProvision, "拒绝履行法律援助义务。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 54 "1.7"
        "（七）向司法行政部门提供虚假材料或者有其他弄虚作假行为的；", .relatedProvision, "弄虚作假。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 54 "1.8"
        "（八）对本所律师疏于管理，造成严重后果的。", .relatedProvision, "疏于管理造成严重后果。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 54 "2"
        "律师事务所因前款违法行为受到处罚的，对其负责人视情节轻重，给予警告或者处二万元以下的罚款。",
        .relatedProvision, "第二款规定对律所负责人的连带处罚。"⟩]
     conclusion := "明列律所八项违法行为：一般情形由市/区部门警告或停业整顿 1–6 个月、可处 10 万元以下罚款、没收违法所得；情节特别严重由省级部门吊销律所执业证书；受罚律所负责人可处警告或 2 万元以下罚款。"
     scopeNote := "区别于《公证法》第 42 条未设公证机构执业证书吊销罚则。" },
   [.improperEngagementOrFee, .illegalMajorChange, .nonLegalCommercialActivity,
    .unfairSolicitation, .conflictCaseAcceptance, .refuseLegalAid,
    .falseMaterialsToJusticeAdmin, .negligentManagementSeriousConsequence]⟩

@[legal_model] def art54ViolationsTerms : LegalModel.EnumerationMapping art54Violations :=
  { entries := [
      ("违反规定接受委托、收取费用的", [.improperEngagementOrFee]),
      ("违反法定程序办理变更名称、负责人、章程、合伙协议、住所、合伙人等重大事项的", [.illegalMajorChange]),
      ("从事法律服务以外的经营活动的", [.nonLegalCommercialActivity]),
      ("以诋毁其他律师事务所、律师或者支付介绍费等不正当手段承揽业务的", [.unfairSolicitation]),
      ("违反规定接受有利益冲突的案件的", [.conflictCaseAcceptance]),
      ("拒绝履行法律援助义务的", [.refuseLegalAid]),
      ("向司法行政部门提供虚假材料或者有其他弄虚作假行为的", [.falseMaterialsToJusticeAdmin]),
      ("对本所律师疏于管理，造成严重后果的", [.negligentManagementSeriousConsequence])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

/-- 第 54 条律所及负责人处罚方案核验输入。 -/
@[legal_model] structure FirmPenaltyProposal where
  organ : JusticeAdminLevel
  especiallySevere : Bool
  warningGiven : Bool
  suspensionRectificationMonths : Nat
  firmFineFen : Nat
  revocationOrdered : Bool
  illegalGainFen : Nat
  confiscatedGainFen : Nat
  headWarningGiven : Bool
  headFineFen : Nat

@[legal_model] def art54FirmAndHeadPenaltyValid : LegalModel (FirmPenaltyProposal → Bool) :=
  ⟨{ source := art54Violations.reading.source
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 54 "2"
        "律师事务所因前款违法行为受到处罚的，对其负责人视情节轻重，给予警告或者处二万元以下的罚款。",
        .relatedProvision, "负责人罚则：警告或 ≤ 2000000 分罚款。"⟩]
     conclusion := "律所一般处罚限市/区级（警告或 1–6 月停业整顿，≤ 10000000 分罚款，全额没收违法所得）；情节特别严重由省级吊证并全额没收，且所列律所罚款亦不得超过 10000000 分上限；负责人须在警告或 ≤ 2000000 分罚款范围内核验。"
     scopeNote := "第一款“警告、停业整顿一个月以上六个月以下”视情节择用其一或合并；情节特别严重分支不再要求律所警告或停业整顿月数，但仍拒绝超过 10000000 分（10 万元）的超限罚款。"
     externalFacts := ["处罚机关层级、情节特别严重认定、律所及负责人罚没数额与整顿月数。"] },
   fun p =>
     let headOk := (p.headWarningGiven || p.headFineFen > 0) && p.headFineFen ≤ 2_000_000
     let firmOk :=
       if p.especiallySevere then
         p.organ == .provincial && p.revocationOrdered &&
         p.firmFineFen ≤ 10_000_000 && p.confiscatedGainFen == p.illegalGainFen
       else
         p.organ == .municipalOrDistrict && !p.revocationOrdered &&
         (p.warningGiven || (1 ≤ p.suspensionRectificationMonths && p.suspensionRectificationMonths ≤ 6)) &&
         (p.suspensionRectificationMonths == 0 || (1 ≤ p.suspensionRectificationMonths && p.suspensionRectificationMonths ≤ 6)) &&
         p.firmFineFen ≤ 10_000_000 && p.confiscatedGainFen == p.illegalGainFen
     firmOk && headOk⟩

/-- 第 54 条律所及负责人处罚方案真双条件全称充要定理：
分别锁定情节特别严重（省级吊证 + 律所罚款 ≤ 10000000 分 + 全额没收）与一般情节（市/区级 + 不吊证 + 警告或 1–6 月停业整顿 + 律所罚款 ≤ 10000000 分 + 全额没收）两支以及负责人罚则，
并附市/区级一般处罚与省级特别严重零罚款的合格对照及两支超 10 万元一分（10,000,001 分）的越界拒绝。 -/
theorem art54_firm_and_head_penalty_iff (p : FirmPenaltyProposal) :
    (art54FirmAndHeadPenaltyValid.expected p = true ↔
      ((p.headWarningGiven = true ∨ 0 < p.headFineFen) ∧ p.headFineFen ≤ 2_000_000) ∧
      if p.especiallySevere then
        p.organ = .provincial ∧ p.revocationOrdered = true ∧
        p.firmFineFen ≤ 10_000_000 ∧ p.confiscatedGainFen = p.illegalGainFen
      else
        p.organ = .municipalOrDistrict ∧ p.revocationOrdered = false ∧
        (p.warningGiven = true ∨ (1 ≤ p.suspensionRectificationMonths ∧ p.suspensionRectificationMonths ≤ 6)) ∧
        (p.suspensionRectificationMonths = 0 ∨ (1 ≤ p.suspensionRectificationMonths ∧ p.suspensionRectificationMonths ≤ 6)) ∧
        p.firmFineFen ≤ 10_000_000 ∧ p.confiscatedGainFen = p.illegalGainFen) ∧
    art54FirmAndHeadPenaltyValid.expected
      ⟨.municipalOrDistrict, false, true, 0, 10_000_000, false, 0, 0, true, 0⟩ = true ∧
    art54FirmAndHeadPenaltyValid.expected
      ⟨.provincial, true, false, 0, 0, true, 0, 0, true, 0⟩ = true ∧
    art54FirmAndHeadPenaltyValid.expected
      ⟨.provincial, true, false, 0, 10_000_001, true, 0, 0, true, 0⟩ = false ∧
    art54FirmAndHeadPenaltyValid.expected
      ⟨.municipalOrDistrict, false, true, 0, 10_000_001, false, 0, 0, true, 0⟩ = false := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  cases hs : p.especiallySevere with
  | true =>
    simp only [art54FirmAndHeadPenaltyValid, hs, ite_true, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, decide_eq_true_eq, gt_iff_lt]
    exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩ => ⟨⟨h5, h6⟩, h1, h2, h3, h4⟩,
           fun ⟨⟨h5, h6⟩, h1, h2, h3, h4⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩⟩
  | false =>
    simp only [art54FirmAndHeadPenaltyValid, hs, Bool.false_eq_true, ite_false, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, gt_iff_lt]
    exact ⟨fun ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7, h8⟩ => ⟨⟨h7, h8⟩, h1, h2, h3, h4, h5, h6⟩,
           fun ⟨⟨h7, h8⟩, h1, h2, h3, h4, h5, h6⟩ => ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7, h8⟩⟩

/-! ## 第 55 条：累犯升级规则（精确公历期间）与停业期内再犯字面盲区 -/

/-- 第 55 条第 1 款律师累犯升级核查输入（使用 `TimePeriod.Ymd` 精确公历日期）。 -/
@[legal_model] structure LawyerRecidivismFacts where
  priorWarningDate : Option Ymd
  priorSuspensionExpirationDate : Option Ymd
  newOffenseDate : Ymd
  newOffenseWarrantsWarning : FactStatus
  newOffenseWarrantsSuspension : FactStatus

@[legal_model] def art55LawyerRecidivism :
    LegalModel (LawyerRecidivismFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 55 "1"
        "律师因违反本法规定，在受到警告处罚后一年内又发生应当给予警告处罚情形的，由设区的市级或者直辖市的区人民政府司法行政部门给予停止执业三个月以上一年以下的处罚；在受到停止执业处罚期满后二年内又发生应当给予停止执业处罚情形的，由省、自治区、直辖市人民政府司法行政部门吊销其律师执业证书。"
     methods := [.literal]
     conclusion := "分别输出：（1）警告后 1 公历年内再犯应受警告情形触发市/区级 3–12 个月停业；（2）停业期满后 2 公历年内再犯应受停业情形触发省级吊证。"
     scopeNote := "严格依原文“受到停止执业处罚期满后二年内”以期满日为起算点；停业执行期间（期满前）再犯之字面覆盖空白另作反例证明。"
     externalFacts := ["前次警告日、前次停业期满日、本次违法行为发生日及本次行为对应处罚档次。"] },
   fun f =>
     let escalateToSuspension : FactStatus :=
       match f.priorWarningDate with
       | none => .negated
       | some wDate =>
         if !wDate.valid || !f.newOffenseDate.valid then .undetermined
         else if f.newOffenseDate.lt wDate then .negated
         else
           match calendarPeriodEnd wDate (.years 1) with
           | .determined endDay => (.ofBool (f.newOffenseDate.le endDay) : FactStatus).and f.newOffenseWarrantsWarning
           | .unknown _ => .undetermined
     let escalateToRevocation : FactStatus :=
       match f.priorSuspensionExpirationDate with
       | none => .negated
       | some expDate =>
         if !expDate.valid || !f.newOffenseDate.valid then .undetermined
         else if f.newOffenseDate.lt expDate then .negated
         else
           match calendarPeriodEnd expDate (.years 2) with
           | .determined endDay => (.ofBool (f.newOffenseDate.le endDay) : FactStatus).and f.newOffenseWarrantsSuspension
           | .unknown _ => .undetermined
     (escalateToSuspension, escalateToRevocation)⟩

theorem art55_lawyer_recidivism_iff (wDate newDate : Ymd) (endDay : Ymd)
    (hvalid : wDate.valid = true ∧ newDate.valid = true ∧ newDate.lt wDate = false)
    (hend : calendarPeriodEnd wDate (.years 1) = .determined endDay) :
    (art55LawyerRecidivism.expected ⟨some wDate, none, newDate, .established, .negated⟩).1 = .established ↔
      newDate.le endDay = true := by
  simp only [art55LawyerRecidivism, hvalid.1, hvalid.2.1, hvalid.2.2, Bool.not_true,
    Bool.false_or, hend, FactStatus.and_established]
  cases h : newDate.le endDay <;> simp [FactStatus.ofBool]

/-- 第 55 条第 2 款律师事务所停业整顿期满后二年内再犯吊证核查。 -/
@[legal_model] def art55FirmRecidivism :
    LegalModel (Ymd → Ymd → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 55 "2"
        "律师事务所因违反本法规定，在受到停业整顿处罚期满后二年内又发生应当给予停业整顿处罚情形的，由省、自治区、直辖市人民政府司法行政部门吊销律师事务所执业证书。"
     methods := [.literal]
     conclusion := "律所在停业整顿期满后 2 公历年内再次发生应予停业整顿情形的，由省级司法行政部门吊销律所执业证书。"
     scopeNote := "日期无效时 fail-closed 返回未定；注意本款不含律所累次警告的升级规则。"
     externalFacts := ["前次停业整顿期满日、本次违法行为发生日及本次是否属应予停业整顿情形。"] },
   fun expDate newDate warrantsRectification =>
     if !expDate.valid || !newDate.valid then .undetermined
     else if newDate.lt expDate then .negated
     else
       match calendarPeriodEnd expDate (.years 2) with
       | .determined endDay => (.ofBool (newDate.le endDay) : FactStatus).and warrantsRectification
       | .unknown _ => .undetermined⟩

theorem art55_firm_recidivism_iff (expDate newDate endDay : Ymd) (w : FactStatus)
    (hvalid : expDate.valid = true ∧ newDate.valid = true ∧ newDate.lt expDate = false)
    (hend : calendarPeriodEnd expDate (.years 2) = .determined endDay) :
    art55FirmRecidivism.expected expDate newDate w = .established ↔
      newDate.le endDay = true ∧ w = .established := by
  simp only [art55FirmRecidivism, hvalid.1, hvalid.2.1, hvalid.2.2, Bool.not_true,
    Bool.false_or, hend]
  cases h : newDate.le endDay <;> simp [FactStatus.ofBool, FactStatus.and_eq_established_iff]

/-- 缺陷证明 L5（第 55 条第 1 款停业执行期内再犯字面盲区）：
律师于 2026-01-01 被处停业 1 年（期满日 2027-01-01），于 2026-06-15 停业执行期间再犯应予停业情形：
该日早于期满日 2027-01-01，故在“期满后二年内”字面规则下不触发吊证；而 2027-01-02 期满后次日再犯反而触发吊证。
该结论揭示了亟待法学复核与体系解释填补的解释空白。 -/
theorem art55_active_suspension_textual_gap :
    let duringSuspension : LawyerRecidivismFacts :=
      ⟨none, some ⟨2027, 1, 1⟩, ⟨2026, 6, 15⟩, .negated, .established⟩
    let dayAfterExpiration : LawyerRecidivismFacts :=
      ⟨none, some ⟨2027, 1, 1⟩, ⟨2027, 1, 2⟩, .negated, .established⟩
    (art55LawyerRecidivism.expected duringSuspension).2 = .negated ∧
    (art55LawyerRecidivism.expected dayAfterExpiration).2 = .established := by
  decide

/-! ## 第 56–60 条：县级监管、合伙与代理限制、律所赔偿追偿、无证罚款与渎职责任 -/

/-- 第 56 条县级司法行政部门日常监管与处罚建议权（对执业律师与律所无直接行政处罚权）。 -/
@[legal_model] def art56CountySupervision :
    LegalModel (JusticeAdminLevel → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := justiceAdminLevels.reading.source
     methods := [.literal]
     conclusion := "县级司法行政部门对执业律师和律所实施日常监督、责令改正和调查投诉，但认为应予行政处罚时仅得向上级提出处罚建议，不具直接处罚权。"
     scopeNote := "输出（是否履行本条县级建议职责，是否具有对执业律师直接行政处罚权）。"
     externalFacts := ["主体层级、是否发现应予行政处罚的违法行为。"] },
   fun level warrantsPenalty =>
     match level with
     | .county => (warrantsPenalty, .negated)
     | .municipalOrDistrict | .provincial => (.negated, warrantsPenalty)⟩

theorem art56_county_referral_only_iff (w : FactStatus) :
    art56CountySupervision.expected .county w = (w, .negated) := by
  rfl

/-- 第 57 条第 1 款六个月以上停止执业期满未逾三年不得担任合伙人；兼对照第 17 条第（三）项起算点分歧。 -/
@[legal_model, legal_non_action] inductive ThreeYearAnchorReading where
  | fromImpositionDate | fromExpirationDate
  deriving DecidableEq, Repr

@[legal_model] def threeYearAnchorReadings : LegalModel (List ThreeYearAnchorReading) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 57 "1"
        "受到六个月以上停止执业处罚的律师，处罚期满未逾三年的，不得担任合伙人。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 17 "1.3"
        "（三）设立人应当是具有一定的执业经历，且三年内未受过停止执业处罚的律师；",
        .relatedProvision, "第 57 条第 1 款明定“处罚期满未逾三年”，而第 17 条第（三）项仅写“三年内未受过停止执业处罚”，未明示自处罚决定日起算还是自期满日起算。"⟩]
     conclusion := "并列建模自处罚决定日起算与自处罚期满日起算两种三年窗口口径，以量化比较二者差异。"
     scopeNote := "不替立法或法学复核擅自确定第 17 条第（三）项唯一解释。" },
   [.fromImpositionDate, .fromExpirationDate]⟩

@[legal_model] def threeYearAnchorReadingsTerms :
    LegalModel.EnumerationMapping threeYearAnchorReadings :=
  { entries := [
      ("三年内未受过停止执业处罚", [.fromImpositionDate]),
      ("处罚期满未逾三年", [.fromExpirationDate])] }

/-- 第 57 条第 1 款六个月以上停止执业期满未逾三年禁任合伙人（显式接入处罚决定日 `impositionDate : Option Ymd`）：
- 停业月数 `< 6`：不触发本款（`.negated`）；
- 缺少处罚决定日（`none`）、日期非法或期满日早于决定日（`expirationDate < impositionDate`）：fail-closed 保留 `.undetermined`；
- 决定前（`evalDate < impositionDate`）：尚未受该次处罚，返回 `.negated`（杜绝将未来处罚回溯适用）；
- 执行中（`impositionDate ≤ evalDate < expirationDate`）：停业尚未期满，本模型按执行期亦不得担任合伙人口径返回 `.established`（执行期解释差异不改变决定前反例）；
- 期满后（`expirationDate ≤ evalDate`）：精确按 `expirationDate` 起算 3 公历年，未逾三年返回 `.established`，届满后返回 `.negated`。 -/
@[legal_model] def art57PartnerBar :
    LegalModel (Nat → Option Ymd → Ymd → Ymd → FactStatus) :=
  ⟨{ source := threeYearAnchorReadings.reading.source
     methods := [.literal]
     conclusion := "停止执业达到 6 个月以上（含 6 个月）时，须核验处罚决定日：缺证保留未定；评估日早于处罚决定日（尚未受罚）不触发禁任；停业执行中（决定日至期满日前）与期满后 3 公历年内（含届满日）禁止担任合伙人；逾三年解禁。"
     scopeNote := "执行中采用“停业尚未期满亦受限”口径（若另作严格字面仅核期满后之解释，不影响决定前必然不触发之反例）；缺失处罚决定日或日期时序倒置一律返回 undetermined。"
     externalFacts := ["停止执业月数、处罚决定日（缺证为 none）、处罚期满日与拟任合伙人评估日。"] },
   fun suspensionMonths impositionDate expirationDate evalDate =>
     if suspensionMonths < 6 then .negated
     else if !expirationDate.valid || !evalDate.valid then .undetermined
     else
       match impositionDate with
       | none => .undetermined
       | some impDate =>
         if !impDate.valid || expirationDate.lt impDate then .undetermined
         else if evalDate.lt impDate then .negated
         else if evalDate.lt expirationDate then .established
         else
           match calendarPeriodEnd expirationDate (.years 3) with
           | .determined endDay => .ofBool (evalDate.le endDay)
           | .unknown _ => .undetermined⟩

/-- 第 57 条第 1 款四阶段全称边界定理（缺证、决定前、执行中、期满后）：
1. 缺证（`impositionDate = none`）且 `6 ≤ m`、日期有效时，恒返回 `.undetermined`；
2. 决定前（`evalDate < impDate`）不论月数多少均返回 `.negated`（复验 2028-01-01 决定、2028-07-01 期满、2027-12-01 评估返回 `.negated`）；
3. 执行中（`impDate ≤ evalDate < expDate`）返回 `.established` 当且仅当 `6 ≤ m`（复验 2028-04-01 返回 `.established`）；
4. 期满后（`expDate ≤ evalDate`）返回 `.established` 当且仅当 `6 ≤ m ∧ evalDate ≤ endDay`（复验 2028-08-01 返回 `.established`、2031-07-02 返回 `.negated`）。 -/
theorem art57_partner_bar_iff (m : Nat) (impDate expDate evalDate endDay : Ymd)
    (hvalid : impDate.valid = true ∧ expDate.valid = true ∧ evalDate.valid = true)
    (horder : expDate.lt impDate = false)
    (hend : calendarPeriodEnd expDate (.years 3) = .determined endDay) :
    ((6 ≤ m → art57PartnerBar.expected m none expDate evalDate = .undetermined) ∧
     (evalDate.lt impDate = true → art57PartnerBar.expected m (some impDate) expDate evalDate = .negated) ∧
     (evalDate.lt impDate = false → evalDate.lt expDate = true →
       (art57PartnerBar.expected m (some impDate) expDate evalDate = .established ↔ 6 ≤ m)) ∧
     (evalDate.lt impDate = false → evalDate.lt expDate = false →
       (art57PartnerBar.expected m (some impDate) expDate evalDate = .established ↔
         6 ≤ m ∧ evalDate.le endDay = true))) ∧
    art57PartnerBar.expected 6 none ⟨2028, 7, 1⟩ ⟨2027, 12, 1⟩ = .undetermined ∧
    art57PartnerBar.expected 6 (some ⟨2028, 1, 1⟩) ⟨2028, 7, 1⟩ ⟨2027, 12, 1⟩ = .negated ∧
    art57PartnerBar.expected 6 (some ⟨2028, 1, 1⟩) ⟨2028, 7, 1⟩ ⟨2028, 4, 1⟩ = .established ∧
    art57PartnerBar.expected 6 (some ⟨2028, 1, 1⟩) ⟨2028, 7, 1⟩ ⟨2028, 8, 1⟩ = .established ∧
    art57PartnerBar.expected 6 (some ⟨2028, 1, 1⟩) ⟨2028, 7, 1⟩ ⟨2031, 7, 2⟩ = .negated := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by decide, by decide, by decide, by decide, by decide⟩
  · intro hge
    have hnot : ¬ (m < 6) := by omega
    simp [art57PartnerBar, hnot, hvalid.2.1, hvalid.2.2]
  · intro hpre
    by_cases hm : m < 6
    · simp [art57PartnerBar, hm]
    · simp [art57PartnerBar, hm, hvalid.1, hvalid.2.1, hvalid.2.2, horder, hpre]
  · intro hnotPre hdur
    by_cases hm : m < 6
    · have hlt : ¬ (6 ≤ m) := by omega
      simp [art57PartnerBar, hm, hlt]
    · have hge : 6 ≤ m := by omega
      simp [art57PartnerBar, hm, hge, hvalid.1, hvalid.2.1, hvalid.2.2, horder, hnotPre, hdur]
  · intro hnotPre hnotDur
    by_cases hm : m < 6
    · simp [art57PartnerBar, hm]; omega
    · simp only [art57PartnerBar, hm, ite_false, hvalid.1, hvalid.2.1, hvalid.2.2, horder,
        hnotPre, hnotDur, Bool.not_true, Bool.false_or, hend]
      have hge : 6 ≤ m := by omega
      cases hle : evalDate.le endDay <;> simp [FactStatus.ofBool, hge]

/-- 按第 17 条第（三）项与第 57 条第 1 款不同起算点计算三年窗口内是否受限。
若任一日期非法或期满日早于处罚决定日（`expirationDate.lt impositionDate`），返回 `.undetermined`；
若评估日早于处罚决定日（`evalDate.lt impositionDate`），尚未受到该次处罚，两种口径均返回 `.negated`；
仅在 `impositionDate ≤ evalDate < expirationDate`（停业执行中）时，按期满日起算口径（`.fromExpirationDate`）视为受限（`.established`）。 -/
@[legal_model] def founderThreeYearWindow :
    LegalModel (ThreeYearAnchorReading → Nat → Ymd → Ymd → Ymd → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 17 "1.3"
        "（三）设立人应当是具有一定的执业经历，且三年内未受过停止执业处罚的律师；"
     methods := [.literal, .systematic]
     supporting := [⟨threeYearAnchorReadings.reading.source, .relatedProvision,
       "对照第 57 条第 1 款以处罚期满日为起算点的明文口径。"⟩]
     conclusion := "任意月数（≥ 1）停止执业均触发第 17 条第（三）项三年回溯限制；两种起算口径在停业时长为正时产生窗口差。"
     scopeNote := "日期非法或期满日早于处罚决定日（expirationDate < impositionDate）时返回 undetermined；评估日早于处罚决定日（evalDate < impositionDate）时尚未受该次处罚，两种口径均返回 negated；仅在处罚决定日后且期满日前（impositionDate ≤ evalDate < expirationDate）将 fromExpirationDate 视为停业执行中受限（established）。"
     externalFacts := ["停业月数、处罚决定日、停业期满日及设立申请日。"] },
   fun reading suspensionMonths impositionDate expirationDate evalDate =>
     if suspensionMonths == 0 then .negated
     else if !impositionDate.valid || !expirationDate.valid || !evalDate.valid ||
         expirationDate.lt impositionDate then .undetermined
     else if evalDate.lt impositionDate then .negated
     else
       match reading with
       | .fromImpositionDate =>
         match calendarPeriodEnd impositionDate (.years 3) with
         | .determined endDay => .ofBool (evalDate.le endDay)
         | .unknown _ => .undetermined
       | .fromExpirationDate =>
         if evalDate.lt expirationDate then .established
         else
           match calendarPeriodEnd expirationDate (.years 3) with
           | .determined endDay => .ofBool (evalDate.le endDay)
           | .unknown _ => .undetermined⟩

/-- 缺陷证明 L4（第 52/53/57/17(3) 条三重边界交互）：
（1）恰为 6 个月停业同时满足第 52 条上限与第 53 条下限，且触发第 57 条第 1 款三年禁任合伙人；
（2）5 个月停业阻断第 17 条第（三）项设立人资格，却不触发第 57 条第 1 款合伙人禁令；
（3）对 2026-01-01 处停业 12 个月（2027-01-01 期满）的律师，在 2029-06-01 按处罚日起算 3 年已解禁，按期满日起算 3 年仍在禁期内。 -/
theorem art52_art53_art57_six_month_boundary_and_start_point_divergence :
    let p6Art52 : LawyerPenaltyProposal := ⟨.municipalOrDistrict, true, true, 0, 6, false, 0, 0⟩
    let p6Art53 : LawyerPenaltyProposal := ⟨.municipalOrDistrict, false, false, 0, 6, false, 0, 0⟩
    art52PenaltyValid.expected p6Art52 = true ∧
    art53PenaltyValid.expected p6Art53 = true ∧
    art57PartnerBar.expected 6 (some ⟨2026, 7, 1⟩) ⟨2027, 1, 1⟩ ⟨2029, 6, 1⟩ = .established ∧
    art57PartnerBar.expected 5 (some ⟨2026, 8, 1⟩) ⟨2027, 1, 1⟩ ⟨2027, 6, 1⟩ = .negated ∧
    founderThreeYearWindow.expected .fromImpositionDate 5 ⟨2026, 8, 1⟩ ⟨2027, 1, 1⟩ ⟨2027, 6, 1⟩ = .established ∧
    founderThreeYearWindow.expected .fromImpositionDate 12 ⟨2026, 1, 1⟩ ⟨2027, 1, 1⟩ ⟨2029, 6, 1⟩ = .negated ∧
    founderThreeYearWindow.expected .fromExpirationDate 12 ⟨2026, 1, 1⟩ ⟨2027, 1, 1⟩ ⟨2029, 6, 1⟩ = .established := by
  decide

/-- 核验 `founderThreeYearWindow` 的前置时序防护：
（1）对任意起算口径与任意停业月数，只要日期有效且 `impositionDate ≤ expirationDate`、评估日早于处罚决定日（`evalDate < impositionDate`），均返回 `.negated`（不因未来处罚回溯禁入）；
（2）具体反例点 `2020-01-01 < 2026-01-01` 在两种起算口径下均返回 `.negated`；
（3）仅在停业执行中（`2026-01-01 ≤ 2026-04-01 < 2026-07-01`）按 `.fromExpirationDate` 返回 `.established`；
（4）期满日早于处罚决定日（时序倒置）返回 `.undetermined`。 -/
theorem founderThreeYearWindow_chronology_guard (reading : ThreeYearAnchorReading)
    (m : Nat) (imp exp eval : Ymd)
    (hvalid : imp.valid = true ∧ exp.valid = true ∧ eval.valid = true)
    (horder : exp.lt imp = false)
    (hpre : eval.lt imp = true) :
    founderThreeYearWindow.expected reading m imp exp eval = .negated ∧
    founderThreeYearWindow.expected .fromImpositionDate 6 ⟨2026, 1, 1⟩ ⟨2026, 7, 1⟩ ⟨2020, 1, 1⟩ = .negated ∧
    founderThreeYearWindow.expected .fromExpirationDate 6 ⟨2026, 1, 1⟩ ⟨2026, 7, 1⟩ ⟨2020, 1, 1⟩ = .negated ∧
    founderThreeYearWindow.expected .fromExpirationDate 6 ⟨2026, 1, 1⟩ ⟨2026, 7, 1⟩ ⟨2026, 4, 1⟩ = .established ∧
    founderThreeYearWindow.expected .fromExpirationDate 6 ⟨2026, 7, 1⟩ ⟨2026, 1, 1⟩ ⟨2026, 4, 1⟩ = .undetermined := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  by_cases hm : m = 0
  · simp [founderThreeYearWindow, hm]
  · simp [founderThreeYearWindow, hm, hvalid.1, hvalid.2.1, hvalid.2.2, horder, hpre]

/-- 第 57 条第 2 款被吊销律师执业证书者禁任辩护人、诉讼代理人及监护人/近亲属例外。 -/
@[legal_model] structure RevokedLitigationBarFacts where
  certificateRevoked : FactStatus
  certificateAnnulledUnderArt12 : FactStatus
  isGuardianOfParty : FactStatus
  isCloseRelativeOfParty : FactStatus
  inCriminalCivilOrAdminLitigation : FactStatus

@[legal_model] def art57RevokedLitigationBar :
    LegalModel (RevokedLitigationBarFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 57 "2"
        "被吊销律师执业证书的，不得担任辩护人、诉讼代理人，但系刑事诉讼、民事诉讼、行政诉讼当事人的监护人、近亲属的除外。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 12 "1"
        "有下列情形之一的，由省、自治区、直辖市人民政府司法行政部门撤销准予执业的决定，并注销被准予执业人员的律师执业证书：",
        .relatedProvision, "对照第 12 条“撤销准予执业决定并注销证书”与本款“被吊销”的用语差异。"⟩]
     conclusion := "被吊销执业证书者原则上不得担任辩护人或诉讼代理人；但在刑、民、行诉讼中系当事人监护人或近亲属的除外。本款字面仅以“被吊销”为前提，未明文涵摄第 12 条“撤销并注销”。"
     scopeNote := "仅核第 57 条第 2 款字面禁令；被撤销证书者仍受第 16 条无证禁止规则约束。"
     externalFacts := ["吊销事实、是否系三大诉讼当事人的监护人或近亲属。"] },
   fun f =>
     let exempted := f.inCriminalCivilOrAdminLitigation.and
       (f.isGuardianOfParty.or f.isCloseRelativeOfParty)
     f.certificateRevoked.and exempted.not⟩

theorem art57_revoked_bar_iff (f : RevokedLitigationBarFacts) :
    art57RevokedLitigationBar.expected f = .established ↔
      f.certificateRevoked = .established ∧
      (f.inCriminalCivilOrAdminLitigation = .negated ∨
       (f.isGuardianOfParty = .negated ∧ f.isCloseRelativeOfParty = .negated)) := by
  simp only [art57RevokedLitigationBar, FactStatus.and_eq_established_iff, fs_not_eq_established]
  have h1 (a b : FactStatus) : a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    cases a <;> cases b <;> decide
  have h2 (a b : FactStatus) : a.or b = .negated ↔ a = .negated ∧ b = .negated := by
    cases a <;> cases b <;> decide
  simp only [h1, h2]

/-- 第 58 条律师违法执业或过错造成损失的律所赔偿责任及故意/重大过失追偿规则。 -/
@[legal_model] structure FirmCivilLiabilityFacts where
  unlawfulPractice : FactStatus
  lawyerFault : FactStatus
  causedClientLoss : FactStatus
  firmCompensated : FactStatus
  lawyerIntentional : FactStatus
  lawyerGrossNegligence : FactStatus

@[legal_model] def art58FirmLiabilityAndRecourse :
    LegalModel (FirmCivilLiabilityFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 58 "1"
        "律师违法执业或者因过错给当事人造成损失的，由其所在的律师事务所承担赔偿责任。律师事务所赔偿后，可以向有故意或者重大过失行为的律师追偿。"
     methods := [.literal]
     conclusion := "（1）律师违法执业或有过错并致当事人损失时，由所在律所对外承担赔偿责任；（2）律所赔偿后，仅可向具有故意或重大过失的律师追偿，一般过失受追偿豁免保护。"
     scopeNote := "与《公证法》第 43 条追偿要件（故意或重大过失）结构对称。"
     externalFacts := ["违法执业或过错事实、损害及因果关系、律所已实际赔偿、律师主观过错程度。"] },
   fun f =>
     let firmLiable := (f.unlawfulPractice.or f.lawyerFault).and f.causedClientLoss
     let canRecourse := firmLiable.and (f.firmCompensated.and
       (f.lawyerIntentional.or f.lawyerGrossNegligence))
     (firmLiable, canRecourse)⟩

theorem art58_civil_liability_and_ordinary_negligence_shield :
    let ordinaryFault : FirmCivilLiabilityFacts :=
      ⟨.negated, .established, .established, .established, .negated, .negated⟩
    let grossFault : FirmCivilLiabilityFacts :=
      ⟨.negated, .established, .established, .established, .negated, .established⟩
    art58FirmLiabilityAndRecourse.expected ordinaryFault = (.established, .negated) ∧
    art58FirmLiabilityAndRecourse.expected grossFault = (.established, .established) ∧
    (∀ f : FirmCivilLiabilityFacts,
      ((art58FirmLiabilityAndRecourse.expected f).1 = .established ↔
        (f.unlawfulPractice = .established ∨ f.lawyerFault = .established) ∧
        f.causedClientLoss = .established) ∧
      ((art58FirmLiabilityAndRecourse.expected f).2 = .established ↔
        (f.unlawfulPractice = .established ∨ f.lawyerFault = .established) ∧
        f.causedClientLoss = .established ∧
        f.firmCompensated = .established ∧
        (f.lawyerIntentional = .established ∨ f.lawyerGrossNegligence = .established))) := by
  refine ⟨by decide, by decide, ?_⟩
  intro f
  simp [art58FirmLiabilityAndRecourse, FactStatus.and_eq_established_iff, fs_or_eq_established,
    and_assoc]

/-- 第 59 条“所在地的县级以上地方人民政府司法行政部门”处罚权限层级（含非县级以上对照层级）。 -/
@[legal_model, legal_non_action] inductive Art59OrganTier where
  | belowCounty | county | municipalOrDistrict | provincial
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非县级以上地方人民政府司法行政部门的对照层级，用于检验第 59 条县级以上权限门槛"] Art59OrganTier.belowCounty

@[legal_model] def art59CompetentOrgans : LegalModel (List Art59OrganTier) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 59 "1"
        "没有取得律师执业证书的人员以律师名义从事法律服务业务的，由所在地的县级以上地方人民政府司法行政部门责令停止非法执业，没收违法所得，处违法所得一倍以上五倍以下的罚款。"
     methods := [.literal, .systematic]
     supporting := [⟨justiceAdminLevels.reading.source, .relatedProvision,
       "对照第 56 条：县级司法行政部门对执业律师和律所仅具建议权、无直接处罚权，但在第 59 条下属“县级以上地方人民政府司法行政部门”，享有直接处罚权。"⟩]
     conclusion := "第 59 条的直接处罚主体为所在地的县级以上地方人民政府司法行政部门，涵盖县级、设区的市级/直辖市区级与省级，排除县级以下层级。"
     scopeNote := "独立刻画第 59 条行政处罚层级权限，与第 56 条形成直接权限对照。" },
   [.county, .municipalOrDistrict, .provincial]⟩

@[legal_model] def art59CompetentOrgansTerms :
    LegalModel.EnumerationMapping art59CompetentOrgans :=
  { entries := [
      ("县级以上地方人民政府司法行政部门", [.county, .municipalOrDistrict, .provincial])] }

@[legal_model] def art59OrganCompetence : LegalModel (Art59OrganTier → FactStatus) :=
  ⟨art59CompetentOrgans.reading,
   fun tier =>
     match tier with
     | .belowCounty => .negated
     | .county | .municipalOrDistrict | .provincial => .established⟩

/-- 第 59 条无证人员以律师名义从事法律服务业务的行为构成与违法所得 1–5 倍罚款核验输入。 -/
@[legal_model] structure Art59UnlicensedSanctionFacts where
  hasLawyerCertificate : FactStatus
  usesLawyerTitleForLegalService : FactStatus
  illegalGainFen : Nat
  fineFen : Nat

@[legal_model] def art59UnlicensedPenalty :
    LegalModel (Art59UnlicensedSanctionFacts → FactStatus × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 59 "1"
        "没有取得律师执业证书的人员以律师名义从事法律服务业务的，由所在地的县级以上地方人民政府司法行政部门责令停止非法执业，没收违法所得，处违法所得一倍以上五倍以下的罚款。"
     methods := [.literal]
     conclusion := "对无证以律师名义从事法律服务者责令停止、没收违法所得，并处违法所得 1–5 倍罚款；原文未设无违法所得时的定额罚款兜底。机关权限另由 `art59OrganCompetence` 独立判定。"
     scopeNote := "输出（是否触发本条处罚构成要件，所拟罚款是否落在法定 1–5 倍闭区间内）；处罚机关层级权限由 `art59OrganCompetence` 单独核验。"
     externalFacts := ["是否持律师证、是否以律师名义从事法律服务、违法所得数额（分）与罚款数额（分）。"] },
   fun f =>
     let triggered := f.hasLawyerCertificate.not.and f.usesLawyerTitleForLegalService
     let fineInRange := f.illegalGainFen ≤ f.fineFen && f.fineFen ≤ 5 * f.illegalGainFen
     (triggered, fineInRange)⟩

/-- 第 59 条行为构成与罚款区间相互独立全称充要定理：
分别对 `.1`（是否构成无证以律师名义从事法律服务，不受拟罚款金额是否越界影响）与 `.2`（拟罚款是否落在法定 1–5 倍闭区间）
给出独立充要刻画，并保留合取等价；同步核验所得 100 分、拟罚 501 分/99 分时行为仍构成（`.established`）但罚款越界（`false`）。 -/
theorem art59_unlicensed_penalty_iff (f : Art59UnlicensedSanctionFacts) :
    ((art59UnlicensedPenalty.expected f).1 = .established ↔
      f.hasLawyerCertificate = .negated ∧ f.usesLawyerTitleForLegalService = .established) ∧
    ((art59UnlicensedPenalty.expected f).1 = .negated ↔
      f.hasLawyerCertificate = .established ∨ f.usesLawyerTitleForLegalService = .negated) ∧
    ((art59UnlicensedPenalty.expected f).2 = true ↔
      f.illegalGainFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.illegalGainFen) ∧
    ((art59UnlicensedPenalty.expected f).1 = .established ∧
     (art59UnlicensedPenalty.expected f).2 = true ↔
      f.hasLawyerCertificate = .negated ∧
      f.usesLawyerTitleForLegalService = .established ∧
      f.illegalGainFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.illegalGainFen) ∧
    art59UnlicensedPenalty.expected ⟨.negated, .established, 100, 501⟩ = (.established, false) ∧
    art59UnlicensedPenalty.expected ⟨.negated, .established, 100, 500⟩ = (.established, true) ∧
    art59UnlicensedPenalty.expected ⟨.negated, .established, 100, 99⟩ = (.established, false) ∧
    art59UnlicensedPenalty.expected ⟨.undetermined, .established, 100, 200⟩ = (.undetermined, true) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simp only [art59UnlicensedPenalty, FactStatus.and_eq_established_iff, fs_not_eq_established]
  · simp only [art59UnlicensedPenalty]
    cases f.hasLawyerCertificate <;> cases f.usesLawyerTitleForLegalService <;> decide
  · simp only [art59UnlicensedPenalty, Bool.and_eq_true, decide_eq_true_eq]
  · simp only [art59UnlicensedPenalty, FactStatus.and_eq_established_iff, fs_not_eq_established,
      Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- 缺陷证明 L2（对应审计线索 `6fd77daaf6cb`）：第 59 条仅以违法所得 1–5 倍计罚而无定额兜底，
零违法所得时任何合法罚款均被迫归零（`fineFen = 0`），1 元（100 分）所得时罚款上限仅 5 元（500 分）。 -/
theorem art59_zero_gain_forces_zero_fine (fineFen : Nat) :
    ((art59UnlicensedPenalty.expected ⟨.negated, .established, 0, fineFen⟩).2 = true ↔
      fineFen = 0) ∧
    ((art59UnlicensedPenalty.expected ⟨.negated, .established, 100, fineFen⟩).2 = true →
      fineFen ≤ 500) := by
  constructor
  · simp [art59UnlicensedPenalty]
  · intro h
    simp [art59UnlicensedPenalty] at h
    exact h.2

/-- 缺陷证明 L3（第 16 条与第 59 条无证代理覆盖断层）：
无证人员未冒用“律师”名义，在无法定例外情形下从事诉讼代理或辩护，明确违反第 16 条后段禁令，
却不满足第 59 条“以律师名义从事法律服务业务”的处罚要件。 -/
theorem art16_vs_art59_unlicensed_litigation_without_title_gap :
    let conduct : UnlicensedConduct := ⟨.negated, .negated, .established, .negated⟩
    let sanctionInput : Art59UnlicensedSanctionFacts := ⟨.negated, .negated, 100_000, 100_000⟩
    (unlicensedProhibition.expected conduct).2 = .established ∧
    (art59UnlicensedPenalty.expected sanctionInput).1 = .negated := by
  decide

/-- 缺陷证明 L6（县级权限不对称与第 57 条第 2 款吊销/撤销用语不对称）：
（1）直接指向两项权限判断模型：`art56CountySupervision` 对县级执业律师监管仅给建议权、无直接处罚权（`.negated`），
而 `art59OrganCompetence` 对县级及以上（含县级、市/区级、省级）均赋直接处罚权（`.established`）、仅排除县级以下（`.negated`），并附第 59 条构成与金额算例；
（2）依第 12 条被撤销并注销证书而非被“吊销”者，不落入第 57 条第 2 款字面禁令。 -/
theorem art56_art59_county_competence_and_art57_revocation_asymmetry :
    (art56CountySupervision.expected .county .established) = (.established, .negated) ∧
    art59OrganCompetence.expected .county = .established ∧
    art59OrganCompetence.expected .belowCounty = .negated ∧
    (∀ t : Art59OrganTier, art59OrganCompetence.expected t = .established ↔ t ≠ .belowCounty) ∧
    (art59UnlicensedPenalty.expected ⟨.negated, .established, 100_000, 200_000⟩) =
      (.established, true) ∧
    art57RevokedLitigationBar.expected ⟨.negated, .established, .negated, .negated, .established⟩ =
      .negated := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro t; cases t <;> decide

/-- 第 60 条司法行政部门工作人员滥用职权、玩忽职守的刑事与处分双轨追责。 -/
@[legal_model] def art60JusticeStaffLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 60 "1"
        "司法行政部门工作人员违反本法规定，滥用职权、玩忽职守，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予处分。"
     methods := [.literal]
     conclusion := "司法行政工作人员违反本法滥用职权或玩忽职守，构成犯罪的追究刑事责任，尚不构成犯罪的依法给予处分，两轨以犯罪构成为互斥分界。"
     scopeNote := "仅核责任分流条件，具体罪名与处分种类依刑法及公职人员政务处分法确定。"
     externalFacts := ["司法行政工作人员身份、滥用职权或玩忽职守事实、是否构成犯罪。"] },
   fun isStaff abuseOrNeglect violatesLaw constitutesCrime =>
     let base := FactStatus.all [isStaff, abuseOrNeglect, violatesLaw]
     (base.and constitutesCrime, base.and constitutesCrime.not)⟩

theorem art60_justice_staff_liability_iff (s a v c : FactStatus) :
    ((art60JusticeStaffLiability.expected s a v c).1 = .established ↔
      s = .established ∧ a = .established ∧ v = .established ∧ c = .established) ∧
    ((art60JusticeStaffLiability.expected s a v c).2 = .established ↔
      s = .established ∧ a = .established ∧ v = .established ∧ c = .negated) := by
  simp [art60JusticeStaffLiability, FactStatus.all, FactStatus.and_eq_established_iff,
    fs_not_eq_established, and_assoc]

/-! ## 匿名回归检验 -/

example : art51PenaltyValid.expected ⟨.municipalOrDistrict, true, true, 500_000, 3, false, 10_000, 10_000⟩ =
    true := by decide
example : art51PenaltyValid.expected ⟨.municipalOrDistrict, true, true, 500_001, 3, false, 0, 0⟩ =
    false := by decide
example : art53PenaltyValid.expected ⟨.provincial, true, false, 0, 0, true, 0, 0⟩ = true := by decide
example : art53PenaltyValid.expected ⟨.municipalOrDistrict, true, false, 0, 0, true, 0, 0⟩ = false := by decide
example : art57RevokedLitigationBar.expected ⟨.established, .negated, .established, .negated, .established⟩ =
    .negated := by decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art51_conflict_sanction_tristate_iff (reading : ConflictPunishmentReading)
    (f : ConflictOfInterestFacts) :
    (art51ConflictSanction.expected reading f = .established ↔
      f.isLawyer = .established ∧
      (f.representsBothSidesInSameCase = .established ∨
        match reading with
        | .literalConjunctive =>
          f.conflictWithSelf = .established ∧ f.conflictWithCloseRelative = .established
        | .systematicDisjunctive =>
          f.conflictWithSelf = .established ∨ f.conflictWithCloseRelative = .established)) ∧
    (art51ConflictSanction.expected reading f = .negated ↔
      f.isLawyer = .established ∧
      f.representsBothSidesInSameCase = .negated ∧
      match reading with
      | .literalConjunctive =>
        f.conflictWithSelf = .negated ∨ f.conflictWithCloseRelative = .negated
      | .systematicDisjunctive =>
        f.conflictWithSelf = .negated ∧ f.conflictWithCloseRelative = .negated) ∧
    (f.isLawyer ≠ .established → art51ConflictSanction.expected reading f = .undetermined) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hl : f.isLawyer <;> cases reading <;>
      simp [art51ConflictSanction, hl, FactStatus.or_eq_established_iff,
        FactStatus.and_eq_established_iff]
  · cases hl : f.isLawyer <;> cases reading <;>
      simp [art51ConflictSanction, hl, FactStatus.or_eq_negated_iff,
        FactStatus.and_eq_negated_iff]
  · intro hne
    cases hl : f.isLawyer
    · exact absurd hl hne
    · simp [art51ConflictSanction, hl]
    · simp [art51ConflictSanction, hl]

theorem art53_intentional_crime_revocation_negated_iff (l c i : FactStatus) (o : JusticeAdminLevel) :
    art53IntentionalCrimeRevocation.expected l c i o = .negated ↔
      l = .negated ∨ c = .negated ∨ i = .negated ∨ o ≠ .provincial := by
  cases o <;>
    simp [art53IntentionalCrimeRevocation, FactStatus.all,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

theorem art53_intentional_crime_revocation_tristate_iff (l c i : FactStatus) (o : JusticeAdminLevel) :
    (art53IntentionalCrimeRevocation.expected l c i o = .established ↔
      l = .established ∧ c = .established ∧ i = .established ∧ o = .provincial) ∧
    (art53IntentionalCrimeRevocation.expected l c i o = .negated ↔
      l = .negated ∨ c = .negated ∨ i = .negated ∨ o ≠ .provincial) ∧
    (art53IntentionalCrimeRevocation.expected .established .established i .provincial = i) := by
  refine ⟨art53_intentional_crime_revocation_iff l c i o,
    art53_intentional_crime_revocation_negated_iff l c i o, ?_⟩
  cases i <;> decide

theorem art55_lawyer_recidivism_para1_tristate_iff (wDate newDate endDay : Ymd)
    (expOpt : Option Ymd) (wWarn wSusp : FactStatus)
    (hvalid : wDate.valid = true ∧ newDate.valid = true ∧ newDate.lt wDate = false)
    (hend : calendarPeriodEnd wDate (.years 1) = .determined endDay) :
    ((art55LawyerRecidivism.expected ⟨some wDate, expOpt, newDate, wWarn, wSusp⟩).1 = .established ↔
      newDate.le endDay = true ∧ wWarn = .established) ∧
    ((art55LawyerRecidivism.expected ⟨some wDate, expOpt, newDate, wWarn, wSusp⟩).1 = .negated ↔
      newDate.le endDay = false ∨ wWarn = .negated) := by
  rcases hvalid with ⟨hw, hn, hlt⟩
  constructor
  · simp [art55LawyerRecidivism, hw, hn, hlt, hend, FactStatus.and_eq_established_iff,
      FactStatus.ofBool_eq_established_iff]
  · simp [art55LawyerRecidivism, hw, hn, hlt, hend, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool_eq_negated_iff]

theorem art55_lawyer_recidivism_para2_tristate_iff (wOpt : Option Ymd)
    (expDate newDate endDay : Ymd) (wWarn wSusp : FactStatus)
    (hvalid : expDate.valid = true ∧ newDate.valid = true ∧ newDate.lt expDate = false)
    (hend : calendarPeriodEnd expDate (.years 2) = .determined endDay) :
    ((art55LawyerRecidivism.expected ⟨wOpt, some expDate, newDate, wWarn, wSusp⟩).2 = .established ↔
      newDate.le endDay = true ∧ wSusp = .established) ∧
    ((art55LawyerRecidivism.expected ⟨wOpt, some expDate, newDate, wWarn, wSusp⟩).2 = .negated ↔
      newDate.le endDay = false ∨ wSusp = .negated) := by
  rcases hvalid with ⟨he, hn, hlt⟩
  constructor
  · simp [art55LawyerRecidivism, he, hn, hlt, hend, FactStatus.and_eq_established_iff,
      FactStatus.ofBool_eq_established_iff]
  · simp [art55LawyerRecidivism, he, hn, hlt, hend, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool_eq_negated_iff]

theorem art55_firm_recidivism_negated_iff (expDate newDate endDay : Ymd) (w : FactStatus)
    (hvalid : expDate.valid = true ∧ newDate.valid = true ∧ newDate.lt expDate = false)
    (hend : calendarPeriodEnd expDate (.years 2) = .determined endDay) :
    art55FirmRecidivism.expected expDate newDate w = .negated ↔
      newDate.le endDay = false ∨ w = .negated := by
  rcases hvalid with ⟨he, hn, hlt⟩
  simp [art55FirmRecidivism, he, hn, hlt, hend, FactStatus.and_eq_negated_iff,
    FactStatus.ofBool_eq_negated_iff]

theorem art56_county_supervision_tristate_eq (level : JusticeAdminLevel) (w : FactStatus) :
    art56CountySupervision.expected level w =
      match level with
      | .county => (w, .negated)
      | .municipalOrDistrict | .provincial => (.negated, w) := by
  cases level <;> rfl

theorem art57_partner_bar_negated_iff (m : Nat) (impDate expDate evalDate endDay : Ymd)
    (hvalid : impDate.valid = true ∧ expDate.valid = true ∧ evalDate.valid = true)
    (horder : expDate.lt impDate = false)
    (hend : calendarPeriodEnd expDate (.years 3) = .determined endDay) :
    (m < 6 → art57PartnerBar.expected m none expDate evalDate = .negated) ∧
    (evalDate.lt impDate = false → evalDate.lt expDate = true →
      (art57PartnerBar.expected m (some impDate) expDate evalDate = .negated ↔ m < 6)) ∧
    (evalDate.lt impDate = false → evalDate.lt expDate = false →
      (art57PartnerBar.expected m (some impDate) expDate evalDate = .negated ↔
        m < 6 ∨ evalDate.le endDay = false)) := by
  rcases hvalid with ⟨hi, he, hv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    simp [art57PartnerBar, hm]
  · intro hge hlt
    by_cases hm : m < 6
    · simp [art57PartnerBar, hm]
    · simp [art57PartnerBar, hm, hi, he, hv, horder, hge, hlt]
  · intro hge hge2
    by_cases hm : m < 6
    · simp [art57PartnerBar, hm]
    · simp [art57PartnerBar, hm, hi, he, hv, horder, hge, hge2, hend,
        FactStatus.ofBool_eq_negated_iff]

theorem founderThreeYearWindow_tristate_iff (reading : ThreeYearAnchorReading) (m : Nat)
    (impDate expDate evalDate endDay : Ymd)
    (hvalid : impDate.valid = true ∧ expDate.valid = true ∧ evalDate.valid = true)
    (horder : expDate.lt impDate = false)
    (hge : evalDate.lt impDate = false)
    (hend : calendarPeriodEnd
      (match reading with | .fromImpositionDate => impDate | .fromExpirationDate => expDate)
      (.years 3) = .determined endDay) :
    (founderThreeYearWindow.expected reading m impDate expDate evalDate = .established ↔
      m ≠ 0 ∧
      match reading with
      | .fromImpositionDate => evalDate.le endDay = true
      | .fromExpirationDate => evalDate.lt expDate = true ∨ evalDate.le endDay = true) ∧
    (founderThreeYearWindow.expected reading m impDate expDate evalDate = .negated ↔
      m = 0 ∨
      match reading with
      | .fromImpositionDate => evalDate.le endDay = false
      | .fromExpirationDate => evalDate.lt expDate = false ∧ evalDate.le endDay = false) := by
  rcases hvalid with ⟨hi, he, hv⟩
  cases reading
  · by_cases hm : m = 0
    · simp [founderThreeYearWindow, hm]
    · simp [founderThreeYearWindow, hm, hi, he, hv, horder, hge, hend,
        FactStatus.ofBool_eq_established_iff, FactStatus.ofBool_eq_negated_iff]
  · by_cases hm : m = 0
    · simp [founderThreeYearWindow, hm]
    · cases hlt : evalDate.lt expDate
      · simp [founderThreeYearWindow, hm, hi, he, hv, horder, hge, hlt, hend,
          FactStatus.ofBool_eq_established_iff, FactStatus.ofBool_eq_negated_iff]
      · simp [founderThreeYearWindow, hm, hi, he, hv, horder, hge, hlt]

theorem art57_revoked_bar_negated_iff (f : RevokedLitigationBarFacts) :
    art57RevokedLitigationBar.expected f = .negated ↔
      f.certificateRevoked = .negated ∨
      (f.inCriminalCivilOrAdminLitigation = .established ∧
        (f.isGuardianOfParty = .established ∨ f.isCloseRelativeOfParty = .established)) := by
  simp [art57RevokedLitigationBar, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art58_firm_liability_and_recourse_negated_iff (f : FirmCivilLiabilityFacts) :
    ((art58FirmLiabilityAndRecourse.expected f).1 = .negated ↔
      (f.unlawfulPractice = .negated ∧ f.lawyerFault = .negated) ∨
      f.causedClientLoss = .negated) ∧
    ((art58FirmLiabilityAndRecourse.expected f).2 = .negated ↔
      (f.unlawfulPractice = .negated ∧ f.lawyerFault = .negated) ∨
      f.causedClientLoss = .negated ∨
      f.firmCompensated = .negated ∨
      (f.lawyerIntentional = .negated ∧ f.lawyerGrossNegligence = .negated)) := by
  simp [art58FirmLiabilityAndRecourse, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    or_assoc]

theorem art59_organ_competence_negated_iff (t : Art59OrganTier) :
    art59OrganCompetence.expected t = .negated ↔ t = .belowCounty := by
  cases t <;> decide

theorem art60_justice_staff_liability_negated_iff (s a v c : FactStatus) :
    ((art60JusticeStaffLiability.expected s a v c).1 = .negated ↔
      s = .negated ∨ a = .negated ∨ v = .negated ∨ c = .negated) ∧
    ((art60JusticeStaffLiability.expected s a v c).2 = .negated ↔
      s = .negated ∨ a = .negated ∨ v = .negated ∨ c = .established) := by
  simp [art60JusticeStaffLiability, FactStatus.all,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, or_assoc]

end CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerLiabilityAndDefects
