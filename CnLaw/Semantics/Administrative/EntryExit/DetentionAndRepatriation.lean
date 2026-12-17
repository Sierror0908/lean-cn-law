import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国出境入境管理法》第六章第58–64条：盘问、拘留审查、限制活动范围、遣送出境与羁押

2012年6月30日通过，2013年7月1日施行，现行有效（全国法律骨架 `cn_04_058`）。
公开官方来源：国家法律法规数据库 <https://flk.npc.gov.cn/>（核对日期 2026-12-15）。
本模块只引用任务提供的现行文本第58、59、60、61、62、63、64条，逐条做正面可执行建模；
《人民警察法》上的盘问程序、《治安管理处罚法》上的传唤程序、行政复议具体程序、
签证与口岸检查等不纳入。事实三值分别为已证实、已否定、未核定。
第63条部分只描述该条明文写出的场所义务，并对明文未写出羁押期限或复查周期作显式记录；
该记录不等于其他法律、行政法规没有规定，也不作为缺陷入库，最终定性待法学复核。
-/

namespace CnLaw.Semantics.EntryExit
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取辅助，不含新的法律判断"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑布尔映射辅助，不含新的法律判断"]
private theorem ofBool_established (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三值逻辑否定析取辅助，不含新的法律判断"]
private theorem not_or_established (a b : FactStatus) :
    a.not.or b = .established ↔ a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第58条：措施实施主体 -/

@[legal_source] def art58 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 58, "1"⟩
  quotation := "本章规定的当场盘问、继续盘问、拘留审查、限制活动范围、遣送出境措施，由县级以上地方人民政府公安机关或者出入境边防检查机关实施。"

/-- 实施主体为县级以上地方人民政府公安机关，或者出入境边防检查机关；两类主体择一。 -/
@[legal_model] def authorizedImplementer (countyPolice borderInspection : FactStatus) : FactStatus :=
  countyPolice.or borderInspection

@[legal_model] def art58Model : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art58
     methods := [.literal]
     conclusion := "第58条所列五类措施的共同实施主体为县级以上地方人民政府公安机关或者出入境边防检查机关，二者择一。"
     scopeNote := "只判主体类别是否落入本条两类之一，不判断具体机关管辖权、级别或个案授权。"
     externalFacts := ["实施主体的组织身份及其是否属于县级以上地方人民政府公安机关或者出入境边防检查机关。"] },
   authorizedImplementer⟩

/-- 任一适格主体类别成立即可；两类均未核定则保留未定。 -/
theorem implementationAuthority_iff (p b : FactStatus) :
    art58Model.expected p b = .established ↔ p = .established ∨ b = .established := by
  simpa [art58Model, authorizedImplementer] using or_established p b

/-! ## 第59条：当场盘问与继续盘问 -/

@[legal_source] def art59p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 59, "1"⟩
  quotation := "对涉嫌违反出境入境管理的人员，可以当场盘问；经当场盘问，有下列情形之一的，可以依法继续盘问： （一）有非法出境入境嫌疑的； （二）有协助他人非法出境入境嫌疑的； （三）外国人有非法居留、非法就业嫌疑的； （四）有危害国家安全和利益，破坏社会公共秩序或者从事其他违法犯罪活动嫌疑的。"

/-- 第59条第1款四项继续盘问情形；四项可并存，任一成立即满足情形要件。 -/
@[legal_model] def inquiryGrounds (illegalExitEntry assistingIllegalExitEntry illegalStayOrEmployment nationalSecurityOrCrime : FactStatus) : FactStatus :=
  illegalExitEntry.or (assistingIllegalExitEntry.or (illegalStayOrEmployment.or nationalSecurityOrCrime))

@[legal_model] def art59GroundsModel : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art59p1
     methods := [.literal]
     conclusion := "第59条第1款四项继续盘问情形为选择关系，任一项成立即满足情形要件。"
     scopeNote := "只列四项情形，不判断各嫌疑的事实成立与否，也不代替当场盘问已经发生这一前提。"
     externalFacts := ["非法出境入境、协助非法出境入境、外国人非法居留或就业、危害国家安全和利益等四项嫌疑。"] },
   inquiryGrounds⟩

@[legal_model] structure QuestioningRoute where
  onSitePermitted : FactStatus
  continuedPermitted : FactStatus

/-- 当场盘问以涉嫌违反出境入境管理为前提；继续盘问还须已经当场盘问且存在四项情形之一。 -/
@[legal_model] def questioningRoute (suspected onSiteQuestioned
    illegalExitEntry assistingIllegalExitEntry illegalStayOrEmployment nationalSecurityOrCrime : FactStatus) :
    QuestioningRoute :=
  { onSitePermitted := suspected
    continuedPermitted := onSiteQuestioned.and
      (inquiryGrounds illegalExitEntry assistingIllegalExitEntry illegalStayOrEmployment nationalSecurityOrCrime) }

@[legal_model] def art59Model : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → QuestioningRoute) :=
  ⟨{ source := art59p1
     methods := [.literal]
     conclusion := "涉嫌违反出境入境管理可当场盘问；经当场盘问并具有四项情形之一，才可依法继续盘问。"
     scopeNote := "只核第59条第1款的当场盘问与继续盘问情形。第2款人民警察法程序、第3款传唤程序不展开。"
     assumptions := ["“涉嫌违反出境入境管理”和四项嫌疑分别由外部事实核定，不以措施结果反推。"]
     externalFacts := ["涉嫌违反出境入境管理、已经当场盘问以及四项嫌疑是否存在。"] },
   questioningRoute⟩

/-- 四项所列情形恰好刻画继续盘问的情形要件。 -/
theorem inquiryGrounds_iff (a b c d : FactStatus) :
    inquiryGrounds a b c d = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨ d = .established := by
  simp [inquiryGrounds, or_established]

/-- 继续盘问须以已经当场盘问和四项情形之一同时成立为条件。 -/
theorem questioningRoute_iff (s q a b c d : FactStatus) :
    (art59Model.expected s q a b c d).continuedPermitted = .established ↔
      q = .established ∧
      (a = .established ∨ b = .established ∨ c = .established ∨ d = .established) := by
  simp [art59Model, questioningRoute, FactStatus.and_eq_established_iff, inquiryGrounds_iff]

/-! ## 第60条：拘留审查的条件、24小时询问与30/60日期限 -/

@[legal_source] def art60p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 60, "1"⟩
  quotation := "外国人有本法第五十九条第一款规定情形之一的，经当场盘问或者继续盘问后仍不能排除嫌疑，需要作进一步调查的，可以拘留审查。"

@[legal_source] def art60p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 60, "2"⟩
  quotation := "实施拘留审查，应当出示拘留审查决定书，并在二十四小时内进行询问。发现不应当拘留审查的，应当立即解除拘留审查。"

@[legal_source] def art60p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 60, "3"⟩
  quotation := "拘留审查的期限不得超过三十日；案情复杂的，经上一级地方人民政府公安机关或者出入境边防检查机关批准可以延长至六十日。对国籍、身份不明的外国人，拘留审查期限自查清其国籍、身份之日起计算。"

/-- 第60条拘留审查的单次事实记录。询问时距以小时计；期限以日计。 -/
@[legal_model] structure DetentionReview where
  /-- 对象为外国人。 -/
  foreigner : FactStatus
  illegalExitEntry : FactStatus
  assistingIllegalExitEntry : FactStatus
  illegalStayOrEmployment : FactStatus
  nationalSecurityOrCrime : FactStatus
  /-- 已经当场盘问。 -/
  onSiteQuestioned : FactStatus
  /-- 已经继续盘问。 -/
  continuedInquiryConducted : FactStatus
  /-- 经盘问后仍不能排除嫌疑。 -/
  suspicionNotExcluded : FactStatus
  /-- 需要作进一步调查。 -/
  furtherInvestigationNeeded : FactStatus
  /-- 已出示拘留审查决定书。 -/
  decisionShown : FactStatus
  /-- 自实施拘留审查至询问经过的小时数；未核定用 none。 -/
  hoursUntilQuestion : Option Nat
  /-- 发现不应当拘留审查。 -/
  shouldRelease : FactStatus
  /-- 已经立即解除拘留审查。 -/
  releasedImmediately : FactStatus
  /-- 案情复杂。 -/
  complexCase : FactStatus
  /-- 经上一级地方人民政府公安机关或者出入境边防检查机关批准延长。 -/
  extensionApproved : FactStatus
  /-- 实施时国籍、身份已经明确。 -/
  identityKnownAtDetention : FactStatus
  /-- 自实施拘留审查之日起经过的日数。 -/
  daysSinceDetention : Nat
  /-- 自查清国籍、身份之日起经过的日数；尚未查清用 none。 -/
  daysSinceIdentityAscertained : Option Nat

/-- 拘留审查第一款的积极要件：外国人、第59条第1款情形、经当场或者继续盘问、嫌疑未排除且需进一步调查。 -/
@[legal_model] def mayDetainReview (r : DetentionReview) : FactStatus :=
  .all [r.foreigner,
    inquiryGrounds r.illegalExitEntry r.assistingIllegalExitEntry r.illegalStayOrEmployment r.nationalSecurityOrCrime,
    r.onSiteQuestioned.or r.continuedInquiryConducted,
    r.suspicionNotExcluded, r.furtherInvestigationNeeded]

@[legal_model] def art60p1Model : LegalModel (DetentionReview → FactStatus) :=
  ⟨{ source := art60p1
     methods := [.literal, .systematic]
     supporting := [⟨art59p1, .relatedProvision, "第60条第1款引用第59条第1款规定情形。"⟩]
     conclusion := "外国人须具有第59条第1款情形之一，经当场或者继续盘问后嫌疑仍未排除且需要进一步调查，才可拘留审查。"
     scopeNote := "只核拘留审查的准入条件，不判断个案是否必须拘留审查，也不以措施合法性反推主体身份。"
     externalFacts := ["外国人身份、四项嫌疑、已经盘问、嫌疑未排除及进一步调查必要性。"] },
   mayDetainReview⟩

/-- 准入要件逐项列明；继续盘问与当场盘问为择一。 -/
theorem mayDetainReview_iff (r : DetentionReview) :
    art60p1Model.expected r = .established ↔
      r.foreigner = .established ∧
      inquiryGrounds r.illegalExitEntry r.assistingIllegalExitEntry r.illegalStayOrEmployment
        r.nationalSecurityOrCrime = .established ∧
      (r.onSiteQuestioned = .established ∨ r.continuedInquiryConducted = .established) ∧
      r.suspicionNotExcluded = .established ∧
      r.furtherInvestigationNeeded = .established := by
  simp [art60p1Model, mayDetainReview, FactStatus.all_eq_established_iff, or_established]

@[legal_model] structure DetentionProcedure where
  decisionShown : FactStatus
  inquiryWithin24Hours : FactStatus
  releaseCompliance : FactStatus

/-- 第60条第2款：出示决定书、二十四小时内询问、发现不应拘留审查时立即解除。 -/
@[legal_model] def detentionProcedure (r : DetentionReview) : DetentionProcedure :=
  { decisionShown := r.decisionShown
    inquiryWithin24Hours := match r.hoursUntilQuestion with
      | some h => .ofBool (decide (h ≤ 24))
      | none => .undetermined
    releaseCompliance := r.shouldRelease.not.or r.releasedImmediately }

@[legal_model] def art60p2Model : LegalModel (DetentionReview → DetentionProcedure) :=
  ⟨{ source := art60p2
     methods := [.literal]
     conclusion := "实施拘留审查须出示决定书，二十四小时内询问；发现不应当拘留审查的，立即解除。"
     scopeNote := "二十四小时为上限，含第二十四小时；未核定询问时点保留未定。不展开决定书形式与送达细节。"
     assumptions := ["询问时距以小时计；缺失时距用 none 表示未核定，不推定为已超时或未超时。"]
     externalFacts := ["是否出示决定书、实际询问时点、是否发现不应当拘留审查及是否立即解除。"] },
   detentionProcedure⟩

/-- 询问时距等于或少于二十四小时即符合；超过即不符合；未核定保留未定。 -/
theorem detentionProcedure_spec (r : DetentionReview) :
    (art60p2Model.expected r).decisionShown = r.decisionShown ∧
    (art60p2Model.expected r).releaseCompliance =
      r.shouldRelease.not.or r.releasedImmediately ∧
    (∀ h : Nat, r.hoursUntilQuestion = some h →
      ((art60p2Model.expected r).inquiryWithin24Hours = .established ↔ h ≤ 24)) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h hh
  simp [art60p2Model, detentionProcedure, hh, ofBool_established]

/-- 未发现不应拘留审查时，解除义务不触发；发现时以实际立即解除为合规。 -/
theorem releaseCompliance_iff (r : DetentionReview) :
    (art60p2Model.expected r).releaseCompliance = .established ↔
      r.shouldRelease = .negated ∨ r.releasedImmediately = .established := by
  simp only [art60p2Model, detentionProcedure]
  exact not_or_established r.shouldRelease r.releasedImmediately

@[legal_model] structure DetentionClock where
  countedDays : Option Nat
  limitDays : Option Nat
  withinLimit : FactStatus

/-- 第60条第3款：一般上限三十日；案情复杂并经批准延长至六十日；
国籍、身份不明者自查清之日起计算。计数日由外部核定。 -/
@[legal_model] def detentionClock (r : DetentionReview) : DetentionClock :=
  let counted := match r.identityKnownAtDetention with
    | .established => some r.daysSinceDetention
    | .negated => r.daysSinceIdentityAscertained
    | .undetermined => none
  let limit := match r.extensionApproved, r.complexCase with
    | .negated, _ => some 30
    | .established, .established => some 60
    | .established, .negated => some 30
    | .established, .undetermined => none
    | .undetermined, .negated => some 30
    | .undetermined, .established => none
    | .undetermined, .undetermined => none
  { countedDays := counted
    limitDays := limit
    withinLimit := match counted, limit with
      | none, _ => .undetermined
      | some c, some l => .ofBool (decide (c ≤ l))
      | some c, none =>
          if c ≤ 30 then .established
          else if c ≤ 60 then .undetermined
          else .negated }

@[legal_model] def art60p3Model : LegalModel (DetentionReview → DetentionClock) :=
  ⟨{ source := art60p3
     methods := [.literal]
     conclusion := "拘留审查期限一般不超过三十日；案情复杂并经上一级机关批准可延长至六十日；国籍、身份不明者自查清之日起算。"
     scopeNote := "六十日为延长后的总上限，不是另加六十日。未核定身份且无起算日时本条不产生确定结论，不在此重复既有身份起算缺陷发现。"
     assumptions := ["期限以日计，届满端点含本数，即三十日、六十日均在上限内。外部核定各日数。"]
     externalFacts := ["案情复杂性、上一级机关批准、国籍身份是否明确、实施日、查清日及当前时点。"] },
   detentionClock⟩

/-- 未获延长批准时上限为三十日；即使案情复杂也不能仅凭未批准延长的材料超过三十日。 -/
theorem detentionClock_limit30 (r : DetentionReview)
    (h : r.extensionApproved = .negated) :
    (art60p3Model.expected r).limitDays = some 30 := by
  simp [art60p3Model, detentionClock, h]

/-- 案情复杂且经批准延长时总上限为六十日。 -/
theorem detentionClock_limit60 (r : DetentionReview)
    (hc : r.complexCase = .established)
    (ha : r.extensionApproved = .established) :
    (art60p3Model.expected r).limitDays = some 60 := by
  simp [art60p3Model, detentionClock, hc, ha]

/-- 实施时国籍、身份明确的，自查清之日起算即自拘留实施日起算。 -/
theorem detentionClock_countedKnown (r : DetentionReview)
    (h : r.identityKnownAtDetention = .established) :
    (art60p3Model.expected r).countedDays = some r.daysSinceDetention := by
  simp [art60p3Model, detentionClock, h]

/-- 实施时国籍、身份不明的，以查清之日起经过的日数为准。 -/
theorem detentionClock_countedUnknown (r : DetentionReview)
    (h : r.identityKnownAtDetention = .negated) :
    (art60p3Model.expected r).countedDays = r.daysSinceIdentityAscertained := by
  simp [art60p3Model, detentionClock, h]

/-- 未延长且身份明确时，三十日上限直接对应已计入日数。 -/
theorem detentionClock_withinThirty (r : DetentionReview)
    (h : r.extensionApproved = .negated)
    (hid : r.identityKnownAtDetention = .established) :
    (art60p3Model.expected r).withinLimit =
      FactStatus.ofBool (decide (r.daysSinceDetention ≤ 30)) := by
  simp [art60p3Model, detentionClock, h, hid]

/-- 复杂案件经批准延长至六十日时，以六十日为上限。 -/
theorem detentionClock_withinSixty (r : DetentionReview)
    (hc : r.complexCase = .established)
    (ha : r.extensionApproved = .established)
    (hid : r.identityKnownAtDetention = .established) :
    (art60p3Model.expected r).withinLimit =
      FactStatus.ofBool (decide (r.daysSinceDetention ≤ 60)) := by
  simp [art60p3Model, detentionClock, hc, ha, hid]

/-- 三十日与六十日端点均含本数，次日越界。 -/
theorem detentionClock_thirtyBoundary (r : DetentionReview)
    (h : r.extensionApproved = .negated)
    (hid : r.identityKnownAtDetention = .established) :
    (art60p3Model.expected { r with daysSinceDetention := 30 }).withinLimit = .established ∧
    (art60p3Model.expected { r with daysSinceDetention := 31 }).withinLimit = .negated := by
  constructor
  · simp [art60p3Model, detentionClock, h, hid, FactStatus.ofBool]
  · simp [art60p3Model, detentionClock, h, hid, FactStatus.ofBool]

theorem detentionClock_sixtyBoundary (r : DetentionReview)
    (hc : r.complexCase = .established)
    (ha : r.extensionApproved = .established)
    (hid : r.identityKnownAtDetention = .established) :
    (art60p3Model.expected { r with daysSinceDetention := 60 }).withinLimit = .established ∧
    (art60p3Model.expected { r with daysSinceDetention := 61 }).withinLimit = .negated := by
  constructor
  · simp [art60p3Model, detentionClock, hc, ha, hid, FactStatus.ofBool]
  · simp [art60p3Model, detentionClock, hc, ha, hid, FactStatus.ofBool]

/-- 第60条第3款六十日为所有已起算拘留审查的硬上限：已计入日数超过六十日时，
无论复杂性或延长批准是否核定，均已越界。 -/
theorem detentionClock_hardCap60 (r : DetentionReview)
    (hid : r.identityKnownAtDetention = .established)
    (hd : 60 < r.daysSinceDetention) :
    (art60p3Model.expected r).withinLimit = .negated := by
  have h30 : ¬ r.daysSinceDetention ≤ 30 := by omega
  have hnot60 : ¬ r.daysSinceDetention ≤ 60 := by omega
  cases hc : r.complexCase <;> cases ha : r.extensionApproved <;>
    simp [art60p3Model, detentionClock, hid, hc, ha, h30, hnot60, FactStatus.ofBool]

/-- 已计入日数不超过三十日时，无论复杂性或延长批准是否核定，均在法定上限内。 -/
theorem detentionClock_withinThirtyAlways (r : DetentionReview)
    (hid : r.identityKnownAtDetention = .established)
    (hd : r.daysSinceDetention ≤ 30) :
    (art60p3Model.expected r).withinLimit = .established := by
  have h60 : r.daysSinceDetention ≤ 60 := by omega
  cases hc : r.complexCase <;> cases ha : r.extensionApproved <;>
    simp [art60p3Model, detentionClock, hid, hc, ha, hd, h60, FactStatus.ofBool]

/-- 复杂性成立但延长批准未核定时：三十日以内确定在限内，超过六十日确定越界，
三十一日至六十日之间才因上限可能为三十日或六十日而保留未定。 -/
theorem detentionClock_unknownApproval_band (r : DetentionReview)
    (hc : r.complexCase = .established)
    (ha : r.extensionApproved = .undetermined)
    (hid : r.identityKnownAtDetention = .established) :
    (art60p3Model.expected { r with daysSinceDetention := 30 }).withinLimit = .established ∧
    (art60p3Model.expected { r with daysSinceDetention := 31 }).withinLimit = .undetermined ∧
    (art60p3Model.expected { r with daysSinceDetention := 60 }).withinLimit = .undetermined ∧
    (art60p3Model.expected { r with daysSinceDetention := 61 }).withinLimit = .negated := by
  simp [art60p3Model, detentionClock, hc, ha, hid]

/-- 身份不明且尚未查清时，第60条第3款不给出确定日数或期限结论；此为本条起算规则的字面结果。 -/
theorem detentionClock_unknownIdentity (r : DetentionReview)
    (h : r.identityKnownAtDetention = .negated)
    (hn : r.daysSinceIdentityAscertained = none) :
    (art60p3Model.expected r).countedDays = none ∧
    (art60p3Model.expected r).withinLimit = .undetermined := by
  simp [art60p3Model, detentionClock, h, hn]

/-! ## 第61条：不适用拘留审查与限制活动范围 -/

@[legal_source] def art61p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 61, "1"⟩
  quotation := "外国人有下列情形之一的，不适用拘留审查，可以限制其活动范围： （一）患有严重疾病的； （二）怀孕或者哺乳自己不满一周岁婴儿的； （三）未满十六周岁或者已满七十周岁的； （四）不宜适用拘留审查的其他情形。"

@[legal_source] def art61p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 61, "2"⟩
  quotation := "被限制活动范围的外国人，应当按照要求接受审查，未经公安机关批准，不得离开限定的区域。限制活动范围的期限不得超过六十日。对国籍、身份不明的外国人，限制活动范围期限自查清其国籍、身份之日起计算。"

/-- 第61条第1款四类不适用拘留审查情形；任一类成立即进入限制活动范围轨道。 -/
@[legal_model] def restrictionGrounds (seriousIllness pregnantOrNursing underSixteenOrOverSeventy otherUnsuitable : FactStatus) : FactStatus :=
  seriousIllness.or (pregnantOrNursing.or (underSixteenOrOverSeventy.or otherUnsuitable))

@[legal_model] def art61GroundsModel : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art61p1
     methods := [.literal]
     conclusion := "第61条第1款四类不适用拘留审查情形为选择关系，任一类成立即进入限制活动范围轨道。"
     scopeNote := "第四项为开放兜底，只在其事实经外部认定时成立；不判断疾病、年龄、怀孕或哺乳的具体标准。"
     externalFacts := ["严重疾病、怀孕或哺乳自己不满一周岁婴儿、未满十六周岁或已满七十周岁及其他不宜拘留审查情形。"] },
   restrictionGrounds⟩

@[legal_model] structure RestrictionRecord where
  foreigner : FactStatus
  seriousIllness : FactStatus
  pregnantOrNursing : FactStatus
  underSixteenOrOverSeventy : FactStatus
  otherUnsuitable : FactStatus
  /-- 按照要求接受审查。 -/
  acceptedReview : FactStatus
  /-- 实际离开限定区域。 -/
  leftRestrictedArea : FactStatus
  /-- 离开限定区域经公安机关批准。 -/
  leaveApproved : FactStatus
  /-- 实施限制活动范围时国籍、身份已经明确。 -/
  identityKnownAtStart : FactStatus
  /-- 自实施限制活动范围之日起经过的日数。 -/
  daysSinceRestriction : Nat
  /-- 自查清国籍、身份之日起经过的日数；尚未查清用 none。 -/
  daysSinceIdentityAscertained : Option Nat

@[legal_model] structure RestrictionDecision where
  detentionReviewInapplicable : FactStatus
  mayRestrict : FactStatus

/-- 符合四类情形之一的外国人，不适用拘留审查，可以限制其活动范围；两项判断共用同一范围。 -/
@[legal_model] def restrictionDecision (r : RestrictionRecord) : RestrictionDecision :=
  let grounds := restrictionGrounds r.seriousIllness r.pregnantOrNursing
    r.underSixteenOrOverSeventy r.otherUnsuitable
  let eligible := r.foreigner.and grounds
  { detentionReviewInapplicable := eligible
    mayRestrict := eligible }

@[legal_model] def art61p1Model : LegalModel (RestrictionRecord → RestrictionDecision) :=
  ⟨{ source := art61p1
     methods := [.literal]
     conclusion := "外国人具有四类情形之一，不适用拘留审查，可以限制其活动范围。"
     scopeNote := "只核四类情形及不适用拘留审查的对应关系；不判断实际是否采取限制活动范围措施。"
     externalFacts := ["外国人身份、疾病严重程度、怀孕或哺乳事实、年龄及不宜拘留审查的其他情形。"] },
   restrictionDecision⟩

/-- 四类情形逐项列明；第四项为开放兜底，仍需外部事实认定。 -/
theorem restrictionGrounds_iff (a b c d : FactStatus) :
    restrictionGrounds a b c d = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨ d = .established := by
  simp [restrictionGrounds, or_established]

/-- 不适用拘留审查与可以限制活动范围在本条共用同一适用条件。 -/
theorem restrictionDecision_iff (r : RestrictionRecord) :
    (art61p1Model.expected r).mayRestrict = .established ↔
      r.foreigner = .established ∧
      restrictionGrounds r.seriousIllness r.pregnantOrNursing
        r.underSixteenOrOverSeventy r.otherUnsuitable = .established := by
  simp [art61p1Model, restrictionDecision, FactStatus.and_eq_established_iff]

@[legal_model] structure RestrictionDuties where
  acceptance : FactStatus
  areaCompliance : FactStatus
  countedDays : Option Nat
  limitDays : Nat
  withinLimit : FactStatus

/-- 第61条第2款：按要求接受审查、未经批准不得离开限定区域、六十日上限及身份不明起算。 -/
@[legal_model] def restrictionDuties (r : RestrictionRecord) : RestrictionDuties :=
  let counted := match r.identityKnownAtStart with
    | .established => some r.daysSinceRestriction
    | .negated => r.daysSinceIdentityAscertained
    | .undetermined => none
  { acceptance := r.acceptedReview
    areaCompliance := r.leftRestrictedArea.not.or r.leaveApproved
    countedDays := counted
    limitDays := 60
    withinLimit := match counted with
      | some d => .ofBool (decide (d ≤ 60))
      | none => .undetermined }

@[legal_model] def art61p2Model : LegalModel (RestrictionRecord → RestrictionDuties) :=
  ⟨{ source := art61p2
     methods := [.literal, .systematic]
     supporting := [⟨art61p1, .relatedProvision, "第61条第2款承接第1款限制活动范围人员。"⟩]
     conclusion := "被限制活动范围的外国人须按要求接受审查，未经公安机关批准不得离开限定区域；期限不超过六十日，身份不明者自查清之日起算。"
     scopeNote := "不判断“限定的区域”具体范围、审查频次或批准形式；身份不明且无查清日时本条不产生确定结论。"
     assumptions := ["期限以日计，第六十日含本数；外部核定各日数。"]
     externalFacts := ["接受审查情况、是否离开限定区域、公安机关批准、国籍身份是否明确、实施日、查清日及当前时点。"] },
   restrictionDuties⟩

/-- 未离开限定区域即符合区域义务；离开时须有批准。 -/
theorem restrictionAreaCompliance_iff (r : RestrictionRecord) :
    (art61p2Model.expected r).areaCompliance = .established ↔
      r.leftRestrictedArea = .negated ∨ r.leaveApproved = .established := by
  simp only [art61p2Model, restrictionDuties]
  exact not_or_established r.leftRestrictedArea r.leaveApproved

/-- 身份明确时，六十日上限直接对应已计入日数。 -/
theorem restrictionWithinSixty (r : RestrictionRecord)
    (hid : r.identityKnownAtStart = .established) :
    (art61p2Model.expected r).withinLimit =
      FactStatus.ofBool (decide (r.daysSinceRestriction ≤ 60)) := by
  simp [art61p2Model, restrictionDuties, hid]

/-- 限制活动范围六十日上限含本数，第六十一日越界。 -/
theorem restrictionSixtyBoundary (r : RestrictionRecord)
    (hid : r.identityKnownAtStart = .established) :
    (art61p2Model.expected { r with daysSinceRestriction := 60 }).withinLimit = .established ∧
    (art61p2Model.expected { r with daysSinceRestriction := 61 }).withinLimit = .negated := by
  constructor
  · simp [art61p2Model, restrictionDuties, hid, FactStatus.ofBool]
  · simp [art61p2Model, restrictionDuties, hid, FactStatus.ofBool]

/-- 身份不明且尚未查清时，第61条第2款不给出确定日数或期限结论。 -/
theorem restrictionUnknownIdentity (r : RestrictionRecord)
    (h : r.identityKnownAtStart = .negated)
    (hn : r.daysSinceIdentityAscertained = none) :
    (art61p2Model.expected r).countedDays = none ∧
    (art61p2Model.expected r).withinLimit = .undetermined := by
  simp [art61p2Model, restrictionDuties, h, hn]

/-! ## 第62条：遣送出境情形与一至五年不准入境 -/

@[legal_source] def art62p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 62, "1"⟩
  quotation := "外国人有下列情形之一的，可以遣送出境： （一）被处限期出境，未在规定期限内离境的； （二）有不准入境情形的； （三）非法居留、非法就业的； （四）违反本法或者其他法律、行政法规需要遣送出境的。"

@[legal_source] def art62p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 62, "2"⟩
  quotation := "其他境外人员有前款所列情形之一的，可以依法遣送出境。"

@[legal_source] def art62p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 62, "3"⟩
  quotation := "被遣送出境的人员，自被遣送出境之日起一至五年内不准入境。"

/-- 第62条第1款四项遣送出境情形；任一项成立即可进入遣送出境判断。 -/
@[legal_model] def repatriationGrounds (orderedLeaveExpired inadmissible illegalStayOrEmployment otherLaw : FactStatus) : FactStatus :=
  orderedLeaveExpired.or (inadmissible.or (illegalStayOrEmployment.or otherLaw))

@[legal_model] def art62GroundsModel : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art62p1
     methods := [.literal]
     conclusion := "第62条第1款四项遣送出境情形为选择关系，任一项成立即可进入遣送出境判断。"
     scopeNote := "第四项转致本法或者其他法律、行政法规的具体遣送依据，不在此判断该依据的实体要件。"
     externalFacts := ["限期出境未在规定期限离境、不准入境情形、非法居留或非法就业及其他法定遣送依据。"] },
   repatriationGrounds⟩

@[legal_model] def foreignerRepatriation (foreigner orderedLeaveExpired inadmissible
    illegalStayOrEmployment otherLaw : FactStatus) : FactStatus :=
  foreigner.and (repatriationGrounds orderedLeaveExpired inadmissible illegalStayOrEmployment otherLaw)

@[legal_model] def art62p1Model : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art62p1
     methods := [.literal]
     conclusion := "外国人具有四项情形之一，可以遣送出境。"
     scopeNote := "只核第1款四项情形；不判断期限届满日、不准入境情形的具体依据或其他法律、行政法规的实体要件。"
     externalFacts := ["外国人身份、限期出境决定及期限届满、不准入境情形、非法居留或就业及其他法定遣送依据。"] },
   foreignerRepatriation⟩

/-- 四项遣送情形逐项列明；第四项为开放转致，须外部核定具体规范。 -/
theorem repatriationGrounds_iff (a b c d : FactStatus) :
    repatriationGrounds a b c d = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨ d = .established := by
  simp [repatriationGrounds, or_established]

/-- 外国人须同时属于该主体类别并具有四项情形之一。 -/
theorem foreignerRepatriation_iff (f a b c d : FactStatus) :
    art62p1Model.expected f a b c d = .established ↔
      f = .established ∧
      (a = .established ∨ b = .established ∨ c = .established ∨ d = .established) := by
  simp [art62p1Model, foreignerRepatriation, FactStatus.and_eq_established_iff, repatriationGrounds_iff]

/-- 第62条第2款其他境外人员准用前款四项情形；主体类别与前款情形分别核实。 -/
@[legal_model] def otherOverseasRepatriation (otherOverseas orderedLeaveExpired inadmissible
    illegalStayOrEmployment otherLaw : FactStatus) : FactStatus :=
  otherOverseas.and (repatriationGrounds orderedLeaveExpired inadmissible illegalStayOrEmployment otherLaw)

@[legal_model] def art62p2Model : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art62p2
     methods := [.literal, .systematic]
     supporting := [⟨art62p1, .relatedProvision, "第62条第2款准用前款所列四项情形。"⟩]
     conclusion := "其他境外人员具有前款四项情形之一，可以依法遣送出境。"
     scopeNote := "只核第2款主体范围对准用前款情形的衔接；不界分“其他境外人员”的具体身份类别，由外部核定。"
     externalFacts := ["其他境外人员身份、前款四项情形及依法遣送的具体依据。"] },
   otherOverseasRepatriation⟩

theorem otherOverseasRepatriation_iff (o a b c d : FactStatus) :
    art62p2Model.expected o a b c d = .established ↔
      o = .established ∧
      (a = .established ∨ b = .established ∨ c = .established ∨ d = .established) := by
  simp [art62p2Model, otherOverseasRepatriation, FactStatus.and_eq_established_iff, repatriationGrounds_iff]

@[legal_model] structure EntryBan where
  durationLawful : FactStatus
  active : FactStatus

/-- 第62条第3款：遣送出境之日起一至五年不准入境。
duration 为拟适用的不准入境年限，elapsed 为自遣送出境之日起已经过的完整年数。 -/
@[legal_model] def entryBan (repatriated : FactStatus) (duration elapsed : Nat) : EntryBan :=
  let lawful := FactStatus.ofBool (decide (1 ≤ duration ∧ duration ≤ 5))
  { durationLawful := lawful
    active := (repatriated.and lawful).and (FactStatus.ofBool (decide (elapsed < duration))) }

@[legal_model] def art62p3Model : LegalModel (FactStatus → Nat → Nat → EntryBan) :=
  ⟨{ source := art62p3
     methods := [.literal]
     conclusion := "被遣送出境人员自遣送之日起一至五年内不准入境；一年和五年端点均含本数，不准入境期间自遣送之日起算。"
     scopeNote := "只核第3款主体、年限区间及期间起点。不判断遣送决定作出日、实际出境日与起算日的差异，也不判断个案应在区间内确定的具体年限。"
     assumptions := ["期限以完整年为单位，elapsed 从遣送出境之日起算，零表示起算当日。"]
     externalFacts := ["被遣送出境的事实、实际遣送出境的起算日、拟适用年限及已经过年数。"] },
   entryBan⟩

/-- 一至五年（含端点）为合法年限区间。 -/
theorem entryBan_duration_iff (r : FactStatus) (d e : Nat) :
    (art62p3Model.expected r d e).durationLawful = .established ↔ 1 ≤ d ∧ d ≤ 5 := by
  simp [art62p3Model, entryBan, ofBool_established]

/-- 零年和六年均越界；一年和五年均合法。 -/
theorem entryBan_endpoints (r : FactStatus) :
    (art62p3Model.expected r 0 0).durationLawful = .negated ∧
    (art62p3Model.expected r 1 0).durationLawful = .established ∧
    (art62p3Model.expected r 5 0).durationLawful = .established ∧
    (art62p3Model.expected r 6 0).durationLawful = .negated := by
  simp [art62p3Model, entryBan, FactStatus.ofBool]

/-- 遣送出境之日起至年限届满前处于不准入境期间；届满当日不再受该期间限制。 -/
theorem entryBan_activeBoundary (r : FactStatus) :
    (art62p3Model.expected r 1 0).active = r ∧
    (art62p3Model.expected r 1 1).active = .negated ∧
    (art62p3Model.expected r 5 4).active = r ∧
    (art62p3Model.expected r 5 5).active = .negated := by
  cases r <;> decide

/-! ## 第63条：拘留所或者遣返场所羁押

第63条只写羁押场所，未写出遣送前羁押的期限上限或复查周期。下方模型把场所义务与
“本条明文是否写出期限或复查周期”分开记录；后者仅描述条文，不排除其他规范，
也不作为缺陷入库，候选定性待法学复核。 -/

@[legal_source] def art63 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 63, "1"⟩
  quotation := "被拘留审查或者被决定遣送出境但不能立即执行的人员，应当羁押在拘留所或者遣返场所。"

@[legal_model] structure CustodyRecord where
  /-- 被拘留审查。 -/
  detainedForReview : FactStatus
  /-- 被决定遣送出境。 -/
  repatriationDecided : FactStatus
  /-- 不能立即执行遣送出境。 -/
  cannotExecuteImmediately : FactStatus
  /-- 羁押在拘留所。 -/
  inDetentionCenter : FactStatus
  /-- 羁押在遣返场所。 -/
  inRepatriationFacility : FactStatus
  /-- 已实际羁押日数，仅供外部观察；第63条本身未给出上限。 -/
  daysHeld : Nat
  /-- 是否进行过复查；第63条本身未规定复查程序。 -/
  reviewConducted : FactStatus

/-- 第63条触发事实：被拘留审查，或者被决定遣送出境但不能立即执行。 -/
@[legal_model] def custodyTrigger (r : CustodyRecord) : FactStatus :=
  r.detainedForReview.or (r.repatriationDecided.and r.cannotExecuteImmediately)

@[legal_model] def art63TriggerModel : LegalModel (CustodyRecord → FactStatus) :=
  ⟨{ source := art63
     methods := [.literal]
     conclusion := "第63条触发事实为被拘留审查，或者被决定遣送出境但不能立即执行；两项事由择一。"
     scopeNote := "只判断是否进入第63条场所义务，不判断遣送决定合法性或不能立即执行的原因。"
     externalFacts := ["是否被拘留审查、是否被决定遣送出境以及是否不能立即执行。"] },
   custodyTrigger⟩

/-- 第63条场所义务的满足判断：触发事实与在拘留所或者遣返场所同时成立。 -/
@[legal_model] def custodyPlaceDuty (r : CustodyRecord) : FactStatus :=
  (custodyTrigger r).and (r.inDetentionCenter.or r.inRepatriationFacility)

@[legal_model] def art63PlaceModel : LegalModel (CustodyRecord → FactStatus) :=
  ⟨{ source := art63
     methods := [.literal, .systematic]
     supporting := [⟨art60p1, .relatedProvision, "被拘留审查人员的来源之一。"⟩,
                    ⟨art62p1, .relatedProvision, "被决定遣送出境人员的来源之一。"⟩]
     conclusion := "被拘留审查或者被决定遣送出境但不能立即执行的人员，应当羁押在拘留所或者遣返场所，二者择一。"
     scopeNote := "只核第63条场所义务；不判断实际羁押是否合法，也不补入本条未写出的期限或复查条件。"
     externalFacts := ["是否被拘留审查、是否被决定遣送出境、是否不能立即执行以及实际羁押场所。"] },
   custodyPlaceDuty⟩

/-- 场所义务的触发与两类场所均逐项列明；任一触发事由与任一场所类别成立即可。 -/
theorem custodyPlaceDuty_iff (r : CustodyRecord) :
    art63PlaceModel.expected r = .established ↔
      (r.detainedForReview = .established ∨
        (r.repatriationDecided = .established ∧ r.cannotExecuteImmediately = .established)) ∧
      (r.inDetentionCenter = .established ∨ r.inRepatriationFacility = .established) := by
  simp [art63PlaceModel, custodyPlaceDuty, custodyTrigger, FactStatus.and_eq_established_iff,
    or_established]

@[legal_model] structure CustodyTerms where
  placeDuty : FactStatus
  /-- 本条明文写出的最长羁押日数；none 表示本条未写出。 -/
  maxDaysStated : Option Nat
  /-- 本条明文写出的复查间隔日数；none 表示本条未写出。 -/
  reviewIntervalDaysStated : Option Nat

/-- 第63条字面条款仅指向拘留所或者遣返场所，没有写出期限上限或复查周期。 -/
@[legal_model] def custodyTerms (r : CustodyRecord) : CustodyTerms :=
  { placeDuty := custodyPlaceDuty r
    maxDaysStated := none
    reviewIntervalDaysStated := none }

@[legal_model] def art63TermsModel : LegalModel (CustodyRecord → CustodyTerms) :=
  ⟨{ source := art63
     methods := [.literal]
     conclusion := "第63条字面只规定羁押场所，未写出羁押最长期限或复查周期。"
     scopeNote := "只记录本条明文是否写出期限或复查周期；不推出其他法律、行政法规没有规定，不认定立法瑕疵或解释空白，待法学复核。"
     externalFacts := ["触发事实及实际羁押场所；是否存在其他规范上的期限或复查要求由外部检索核定。"] },
   custodyTerms⟩

/-- 即使遣送前羁押触发，第63条字面也只产生场所指向，不写出期限上限或复查周期；
防误报；不作为缺陷入库；待法学复核。 -/
theorem custodyTerms_noStatedLimit (r : CustodyRecord)
    (h : custodyTrigger r = .established) :
    (art63TermsModel.expected r).placeDuty = (r.inDetentionCenter.or r.inRepatriationFacility) ∧
    (art63TermsModel.expected r).maxDaysStated = none ∧
    (art63TermsModel.expected r).reviewIntervalDaysStated = none := by
  simp [art63TermsModel, custodyTerms, custodyPlaceDuty, h, FactStatus.established_and]

/-- 研究性修法/解释对照：为遣送前羁押设想最长六十日、每三十日复查；
非现行明文，不进入现行规则，也不作为缺陷定性。 -/
@[legal_auxiliary "研究性修法/解释对照：设想遣送前羁押最长60日、每30日复查；非现行明文"]
structure ProposedCustodySafeguard where
  maxDays : Nat
  reviewEveryDays : Nat

@[legal_auxiliary "研究性对照取值：60日上限、30日复查，仅用于与第63条明文对照"]
def proposedCustodySafeguard : ProposedCustodySafeguard := ⟨60, 30⟩

@[legal_auxiliary "研究性对照的取值检查，非现行法结论"]
theorem proposedCustodySafeguard_values :
    proposedCustodySafeguard.maxDays = 60 ∧
    proposedCustodySafeguard.reviewEveryDays = 30 := by decide

/-! ## 第64条：行政复议与最终决定 -/

@[legal_source] def art64p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 64, "1"⟩
  quotation := "外国人对依照本法规定对其实施的继续盘问、拘留审查、限制活动范围、遣送出境措施不服的，可以依法申请行政复议，该行政复议决定为最终决定。"

@[legal_source] def art64p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 64, "2"⟩
  quotation := "其他境外人员对依照本法规定对其实施的遣送出境措施不服，申请行政复议的，适用前款规定。"

@[legal_model] structure ReconsiderationRecord where
  foreigner : FactStatus
  otherOverseas : FactStatus
  continuedInquiry : FactStatus
  detentionReview : FactStatus
  restrictedActivity : FactStatus
  repatriation : FactStatus

@[legal_model] structure ReconsiderationRoute where
  mayApply : FactStatus
  finalDecisionIfReconsidered : FactStatus

/-- 外国人对第64条第1款四类措施不服可申请行政复议，复议决定为最终决定。 -/
@[legal_model] def foreignerReconsideration (r : ReconsiderationRecord) : ReconsiderationRoute :=
  let measures := r.continuedInquiry.or
    (r.detentionReview.or (r.restrictedActivity.or r.repatriation))
  let available := r.foreigner.and measures
  { mayApply := available
    finalDecisionIfReconsidered := available }

@[legal_model] def art64p1Model : LegalModel (ReconsiderationRecord → ReconsiderationRoute) :=
  ⟨{ source := art64p1
     methods := [.literal]
     conclusion := "外国人对继续盘问、拘留审查、限制活动范围、遣送出境四类措施不服，可以依法申请行政复议，该复议决定为最终决定。"
     scopeNote := "只核申请复议的措施范围及终局性；不展开复议机关、申请期限、审理程序，也不判断实际是否已申请或作出决定。"
     externalFacts := ["外国人身份、措施类别及是否不服该措施。"] },
   foreignerReconsideration⟩

/-- 四类措施任一成立且主体为外国人时，进入复议轨道；终局性与申请范围一致。 -/
theorem foreignerReconsideration_iff (r : ReconsiderationRecord) :
    (art64p1Model.expected r).mayApply = .established ↔
      r.foreigner = .established ∧
      (r.continuedInquiry = .established ∨ r.detentionReview = .established ∨
        r.restrictedActivity = .established ∨ r.repatriation = .established) := by
  simp [art64p1Model, foreignerReconsideration, FactStatus.and_eq_established_iff, or_established]

theorem foreignerReconsideration_final (r : ReconsiderationRecord) :
    (art64p1Model.expected r).finalDecisionIfReconsidered =
      (art64p1Model.expected r).mayApply := by
  rfl

/-- 其他境外人员仅对遣送出境措施不服时，适用第64条第1款复议终局规定。 -/
@[legal_model] def otherOverseasReconsideration (r : ReconsiderationRecord) : ReconsiderationRoute :=
  let available := r.otherOverseas.and r.repatriation
  { mayApply := available
    finalDecisionIfReconsidered := available }

@[legal_model] def art64p2Model : LegalModel (ReconsiderationRecord → ReconsiderationRoute) :=
  ⟨{ source := art64p2
     methods := [.literal, .systematic]
     supporting := [⟨art64p1, .relatedProvision, "第64条第2款明定适用前款规定。"⟩]
     conclusion := "其他境外人员对遣送出境措施不服申请行政复议的，适用前款终局规定；其他三类措施不在本款范围。"
     scopeNote := "只核第2款主体与遣送出境措施的衔接；不判断“其他境外人员”的具体身份类别，也不展开复议程序。"
     externalFacts := ["其他境外人员身份、遣送出境措施及是否不服该措施。"] },
   otherOverseasReconsideration⟩

/-- 其他境外人员不在本款扩及继续盘问、拘留审查或限制活动范围。 -/
theorem otherOverseasReconsideration_iff (r : ReconsiderationRecord) :
    (art64p2Model.expected r).mayApply = .established ↔
      r.otherOverseas = .established ∧ r.repatriation = .established := by
  simp [art64p2Model, otherOverseasReconsideration, FactStatus.and_eq_established_iff]

theorem otherOverseasReconsideration_final (r : ReconsiderationRecord) :
    (art64p2Model.expected r).finalDecisionIfReconsidered =
      (art64p2Model.expected r).mayApply := by
  rfl

/-! ## 合成回归：改变单一事实检查临界点、未定状态与主体范围 -/

example :
    let r : DetentionReview :=
      { foreigner := .established
        illegalExitEntry := .established
        assistingIllegalExitEntry := .negated
        illegalStayOrEmployment := .negated
        nationalSecurityOrCrime := .negated
        onSiteQuestioned := .established
        continuedInquiryConducted := .negated
        suspicionNotExcluded := .established
        furtherInvestigationNeeded := .established
        decisionShown := .established
        hoursUntilQuestion := some 24
        shouldRelease := .negated
        releasedImmediately := .negated
        complexCase := .negated
        extensionApproved := .negated
        identityKnownAtDetention := .established
        daysSinceDetention := 30
        daysSinceIdentityAscertained := none }
    art60p1Model.expected r = .established ∧
    (art60p2Model.expected r).inquiryWithin24Hours = .established ∧
    (art60p3Model.expected r).withinLimit = .established ∧
    art60p1Model.expected { r with furtherInvestigationNeeded := .undetermined } = .undetermined ∧
    (art60p2Model.expected { r with hoursUntilQuestion := some 25 }).inquiryWithin24Hours = .negated ∧
    (art60p2Model.expected { r with shouldRelease := .established, releasedImmediately := .negated }).releaseCompliance = .negated ∧
    (art60p3Model.expected { r with daysSinceDetention := 31 }).withinLimit = .negated := by decide

example :
    let r : RestrictionRecord :=
      { foreigner := .established
        seriousIllness := .negated
        pregnantOrNursing := .established
        underSixteenOrOverSeventy := .negated
        otherUnsuitable := .negated
        acceptedReview := .established
        leftRestrictedArea := .negated
        leaveApproved := .negated
        identityKnownAtStart := .established
        daysSinceRestriction := 60
        daysSinceIdentityAscertained := none }
    (art61p1Model.expected r).mayRestrict = .established ∧
    (art61p2Model.expected r).areaCompliance = .established ∧
    (art61p2Model.expected r).withinLimit = .established ∧
    (art61p1Model.expected { r with foreigner := .negated }).mayRestrict = .negated ∧
    (art61p2Model.expected { r with leftRestrictedArea := .established, leaveApproved := .negated }).areaCompliance = .negated ∧
    (art61p2Model.expected { r with daysSinceRestriction := 61 }).withinLimit = .negated := by decide

example :
    let r : CustodyRecord :=
      { detainedForReview := .negated
        repatriationDecided := .established
        cannotExecuteImmediately := .established
        inDetentionCenter := .established
        inRepatriationFacility := .negated
        daysHeld := 90
        reviewConducted := .negated }
    art63PlaceModel.expected r = .established ∧
    (art63TermsModel.expected r).maxDaysStated = none ∧
    art63PlaceModel.expected { r with inDetentionCenter := .negated } = .negated ∧
    art63PlaceModel.expected { r with cannotExecuteImmediately := .negated } = .negated := by decide

example :
    let r : ReconsiderationRecord :=
      { foreigner := .established
        otherOverseas := .negated
        continuedInquiry := .negated
        detentionReview := .established
        restrictedActivity := .negated
        repatriation := .negated }
    (art64p1Model.expected r).mayApply = .established ∧
    (art64p1Model.expected r).finalDecisionIfReconsidered = .established ∧
    (art64p2Model.expected r).mayApply = .negated ∧
    (art64p1Model.expected { r with detentionReview := .negated, repatriation := .established }).mayApply = .established := by decide

example :
    let r : ReconsiderationRecord :=
      { foreigner := .negated
        otherOverseas := .established
        continuedInquiry := .established
        detentionReview := .negated
        restrictedActivity := .negated
        repatriation := .established }
    (art64p1Model.expected r).mayApply = .negated ∧
    (art64p2Model.expected r).mayApply = .established := by decide

example :
    (art62p3Model.expected .established 1 0).active = .established ∧
    (art62p3Model.expected .established 1 1).active = .negated ∧
    (art62p3Model.expected .established 5 4).active = .established ∧
    (art62p3Model.expected .established 5 5).active = .negated ∧
    (art62p3Model.expected .established 6 0).active = .negated := by decide

example :
    let r : DetentionReview :=
      { foreigner := .established
        illegalExitEntry := .established
        assistingIllegalExitEntry := .negated
        illegalStayOrEmployment := .negated
        nationalSecurityOrCrime := .negated
        onSiteQuestioned := .established
        continuedInquiryConducted := .negated
        suspicionNotExcluded := .established
        furtherInvestigationNeeded := .established
        decisionShown := .established
        hoursUntilQuestion := some 24
        shouldRelease := .negated
        releasedImmediately := .negated
        complexCase := .established
        extensionApproved := .undetermined
        identityKnownAtDetention := .established
        daysSinceDetention := 61
        daysSinceIdentityAscertained := none }
    (art60p3Model.expected r).withinLimit = .negated ∧
    (art60p3Model.expected { r with daysSinceDetention := 60 }).withinLimit = .undetermined ∧
    (art60p3Model.expected { r with daysSinceDetention := 31 }).withinLimit = .undetermined ∧
    (art60p3Model.expected { r with daysSinceDetention := 30 }).withinLimit = .established := by decide

end CnLaw.Semantics.EntryExit
