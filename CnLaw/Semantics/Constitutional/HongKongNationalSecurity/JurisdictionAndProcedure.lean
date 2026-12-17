import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《香港特别行政区维护国家安全法》效力范围、两级管辖划分与特别程序规则

- 正式法名：《中华人民共和国香港特别行政区维护国家安全法》（全国目录 `cn_02_047`）
- 版本与生效：2020 年 6 月 30 日第十三届全国人民代表大会常务委员会第二十次会议通过，同日公布施行
  （官方全文见中国人大网 `http://www.npc.gov.cn/npc/c2/c30834/202007/t20200701_306793.html`；
  香港特别行政区政府刊宪《2020年全国性法律公布》2020年第136号法律公告，于 2020 年 6 月 30 日 23 时起施行）
- 已建模条款：第 36–42、44、46–47、55–57、62、66 条
- 阅读导航：
  1. 时间与空间/属人/保护效力范围（第 36–39、66 条）及第 38 条境外组织文义空白分歧
  2. 两级管辖划分、三机关分工与程序法适用（第 40、41 条第 1 款、第 55–57、62 条）
  3. 香港特区管辖下的检控同意、公开审判、保释门槛、指定法官、三人无陪审团审判庭与行政长官证明书（第 41 条第 2/4 款、第 42 条第 2 款、第 44、46、47 条）
  4. 全称性质定理、反隐藏冲突分歧定理与匿名临界回归样例
- 共用计算口径与边界：
  - 日期采用公历 `YYYYMMDD` 整数（`effectiveDay = 20200630`）；2020-06-30 当日 23 时前后的日内时点须外部核定，不将当日全天静默等同于施行后。
  - 所有需外部认定的事实与法律评价均以 `CnLaw.Organization.FactStatus` 表达，未知保持 `.undetermined`，绝不静默塌缩为布尔否定或肯定。
  - 本模块仅刻画上述条文的法定条件与法律后果边界，不替代对具体罪行构成要件（第三章第一至四节）、香港本地刑事诉讼程序细则或个案事实的司法认定。
-/

namespace CnLaw.Semantics.Constitutional.HongKongNationalSecurity.JurisdictionAndProcedure

open CnLaw CnLaw.Organization

/-! ## 一、效力范围（第 36–39、66 条） -/

/-- 第 66 条及施行公告确定的公布施行日期（`YYYYMMDD` = 20200630）。
香港特区政府刊宪精确生效时刻为 2020 年 6 月 30 日 23 时，当日行为须另核精确时点。 -/
@[legal_model] def effectiveDay : Nat := 20200630

@[legal_source] def sourceArt66 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 66, "1"⟩
  quotation := "本法自公布之日起施行。"

@[legal_model] def effectiveDayModel : LegalModel Nat :=
  ⟨{ source := sourceArt66
     methods := [.literal, .historical]
     conclusion := "本法于 2020 年 6 月 30 日公布施行。"
     scopeNote := "日期锚点精确到日；2020 年 6 月 30 日当日 23 时前的日内边界须结合香港刊宪时刻外部核定。"
     assumptions := ["采用公历 YYYYMMDD 整数表示日期，20200630 对应 2020 年 6 月 30 日。"] },
   effectiveDay⟩

/-- 第 39 条时间效力判定（不溯及既往）。
- `actDay = none`：行为日期未核定，保持 `.undetermined`。
- `actDay < 20200630`：施行前的行为，明确排除适用（`.negated`）。
- `actDay = 20200630`：取决于是否已核定行为发生在当日 23 时刊宪生效之时或之后。
- `actDay > 20200630`：施行以后的行为，时间效力成立（`.established`）。 -/
@[legal_model] def temporalScope (actDay : Option Nat) (onEffectiveDayAtOrAfter2300 : FactStatus) : FactStatus :=
  match actDay with
  | none => .undetermined
  | some d =>
      if d < effectiveDay then .negated
      else if d == effectiveDay then onEffectiveDayAtOrAfter2300
      else .established

@[legal_source] def sourceArt39 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 39, "1"⟩
  quotation := "本法施行以后的行为，适用本法定罪处刑。"

@[legal_model] def temporalScopeModel : LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt39
     methods := [.literal, .systematic]
     conclusion := "仅本法施行以后的行为适用本法定罪处刑，施行前行为不溯及既往；施行当日须核定 23 时生效时点。"
     scopeNote := "仅判定单次行为日的时间边界；跨越 2020 年 6 月 30 日 23 时的持续行为或施行前行为但结果发生在施行后的情形须另行法学认定。"
     supporting := [⟨sourceArt66, .relatedProvision, "第 66 条确定公布施行日为 2020 年 6 月 30 日。"⟩]
     externalFacts := ["行为发生的实际公历日期及 2020 年 6 月 30 日当日具体时刻。"] },
   temporalScope⟩

/-- 第 37、38 条域外效力涉及的行为主体类别。
`nonHkEntity` 为两条款未明列的境外法人或非法人组织，作为辅助分类保留以显性刻画文义空白，不静默归入已明列类别。 -/
@[legal_model, legal_non_action] inductive ActorCategory where
  | hkPermanentResident
  | hkEntity
  | nonHkPermanentResident
  | nonHkEntity
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第37、38条未明列在香港特区以外成立的法人或非法人组织，保留以刻画文义空白与解释分歧"] ActorCategory.nonHkEntity

@[legal_source] def sourceArt37 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 37, "1"⟩
  quotation := "香港特别行政区永久性居民或者在香港特别行政区成立的公司、团体等法人或者非法人组织在香港特别行政区以外实施本法规定的犯罪的，适用本法。"

@[legal_source] def sourceArt38 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 38, "1"⟩
  quotation := "不具有香港特别行政区永久性居民身份的人在香港特别行政区以外针对香港特别行政区实施本法规定的犯罪的，适用本法。"

@[legal_model] def listedExtraterritorialActors : LegalModel (List ActorCategory) :=
  ⟨{ source := sourceArt37
     methods := [.literal]
     conclusion := "第 37、38 条明列的三类域外主体为香港特区永久性居民、在港成立的法人或非法人组织、以及不具有香港特区永久性居民身份的人。"
     scopeNote := "不包含两条款未明列的在香港特区以外成立的法人或非法人组织；该类主体是否纳入第 38 条之“人”属于解释问题。"
     supporting := [⟨sourceArt38, .relatedProvision, "第 38 条明列不具有香港特别行政区永久性居民身份的人。"⟩] },
   [.hkPermanentResident, .hkEntity, .nonHkPermanentResident]⟩

@[legal_model] def listedExtraterritorialActorsMapping : LegalModel.EnumerationMapping listedExtraterritorialActors :=
  { entries := [
      ("香港特别行政区永久性居民", [.hkPermanentResident]),
      ("在香港特别行政区成立的公司、团体等法人或者非法人组织", [.hkEntity]),
      ("不具有香港特别行政区永久性居民身份的人", [.nonHkPermanentResident])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 36–39 条效力范围判定所需的外部核定事实记录。 -/
@[legal_model] structure ScopeFacts where
  actor : Option ActorCategory
  actDay : Option Nat
  onEffectiveDayAtOrAfter2300 : FactStatus
  actInHK : FactStatus
  resultInHK : FactStatus
  onHkRegisteredVesselOrAircraft : FactStatus
  targetedAtHK : FactStatus
  deriving DecidableEq, Repr

@[legal_source] def sourceArt36p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 36, "1"⟩
  quotation := "任何人在香港特别行政区内实施本法规定的犯罪的，适用本法。犯罪的行为或者结果有一项发生在香港特别行政区内的，就认为是在香港特别行政区内犯罪。"

@[legal_source] def sourceArt36p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 36, "2"⟩
  quotation := "在香港特别行政区注册的船舶或者航空器内实施本法规定的犯罪的，也适用本法。"

/-- 第 36 条属地与登记船舶/航空器效力：行为在港、结果在港、或在港注册船舶/航空器内三者满足其一即成立。 -/
@[legal_model] def territorialApplicable (f : ScopeFacts) : FactStatus :=
  (f.actInHK.or f.resultInHK).or f.onHkRegisteredVesselOrAircraft

@[legal_model] def territorialApplicableModel : LegalModel (ScopeFacts → FactStatus) :=
  ⟨{ source := sourceArt36p1
     methods := [.literal]
     conclusion := "犯罪行为或结果有一项发生在香港特区内，或在港注册的船舶、航空器内实施的，属地/旗国效力成立，不区分行为人身份。"
     scopeNote := "仅判定空间连接点，仍须满足第 39 条时间效力及具体罪行构成要件。"
     supporting := [⟨sourceArt36p2, .relatedProvision, "第 36 条第 2 款将在港注册船舶或航空器内犯罪纳入适用范围。"⟩]
     externalFacts := ["犯罪行为地、结果地以及船舶或航空器注册地事实。"] },
   territorialApplicable⟩

/-- 第 37、38 条域外效力（在港外实施且无属地连接点时）：
- 香港永久性居民或在港成立组织（第 37 条）：直接成立，不要求“针对香港特别行政区”。
- 非永久性居民自然人（第 38 条）：须“针对香港特别行政区”成立。
- 境外成立的法人或非法人组织（`nonHkEntity`）：两条款均未明文覆盖，遵循反隐藏冲突铁律保持 `.undetermined`，交由法学复核区分解释分支。 -/
@[legal_model] def extraterritorialApplicable (f : ScopeFacts) : FactStatus :=
  match f.actor with
  | none => .undetermined
  | some .hkPermanentResident | some .hkEntity => .established
  | some .nonHkPermanentResident => f.targetedAtHK
  | some .nonHkEntity => .undetermined

@[legal_model] def extraterritorialApplicableModel : LegalModel (ScopeFacts → FactStatus) :=
  ⟨{ source := sourceArt37
     methods := [.literal, .systematic]
     conclusion := "第 37 条对香港永久性居民与在港成立组织实行无对象限定的属人管辖；第 38 条对非永久性居民实行以“针对香港特别行政区”为前提的保护管辖；对境外成立组织保持未决。"
     scopeNote := "未对第 38 条“人”是否涵摄境外法人或非法人组织作单边确定化；需与第 29 条第 3 款、第 31 条结合复核。"
     supporting := [⟨sourceArt38, .relatedProvision, "第 38 条要求非永久性居民在港外针对香港特区实施犯罪。"⟩]
     externalFacts := ["行为人居民身份或组织成立地，以及行为是否针对香港特别行政区。"] },
   extraterritorialApplicable⟩

/-- 针对第 38 条境外法人/非法人组织的两条候选解释（研究对照，不替代现行法定结论）：
- 严格文义读法（`literalNonHkEntityReading`）：第 37 条明文区分“居民”与“公司、团体等法人或者非法人组织”，第 38 条仅言“不具有香港特别行政区永久性居民身份的人”，故境外组织不落入第 38 条（`.negated`）。
- 体系目的读法（`systematicNonHkEntityReading`）：结合第 31 条单位犯罪及第 29 条第 3 款境外机构/组织共同犯罪，将第 38 条之“人”体系解释为包含境外组织，在针对香港特区时适用（`f.targetedAtHK`）。 -/
@[legal_model] def literalNonHkEntityReading (f : ScopeFacts) : FactStatus :=
  match f.actor with
  | some .nonHkEntity => .negated
  | _ => extraterritorialApplicable f

@[legal_model] def systematicNonHkEntityReading (f : ScopeFacts) : FactStatus :=
  match f.actor with
  | some .nonHkEntity => f.targetedAtHK
  | _ => extraterritorialApplicable f

@[legal_source] def sourceArt31p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 31, "1"⟩
  quotation := "公司、团体等法人或者非法人组织实施本法规定的犯罪的，对该组织判处罚金。"

@[legal_model] def literalNonHkEntityReadingModel : LegalModel (ScopeFacts → FactStatus) :=
  ⟨{ source := sourceArt38
     methods := [.literal]
     conclusion := "严格对比第 37 条与第 38 条措辞的候选解释：第 38 条未列境外法人或非法人组织，故不适用。"
     scopeNote := "竞争性学理/文义候选解释，仅用于展示解释分歧，不作为有权解释结论。"
     supporting := [⟨sourceArt37, .relatedProvision, "第 37 条显性并列自然人与在港成立组织，与第 38 条措辞形成对照。"⟩] },
   literalNonHkEntityReading⟩

@[legal_model] def systematicNonHkEntityReadingModel : LegalModel (ScopeFacts → FactStatus) :=
  ⟨{ source := sourceArt38
     methods := [.systematic, .purposive]
     conclusion := "体系解释候选方案：结合第 31 条法人及非法人组织刑事责任，第 38 条之“人”在针对香港特区时涵盖境外组织。"
     scopeNote := "竞争性体系候选解释，仅用于展示解释分歧，不作为有权解释结论。"
     supporting := [⟨sourceArt31p1, .relatedProvision, "第 31 条第 1 款确立公司、团体等法人或者非法人组织的犯罪主体地位。"⟩] },
   systematicNonHkEntityReading⟩

/-- 本法整体效力范围（第 36–39 条合取）：须同时满足第 39 条时间效力，以及第 36 条属地/旗国效力或第 37–38 条域外效力之一。 -/
@[legal_model] def lawApplicable (f : ScopeFacts) : FactStatus :=
  (temporalScope f.actDay f.onEffectiveDayAtOrAfter2300).and
    ((territorialApplicable f).or (extraterritorialApplicable f))

@[legal_model] def lawApplicableModel : LegalModel (ScopeFacts → FactStatus) :=
  ⟨{ source := sourceArt36p1
     methods := [.systematic]
     conclusion := "综合第 36–39 条，本法适用于施行以后且满足属地/登记地连接点或域外属人/保护连接点的危害国家安全犯罪行为。"
     scopeNote := "仅判定空间与时间效力范围；具体案件的管辖归属由第 40、55 条另行决定。"
     supporting := [
       ⟨sourceArt36p2, .relatedProvision, "在港注册船舶或航空器内犯罪。"⟩,
       ⟨sourceArt37, .relatedProvision, "属人域外效力。"⟩,
       ⟨sourceArt38, .relatedProvision, "保护性域外效力。"⟩,
       ⟨sourceArt39, .relatedProvision, "时间效力不溯及既往。"⟩
     ] },
   lawApplicable⟩

/-! ## 二、两级管辖划分、三机关分工与程序法适用（第 40、41 条第 1 款、第 55–57、62 条） -/

/-- 第 55 条触发驻港国安公署管辖的三项明列实质情形。 -/
@[legal_model, legal_non_action] inductive Art55Trigger where
  | foreignInterferenceDifficulty
  | unableToEnforceEffectively
  | majorImminentThreat
  deriving DecidableEq, Repr

/-- 第 55 条有权提出由公署行使管辖权的两类明列主体。 -/
@[legal_model, legal_non_action] inductive Art55Proposer where
  | hksarGovernment
  | osns
  deriving DecidableEq, Repr

@[legal_source] def sourceArt55 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 55, "1"⟩
  quotation := "有以下情形之一的，经香港特别行政区政府或者驻香港特别行政区维护国家安全公署提出，并报中央人民政府批准，由驻香港特别行政区维护国家安全公署对本法规定的危害国家安全犯罪案件行使管辖权：\n（一）案件涉及外国或者境外势力介入的复杂情况，香港特别行政区管辖确有困难的；\n（二）出现香港特别行政区政府无法有效执行本法的严重情况的；\n（三）出现国家安全面临重大现实威胁的情况的。"

@[legal_model] def art55TriggersList : LegalModel (List Art55Trigger) :=
  ⟨{ source := sourceArt55
     methods := [.literal]
     conclusion := "第 55 条明列三项实质情形，满足其一即达到实质触发条件。"
     scopeNote := "仅实质情形清单，仍须配合提出主体与中央人民政府批准程序要件。" },
   [.foreignInterferenceDifficulty, .unableToEnforceEffectively, .majorImminentThreat]⟩

@[legal_model] def art55TriggersMapping : LegalModel.EnumerationMapping art55TriggersList :=
  { entries := [
      ("案件涉及外国或者境外势力介入的复杂情况，香港特别行政区管辖确有困难的", [.foreignInterferenceDifficulty]),
      ("出现香港特别行政区政府无法有效执行本法的严重情况的", [.unableToEnforceEffectively]),
      ("出现国家安全面临重大现实威胁的情况的", [.majorImminentThreat])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art55ProposersList : LegalModel (List Art55Proposer) :=
  ⟨{ source := sourceArt55
     methods := [.literal]
     conclusion := "第 55 条明列香港特别行政区政府与驻港国安公署为两类有权提出主体。"
     scopeNote := "两主体任一提出即可，但均须报中央人民政府批准。" },
   [.hksarGovernment, .osns]⟩

@[legal_model] def art55ProposersMapping : LegalModel.EnumerationMapping art55ProposersList :=
  { entries := [
      ("香港特别行政区政府", [.hksarGovernment]),
      ("驻香港特别行政区维护国家安全公署", [.osns])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 40、55 条确定的两级案件管辖归属。 -/
@[legal_model, legal_non_action] inductive JurisdictionTier where
  | hksar
  | osns
  deriving DecidableEq, Repr

@[legal_source] def sourceArt40 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 40, "1"⟩
  quotation := "香港特别行政区对本法规定的犯罪案件行使管辖权，但本法第五十五条规定的情形除外。"

@[legal_model] def jurisdictionTiersList : LegalModel (List JurisdictionTier) :=
  ⟨{ source := sourceArt40
     methods := [.literal, .systematic]
     conclusion := "本法规定的犯罪案件原则由香港特别行政区管辖，第 55 条情形除外由驻港国安公署行使管辖权。"
     scopeNote := "仅两级管辖归属，不决定香港特区内部各级法院的级别管辖。"
     supporting := [⟨sourceArt55, .relatedProvision, "第 55 条规定驻港国安公署行使管辖权的例外情形。"⟩] },
   [.hksar, .osns]⟩

@[legal_model] def jurisdictionTiersMapping : LegalModel.EnumerationMapping jurisdictionTiersList :=
  { entries := [
      ("香港特别行政区", [.hksar]),
      ("驻香港特别行政区维护国家安全公署", [.osns])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 55 条管辖触发所需的实质与程序事实。 -/
@[legal_model] structure JurisdictionFacts where
  foreignInterferenceDifficulty : FactStatus
  unableToEnforceEffectively : FactStatus
  majorImminentThreat : FactStatus
  proposedByHksarGov : FactStatus
  proposedByOsns : FactStatus
  approvedByCentralGov : FactStatus
  deriving DecidableEq, Repr

/-- 第 55 条驻港国安公署管辖激活判定：
三项实质情形（析取） ∧ 两类主体提出（析取） ∧ 中央人民政府批准。 -/
@[legal_model] def art55Activated (j : JurisdictionFacts) : FactStatus :=
  let substantive := (j.foreignInterferenceDifficulty.or j.unableToEnforceEffectively).or j.majorImminentThreat
  let proposed := j.proposedByHksarGov.or j.proposedByOsns
  FactStatus.all [substantive, proposed, j.approvedByCentralGov]

@[legal_model] def art55ActivatedModel : LegalModel (JurisdictionFacts → FactStatus) :=
  ⟨{ source := sourceArt55
     methods := [.literal]
     conclusion := "驻港国安公署管辖须同时具备三项实质情形之一、港府或公署提出、以及中央人民政府批准。"
     scopeNote := "任一要件否定即不激活；任一要件未核定且未形成否定时保持未决。"
     externalFacts := ["三项实质情形是否成立、港府或公署是否提出、中央人民政府是否批准。"] },
   art55Activated⟩

/-- 第 40、55 条综合管辖归属：第 55 条激活归公署，明确未激活归香港特区，未决返回 `none`。 -/
@[legal_model] def caseJurisdiction (j : JurisdictionFacts) : Option JurisdictionTier :=
  match art55Activated j with
  | .established => some .osns
  | .negated => some .hksar
  | .undetermined => none

@[legal_model] def caseJurisdictionModel : LegalModel (JurisdictionFacts → Option JurisdictionTier) :=
  ⟨{ source := sourceArt40
     methods := [.literal, .systematic]
     conclusion := "第 55 条要件全部成立时由驻港国安公署管辖，明确不具备第 55 条情形时由香港特区管辖，事实未决时不静默推定。"
     scopeNote := "以本法对涉案行为具有效力范围为前提。"
     supporting := [⟨sourceArt55, .relatedProvision, "第 55 条构成第 40 条但书的唯一法定例外。"⟩] },
   caseJurisdiction⟩

/-- 第 56 条公署管辖下的三个诉讼职能阶段。 -/
@[legal_model, legal_non_action] inductive Art56Stage where
  | investigation
  | prosecution
  | trial
  deriving DecidableEq, Repr

/-- 第 56 条公署管辖下的三类法定办案机关。 -/
@[legal_model, legal_non_action] inductive Art56Authority where
  | osns
  | sppDesignatedProcuratorate
  | spcDesignatedCourt
  deriving DecidableEq, Repr

@[legal_source] def sourceArt56 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 56, "1"⟩
  quotation := "根据本法第五十五条规定管辖有关危害国家安全犯罪案件时，由驻香港特别行政区维护国家安全公署负责立案侦查，最高人民检察院指定有关检察机关行使检察权，最高人民法院指定有关法院行使审判权。"

@[legal_model] def art56StagesList : LegalModel (List Art56Stage) :=
  ⟨{ source := sourceArt56
     methods := [.literal]
     conclusion := "第 56 条区分立案侦查、行使检察权与行使审判权三个阶段。"
     scopeNote := "仅适用于依据第 55 条管辖的案件。" },
   [.investigation, .prosecution, .trial]⟩

@[legal_model] def art56StagesMapping : LegalModel.EnumerationMapping art56StagesList :=
  { entries := [
      ("立案侦查", [.investigation]),
      ("行使检察权", [.prosecution]),
      ("行使审判权", [.trial])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art56AuthoritiesList : LegalModel (List Art56Authority) :=
  ⟨{ source := sourceArt56
     methods := [.literal]
     conclusion := "第 56 条明列公署、最高检指定有关检察机关与最高法指定有关法院三类办案机关。"
     scopeNote := "具体被指定的内地检察机关和法院由最高检、最高法个案指定。" },
   [.osns, .sppDesignatedProcuratorate, .spcDesignatedCourt]⟩

@[legal_model] def art56AuthoritiesMapping : LegalModel.EnumerationMapping art56AuthoritiesList :=
  { entries := [
      ("驻香港特别行政区维护国家安全公署", [.osns]),
      ("最高人民检察院指定有关检察机关", [.sppDesignatedProcuratorate]),
      ("最高人民法院指定有关法院", [.spcDesignatedCourt])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 56 条各诉讼阶段对应的法定办案机关。 -/
@[legal_model] def art56CompetentAuthority : Art56Stage → Art56Authority
  | .investigation => .osns
  | .prosecution => .sppDesignatedProcuratorate
  | .trial => .spcDesignatedCourt

@[legal_model] def art56CompetentAuthorityModel : LegalModel (Art56Stage → Art56Authority) :=
  ⟨{ source := sourceArt56
     methods := [.literal]
     conclusion := "公署负责立案侦查，最高检指定检察机关行使检察权，最高法指定法院行使审判权。"
     scopeNote := "仅在依据第 55 条行使管辖权时适用。" },
   art56CompetentAuthority⟩

/-- 第 41 条第 1 款与第 57 条第 1 款区分的两套诉讼程序法体系。 -/
@[legal_model, legal_non_action] inductive ProceduralLawRegime where
  | nslAndHkLocalLaw
  | prcCriminalProcedureLaw
  deriving DecidableEq, Repr

@[legal_source] def sourceArt41p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 41, "1"⟩
  quotation := "香港特别行政区管辖危害国家安全犯罪案件的立案侦查、检控、审判和刑罚的执行等诉讼程序事宜，适用本法和香港特别行政区本地法律。"

@[legal_source] def sourceArt57p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 57, "1"⟩
  quotation := "根据本法第五十五条规定管辖案件的立案侦查、审查起诉、审判和刑罚的执行等诉讼程序事宜，适用《中华人民共和国刑事诉讼法》等相关法律的规定。"

@[legal_model] def proceduralLawRegimesList : LegalModel (List ProceduralLawRegime) :=
  ⟨{ source := sourceArt41p1
     methods := [.literal, .systematic]
     conclusion := "香港特区管辖案件适用本法和香港本地法律；第 55 条管辖案件适用《中华人民共和国刑事诉讼法》等相关法律。"
     scopeNote := "仅区分两套程序法体系，不穷举相关法律细则。"
     supporting := [⟨sourceArt57p1, .relatedProvision, "第 57 条第 1 款规定第 55 条管辖案件适用《中华人民共和国刑事诉讼法》等相关法律。"⟩] },
   [.nslAndHkLocalLaw, .prcCriminalProcedureLaw]⟩

@[legal_model] def proceduralLawRegimesMapping : LegalModel.EnumerationMapping proceduralLawRegimesList :=
  { entries := [
      ("本法和香港特别行政区本地法律", [.nslAndHkLocalLaw]),
      ("《中华人民共和国刑事诉讼法》等相关法律", [.prcCriminalProcedureLaw])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 按管辖归属确定适用的诉讼程序法体系；管辖未决时不静默择法。 -/
@[legal_model] def applicableProceduralLaw : Option JurisdictionTier → Option ProceduralLawRegime
  | some .hksar => some .nslAndHkLocalLaw
  | some .osns => some .prcCriminalProcedureLaw
  | none => none

@[legal_model] def applicableProceduralLawModel : LegalModel (Option JurisdictionTier → Option ProceduralLawRegime) :=
  ⟨{ source := sourceArt57p1
     methods := [.literal, .systematic]
     conclusion := "香港特区管辖对应本法及香港本地法律，公署管辖对应刑事诉讼法等相关法律，管辖未决时程序法亦未决。"
     scopeNote := "香港特区管辖下本地法律与本法不一致时，另受第 62 条优先规则约束。"
     supporting := [⟨sourceArt41p1, .relatedProvision, "第 41 条第 1 款规定香港特区管辖案件的程序法适用。"⟩] },
   applicableProceduralLaw⟩

@[legal_source] def sourceArt62 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 62, "1"⟩
  quotation := "香港特别行政区本地法律规定与本法不一致的，适用本法规定。"

/-- 第 62 条规范冲突解决规则：当核定香港本地法律规定与本法不一致时，优先适用本法规定。 -/
@[legal_model] def nslPrevailsOverLocal (localConflictsWithNsl : FactStatus) : FactStatus :=
  localConflictsWithNsl

@[legal_model] def nslPrevailsOverLocalModel : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := sourceArt62
     methods := [.literal]
     conclusion := "香港特区本地法律规定与本法不一致时，适用本法规定；不存在不一致时本地法律继续并行适用。"
     scopeNote := "仅表达冲突优先规则，具体条文是否构成“不一致”须经法学解释与司法认定。"
     externalFacts := ["特定香港本地法律条文与本法规定是否存在不一致。"] },
   nslPrevailsOverLocal⟩

/-! ## 三、香港特区管辖下的特别程序边界（第 41 条第 2/4 款、第 42 条第 2 款、第 44、46、47 条） -/

/-- 第 41 条第 2 款明列的审前检控与强制/保释行为。 -/
@[legal_model, legal_action] inductive PreTrialStep where
  | initiateProsecution
  | arrestSuspect
  | detainSuspect
  | applyForBail
  deriving DecidableEq, Repr

@[legal_source] def sourceArt41p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 41, "2"⟩
  quotation := "未经律政司长书面同意，任何人不得就危害国家安全犯罪案件提出检控。但该规定不影响就有关犯罪依法逮捕犯罪嫌疑人并将其羁押，也不影响该等犯罪嫌疑人申请保释。"

@[legal_model] def preTrialStepsList : LegalModel (List PreTrialStep) :=
  ⟨{ source := sourceArt41p2
     methods := [.literal]
     conclusion := "第 41 条第 2 款区分须律政司长书面同意的提出检控，与不受该限制影响的依法逮捕、羁押及申请保释。"
     scopeNote := "仅限该款明列的四项审前行为。" },
   [.initiateProsecution, .arrestSuspect, .detainSuspect, .applyForBail]⟩

@[legal_model] def preTrialStepsMapping : LegalModel.EnumerationMapping preTrialStepsList :=
  { entries := [
      ("提出检控", [.initiateProsecution]),
      ("依法逮捕犯罪嫌疑人", [.arrestSuspect]),
      ("羁押", [.detainSuspect]),
      ("申请保释", [.applyForBail])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 41 条第 2 款检控同意门槛：
仅“提出检控”受律政司长书面同意约束；逮捕、羁押与申请保释不因缺少律政司长书面同意而受阻。 -/
@[legal_model] def preTrialStepNotBarredByArt41p2 (step : PreTrialStep) (sjWrittenConsent : FactStatus) : FactStatus :=
  match step with
  | .initiateProsecution => sjWrittenConsent
  | .arrestSuspect | .detainSuspect | .applyForBail => .established

@[legal_model] def preTrialStepNotBarredModel : LegalModel (PreTrialStep → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt41p2
     methods := [.literal]
     conclusion := "提出检控必须取得律政司长书面同意；缺少该书面同意不阻断依法逮捕、羁押或犯罪嫌疑人申请保释。"
     scopeNote := "“不受第 41 条第 2 款阻断”不等于当然满足逮捕、羁押或批准保释的其他实体与程序要件（如第 42 条第 2 款）。"
     externalFacts := ["律政司长是否已作出书面同意。"] },
   preTrialStepNotBarredByArt41p2⟩

@[legal_model] def preTrialStepActionConcepts : LegalModel (PreTrialStep → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  LegalModel.mk preTrialStepsList.reading
    (fun
      | .initiateProsecution => [.file]
      | .arrestSuspect => [.takeMeasure]
      | .detainSuspect => [.takeMeasure]
      | .applyForBail => [.request])

/-- 第 41 条第 4 款明列的事项（涉及事项本身不足以限制旁听，`otherCircumstance` 承接“等”字）。 -/
@[legal_model, legal_non_action] inductive ClosedTrialGround where
  | stateSecret
  | publicOrder
  deriving DecidableEq, Repr

@[legal_source] def sourceArt41p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 41, "4"⟩
  quotation := "审判应当公开进行。因为涉及国家秘密、公共秩序等情形不宜公开审理的，禁止新闻界和公众旁听全部或者一部分审理程序，但判决结果应当一律公开宣布。"

@[legal_model] def closedTrialGroundsList : LegalModel (List ClosedTrialGround) :=
  ⟨{ source := sourceArt41p4
     methods := [.literal]
     conclusion := "第 41 条第 4 款明列国家秘密与公共秩序两项事项，同时以“等”字保留其他法定情形。"
     scopeNote := "明列两项不穷尽“等”字范围，故审理公开判定另保留其他情形输入，是否因此不宜公开另行核定。" },
   [.stateSecret, .publicOrder]⟩

@[legal_model] def closedTrialGroundsMapping : LegalModel.EnumerationMapping closedTrialGroundsList :=
  { entries := [
      ("国家秘密", [.stateSecret]),
      ("公共秩序", [.publicOrder])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 41 条第 4 款：涉及相关情形且因此不宜公开，才限制旁听。任一要件已否定则仍应公开，否则未核定时保留未决。 -/
@[legal_model] def hearingPublic (stateSecret publicOrder otherCircumstance unsuitableBecauseOfThem : FactStatus) : FactStatus :=
  (((stateSecret.or publicOrder).or otherCircumstance).and unsuitableBecauseOfThem).not

/-- 第 41 条第 4 款判决结果公开宣布底线：不论审理过程是否公开，判决结果均应当一律公开宣布。 -/
@[legal_model] def judgmentPubliclyPronounced (stateSecret publicOrder otherCircumstance : FactStatus) : FactStatus :=
  let _ := (stateSecret, publicOrder, otherCircumstance)
  .established

@[legal_model] def hearingPublicModel : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt41p4
     methods := [.literal]
     conclusion := "原则公开审理；因涉及国家秘密、公共秩序等情形而不宜公开审理时，禁止旁听全部或部分审理程序。"
     scopeNote := "仅判定审理过程是否受不公开例外影响，不区分禁止全部或部分旁听的裁量幅度。"
     externalFacts := ["案件是否涉及国家秘密、公共秩序或其他相关情形。", "是否因所涉情形不宜公开审理。"] },
   hearingPublic⟩

@[legal_model] def judgmentPubliclyPronouncedModel : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt41p4
     methods := [.literal]
     conclusion := "即使依法禁止旁听全部或部分审理程序，判决结果仍应当一律公开宣布。"
     scopeNote := "不可克减的公开宣判底线，独立于审理过程是否公开。" },
   judgmentPubliclyPronounced⟩

@[legal_source] def sourceArt42p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 42, "2"⟩
  quotation := "对犯罪嫌疑人、被告人，除非法官有充足理由相信其不会继续实施危害国家安全行为的，不得准予保释。"

/-- 第 42 条第 2 款保释门槛：仅当法官确有充足理由相信其不会继续实施危害国家安全行为时方可准予保释。 -/
@[legal_model] def bailEligible (sufficientGroundsWillNotContinue : FactStatus) : FactStatus :=
  sufficientGroundsWillNotContinue

@[legal_model] def bailEligibleModel : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := sourceArt42p2
     methods := [.literal]
     conclusion := "保释实行严格门槛：除非法官有充足理由相信其不会继续实施危害国家安全行为，否则不得准予保释。"
     scopeNote := "满足本条门槛仅为必要前提，不排除香港本地法律有关保释的其他法定考量。"
     externalFacts := ["法官是否形成充足理由相信犯罪嫌疑人、被告人不会继续实施危害国家安全行为。"] },
   bailEligible⟩

@[legal_source] def sourceArt44p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 44, "1"⟩
  quotation := "香港特别行政区行政长官应当从裁判官、区域法院法官、高等法院原讼法庭法官、上诉法庭法官以及终审法院法官中指定若干名法官，也可从暂委或者特委法官中指定若干名法官，负责处理危害国家安全犯罪案件。行政长官在指定法官前可征询香港特别行政区维护国家安全委员会和终审法院首席法官的意见。上述指定法官任期一年。"

@[legal_source] def sourceArt44p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 44, "2"⟩
  quotation := "凡有危害国家安全言行的，不得被指定为审理危害国家安全犯罪案件的法官。在获任指定法官期间，如有危害国家安全言行的，终止其指定法官资格。"

/-- 第 44 条第 1 款指定法官法定任期（1 年）。 -/
@[legal_model] def designatedJudgeTermYears : Nat := 1

@[legal_model] def designatedJudgeTermModel : LegalModel Nat :=
  ⟨{ source := sourceArt44p1
     methods := [.literal]
     conclusion := "指定法官每届法定任期为一年。"
     scopeNote := "仅任期年限，不涉及期满后能否续任的外部行政决定。" },
   designatedJudgeTermYears⟩

/-- 第 44 条第 1–2 款指定法官资格判定：须具备法定法官身份且无危害国家安全言行。 -/
@[legal_model] def eligibleForDesignation (isStatutoryJudge hasEndangeringWordsOrActs : FactStatus) : FactStatus :=
  isStatutoryJudge.and hasEndangeringWordsOrActs.not

/-- 第 44 条第 2 款任期内资格终止触发判定。 -/
@[legal_model] def designationTerminated (hasEndangeringWordsOrActsDuringTerm : FactStatus) : FactStatus :=
  hasEndangeringWordsOrActsDuringTerm

@[legal_model] def eligibleForDesignationModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt44p2
     methods := [.literal, .systematic]
     conclusion := "须属第 44 条第 1 款列明的现职或暂委/特委法官，且不存在危害国家安全言行，方可被指定。"
     scopeNote := "未模拟行政长官指定前的征询程序（原文为“可征询”，属任意性程序）。"
     supporting := [⟨sourceArt44p1, .relatedProvision, "第 44 条第 1 款限定指定法官的来源法院与暂委/特委范围。"⟩]
     externalFacts := ["候选人是否属于法定法官范围，以及是否存在危害国家安全言行。"] },
   eligibleForDesignation⟩

@[legal_model] def designationTerminatedModel : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := sourceArt44p2
     methods := [.literal]
     conclusion := "在获任指定法官期间如有危害国家安全言行的，终止其指定法官资格。"
     scopeNote := "仅判定资格终止触发条件，不涉及具体免职程序或已审结案件效力。"
     externalFacts := ["指定法官在任期内是否存在危害国家安全言行。"] },
   designationTerminated⟩

/-- 第 46 条第 1 款律政司长发出无陪审团审理证书的三项明列理由（原文含“等理由”开放列举）。 -/
@[legal_model, legal_non_action] inductive NonJuryCertificateGround where
  | protectStateSecret
  | foreignElement
  | protectJurorsSafety
  deriving DecidableEq, Repr

@[legal_source] def sourceArt46p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 46, "1"⟩
  quotation := "对高等法院原讼法庭进行的就危害国家安全犯罪案件提起的刑事检控程序，律政司长可基于保护国家秘密、案件具有涉外因素或者保障陪审员及其家人的人身安全等理由，发出证书指示相关诉讼毋须在有陪审团的情况下进行审理。凡律政司长发出上述证书，高等法院原讼法庭应当在没有陪审团的情况下进行审理，并由三名法官组成审判庭。"

@[legal_model] def nonJuryCertificateGroundsList : LegalModel (List NonJuryCertificateGround) :=
  ⟨{ source := sourceArt46p1
     methods := [.literal]
     conclusion := "第 46 条第 1 款明列保护国家秘密、案件具有涉外因素、保障陪审员及其家人的人身安全三项发证理由。"
     scopeNote := "原文含“等理由”，明列清单不穷尽全部可能理由。" },
   [.protectStateSecret, .foreignElement, .protectJurorsSafety]⟩

@[legal_model] def nonJuryCertificateGroundsMapping : LegalModel.EnumerationMapping nonJuryCertificateGroundsList :=
  { entries := [
      ("保护国家秘密", [.protectStateSecret]),
      ("案件具有涉外因素", [.foreignElement]),
      ("保障陪审员及其家人的人身安全", [.protectJurorsSafety])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 46 条第 1 款无陪审团审理时的法定审判庭法官人数（3 名）。 -/
@[legal_model] def highCourtNonJuryPanelSize : Nat := 3

/-- 第 46 条第 1 款无陪审团三人审判庭触发判定。 -/
@[legal_model] def nonJuryPanelRequired (inHighCourtCFI sjCertificateIssued : FactStatus) : FactStatus :=
  inHighCourtCFI.and sjCertificateIssued

/-- 第 46 条第 1 款触发时返回法定 3 名法官；未触发或事实未决时返回 `none`（交由第 45 条香港本地法律确定审判组织）。 -/
@[legal_model] def requiredNonJuryJudgeCount (inHighCourtCFI sjCertificateIssued : FactStatus) : Option Nat :=
  match nonJuryPanelRequired inHighCourtCFI sjCertificateIssued with
  | .established => some highCourtNonJuryPanelSize
  | _ => none

@[legal_model] def nonJuryPanelModel : LegalModel (FactStatus → FactStatus → Option Nat) :=
  ⟨{ source := sourceArt46p1
     methods := [.literal]
     conclusion := "凡律政司长就高等法院原讼法庭危害国家安全刑事检控程序发出证书，法院应当无陪审团审理并由三名法官组成审判庭。"
     scopeNote := "未发证书或非高等法院原讼法庭审理时，返回 none，交由第 45 条本地法律决定审理组织形式。"
     externalFacts := ["案件是否在高等法院原讼法庭进行刑事检控程序，以及律政司长是否已发出第 46 条证书。"] },
   requiredNonJuryJudgeCount⟩

/-- 第 47 条须取得行政长官证明书的两类明列认定问题。
注：2022 年 12 月 30 日全国人大常委会关于第 14 条和第 47 条的解释进一步明确，
不具有香港特区全面执业资格的海外律师能否担任危害国家安全犯罪案件辩护人或诉讼代理人属于第 47 条所规定需要认定的问题；
若法院未向行政长官提出并取得证明书，香港特区维护国家安全委员会应依第 14 条作出判断和决定。 -/
@[legal_model, legal_non_action] inductive Art47Question where
  | actInvolvesNationalSecurity
  | evidenceInvolvesStateSecret
  deriving DecidableEq, Repr

@[legal_source] def sourceArt47 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_047", "2020-06-30", 47, "1"⟩
  quotation := "香港特别行政区法院在审理案件中遇有涉及有关行为是否涉及国家安全或者有关证据材料是否涉及国家秘密的认定问题，应取得行政长官就该等问题发出的证明书，上述证明书对法院有约束力。"

@[legal_model] def art47QuestionsList : LegalModel (List Art47Question) :=
  ⟨{ source := sourceArt47
     methods := [.literal]
     conclusion := "第 47 条明列两类须由行政长官出具具约束力证明书的认定问题。"
     scopeNote := "2022 年 12 月 30 日全国人大常委会释法明确海外律师代理资格亦属本条需认定问题，且法院未取得证明书时由香港特区国安委依第 14 条决定；本清单仅按 2020-06-30 原文列举。" },
   [.actInvolvesNationalSecurity, .evidenceInvolvesStateSecret]⟩

@[legal_model] def art47QuestionsMapping : LegalModel.EnumerationMapping art47QuestionsList :=
  { entries := [
      ("有关行为是否涉及国家安全", [.actInvolvesNationalSecurity]),
      ("有关证据材料是否涉及国家秘密", [.evidenceInvolvesStateSecret])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 47 条行政长官证明书取得义务及对法院约束力判定。 -/
@[legal_model] def ceCertificateRequiredAndBinding (inHksarCourt art47QuestionArises : FactStatus) : FactStatus :=
  inHksarCourt.and art47QuestionArises

@[legal_model] def ceCertificateModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt47
     methods := [.literal]
     conclusion := "香港特区法院审理案件遇有第 47 条所列认定问题时，应取得行政长官证明书，且该证明书对法院有约束力。"
     scopeNote := "不替代行政长官证明书的实体结论，亦未内置 2022 年 12 月 30 日释法下国安委依第 14 条兜底决定的程序分支。"
     externalFacts := ["案件是否由香港特区法院审理，以及审理中是否遇有涉及国家安全或国家秘密的认定问题。"] },
   ceCertificateRequiredAndBinding⟩

/-! ## 四、全称性质定理与反隐藏冲突分歧定理 -/

/-- 第 66 条：法定施行日锚点为 2020-06-30，且次日（2020-07-01）满足第 39 条时间效力。 -/
theorem effective_day_is_20200630 (s : FactStatus) :
    effectiveDay = 20200630 ∧ temporalScope (some 20200701) s = .established := by
  cases s <;> decide

/-- 第 39 条：2020-06-30 之前的行为不溯及既往，无论空间连接点如何均排除本法适用。 -/
theorem pre_effective_day_excluded (f : ScopeFacts) (d : Nat)
    (hday : f.actDay = some d) (hlt : d < effectiveDay) :
    lawApplicable f = .negated := by
  have htemp : temporalScope f.actDay f.onEffectiveDayAtOrAfter2300 = .negated := by
    simp [temporalScope, hday, hlt]
  simp [lawApplicable, htemp, FactStatus.and]

/-- 第 39 条：2020-06-30 当日若 23 时生效时点未核定，则时间效力保持未决，不得静默推定成立。 -/
theorem effective_day_requires_2300_fact :
    temporalScope (some effectiveDay) .undetermined = .undetermined ∧
    temporalScope (some effectiveDay) .negated = .negated ∧
    temporalScope (some effectiveDay) .established = .established := by
  decide

/-- 第 36 条：行为在港、结果在港或在港注册船舶/航空器内三者任一成立，属地/旗国效力即成立；三者皆否定则不成立。 -/
theorem territorial_applicable_iff (f : ScopeFacts) :
    (territorialApplicable f = .established ↔
      f.actInHK = .established ∨ f.resultInHK = .established ∨ f.onHkRegisteredVesselOrAircraft = .established) ∧
    (territorialApplicable f = .negated ↔
      f.actInHK = .negated ∧ f.resultInHK = .negated ∧ f.onHkRegisteredVesselOrAircraft = .negated) := by
  unfold territorialApplicable
  cases f.actInHK <;> cases f.resultInHK <;> cases f.onHkRegisteredVesselOrAircraft <;> decide

/-- 第 37 条：香港特区永久性居民或在港成立组织在港外实施犯罪时，不以“针对香港特别行政区”为前提即满足域外效力。 -/
theorem hk_resident_or_entity_extraterritorial_without_target (f : ScopeFacts)
    (h : f.actor = some .hkPermanentResident ∨ f.actor = some .hkEntity) :
    extraterritorialApplicable f = .established := by
  rcases h with h | h <;> simp [extraterritorialApplicable, h]

/-- 第 38 条：非永久性居民在港外适用保护管辖当且仅当“针对香港特别行政区”成立。 -/
theorem non_resident_extraterritorial_requires_target (f : ScopeFacts)
    (h : f.actor = some .nonHkPermanentResident) :
    extraterritorialApplicable f = f.targetedAtHK := by
  simp [extraterritorialApplicable, h]

/-- 反隐藏冲突分歧定理（第 37、38、31 条）：
境外成立的法人或非法人组织在港外实施针对香港特区的行为、且无属地连接点时，
主模型忠实保持 `.undetermined`，而严格文义读法（`.negated`）与体系目的读法（`.established`）给出相反结论。 -/
theorem non_hk_entity_extraterritorial_gap (f : ScopeFacts)
    (hactor : f.actor = some .nonHkEntity)
    (htarget : f.targetedAtHK = .established)
    (hnoTerr : territorialApplicable f = .negated)
    (hpost : temporalScope f.actDay f.onEffectiveDayAtOrAfter2300 = .established) :
    lawApplicable f = .undetermined ∧
    literalNonHkEntityReading f = .negated ∧
    systematicNonHkEntityReading f = .established ∧
    literalNonHkEntityReading f ≠ systematicNonHkEntityReading f := by
  simp [lawApplicable, extraterritorialApplicable, literalNonHkEntityReading,
    systematicNonHkEntityReading, hactor, htarget, hnoTerr, hpost, FactStatus.or, FactStatus.and]

/-- 第 55 条：驻港国安公署行使管辖权当且仅当三项实质情形至少一项成立、港府或公署提出、且中央人民政府批准三者同时成立。 -/
theorem art55_jurisdiction_iff (j : JurisdictionFacts) :
    caseJurisdiction j = some .osns ↔
      (j.foreignInterferenceDifficulty = .established ∨
        j.unableToEnforceEffectively = .established ∨
        j.majorImminentThreat = .established) ∧
      (j.proposedByHksarGov = .established ∨ j.proposedByOsns = .established) ∧
      j.approvedByCentralGov = .established := by
  unfold caseJurisdiction art55Activated
  cases j.foreignInterferenceDifficulty <;>
    cases j.unableToEnforceEffectively <;>
    cases j.majorImminentThreat <;>
    cases j.proposedByHksarGov <;>
    cases j.proposedByOsns <;>
    cases j.approvedByCentralGov <;>
    decide

/-- 第 40 条：当中央人民政府明确未批准（或无第 55 条实质情形、或双方均未提出）时，案件归属香港特区管辖。 -/
theorem default_hksar_jurisdiction_when_art55_negated (j : JurisdictionFacts)
    (h : j.approvedByCentralGov = .negated ∨
      (j.proposedByHksarGov = .negated ∧ j.proposedByOsns = .negated) ∨
      (j.foreignInterferenceDifficulty = .negated ∧
        j.unableToEnforceEffectively = .negated ∧
        j.majorImminentThreat = .negated)) :
    caseJurisdiction j = some .hksar := by
  unfold caseJurisdiction art55Activated
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · cases j.foreignInterferenceDifficulty <;>
      cases j.unableToEnforceEffectively <;>
      cases j.majorImminentThreat <;>
      cases j.proposedByHksarGov <;>
      cases j.proposedByOsns <;>
      simp [h, FactStatus.or, FactStatus.all, FactStatus.and]
  · cases j.foreignInterferenceDifficulty <;>
      cases j.unableToEnforceEffectively <;>
      cases j.majorImminentThreat <;>
      cases j.approvedByCentralGov <;>
      simp [h1, h2, FactStatus.or, FactStatus.all, FactStatus.and]
  · cases j.proposedByHksarGov <;>
      cases j.proposedByOsns <;>
      cases j.approvedByCentralGov <;>
      simp [h1, h2, h3, FactStatus.or, FactStatus.all, FactStatus.and]

/-- 第 56 条：公署管辖下三个诉讼阶段与三类办案机关一一对应（单射且满射）。 -/
theorem art56_stage_authority_bijective :
    (∀ s₁ s₂ : Art56Stage, art56CompetentAuthority s₁ = art56CompetentAuthority s₂ → s₁ = s₂) ∧
    (∀ a : Art56Authority, ∃ s : Art56Stage, art56CompetentAuthority s = a) := by
  constructor
  · intro s₁ s₂ h
    cases s₁ <;> cases s₂ <;> simp [art56CompetentAuthority] at h ⊢
  · intro a
    cases a
    · exact ⟨.investigation, rfl⟩
    · exact ⟨.prosecution, rfl⟩
    · exact ⟨.trial, rfl⟩

/-- 第 41 条第 1 款与第 57 条第 1 款：程序法适用严格随两级管辖分流，管辖未决时不静默择法。 -/
theorem procedural_law_splits_by_jurisdiction :
    applicableProceduralLaw (some .hksar) = some .nslAndHkLocalLaw ∧
    applicableProceduralLaw (some .osns) = some .prcCriminalProcedureLaw ∧
    applicableProceduralLaw none = none := by
  decide

/-- 第 62 条：香港特区本地法律与本法不一致时，优先适用本法；未核定时保持未决。 -/
theorem nsl_prevails_on_local_inconsistency (c : FactStatus) :
    (nslPrevailsOverLocal c = .established ↔ c = .established) ∧
    (nslPrevailsOverLocal c = .undetermined ↔ c = .undetermined) := by
  cases c <;> decide

/-- 第 41 条第 2 款：检控须律政司长书面同意，但缺少该书面同意不阻断依法逮捕、羁押与申请保释。 -/
theorem prosecution_requires_sj_consent_but_arrest_detention_bail_unaffected (c : FactStatus) :
    preTrialStepNotBarredByArt41p2 .initiateProsecution c = c ∧
    preTrialStepNotBarredByArt41p2 .arrestSuspect c = .established ∧
    preTrialStepNotBarredByArt41p2 .detainSuspect c = .established ∧
    preTrialStepNotBarredByArt41p2 .applyForBail c = .established := by
  cases c <;> decide

/-- 第 41 条第 4 款：判决结果一律公开宣布。限制旁听须同时核定所涉情形及其使公开审理不适宜。 -/
theorem judgment_public_even_when_trial_closed (s p o u : FactStatus) :
    judgmentPubliclyPronounced s p o = .established ∧
    (hearingPublic s p o u = .negated ↔
      (s = .established ∨ p = .established ∨ o = .established) ∧ u = .established) := by
  cases s <;> cases p <;> cases o <;> cases u <;> decide

/-- 第 41 条第 4 款：不宜公开已否定或相关情形均排除时应公开，已涉及相关情形而评价未决时仍未决。 -/
theorem hearing_public_suitability_boundary (s p o u : FactStatus) :
    (hearingPublic s p o u = .established ↔
      u = .negated ∨ (s = .negated ∧ p = .negated ∧ o = .negated)) ∧
    ((s = .established ∨ p = .established ∨ o = .established) →
      hearingPublic s p o .undetermined = .undetermined) := by
  cases s <;> cases p <;> cases o <;> cases u <;> decide

/-- 第 42 条第 2 款：除非“法官有充足理由相信其不会继续实施危害国家安全行为”成立，否则保释门槛不成立。 -/
theorem bail_denied_unless_sufficient_grounds (g : FactStatus) :
    bailEligible g = .established ↔ g = .established := by
  cases g <;> decide

/-- 第 44 条：有危害国家安全言行时，既不得被指定为指定法官，任期内出现亦触发资格终止；法定任期为 1 年。 -/
theorem endangering_conduct_bars_designation_and_terminates (isJudge : FactStatus) :
    designatedJudgeTermYears = 1 ∧
    eligibleForDesignation isJudge .established = .negated ∧
    designationTerminated .established = .established := by
  cases isJudge <;> decide

/-- 第 46 条第 1 款：高等法院原讼法庭且律政司长发出证书当且仅当触发法定 3 人无陪审团审判庭。 -/
theorem non_jury_certificate_fixes_three_judge_panel (cfi cert : FactStatus) :
    requiredNonJuryJudgeCount cfi cert = some 3 ↔ cfi = .established ∧ cert = .established := by
  unfold requiredNonJuryJudgeCount nonJuryPanelRequired highCourtNonJuryPanelSize
  cases cfi <;> cases cert <;> decide

/-- 第 47 条：香港特区法院审理案件遇有第 47 条认定问题时，须取得行政长官证明书且对法院具约束力。 -/
theorem ce_certificate_required_and_binding_iff (inCourt q : FactStatus) :
    ceCertificateRequiredAndBinding inCourt q = .established ↔
      inCourt = .established ∧ q = .established := by
  unfold ceCertificateRequiredAndBinding
  cases inCourt <;> cases q <;> decide

/-! ## 五、临界值与反例回归（匿名 example） -/

-- 2020-06-29（施行前一日）的行为：即使在港内实施，也因第 39 条不溯及既往而排除适用。
example :
    let f : ScopeFacts := {
      actor := some .hkPermanentResident
      actDay := some 20200629
      onEffectiveDayAtOrAfter2300 := .negated
      actInHK := .established
      resultInHK := .negated
      onHkRegisteredVesselOrAircraft := .negated
      targetedAtHK := .established
    }
    lawApplicable f = .negated := by decide

-- 2020-06-30 当日 23 时前与 23 时后的精确分界。
example :
    let base : ScopeFacts := {
      actor := some .hkPermanentResident
      actDay := some 20200630
      onEffectiveDayAtOrAfter2300 := .negated
      actInHK := .established
      resultInHK := .negated
      onHkRegisteredVesselOrAircraft := .negated
      targetedAtHK := .established
    }
    lawApplicable base = .negated ∧
    lawApplicable { base with onEffectiveDayAtOrAfter2300 := .established } = .established ∧
    lawApplicable { base with onEffectiveDayAtOrAfter2300 := .undetermined } = .undetermined := by decide

-- 第 37 条与第 38 条反差：2020-07-01 在港外非针对香港的行为，香港永久性居民适用，非永久性居民不适用。
example :
    let base : ScopeFacts := {
      actor := some .hkPermanentResident
      actDay := some 20200701
      onEffectiveDayAtOrAfter2300 := .established
      actInHK := .negated
      resultInHK := .negated
      onHkRegisteredVesselOrAircraft := .negated
      targetedAtHK := .negated
    }
    lawApplicable base = .established ∧
    lawApplicable { base with actor := some .nonHkPermanentResident } = .negated := by decide

-- 第 55 条临界反例：具备实质情形且港府已提出，但中央人民政府尚未批准（未决）或未批准（否定）时，公署均不得行使管辖权。
example :
    let base : JurisdictionFacts := {
      foreignInterferenceDifficulty := .established
      unableToEnforceEffectively := .negated
      majorImminentThreat := .negated
      proposedByHksarGov := .established
      proposedByOsns := .negated
      approvedByCentralGov := .negated
    }
    caseJurisdiction base = some .hksar ∧
    caseJurisdiction { base with approvedByCentralGov := .undetermined } = none ∧
    caseJurisdiction { base with approvedByCentralGov := .established } = some .osns := by decide

-- 第 41 条第 2 款临界例：律政司长未书面同意时，检控被阻断，但逮捕、羁押与申请保释不受影响。
example :
    preTrialStepNotBarredByArt41p2 .initiateProsecution .negated = .negated ∧
    preTrialStepNotBarredByArt41p2 .arrestSuspect .negated = .established ∧
    preTrialStepNotBarredByArt41p2 .applyForBail .negated = .established := by decide

-- 第 41 条第 4 款：同样只涉及公共秩序，依次核对不宜公开被否定、未决及成立的结果。
example : hearingPublic .negated .established .negated .negated = .established := by decide
example : hearingPublic .negated .established .negated .undetermined = .undetermined := by decide
example : hearingPublic .negated .established .negated .established = .negated ∧
    judgmentPubliclyPronounced .negated .established .negated = .established := by decide

-- 第 46 条第 1 款临界例：区域法院审理即使存在涉外因素亦不触发第 46 条高等法院原讼法庭三人审判庭。
example :
    requiredNonJuryJudgeCount .negated .established = none ∧
    requiredNonJuryJudgeCount .established .established = some 3 := by decide

end CnLaw.Semantics.Constitutional.HongKongNationalSecurity.JurisdictionAndProcedure
