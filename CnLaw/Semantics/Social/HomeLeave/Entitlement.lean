import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 形式化范围：全国人民代表大会常务委员会关于批准《国务院关于职工探亲待遇的规定》的决议（`cn_06_002`，1981年3月6日通过）及所批准《国务院关于职工探亲待遇的规定》（国发〔1981〕36号，1981年3月14日公布施行）

## 阅读导航
- 决议正文与第 9 条：全国人大常委会批准日（1981-03-06）与国务院公布施行及废止 1958 年暂行规定日（1981-03-14）的分离；
- 第 2 条与第 8 条：直接适用主体、工作满一年固定职工门槛、探望配偶与探望父母资格（含“与父亲或与母亲一方能够在公休假日团聚”的排除但书），以及集体所有制企事业单位授权地方自行规定的隔离；
- 第 3 条与第 4 条：探亲假期天数与周期（含未婚两年合并 45 天相对两年各 20 天的 5 天政策阶梯）、路程假与公休/法定节日计入规则，以及实行休假制度职工补足天数是否包含路程假的解释分歧对照；
- 第 5 条与第 6 条：探亲假期与路程假期内按标准工资发给工资，以及往返路费分担（已婚探望父母本人月标准工资 30% 以内自理、超过部分单位负担，整数“分”精确算术与非整角 1 分舍入边界）；
- 第 7 条：省、直辖市制定实施细则抄送备案与自治区制定探亲规定报国务院批准执行的程序区分。

## 共用计算口径与模型边界
- 金额统一以整数“分”（`Nat`）表达，工作年限以完整自然月（`serviceMonths : Nat`，满一年为 `≥ 12`）表达，日期采用 `YYYYMMDD` 自然数；
- 单位性质、固定职工身份、是否同住、能否在公休假日团聚、婚姻状况、路程假天数、休假期天数、月标准工资及往返路费均须由外部事实核定；
- 本模块仅建模 1981 年批准决议及所批准规定本身的成文规则，不替代国家劳动总局〔81〕劳总险字 12 号、财政部〔81〕财事字第 113 号或各省、自治区、直辖市实施细则的具体执行口径。
-/
namespace CnLaw.Semantics.Social.HomeLeave

open CnLaw CnLaw.Interpretation

/-! ## 一、法源声明（决议与所批准规定第 2 至 9 条）

- 决议正文（`sourceResolution1981`）引文逐字核对自全国目录固定镜像 `lexifina/china-law@8cfb75cfc5`（`cn_06_002`）。
- 被批准《国务院关于职工探亲待遇的规定》（`sourceArt2` 至 `sourceArt9`）所有条文引文逐字以北京市人民政府门户网站转发的国发〔1981〕36号官方全文为准（`https://www.beijing.gov.cn/zhengce/zfwj/zfwj/szfwj/201905/t20190523_70552.html`）。 -/

@[legal_source] def sourceResolution1981 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_002", "1981-03-06", ArticleId.body, "body"⟩
  quotation := "第五届全国人民代表大会常务委员会第十七次会议决定：批准《国务院关于职工探亲待遇的规定》，由国务院公布施行。"

@[legal_source] def sourceArt2 : LawSource.SourceText where
  provision := ⟨.pending "state_council_home_leave_1981" "国务院关于职工探亲待遇的规定", "1981-03-14", 2, "1"⟩
  quotation := "凡在国家机关、人民团体和全民所有制企业、事业单位工作满一年的固定职工，与配偶不住在一起，又不能在公休假日团聚的，可以享受本规定探望配偶的待遇；与父亲、母亲都不住在一起，又不能在公休假日团聚的，可以享受本规定探望父母的待遇。但是，职工与父亲或与母亲一方能够在公休假日团聚的，不能享受本规定探望父母的待遇。"

@[legal_source] def sourceArt3p1 : LawSource.SourceText where
  provision := ⟨.pending "state_council_home_leave_1981" "国务院关于职工探亲待遇的规定", "1981-03-14", 3, "1"⟩
  quotation := "职工探亲假期:\n(一)职工探望配偶的，每年给予一方探亲假一次，假期为三十天。\n(二)未婚职工探望父母，原则上每年给假一次，假期为二十天。如果因为工作需要，本单位当年不能给予假期，或者职工自愿两年探亲一次的，可以两年给假一次，假期为四十五天。\n(三)已婚职工探望父母的，每四年给假一次，假期为二十天。"

@[legal_source] def sourceArt3p2 : LawSource.SourceText where
  provision := ⟨.pending "state_council_home_leave_1981" "国务院关于职工探亲待遇的规定", "1981-03-14", 3, "2"⟩
  quotation := "探亲假期是指职工与配偶、父、母团聚的时间，另外，根据实际需要给予路程假。上述假期均包括公休假日和法定节日在内。"

@[legal_source] def sourceArt4 : LawSource.SourceText where
  provision := ⟨.pending "state_council_home_leave_1981" "国务院关于职工探亲待遇的规定", "1981-03-14", 4, "1"⟩
  quotation := "凡实行休假制度的职工(例如学校的教职工)，应该在休假期间探亲；如果休假期较短，可由本单位适当安排，补足其探亲假的天数。"

@[legal_source] def sourceArt5 : LawSource.SourceText where
  provision := ⟨.pending "state_council_home_leave_1981" "国务院关于职工探亲待遇的规定", "1981-03-14", 5, "1"⟩
  quotation := "职工在规定的探亲假期和路程假期内，按照本人的标准工资发给工资。"

@[legal_source] def sourceArt6 : LawSource.SourceText where
  provision := ⟨.pending "state_council_home_leave_1981" "国务院关于职工探亲待遇的规定", "1981-03-14", 6, "1"⟩
  quotation := "职工探望配偶和未婚职工探望父母的往返路费，由所在单位负担。已婚职工探望父母的往返路费，在本人月标准工资百分之三十以内的，由本人自理，超过部分由所在单位负担。"

@[legal_source] def sourceArt7p1 : LawSource.SourceText where
  provision := ⟨.pending "state_council_home_leave_1981" "国务院关于职工探亲待遇的规定", "1981-03-14", 7, "1"⟩
  quotation := "各省、直辖市人民政府可以根据本规定制定实施细则，并抄送国家劳动总局备案。"

@[legal_source] def sourceArt7p2 : LawSource.SourceText where
  provision := ⟨.pending "state_council_home_leave_1981" "国务院关于职工探亲待遇的规定", "1981-03-14", 7, "2"⟩
  quotation := "自治区可以根据本规定的精神制定探亲规定，报国务院批准执行。"

@[legal_source] def sourceArt8 : LawSource.SourceText where
  provision := ⟨.pending "state_council_home_leave_1981" "国务院关于职工探亲待遇的规定", "1981-03-14", 8, "1"⟩
  quotation := "集体所有制企业、事业单位职工的探亲待遇，由各省、自治区、直辖市人民政府根据本地区的实际情况自行规定。"

@[legal_source] def sourceArt9 : LawSource.SourceText where
  provision := ⟨.pending "state_council_home_leave_1981" "国务院关于职工探亲待遇的规定", "1981-03-14", 9, "1"⟩
  quotation := "本规定自发布之日起施行。一九五八年二月九日《国务院关于工人、职员回家探亲的假期和工资待遇的暂行规定》同时废止。"

/-! ## 二、决议批准、公布施行与地方立法动作（决议正文、第 7 条、第 9 条） -/

/-- 批准决议与第 7 条涉及的规范性立法及报批备案动作。 -/
@[legal_model, legal_action] inductive NormativeAction where
  | approveRegulation
  | promulgateAndImplement
  | enactAndFileDetails
  | enactAndSubmitForApproval
  deriving DecidableEq, Repr

/-- 规范性动作向共享抽象动作词汇表的适配；具体主体与效力仍受各条法源约束。 -/
@[legal_model] def toSharedActions : NormativeAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action
  | .approveRegulation => [.approve]
  | .promulgateAndImplement => [.publish, .implement]
  | .enactAndFileDetails => [.enact, .file]
  | .enactAndSubmitForApproval => [.enact, .submit, .approve]

@[legal_model] def normativeActionAdapter :
    LegalModel (NormativeAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := sourceResolution1981
     methods := [.literal]
     conclusion := "将决议的批准与公布施行动作，以及第 7 条省市备案与自治区报批动作映射到共享抽象行为词汇。"
     scopeNote := "仅作抽象动作成分对齐，不扩大具体机关职权。"
     supporting :=
       [⟨sourceArt7p1, .companionNorm, "省、直辖市人民政府制定实施细则并抄送备案。"⟩,
        ⟨sourceArt7p2, .companionNorm, "自治区制定探亲规定并报国务院批准执行。"⟩] },
   toSharedActions⟩

@[legal_model] def resolutionActions : LegalModel (List NormativeAction) :=
  ⟨{ source := sourceResolution1981
     methods := [.literal]
     conclusion := "全国人大常委会决定批准该规定，并由国务院公布施行。"
     scopeNote := "仅刻画决议明示的两项程序动作，不代替国务院实际发布行为。" },
   [.approveRegulation, .promulgateAndImplement]⟩

@[legal_model] def resolutionActionsMapping : LegalModel.EnumerationMapping resolutionActions :=
  { entries := [("批准", [.approveRegulation]), ("公布施行", [.promulgateAndImplement])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art7p1Actions : LegalModel (List NormativeAction) :=
  ⟨{ source := sourceArt7p1
     methods := [.literal]
     conclusion := "省、直辖市人民政府制定实施细则并抄送国家劳动总局备案。"
     scopeNote := "仅限省、直辖市，不包含自治区的报批程序。"
     supporting := [⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩] },
   [.enactAndFileDetails]⟩

@[legal_model] def art7p1ActionsMapping : LegalModel.EnumerationMapping art7p1Actions :=
  { entries := [("制定实施细则，并抄送国家劳动总局备案", [.enactAndFileDetails])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art7p2Actions : LegalModel (List NormativeAction) :=
  ⟨{ source := sourceArt7p2
     methods := [.literal]
     conclusion := "自治区根据本规定精神制定探亲规定，报国务院批准执行。"
     scopeNote := "仅限自治区，程序为报国务院批准执行而非备案。"
     supporting := [⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩] },
   [.enactAndSubmitForApproval]⟩

@[legal_model] def art7p2ActionsMapping : LegalModel.EnumerationMapping art7p2Actions :=
  { entries := [("制定探亲规定，报国务院批准执行", [.enactAndSubmitForApproval])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 按 `YYYYMMDD` 划分的 1981 年探亲规定生效阶段。 -/
@[legal_model, legal_non_action] inductive RegimeStatus where
  | beforeApproval
  | approvedPendingPromulgation
  | provisions1981InForce
  deriving DecidableEq, Repr

attribute [legal_auxiliary "1981年3月6日批准决议通过前的时间标记，不判断1958年暂行规定当时是否有效"]
  RegimeStatus.beforeApproval
attribute [legal_auxiliary "1981年3月6日全国人大常委会批准至1981年3月13日国务院公布前过渡期技术状态，用于区分批准日与公布施行日"]
  RegimeStatus.approvedPendingPromulgation

@[legal_model] def art9RegimeStatuses : LegalModel (List RegimeStatus) :=
  ⟨{ source := sourceArt9
     methods := [.literal, .systematic]
     conclusion := "1981 年规定自发布之日（1981-03-14）起施行，1958 年暂行规定同时废止。"
     scopeNote := "仅区分本规定发布施行前后的文本效力，不处理具体在途探亲个案的过渡衔接。"
     supporting := [⟨sourceResolution1981, .companionNorm, "1981-03-06 决议批准并交由国务院公布施行。"⟩] },
   [.provisions1981InForce]⟩

@[legal_model] def art9RegimeStatusesMapping : LegalModel.EnumerationMapping art9RegimeStatuses :=
  { entries := [("本规定自发布之日起施行", [.provisions1981InForce])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 1981-03-06 决议通过日与 1981-03-14 国务院公布施行日分离；仅自 19810314 起 1981 年规定施行并废止 1958 年暂行规定。 -/
@[legal_model] def regimeStatusOn (day : Nat) : RegimeStatus :=
  if day < 19810306 then .beforeApproval
  else if day < 19810314 then .approvedPendingPromulgation
  else .provisions1981InForce

@[legal_model] def regimeTimelineModel : LegalModel (Nat → RegimeStatus) :=
  ⟨{ source := sourceResolution1981
     methods := [.literal, .systematic]
     conclusion := "全国人大常委会 1981-03-06 决议决定批准并由国务院公布施行；结合第 9 条“自发布之日起施行”，1981-03-06 至 1981-03-13 尚未施行，1981-03-14 起施行并同时废止 1958 年暂行规定。"
     scopeNote := "以 YYYYMMDD 整数日期刻画新规生效边界。批准日前仅表示尚未批准，不推断旧规生效日或个案溯及力。"
     supporting := [⟨sourceArt9, .companionNorm, "第 9 条规定自发布之日起施行及 1958 年暂行规定同时废止。"⟩]
     assumptions := ["国务院发布日期核定为 1981 年 3 月 14 日（国发〔1981〕36号）。"]
     externalFacts := ["待判断事实所处的具体公历日期（YYYYMMDD）。"] },
   regimeStatusOn⟩

/-- 1981 年规定施行（且 1958 年暂行规定同时废止）当且仅当日期不早于国务院发布日 1981-03-14。 -/
theorem provisions_in_force_iff (day : Nat) :
    regimeStatusOn day = .provisions1981InForce ↔ 19810314 ≤ day := by
  by_cases h1 : day < 19810306 <;> by_cases h2 : day < 19810314 <;>
    simp [regimeStatusOn, h1, h2] <;> omega

/-- 全国人大常委会批准当日（1981-03-06）及国务院发布前一日（1981-03-13）均处于已批准待公布施行状态，而非已施行。 -/
theorem resolution_approval_not_yet_in_force :
    regimeStatusOn 19810306 = .approvedPendingPromulgation ∧
    regimeStatusOn 19810313 = .approvedPendingPromulgation ∧
    regimeStatusOn 19810314 = .provisions1981InForce := by
  decide

/-- 首段仅表示 1981 年决议尚未通过，不判断当日适用何种旧规。 -/
theorem before_approval_iff (day : Nat) :
    regimeStatusOn day = .beforeApproval ↔ day < 19810306 := by
  by_cases h1 : day < 19810306 <;> by_cases h2 : day < 19810314 <;>
    simp [regimeStatusOn, h1, h2]

/-! ## 三、适用主体与探亲资格（第 2 条、第 8 条） -/

/-- 第 2 条与第 8 条涉及的用人单位类别。 -/
@[legal_model, legal_non_action] inductive EmployerKind where
  | stateOrgan
  | peoplesOrganization
  | stateOwnedEnterpriseOrInstitution
  | collectiveEnterpriseOrInstitution
  | otherUnlisted
  deriving DecidableEq, Repr

attribute [legal_auxiliary "1981年规定第2条与第8条均未明列的其他用人单位类型，用于显性隔离范围外情形"]
  EmployerKind.otherUnlisted

@[legal_model] def directCoveredEmployers : LegalModel (List EmployerKind) :=
  ⟨{ source := sourceArt2
     methods := [.literal]
     conclusion := "第 2 条直接适用的单位限于国家机关、人民团体和全民所有制企业、事业单位。"
     scopeNote := "不包含集体所有制企事业单位及未列明的其他用人单位。"
     supporting := [⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩] },
   [.stateOrgan, .peoplesOrganization, .stateOwnedEnterpriseOrInstitution]⟩

@[legal_model] def directCoveredEmployersMapping :
    LegalModel.EnumerationMapping directCoveredEmployers :=
  { entries :=
      [("国家机关", [.stateOrgan]),
       ("人民团体", [.peoplesOrganization]),
       ("全民所有制企业、事业单位", [.stateOwnedEnterpriseOrInstitution])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def localDelegatedEmployers : LegalModel (List EmployerKind) :=
  ⟨{ source := sourceArt8
     methods := [.literal]
     conclusion := "集体所有制企业、事业单位职工的探亲待遇由各省、自治区、直辖市人民政府自行规定。"
     scopeNote := "不直接套用第 2 至 6 条全国标准，亦不推定无探亲待遇。"
     supporting := [⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩] },
   [.collectiveEnterpriseOrInstitution]⟩

@[legal_model] def localDelegatedEmployersMapping :
    LegalModel.EnumerationMapping localDelegatedEmployers :=
  { entries := [("集体所有制企业、事业单位", [.collectiveEnterpriseOrInstitution])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 2 条明列的探亲对象。 -/
@[legal_model, legal_non_action] inductive VisitTarget where
  | spouse
  | parents
  deriving DecidableEq, Repr

@[legal_model] def visitTargets : LegalModel (List VisitTarget) :=
  ⟨{ source := sourceArt2
     methods := [.literal]
     conclusion := "本规定仅区分探望配偶与探望父母两类探亲对象。"
     scopeNote := "父母的外延（如是否含岳父母、公婆或抚养亲属）须另核配套实施意见与地方细则。"
     supporting := [⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩] },
   [.spouse, .parents]⟩

@[legal_model] def visitTargetsMapping : LegalModel.EnumerationMapping visitTargets :=
  { entries := [("配偶", [.spouse]), ("父母", [.parents])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 探亲资格判定结果，严格区分法定不合格、地方自行规定与范围外未覆盖。 -/
@[legal_model, legal_non_action] inductive EligibilityResult where
  | eligible
  | ineligible
  | delegatedToLocalRules
  | outsideStatutoryScope
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第2条、第8条未明列主体或未满足满一年固定职工前提时的范围外状态，不推定禁止单位另行给假"]
  EligibilityResult.outsideStatutoryScope

@[legal_model] def eligibilityOutcomesArt2 : LegalModel (List EligibilityResult) :=
  ⟨{ source := sourceArt2
     methods := [.literal]
     conclusion := "第 2 条区分可以享受本规定待遇与不能享受本规定待遇两类法定后果。"
     scopeNote := "仅针对第 2 条适用主体。"
     supporting := [⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩] },
   [.eligible, .ineligible]⟩

@[legal_model] def eligibilityOutcomesArt2Mapping :
    LegalModel.EnumerationMapping eligibilityOutcomesArt2 :=
  { entries := [("可以享受本规定", [.eligible]), ("不能享受本规定", [.ineligible])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def eligibilityOutcomesArt8 : LegalModel (List EligibilityResult) :=
  ⟨{ source := sourceArt8
     methods := [.literal]
     conclusion := "集体所有制企事业单位职工交由省级人民政府自行规定。"
     scopeNote := "不同于第 2 条的直接否定。"
     supporting := [⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩] },
   [.delegatedToLocalRules]⟩

@[legal_model] def eligibilityOutcomesArt8Mapping :
    LegalModel.EnumerationMapping eligibilityOutcomesArt8 :=
  { entries := [("由各省、自治区、直辖市人民政府根据本地区的实际情况自行规定", [.delegatedToLocalRules])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 职工探亲资格核查所需的外部事实集合。 -/
@[legal_model] structure EmployeeFacts where
  employer : EmployerKind
  permanentStaff : Bool
  serviceMonths : Nat
  married : Bool
  livesWithSpouse : Bool
  canReuniteSpouseOnRestDay : Bool
  livesWithFather : Bool
  livesWithMother : Bool
  canReuniteFatherOnRestDay : Bool
  canReuniteMotherOnRestDay : Bool
  deriving DecidableEq, Repr

/-- 依第 2 条与第 8 条判定职工探望配偶或父母的资格。
集体所有制企事业单位返回 `delegatedToLocalRules`；未列明单位、非固定职工或工作未满一年（`serviceMonths < 12`）返回 `outsideStatutoryScope`。
探望父母受但书约束：与父或母任一方同住或能在公休假日团聚均返回 `ineligible`。 -/
@[legal_model] def assessEligibility (f : EmployeeFacts) (target : VisitTarget) : EligibilityResult :=
  match f.employer with
  | .collectiveEnterpriseOrInstitution => .delegatedToLocalRules
  | .otherUnlisted => .outsideStatutoryScope
  | .stateOrgan | .peoplesOrganization | .stateOwnedEnterpriseOrInstitution =>
    if !f.permanentStaff || f.serviceMonths < 12 then
      .outsideStatutoryScope
    else
      match target with
      | .spouse =>
        if f.married && !f.livesWithSpouse && !f.canReuniteSpouseOnRestDay then
          .eligible
        else
          .ineligible
      | .parents =>
        if !f.livesWithFather && !f.livesWithMother &&
            !f.canReuniteFatherOnRestDay && !f.canReuniteMotherOnRestDay then
          .eligible
        else
          .ineligible

@[legal_model] def eligibilityModel : LegalModel (EmployeeFacts → VisitTarget → EligibilityResult) :=
  ⟨{ source := sourceArt2
     methods := [.literal, .systematic]
     conclusion := "第 2 条要求国家机关、人民团体或全民所有制企事业单位工作满一年的固定职工；探望配偶须已婚、不同住且不能在公休假日团聚；探望父母须与父母双方均不同住且均不能在公休假日团聚（与任一方能在公休假日团聚即依但书排除）。集体所有制企事业单位依第 8 条交地方自行规定。"
     scopeNote := "假设父母双方均在世且事实已核定；单亲或一方已故、学徒/合同制职工改革衔接等须另核〔81〕劳总险字12号及现行劳动人事规范。"
     supporting :=
       [⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩,
        ⟨sourceArt8, .relatedProvision, "集体所有制企事业单位由省级人民政府自行规定。"⟩]
     assumptions := ["工作满一年以连续工作满 12 个自然月（serviceMonths ≥ 12）表示。"]
     externalFacts :=
       ["用人单位所有制类别与固定职工身份。",
        "实际工作月数与婚姻状态。",
        "与配偶及父母各自是否同住及能否在公休假日团聚（参照〔81〕劳总险字12号口径另核）。"] },
   assessEligibility⟩

/-- 集体所有制企业、事业单位职工不落入第 2 条直接判定，恒交由省级人民政府自行规定。 -/
theorem collective_delegated_iff (f : EmployeeFacts) (t : VisitTarget) :
    assessEligibility f t = .delegatedToLocalRules ↔
      f.employer = .collectiveEnterpriseOrInstitution := by
  cases h : f.employer <;> simp [assessEligibility, h]
  all_goals
    split
    · decide
    · intro hne; cases t <;> simp at hne <;> split at hne <;> cases hne

/-- 直接适用单位中，非固定职工或工作未满 12 个月均落入范围外，不直接取得第 2 条资格。 -/
theorem service_months_below_one_year_outside (f : EmployeeFacts) (t : VisitTarget)
    (hemp : f.employer ≠ .collectiveEnterpriseOrInstitution)
    (hshort : f.permanentStaff = false ∨ f.serviceMonths < 12) :
    assessEligibility f t = .outsideStatutoryScope := by
  cases h : f.employer
  · rcases hshort with hp | hm
    · simp [assessEligibility, h, hp]
    · simp [assessEligibility, h, hm]
  · rcases hshort with hp | hm
    · simp [assessEligibility, h, hp]
    · simp [assessEligibility, h, hm]
  · rcases hshort with hp | hm
    · simp [assessEligibility, h, hp]
    · simp [assessEligibility, h, hm]
  · exact absurd h hemp
  · simp [assessEligibility, h]

/-- 第 2 条探望父母但书：只要与父亲或与母亲任一方同住，或与任一方能够在公休假日团聚，就不能享受探望父母待遇。 -/
theorem parents_proviso_single_parent_bars (f : EmployeeFacts)
    (h : f.livesWithFather = true ∨ f.livesWithMother = true ∨
      f.canReuniteFatherOnRestDay = true ∨ f.canReuniteMotherOnRestDay = true) :
    assessEligibility f .parents ≠ .eligible := by
  cases hemp : f.employer <;> simp [assessEligibility, hemp]
  all_goals
    split
    · decide
    · rcases h with h | h | h | h <;> simp [h]

/-- 探望配偶资格的充要条件刻画。 -/
theorem spouse_eligibility_iff (f : EmployeeFacts) :
    assessEligibility f .spouse = .eligible ↔
      (f.employer = .stateOrgan ∨ f.employer = .peoplesOrganization ∨
        f.employer = .stateOwnedEnterpriseOrInstitution) ∧
      f.permanentStaff = true ∧ 12 ≤ f.serviceMonths ∧
      f.married = true ∧ f.livesWithSpouse = false ∧ f.canReuniteSpouseOnRestDay = false := by
  cases hemp : f.employer <;> simp [assessEligibility, hemp]
  all_goals
    by_cases hp : f.permanentStaff = true <;> by_cases hm : f.serviceMonths < 12
    all_goals simp [hp, hm]
    all_goals by_cases hmar : f.married = true <;>
      by_cases hl : f.livesWithSpouse = true <;>
      by_cases hr : f.canReuniteSpouseOnRestDay = true <;>
      simp [hmar, hl, hr] <;> omega

/-- 探望父母资格的充要条件刻画。 -/
theorem parents_eligibility_iff (f : EmployeeFacts) :
    assessEligibility f .parents = .eligible ↔
      (f.employer = .stateOrgan ∨ f.employer = .peoplesOrganization ∨
        f.employer = .stateOwnedEnterpriseOrInstitution) ∧
      f.permanentStaff = true ∧ 12 ≤ f.serviceMonths ∧
      f.livesWithFather = false ∧ f.livesWithMother = false ∧
      f.canReuniteFatherOnRestDay = false ∧ f.canReuniteMotherOnRestDay = false := by
  cases hemp : f.employer <;> simp [assessEligibility, hemp]
  all_goals
    by_cases hp : f.permanentStaff = true <;> by_cases hm : f.serviceMonths < 12
    all_goals simp [hp, hm]
    all_goals by_cases h1 : f.livesWithFather = true <;>
      by_cases h2 : f.livesWithMother = true <;>
      by_cases h3 : f.canReuniteFatherOnRestDay = true <;>
      by_cases h4 : f.canReuniteMotherOnRestDay = true <;>
      simp [h1, h2, h3, h4] <;> omega

/-! ## 四、假期天数、周期、路程假与休假制度补足（第 3 条、第 4 条） -/

/-- 第 3 条第 1 款明列的四档探亲假期安排。 -/
@[legal_model, legal_non_action] inductive LeaveScheduleKind where
  | spouseAnnual
  | unmarriedParentsAnnual
  | unmarriedParentsBiennial
  | marriedParentsQuadrennial
  deriving DecidableEq, Repr

@[legal_model] def leaveSchedules : LegalModel (List LeaveScheduleKind) :=
  ⟨{ source := sourceArt3p1
     methods := [.literal]
     conclusion := "第 3 条第 1 款区分探望配偶每年 30 天、未婚探望父母每年 20 天或两年 45 天、已婚探望父母每四年 20 天四档安排。"
     scopeNote := "仅限本款明列的团聚假期档次，不含路程假。"
     supporting := [⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩] },
   [.spouseAnnual, .unmarriedParentsAnnual, .unmarriedParentsBiennial, .marriedParentsQuadrennial]⟩

@[legal_model] def leaveSchedulesMapping : LegalModel.EnumerationMapping leaveSchedules :=
  { entries :=
      [("每年给予一方探亲假一次，假期为三十天", [.spouseAnnual]),
       ("原则上每年给假一次，假期为二十天", [.unmarriedParentsAnnual]),
       ("两年给假一次，假期为四十五天", [.unmarriedParentsBiennial]),
       ("每四年给假一次，假期为二十天", [.marriedParentsQuadrennial])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 单次探亲假期的法定周期（年）、团聚天数（日）及是否限夫妻一方享受。 -/
@[legal_model] structure LeaveGrant where
  cycleYears : Nat
  reunionDays : Nat
  oneSpouseOnly : Bool
  deriving DecidableEq, Repr

@[legal_model] def leaveGrant : LeaveScheduleKind → LeaveGrant
  | .spouseAnnual => ⟨1, 30, true⟩
  | .unmarriedParentsAnnual => ⟨1, 20, false⟩
  | .unmarriedParentsBiennial => ⟨2, 45, false⟩
  | .marriedParentsQuadrennial => ⟨4, 20, false⟩

/-- 根据探亲对象、婚姻状况及未婚两年合并选项确定法定假期档次；未婚探望配偶无对应档次返回 `none`。 -/
@[legal_model] def selectSchedule (target : VisitTarget) (married : Bool) (biennialOption : Bool) :
    Option LeaveScheduleKind :=
  match target, married, biennialOption with
  | .spouse, true, _ => some .spouseAnnual
  | .spouse, false, _ => none
  | .parents, false, false => some .unmarriedParentsAnnual
  | .parents, false, true => some .unmarriedParentsBiennial
  | .parents, true, _ => some .marriedParentsQuadrennial

/-- 第 3 条第 2 款：总在假天数等于团聚时间加实际需要的路程假，均包含公休假日和法定节日在内，不另行顺延。 -/
@[legal_model] def totalLeaveDays (reunionDays travelDays : Nat) : Nat :=
  reunionDays + travelDays

@[legal_model] def leaveGrantModel :=
  LegalModel.mk
    { source := sourceArt3p1
      methods := [.literal, .systematic]
      conclusion := "探望配偶每年限一方 30 天；未婚探望父母每年 20 天或因工作需要/自愿两年合并 45 天；已婚探望父母每四年 20 天；另按实际需要给路程假，且均含公休假日与法定节日。"
      scopeNote := "路程假天数由所在单位结合实际交通需要核定；不含第 4 条休假制度冲抵。"
      supporting :=
        [⟨sourceArt3p2, .relatedProvision, "第 3 条第 2 款明确团聚时间、路程假及包含公休假日和法定节日。"⟩,
         ⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩]
      externalFacts := ["婚姻状况、是否因工作需要或自愿适用两年合并探亲、实际所需路程假天数。"] }
    (leaveGrant, selectSchedule, totalLeaveDays)

/-- 政策性阶梯性质：未婚职工两年合并探亲一次（45 天）比连续两年每年探亲一次累计（2 × 20 = 40 天）多出 5 天。 -/
theorem unmarried_biennial_exceeds_two_annual :
    (leaveGrant .unmarriedParentsBiennial).reunionDays =
      2 * (leaveGrant .unmarriedParentsAnnual).reunionDays + 5 := by
  decide

/-- 婚后探望父母的周期为未婚按年探望父母周期的 4 倍（4 年 vs 1 年），单次团聚天数同为 20 天。 -/
theorem married_parents_cycle_quadruples :
    (leaveGrant .marriedParentsQuadrennial).cycleYears =
      4 * (leaveGrant .unmarriedParentsAnnual).cycleYears ∧
    (leaveGrant .marriedParentsQuadrennial).reunionDays =
      (leaveGrant .unmarriedParentsAnnual).reunionDays := by
  decide

/-- 探望配偶档次依法限定每年给予夫妻一方一次。 -/
theorem spouse_leave_restricted_to_one_spouse :
    (leaveGrant .spouseAnnual).oneSpouseOnly = true := by
  decide

/-- 未婚者不能选择探望配偶档次；已婚者探望父母不受未婚两年合并选项影响。 -/
theorem selectSchedule_boundary (b : Bool) :
    selectSchedule .spouse false b = none ∧
    selectSchedule .parents true b = some .marriedParentsQuadrennial := by
  cases b <;> decide

/-- 第 4 条休假制度职工的探亲补足情形输入。 -/
@[legal_model] structure Art4Case where
  reunionDays : Nat
  travelDays : Nat
  vacationDays : Nat
  deriving DecidableEq, Repr

/-- 第 4 条文义口径：仅以“探亲假的天数”（团聚天数）对标既有休假期计算补足天数。 -/
@[legal_model] def art4SupplementReunionOnly (reunionDays vacationDays : Nat) : Nat :=
  reunionDays - vacationDays

/-- 第 4 条体系对照口径：将团聚天数与路程假合计后对标既有休假期计算补足天数。 -/
@[legal_model] def art4SupplementWithTravel (reunionDays travelDays vacationDays : Nat) : Nat :=
  (reunionDays + travelDays) - vacationDays

@[legal_model] def art4OffsetModel :=
  LegalModel.mk
    { source := sourceArt4
      methods := [.literal, .systematic]
      conclusion := "实行休假制度的职工应在休假期间探亲；休假期短于应享天数时补足差额。原文未明言补足基准是否并计路程假，故并列两种候选口径。"
      scopeNote := "仅比较补足天数计算，不判定本单位具体排班安排；两种候选口径均标为待法学复核。"
      supporting :=
        [⟨sourceArt3p2, .relatedProvision, "第 3 条第 2 款将探亲假期界定为团聚时间，并另给路程假。"⟩,
         ⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩]
      externalFacts := ["职工是否实行休假制度（如学校教职工）、休假期天数及实际所需路程假天数。"] }
    (art4SupplementReunionOnly, art4SupplementWithTravel, Art4Case.mk)

/-- 两种候选解释（均处于 `unverified` 待法学复核状态，不冒充现行有权解释）。 -/
@[legal_model] def art4CandidateReunionOnly : Candidate Art4Case where
  id := "home_leave.art4.reunion_only"
  provisionId := "state_council_home_leave_1981#art4"
  methods := [.literal]
  basis :=
    { kind := .doctrinalOpinion
      sourceTitle := "《国务院关于职工探亲待遇的规定》第4条文义口径（仅对标探亲假天数）"
      scopeNote := "严格按第4条“补足其探亲假的天数”与第3条第2款对探亲假期的定义，不含路程假。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => 0 < art4SupplementReunionOnly c.reunionDays c.vacationDays

@[legal_model] def art4CandidateIncludeTravel : Candidate Art4Case where
  id := "home_leave.art4.include_travel"
  provisionId := "state_council_home_leave_1981#art4"
  methods := [.systematic, .purposive]
  basis :=
    { kind := .doctrinalOpinion
      sourceTitle := "《国务院关于职工探亲待遇的规定》第4条体系对照口径（含路程假）"
      scopeNote := "将路程假并入需由休假期覆盖的总探亲时间，不足时补足差额。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => 0 < art4SupplementWithTravel c.reunionDays c.travelDays c.vacationDays

@[legal_model] def art4InterpretationsModel :=
  LegalModel.mk
    { source := sourceArt4
      methods := [.literal, .systematic, .purposive]
      conclusion := "并列保留第 4 条补足基准是否含路程假的两项未核验候选解释。"
      scopeNote := "仅证明分歧边界，不宣告其中任一口径为有权解释。"
      supporting := [⟨sourceArt3p2, .relatedProvision, "第 3 条第 2 款区分探亲假期与路程假。"⟩] }
    (art4CandidateReunionOnly, art4CandidateIncludeTravel)

/-- 休假期短于探亲假天数时，文义口径下的补足天数恰好补齐至应享探亲假天数；休假期足够时补足 0 天。 -/
theorem art4_supplement_exact (reunionDays vacationDays : Nat) :
    (vacationDays < reunionDays →
      vacationDays + art4SupplementReunionOnly reunionDays vacationDays = reunionDays) ∧
    (reunionDays ≤ vacationDays →
      art4SupplementReunionOnly reunionDays vacationDays = 0) := by
  unfold art4SupplementReunionOnly
  constructor <;> intro h <;> omega

/-- 第 4 条两口径是否在“需要补足天数”上产生分歧的精确充要条件：休假期恰好不少于团聚天数但短于团聚天数与路程假之和。 -/
theorem art4_readings_disagree_iff (c : Art4Case) :
    (art4CandidateReunionOnly.holds c ↔ ¬ art4CandidateIncludeTravel.holds c) ↔
      c.reunionDays ≤ c.vacationDays ∧ c.vacationDays < c.reunionDays + c.travelDays := by
  simp only [art4CandidateReunionOnly, art4CandidateIncludeTravel,
    art4SupplementReunionOnly, art4SupplementWithTravel]
  omega

/-- 第 4 条存在明确分歧算例（如探望配偶 30 天、路程假 4 天、休假期 30 天），且两项候选均未进入现行可接受规则集。 -/
theorem art4_travel_inclusion_disagreement :
    DisagreeOn (fun _ : Art4Case => True) art4CandidateReunionOnly.holds art4CandidateIncludeTravel.holds ∧
    art4CandidateReunionOnly.isCurrent = false ∧
    art4CandidateIncludeTravel.isCurrent = false := by
  refine ⟨⟨⟨30, 4, 30⟩, trivial, Or.inr ⟨?_, ?_⟩⟩, rfl, rfl⟩
  · simp [art4CandidateIncludeTravel, art4SupplementWithTravel]
  · simp [art4CandidateReunionOnly, art4SupplementReunionOnly]

/-! ## 五、工资待遇与往返路费分担（第 5 条、第 6 条） -/

/-- 第 5 条：在规定的探亲假期和路程假期内，均按本人标准工资发给工资。 -/
@[legal_model] def wagePaidDays (reunionDays travelDays : Nat) : Nat :=
  reunionDays + travelDays

@[legal_model] def wageModel : LegalModel (Nat → Nat → Nat) :=
  ⟨{ source := sourceArt5
     methods := [.literal]
     conclusion := "规定的探亲假期与路程假期均计入按本人标准工资发给工资的期间。"
     scopeNote := "“标准工资”的现行构成口径须结合工资制度改革及《工资支付暂行规定》第 11 条另核。"
     supporting :=
       [⟨sourceArt3p2, .relatedProvision, "第 3 条第 2 款区分探亲假期与路程假。"⟩,
        ⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩]
     externalFacts := ["经核定的探亲假期天数、路程假天数及本人标准工资基数。"] },
   wagePaidDays⟩

/-- 往返路费的精确分担结果（单位：分）。 -/
@[legal_model] structure FareSplit where
  employeeFen : Nat
  employerFen : Nat
  deriving DecidableEq, Repr

/-- 已婚职工探望父母自理上限（月标准工资 30%，向下取整至分）。 -/
@[legal_model] def marriedParentsCapFloorFen (monthlyStdWageFen : Nat) : Nat :=
  (3 * monthlyStdWageFen) / 10

/-- 已婚职工探望父母自理上限（月标准工资 30%，向上取整至分，用于对照非整角工资的 1 分舍入边界）。 -/
@[legal_model] def marriedParentsCapCeilFen (monthlyStdWageFen : Nat) : Nat :=
  (3 * monthlyStdWageFen + 9) / 10

/-- 第 6 条往返路费分担规则（单位：分）：
探望配偶及未婚探望父母由所在单位全额负担；
已婚探望父母在本人月标准工资 30% 以内的由本人自理，超过部分由所在单位负担。 -/
@[legal_model] def fareSplit (schedule : LeaveScheduleKind) (monthlyStdWageFen fareFen : Nat) : FareSplit :=
  match schedule with
  | .spouseAnnual | .unmarriedParentsAnnual | .unmarriedParentsBiennial =>
    ⟨0, fareFen⟩
  | .marriedParentsQuadrennial =>
    let cap := marriedParentsCapFloorFen monthlyStdWageFen
    if fareFen ≤ cap then ⟨fareFen, 0⟩ else ⟨cap, fareFen - cap⟩

@[legal_model] def fareModel :=
  LegalModel.mk
    { source := sourceArt6
      methods := [.literal]
      conclusion := "探望配偶和未婚职工探望父母的往返路费由所在单位负担；已婚职工探望父母的往返路费在本人月标准工资 30% 以内由本人自理，超过部分由所在单位负担。"
      scopeNote := "仅计算符合报销范围的往返路费总额分担；具体车船席别、中转住宿费标准另见财政部〔81〕财事字第113号。"
      supporting := [⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩]
      assumptions := ["金额以人民币整数“分”计；主函数以向下取整自理上限分拆，并另附向上取整边界定理显性刻画非整角工资的 1 分差异。"]
      externalFacts := ["本人月标准工资（分）及符合报销范围的实际往返路费（分）。"] }
    (fareSplit, marriedParentsCapFloorFen, marriedParentsCapCeilFen, FareSplit.mk)

/-- 路费分担守恒定理：任何情形下，本人自理与所在单位负担之和恒等于往返路费总额。 -/
theorem fare_split_conservation (schedule : LeaveScheduleKind) (monthlyStdWageFen fareFen : Nat) :
    (fareSplit schedule monthlyStdWageFen fareFen).employeeFen +
      (fareSplit schedule monthlyStdWageFen fareFen).employerFen = fareFen := by
  cases schedule
  · simp [fareSplit]
  · simp [fareSplit]
  · simp [fareSplit]
  · by_cases h : fareFen ≤ marriedParentsCapFloorFen monthlyStdWageFen <;>
      simp [fareSplit, h] <;> omega

/-- 探望配偶与未婚职工探望父母时，本人自理恒为 0 分、所在单位负担全部路费。 -/
theorem spouse_and_unmarried_employer_pays_all (schedule : LeaveScheduleKind)
    (h : schedule ≠ .marriedParentsQuadrennial) (monthlyStdWageFen fareFen : Nat) :
    fareSplit schedule monthlyStdWageFen fareFen = ⟨0, fareFen⟩ := by
  cases schedule
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h

/-- 已婚职工探望父母时，所在单位负担为 0 分当且仅当精确不等式 `10 × 路费 ≤ 3 × 月标准工资`（即路费在 30% 以内）。 -/
theorem married_parents_within_30pct_iff (monthlyStdWageFen fareFen : Nat) :
    (fareSplit .marriedParentsQuadrennial monthlyStdWageFen fareFen).employerFen = 0 ↔
      10 * fareFen ≤ 3 * monthlyStdWageFen := by
  by_cases h : fareFen ≤ marriedParentsCapFloorFen monthlyStdWageFen
  · simp [fareSplit, h]
    unfold marriedParentsCapFloorFen at *
    omega
  · simp [fareSplit, h]
    unfold marriedParentsCapFloorFen at *
    omega

/-- 已婚职工探望父母时，路费恰好超过 30% 自理上限 1 分，所在单位即负担 1 分。 -/
theorem married_parents_threshold_plus_one (monthlyStdWageFen : Nat) :
    (fareSplit .marriedParentsQuadrennial monthlyStdWageFen
      (marriedParentsCapFloorFen monthlyStdWageFen + 1)).employerFen = 1 := by
  have h : ¬ (marriedParentsCapFloorFen monthlyStdWageFen + 1 ≤
      marriedParentsCapFloorFen monthlyStdWageFen) := by omega
  simp [fareSplit, h]

/-- 精确舍入边界：月标准工资为整角（能被 10 分整除）时上下取整 30% 上限完全一致；否则相差 1 分。 -/
theorem married_parents_cap_rounding_boundary (monthlyStdWageFen : Nat) :
    (monthlyStdWageFen % 10 = 0 →
      marriedParentsCapFloorFen monthlyStdWageFen = marriedParentsCapCeilFen monthlyStdWageFen) ∧
    (monthlyStdWageFen % 10 ≠ 0 →
      marriedParentsCapCeilFen monthlyStdWageFen = marriedParentsCapFloorFen monthlyStdWageFen + 1) := by
  unfold marriedParentsCapFloorFen marriedParentsCapCeilFen
  constructor
  · intro h
    omega
  · intro h
    have hmul : (3 * monthlyStdWageFen) % 10 = (3 * (monthlyStdWageFen % 10)) % 10 := by
      have := Nat.mul_mod 3 monthlyStdWageFen 10
      omega
    have hnz : (3 * monthlyStdWageFen) % 10 ≠ 0 := by
      rw [hmul]
      omega
    omega

/-- 第 5 条与第 3 条第 2 款一致性：按标准工资发薪的天数与总在假天数完全一致。 -/
theorem wage_paid_days_eq_total_leave (reunionDays travelDays : Nat) :
    wagePaidDays reunionDays travelDays = totalLeaveDays reunionDays travelDays := rfl

/-! ## 六、地方实施细则与自治区报批程序区分（第 7 条） -/

/-- 第 7 条区分的省级地方主体类别。 -/
@[legal_model, legal_non_action] inductive LocalJurisdictionKind where
  | province
  | municipality
  | autonomousRegion
  deriving DecidableEq, Repr

@[legal_model] def art7p1Jurisdictions : LegalModel (List LocalJurisdictionKind) :=
  ⟨{ source := sourceArt7p1
     methods := [.literal]
     conclusion := "第 7 条第 1 款适用于各省、直辖市人民政府。"
     scopeNote := "不含自治区。"
     supporting := [⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩] },
   [.province, .municipality]⟩

@[legal_model] def art7p1JurisdictionsMapping : LegalModel.EnumerationMapping art7p1Jurisdictions :=
  { entries := [("省", [.province]), ("直辖市", [.municipality])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art7p2Jurisdictions : LegalModel (List LocalJurisdictionKind) :=
  ⟨{ source := sourceArt7p2
     methods := [.literal]
     conclusion := "第 7 条第 2 款单列自治区。"
     scopeNote := "自治区报国务院批准执行，区别于省、直辖市抄送备案。"
     supporting := [⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩] },
   [.autonomousRegion]⟩

@[legal_model] def art7p2JurisdictionsMapping : LegalModel.EnumerationMapping art7p2Jurisdictions :=
  { entries := [("自治区", [.autonomousRegion])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 依第 7 条区分省、直辖市的备案程序与自治区的报国务院批准程序。 -/
@[legal_model] def localRuleProcedure : LocalJurisdictionKind → NormativeAction
  | .province | .municipality => .enactAndFileDetails
  | .autonomousRegion => .enactAndSubmitForApproval

@[legal_model] def localRuleProcedureModel : LegalModel (LocalJurisdictionKind → NormativeAction) :=
  ⟨{ source := sourceArt7p1
     methods := [.literal, .systematic]
     conclusion := "省、直辖市人民政府制定实施细则并抄送国家劳动总局备案；自治区根据本规定精神制定探亲规定并报国务院批准执行。"
     scopeNote := "机构名称“国家劳动总局”按 1981 年原文保留，机构沿革承继另核。"
     supporting :=
       [⟨sourceArt7p2, .relatedProvision, "自治区报国务院批准执行。"⟩,
        ⟨sourceResolution1981, .companionNorm, "全国人大常委会批准该规定。"⟩] },
   localRuleProcedure⟩

/-- 仅自治区适用“报国务院批准执行”程序，省与直辖市适用“抄送备案”程序。 -/
theorem autonomous_region_requires_state_council_approval (j : LocalJurisdictionKind) :
    localRuleProcedure j = .enactAndSubmitForApproval ↔ j = .autonomousRegion := by
  cases j <;> decide

/-! ## 七、边界回归样例 -/

-- 早于第 9 条所列旧规日期的输入也只判断批准进度。
example : regimeStatusOn 19570101 = .beforeApproval := by decide
example : regimeStatusOn 19580208 = .beforeApproval := by decide

-- 生效时间边界：1981-03-05 尚未批准、1981-03-06 批准待公布、1981-03-13 仍待公布、1981-03-14 新规施行
example : regimeStatusOn 19810305 = .beforeApproval := by decide
example : regimeStatusOn 19810306 = .approvedPendingPromulgation := by decide
example : regimeStatusOn 19810313 = .approvedPendingPromulgation := by decide
example : regimeStatusOn 19810314 = .provisions1981InForce := by decide

-- 工龄满一年临界：11 个月范围外，12 个月达标
example : assessEligibility
    ⟨.stateOrgan, true, 11, true, false, false, false, false, false, false⟩ .spouse =
    .outsideStatutoryScope := by decide
example : assessEligibility
    ⟨.stateOrgan, true, 12, true, false, false, false, false, false, false⟩ .spouse =
    .eligible := by decide

-- 探望父母但书：与母亲可公休假日团聚即排除；双方均不同住且不能团聚则合格
example : assessEligibility
    ⟨.stateOwnedEnterpriseOrInstitution, true, 24, false, false, false, false, false, false, true⟩ .parents =
    .ineligible := by decide
example : assessEligibility
    ⟨.stateOwnedEnterpriseOrInstitution, true, 24, false, false, false, false, false, false, false⟩ .parents =
    .eligible := by decide

-- 集体所有制企事业单位交地方自行规定；其他未列明单位范围外
example : assessEligibility
    ⟨.collectiveEnterpriseOrInstitution, true, 36, true, false, false, false, false, false, false⟩ .spouse =
    .delegatedToLocalRules := by decide
example : assessEligibility
    ⟨.otherUnlisted, true, 36, true, false, false, false, false, false, false⟩ .spouse =
    .outsideStatutoryScope := by decide

-- 路费 30% 临界：月标准工资 10000 分（100 元），3000 分全额自理，3001 分单位负担 1 分
example : fareSplit .marriedParentsQuadrennial 10000 3000 = ⟨3000, 0⟩ := by decide
example : fareSplit .marriedParentsQuadrennial 10000 3001 = ⟨3000, 1⟩ := by decide
-- 非整角月标准工资 10001 分（100.01 元）：30% 为 3000.3 分，向下取整上限 3000、向上取整上限 3001
example : marriedParentsCapFloorFen 10001 = 3000 ∧ marriedParentsCapCeilFen 10001 = 3001 := by decide
-- 探望配偶与未婚探望父母：单位全额负担
example : fareSplit .spouseAnnual 10000 50000 = ⟨0, 50000⟩ := by decide
example : fareSplit .unmarriedParentsBiennial 10000 50000 = ⟨0, 50000⟩ := by decide

-- 第 4 条休假期补足临界：30 天探亲假、4 天路程假、30 天休假期，两口径分别得 0 天与 4 天
example : art4SupplementReunionOnly 30 30 = 0 ∧ art4SupplementWithTravel 30 4 30 = 4 := by decide
example : art4SupplementReunionOnly 30 20 = 10 := by decide

-- 第 7 条地方程序：省/直辖市备案，自治区报国务院批准
example : localRuleProcedure .province = .enactAndFileDetails ∧
    localRuleProcedure .municipality = .enactAndFileDetails ∧
    localRuleProcedure .autonomousRegion = .enactAndSubmitForApproval := by decide

end CnLaw.Semantics.Social.HomeLeave
