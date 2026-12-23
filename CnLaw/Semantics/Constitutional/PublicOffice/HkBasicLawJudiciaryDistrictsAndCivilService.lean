import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitutional.PublicOffice.HkBasicLawCommon
import CnLaw.Semantics.Constitutional.PublicOffice.HkBasicLawChiefExecutiveAndExecutive

/-!
# 《中华人民共和国香港特别行政区基本法》司法机关、区域组织与公务人员（第80至104条）

- **正式法名**：《中华人民共和国香港特别行政区基本法》（全国目录 `cn_02_017`）
- **版本与施行**：1990 年 4 月 4 日通过，1997 年 7 月 1 日施行（版本键 `1997-07-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/香港特别行政区基本法`）。
- **已建模条款**：第四章第四节司法机关（第 80 至 96 条）、第五节区域组织（第 97 至 98 条）及
  第六节公务人员（第 99 至 104 条），共 25 条。
- **阅读导航**：
  1. 第 80 至 87 条：各级法院架构与因设立终审法院而产生变化例外、终审权及邀请其他普通法地区法官、
     法律规定法院组织职权、适用第 18 条法律与参考普通法判例、独立审判与司法人员履职豁免、
     陪审制度原则保留、诉讼原则权利与合法拘捕后尽早公正审判及无罪推定；
  2. 第 88 至 96 条：独立委员会推荐与行政长官任命法官、普通法官（不少于 3 名当地法官审议庭）与
     终审法院首席法官（不少于 5 名当地法官审议庭）免职非对称门槛、终审法院及高等法院首席法官国籍居留资格与
     终审法院法官/高等法院首席法官任免须立法会同意并报全国人大常委会备案、其他司法人员任免、专业选用与海外聘用、
     留用及退休待遇不低于原标准精确金额比较、律师执业、内地司法协助及外国司法互助；
  3. 第 97 至 104 条：非政权性区域组织定位与职权组成、公务人员永久性居民通则与第 101 条/职级以下两项例外、
     留用公务人员（含警察）待遇保障、外籍公务人员任用及七项主要官员职级禁止外籍与第 61 条满十五年居住年限累加定理、
     退休公务人员待遇保障、公务人员制度保留与外籍特权待遇排除例外、第 104 条六类公职人员就职宣誓义务。
- **共用计算口径与边界**：
  - 薪金、退休金等“不低于原来的标准”比较（第 93、100、102 条）均采用整数“分”（`Nat`）精确比较，杜绝浮点误差；
  - 审议庭当地法官人数（第 89 条 `≥ 3` 与 `≥ 5`）采用精确自然数比较，缺失值保持 `.undetermined`；
  - 第 104 条宣誓模型聚焦基本法正文六类主体与两项核心誓言内容，并在说明中标注 2016 年全国人大常委会释法背景。
-/

namespace CnLaw.Semantics.Constitutional.HongKongBasicLaw.JudiciaryDistrictsAndCivilService

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Constitutional.HongKongBasicLaw
open CnLaw.Semantics.Constitutional.HongKongBasicLaw.ChiefExecutiveAndExecutive

/-! ## 第四章第四节 司法机关（第 80 至 96 条） -/

/-- 第 80 条：各级法院行使香港特别行政区审判权要件。 -/
@[legal_model] structure Art80Facts where
  isHksarCourt : FactStatus
  exercisesJudicialPower : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art80JudicialOrganStatus : LegalModel (Art80Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 80) "1"
      "香港特别行政区各级法院是香港特别行政区的司法机关，行使香港特别行政区的审判权。")
    "香港特区审判权专属于香港特区各级法院。"
    "审判权范围及国防外交国家行为除外边界见第19条。"
    (fun f => f.isHksarCourt.and f.exercisesJudicialPower)
    (externalFacts := ["机构是否为香港特区各级法院", "是否行使香港特区审判权"])

theorem art80_courts_exercise_judicial_power (f : Art80Facts) :
    art80JudicialOrganStatus.expected f = .established ↔
      f.isHksarCourt = .established ∧ f.exercisesJudicialPower = .established := by
  simp [art80JudicialOrganStatus, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 81 条明列的香港特别行政区五类法院层级。 -/
@[legal_model, legal_non_action] inductive Art81CourtTier where
  | courtOfFinalAppeal
  | highCourt
  | districtCourt
  | magistratesCourts
  | otherSpecialCourts
  deriving DecidableEq, Repr

@[legal_model] def art81CourtTiers : LegalModel (List Art81CourtTier) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 81) "1"
      "香港特别行政区设立终审法院、高等法院、区域法院、裁判署法庭和其他专门法庭。高等法院设上诉法庭和原讼法庭。")
    "第81条明列终审法院、高等法院（含上诉法庭和原讼法庭）、区域法院、裁判署法庭和其他专门法庭，并保留原有司法体制（因设立终审法院而产生变化者除外）。"
    "具体法院权限配置由第83条所称香港特区法律规定。"
    [.courtOfFinalAppeal, .highCourt, .districtCourt, .magistratesCourts, .otherSpecialCourts]

@[legal_model] def art81CourtTierTerms : LegalModel.EnumerationMapping art81CourtTiers :=
  art81CourtTiers.mapAtoms [
    ("终审法院", .courtOfFinalAppeal),
    ("高等法院", .highCourt),
    ("区域法院", .districtCourt),
    ("裁判署法庭", .magistratesCourts),
    ("其他专门法庭", .otherSpecialCourts)
  ]

/-- 第 81 条：法院架构与原有司法体制保留（设立终审法院变化例外）要件。 -/
@[legal_model] structure Art81Facts where
  courtTier : Art81CourtTier
  highCourtHasAppealAndFirstInstance : FactStatus
  departsFromPreviousJudicialSystem : FactStatus
  changeCausedByEstablishingCfa : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art81JudicialSystemRetention : LegalModel (Art81Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 81) "2"
      "原在香港实行的司法体制，除因设立香港特别行政区终审法院而产生变化外，予以保留。")
    "原有司法体制须予保留，仅因设立终审法院所致变化属于法定例外；高等法院须分设上诉法庭与原讼法庭。"
    "非因设立终审法院而改变原有司法体制不符合第81条第2款。"
    (fun f =>
      let tierOk := FactStatus.ofBool (art81CourtTiers.expected.contains f.courtTier)
      let hcOk := match f.courtTier with
        | .highCourt => f.highCourtHasAppealAndFirstInstance
        | _ => .established
      let changeOk := f.departsFromPreviousJudicialSystem.not.or f.changeCausedByEstablishingCfa
      FactStatus.all [tierOk, hcOk, changeOk])
    (methods := [.literal, .systematic])
    (supporting := [art81CourtTiers.asRelatedSupport "第1款明列五类法院层级及高等法院两庭架构。"])
    (externalFacts := ["法院层级", "高等法院是否设上诉法庭和原讼法庭", "是否变动原有司法体制及是否因设立终审法院所致"])

theorem art81_unjustified_departure_from_previous_system_barred (f : Art81Facts)
    (hdep : f.departsFromPreviousJudicialSystem = .established)
    (hnocfa : f.changeCausedByEstablishingCfa = .negated) :
    art81JudicialSystemRetention.expected f = .negated := by
  cases f.courtTier <;>
    simp [art81JudicialSystemRetention, LegalModel.literal, art81CourtTiers, FactStatus.ofBool,
      hdep, hnocfa, FactStatus.all, FactStatus.not, fs_negated_or, fs_and_negated, fs_negated_and]

/-- 第 82 条：终审权归属终审法院及邀请其他普通法适用地区法官参加审判要件。 -/
@[legal_model] structure Art82Facts where
  exercisedByCfa : FactStatus
  invitesOutsideJudge : FactStatus
  fromOtherCommonLawJurisdiction : FactStatus
  invitedAsRequiredByCfa : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art82FinalAdjudicationAndOverseasJudges : LegalModel (Art82Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 82) "1"
      "香港特别行政区的终审权属于香港特别行政区终审法院。终审法院可根据需要邀请其他普通法适用地区的法官参加审判。")
    "香港特区终审权专属于终审法院；终审法院邀请外地法官参加审判时，须限于其他普通法适用地区且由终审法院根据需要邀请。"
    "非普通法适用地区法官不得依第82条受邀参加终审法院审判。"
    (fun f =>
      let inviteOk := f.invitesOutsideJudge.not.or
        (f.fromOtherCommonLawJurisdiction.and f.invitedAsRequiredByCfa)
      f.exercisedByCfa.and inviteOk)
    (externalFacts := ["终审权是否由终审法院行使", "是否邀请外地法官参加审判", "受邀法官是否来自其他普通法适用地区且由终审法院根据需要邀请"])

theorem art82_invited_judge_must_be_from_common_law_jurisdiction (f : Art82Facts)
    (hinv : f.invitesOutsideJudge = .established)
    (hnoncl : f.fromOtherCommonLawJurisdiction = .negated) :
    art82FinalAdjudicationAndOverseasJudges.expected f = .negated := by
  simp [art82FinalAdjudicationAndOverseasJudges, LegalModel.literal, hinv, hnoncl,
    FactStatus.not, fs_negated_or, fs_negated_and, fs_and_negated]

/-- 第 83 条：各级法院的组织和职权由法律规定要件。 -/
@[legal_model] structure Art83Facts where
  courtStructurePrescribedByLaw : FactStatus
  courtPowersPrescribedByLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art83CourtStructureByLaw : LegalModel (Art83Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 83) "1" "香港特别行政区各级法院的组织和职权由法律规定。")
    "各级法院的组织架构与审判职权须由香港特区法律明确规定。"
    "不替代对具体司法管辖权争议的个案法律解释。"
    (fun f => f.courtStructurePrescribedByLaw.and f.courtPowersPrescribedByLaw)
    (externalFacts := ["法院组织是否由法律规定", "法院职权是否由法律规定"])

theorem art83_requires_statutory_basis_for_structure_and_powers (f : Art83Facts) :
    art83CourtStructureByLaw.expected f = .established ↔
      f.courtStructurePrescribedByLaw = .established ∧ f.courtPowersPrescribedByLaw = .established := by
  simp [art83CourtStructureByLaw, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 84 条：依照第 18 条法律审判案件及参考其他普通法适用地区司法判例要件。 -/
@[legal_model] structure Art84Facts where
  appliesArt18ApplicableLaws : FactStatus
  refersToOutsidePrecedent : FactStatus
  precedentFromOtherCommonLawJurisdiction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art84ApplicableLawAndPrecedentReference : LegalModel (Art84Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 84) "1"
      "香港特别行政区法院依照本法第十八条所规定的适用于香港特别行政区的法律审判案件，其他普通法适用地区的司法判例可作参考。")
    "香港特区法院审判案件必须适用第18条所规定适用于香港的法律；援引外地判例作参考时应限于其他普通法适用地区判例（仅具参考效力而非强制约束）。"
    "其他普通法适用地区判例不可凌驾于基本法及第18条适用成文法之上。"
    (fun f => f.appliesArt18ApplicableLaws.and
      (f.refersToOutsidePrecedent.not.or f.precedentFromOtherCommonLawJurisdiction))
    (externalFacts := ["是否依照第18条适用法律审判", "是否参考外地司法判例及其是否属其他普通法适用地区"])

theorem art84_requires_art18_law_basis (f : Art84Facts)
    (hno18 : f.appliesArt18ApplicableLaws = .negated) :
    art84ApplicableLawAndPrecedentReference.expected f = .negated := by
  simp [art84ApplicableLawAndPrecedentReference, LegalModel.literal, hno18, fs_negated_and]

/-- 第 85 条：法院独立审判不受干涉与司法人员履职豁免要件。 -/
@[legal_model] structure Art85Facts where
  adjudicatesIndependentlyWithoutInterference : FactStatus
  isJudicialOfficer : FactStatus
  actInPerformanceOfJudicialFunctions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art85Outcome where
  judicialIndependenceCompliant : FactStatus
  immuneFromLegalAction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art85JudicialIndependenceAndImmunity : LegalModel (Art85Facts → Art85Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 85) "1"
      "香港特别行政区法院独立进行审判，不受任何干涉，司法人员履行审判职责的行为不受法律追究。")
    "法院审判须独立且不受任何干涉；司法人员仅就履行审判职责的行为享有不受法律追究的豁免。"
    "司法人员非履行审判职责的个人行为不享有第85条豁免。"
    (fun f => ⟨f.adjudicatesIndependentlyWithoutInterference,
      f.isJudicialOfficer.and f.actInPerformanceOfJudicialFunctions⟩)
    (externalFacts := ["审判是否独立且不受任何干涉", "主体是否为司法人员", "行为是否属履行审判职责"])

theorem art85_immunity_scoped_to_judicial_functions (f : Art85Facts)
    (hnonjud : f.actInPerformanceOfJudicialFunctions = .negated) :
    (art85JudicialIndependenceAndImmunity.expected f).immuneFromLegalAction = .negated := by
  simp [art85JudicialIndependenceAndImmunity, LegalModel.literal, hnonjud, fs_and_negated]

/-- 第 86 条：原在香港实行的陪审制度原则保留要件。 -/
@[legal_model] structure Art86Facts where
  previousJuryTrialPrincipleMaintained : FactStatus
  statutoryExceptionApplicable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art86JuryTrialPrinciple : LegalModel (Art86Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 86) "1" "原在香港实行的陪审制度的原则予以保留。")
    "香港特区保留原在香港实行的陪审制度原则（不排除依适用法律作出的法定非陪审团审理例外）。"
    "《香港国安法》第46条关于三人法官审判庭的特别法程序由该专门专题模块另行刻画。"
    (fun f => f.previousJuryTrialPrincipleMaintained.or f.statutoryExceptionApplicable)
    (externalFacts := ["是否遵循原在香港实行的陪审制度原则", "是否适用法定特别例外程序"])

theorem art86_jury_principle_satisfied_iff (f : Art86Facts) :
    art86JuryTrialPrinciple.expected f = .established ↔
      f.previousJuryTrialPrincipleMaintained = .established ∨
      f.statutoryExceptionApplicable = .established := by
  simp [art86JuryTrialPrinciple, LegalModel.literal, fs_or_eq_established_iff]

/-- 第 87 条：刑事民事诉讼原有原则与当事人权利、合法拘捕后尽早公正审判与无罪推定要件。 -/
@[legal_model] structure Art87Facts where
  previousProceduralPrinciplesAndRightsPreserved : FactStatus
  lawfullyArrested : FactStatus
  fairTrialWithoutDelayProvided : FactStatus
  presumedInnocentUntilConvictedByCourt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art87FairTrialAndPresumptionOfInnocence : LegalModel (Art87Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 87) "2"
      "任何人在被合法拘捕后，享有尽早接受司法机关公正审判的权利，未经司法机关判罪之前均假定无罪。")
    "刑事和民事诉讼保留原有原则及当事人权利；任何被合法拘捕者均享有尽早接受司法机关公正审判的权利，且未经司法机关判罪前必须假定无罪。"
    "该保障适用于“任何人”（不限于香港永久性居民）。"
    (fun f =>
      let arrestGate := f.lawfullyArrested.not.or
        (f.fairTrialWithoutDelayProvided.and f.presumedInnocentUntilConvictedByCourt)
      f.previousProceduralPrinciplesAndRightsPreserved.and arrestGate)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 87) "1"
        "香港特别行政区的刑事诉讼和民事诉讼中保留原在香港适用的原则和当事人享有的权利。")
        "第1款保留刑事与民事诉讼原有原则和当事人权利。"
    ])
    (externalFacts := ["是否保留原有刑事民事诉讼原则和当事人权利", "当事人是否被合法拘捕", "是否获尽早公正审判及判罪前无罪推定"])

theorem art87_arrested_person_presumed_innocent_until_conviction (f : Art87Facts)
    (hpres : f.previousProceduralPrinciplesAndRightsPreserved = .established)
    (harr : f.lawfullyArrested = .established) :
    art87FairTrialAndPresumptionOfInnocence.expected f = .established ↔
      f.fairTrialWithoutDelayProvided = .established ∧
      f.presumedInnocentUntilConvictedByCourt = .established := by
  simp [art87FairTrialAndPresumptionOfInnocence, LegalModel.literal, hpres, harr,
    FactStatus.established_and, FactStatus.not, fs_negated_or, FactStatus.and_eq_established_iff]

/-- 第 88 条：独立委员会推荐与行政长官任命法官要件。 -/
@[legal_model] structure Art88Facts where
  recommendedByIndependentCommission : FactStatus
  commissionIncludesLocalJudgesLegalProfessionAndEminentPersons : FactStatus
  appointedByCe : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art88JudgeAppointment : LegalModel (Art88Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 88) "1"
      "香港特别行政区法院的法官，根据当地法官和法律界及其他方面知名人士组成的独立委员会推荐，由行政长官任命。")
    "各级法院法官须经由当地法官、法律界及其他方面知名人士组成的独立委员会推荐并由行政长官任命。"
    "终审法院法官和高等法院首席法官另须遵守第90条第2款立法会同意及报全国人大常委会备案程序。"
    (fun f => FactStatus.all [f.recommendedByIndependentCommission,
      f.commissionIncludesLocalJudgesLegalProfessionAndEminentPersons, f.appointedByCe])
    (externalFacts := ["是否经独立委员会推荐", "独立委员会组成是否符合三方面代表要求", "是否由行政长官任命"])

theorem art88_appointment_requires_independent_commission_and_ce (f : Art88Facts) :
    art88JudgeAppointment.expected f = .established ↔
      f.recommendedByIndependentCommission = .established ∧
      f.commissionIncludesLocalJudgesLegalProfessionAndEminentPersons = .established ∧
      f.appointedByCe = .established := by
  simp [art88JudgeAppointment, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 89 条：普通法官（≥ 3 名当地法官审议庭）与终审法院首席法官（≥ 5 名当地法官审议庭）免职非对称要件。 -/
@[legal_model] structure Art89Facts where
  isChiefJusticeOfCfa : Bool
  inabilityToDischargeDuties : FactStatus
  misbehaviour : FactStatus
  tribunalAppointedByProperAuthority : FactStatus
  tribunalLocalJudgeCount : Option Nat
  tribunalRecommendedRemoval : FactStatus
  removedByCe : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art89JudgeRemoval : LegalModel (Art89Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 89) "1"
      "香港特别行政区法院的法官只有在无力履行职责或行为不检的情况下，行政长官才可根据终审法院首席法官任命的不少于三名当地法官组成的审议庭的建议，予以免职。")
    "法官免职仅限“无力履行职责”或“行为不检”两项事由；普通法官须经终审法院首席法官任命的不少于3名当地法官审议庭建议，终审法院首席法官须经行政长官任命的不少于5名当地法官审议庭建议，并由行政长官依程序免职。"
    "终审法院法官与高等法院首席法官免职另须依第90条第2款征得立法会同意并报全国人大常委会备案。"
    (fun f =>
      let ground := f.inabilityToDischargeDuties.or f.misbehaviour
      let minJudges := if f.isChiefJusticeOfCfa then 5 else 3
      let countOk := geNatStatus f.tribunalLocalJudgeCount minJudges
      FactStatus.all [ground, f.tribunalAppointedByProperAuthority, countOk,
        f.tribunalRecommendedRemoval, f.removedByCe])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 89) "2"
        "香港特别行政区终审法院的首席法官只有在无力履行职责或行为不检的情况下，行政长官才可任命不少于五名当地法官组成的审议庭进行审议，并可根据其建议，依照本法规定的程序，予以免职。")
        "第2款将终审法院首席法官审议庭门槛提高至不少于五名当地法官且改由行政长官任命审议庭。"
    ])
    (externalFacts := ["对象是否为终审法院首席法官", "是否存在无力履行职责或行为不检", "审议庭是否由法定有权主体任命（首席法官或行政长官）", "审议庭当地法官人数", "是否建议免职及由行政长官执行"])

theorem art89_three_vs_five_tribunal_asymmetry :
    art89JudgeRemoval.expected ⟨false, .established, .negated, .established, some 3, .established, .established⟩ = .established ∧
    art89JudgeRemoval.expected ⟨false, .established, .negated, .established, some 2, .established, .established⟩ = .negated ∧
    art89JudgeRemoval.expected ⟨true, .established, .negated, .established, some 4, .established, .established⟩ = .negated ∧
    art89JudgeRemoval.expected ⟨true, .established, .negated, .established, some 5, .established, .established⟩ = .established := by
  decide

/-- 第 90 条：终审法院/高等法院首席法官国籍居留资格及终审法院法官与高等法院首席法官任免双叠加程序要件。 -/
@[legal_model] structure Art90Facts where
  isChiefJusticeOfCfaOrChiefJudgeOfHighCourt : Bool
  isCfaJudgeOrChiefJudgeOfHighCourt : Bool
  isChineseCitizen : FactStatus
  isHkPermanentResident : FactStatus
  hasForeignRightOfAbode : FactStatus
  art88Or89ProcedureCompleted : FactStatus
  endorsedByLegCo : FactStatus
  reportedToNpcscForRecord : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art90Outcome where
  chiefJudgeNationalityQualified : FactStatus
  seniorJudgeProcedureCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art90SeniorJudgesQualificationAndApproval : LegalModel (Art90Facts → Art90Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 90) "2"
      "除本法第八十八条和第八十九条规定的程序外，香港特别行政区终审法院的法官和高等法院首席法官的任命或免职，还须由行政长官征得立法会同意，并报全国人民代表大会常务委员会备案。")
    "终审法院首席法官和高等法院首席法官须由在外国无居留权的香港永久性居民中的中国公民担任；终审法院全体法官（含非常任法官）及高等法院首席法官的任免，在满足第88/89条程序外还须征得立法会同意并报全国人大常委会备案。"
    "注意第1款国籍要求仅限两院首席法官，而第2款立法会同意与报全国人大常委会备案涵盖终审法院所有法官及高等法院首席法官。"
    (fun f =>
      let natOk :=
        if f.isChiefJusticeOfCfaOrChiefJudgeOfHighCourt then
          FactStatus.all [f.isChineseCitizen, f.isHkPermanentResident, f.hasForeignRightOfAbode.not]
        else .established
      let procOk :=
        if f.isCfaJudgeOrChiefJudgeOfHighCourt then
          FactStatus.all [f.art88Or89ProcedureCompleted, f.endorsedByLegCo, f.reportedToNpcscForRecord]
        else f.art88Or89ProcedureCompleted
      ⟨natOk, procOk⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 90) "1"
        "香港特别行政区终审法院和高等法院的首席法官，应由在外国无居留权的香港特别行政区永久性居民中的中国公民担任。")
        "第1款限定两院首席法官的中国公民、永久性居民及无外国居留权资格。"
    ])
    (externalFacts := ["职务类别", "国籍永久性居民及外国居留权状态", "第88/89条程序、立法会同意与报全国人大常委会备案状态"])

theorem art90_non_chief_cfa_judge_exempt_from_p1_but_bound_by_p2 :
    (art90SeniorJudgesQualificationAndApproval.expected
      ⟨false, true, .negated, .negated, .established, .established, .established, .established⟩) =
      ⟨.established, .established⟩ ∧
    (art90SeniorJudgesQualificationAndApproval.expected
      ⟨false, true, .negated, .negated, .established, .established, .negated, .established⟩).seniorJudgeProcedureCompliant =
      .negated ∧
    (art90SeniorJudgesQualificationAndApproval.expected
      ⟨true, true, .established, .established, .established, .established, .established, .established⟩).chiefJudgeNationalityQualified =
      .negated := by
  decide

/-- 第 91 条：法官以外的其他司法人员原有任免制度继续保持要件。 -/
@[legal_model] structure Art91Facts where
  isNonJudgeJudicialPersonnel : FactStatus
  previousAppointmentAndRemovalSystemMaintained : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art91OtherJudicialPersonnelSystem : LegalModel (Art91Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 91) "1"
      "香港特别行政区法官以外的其他司法人员原有的任免制度继续保持。")
    "法官以外的其他司法人员沿用香港原有的任免制度。"
    "不适用第90条第2款专设于终审法院法官及高等法院首席法官的立法会同意程序。"
    (fun f => f.isNonJudgeJudicialPersonnel.not.or f.previousAppointmentAndRemovalSystemMaintained)
    (externalFacts := ["是否属法官以外的其他司法人员", "是否保持原有任免制度"])

theorem art91_maintains_other_judicial_personnel_system (f : Art91Facts)
    (hnonj : f.isNonJudgeJudicialPersonnel = .established) :
    art91OtherJudicialPersonnelSystem.expected f = .established ↔
      f.previousAppointmentAndRemovalSystemMaintained = .established := by
  simp [art91OtherJudicialPersonnelSystem, LegalModel.literal, hnonj, FactStatus.not, fs_negated_or]

/-- 第 92 条：法官和其他司法人员按司法和专业才能选用及普通法地区聘用要件。 -/
@[legal_model] structure Art92Facts where
  chosenOnJudicialAndProfessionalQualities : FactStatus
  recruitedFromOutsideHk : FactStatus
  fromOtherCommonLawJurisdiction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art92JudicialMeritAndRecruitment : LegalModel (Art92Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 92) "1"
      "香港特别行政区的法官和其他司法人员，应根据其本人的司法和专业才能选用，并可从其他普通法适用地区聘用。")
    "法官和其他司法人员须依本人司法和专业才能选用；从香港以外聘用时须来自其他普通法适用地区。"
    "两院首席法官仍须受第90条第1款国籍与无外国居留权限制。"
    (fun f => f.chosenOnJudicialAndProfessionalQualities.and
      (f.recruitedFromOutsideHk.not.or f.fromOtherCommonLawJurisdiction))
    (externalFacts := ["是否根据司法和专业才能选用", "是否从香港以外聘用及是否来自其他普通法适用地区"])

theorem art92_requires_merit_and_common_law_source_if_overseas (f : Art92Facts)
    (hrec : f.recruitedFromOutsideHk = .established) :
    art92JudicialMeritAndRecruitment.expected f = .established ↔
      f.chosenOnJudicialAndProfessionalQualities = .established ∧
      f.fromOtherCommonLawJurisdiction = .established := by
  simp [art92JudicialMeritAndRecruitment, LegalModel.literal, hrec,
    FactStatus.not, fs_negated_or, FactStatus.and_eq_established_iff]

/-- 第 93 条：留用及退休/离职法官和司法人员年资与不低于原标准待遇保障要件。 -/
@[legal_model] structure Art93Facts where
  servedBeforeEstablishment : FactStatus
  seniorityRetained : FactStatus
  newPayAndBenefitsFen : Nat
  originalStandardFen : Nat
  isRetiredOrLawfullyDeparted : FactStatus
  pensionPaidRegardlessOfNationalityOrResidence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art93JudicialRetentionAndPensions : LegalModel (Art93Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 93) "1"
      "香港特别行政区成立前在香港任职的法官和其他司法人员均可留用，其年资予以保留，薪金、津贴、福利待遇和服务条件不低于原来的标准。")
    "成立前任职的法官和司法人员留用须保留年资且待遇不低于原标准；退休或合规定离职者（含成立前退休离职）不论国籍与居住地均须按不低于原标准获发退休金、酬金、津贴和福利费。"
    "金额采用整数“分”精确比较（`newPayAndBenefitsFen ≥ originalStandardFen`）。"
    (fun f =>
      let nonRegression := FactStatus.ofBool (decide (f.originalStandardFen ≤ f.newPayAndBenefitsFen))
      let retainOk := f.servedBeforeEstablishment.not.or (f.seniorityRetained.and nonRegression)
      let pensionOk := f.isRetiredOrLawfullyDeparted.not.or
        (f.pensionPaidRegardlessOfNationalityOrResidence.and nonRegression)
      retainOk.and pensionOk)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 93) "2"
        "对退休或符合规定离职的法官和其他司法人员，包括香港特别行政区成立前已退休或离职者，不论其所属国籍或居住地点，香港特别行政区政府按不低于原来的标准，向他们或其家属支付应得的退休金、酬金、津贴和福利费。")
        "第2款保障退休或符合规定离职司法人员及其家属不论国籍或居住地点的非减损给付。"
    ])
    (externalFacts := ["是否成立前任职及年资是否保留", "现行待遇与原标准（分）", "是否退休或符合规定离职及是否不论国籍居住地发放"])

theorem art93_below_original_standard_violates_art93 (f : Art93Facts)
    (hserv : f.servedBeforeEstablishment = .established)
    (hcut : f.newPayAndBenefitsFen < f.originalStandardFen) :
    art93JudicialRetentionAndPensions.expected f = .negated := by
  have hn : ¬ f.originalStandardFen ≤ f.newPayAndBenefitsFen := by omega
  simp [art93JudicialRetentionAndPensions, LegalModel.literal, hserv, hn,
    FactStatus.ofBool, FactStatus.not, fs_negated_or, fs_and_negated, fs_negated_and]

/-- 第 94 条：当地和外来律师在香港特区工作和执业规定要件。 -/
@[legal_model] structure Art94Facts where
  provisionsMadeByHksarGov : FactStatus
  refersToPreviousSystemInHk : FactStatus
  coversLocalAndOutsideLawyers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art94LawyerPracticeFramework : LegalModel (Art94Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 94) "1"
      "香港特别行政区政府可参照原在香港实行的办法，作出有关当地和外来的律师在香港特别行政区工作和执业的规定。")
    "香港特区政府可参照原有办法就当地和外来律师在港工作执业作出规定。"
    "属授权性制度规范，不预设具体执业资格考试或律师会规章细则。"
    (fun f => FactStatus.all [f.provisionsMadeByHksarGov, f.refersToPreviousSystemInHk,
      f.coversLocalAndOutsideLawyers])
    (externalFacts := ["是否由香港特区政府作出规定", "是否参照原在香港实行的办法", "是否涵盖当地和外来律师执业"])

theorem art94_lawyer_regulation_iff (f : Art94Facts) :
    art94LawyerPracticeFramework.expected f = .established ↔
      f.provisionsMadeByHksarGov = .established ∧
      f.refersToPreviousSystemInHk = .established ∧
      f.coversLocalAndOutsideLawyers = .established := by
  simp [art94LawyerPracticeFramework, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 95 条：与全国其他地区司法机关协商依法进行司法联系与协助要件。 -/
@[legal_model] structure Art95Facts where
  counterpartIsMainlandJudicialOrgan : FactStatus
  throughConsultations : FactStatus
  inAccordanceWithLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art95InterRegionalJudicialAssistance : LegalModel (Art95Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 95) "1"
      "香港特别行政区可与全国其他地区的司法机关通过协商依法进行司法方面的联系和相互提供协助。")
    "香港特区与全国其他地区司法机关开展司法联系与相互协助须通过协商并依法进行。"
    "区别于第96条涉外国司法互助（后者须中央人民政府协助或授权）。"
    (fun f => FactStatus.all [f.counterpartIsMainlandJudicialOrgan, f.throughConsultations,
      f.inAccordanceWithLaw])
    (externalFacts := ["对方是否为全国其他地区司法机关", "是否通过协商机制", "是否依法进行"])

theorem art95_mainland_judicial_assistance_requires_consultation_and_law (f : Art95Facts) :
    art95InterRegionalJudicialAssistance.expected f = .established ↔
      f.counterpartIsMainlandJudicialOrgan = .established ∧
      f.throughConsultations = .established ∧
      f.inAccordanceWithLaw = .established := by
  simp [art95InterRegionalJudicialAssistance, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 96 条：在中央人民政府协助或授权下与外国作出司法互助适当安排要件。 -/
@[legal_model] structure Art96Facts where
  counterpartIsForeignState : FactStatus
  assistedByCpg : FactStatus
  authorizedByCpg : FactStatus
  appropriateReciprocalArrangement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art96ForeignJudicialAssistance : LegalModel (Art96Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 96) "1"
      "在中央人民政府协助或授权下，香港特别行政区政府可与外国就司法互助关系作出适当安排。")
    "香港特区政府与外国作出司法互助安排必须具备中央人民政府的协助或授权。"
    "无中央协助且无中央授权时特区政府不得单方对外缔结司法互助安排。"
    (fun f => FactStatus.all [f.counterpartIsForeignState, f.assistedByCpg.or f.authorizedByCpg,
      f.appropriateReciprocalArrangement])
    (externalFacts := ["对方是否为外国", "是否获得中央人民政府协助", "是否获得中央人民政府授权", "是否作出适当司法互助安排"])

theorem art96_foreign_judicial_assistance_requires_cpg_assist_or_auth (f : Art96Facts)
    (hfor : f.counterpartIsForeignState = .established)
    (harr : f.appropriateReciprocalArrangement = .established) :
    art96ForeignJudicialAssistance.expected f = .established ↔
      f.assistedByCpg = .established ∨ f.authorizedByCpg = .established := by
  simp [art96ForeignJudicialAssistance, LegalModel.literal, hfor, harr,
    FactStatus.all_eq_established_iff, fs_or_eq_established_iff]

/-! ## 第四章第五节 区域组织（第 97 至 98 条） -/

/-- 第 97 条：非政权性区域组织的非政权属性与咨询/地区服务职能要件。 -/
@[legal_model] structure Art97Facts where
  isNonPoliticalPowerOrgan : FactStatus
  consultedOnDistrictAdminOrOtherAffairs : FactStatus
  providesCultureRecreationOrSanitationServices : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art97DistrictOrganizationNature : LegalModel (Art97Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 97) "1"
      "香港特别行政区可设立非政权性的区域组织，接受香港特别行政区政府就有关地区管理和其他事务的咨询，或负责提供文化、康乐、环境卫生等服务。")
    "区域组织必须具有非政权性，并履行接受地区管理及其他事务咨询或提供文化、康乐、环境卫生等服务职能。"
    "赋予区域组织政权性权力即与第97条相抵触。"
    (fun f => f.isNonPoliticalPowerOrgan.and
      (f.consultedOnDistrictAdminOrOtherAffairs.or f.providesCultureRecreationOrSanitationServices))
    (externalFacts := ["区域组织是否保持非政权性质", "是否承担政府咨询职能", "是否提供文化康乐环境卫生等服务"])

theorem art97_district_org_must_be_non_political_power (f : Art97Facts)
    (hpol : f.isNonPoliticalPowerOrgan = .negated) :
    art97DistrictOrganizationNature.expected f = .negated := by
  simp [art97DistrictOrganizationNature, LegalModel.literal, hpol, fs_negated_and]

/-- 第 98 条：区域组织的职权和组成方法由法律规定要件。 -/
@[legal_model] structure Art98Facts where
  powersAndFunctionsPrescribedByLaw : FactStatus
  compositionMethodPrescribedByLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art98DistrictOrgPrescribedByLaw : LegalModel (Art98Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 98) "1" "区域组织的职权和组成方法由法律规定。")
    "区域组织的职权范围与组成方法均须由香港特区法律规定。"
    "区议会选举及委任具体组成办法由本地选举法例规定。"
    (fun f => f.powersAndFunctionsPrescribedByLaw.and f.compositionMethodPrescribedByLaw)
    (externalFacts := ["区域组织职权是否由法律规定", "区域组织组成方法是否由法律规定"])

theorem art98_requires_statutory_powers_and_composition (f : Art98Facts) :
    art98DistrictOrgPrescribedByLaw.expected f = .established ↔
      f.powersAndFunctionsPrescribedByLaw = .established ∧
      f.compositionMethodPrescribedByLaw = .established := by
  simp [art98DistrictOrgPrescribedByLaw, LegalModel.literal, FactStatus.and_eq_established_iff]

/-! ## 第四章第六节 公务人员（第 99 至 104 条） -/

/-- 第 99 条：政府部门公务人员永久性居民通则、两项法定例外及尽忠职守要件。 -/
@[legal_model] structure Art99Facts where
  isHkPermanentResident : FactStatus
  coveredByArt101ForeignNationalException : FactStatus
  belowStatutoryRankThreshold : FactStatus
  dedicatedToDutiesAndResponsibleToHksarGov : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art99PublicServantResidencyAndDuty : LegalModel (Art99Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 99) "1"
      "在香港特别行政区政府各部门任职的公务人员必须是香港特别行政区永久性居民。本法第一百零一条对外籍公务人员另有规定者或法律规定某一职级以下者不在此限。")
    "政府部门公务人员须为香港永久性居民（除第101条外籍人员例外或法律规定某一职级以下者外），且均须尽忠职守并对香港特区政府负责。"
    "两项例外仅豁免永久性居民身份要件，不豁免第2款尽忠职守及对特区政府负责义务。"
    (fun f =>
      let residencyOk := f.isHkPermanentResident.or
        (f.coveredByArt101ForeignNationalException.or f.belowStatutoryRankThreshold)
      residencyOk.and f.dedicatedToDutiesAndResponsibleToHksarGov)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 99) "2"
        "公务人员必须尽忠职守，对香港特别行政区政府负责。")
        "第2款确立公务人员尽忠职守并对特区政府负责义务。"
    ])
    (externalFacts := ["是否为香港永久性居民", "是否属第101条外籍例外或法定某一职级以下", "是否尽忠职守并对特区政府负责"])

theorem art99_exceptions_never_waive_duty_to_government (f : Art99Facts)
    (hdisloyal : f.dedicatedToDutiesAndResponsibleToHksarGov = .negated) :
    art99PublicServantResidencyAndDuty.expected f = .negated := by
  simp [art99PublicServantResidencyAndDuty, LegalModel.literal, hdisloyal, fs_and_negated]

/-- 第 100 条：成立前政府各部门（包括警察部门）公务人员留用与待遇保障要件。 -/
@[legal_model] structure Art100Facts where
  servedInHkGovOrPoliceBeforeEstablishment : FactStatus
  seniorityRetained : FactStatus
  newPayAndBenefitsFen : Nat
  originalStandardFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art100PublicServantRetention : LegalModel (Art100Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 100) "1"
      "香港特别行政区成立前在香港政府各部门，包括警察部门任职的公务人员均可留用，其年资予以保留，薪金、津贴、福利待遇和服务条件不低于原来的标准。")
    "成立前在香港政府各部门（含警察部门）任职的公务人员留用时，须保留年资且薪金、津贴、福利待遇和服务条件不低于原来标准。"
    "金额按整数“分”精确核对非减损条件。"
    (fun f =>
      let nonReg := FactStatus.ofBool (decide (f.originalStandardFen ≤ f.newPayAndBenefitsFen))
      f.servedInHkGovOrPoliceBeforeEstablishment.not.or (f.seniorityRetained.and nonReg))
    (externalFacts := ["是否成立前在港府各部门或警察部门任职", "年资是否保留", "现行待遇与原标准（分）"])

theorem art100_pay_reduction_violates_art100 (f : Art100Facts)
    (hserv : f.servedInHkGovOrPoliceBeforeEstablishment = .established)
    (hcut : f.newPayAndBenefitsFen < f.originalStandardFen) :
    art100PublicServantRetention.expected f = .negated := by
  have hn : ¬ f.originalStandardFen ≤ f.newPayAndBenefitsFen := by omega
  simp [art100PublicServantRetention, LegalModel.literal, hserv, hn,
    FactStatus.ofBool, FactStatus.not, fs_negated_or, fs_and_negated]

/-- 第 101 条第 1 款明列的必须由无外国居留权香港永久性居民中国公民担任的主要官员职级。 -/
@[legal_model, legal_non_action] inductive Art101ReservedPrincipalPost where
  | secretariesAndDeputySecretaries
  | directorsOfBureaux
  | commissionerAgainstCorruption
  | directorOfAudit
  | commissionerOfPolice
  | directorOfImmigration
  | commissionerOfCustomsAndExcise
  deriving DecidableEq, Repr

@[legal_model] def art101ReservedPrincipalPosts : LegalModel (List Art101ReservedPrincipalPost) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 101) "1"
      "香港特别行政区政府可任用原香港公务人员中的或持有香港特别行政区永久性居民身份证的英籍和其他外籍人士担任政府部门的各级公务人员，但下列各职级的官员必须由在外国无居留权的香港特别行政区永久性居民中的中国公民担任：各司司长、副司长，各局局长，廉政专员，审计署署长，警务处处长，入境事务处处长，海关关长。")
    "第101条第1款明列七项（涵盖司长副司长、局长及五大纪律/独立部门首长）排他保留予无外国居留权香港永久性居民中国公民担任的主要官员职级。"
    "该目录与第48条第5项完全对应，且须与第61条连续通常居住满十五年要件累加适用。"
    [.secretariesAndDeputySecretaries, .directorsOfBureaux, .commissionerAgainstCorruption,
     .directorOfAudit, .commissionerOfPolice, .directorOfImmigration, .commissionerOfCustomsAndExcise]

@[legal_model] def art101ReservedPrincipalPostTerms : LegalModel.EnumerationMapping art101ReservedPrincipalPosts :=
  art101ReservedPrincipalPosts.mapAtoms [
    ("各司司长、副司长", .secretariesAndDeputySecretaries),
    ("各局局长", .directorsOfBureaux),
    ("廉政专员", .commissionerAgainstCorruption),
    ("审计署署长", .directorOfAudit),
    ("警务处处长", .commissionerOfPolice),
    ("入境事务处处长", .directorOfImmigration),
    ("海关关长", .commissionerOfCustomsAndExcise)
  ]

/-- 第 101 条区分的四类政府部门任职路径（保留主要官员职级、一般公务人员、外籍顾问、必要时区外合格专门和技术职务）。 -/
@[legal_model, legal_non_action] inductive Art101PostKind where
  | reservedPrincipalPost
  | generalPublicServant
  | foreignAdviser
  | outsideSpecializedTechnicalPost
  deriving DecidableEq, Repr

@[legal_model] def art101PostKinds : LegalModel (List Art101PostKind) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 101) "2"
      "香港特别行政区政府还可聘请英籍和其他外籍人士担任政府部门的顾问，必要时并可从香港特别行政区以外聘请合格人员担任政府部门的专门和技术职务。上述外籍人士只能以个人身份受聘，对香港特别行政区政府负责。")
    "第101条第1至2款将政府部门任职区分为四类路径：保留主要官员职级、一般各级公务人员、外籍顾问，以及必要时从香港特区以外聘请的合格专门和技术职务。"
    "外籍顾问与区外专门技术职务要件有别：后者须额外满足“必要时”及“合格人员”两项前提，不得与顾问路径混同。"
    [.reservedPrincipalPost, .generalPublicServant, .foreignAdviser, .outsideSpecializedTechnicalPost]
    (methods := [.literal, .systematic])
    (supporting := [art101ReservedPrincipalPosts.asRelatedSupport "第1款区分一般公务人员与七项保留主要官员职级。"])

@[legal_model] def art101PostKindTerms : LegalModel.EnumerationMapping art101PostKinds :=
  art101PostKinds.mapAtoms [
    ("下列各职级的官员", .reservedPrincipalPost),
    ("政府部门的各级公务人员", .generalPublicServant),
    ("政府部门的顾问", .foreignAdviser),
    ("必要时并可从香港特别行政区以外聘请合格人员担任政府部门的专门和技术职务", .outsideSpecializedTechnicalPost)
  ]

/-- 第 101 条：外籍公务人员任用、保留主要官员职级限制、外籍顾问与必要时区外合格专门技术职务要件。 -/
@[legal_model] structure Art101Facts where
  postKind : Art101PostKind
  isChineseCitizen : FactStatus
  isHkPermanentResident : FactStatus
  hasForeignRightOfAbode : FactStatus
  isFormerHkPublicServantOrHoldsPermanentId : FactStatus
  necessityForOutsideRecruitment : FactStatus
  candidateQualifiedForSpecializedTechPost : FactStatus
  employedInIndividualCapacityResponsibleToGov : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art101ForeignPublicServantsAndReservedPosts : LegalModel (Art101Facts → FactStatus) :=
  art101PostKinds.withExpected
    (fun f =>
      match f.postKind with
      | .reservedPrincipalPost =>
        FactStatus.all [f.isChineseCitizen, f.isHkPermanentResident, f.hasForeignRightOfAbode.not]
      | .generalPublicServant =>
        (f.isChineseCitizen.and f.isHkPermanentResident).or f.isFormerHkPublicServantOrHoldsPermanentId
      | .foreignAdviser =>
        f.employedInIndividualCapacityResponsibleToGov
      | .outsideSpecializedTechnicalPost =>
        FactStatus.all [f.necessityForOutsideRecruitment,
          f.candidateQualifiedForSpecializedTechPost,
          f.employedInIndividualCapacityResponsibleToGov])
    "列入第101条第1款保留职级者必须为无外国居留权的香港永久性居民中的中国公民；非保留一般公务人员可由永久性居民中国公民或原香港公务人员/持永久性居民身份证外籍人士担任；外籍顾问须以个人身份受聘并对特区政府负责；从香港特区以外聘请专门和技术职务人员除个人受聘与对政府负责外，还须满足“必要时”及“合格人员”两项独立前提。"
    "单独满足第101条第1款保留职级资格不自动替代第61条连续通常居住满15年条件（见下方跨条定理）；顾问路径与区外专技路径严格分列。"

/-- 跨条累加核对定理（第 61 条 vs 第 101 条第 1 款）：
一名无外国居留权的香港永久性居民中国公民若在港连续通常居住仅满 10 年（不足 15 年），
单独检验第 101 条第 1 款保留职级国籍居留条件时通过（`.established`），但检验第 61 条主要官员资格时失败（`.negated`），
证明两条文对主要官员资格构成不可互代之累加门槛。 -/
theorem art61_art101_principal_official_fifteen_year_asymmetry :
    art101ForeignPublicServantsAndReservedPosts.expected
      ⟨.reservedPrincipalPost, .established, .established, .negated, .established,
       .negated, .negated, .established⟩ = .established ∧
    art61PrincipalOfficialQualification.expected
      ⟨.established, .established, some 10, .negated⟩ = .negated := by
  decide

/-- 第 101 条第 2 款外籍顾问与区外专门技术职务分离定理：
（1）区外专门技术职务必须同时具备必要性、人员合格及个人身份受聘对政府负责三项要件，缺任一项为 `.negated`，未明时保持 `.undetermined`；
（2）外籍顾问路径仅须个人身份受聘并对政府负责，不受区外专技必要性及专技资格字段约束（保留顾问对照）。 -/
theorem art101_outside_specialist_requires_necessity_and_qualification (f : Art101Facts) :
    (f.postKind = .outsideSpecializedTechnicalPost →
      (art101ForeignPublicServantsAndReservedPosts.expected f = .established ↔
        f.necessityForOutsideRecruitment = .established ∧
        f.candidateQualifiedForSpecializedTechPost = .established ∧
        f.employedInIndividualCapacityResponsibleToGov = .established) ∧
      (art101ForeignPublicServantsAndReservedPosts.expected f = .negated ↔
        f.necessityForOutsideRecruitment = .negated ∨
        f.candidateQualifiedForSpecializedTechPost = .negated ∨
        f.employedInIndividualCapacityResponsibleToGov = .negated)) ∧
    (f.postKind = .foreignAdviser →
      art101ForeignPublicServantsAndReservedPosts.expected f = f.employedInIndividualCapacityResponsibleToGov) := by
  refine ⟨?_, ?_⟩
  · intro hk
    simp [art101ForeignPublicServantsAndReservedPosts, LegalModel.withExpected, art101PostKinds,
      LegalModel.literal, hk, FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff,
      fs_all_nil_eq_negated_iff]
  · intro hk
    simp [art101ForeignPublicServantsAndReservedPosts, LegalModel.withExpected, art101PostKinds,
      LegalModel.literal, hk]

/-- 第 102 条：退休或符合规定离职公务人员不论国籍或居住地点的待遇保障要件。 -/
@[legal_model] structure Art102Facts where
  isRetiredOrLawfullyDepartedPublicServant : FactStatus
  paidRegardlessOfNationalityOrResidence : FactStatus
  paidAmountFen : Nat
  originalStandardFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art102PublicServantPensions : LegalModel (Art102Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 102) "1"
      "对退休或符合规定离职的公务人员，包括香港特别行政区成立前退休或符合规定离职的公务人员，不论其所属国籍或居住地点，香港特别行政区政府按不低于原来的标准向他们或其家属支付应得的退休金、酬金、津贴和福利费。")
    "退休或合规定离职公务人员（含成立前退休离职）及其家属，不论国籍或居住地点，均须按不低于原标准获发应得退休金、酬金、津贴和福利费。"
    "以国籍或移居境外为由停发或扣减至低于原标准即违反第102条。"
    (fun f =>
      let nonReg := FactStatus.ofBool (decide (f.originalStandardFen ≤ f.paidAmountFen))
      f.isRetiredOrLawfullyDepartedPublicServant.not.or
        (f.paidRegardlessOfNationalityOrResidence.and nonReg))
    (externalFacts := ["是否属退休或符合规定离职公务人员", "是否不论国籍与居住地点发放", "实发金额与原标准（分）"])

theorem art102_residency_based_pension_denial_barred (f : Art102Facts)
    (hret : f.isRetiredOrLawfullyDepartedPublicServant = .established)
    (hdisc : f.paidRegardlessOfNationalityOrResidence = .negated) :
    art102PublicServantPensions.expected f = .negated := by
  simp [art102PublicServantPensions, LegalModel.literal, hret, hdisc,
    FactStatus.not, fs_negated_or, fs_negated_and]

/-- 第 103 条：公务人员按资格经验才能任用提升、原有管理制度保留及排除外籍特权待遇要件。 -/
@[legal_model] structure Art103Facts where
  meritBasedOnQualificationExperienceAbility : FactStatus
  previousCivilServiceSystemAndBodiesMaintained : FactStatus
  retainsForeignNationalPrivilegeProvisions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art103CivilServiceMeritAndNoForeignPrivilege : LegalModel (Art103Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 103) "1"
      "公务人员应根据其本人的资格、经验和才能予以任用和提升，香港原有关于公务人员的招聘、雇用、考核、纪律、培训和管理的制度，包括负责公务人员的任用、薪金、服务条件的专门机构，除有关给予外籍人员特权待遇的规定外，予以保留。")
    "公务人员任用提升须以资格、经验和才能为准，原有管理制度与专门机构予以保留，但必须剔除给予外籍人员特权待遇的规定。"
    "继续保留外籍人员特权待遇即违反第103条但书。"
    (fun f => FactStatus.all [f.meritBasedOnQualificationExperienceAbility,
      f.previousCivilServiceSystemAndBodiesMaintained,
      f.retainsForeignNationalPrivilegeProvisions.not])
    (externalFacts := ["是否按资格经验才能任用提升", "原有管理制度与专门机构是否保留", "是否仍保留给予外籍人员特权待遇的规定"])

theorem art103_forbids_retaining_foreign_privilege (f : Art103Facts)
    (hpriv : f.retainsForeignNationalPrivilegeProvisions = .established) :
    art103CivilServiceMeritAndNoForeignPrivilege.expected f = .negated := by
  simp [art103CivilServiceMeritAndNoForeignPrivilege, LegalModel.literal, hpriv,
    FactStatus.all, FactStatus.not, fs_and_negated, fs_negated_and]

/-- 第 104 条明列的就职时必须依法宣誓的六类公职人员。 -/
@[legal_model, legal_non_action] inductive Art104OathOffice where
  | chiefExecutive
  | principalOfficial
  | executiveCouncilMember
  | legCoMember
  | judge
  | otherJudicialPersonnel
  deriving DecidableEq, Repr

@[legal_model] def art104OathOffices : LegalModel (List Art104OathOffice) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 104) "1"
      "香港特别行政区行政长官、主要官员、行政会议成员、立法会议员、各级法院法官和其他司法人员在就职时必须依法宣誓拥护中华人民共和国香港特别行政区基本法，效忠中华人民共和国香港特别行政区。")
    "第104条明列六类公职人员在就职时必须依法宣誓拥护基本法、效忠中华人民共和国香港特别行政区。"
    "2016年全国人大常委会关于第104条的解释进一步阐明拒绝宣誓或故意宣读不一致誓言即丧失就任资格且不得重新安排宣誓。"
    [.chiefExecutive, .principalOfficial, .executiveCouncilMember,
     .legCoMember, .judge, .otherJudicialPersonnel]

@[legal_model] def art104OathOfficeTerms : LegalModel.EnumerationMapping art104OathOffices :=
  art104OathOffices.mapAtoms [
    ("行政长官", .chiefExecutive),
    ("主要官员", .principalOfficial),
    ("行政会议成员", .executiveCouncilMember),
    ("立法会议员", .legCoMember),
    ("各级法院法官", .judge),
    ("其他司法人员", .otherJudicialPersonnel)
  ]

/-- 第 104 条：六类公职人员就职依法宣誓要件。 -/
@[legal_model] structure Art104Facts where
  office : Art104OathOffice
  tookOathInAccordanceWithLaw : FactStatus
  upholdsHkBasicLaw : FactStatus
  allegianceToHksarOfPrc : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art104MandatoryOathOfOffice : LegalModel (Art104Facts → FactStatus) :=
  art104OathOffices.withExpected
    (fun f =>
      let listed := FactStatus.ofBool (art104OathOffices.expected.contains f.office)
      FactStatus.all [listed, f.tookOathInAccordanceWithLaw, f.upholdsHkBasicLaw,
        f.allegianceToHksarOfPrc])
    "第104条明列的全部六类公职人员就职时均必须依法宣誓并完整涵盖拥护基本法与效忠中华人民共和国香港特别行政区两项法定内容。"
    "监誓人审查无效宣誓的具体程序由香港本地宣誓及声明条例及2016年全国人大常委会释法衔接适用。"

theorem art104_oath_requires_lawfulness_and_both_pledges (f : Art104Facts) :
    art104MandatoryOathOfOffice.expected f = .established ↔
      f.tookOathInAccordanceWithLaw = .established ∧
      f.upholdsHkBasicLaw = .established ∧
      f.allegianceToHksarOfPrc = .established := by
  have hmem : f.office ∈ art104OathOffices.expected := by
    cases h : f.office <;> decide
  simp [art104MandatoryOathOfOffice, LegalModel.withExpected, hmem, FactStatus.ofBool,
    FactStatus.all_eq_established_iff]

/-! ## 全输出字段三态普遍刻画定理（第 80 至 104 条） -/

theorem art80_to_art104_full_tristate_spec
    (f80 : Art80Facts) (f81 : Art81Facts) (f82 : Art82Facts) (f83 : Art83Facts)
    (f84 : Art84Facts) (f85 : Art85Facts) (f86 : Art86Facts) (f87 : Art87Facts)
    (f88 : Art88Facts) (f89 : Art89Facts) (f90 : Art90Facts) (f91 : Art91Facts)
    (f92 : Art92Facts) (f93 : Art93Facts) (f94 : Art94Facts) (f95 : Art95Facts)
    (f96 : Art96Facts) (f97 : Art97Facts) (f98 : Art98Facts) (f99 : Art99Facts)
    (f100 : Art100Facts) (f101 : Art101Facts) (f102 : Art102Facts) (f103 : Art103Facts)
    (f104 : Art104Facts) :
    (art80JudicialOrganStatus.expected f80 = .negated ↔
      f80.isHksarCourt = .negated ∨ f80.exercisesJudicialPower = .negated) ∧
    (art81JudicialSystemRetention.expected f81 =
      FactStatus.all [.established,
        (match f81.courtTier with | .highCourt => f81.highCourtHasAppealAndFirstInstance | _ => .established),
        f81.departsFromPreviousJudicialSystem.not.or f81.changeCausedByEstablishingCfa]) ∧
    (art82FinalAdjudicationAndOverseasJudges.expected f82 = .established ↔
      f82.exercisedByCfa = .established ∧
      (f82.invitesOutsideJudge = .negated ∨
        (f82.fromOtherCommonLawJurisdiction = .established ∧ f82.invitedAsRequiredByCfa = .established))) ∧
    (art82FinalAdjudicationAndOverseasJudges.expected f82 = .negated ↔
      f82.exercisedByCfa = .negated ∨
      (f82.invitesOutsideJudge = .established ∧
        (f82.fromOtherCommonLawJurisdiction = .negated ∨ f82.invitedAsRequiredByCfa = .negated))) ∧
    (art83CourtStructureByLaw.expected f83 = .negated ↔
      f83.courtStructurePrescribedByLaw = .negated ∨ f83.courtPowersPrescribedByLaw = .negated) ∧
    (art84ApplicableLawAndPrecedentReference.expected f84 = .established ↔
      f84.appliesArt18ApplicableLaws = .established ∧
      (f84.refersToOutsidePrecedent = .negated ∨ f84.precedentFromOtherCommonLawJurisdiction = .established)) ∧
    (art84ApplicableLawAndPrecedentReference.expected f84 = .negated ↔
      f84.appliesArt18ApplicableLaws = .negated ∨
      (f84.refersToOutsidePrecedent = .established ∧ f84.precedentFromOtherCommonLawJurisdiction = .negated)) ∧
    ((art85JudicialIndependenceAndImmunity.expected f85).judicialIndependenceCompliant =
      f85.adjudicatesIndependentlyWithoutInterference) ∧
    ((art85JudicialIndependenceAndImmunity.expected f85).immuneFromLegalAction = .established ↔
      f85.isJudicialOfficer = .established ∧ f85.actInPerformanceOfJudicialFunctions = .established) ∧
    ((art85JudicialIndependenceAndImmunity.expected f85).immuneFromLegalAction = .negated ↔
      f85.isJudicialOfficer = .negated ∨ f85.actInPerformanceOfJudicialFunctions = .negated) ∧
    (art86JuryTrialPrinciple.expected f86 = .negated ↔
      f86.previousJuryTrialPrincipleMaintained = .negated ∧ f86.statutoryExceptionApplicable = .negated) ∧
    (art87FairTrialAndPresumptionOfInnocence.expected f87 = .established ↔
      f87.previousProceduralPrinciplesAndRightsPreserved = .established ∧
      (f87.lawfullyArrested = .negated ∨
        (f87.fairTrialWithoutDelayProvided = .established ∧ f87.presumedInnocentUntilConvictedByCourt = .established))) ∧
    (art87FairTrialAndPresumptionOfInnocence.expected f87 = .negated ↔
      f87.previousProceduralPrinciplesAndRightsPreserved = .negated ∨
      (f87.lawfullyArrested = .established ∧
        (f87.fairTrialWithoutDelayProvided = .negated ∨ f87.presumedInnocentUntilConvictedByCourt = .negated))) ∧
    (art88JudgeAppointment.expected f88 = .negated ↔
      f88.recommendedByIndependentCommission = .negated ∨
      f88.commissionIncludesLocalJudgesLegalProfessionAndEminentPersons = .negated ∨
      f88.appointedByCe = .negated) ∧
    (art89JudgeRemoval.expected f89 =
      FactStatus.all [f89.inabilityToDischargeDuties.or f89.misbehaviour,
        f89.tribunalAppointedByProperAuthority,
        geNatStatus f89.tribunalLocalJudgeCount (if f89.isChiefJusticeOfCfa then 5 else 3),
        f89.tribunalRecommendedRemoval, f89.removedByCe]) ∧
    ((art90SeniorJudgesQualificationAndApproval.expected f90).chiefJudgeNationalityQualified =
      if f90.isChiefJusticeOfCfaOrChiefJudgeOfHighCourt then
        FactStatus.all [f90.isChineseCitizen, f90.isHkPermanentResident, f90.hasForeignRightOfAbode.not]
      else .established) ∧
    ((art90SeniorJudgesQualificationAndApproval.expected f90).seniorJudgeProcedureCompliant =
      if f90.isCfaJudgeOrChiefJudgeOfHighCourt then
        FactStatus.all [f90.art88Or89ProcedureCompleted, f90.endorsedByLegCo, f90.reportedToNpcscForRecord]
      else f90.art88Or89ProcedureCompleted) ∧
    (art91OtherJudicialPersonnelSystem.expected f91 = .established ↔
      f91.isNonJudgeJudicialPersonnel = .negated ∨
      f91.previousAppointmentAndRemovalSystemMaintained = .established) ∧
    (art91OtherJudicialPersonnelSystem.expected f91 = .negated ↔
      f91.isNonJudgeJudicialPersonnel = .established ∧
      f91.previousAppointmentAndRemovalSystemMaintained = .negated) ∧
    (art92JudicialMeritAndRecruitment.expected f92 = .established ↔
      f92.chosenOnJudicialAndProfessionalQualities = .established ∧
      (f92.recruitedFromOutsideHk = .negated ∨ f92.fromOtherCommonLawJurisdiction = .established)) ∧
    (art92JudicialMeritAndRecruitment.expected f92 = .negated ↔
      f92.chosenOnJudicialAndProfessionalQualities = .negated ∨
      (f92.recruitedFromOutsideHk = .established ∧ f92.fromOtherCommonLawJurisdiction = .negated)) ∧
    (art93JudicialRetentionAndPensions.expected f93 = .established ↔
      (f93.servedBeforeEstablishment = .negated ∨
        (f93.seniorityRetained = .established ∧ f93.originalStandardFen ≤ f93.newPayAndBenefitsFen)) ∧
      (f93.isRetiredOrLawfullyDeparted = .negated ∨
        (f93.pensionPaidRegardlessOfNationalityOrResidence = .established ∧
          f93.originalStandardFen ≤ f93.newPayAndBenefitsFen))) ∧
    (art93JudicialRetentionAndPensions.expected f93 = .negated ↔
      (f93.servedBeforeEstablishment = .established ∧
        (f93.seniorityRetained = .negated ∨ f93.newPayAndBenefitsFen < f93.originalStandardFen)) ∨
      (f93.isRetiredOrLawfullyDeparted = .established ∧
        (f93.pensionPaidRegardlessOfNationalityOrResidence = .negated ∨
          f93.newPayAndBenefitsFen < f93.originalStandardFen))) ∧
    (art94LawyerPracticeFramework.expected f94 = .negated ↔
      f94.provisionsMadeByHksarGov = .negated ∨ f94.refersToPreviousSystemInHk = .negated ∨
      f94.coversLocalAndOutsideLawyers = .negated) ∧
    (art95InterRegionalJudicialAssistance.expected f95 = .negated ↔
      f95.counterpartIsMainlandJudicialOrgan = .negated ∨ f95.throughConsultations = .negated ∨
      f95.inAccordanceWithLaw = .negated) ∧
    (art96ForeignJudicialAssistance.expected f96 = .established ↔
      f96.counterpartIsForeignState = .established ∧
      (f96.assistedByCpg = .established ∨ f96.authorizedByCpg = .established) ∧
      f96.appropriateReciprocalArrangement = .established) ∧
    (art96ForeignJudicialAssistance.expected f96 = .negated ↔
      f96.counterpartIsForeignState = .negated ∨
      (f96.assistedByCpg = .negated ∧ f96.authorizedByCpg = .negated) ∨
      f96.appropriateReciprocalArrangement = .negated) ∧
    (art97DistrictOrganizationNature.expected f97 = .established ↔
      f97.isNonPoliticalPowerOrgan = .established ∧
      (f97.consultedOnDistrictAdminOrOtherAffairs = .established ∨
        f97.providesCultureRecreationOrSanitationServices = .established)) ∧
    (art97DistrictOrganizationNature.expected f97 = .negated ↔
      f97.isNonPoliticalPowerOrgan = .negated ∨
      (f97.consultedOnDistrictAdminOrOtherAffairs = .negated ∧
        f97.providesCultureRecreationOrSanitationServices = .negated)) ∧
    (art98DistrictOrgPrescribedByLaw.expected f98 = .negated ↔
      f98.powersAndFunctionsPrescribedByLaw = .negated ∨ f98.compositionMethodPrescribedByLaw = .negated) ∧
    (art99PublicServantResidencyAndDuty.expected f99 = .established ↔
      (f99.isHkPermanentResident = .established ∨
       f99.coveredByArt101ForeignNationalException = .established ∨
       f99.belowStatutoryRankThreshold = .established) ∧
      f99.dedicatedToDutiesAndResponsibleToHksarGov = .established) ∧
    (art99PublicServantResidencyAndDuty.expected f99 = .negated ↔
      (f99.isHkPermanentResident = .negated ∧
       f99.coveredByArt101ForeignNationalException = .negated ∧
       f99.belowStatutoryRankThreshold = .negated) ∨
      f99.dedicatedToDutiesAndResponsibleToHksarGov = .negated) ∧
    (art100PublicServantRetention.expected f100 = .established ↔
      f100.servedInHkGovOrPoliceBeforeEstablishment = .negated ∨
        (f100.seniorityRetained = .established ∧ f100.originalStandardFen ≤ f100.newPayAndBenefitsFen)) ∧
    (art100PublicServantRetention.expected f100 = .negated ↔
      f100.servedInHkGovOrPoliceBeforeEstablishment = .established ∧
        (f100.seniorityRetained = .negated ∨ f100.newPayAndBenefitsFen < f100.originalStandardFen)) ∧
    (art101ForeignPublicServantsAndReservedPosts.expected f101 =
      match f101.postKind with
      | .reservedPrincipalPost =>
        FactStatus.all [f101.isChineseCitizen, f101.isHkPermanentResident, f101.hasForeignRightOfAbode.not]
      | .generalPublicServant =>
        (f101.isChineseCitizen.and f101.isHkPermanentResident).or f101.isFormerHkPublicServantOrHoldsPermanentId
      | .foreignAdviser =>
        f101.employedInIndividualCapacityResponsibleToGov
      | .outsideSpecializedTechnicalPost =>
        FactStatus.all [f101.necessityForOutsideRecruitment,
          f101.candidateQualifiedForSpecializedTechPost,
          f101.employedInIndividualCapacityResponsibleToGov]) ∧
    (art102PublicServantPensions.expected f102 = .established ↔
      f102.isRetiredOrLawfullyDepartedPublicServant = .negated ∨
        (f102.paidRegardlessOfNationalityOrResidence = .established ∧
          f102.originalStandardFen ≤ f102.paidAmountFen)) ∧
    (art102PublicServantPensions.expected f102 = .negated ↔
      f102.isRetiredOrLawfullyDepartedPublicServant = .established ∧
        (f102.paidRegardlessOfNationalityOrResidence = .negated ∨
          f102.paidAmountFen < f102.originalStandardFen)) ∧
    (art103CivilServiceMeritAndNoForeignPrivilege.expected f103 = .established ↔
      f103.meritBasedOnQualificationExperienceAbility = .established ∧
      f103.previousCivilServiceSystemAndBodiesMaintained = .established ∧
      f103.retainsForeignNationalPrivilegeProvisions = .negated) ∧
    (art103CivilServiceMeritAndNoForeignPrivilege.expected f103 = .negated ↔
      f103.meritBasedOnQualificationExperienceAbility = .negated ∨
      f103.previousCivilServiceSystemAndBodiesMaintained = .negated ∨
      f103.retainsForeignNationalPrivilegeProvisions = .established) ∧
    (art104MandatoryOathOfOffice.expected f104 = .negated ↔
      f104.tookOathInAccordanceWithLaw = .negated ∨
      f104.upholdsHkBasicLaw = .negated ∨
      f104.allegianceToHksarOfPrc = .negated) := by
  have h81 : f81.courtTier ∈ art81CourtTiers.expected := by
    cases h : f81.courtTier <;> decide
  have h104 : f104.office ∈ art104OathOffices.expected := by
    cases h : f104.office <;> decide
  have htrue : FactStatus.ofBool true = .established := rfl
  simp [art80JudicialOrganStatus, art81JudicialSystemRetention,
    art82FinalAdjudicationAndOverseasJudges, art83CourtStructureByLaw,
    art84ApplicableLawAndPrecedentReference, art85JudicialIndependenceAndImmunity,
    art86JuryTrialPrinciple, art87FairTrialAndPresumptionOfInnocence, art88JudgeAppointment,
    art89JudgeRemoval, art90SeniorJudgesQualificationAndApproval, art91OtherJudicialPersonnelSystem,
    art92JudicialMeritAndRecruitment, art93JudicialRetentionAndPensions, art94LawyerPracticeFramework,
    art95InterRegionalJudicialAssistance, art96ForeignJudicialAssistance,
    art97DistrictOrganizationNature, art98DistrictOrgPrescribedByLaw, art99PublicServantResidencyAndDuty,
    art100PublicServantRetention, art101ForeignPublicServantsAndReservedPosts, art102PublicServantPensions,
    art103CivilServiceMeritAndNoForeignPrivilege, art104MandatoryOathOfOffice,
    LegalModel.literal, LegalModel.withExpected, h81, h104, htrue,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff, Nat.not_le]

end CnLaw.Semantics.Constitutional.HongKongBasicLaw.JudiciaryDistrictsAndCivilService
