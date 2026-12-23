import CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common

/-!
# 《中华人民共和国澳门特别行政区基本法》第四章第四节至第七节：司法机关、市政机构、公务人员与宣誓效忠（第 82–102 条）

- **正式法名**：中华人民共和国澳门特别行政区基本法（全国目录 `cn_02_024`）
- **版本与施行日期**：1993-03-31 通过并公布，1999-12-20 施行
- **已建模条款**：第 82 条至第 102 条（共 21 条）
- **阅读导航**：
  1. 第 82–86 条：法院行使审判权与独立审判、三级法院架构（初级/中级/终审）与终审权、初级法院专门法庭与刑事起诉法庭保留、行政法院行政及税务诉讼管辖与上诉中级法院；
  2. 第 87–89 条：法官独立委员会推荐与专业标准（允许聘用外籍法官）、普通法官免职两事由及至少 3 名当地法官审议庭 vs 终审法院法官免职立法会议员审议委员会之文本不对称定理、终审法院院长及法官任免报全国人大常委会备案、终审法院院长中国籍永久性居民资格、法官除第 19 条第 3 款外不听从命令与职务豁免及兼职禁令；
  3. 第 90–94 条：检察院独立行使检察职能、检察长中国籍永久性居民与中央任命、检察官任命、司法辅助人员留任制度、当地及外来律师执业、与内地司法协助协商、与外国司法互助须中央协助和授权；
  4. 第 95–96 条：非政权性市政机构受托提供文化康乐环境卫生服务及咨询意见、职权组成由法律规定；
  5. 第 97–100 条：公务人员永久性居民原则与四类法定例外、留用原公务人员薪金津贴福利不低于原标准（精确整数分）及年资与退休金赡养费不受国籍居住地限制保障、葡籍及其他外籍人士以个人身份受聘、凭资格经验才能任用提升；
  6. 第 101–102 条：六类公职人员拥护基本法与效忠澳门特区宣誓义务，及五类高层公职人员额外效忠中华人民共和国宣誓义务的分层定理。
-/

namespace CnLaw.Semantics.Constitutional.MacaoBasicLaw.JudiciaryAndPublicService

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common

/-! ## 第 82–86 条：法院审判权、独立审判、三级法院体系与行政法院 -/

/-- 第 82 条：澳门特区法院行使审判权。 -/
@[legal_model] structure Art82JudicialPowerFacts where
  isMacaoSarCourt : FactStatus
  exercisesAdjudicativePower : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art82CourtJudicialPower : LegalModel (Art82JudicialPowerFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 82) "1" "澳门特别行政区法院行使审判权。")
    "澳门特别行政区审判权专属澳门特别行政区法院行使。"
    "不受行政或立法机关代行审判。"
    (fun f => FactStatus.and f.isMacaoSarCourt f.exercisesAdjudicativePower)

theorem art82_court_power_iff (c a : FactStatus) :
    (art82CourtJudicialPower.expected ⟨c, a⟩ = .established ↔
      c = .established ∧ a = .established) ∧
    (art82CourtJudicialPower.expected ⟨c, a⟩ = .negated ↔
      c = .negated ∨ a = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff c a, and_eq_negated_iff c a⟩

/-- 第 83 条：法院独立进行审判，只服从法律，不受任何干涉。 -/
@[legal_model] structure Art83IndependenceFacts where
  subordinateOnlyToLaw : FactStatus
  subjectToExternalInterference : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art83JudicialIndependence : LegalModel (Art83IndependenceFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 83) "1" "澳门特别行政区法院独立进行审判，只服从法律，不受任何干涉。")
    "法院审判必须只服从法律且不受任何干涉。"
    "第19条第3款关于国防、外交国家行为事实证明文件的约束力另见第89条第1款明文但书。"
    (fun f => unlessException f.subordinateOnlyToLaw f.subjectToExternalInterference)

theorem art83_interference_violates_independence (f : Art83IndependenceFacts) :
    art83JudicialIndependence.expected f =
      unlessException f.subordinateOnlyToLaw f.subjectToExternalInterference ∧
    art83JudicialIndependence.expected ⟨f.subordinateOnlyToLaw, .established⟩ = .negated ∧
    art83JudicialIndependence.expected ⟨.established, .negated⟩ = .established := by
  cases f with
  | mk s i =>
    cases s <;> cases i <;> decide

/-- 第 84 条明列的三级普通法院。 -/
@[legal_model, legal_non_action] inductive Art84CourtTier where
  | primaryCourt        -- 初级法院
  | intermediateCourt   -- 中级法院
  | courtOfFinalAppeal  -- 终审法院
  deriving DecidableEq, Repr

@[legal_model] def art84CourtTiers : LegalModel (List Art84CourtTier) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 84) "1" "澳门特别行政区设立初级法院、中级法院和终审法院。")
    "第84条设立初级法院、中级法院和终审法院三级架构，并将终审权排他性赋予终审法院。"
    "法院的组织、职权和运作由澳门本地法律规定。"
    [.primaryCourt, .intermediateCourt, .courtOfFinalAppeal]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 84) "2" "澳门特别行政区终审权属于澳门特别行政区终审法院。") "第84条第2款明定终审权归属。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 84) "3" "澳门特别行政区法院的组织、职权和运作由法律规定。") "第84条第3款规定法律保留。"
    ])

@[legal_model] def art84CourtTiersMap : LegalModel.EnumerationMapping art84CourtTiers :=
  art84CourtTiers.mapAtoms [
    ("初级法院", .primaryCourt),
    ("中级法院", .intermediateCourt),
    ("终审法院", .courtOfFinalAppeal)
  ]

@[legal_model] def art84HoldsFinalAdjudication : LegalModel (Art84CourtTier → Bool) :=
  art84CourtTiers.withExpected
    (fun c => c == .courtOfFinalAppeal)
    (conclusion := "三级法院中仅终审法院享有澳门特别行政区终审权。")

theorem art84_only_cfa_has_final_adjudication (t : Art84CourtTier) :
    (art84HoldsFinalAdjudication.expected t = true ↔ t = .courtOfFinalAppeal) ∧
    art84HoldsFinalAdjudication.expected .primaryCourt = false ∧
    art84HoldsFinalAdjudication.expected .intermediateCourt = false ∧
    art84HoldsFinalAdjudication.expected .courtOfFinalAppeal = true := by
  cases t <;> decide

/-- 第 85 条初级法院专门法庭与刑事起诉法庭制度保留核定事实。 -/
@[legal_model] structure Art85PrimaryCourtFacts where
  specializedTribunalsByNeed : FactStatus
  criminalInstructionTribunalRetained : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art85PrimaryCourtStructure : LegalModel (Art85PrimaryCourtFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 85) "2" "原刑事起诉法庭的制度继续保留。")
    "初级法院可根据需要设若干专门法庭，且原刑事起诉法庭制度必须继续保留。"
    "两款合并校验专门法庭设立及刑事起诉法庭保留。"
    (fun f => FactStatus.and f.specializedTribunalsByNeed f.criminalInstructionTribunalRetained)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 85) "1" "澳门特别行政区初级法院可根据需要设立若干专门法庭。")
        "第85条第1款授权初级法院按需设立专门法庭。"
    ])

theorem art85_criminal_instruction_tribunal_mandatory (f : Art85PrimaryCourtFacts) :
    art85PrimaryCourtStructure.expected f =
      FactStatus.and f.specializedTribunalsByNeed f.criminalInstructionTribunalRetained ∧
    art85PrimaryCourtStructure.expected ⟨f.specializedTribunalsByNeed, .negated⟩ = .negated ∧
    art85PrimaryCourtStructure.expected ⟨.established, .established⟩ = .established := by
  cases f with
  | mk s c =>
    cases s <;> cases c <;> decide

/-- 第 86 条行政法院管辖的两类诉讼。 -/
@[legal_model, legal_non_action] inductive Art86AdminCourtCaseKind where
  | administrativeLitigation -- 行政诉讼
  | taxLitigation            -- 税务诉讼
  deriving DecidableEq, Repr

@[legal_model] def art86AdminCourtCases : LegalModel (List Art86AdminCourtCaseKind) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 86) "1" "澳门特别行政区设立行政法院。行政法院是管辖行政诉讼和税务诉讼的法院。不服行政法院裁决者，可向中级法院上诉。")
    "行政法院专司行政诉讼与税务诉讼，不服其裁决可向中级法院提起上诉。"
    "不得剥夺当事人就行政法院裁决向中级法院上诉的救济途径。"
    [.administrativeLitigation, .taxLitigation]

@[legal_model] def art86AdminCourtCasesMap : LegalModel.EnumerationMapping art86AdminCourtCases :=
  art86AdminCourtCases.mapAtoms [
    ("行政诉讼", .administrativeLitigation),
    ("税务诉讼", .taxLitigation)
  ]

@[legal_model] def art86AppealCourtFor : LegalModel (Art86AdminCourtCaseKind → Art84CourtTier) :=
  art86AdminCourtCases.withExpected
    (fun _ => .intermediateCourt)
    (conclusion := "行政诉讼与税务诉讼不服行政法院裁决的，法定上诉法院均为中级法院。")

theorem art86_admin_and_tax_appeals_go_to_intermediate_court (k : Art86AdminCourtCaseKind) :
    art86AppealCourtFor.expected k = .intermediateCourt := by
  cases k <;> rfl

/-! ## 第 87、88、89 条：法官任免、终审法院法官免职文本不对称、院长资格与法官独立豁免 -/

/-- 第 87 条法官任免核定事实。
严格区分任命备案（`appointmentFiledWithNpcsc`）与免职备案（`removalFiledWithNpcsc`）两次独立备案事件，
并显式校验行政长官免职决定（`ceDecidedRemoval`，同时适用于第 2 款普通法官与第 3 款终审法院法官）。 -/
@[legal_model] structure Art87JudgeFacts where
  isCfaJudge : Bool
  recommendedByIndependentCommission : FactStatus
  meetsProfessionalQualification : FactStatus
  isForeignNational : FactStatus
  appointedByCe : FactStatus
  appointmentFiledWithNpcsc : FactStatus
  unableToDischargeOrMisbehavior : FactStatus
  tribunalLocalJudgeCount : Nat
  recommendedByJudgeTribunal : FactStatus
  recommendedByLaInquiryCommittee : FactStatus
  ceDecidedRemoval : FactStatus
  removalFiledWithNpcsc : FactStatus
  deriving DecidableEq, Repr

/-- 第 87 条评估结果：分别输出任命合规（`appointmentCompliant`）、免职程序合规（`removalProcedureCompliant`）
以及包含实体事由的完整免职合规（`removalCompliant`），避免将终审法院法官免职的独立审议程序混同为无事由免职。 -/
@[legal_model] structure Art87JudgeOutcome where
  appointmentCompliant : FactStatus
  removalProcedureCompliant : FactStatus
  removalCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第 87 条：法官选用以专业资格为标准（符合标准的外籍法官也可聘用，不因外籍否定）；
普通法官免职须具备实体事由、经终审法院院长任命的 ≥ 3 名当地法官审议庭建议并由行政长官决定免职；
终审法院法官免职程序须经立法会议员审议委员会建议、行政长官决定并报全国人大常委会备案，
完整免职合规另须具备实体法定事由（第 2 款主体为全体法官，配套《司法官通则》第 10/1999 号法律第 5、60、61、72、83 条及第 8/2025 号法律修订亦要求法定依据）；
终审法院法官的任命备案与免职备案分别独立核验。 -/
@[legal_model] def art87JudgeAppointmentAndRemoval :
    LegalModel (Art87JudgeFacts → Art87JudgeOutcome) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 87) "2" "法官只有在无力履行其职责或行为与其所任职务不相称的情况下，行政长官才可根据终审法院院长任命的不少于三名当地法官组成的审议庭的建议，予以免职。")
    "第87条区分独立任命合规（独立委员会推荐+专业资格+行政长官任命，终审法官另须任命备案）、免职程序合规（普通法官≥3名当地法官审议庭建议+行政长官决定；终审法官立法会议员审议委员会建议+行政长官决定+免职备案）与完整免职合规（程序合规合取法定实体事由）。"
    "第87条第3款另设终审法院法官免职的立法会议员审议委员会（未在基本法原文写明最低人数），但不解除第2款实体事由限制（参看澳门第10/1999号法律《司法官通则》及第8/2025号法律修订）；第2款两类事由能否穷尽全部退出情形留交法学复核。"
    (fun f =>
      let foreignAllowed : FactStatus :=
        match f.isForeignNational with
        | .established | .negated | .undetermined => .established
      let baseApp := FactStatus.all [
        f.recommendedByIndependentCommission, f.meetsProfessionalQualification,
        foreignAllowed, f.appointedByCe
      ]
      let appCompliant := if f.isCfaJudge then FactStatus.and baseApp f.appointmentFiledWithNpcsc else baseApp
      let remProcCompliant :=
        if f.isCfaJudge then
          FactStatus.all [f.recommendedByLaInquiryCommittee, f.ceDecidedRemoval, f.removalFiledWithNpcsc]
        else
          FactStatus.all [
            FactStatus.ofBool (decide (3 ≤ f.tribunalLocalJudgeCount)),
            f.recommendedByJudgeTribunal,
            f.ceDecidedRemoval
          ]
      let remCompliant := FactStatus.and f.unableToDischargeOrMisbehavior remProcCompliant
      { appointmentCompliant := appCompliant
        removalProcedureCompliant := remProcCompliant
        removalCompliant := remCompliant })
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 87) "1" "澳门特别行政区各级法院的法官，根据当地法官、律师和知名人士组成的独立委员会的推荐，由行政长官任命。法官的选用以其专业资格为标准，符合标准的外籍法官也可聘用。")
        "第87条第1款确立独立委员会推荐、专业标准与外籍法官聘用许可。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 87) "3" "终审法院法官的免职由行政长官根据澳门特别行政区立法会议员组成的审议委员会的建议决定。")
        "第87条第3款规定终审法院法官免职之立法会议员审议委员会机制。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 87) "4" "终审法院法官的任命和免职须报全国人民代表大会常务委员会备案。")
        "第87条第4款规定终审法院法官任命与免职均须分别报全国人大常委会备案。"
    ])

/-- 第 87 条边界对照定理：验证外籍合格法官可任命、普通法官 2 人 vs 3 人审议庭、普通法官未经行政长官决定不合规、
终审法院法官“任命已备案而免职未备案”时任命合规且免职不合规，以及终审法院法官在程序齐备下实体事由三态（成立/未决/否定）分别得出成立/未决/否定。 -/
theorem art87_tribunal_three_judge_min_and_cfa_asymmetry :
    (art87JudgeAppointmentAndRemoval.expected
      ⟨false, .established, .established, .established, .established, .negated,
       .established, 3, .established, .negated, .established, .negated⟩).appointmentCompliant = .established ∧
    (art87JudgeAppointmentAndRemoval.expected
      ⟨false, .established, .established, .negated, .established, .negated,
       .established, 2, .established, .negated, .established, .negated⟩).removalCompliant = .negated ∧
    (art87JudgeAppointmentAndRemoval.expected
      ⟨false, .established, .established, .negated, .established, .negated,
       .established, 3, .established, .negated, .established, .negated⟩).removalCompliant = .established ∧
    (art87JudgeAppointmentAndRemoval.expected
      ⟨false, .established, .established, .negated, .established, .negated,
       .established, 3, .established, .negated, .negated, .negated⟩).removalCompliant = .negated ∧
    (art87JudgeAppointmentAndRemoval.expected
      ⟨true, .established, .established, .negated, .established, .established,
       .established, 0, .negated, .established, .established, .negated⟩) =
      ⟨.established, .negated, .negated⟩ ∧
    (art87JudgeAppointmentAndRemoval.expected
      ⟨true, .established, .established, .negated, .established, .established,
       .established, 0, .negated, .established, .established, .established⟩) =
      ⟨.established, .established, .established⟩ ∧
    (art87JudgeAppointmentAndRemoval.expected
      ⟨true, .established, .established, .negated, .established, .established,
       .undetermined, 0, .negated, .established, .established, .established⟩) =
      ⟨.established, .established, .undetermined⟩ ∧
    (art87JudgeAppointmentAndRemoval.expected
      ⟨true, .established, .established, .negated, .established, .established,
       .negated, 0, .negated, .established, .established, .established⟩) =
      ⟨.established, .established, .negated⟩ := by
  decide

/-- 第 87 条三输出全称刻画与三态未决传播定理（锁定普通法官与终审法院法官任命、免职程序与完整免职三组件）。 -/
theorem art87_full_outcome_universal (f : Art87JudgeFacts) :
    let out := art87JudgeAppointmentAndRemoval.expected f
    let baseApp := FactStatus.all [f.recommendedByIndependentCommission, f.meetsProfessionalQualification,
      .established, f.appointedByCe]
    let remProc :=
      if f.isCfaJudge then
        FactStatus.all [f.recommendedByLaInquiryCommittee, f.ceDecidedRemoval, f.removalFiledWithNpcsc]
      else
        FactStatus.all [FactStatus.ofBool (decide (3 ≤ f.tribunalLocalJudgeCount)),
          f.recommendedByJudgeTribunal, f.ceDecidedRemoval]
    out.appointmentCompliant = (if f.isCfaJudge then FactStatus.and baseApp f.appointmentFiledWithNpcsc else baseApp) ∧
    out.removalProcedureCompliant = remProc ∧
    out.removalCompliant = FactStatus.and f.unableToDischargeOrMisbehavior remProc ∧
    (art87JudgeAppointmentAndRemoval.expected
      ⟨true, .established, .established, .undetermined, .established, .undetermined,
       .established, 3, .established, .established, .established, .undetermined⟩) =
      ⟨.undetermined, .undetermined, .undetermined⟩ := by
  refine ⟨?_, rfl, rfl, rfl⟩
  cases f with
  | mk isCfa rec qual forNat app appFiled unab cnt trib laComm ceDec remFiled =>
    cases forNat <;> rfl

/-- 第 88 条各级法院院长选任与终审法院院长特别资格核定事实。 -/
@[legal_model] structure Art88CourtPresidentFacts where
  tier : Art84CourtTier
  selectedFromJudgesByCe : FactStatus
  isChineseCitizenPr : FactStatus
  filedWithNpcsc : FactStatus
  deriving DecidableEq, Repr

/-- 第 88 条：各级法院院长由行政长官从法官中选任；终审法院院长还须为澳门永久性居民中的中国公民，且任免须报全国人大常委会备案。 -/
@[legal_model] def art88CourtPresidentValid : LegalModel (Art88CourtPresidentFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 88) "2" "终审法院院长由澳门特别行政区永久性居民中的中国公民担任。")
    "所有各级法院院长均须由行政长官从法官中选任；终审法院院长额外要求中国籍永久性居民身份，且其任免须报全国人大常委会备案。"
    "初级法院和中级法院院长不由第88条第2款限定国籍。"
    (fun f =>
      match f.tier with
      | .primaryCourt | .intermediateCourt => f.selectedFromJudgesByCe
      | .courtOfFinalAppeal =>
        FactStatus.all [f.selectedFromJudgesByCe, f.isChineseCitizenPr, f.filedWithNpcsc])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 88) "1" "澳门特别行政区各级法院的院长由行政长官从法官中选任。") "第88条第1款规定从法官中选任。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 88) "3" "终审法院院长的任命和免职须报全国人民代表大会常务委员会备案。") "第88条第3款规定报全国人大常委会备案。"
    ])

theorem art88_cfa_president_requires_chinese_pr_and_npcsc_filing (f : Art88CourtPresidentFacts) :
    (f.tier ≠ .courtOfFinalAppeal → art88CourtPresidentValid.expected f = f.selectedFromJudgesByCe) ∧
    (f.tier = .courtOfFinalAppeal →
      (art88CourtPresidentValid.expected f = .established ↔
        f.selectedFromJudgesByCe = .established ∧ f.isChineseCitizenPr = .established ∧ f.filedWithNpcsc = .established) ∧
      (art88CourtPresidentValid.expected f = .negated ↔
        f.selectedFromJudgesByCe = .negated ∨ f.isChineseCitizenPr = .negated ∨ f.filedWithNpcsc = .negated)) ∧
    art88CourtPresidentValid.expected ⟨.courtOfFinalAppeal, .established, .negated, .established⟩ = .negated ∧
    art88CourtPresidentValid.expected ⟨.courtOfFinalAppeal, .established, .established, .negated⟩ = .negated ∧
    art88CourtPresidentValid.expected ⟨.primaryCourt, .established, .negated, .negated⟩ = .established := by
  cases f with | mk t s pr fi => cases t <;> cases s <;> cases pr <;> cases fi <;> decide

/-- 第 89 条法官不听从命令（第 19 条第 3 款除外）、审判豁免与兼职禁令核定事实。 -/
@[legal_model] structure Art89JudgeStatusFacts where
  subjectToOrderOrInstruction : FactStatus
  isArt19Para3BindingCertificate : FactStatus
  actIsJudicialAdjudication : FactStatus
  holdsOtherPublicOrPrivateOffice : FactStatus
  holdsPostInPoliticalOrg : FactStatus
  deriving DecidableEq, Repr

/-- 第 89 条评估结果：审判独立合规、享有不受法律追究豁免、以及任职兼职限制合规。 -/
@[legal_model] structure Art89Outcome where
  independenceCompliant : FactStatus
  judicialImmunityApplies : FactStatus
  incompatibilityCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art89JudgeGuaranteesAndLimits :
    LegalModel (Art89JudgeStatusFacts → Art89Outcome) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 89) "1" "澳门特别行政区法官依法进行审判，不听从任何命令或指示，但本法第十九条第三款规定的情况除外。")
    "法官不听从任何命令或指示（仅第19条第3款国家行为证明文件除外），履行审判职责不受法律追究，任职期间严禁兼任其他公职、私人职务或在政治性团体任职。"
    "三款合并校验独立性、豁免权及兼职禁令。"
    (fun f =>
      { independenceCompliant :=
          whenStatus f.subjectToOrderOrInstruction f.isArt19Para3BindingCertificate .established
        judicialImmunityApplies := f.actIsJudicialAdjudication
        incompatibilityCompliant :=
          FactStatus.not (FactStatus.or f.holdsOtherPublicOrPrivateOffice f.holdsPostInPoliticalOrg) })
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 89) "2" "法官履行审判职责的行为不受法律追究。") "第89条第2款确立审判职务豁免。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 89) "3" "法官在任职期间，不得兼任其他公职或任何私人职务，也不得在政治性团体中担任任何职务。")
        "第89条第3款确立全面兼职与政治团体任职禁令。"
    ])

theorem art89_only_art19p3_exception_and_strict_incompatibility :
    (art89JudgeGuaranteesAndLimits.expected ⟨.established, .negated, .established, .negated, .negated⟩).independenceCompliant = .negated ∧
    (art89JudgeGuaranteesAndLimits.expected ⟨.established, .established, .established, .negated, .negated⟩).independenceCompliant = .established ∧
    (art89JudgeGuaranteesAndLimits.expected ⟨.negated, .negated, .established, .negated, .established⟩).incompatibilityCompliant = .negated := by
  decide

/-- 第 89 条三输出全称刻画与三态未决传播定理（锁定审判独立、职务豁免与兼职禁令三组件）。 -/
theorem art89_full_outcome_universal (f : Art89JudgeStatusFacts) :
    let out := art89JudgeGuaranteesAndLimits.expected f
    out.independenceCompliant =
      whenStatus f.subjectToOrderOrInstruction f.isArt19Para3BindingCertificate .established ∧
    out.judicialImmunityApplies = f.actIsJudicialAdjudication ∧
    out.incompatibilityCompliant =
      FactStatus.not (FactStatus.or f.holdsOtherPublicOrPrivateOffice f.holdsPostInPoliticalOrg) ∧
    (art89JudgeGuaranteesAndLimits.expected ⟨.undetermined, f.isArt19Para3BindingCertificate, .undetermined, .negated, .undetermined⟩) =
      ⟨.undetermined, .undetermined, .undetermined⟩ := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ## 第 90–94 条：检察院、司法辅助人员、律师执业及区际与国际司法协助 -/

/-- 第 90 条检察院独立性与检察长/检察官任免核定事实。 -/
@[legal_model] structure Art90ProsecutionFacts where
  isProcuratorGeneral : Bool
  exercisesProsecutionIndependently : FactStatus
  isChineseCitizenPr : FactStatus
  nominatedByCeAndAppointedByCentral : FactStatus
  nominatedByPgAndAppointedByCe : FactStatus
  deriving DecidableEq, Repr

/-- 第 90 条：检察院独立行使检察职能；检察长须为中国籍永久性居民、行政长官提名报中央人民政府任命；检察官由检察长提名、行政长官任命。 -/
@[legal_model] def art90ProsecutionValid : LegalModel (Art90ProsecutionFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 90) "2" "澳门特别行政区检察长由澳门特别行政区永久性居民中的中国公民担任，由行政长官提名，报中央人民政府任命。")
    "检察院独立行使检察职能不受任何干涉；检察长与普通检察官实行两级不同提名与任命机制，且检察长限定中国籍永久性居民。"
    "检察院的组织、职权和运作由澳门本地法律规定。"
    (fun f =>
      if f.isProcuratorGeneral then
        FactStatus.all [f.exercisesProsecutionIndependently, f.isChineseCitizenPr, f.nominatedByCeAndAppointedByCentral]
      else
        FactStatus.and f.exercisesProsecutionIndependently f.nominatedByPgAndAppointedByCe)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 90) "1" "澳门特别行政区检察院独立行使法律赋予的检察职能，不受任何干涉。") "第90条第1款确立独立检察职能。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 90) "3" "检察官经检察长提名，由行政长官任命。") "第90条第3款规定普通检察官提名任命。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 90) "4" "检察院的组织、职权和运作由法律规定。") "第90条第4款确立法律保留。"
    ])

theorem art90_procurator_general_vs_prosecutor_channels (f : Art90ProsecutionFacts) :
    (f.isProcuratorGeneral = true →
      (art90ProsecutionValid.expected f = .established ↔
        f.exercisesProsecutionIndependently = .established ∧ f.isChineseCitizenPr = .established ∧
        f.nominatedByCeAndAppointedByCentral = .established) ∧
      (art90ProsecutionValid.expected f = .negated ↔
        f.exercisesProsecutionIndependently = .negated ∨ f.isChineseCitizenPr = .negated ∨
        f.nominatedByCeAndAppointedByCentral = .negated)) ∧
    (f.isProcuratorGeneral = false →
      (art90ProsecutionValid.expected f = .established ↔
        f.exercisesProsecutionIndependently = .established ∧ f.nominatedByPgAndAppointedByCe = .established) ∧
      (art90ProsecutionValid.expected f = .negated ↔
        f.exercisesProsecutionIndependently = .negated ∨ f.nominatedByPgAndAppointedByCe = .negated)) ∧
    art90ProsecutionValid.expected ⟨true, .established, .established, .established, .negated⟩ = .established ∧
    art90ProsecutionValid.expected ⟨true, .established, .negated, .established, .negated⟩ = .negated ∧
    art90ProsecutionValid.expected ⟨false, .established, .negated, .negated, .established⟩ = .established := by
  cases f with | mk pg ind pr nc np => cases pg <;> cases ind <;> cases pr <;> cases nc <;> cases np <;> decide

/-- 第 91 条：原在澳门实行的司法辅助人员的任免制度予以保留。 -/
@[legal_model] structure Art91AuxPersonnelFacts where
  isJudicialAuxiliaryPersonnel : FactStatus
  followsRetainedAppointmentSystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art91JudicialAuxiliaryRetained : LegalModel (Art91AuxPersonnelFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 91) "1" "原在澳门实行的司法辅助人员的任免制度予以保留。")
    "司法辅助人员的任免延续原有制度，不随特区成立而废止。"
    "不涵盖法官与检察官本身的任免制度。"
    (fun f => whenStatus f.isJudicialAuxiliaryPersonnel f.followsRetainedAppointmentSystem .undetermined)

theorem art91_auxiliary_system_retained (f : Art91AuxPersonnelFacts) :
    art91JudicialAuxiliaryRetained.expected f =
      whenStatus f.isJudicialAuxiliaryPersonnel f.followsRetainedAppointmentSystem .undetermined ∧
    art91JudicialAuxiliaryRetained.expected ⟨.established, f.followsRetainedAppointmentSystem⟩ =
      f.followsRetainedAppointmentSystem := by
  exact ⟨rfl, rfl⟩

/-- 第 92 条：当地和外来律师执业规定。 -/
@[legal_model] structure Art92LawyerPracticeFacts where
  regulatedByMacaoSarGov : FactStatus
  referencedPreExistingPractice : FactStatus
  coversLocalAndExternalLawyers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art92LawyerPracticeRegime : LegalModel (Art92LawyerPracticeFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 92) "1" "澳门特别行政区政府可参照原在澳门实行的办法，作出有关当地和外来的律师在澳门特别行政区执业的规定。")
    "特区政府可参照原有办法制定当地与外来律师在澳执业规定。"
    "属授权性规范。"
    (fun f => FactStatus.all [f.regulatedByMacaoSarGov, f.referencedPreExistingPractice, f.coversLocalAndExternalLawyers])

theorem art92_lawyer_regime_iff (f : Art92LawyerPracticeFacts) :
    (art92LawyerPracticeRegime.expected f = .established ↔
      f.regulatedByMacaoSarGov = .established ∧ f.referencedPreExistingPractice = .established ∧
      f.coversLocalAndExternalLawyers = .established) ∧
    (art92LawyerPracticeRegime.expected f = .negated ↔
      f.regulatedByMacaoSarGov = .negated ∨ f.referencedPreExistingPractice = .negated ∨
      f.coversLocalAndExternalLawyers = .negated) := by
  constructor
  · simp only [art92LawyerPracticeRegime, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art92LawyerPracticeRegime, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 93 条：与全国其他地区司法机关的协商协助。 -/
@[legal_model] structure Art93InterregionalJudicialFacts where
  counterpartInOtherPartOfPrc : FactStatus
  throughConsultation : FactStatus
  inAccordanceWithLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art93InterregionalAssistance : LegalModel (Art93InterregionalJudicialFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 93) "1" "澳门特别行政区可与全国其他地区的司法机关通过协商依法进行司法方面的联系和相互提供协助。")
    "澳门特区与全国其他地区司法机关开展司法联系和互助，须通过协商并依法进行。"
    "区别于第94条涉外国司法互助（后者须中央人民政府协助和授权）。"
    (fun f => FactStatus.all [f.counterpartInOtherPartOfPrc, f.throughConsultation, f.inAccordanceWithLaw])

theorem art93_interregional_assistance_iff (f : Art93InterregionalJudicialFacts) :
    (art93InterregionalAssistance.expected f = .established ↔
      f.counterpartInOtherPartOfPrc = .established ∧ f.throughConsultation = .established ∧
      f.inAccordanceWithLaw = .established) ∧
    (art93InterregionalAssistance.expected f = .negated ↔
      f.counterpartInOtherPartOfPrc = .negated ∨ f.throughConsultation = .negated ∨
      f.inAccordanceWithLaw = .negated) := by
  constructor
  · simp only [art93InterregionalAssistance, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art93InterregionalAssistance, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 94 条：与外国司法互助安排须中央协助和授权。 -/
@[legal_model] structure Art94ForeignJudicialFacts where
  counterpartIsForeignState : FactStatus
  assistedByCentralGovt : FactStatus
  authorizedByCentralGovt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art94ForeignJudicialAssistance : LegalModel (Art94ForeignJudicialFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 94) "1" "在中央人民政府协助和授权下，澳门特别行政区可与外国就司法互助关系作出适当安排。")
    "澳门特区与外国作出司法互助安排必须具备中央人民政府的协助和授权，不得未经授权单方对外缔结司法互助安排。"
    "原文使用“协助和授权”合取表述。"
    (fun f => FactStatus.all [f.counterpartIsForeignState, f.assistedByCentralGovt, f.authorizedByCentralGovt])

theorem art94_requires_central_assistance_and_authorization (f : Art94ForeignJudicialFacts) :
    art94ForeignJudicialAssistance.expected f =
      FactStatus.all [f.counterpartIsForeignState, f.assistedByCentralGovt, f.authorizedByCentralGovt] ∧
    (art94ForeignJudicialAssistance.expected f = .established ↔
      f.counterpartIsForeignState = .established ∧
      f.assistedByCentralGovt = .established ∧
      f.authorizedByCentralGovt = .established) ∧
    (art94ForeignJudicialAssistance.expected f = .negated ↔
      f.counterpartIsForeignState = .negated ∨
      f.assistedByCentralGovt = .negated ∨
      f.authorizedByCentralGovt = .negated) ∧
    art94ForeignJudicialAssistance.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art94ForeignJudicialAssistance.expected ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    art94ForeignJudicialAssistance.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art94ForeignJudicialAssistance.expected ⟨.established, .established, .established⟩ = .established := by
  refine ⟨rfl, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · simp only [art94ForeignJudicialAssistance, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art94ForeignJudicialAssistance, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第 95、96 条：非政权性市政机构 -/

/-- 第 95 条明列的市政机构受托服务领域。 -/
@[legal_model, legal_non_action] inductive Art95MunicipalService where
  | culture    -- 文化
  | recreation -- 康乐
  | sanitation -- 环境卫生
  deriving DecidableEq, Repr

@[legal_model] def art95MunicipalServices : LegalModel (List Art95MunicipalService) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 95) "1" "澳门特别行政区可设立非政权性的市政机构。市政机构受政府委托为居民提供文化、康乐、环境卫生等方面的服务，并就有关上述事务向澳门特别行政区政府提供咨询意见。")
    "市政机构明确限定为非政权性机构，受政府委托提供文化、康乐、环境卫生等方面服务并提供咨询意见。"
    "不得赋予市政机构独立政权机关权力。"
    [.culture, .recreation, .sanitation]

@[legal_model] def art95MunicipalServicesMap : LegalModel.EnumerationMapping art95MunicipalServices :=
  art95MunicipalServices.mapAtoms [
    ("文化", .culture),
    ("康乐", .recreation),
    ("环境卫生", .sanitation)
  ]

/-- 第 95 条市政机构合宪性核定事实。 -/
@[legal_model] structure Art95MunicipalFacts where
  isNonPoliticalOrgan : FactStatus
  entrustedByGovernment : FactStatus
  service : Art95MunicipalService
  deriving DecidableEq, Repr

@[legal_model] def art95MunicipalOrganValid : LegalModel (Art95MunicipalFacts → FactStatus) :=
  art95MunicipalServices.withExpected
    (fun f =>
      if art95MunicipalServices.expected.contains f.service then
        FactStatus.and f.isNonPoliticalOrgan f.entrustedByGovernment
      else .negated)
    (conclusion := "市政机构必须保持非政权性质并在政府委托下提供相应公共服务及咨询意见。")

theorem art95_political_municipal_organ_prohibited (f : Art95MunicipalFacts) :
    art95MunicipalOrganValid.expected f =
      FactStatus.and f.isNonPoliticalOrgan f.entrustedByGovernment ∧
    art95MunicipalOrganValid.expected ⟨.negated, f.entrustedByGovernment, f.service⟩ = .negated ∧
    art95MunicipalOrganValid.expected ⟨.established, .established, f.service⟩ = .established := by
  cases f with
  | mk np e s =>
    cases s <;> cases np <;> cases e <;> decide

/-- 第 96 条：市政机构的职权和组成由法律规定。 -/
@[legal_model] structure Art96MunicipalLawFacts where
  powersPrescribedByLaw : FactStatus
  compositionPrescribedByLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art96MunicipalStatutoryBasis : LegalModel (Art96MunicipalLawFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 96) "1" "市政机构的职权和组成由法律规定。")
    "市政机构的职权和组成实行法律保留，须由澳门特区法律明确规定。"
    "不得仅凭内部行政命令超越法律设定市政机构职权。"
    (fun f => FactStatus.and f.powersPrescribedByLaw f.compositionPrescribedByLaw)

theorem art96_municipal_law_reservation_iff (p c : FactStatus) :
    (art96MunicipalStatutoryBasis.expected ⟨p, c⟩ = .established ↔
      p = .established ∧ c = .established) ∧
    (art96MunicipalStatutoryBasis.expected ⟨p, c⟩ = .negated ↔
      p = .negated ∨ c = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff p c, and_eq_negated_iff p c⟩

/-! ## 第 97–100 条：公务人员永久性居民原则、留用待遇底线（整数分）、外籍聘用与晋升制度 -/

/-- 第 97 条公务人员资格与四类例外核定事实。 -/
@[legal_model] structure Art97PublicServantFacts where
  isPermanentResident : FactStatus
  coveredByArt98Retained : FactStatus
  coveredByArt99ForeignEmployment : FactStatus
  isRecruitedSpecialistOrTechnician : FactStatus
  isJuniorPublicServant : FactStatus
  deriving DecidableEq, Repr

/-- 第 97 条：公务人员必须是澳门永久性居民，但第 98、99 条人员及特区聘用的某些专业技术人员和初级公务人员除外。 -/
@[legal_model] def art97PublicServantEligible : LegalModel (Art97PublicServantFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 97) "1" "澳门特别行政区的公务人员必须是澳门特别行政区永久性居民。本法第九十八条和九十九条规定的公务人员，以及澳门特别行政区聘用的某些专业技术人员和初级公务人员除外。")
    "具备永久性居民身份或落入四类法定例外之一者，符合第97条公务人员基本身份门槛。"
    "主要官员等特别职位另受第46、63、72、88、90条更严格国籍与居住年限约束。"
    (fun f => anyStatus [
      f.isPermanentResident, f.coveredByArt98Retained, f.coveredByArt99ForeignEmployment,
      f.isRecruitedSpecialistOrTechnician, f.isJuniorPublicServant
    ])

theorem art97_non_pr_allowed_only_under_four_exceptions (f : Art97PublicServantFacts) :
    (art97PublicServantEligible.expected f = .established ↔
      f.isPermanentResident = .established ∨ f.coveredByArt98Retained = .established ∨
      f.coveredByArt99ForeignEmployment = .established ∨ f.isRecruitedSpecialistOrTechnician = .established ∨
      f.isJuniorPublicServant = .established) ∧
    (art97PublicServantEligible.expected f = .negated ↔
      f.isPermanentResident = .negated ∧ f.coveredByArt98Retained = .negated ∧
      f.coveredByArt99ForeignEmployment = .negated ∧ f.isRecruitedSpecialistOrTechnician = .negated ∧
      f.isJuniorPublicServant = .negated) ∧
    art97PublicServantEligible.expected ⟨.negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art97PublicServantEligible.expected ⟨.negated, .negated, .negated, .established, .negated⟩ = .established ∧
    art97PublicServantEligible.expected ⟨.negated, .negated, .negated, .negated, .established⟩ = .established := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · simp only [art97PublicServantEligible, LegalModel.literal, anyStatus_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  · simp only [art97PublicServantEligible, LegalModel.literal, anyStatus_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

/-- 第 98 条留用原公务人员待遇与退休金底线核定事实（金额均以精确整数“分”计）。 -/
@[legal_model] structure Art98RetainedServantFacts where
  servedBeforeHandover : FactStatus
  newPayAndBenefitsFen : Nat
  previousPayAndBenefitsFen : Nat
  priorSeniorityPreserved : FactStatus
  retiredAfterHandover : FactStatus
  paidPensionAndMaintenanceFen : Nat
  previousStandardPensionFen : Nat
  deriving DecidableEq, Repr

/-- 第 98 条：留用原公务人员薪金津贴福利不得低于原标准、年资保留；成立后退休的，不论国籍或居住地点，支付不低于原标准的应得退休金和赡养费。 -/
@[legal_model] def art98RetainedProtectionCompliant :
    LegalModel (Art98RetainedServantFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 98) "1" "澳门特别行政区成立时，原在澳门任职的公务人员，包括警务人员和司法辅助人员，均可留用，继续工作，其薪金、津贴、福利待遇不低于原来的标准，原来享有的年资予以保留。")
    "第98条以精确不低于原标准（new ≥ prev）保护留用原公务人员的在职待遇、原年资及成立后退休的退休金和赡养费，且明确不受国籍或居住地点限制。"
    "两款合并校验在职待遇不减损与退休金不减损。"
    (fun f =>
      let activeOk := FactStatus.and
        (FactStatus.ofBool (decide (f.previousPayAndBenefitsFen ≤ f.newPayAndBenefitsFen)))
        f.priorSeniorityPreserved
      let pensionOk := whenStatus f.retiredAfterHandover
        (FactStatus.ofBool (decide (f.previousStandardPensionFen ≤ f.paidPensionAndMaintenanceFen)))
        .established
      whenStatus f.servedBeforeHandover (FactStatus.and activeOk pensionOk) .undetermined)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 98) "2" "依照澳门原有法律享有退休金和赡养费待遇的留用公务人员，在澳门特别行政区成立后退休的，不论其所属国籍或居住地点，澳门特别行政区向他们或其家属支付不低于原来标准的应得的退休金和赡养费。")
        "第98条第2款保障退休金和赡养费不低于原标准且不因国籍居住地歧视。"
    ])

theorem art98_pay_or_pension_cut_by_one_fen_violates (f : Art98RetainedServantFacts) (basePay basePen : Nat) :
    art98RetainedProtectionCompliant.expected f =
      whenStatus f.servedBeforeHandover
        (FactStatus.and
          (FactStatus.and (FactStatus.ofBool (decide (f.previousPayAndBenefitsFen ≤ f.newPayAndBenefitsFen)))
            f.priorSeniorityPreserved)
          (whenStatus f.retiredAfterHandover
            (FactStatus.ofBool (decide (f.previousStandardPensionFen ≤ f.paidPensionAndMaintenanceFen)))
            .established))
        .undetermined ∧
    art98RetainedProtectionCompliant.expected
      ⟨.established, basePay, basePay + 1, .established, .negated, 0, 0⟩ = .negated ∧
    art98RetainedProtectionCompliant.expected
      ⟨.established, basePay, basePay, .established, .established, basePen, basePen + 1⟩ = .negated ∧
    art98RetainedProtectionCompliant.expected
      ⟨.established, basePay, basePay, .established, .established, basePen, basePen⟩ = .established := by
  have h1 : ¬ (basePay + 1 ≤ basePay) := by omega
  have h2 : ¬ (basePen + 1 ≤ basePen) := by omega
  refine ⟨rfl, ?_⟩
  simp [art98RetainedProtectionCompliant, LegalModel.literal, whenStatus,
    FactStatus.and, FactStatus.ofBool, h1, h2]

/-- 第 99 条葡籍和其他外籍人士任用与顾问聘请核定事实。 -/
@[legal_model] structure Art99ForeignServantFacts where
  isFormerMacaoServantOrPrIdHolder : FactStatus
  barredByOtherBasicLawProvision : FactStatus
  isAdvisorOrSpecialistPost : FactStatus
  engagedInIndividualCapacityOnly : FactStatus
  accountableToMacaoSar : FactStatus
  deriving DecidableEq, Repr

/-- 第 99 条：葡籍和其他外籍人士可凭原公务人员或永久性居民身份证任用各级公务人员（本法另有规定除外）或受聘顾问/专业技术职务，
但一律只能以个人身份受聘并对澳门特区负责。 -/
@[legal_model] def art99ForeignEmploymentValid : LegalModel (Art99ForeignServantFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 99) "1" "澳门特别行政区可任用原澳门公务人员中的或持有澳门特别行政区永久性居民身份证的葡籍和其他外籍人士担任各级公务人员，但本法另有规定者除外。")
    "第99条允许两类渠道聘用葡籍及其他外籍人士（常规公务人员需不触犯本法其他国籍禁令，或受聘顾问及专业技术职务），且均须满足以个人身份受聘并对澳门特区负责两项底线。"
    "不得代表外国政府受聘或向外国政府负责。"
    (fun f =>
      let regularChannel := unlessException f.isFormerMacaoServantOrPrIdHolder f.barredByOtherBasicLawProvision
      let channelOk := FactStatus.or regularChannel f.isAdvisorOrSpecialistPost
      FactStatus.all [channelOk, f.engagedInIndividualCapacityOnly, f.accountableToMacaoSar])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 99) "2" "澳门特别行政区有关部门还可聘请葡籍和其他外籍人士担任顾问和专业技术职务。")
        "第99条第2款规定顾问与专业技术职务聘请渠道。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 99) "3" "上述人员只能以个人身份受聘，并对澳门特别行政区负责。")
        "第99条第3款限定个人身份及对澳门特区负责。"
    ])

theorem art99_non_individual_capacity_barred (f : Art99ForeignServantFacts) :
    art99ForeignEmploymentValid.expected f =
      FactStatus.all [
        FactStatus.or (unlessException f.isFormerMacaoServantOrPrIdHolder f.barredByOtherBasicLawProvision)
          f.isAdvisorOrSpecialistPost,
        f.engagedInIndividualCapacityOnly,
        f.accountableToMacaoSar] ∧
    art99ForeignEmploymentValid.expected
      ⟨f.isFormerMacaoServantOrPrIdHolder, f.barredByOtherBasicLawProvision,
       f.isAdvisorOrSpecialistPost, .negated, f.accountableToMacaoSar⟩ = .negated := by
  refine ⟨rfl, ?_⟩
  cases f with
  | mk a b c _ d =>
    dsimp only
    cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第 100 条公务人员凭资格、经验和才能任用提升核定事实。 -/
@[legal_model] structure Art100MeritFacts where
  assessedByQualification : FactStatus
  assessedByExperience : FactStatus
  assessedByAbility : FactStatus
  followsRetainedOrImprovedSystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art100MeritPromotionCompliant : LegalModel (Art100MeritFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 100) "1" "公务人员应根据其本人的资格、经验和才能予以任用和提升。澳门原有关于公务人员的录用、纪律、提升和正常晋级制度基本不变，但得根据澳门社会的发展加以改进。")
    "公务人员任用和提升须以资格、经验和才能三项功绩要素为据，并在基本不变的基础上可因社会发展改进原有制度。"
    "排除非功绩标准的任意提拔。"
    (fun f => FactStatus.all [
      f.assessedByQualification, f.assessedByExperience, f.assessedByAbility, f.followsRetainedOrImprovedSystem
    ])

theorem art100_merit_conjunction (f : Art100MeritFacts) :
    (art100MeritPromotionCompliant.expected f = .established ↔
      f.assessedByQualification = .established ∧ f.assessedByExperience = .established ∧
      f.assessedByAbility = .established ∧ f.followsRetainedOrImprovedSystem = .established) ∧
    (art100MeritPromotionCompliant.expected f = .negated ↔
      f.assessedByQualification = .negated ∨ f.assessedByExperience = .negated ∨
      f.assessedByAbility = .negated ∨ f.followsRetainedOrImprovedSystem = .negated) := by
  constructor
  · simp only [art100MeritPromotionCompliant, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art100MeritPromotionCompliant, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第 101、102 条：两级宪制宣誓效忠制度分层定理 -/

/-- 第 101 条与第 102 条覆盖的公职宣誓主体细类。 -/
@[legal_model, legal_non_action] inductive Art101OathOffice where
  | chiefExecutive      -- 行政长官
  | principalOfficial   -- 主要官员
  | execCouncilMember   -- 行政会委员
  | laPresident         -- 立法会主席
  | ordinaryLegislator  -- 立法会议员（非主席）
  | cfaPresident        -- 终审法院院长
  | ordinaryJudge       -- 法官（非终审法院院长）
  | procuratorGeneral   -- 检察长
  | ordinaryProsecutor  -- 检察官（非检察长）
  deriving DecidableEq, Repr

@[legal_model] def art101OathOffices : LegalModel (List Art101OathOffice) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 101) "1" "澳门特别行政区行政长官、主要官员、行政会委员、立法会议员、法官和检察官，必须拥护中华人民共和国澳门特别行政区基本法，尽忠职守，廉洁奉公，效忠中华人民共和国澳门特别行政区，并依法宣誓。")
    "第101条规定全部六大类公职人员均须宣誓拥护澳门基本法并效忠澳门特别行政区；第102条在此基础上要求五类高层领导职位额外宣誓效忠中华人民共和国。"
    "澳门本地第4/1999号法律《就职宣誓法》可依法扩展具体宣誓细则，本模型忠实刻画基本法第101、102条原文两级分层。"
    [.chiefExecutive, .principalOfficial, .execCouncilMember, .laPresident,
     .ordinaryLegislator, .cfaPresident, .ordinaryJudge, .procuratorGeneral, .ordinaryProsecutor]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 102) "1" "澳门特别行政区行政长官、主要官员、立法会主席、终审法院院长、检察长在就职时，除按本法第一百零一条的规定宣誓外，还必须宣誓效忠中华人民共和国。")
        "第102条规定五类高层职位额外的效忠中华人民共和国宣誓义务。"
    ])

@[legal_model] def art101OathOfficesMap : LegalModel.EnumerationMapping art101OathOffices :=
  art101OathOffices.mapEntries [
    ("行政长官", [.chiefExecutive]),
    ("主要官员", [.principalOfficial]),
    ("行政会委员", [.execCouncilMember]),
    ("立法会主席", [.laPresident]),
    ("立法会议员", [.ordinaryLegislator]),
    ("终审法院院长", [.cfaPresident]),
    ("法官", [.ordinaryJudge]),
    ("检察长", [.procuratorGeneral]),
    ("检察官", [.ordinaryProsecutor])
  ]

/-- 第 101 条：全部九项细分职位均负有拥护基本法、尽忠职守、廉洁奉公与效忠澳门特区宣誓义务。 -/
@[legal_model] def art101SarOathRequired : LegalModel (Art101OathOffice → Bool) :=
  art101OathOffices.withExpected
    (fun o => art101OathOffices.expected.contains o)
    (conclusion := "第101条覆盖全部六类公职人员（含五类高层领导与其余成员）。")

/-- 第 102 条：仅行政长官、主要官员、立法会主席、终审法院院长、检察长五类高层职位在基本法文本中负有额外效忠中华人民共和国宣誓义务。 -/
@[legal_model] def art102PrcOathRequired : LegalModel (Art101OathOffice → Bool) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 102) "1" "澳门特别行政区行政长官、主要官员、立法会主席、终审法院院长、检察长在就职时，除按本法第一百零一条的规定宣誓外，还必须宣誓效忠中华人民共和国。")
    "第102条额外效忠中华人民共和国宣誓义务精确适用于五类核心首长职位：行政长官、主要官员、立法会主席、终审法院院长、检察长。"
    "其余第101条公职人员（行政会委员、非主席立法会议员、非终审法院院长法官、非检察长检察官）未列入基本法第102条正文；本函数仅刻画基本法正文列名分层，不外推澳门第4/1999号法律（2024年重新公布版）附件中的实际誓词文本。"
    (fun
      | .chiefExecutive | .principalOfficial | .laPresident | .cfaPresident | .procuratorGeneral => true
      | .execCouncilMember | .ordinaryLegislator | .ordinaryJudge | .ordinaryProsecutor => false)

theorem art101_all_six_office_groups_require_sar_oath (o : Art101OathOffice) :
    art101SarOathRequired.expected o = true := by
  cases o <;> rfl

theorem art101_art102_two_tier_oath_stratification (o : Art101OathOffice) :
    art101SarOathRequired.expected o = true ∧
    (art102PrcOathRequired.expected o = true ↔
      o = .chiefExecutive ∨ o = .principalOfficial ∨ o = .laPresident ∨
      o = .cfaPresident ∨ o = .procuratorGeneral) ∧
    (art102PrcOathRequired.expected o = false ↔
      o = .execCouncilMember ∨ o = .ordinaryLegislator ∨
      o = .ordinaryJudge ∨ o = .ordinaryProsecutor) := by
  cases o <;> decide

end CnLaw.Semantics.Constitutional.MacaoBasicLaw.JudiciaryAndPublicService
