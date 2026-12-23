import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.Company.ListedCompanyAndShareIssuance

/-!
# 《中华人民共和国公司法》第178至193条：董事、监事、高级管理人员的资格、信义义务与损害赔偿责任

本模块对《中华人民共和国公司法》（2023年12月29日第二次修订，2024年7月1日起施行，`cn_03_007`）
第八章全部 16 条条款（第178至193条）建立纯内核三态语义模型、精确公历任职资格禁入计算与两项显性结构不对称证明：

## 阅读导航与核心发现
1. **任职资格禁入（第178条）**：五项消极资格（含刑罚执行期满5年、缓刑考验期满2年、破产个人责任3年、吊销关闭法定代表人3年
   四项精确公历 `Ymd.addYearsClamped?` 计算及失信被执行人），违反任职无效、任职期间出现应当解除职务。
2. **信义义务与影子董事（第179至187条）**：守法依章、忠实义务与勤勉义务（第180条第3款扩展至不担任董事但实际执行公司事务的
   控股股东与实际控制人）、六项禁止忠实违背行为（`EnumerationMapping`）、关联交易报告决议、谋取公司商业机会例外、竞业禁止、
   第185条一般公司关联董事回避与不足3人提交股东会、第186条违法所得归入权、第187条列席股东会接受质询。
   - **跨条结构对照（第139条 vs 第185条）**：显性证出上市公司第139条明文禁止关联董事代理投票且规定“过半数无关联董事出席”，
     而一般公司第185条采用“表决权不计入表决权总数”而未写明禁止代理投票与出席法定人数，两者在“出席无关联董事不足3人提交股东会”上收敛。
3. **追责诉讼、外部侵权与董事责任险（第188至193条）**：对公司赔偿、股东代表诉讼与全资子公司双重代表诉讼（股份公司连续180日
   且单独或合计1%持股、30日等待或紧急情况直诉）、股东直接诉讼、职务侵权对外赔偿（故意或重大过失）、影子指示连带责任与董事责任保险。
   - **主体覆盖不对称发现（第188条 vs 第190、191、193条）**：显性证出第188条覆盖“董事、监事、高级管理人员”，而第190条（股东直接诉讼）
     与第191条（对外侵权连带责任）仅列明“董事、高级管理人员”（未列监事），第193条责任保险仅列明“董事”。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawPart2.DirectorsOfficersDuties

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.TimePeriod
open CnLaw.Semantics.CivilCommercial.CompanyLawPart2.ListedCompanyAndShareIssuance

/-! ## 三值逻辑通用充要引理 -/

@[legal_auxiliary "三值逻辑合取否定充要条件，不涉及具体法律判断"]
private theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取成立充要条件，不涉及具体法律判断"]
private theorem fs_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立与否定充要条件，不涉及具体法律判断"]
private theorem fs_not_iff (a : FactStatus) :
    (a.not = .established ↔ a = .negated) ∧ (a.not = .negated ↔ a = .established) := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑列表全合取否定充要条件，不涉及具体法律判断"]
private theorem fs_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, fs_and_eq_negated_iff, List.mem_cons, exists_eq_or_imp,
      fs_all_eq_negated_iff]

@[legal_auxiliary "三值逻辑条件蕴含组合子，不涉及具体法律判断"]
private def fsImplies (cond req : FactStatus) : FactStatus :=
  cond.not.or req

@[legal_auxiliary "三值逻辑条件蕴含成立与否定充要条件，不涉及具体法律判断"]
private theorem fsImplies_iff (cond req : FactStatus) :
    (fsImplies cond req = .established ↔ cond = .negated ∨ req = .established) ∧
    (fsImplies cond req = .negated ↔ cond = .established ∧ req = .negated) := by
  cases cond <;> cases req <;> decide

@[legal_auxiliary "布尔转三值逻辑的成立与否定充要条件，不涉及具体法律判断"]
private theorem fs_ofBool_iff (b : Bool) :
    (FactStatus.ofBool b = .established ↔ b = true) ∧
    (FactStatus.ofBool b = .negated ↔ b = false) := by
  cases b <;> decide

/-! ## 第178条：董监高五项任职资格禁入（精确公历年限）、任命无效与任中解除 -/

/-- 第178条精确公历“未逾 N 年”检查（`anchorDate ≤ checkDate ≤ addYearsClamped? anchorDate years`；非法日期失败关闭返回 `.undetermined`）。 -/
@[legal_model] def art178WithinYearsBar (anchorDate checkDate : Ymd) (years : Nat) : FactStatus :=
  if !anchorDate.valid || !checkDate.valid then .undetermined
  else
    match anchorDate.addYearsClamped? years with
    | none => .undetermined
    | some endDate =>
        FactStatus.ofBool (anchorDate.le checkDate && checkDate.le endDate)

/-- 第178条董监高消极任职资格事实输入。 -/
@[legal_model] structure Art178DisqualificationFacts where
  checkDate : Ymd
  lacksOrLimitedCivilCapacity : FactStatus
  hasEconomicOrPoliticalRightsSentence : FactStatus
  sentenceCompletionDate : Ymd
  wasSentencedToProbation : FactStatus
  probationCompletionDate : Ymd
  personallyLiableForBankruptcy : FactStatus
  bankruptcyLiquidationEndDate : Ymd
  legalRepLiableForRevocationOrClosure : FactStatus
  revocationOrClosureDate : Ymd
  listedAsDishonestJudgmentDebtor : FactStatus
  alreadyInOffice : FactStatus
  deriving DecidableEq, Repr

/-- 第178条任职资格禁入、任命无效与任中解除综合结果。 -/
@[legal_model] structure Art178Outcome where
  disqualified : FactStatus
  appointmentVoid : FactStatus
  mustRemoveFromOffice : FactStatus
  deriving DecidableEq, Repr

/-- 第178条完整三态评估：五项事由任一成立即禁入；违反选举/委派/聘任无效；任职期间出现须解除职务。 -/
@[legal_model] def art178Evaluate (f : Art178DisqualificationFacts) : Art178Outcome :=
  let ground2 :=
    (f.hasEconomicOrPoliticalRightsSentence.and
      (art178WithinYearsBar f.sentenceCompletionDate f.checkDate 5)).or
    (f.wasSentencedToProbation.and
      (art178WithinYearsBar f.probationCompletionDate f.checkDate 2))
  let ground3 :=
    f.personallyLiableForBankruptcy.and
      (art178WithinYearsBar f.bankruptcyLiquidationEndDate f.checkDate 3)
  let ground4 :=
    f.legalRepLiableForRevocationOrClosure.and
      (art178WithinYearsBar f.revocationOrClosureDate f.checkDate 3)
  let disq :=
    ((f.lacksOrLimitedCivilCapacity.or ground2).or
     (ground3.or ground4)).or
    f.listedAsDishonestJudgmentDebtor
  { disqualified := disq
    appointmentVoid := disq
    mustRemoveFromOffice := f.alreadyInOffice.and disq }

@[legal_model] def art178Model : LegalModel (Art178DisqualificationFacts → Art178Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 178, "1"⟩,
     "有下列情形之一的，不得担任公司的董事、监事、高级管理人员："⟩
    "五项消极任职资格任一成立即禁止担任董监高（含2023年修订新增的缓刑考验期满未逾2年及被列为失信被执行人两项）；违反选举委派聘任的归于无效，任职期间出现的公司应当解除职务。"
    "四项年限禁入（5年、2年、3年、3年）均使用 `Ymd.addYearsClamped?` 精确公历计算；“未逾N年”按含周年届满日建模。"
    art178Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 178, "1.2"⟩,
        "（二）因贪污、贿赂、侵占财产、挪用财产或者破坏社会主义市场经济秩序，被判处刑罚，或者因犯罪被剥夺政治权利，执行期满未逾五年，被宣告缓刑的，自缓刑考验期满之日起未逾二年；"⟩
        "第178条第1款第2项（含2023年新增缓刑2年禁入）。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 178, "1.5"⟩,
        "（五）个人因所负数额较大债务到期未清偿被人民法院列为失信被执行人。"⟩
        "第178条第1款第5项（2023年新增失信被执行人标准）。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 178, "2"⟩,
        "违反前款规定选举、委派董事、监事或者聘任高级管理人员的，该选举、委派或者聘任无效。"⟩
        "第178条第2款规定违法任用无效。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 178, "3"⟩,
        "董事、监事、高级管理人员在任职期间出现本条第一款所列情形的，公司应当解除其职务。"⟩
        "第178条第3款规定任中出现禁入情形应当解除职务。"])
    (externalFacts := ["核查日期、民事行为能力、前科/缓刑/破产/吊销关闭日期及失信被执行人名单状态。"])

theorem art178_within_years_bar_full_characterization (a c : Ymd) (y : Nat) :
    (art178WithinYearsBar a c y = .established ↔
      a.valid = true ∧ c.valid = true ∧
      ∃ e, a.addYearsClamped? y = some e ∧ a.le c = true ∧ c.le e = true) ∧
    (art178WithinYearsBar a c y = .negated ↔
      a.valid = true ∧ c.valid = true ∧
      ∃ e, a.addYearsClamped? y = some e ∧ ¬ (a.le c = true ∧ c.le e = true)) ∧
    (art178WithinYearsBar a c y = .undetermined ↔
      a.valid = false ∨ c.valid = false ∨ a.addYearsClamped? y = none) := by
  unfold art178WithinYearsBar
  cases ha : a.valid <;> cases hc : c.valid
  · simp
  · simp
  · simp
  · simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, true_and]
    cases he : a.addYearsClamped? y with
    | none => simp
    | some e =>
      cases h1 : a.le c <;> cases h2 : c.le e <;> simp [FactStatus.ofBool, h2]

theorem art178_disqualification_full_iff (f : Art178DisqualificationFacts) :
    ((art178Evaluate f).disqualified = .established ↔
      f.lacksOrLimitedCivilCapacity = .established ∨
      (f.hasEconomicOrPoliticalRightsSentence = .established ∧
       art178WithinYearsBar f.sentenceCompletionDate f.checkDate 5 = .established) ∨
      (f.wasSentencedToProbation = .established ∧
       art178WithinYearsBar f.probationCompletionDate f.checkDate 2 = .established) ∨
      (f.personallyLiableForBankruptcy = .established ∧
       art178WithinYearsBar f.bankruptcyLiquidationEndDate f.checkDate 3 = .established) ∨
      (f.legalRepLiableForRevocationOrClosure = .established ∧
       art178WithinYearsBar f.revocationOrClosureDate f.checkDate 3 = .established) ∨
      f.listedAsDishonestJudgmentDebtor = .established) ∧
    ((art178Evaluate f).disqualified = .negated ↔
      f.lacksOrLimitedCivilCapacity = .negated ∧
      (f.hasEconomicOrPoliticalRightsSentence = .negated ∨
       art178WithinYearsBar f.sentenceCompletionDate f.checkDate 5 = .negated) ∧
      (f.wasSentencedToProbation = .negated ∨
       art178WithinYearsBar f.probationCompletionDate f.checkDate 2 = .negated) ∧
      (f.personallyLiableForBankruptcy = .negated ∨
       art178WithinYearsBar f.bankruptcyLiquidationEndDate f.checkDate 3 = .negated) ∧
      (f.legalRepLiableForRevocationOrClosure = .negated ∨
       art178WithinYearsBar f.revocationOrClosureDate f.checkDate 3 = .negated) ∧
      f.listedAsDishonestJudgmentDebtor = .negated) ∧
    (art178Evaluate f).appointmentVoid = (art178Evaluate f).disqualified ∧
    ((art178Evaluate f).mustRemoveFromOffice = .established ↔
      f.alreadyInOffice = .established ∧ (art178Evaluate f).disqualified = .established) ∧
    ((art178Evaluate f).mustRemoveFromOffice = .negated ↔
      f.alreadyInOffice = .negated ∨ (art178Evaluate f).disqualified = .negated) := by
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · unfold art178Evaluate
    simp only [fs_or_eq_established_iff, FactStatus.and_eq_established_iff, or_assoc]
  · unfold art178Evaluate
    simp only [FactStatus.or_eq_negated_iff, fs_and_eq_negated_iff, and_assoc]
  · unfold art178Evaluate
    exact FactStatus.and_eq_established_iff _ _
  · unfold art178Evaluate
    exact fs_and_eq_negated_iff _ _

/-! ## 第179条：董监高守法依章基本义务 -/

/-- 第179条董监高守法依章事实输入。 -/
@[legal_model] structure Art179ComplianceDutyFacts where
  compliesWithLawsAndAdminRegs : FactStatus
  compliesWithCompanyCharter : FactStatus
  deriving DecidableEq, Repr

/-- 第179条合规三态判定。 -/
@[legal_model] def art179Compliant (f : Art179ComplianceDutyFacts) : FactStatus :=
  f.compliesWithLawsAndAdminRegs.and f.compliesWithCompanyCharter

@[legal_model] def art179Model : LegalModel (Art179ComplianceDutyFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 179, "1"⟩,
     "董事、监事、高级管理人员应当遵守法律、行政法规和公司章程。"⟩
    "董事、监事、高级管理人员须同时遵守法律、行政法规与公司章程。"
    "违反本条并造成公司或股东损害时分别衔接第188条及第190条赔偿责任。"
    art179Compliant
    (externalFacts := ["职务行为是否符合法律、行政法规与公司章程规定。"])

theorem art179_compliance_duty_iff (f : Art179ComplianceDutyFacts) :
    (art179Compliant f = .established ↔
      f.compliesWithLawsAndAdminRegs = .established ∧
      f.compliesWithCompanyCharter = .established) ∧
    (art179Compliant f = .negated ↔
      f.compliesWithLawsAndAdminRegs = .negated ∨
      f.compliesWithCompanyCharter = .negated) := by
  unfold art179Compliant
  exact ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-! ## 第180条：忠实义务、勤勉义务及事实董事（影子董事）扩展适用 -/

/-- 第180条信义义务与事实董事扩展适用事实输入。 -/
@[legal_model] structure Art180FiduciaryDutyFacts where
  isFormalDirectorSupervisorOrOfficer : FactStatus
  isControllingShareholderOrActualController : FactStatus
  actuallyExecutesCompanyAffairs : FactStatus
  avoidsConflictAndImproperGain : FactStatus
  exercisesReasonableManagerialCareForBestInterest : FactStatus
  deriving DecidableEq, Repr

/-- 第180条受忠实与勤勉义务约束及履职合规综合结果。 -/
@[legal_model] structure Art180Outcome where
  boundByFiduciaryDuties : FactStatus
  fiduciaryDutiesCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第180条三态评估：正式董监高，或不担任董事但实际执行公司事务的控股股东/实际控制人，均受忠实义务与勤勉义务约束。 -/
@[legal_model] def art180Evaluate (f : Art180FiduciaryDutyFacts) : Art180Outcome :=
  let bound :=
    f.isFormalDirectorSupervisorOrOfficer.or
      (f.isControllingShareholderOrActualController.and f.actuallyExecutesCompanyAffairs)
  { boundByFiduciaryDuties := bound
    fiduciaryDutiesCompliant :=
      fsImplies bound
        (f.avoidsConflictAndImproperGain.and f.exercisesReasonableManagerialCareForBestInterest) }

@[legal_model] def art180Model : LegalModel (Art180FiduciaryDutyFacts → Art180Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 180, "1"⟩,
     "董事、监事、高级管理人员对公司负有忠实义务，应当采取措施避免自身利益与公司利益冲突，不得利用职权牟取不正当利益。"⟩
    "第180条首次在成文法中系统界定忠实义务与勤勉义务，并将两项义务扩展至不担任董事但实际执行公司事务的控股股东与实际控制人（事实董事规则）。"
    "是否“尽到管理者通常应有的合理注意”结合具体行业与商业判断规则由外部核定。"
    art180Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 180, "2"⟩,
        "董事、监事、高级管理人员对公司负有勤勉义务，执行职务应当为公司的最大利益尽到管理者通常应有的合理注意。"⟩
        "第180条第2款界定勤勉义务。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 180, "3"⟩,
        "公司的控股股东、实际控制人不担任公司董事但实际执行公司事务的，适用前两款规定。"⟩
        "第180条第3款确立事实董事（影子董事）信义义务规则。"])
    (externalFacts := ["是否正式董监高、是否控股股东/实际控制人且实际执行公司事务、利益冲突规避与合理注意履行情况。"])

theorem art180_fiduciary_duty_full_iff (f : Art180FiduciaryDutyFacts) :
    ((art180Evaluate f).boundByFiduciaryDuties = .established ↔
      f.isFormalDirectorSupervisorOrOfficer = .established ∨
      (f.isControllingShareholderOrActualController = .established ∧
       f.actuallyExecutesCompanyAffairs = .established)) ∧
    ((art180Evaluate f).boundByFiduciaryDuties = .negated ↔
      f.isFormalDirectorSupervisorOrOfficer = .negated ∧
      (f.isControllingShareholderOrActualController = .negated ∨
       f.actuallyExecutesCompanyAffairs = .negated)) ∧
    ((art180Evaluate f).fiduciaryDutiesCompliant = .established ↔
      (art180Evaluate f).boundByFiduciaryDuties = .negated ∨
      (f.avoidsConflictAndImproperGain = .established ∧
       f.exercisesReasonableManagerialCareForBestInterest = .established)) ∧
    ((art180Evaluate f).fiduciaryDutiesCompliant = .negated ↔
      (art180Evaluate f).boundByFiduciaryDuties = .established ∧
      (f.avoidsConflictAndImproperGain = .negated ∨
       f.exercisesReasonableManagerialCareForBestInterest = .negated)) := by
  unfold art180Evaluate
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fs_or_eq_established_iff, FactStatus.and_eq_established_iff]
  · rw [FactStatus.or_eq_negated_iff, fs_and_eq_negated_iff]
  · rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff]
  · rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff]

/-! ## 第181条：董监高六项禁止忠实义务违背行为 -/

/-- 第181条明列的六类禁止行为。 -/
@[legal_model, legal_non_action] inductive Art181ProhibitedAct where
  | misappropriateOrEmbezzleFunds
  | depositCompanyFundsInPersonalAccount
  | briberyOrIllegalIncome
  | pocketTransactionCommission
  | unauthorizedSecretDisclosure
  | otherLoyaltyBreach
  deriving DecidableEq, Repr

@[legal_model] def art181ProhibitedActs : LegalModel (List Art181ProhibitedAct) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 181, "1"⟩,
       "董事、监事、高级管理人员不得有下列行为："⟩
      "第181条明列侵占挪用、个人名义开户存储公司资金、贿赂非法收入、私吞交易佣金、擅自披露公司秘密及其他违反忠实义务共六类禁止行为。"
      "违反本条所得收入依据第186条归公司所有。"
      (supporting :=
        [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 181, "1.1"⟩,
          "（一）侵占公司财产、挪用公司资金；"⟩ "第181条第1款第1项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 181, "1.2"⟩,
          "（二）将公司资金以其个人名义或者以其他个人名义开立账户存储；"⟩ "第181条第1款第2项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 181, "1.3"⟩,
          "（三）利用职权贿赂或者收受其他非法收入；"⟩ "第181条第1款第3项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 181, "1.4"⟩,
          "（四）接受他人与公司交易的佣金归为己有；"⟩ "第181条第1款第4项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 181, "1.5"⟩,
          "（五）擅自披露公司秘密；"⟩ "第181条第1款第5项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 181, "1.6"⟩,
          "（六）违反对公司忠实义务的其他行为。"⟩ "第181条第1款第6项。"]))
    [("侵占公司财产、挪用公司资金", .misappropriateOrEmbezzleFunds),
     ("将公司资金以其个人名义或者以其他个人名义开立账户存储", .depositCompanyFundsInPersonalAccount),
     ("利用职权贿赂或者收受其他非法收入", .briberyOrIllegalIncome),
     ("接受他人与公司交易的佣金归为己有", .pocketTransactionCommission),
     ("擅自披露公司秘密", .unauthorizedSecretDisclosure),
     ("违反对公司忠实义务的其他行为", .otherLoyaltyBreach)]

@[legal_model] def art181ProhibitedActsMapping :
    LegalModel.EnumerationMapping art181ProhibitedActs :=
  art181ProhibitedActs.mapAtoms
    [("侵占公司财产、挪用公司资金", .misappropriateOrEmbezzleFunds),
     ("将公司资金以其个人名义或者以其他个人名义开立账户存储", .depositCompanyFundsInPersonalAccount),
     ("利用职权贿赂或者收受其他非法收入", .briberyOrIllegalIncome),
     ("接受他人与公司交易的佣金归为己有", .pocketTransactionCommission),
     ("擅自披露公司秘密", .unauthorizedSecretDisclosure),
     ("违反对公司忠实义务的其他行为", .otherLoyaltyBreach)]

/-- 第181条违规行为事实输入。 -/
@[legal_model] structure Art181ViolationFacts where
  isDirectorSupervisorOrOfficer : FactStatus
  act : Art181ProhibitedAct
  committedAct : FactStatus
  deriving DecidableEq, Repr

/-- 第181条违规三态判定。 -/
@[legal_model] def art181Violated (f : Art181ViolationFacts) : FactStatus :=
  let covered : FactStatus :=
    match f.act with
    | .misappropriateOrEmbezzleFunds | .depositCompanyFundsInPersonalAccount
    | .briberyOrIllegalIncome | .pocketTransactionCommission
    | .unauthorizedSecretDisclosure | .otherLoyaltyBreach => .established
  FactStatus.all [f.isDirectorSupervisorOrOfficer, covered, f.committedAct]

@[legal_model] def art181Model : LegalModel (Art181ViolationFacts → FactStatus) :=
  art181ProhibitedActs.withExpected art181Violated
    "董监高实施第181条所列任一行为即构成违反忠实义务禁止性规定。"
    "事实董事按第180条第3款亦受忠实义务约束。"

theorem art181_prohibited_act_iff (f : Art181ViolationFacts) :
    (art181Violated f = .established ↔
      f.isDirectorSupervisorOrOfficer = .established ∧ f.committedAct = .established) ∧
    (art181Violated f = .negated ↔
      f.isDirectorSupervisorOrOfficer = .negated ∨ f.committedAct = .negated) := by
  unfold art181Violated
  have hc :
      (match f.act with
       | .misappropriateOrEmbezzleFunds | .depositCompanyFundsInPersonalAccount
       | .briberyOrIllegalIncome | .pocketTransactionCommission
       | .unauthorizedSecretDisclosure | .otherLoyaltyBreach => FactStatus.established) = .established := by
    cases f.act <;> rfl
  rw [hc]
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, true_and]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, reduceCtorEq, false_or]

/-! ## 第182条：自我交易与关联人交易的报告和决议审批 -/

/-- 第182条关联交易事实输入。 -/
@[legal_model] structure Art182SelfDealingFacts where
  isDirectOrIndirectByDo : FactStatus
  isByCloseRelativeOrControlledOrRelatedPerson : FactStatus
  reportedToBoardOrShareholders : FactStatus
  approvedByBoardOrShareholdersPerCharter : FactStatus
  deriving DecidableEq, Repr

/-- 第182条关联交易合规三态判定。 -/
@[legal_model] def art182TransactionCompliant (f : Art182SelfDealingFacts) : FactStatus :=
  let covered := f.isDirectOrIndirectByDo.or f.isByCloseRelativeOrControlledOrRelatedPerson
  fsImplies covered (f.reportedToBoardOrShareholders.and f.approvedByBoardOrShareholdersPerCharter)

@[legal_model] def art182Model : LegalModel (Art182SelfDealingFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 182, "1"⟩,
     "董事、监事、高级管理人员，直接或者间接与本公司订立合同或者进行交易，应当就与订立合同或者进行交易有关的事项向董事会或者股东会报告，并按照公司章程的规定经董事会或者股东会决议通过。"⟩
    "董监高及其近亲属、直接或间接控制的企业及其他关联人与公司订立合同或交易，均须向董事会或股东会报告并依章程经董事会或股东会决议通过。"
    "由董事会决议时同步触发第185条关联董事回避规则；违反本条所得收入适用第186条归入权。"
    art182TransactionCompliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 182, "2"⟩,
        "董事、监事、高级管理人员的近亲属，董事、监事、高级管理人员或者其近亲属直接或者间接控制的企业，以及与董事、监事、高级管理人员有其他关联关系的关联人，与公司订立合同或者进行交易，适用前款规定。"⟩
        "第182条第2款将自我交易规制扩展至近亲属、受控企业及其他关联人。"])
    (externalFacts := ["交易相对方身份、报告事实及董事会/股东会依章程决议情况。"])

theorem art182_self_dealing_iff (f : Art182SelfDealingFacts) :
    (art182TransactionCompliant f = .established ↔
      (f.isDirectOrIndirectByDo = .negated ∧ f.isByCloseRelativeOrControlledOrRelatedPerson = .negated) ∨
      (f.reportedToBoardOrShareholders = .established ∧
       f.approvedByBoardOrShareholdersPerCharter = .established)) ∧
    (art182TransactionCompliant f = .negated ↔
      (f.isDirectOrIndirectByDo = .established ∨ f.isByCloseRelativeOrControlledOrRelatedPerson = .established) ∧
      (f.reportedToBoardOrShareholders = .negated ∨
       f.approvedByBoardOrShareholdersPerCharter = .negated)) := by
  unfold art182TransactionCompliant
  constructor
  · rw [(fsImplies_iff _ _).1, FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff]
  · rw [(fsImplies_iff _ _).2, fs_or_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第183条：谋取公司商业机会禁止及两项法定例外 -/

/-- 第183条商业机会事实输入。 -/
@[legal_model] structure Art183OpportunityFacts where
  usurpedCompanyOpportunityUsingOffice : FactStatus
  reportedAndApprovedPerCharter : FactStatus
  companyCannotExploitByLawAdminRegOrCharter : FactStatus
  deriving DecidableEq, Repr

/-- 第183条合规三态判定。 -/
@[legal_model] def art183Compliant (f : Art183OpportunityFacts) : FactStatus :=
  fsImplies f.usurpedCompanyOpportunityUsingOffice
    (f.reportedAndApprovedPerCharter.or f.companyCannotExploitByLawAdminRegOrCharter)

@[legal_model] def art183Model : LegalModel (Art183OpportunityFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 183, "1"⟩,
     "董事、监事、高级管理人员，不得利用职务便利为自己或者他人谋取属于公司的商业机会。但是，有下列情形之一的除外："⟩
    "董监高不得利用职务便利为自己或他人谋取公司商业机会，但经报告并依章程由董事会或股东会决议通过，或依法/依行政法规/依章程公司不能利用该商业机会的除外。"
    "注意第2项例外限定于“根据法律、行政法规或者公司章程的规定”公司不能利用，不含单纯商业财力不足。"
    art183Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 183, "1.1"⟩,
        "（一）向董事会或者股东会报告，并按照公司章程的规定经董事会或者股东会决议通过；"⟩ "第183条第1款第1项。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 183, "1.2"⟩,
        "（二）根据法律、行政法规或者公司章程的规定，公司不能利用该商业机会。"⟩ "第183条第1款第2项。"])
    (externalFacts := ["是否利用职务便利谋取公司商业机会、报告决议情况及公司法定/章程不能利用事由。"])

theorem art183_corporate_opportunity_iff (f : Art183OpportunityFacts) :
    (art183Compliant f = .established ↔
      f.usurpedCompanyOpportunityUsingOffice = .negated ∨
      f.reportedAndApprovedPerCharter = .established ∨
      f.companyCannotExploitByLawAdminRegOrCharter = .established) ∧
    (art183Compliant f = .negated ↔
      f.usurpedCompanyOpportunityUsingOffice = .established ∧
      f.reportedAndApprovedPerCharter = .negated ∧
      f.companyCannotExploitByLawAdminRegOrCharter = .negated) := by
  unfold art183Compliant
  constructor
  · rw [(fsImplies_iff _ _).1, fs_or_eq_established_iff]
  · rw [(fsImplies_iff _ _).2, FactStatus.or_eq_negated_iff]

/-! ## 第184条：竞业禁止与报告决议豁免 -/

/-- 第184条竞业禁止事实输入。 -/
@[legal_model] structure Art184NonCompeteFacts where
  operatesCompetingBusinessForSelfOrOthers : FactStatus
  reportedToBoardOrShareholders : FactStatus
  approvedPerCharter : FactStatus
  deriving DecidableEq, Repr

/-- 第184条合规三态判定。 -/
@[legal_model] def art184Compliant (f : Art184NonCompeteFacts) : FactStatus :=
  fsImplies f.operatesCompetingBusinessForSelfOrOthers
    (f.reportedToBoardOrShareholders.and f.approvedPerCharter)

@[legal_model] def art184Model : LegalModel (Art184NonCompeteFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 184, "1"⟩,
     "董事、监事、高级管理人员未向董事会或者股东会报告，并按照公司章程的规定经董事会或者股东会决议通过，不得自营或者为他人经营与其任职公司同类的业务。"⟩
    "董监高未经向董事会或股东会报告并按章程经决议通过，不得自营或为他人经营与任职公司同类的业务。"
    "2023年修订将竞业禁止适用主体从旧法“董事、高管”扩展纳入“监事”，并增加董事会依章程审批路径。"
    art184Compliant
    (externalFacts := ["是否从事同类竞争业务、报告及依章程决议审批情况。"])

theorem art184_non_compete_iff (f : Art184NonCompeteFacts) :
    (art184Compliant f = .established ↔
      f.operatesCompetingBusinessForSelfOrOthers = .negated ∨
      (f.reportedToBoardOrShareholders = .established ∧ f.approvedPerCharter = .established)) ∧
    (art184Compliant f = .negated ↔
      f.operatesCompetingBusinessForSelfOrOthers = .established ∧
      (f.reportedToBoardOrShareholders = .negated ∨ f.approvedPerCharter = .negated)) := by
  unfold art184Compliant
  constructor
  · rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff]
  · rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff]

/-! ## 第185条：第182至184条事项的董事会回避（与第139条跨条结构不对称证明） -/

/-- 第185条一般公司董事会就第182至184条决议关联回避事实输入。 -/
@[legal_model] structure Art185BoardRecusalFacts where
  isArt182To184Matter : FactStatus
  hasConflictedDirector : FactStatus
  conflictedExcludedFromVotingAndTotal : FactStatus
  attendingNonConflictedDirectors : Nat
  submittedToShareholderMeeting : FactStatus
  deriving DecidableEq, Repr

/-- 第185条合规三态判定：关联董事不得参与表决且表决权不计入表决权总数；出席无关联关系董事不足3人的应当提交股东会审议。 -/
@[legal_model] def art185RecusalCompliant (f : Art185BoardRecusalFacts) : FactStatus :=
  let escalationStep :=
    if f.attendingNonConflictedDirectors < 3 then
      f.submittedToShareholderMeeting
    else
      .established
  fsImplies (f.isArt182To184Matter.and f.hasConflictedDirector)
    (f.conflictedExcludedFromVotingAndTotal.and escalationStep)

@[legal_model] def art185Model : LegalModel (Art185BoardRecusalFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 185, "1"⟩,
     "董事会对本法第一百八十二条至第一百八十四条规定的事项决议时，关联董事不得参与表决，其表决权不计入表决权总数。出席董事会会议的无关联关系董事人数不足三人的，应当将该事项提交股东会审议。"⟩
    "董事会决议关联交易、商业机会与竞业豁免事项时，关联董事不得表决且其表决权不计入表决权总数；出席无关联董事不足3人时必须提交股东会审议。"
    "与上市公司第139条对照：第185条未明文写明“不得代理其他董事行使表决权”与“过半数无关联董事出席即可举行”，两项文本差异形成待法学复核的跨条结构不对称。"
    art185RecusalCompliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 139, "1"⟩,
        "上市公司董事与董事会会议决议事项所涉及的企业或者个人有关联关系的，该董事应当及时向董事会书面报告。有关联关系的董事不得对该项决议行使表决权，也不得代理其他董事行使表决权。该董事会会议由过半数的无关联关系董事出席即可举行，董事会会议所作决议须经无关联关系董事过半数通过。出席董事会会议的无关联关系董事人数不足三人的，应当将该事项提交上市公司股东会审议。"⟩
        "第139条与第185条结构对照。"])
    (externalFacts := ["是否属第182至184条决议事项、关联董事回避与分母剔除情况、出席无关联董事人数与提交股东会情况。"])

theorem art185_board_recusal_iff (f : Art185BoardRecusalFacts) :
    (art185RecusalCompliant f = .established ↔
      (f.isArt182To184Matter = .negated ∨ f.hasConflictedDirector = .negated) ∨
      (f.conflictedExcludedFromVotingAndTotal = .established ∧
       (f.attendingNonConflictedDirectors < 3 → f.submittedToShareholderMeeting = .established))) ∧
    (art185RecusalCompliant f = .negated ↔
      f.isArt182To184Matter = .established ∧
      f.hasConflictedDirector = .established ∧
      (f.conflictedExcludedFromVotingAndTotal = .negated ∨
       (f.attendingNonConflictedDirectors < 3 ∧ f.submittedToShareholderMeeting = .negated))) := by
  unfold art185RecusalCompliant
  by_cases hlt : f.attendingNonConflictedDirectors < 3
  · constructor
    · rw [(fsImplies_iff _ _).1, fs_and_eq_negated_iff, FactStatus.and_eq_established_iff]
      simp [hlt]
    · rw [(fsImplies_iff _ _).2, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]
      simp [hlt, and_assoc]
  · constructor
    · rw [(fsImplies_iff _ _).1, fs_and_eq_negated_iff, FactStatus.and_eq_established_iff]
      simp [hlt]
    · rw [(fsImplies_iff _ _).2, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]
      simp [hlt, and_assoc]

/-- 跨条结构对照定理（第139条 vs 第185条）：
当存在关联董事代理其他董事行使表决权、且出席无关联董事不少于3人并已剔除关联董事自身表决权时，
上市公司第139条明文否定程序合规，而一般公司第185条字面要件并不直接包含禁止代理投票项（提示法学复核是否类推适用）。 -/
theorem cross_art139_vs_art185_proxy_asymmetry :
    let f139 : Art139ConflictedDirectorFacts :=
      ⟨.established, .established, .established, .established, .negated, 5, 3, 3, .negated⟩
    let f185 : Art185BoardRecusalFacts :=
      ⟨.established, .established, .established, 3, .negated⟩
    art139ProcedureCompliant f139 = .negated ∧
    art185RecusalCompliant f185 = .established := by
  decide

/-! ## 第186条：违反第181至184条所得收入的归入权 -/

/-- 第186条归入权事实输入。 -/
@[legal_model] structure Art186DisgorgementFacts where
  isDirectorSupervisorOrOfficer : FactStatus
  violatedArt181To184 : FactStatus
  obtainedIncomeFromViolation : FactStatus
  deriving DecidableEq, Repr

/-- 第186条所得收入应当归公司所有三态判定。 -/
@[legal_model] def art186IncomeBelongsToCompany (f : Art186DisgorgementFacts) : FactStatus :=
  FactStatus.all [f.isDirectorSupervisorOrOfficer, f.violatedArt181To184, f.obtainedIncomeFromViolation]

@[legal_model] def art186Model : LegalModel (Art186DisgorgementFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 186, "1"⟩,
     "董事、监事、高级管理人员违反本法第一百八十一条至第一百八十四条规定所得的收入应当归公司所有。"⟩
    "董监高违反第181条至第184条任一忠实义务规则所得收入依法归公司所有（归入权）。"
    "归入权与第188条损害赔偿责任并行，具体净收益核算方法由司法实务核定。"
    art186IncomeBelongsToCompany
    (externalFacts := ["主体身份、是否违反第181至184条以及是否因该违规获得收入。"])

theorem art186_disgorgement_iff (f : Art186DisgorgementFacts) :
    (art186IncomeBelongsToCompany f = .established ↔
      f.isDirectorSupervisorOrOfficer = .established ∧
      f.violatedArt181To184 = .established ∧
      f.obtainedIncomeFromViolation = .established) ∧
    (art186IncomeBelongsToCompany f = .negated ↔
      f.isDirectorSupervisorOrOfficer = .negated ∨
      f.violatedArt181To184 = .negated ∨
      f.obtainedIncomeFromViolation = .negated) := by
  unfold art186IncomeBelongsToCompany
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-! ## 第187条：董监高列席股东会与接受质询义务 -/

/-- 第187条列席与接受质询事实输入。 -/
@[legal_model] structure Art187AttendanceAndInquiryFacts where
  shareholderMeetingRequestedAttendance : FactStatus
  attendedMeeting : FactStatus
  answeredShareholderInquiries : FactStatus
  deriving DecidableEq, Repr

/-- 第187条合规三态判定。 -/
@[legal_model] def art187Compliant (f : Art187AttendanceAndInquiryFacts) : FactStatus :=
  fsImplies f.shareholderMeetingRequestedAttendance
    (f.attendedMeeting.and f.answeredShareholderInquiries)

@[legal_model] def art187Model : LegalModel (Art187AttendanceAndInquiryFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 187, "1"⟩,
     "股东会要求董事、监事、高级管理人员列席会议的，董事、监事、高级管理人员应当列席并接受股东的质询。"⟩
    "经股东会要求列席会议时，董事、监事、高级管理人员负有列席并接受股东质询的法定义务。"
    "股东会未提出列席要求时不触发本条义务。"
    art187Compliant
    (externalFacts := ["股东会是否发出列席要求、是否实际列席及是否接受股东质询。"])

theorem art187_attendance_inquiry_iff (f : Art187AttendanceAndInquiryFacts) :
    (art187Compliant f = .established ↔
      f.shareholderMeetingRequestedAttendance = .negated ∨
      (f.attendedMeeting = .established ∧ f.answeredShareholderInquiries = .established)) ∧
    (art187Compliant f = .negated ↔
      f.shareholderMeetingRequestedAttendance = .established ∧
      (f.attendedMeeting = .negated ∨ f.answeredShareholderInquiries = .negated)) := by
  unfold art187Compliant
  constructor
  · rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff]
  · rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff]

/-! ## 第188条至第191条、第193条主体枚举与赔偿责任（含监事范围不对称证明） -/

/-- 公司治理核心任职角色枚举（用于第188、190、191、193条主体范围对照）。 -/
@[legal_model, legal_non_action] inductive CorporateOfficerRole where
  | director
  | supervisor
  | seniorOfficer
  deriving DecidableEq, Repr

@[legal_model] def art188CoveredRoles : LegalModel (List CorporateOfficerRole) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 188, "1"⟩,
       "董事、监事、高级管理人员执行职务违反法律、行政法规或者公司章程的规定，给公司造成损失的，应当承担赔偿责任。"⟩
      "第188条对公司损害赔偿责任涵盖董事、监事、高级管理人员全部三类主体。"
      "对照第190条与第191条仅明列董事、高级管理人员，以及第193条责任保险仅明列董事。")
    [("董事", .director), ("监事", .supervisor), ("高级管理人员", .seniorOfficer)]

@[legal_model] def art188CoveredRolesMapping :
    LegalModel.EnumerationMapping art188CoveredRoles :=
  art188CoveredRoles.mapAtoms
    [("董事", .director), ("监事", .supervisor), ("高级管理人员", .seniorOfficer)]

/-- 第188条对公司损害赔偿事实输入。 -/
@[legal_model] structure Art188CompanyDamagesFacts where
  role : CorporateOfficerRole
  violatedLawAdminRegOrCharterInDuty : FactStatus
  causedLossToCompany : FactStatus
  deriving DecidableEq, Repr

/-- 第188条对公司承担赔偿责任三态判定（全部三类角色均覆盖）。 -/
@[legal_model] def art188LiableToCompany (f : Art188CompanyDamagesFacts) : FactStatus :=
  let roleCovered : FactStatus :=
    match f.role with
    | .director | .supervisor | .seniorOfficer => .established
  FactStatus.all [roleCovered, f.violatedLawAdminRegOrCharterInDuty, f.causedLossToCompany]

@[legal_model] def art188Model : LegalModel (Art188CompanyDamagesFacts → FactStatus) :=
  art188CoveredRoles.withExpected art188LiableToCompany
    "董事、监事、高级管理人员执行职务违反法律、行政法规或公司章程给公司造成损失的，均应当承担赔偿责任。"
    "本条责任可通过第189条股东代表诉讼主张。"

theorem art188_company_damages_iff (f : Art188CompanyDamagesFacts) :
    (art188LiableToCompany f = .established ↔
      f.violatedLawAdminRegOrCharterInDuty = .established ∧ f.causedLossToCompany = .established) ∧
    (art188LiableToCompany f = .negated ↔
      f.violatedLawAdminRegOrCharterInDuty = .negated ∨ f.causedLossToCompany = .negated) := by
  unfold art188LiableToCompany
  have hr :
      (match f.role with
       | .director | .supervisor | .seniorOfficer => FactStatus.established) = .established := by
    cases f.role <;> rfl
  rw [hr]
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, true_and]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, reduceCtorEq, false_or]

/-! ## 第189条：股东代表诉讼与全资子公司双重代表诉讼 -/

/-- 第189条股东代表诉讼与双重代表诉讼事实输入。 -/
@[legal_model] structure Art189DerivativeSuitFacts where
  isLlcShareholder : FactStatus
  isJscShareholder : FactStatus
  consecutiveHoldingDays : Nat
  totalCompanyShares : Nat
  heldOrJointShares : Nat
  hasUnderlyingArt188OrThirdPartyClaim : FactStatus
  isWhollyOwnedSubsidiaryClaim : FactStatus
  submittedWrittenDemandToProperOrgan : FactStatus
  organRefusedToSue : FactStatus
  daysSinceDemandWithoutFiling : Nat
  isUrgentIrreparableHarm : FactStatus
  deriving DecidableEq, Repr

/-- 第189条原告适格性三态判定：有限责任公司任一股东，或股份有限公司连续180日以上单独或合计持有1%以上股份的股东（精确整数交叉相乘 `0 < total ∧ total ≤ 100 * held`）。 -/
@[legal_model] def art189StandingQualified (f : Art189DerivativeSuitFacts) : FactStatus :=
  let jscThreshold :=
    FactStatus.ofBool
      (decide (180 ≤ f.consecutiveHoldingDays ∧
               0 < f.totalCompanyShares ∧
               f.totalCompanyShares ≤ 100 * f.heldOrJointShares))
  f.isLlcShareholder.or (f.isJscShareholder.and jscThreshold)

/-- 第189条直接以自己名义提起代表诉讼（含全资子公司双重代表诉讼）资格三态判定。 -/
@[legal_model] def art189CanFileDirectDerivativeSuit (f : Art189DerivativeSuitFacts) : FactStatus :=
  let demandExhausted :=
    f.submittedWrittenDemandToProperOrgan.and
      (f.organRefusedToSue.or (FactStatus.ofBool (decide (30 ≤ f.daysSinceDemandWithoutFiling))))
  let preSuitSatisfied := demandExhausted.or f.isUrgentIrreparableHarm
  let scopeValid := f.isWhollyOwnedSubsidiaryClaim.or f.isWhollyOwnedSubsidiaryClaim.not
  FactStatus.all
    [art189StandingQualified f,
     f.hasUnderlyingArt188OrThirdPartyClaim,
     preSuitSatisfied,
     scopeValid]

@[legal_model] def art189Model : LegalModel (Art189DerivativeSuitFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 189, "1"⟩,
     "董事、高级管理人员有前条规定的情形的，有限责任公司的股东、股份有限公司连续一百八十日以上单独或者合计持有公司百分之一以上股份的股东，可以书面请求监事会向人民法院提起诉讼；监事有前条规定的情形的，前述股东可以书面请求董事会向人民法院提起诉讼。"⟩
    "有限责任公司股东及股份有限公司连续180日以上单独或合计持股1%以上股东享有股东代表诉讼及全资子公司双重代表诉讼主体资格；经书面请求对应前置机关后遭拒绝、满30日未起诉或情况紧急不立即起诉将致难以弥补损害的，有权以自己名义直接起诉。"
    "原文明确写明“连续一百八十日以上”与“三十日内”，故直接采用精确自然日阈值；不设监事会的公司由审计委员会等对应前置主体由外部事实核定。"
    art189CanFileDirectDerivativeSuit
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 189, "2"⟩,
        "监事会或者董事会收到前款规定的股东书面请求后拒绝提起诉讼，或者自收到请求之日起三十日内未提起诉讼，或者情况紧急、不立即提起诉讼将会使公司利益受到难以弥补的损害的，前款规定的股东有权为公司利益以自己的名义直接向人民法院提起诉讼。"⟩
        "第189条第2款规定前置程序穷尽与紧急直诉例外。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 189, "3"⟩,
        "他人侵犯公司合法权益，给公司造成损失的，本条第一款规定的股东可以依照前两款的规定向人民法院提起诉讼。"⟩
        "第189条第3款扩展至他人侵犯公司合法权益。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 189, "4"⟩,
        "公司全资子公司的董事、监事、高级管理人员有前条规定情形，或者他人侵犯公司全资子公司合法权益造成损失的，有限责任公司的股东、股份有限公司连续一百八十日以上单独或者合计持有公司百分之一以上股份的股东，可以依照前三款规定书面请求全资子公司的监事会、董事会向人民法院提起诉讼或者以自己的名义直接向人民法院提起诉讼。"⟩
        "第189条第4款确立全资子公司双重代表诉讼。"])
    (externalFacts := ["股东类型、持股天数与比例、侵权/违信事由、是否全资子公司、前置书面请求及紧急事由。"])

theorem art189_derivative_suit_full_iff (f : Art189DerivativeSuitFacts) :
    (art189StandingQualified f = .established ↔
      f.isLlcShareholder = .established ∨
      (f.isJscShareholder = .established ∧
       180 ≤ f.consecutiveHoldingDays ∧
       0 < f.totalCompanyShares ∧
       f.totalCompanyShares ≤ 100 * f.heldOrJointShares)) ∧
    (art189StandingQualified f = .negated ↔
      f.isLlcShareholder = .negated ∧
      (f.isJscShareholder = .negated ∨
       ¬ (180 ≤ f.consecutiveHoldingDays ∧
          0 < f.totalCompanyShares ∧
          f.totalCompanyShares ≤ 100 * f.heldOrJointShares))) ∧
    (art189CanFileDirectDerivativeSuit f = .established ↔
      art189StandingQualified f = .established ∧
      f.hasUnderlyingArt188OrThirdPartyClaim = .established ∧
      ((f.submittedWrittenDemandToProperOrgan = .established ∧
        (f.organRefusedToSue = .established ∨ 30 ≤ f.daysSinceDemandWithoutFiling)) ∨
       f.isUrgentIrreparableHarm = .established) ∧
      (f.isWhollyOwnedSubsidiaryClaim = .established ∨
       f.isWhollyOwnedSubsidiaryClaim = .negated)) ∧
    (art189CanFileDirectDerivativeSuit f = .negated ↔
      art189StandingQualified f = .negated ∨
      f.hasUnderlyingArt188OrThirdPartyClaim = .negated ∨
      ((f.submittedWrittenDemandToProperOrgan = .negated ∨
        (f.organRefusedToSue = .negated ∧ f.daysSinceDemandWithoutFiling < 30)) ∧
       f.isUrgentIrreparableHarm = .negated)) := by
  have hScope :
      (f.isWhollyOwnedSubsidiaryClaim.or f.isWhollyOwnedSubsidiaryClaim.not = .established ↔
        f.isWhollyOwnedSubsidiaryClaim = .established ∨ f.isWhollyOwnedSubsidiaryClaim = .negated) ∧
      (f.isWhollyOwnedSubsidiaryClaim.or f.isWhollyOwnedSubsidiaryClaim.not = .negated ↔ False) := by
    cases f.isWhollyOwnedSubsidiaryClaim <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold art189StandingQualified
    simp only [fs_or_eq_established_iff, FactStatus.and_eq_established_iff,
      (fs_ofBool_iff _).1, decide_eq_true_eq]
  · unfold art189StandingQualified
    simp only [FactStatus.or_eq_negated_iff, fs_and_eq_negated_iff,
      (fs_ofBool_iff _).2, decide_eq_false_iff_not]
  · unfold art189CanFileDirectDerivativeSuit
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, fs_or_eq_established_iff, FactStatus.and_eq_established_iff,
      (fs_ofBool_iff _).1, decide_eq_true_eq, hScope.1]
  · unfold art189CanFileDirectDerivativeSuit
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, FactStatus.or_eq_negated_iff, fs_and_eq_negated_iff,
      (fs_ofBool_iff _).2, decide_eq_false_iff_not, Nat.not_le, hScope.2, or_false]

/-! ## 第190条：股东直接诉讼（仅列明董事、高级管理人员，不含监事） -/

/-- 第190条股东直接诉讼事实输入。 -/
@[legal_model] structure Art190DirectSuitFacts where
  defendantRole : CorporateOfficerRole
  violatedLawAdminRegOrCharter : FactStatus
  harmedShareholderInterest : FactStatus
  deriving DecidableEq, Repr

/-- 第190条股东直接诉讼请求权三态判定（文本明确限定被告主体为董事、高级管理人员，不含监事）。 -/
@[legal_model] def art190DirectSuitCovered (f : Art190DirectSuitFacts) : FactStatus :=
  let roleCovered : FactStatus :=
    match f.defendantRole with
    | .director | .seniorOfficer => .established
    | .supervisor => .negated
  FactStatus.all [roleCovered, f.violatedLawAdminRegOrCharter, f.harmedShareholderInterest]

@[legal_model] def art190Model : LegalModel (Art190DirectSuitFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 190, "1"⟩,
     "董事、高级管理人员违反法律、行政法规或者公司章程的规定，损害股东利益的，股东可以向人民法院提起诉讼。"⟩
    "董事、高级管理人员违反法律、行政法规或章程损害股东利益时，股东有权直接提起诉讼；条文主体未列明监事。"
    "监事损害股东利益时是否援引《民法典》侵权编或类推本条留交法学复核。"
    art190DirectSuitCovered
    (externalFacts := ["被告任职角色、违法违章行为及对股东利益的直接损害。"])

theorem art190_direct_suit_iff (f : Art190DirectSuitFacts) :
    (art190DirectSuitCovered f = .established ↔
      f.defendantRole ≠ .supervisor ∧
      f.violatedLawAdminRegOrCharter = .established ∧
      f.harmedShareholderInterest = .established) ∧
    (art190DirectSuitCovered f = .negated ↔
      f.defendantRole = .supervisor ∨
      f.violatedLawAdminRegOrCharter = .negated ∨
      f.harmedShareholderInterest = .negated) := by
  unfold art190DirectSuitCovered
  cases f.defendantRole <;> constructor
  all_goals
    simp only [FactStatus.all_eq_established_iff, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, reduceCtorEq, ne_eq, not_false_eq_true,
      true_and, false_or, true_or, not_true_eq_false, false_and]

/-! ## 第191条：董事、高级管理人员执行职务致他人损害的对外责任（2023年新增） -/

/-- 第191条职务侵权对外赔偿事实输入。 -/
@[legal_model] structure Art191ExternalTortFacts where
  actorRole : CorporateOfficerRole
  actedInPerformanceOfDuty : FactStatus
  causedHarmToThirdParty : FactStatus
  hadIntentOrGrossNegligence : FactStatus
  deriving DecidableEq, Repr

/-- 第191条公司赔偿与个人赔偿综合结果。 -/
@[legal_model] structure Art191Outcome where
  companyLiable : FactStatus
  personalLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第191条全分支评估（仅覆盖董事、高级管理人员；公司承担赔偿责任，个人须存在故意或重大过失方同步承担赔偿责任）。 -/
@[legal_model] def art191Evaluate (f : Art191ExternalTortFacts) : Art191Outcome :=
  let roleCovered : FactStatus :=
    match f.actorRole with
    | .director | .seniorOfficer => .established
    | .supervisor => .negated
  let base := FactStatus.all [roleCovered, f.actedInPerformanceOfDuty, f.causedHarmToThirdParty]
  { companyLiable := base
    personalLiability := base.and f.hadIntentOrGrossNegligence }

@[legal_model] def art191Model : LegalModel (Art191ExternalTortFacts → Art191Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 191, "1"⟩,
     "董事、高级管理人员执行职务，给他人造成损害的，公司应当承担赔偿责任；董事、高级管理人员存在故意或者重大过失的，也应当承担赔偿责任。"⟩
    "董事、高级管理人员执行职务致他人损害由公司承担赔偿责任；本人存在故意或重大过失的，也应承担赔偿责任；条文主体未列明监事。"
    "个人赔偿与公司赔偿系连带还是不真正连带责任，以及一般过失豁免边界，留交司法解释与法学复核。"
    art191Evaluate
    (externalFacts := ["行为人职务身份、是否执行职务、第三人损害及故意或重大过失认定。"])

theorem art191_external_tort_full_iff (f : Art191ExternalTortFacts) :
    ((art191Evaluate f).companyLiable = .established ↔
      f.actorRole ≠ .supervisor ∧
      f.actedInPerformanceOfDuty = .established ∧
      f.causedHarmToThirdParty = .established) ∧
    ((art191Evaluate f).companyLiable = .negated ↔
      f.actorRole = .supervisor ∨
      f.actedInPerformanceOfDuty = .negated ∨
      f.causedHarmToThirdParty = .negated) ∧
    ((art191Evaluate f).personalLiability = .established ↔
      (art191Evaluate f).companyLiable = .established ∧
      f.hadIntentOrGrossNegligence = .established) ∧
    ((art191Evaluate f).personalLiability = .negated ↔
      (art191Evaluate f).companyLiable = .negated ∨
      f.hadIntentOrGrossNegligence = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold art191Evaluate
    cases f.actorRole <;>
      simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, reduceCtorEq, ne_eq, not_false_eq_true, true_and,
        not_true_eq_false, false_and]
  · unfold art191Evaluate
    cases f.actorRole <;>
      simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, reduceCtorEq, false_or, true_or]
  · unfold art191Evaluate
    exact FactStatus.and_eq_established_iff _ _
  · unfold art191Evaluate
    exact fs_and_eq_negated_iff _ _

/-! ## 第192条：控股股东、实际控制人指示董事高管损害利益的连带责任（2023年新增） -/

/-- 第192条影子指示连带责任事实输入。 -/
@[legal_model] structure Art192ShadowInstructionFacts where
  isControllingShareholderOrActualController : FactStatus
  instructedDirectorOrOfficer : FactStatus
  actHarmedCompanyOrShareholderInterests : FactStatus
  deriving DecidableEq, Repr

/-- 第192条与被指示董事、高级管理人员承担连带责任三态判定。 -/
@[legal_model] def art192JointLiability (f : Art192ShadowInstructionFacts) : FactStatus :=
  FactStatus.all
    [f.isControllingShareholderOrActualController,
     f.instructedDirectorOrOfficer,
     f.actHarmedCompanyOrShareholderInterests]

@[legal_model] def art192Model : LegalModel (Art192ShadowInstructionFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 192, "1"⟩,
     "公司的控股股东、实际控制人指示董事、高级管理人员从事损害公司或者股东利益的行为的，与该董事、高级管理人员承担连带责任。"⟩
    "控股股东、实际控制人指示董事、高级管理人员从事损害公司或股东利益的行为时，与该董事、高级管理人员承担连带责任。"
    "与第180条第3款事实董事直接履职规则互补，覆盖幕后指示但不直接出面执行事务的情形。"
    art192JointLiability
    (externalFacts := ["控股股东或实际控制人身份、指示事实及损害公司或股东利益的行为认定。"])

theorem art192_shadow_instruction_iff (f : Art192ShadowInstructionFacts) :
    (art192JointLiability f = .established ↔
      f.isControllingShareholderOrActualController = .established ∧
      f.instructedDirectorOrOfficer = .established ∧
      f.actHarmedCompanyOrShareholderInterests = .established) ∧
    (art192JointLiability f = .negated ↔
      f.isControllingShareholderOrActualController = .negated ∨
      f.instructedDirectorOrOfficer = .negated ∨
      f.actHarmedCompanyOrShareholderInterests = .negated) := by
  unfold art192JointLiability
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-! ## 第193条：董事责任保险投保与董事会向股东会报告义务 -/

/-- 第193条董事责任保险事实输入。 -/
@[legal_model] structure Art193DirectorInsuranceFacts where
  insuredRole : CorporateOfficerRole
  insuredDuringTenureForDutyLiability : FactStatus
  purchasedOrRenewed : FactStatus
  boardReportedAmountScopeAndRateToShareholders : FactStatus
  deriving DecidableEq, Repr

/-- 第193条法定授权覆盖与投保/续保后报告合规综合结果。 -/
@[legal_model] structure Art193Outcome where
  expresslyAuthorizedByArt193 : FactStatus
  reportingDutyCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第193条三态评估（第193条第1款仅明列“董事”）。 -/
@[legal_model] def art193Evaluate (f : Art193DirectorInsuranceFacts) : Art193Outcome :=
  let roleExpress : FactStatus :=
    match f.insuredRole with
    | .director => .established
    | .supervisor | .seniorOfficer => .negated
  { expresslyAuthorizedByArt193 := roleExpress.and f.insuredDuringTenureForDutyLiability
    reportingDutyCompliant :=
      fsImplies (roleExpress.and f.purchasedOrRenewed)
        f.boardReportedAmountScopeAndRateToShareholders }

@[legal_model] def art193Model : LegalModel (Art193DirectorInsuranceFacts → Art193Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 193, "1"⟩,
     "公司可以在董事任职期间为董事因执行公司职务承担的赔偿责任投保责任保险。"⟩
    "公司可在董事任职期间为董事因执行公司职务承担的赔偿责任投保责任保险；投保或续保后，董事会应当向股东会报告投保金额、承保范围及保险费率。"
    "本条明文仅列“董事”，公司为监事或非董事高级管理人员投保责任保险的可行性留交法学复核。"
    art193Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 193, "2"⟩,
        "公司为董事投保责任保险或者续保后，董事会应当向股东会报告责任保险的投保金额、承保范围及保险费率等内容。"⟩
        "第193条第2款规定投保或续保后董事会向股东会的强制报告义务。"])
    (externalFacts := ["被保险人角色、是否在任职期间及投保/续保后董事会向股东会报告情况。"])

theorem art193_director_insurance_full_iff (f : Art193DirectorInsuranceFacts) :
    ((art193Evaluate f).expresslyAuthorizedByArt193 = .established ↔
      f.insuredRole = .director ∧ f.insuredDuringTenureForDutyLiability = .established) ∧
    ((art193Evaluate f).expresslyAuthorizedByArt193 = .negated ↔
      f.insuredRole ≠ .director ∨ f.insuredDuringTenureForDutyLiability = .negated) ∧
    ((art193Evaluate f).reportingDutyCompliant = .established ↔
      (f.insuredRole ≠ .director ∨ f.purchasedOrRenewed = .negated) ∨
      f.boardReportedAmountScopeAndRateToShareholders = .established) ∧
    ((art193Evaluate f).reportingDutyCompliant = .negated ↔
      f.insuredRole = .director ∧
      f.purchasedOrRenewed = .established ∧
      f.boardReportedAmountScopeAndRateToShareholders = .negated) := by
  unfold art193Evaluate
  cases f.insuredRole <;> refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
      (fsImplies_iff _ _).1, (fsImplies_iff _ _).2, reduceCtorEq, ne_eq,
      not_false_eq_true, not_true_eq_false, true_and, false_and, true_or, false_or]

/-- 第188条 vs 第190、191、193条主体范围不对称定理：
同一“监事”主体在执行职务违法违章且故意造成损失的情形下，落入第188条对公司赔偿责任范围，
却不在第190条股东直接诉讼、第191条对外职务侵权与第193条责任保险的明文主体列举之中。 -/
theorem cross_art188_vs_art190_191_193_supervisor_asymmetry :
    art188LiableToCompany ⟨.supervisor, .established, .established⟩ = .established ∧
    art190DirectSuitCovered ⟨.supervisor, .established, .established⟩ = .negated ∧
    (art191Evaluate ⟨.supervisor, .established, .established, .established⟩).companyLiable = .negated ∧
    (art193Evaluate ⟨.supervisor, .established, .established, .established⟩).expresslyAuthorizedByArt193 = .negated := by
  decide

end CnLaw.Semantics.CivilCommercial.CompanyLawPart2.DirectorsOfficersDuties
