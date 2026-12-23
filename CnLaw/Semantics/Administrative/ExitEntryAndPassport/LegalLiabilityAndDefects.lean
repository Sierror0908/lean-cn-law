import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国出境入境管理法》法律责任体系与精确算术/期限结构证明（第70–88条）

2012年6月30日通过，2013年7月1日施行，现行有效（全国法律骨架 `cn_04_058`）。
官方文本核对自国家法律法规数据库与固定镜像 `lexifina/china-law@8cfb75cf/法律/出境入境管理法`。

本模块完整形式化第七章全部19条（第70–88条），严格遵循纯内核精确算术与公历期限规范：
- 全部金额统一采用整数“分”（`Nat`，`1 元 = 100 分`），杜绝浮点近似；
- 涉及自然月/年的法定禁办、禁入境期限（第75条6个月至3年、第81条第3款10年）统一调用
  `CnLaw.Kernel.TimePeriod.Ymd`（`addMonthsInclusive?`、`addYearsInclusive?`），零天数硬编码近似；
- 严守反隐藏冲突铁律（No-Hiding Rule），对第七章内部及跨条款真实结构特征给出纯内核定理：
  1. **第71条“可以并处”导致的严重档最低罚款倒挂**：一般档强制罚款下限 1,000 元（100,000 分），
     情节严重档处 5–10 日拘留且“可以并处”2,000–10,000 元罚款，导致严重档强制罚款下限为 0 分（严格低于一般档下限，
     对比第72、73、79条均采强制“并处”）；本定理忠实刻画罚金下限结构，不把拘留曲解为轻于罚款；
  2. **第78条非法居留按日计罚的20日封顶饱和与第70条5,000元权限切割**：每非法居留一日 500 元、总额封顶 10,000 元，
     满20日后边际罚款归零；1–10日落入县级以上公安出入境管理机构5,000元权限内，11–20日超出；
     且1日非法居留罚款（500元）低于第78条第2款监护人罚款上限（1,000元）；
  3. **第80条非法就业/介绍/聘用的饱和临界点与单人上限反差**：介绍个人10人封顶（5万元）、介绍单位20人封顶（10万元），
     1–10人内个人与单位数额相等；非法聘用10人封顶（10万元），且单人聘用定额罚款（1万元）低于第80条第1款
     非法就业者个人罚款上限（2万元）；
  4. **第86条边检500元以下当场处罚在全章罚则中的精确可达域**：在全部定额/区间罚则中，仅第76、78(1)首日、
     78(2)、82条（及经第83条第2款减轻后）可落入 500 元以下，第71–74、79–80、83(1)、84条强制下限均严格高于 500 元；
  5. **第75条与第12条第4项遣返事由文义不对称**：第75条仅写“出境后非法前往其他国家或者地区被遣返”，
     而第12条第4项（及《护照法》第14条）并列涵摄“非法出境、非法居留、非法就业”三类遣返事由；
  6. **第81条公安部驱逐出境终局与10年禁入境**（精确公历10年，含闰年日历校验，对比第62条第3款1–5年遣送禁入境）。
-/

namespace CnLaw.Semantics.Administrative.ExitEntryAndPassport.LegalLiabilityAndDefects
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值前提未确证时保留未定，避免越域推出肯定或否定结论"]
private def whenConfirmed (condition result : FactStatus) : FactStatus :=
  if condition = .established then result else .undetermined

@[legal_auxiliary "对可缺失数值应用布尔测试，缺失时保持未定"]
private def test? {α : Type} (x : Option α) (p : α → Bool) : FactStatus :=
  match x with
  | none => .undetermined
  | some v => .ofBool (p v)

@[legal_auxiliary "三值逻辑合取展开辅助定理，不含独立法律判断"]
private theorem both_iff (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取展开辅助定理，不含独立法律判断"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定展开辅助定理，不含独立法律判断"]
private theorem not_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值布尔提升还原辅助定理，不含独立法律判断"]
private theorem ofBool_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-! ## 通用罚则区间表示（金额单位：分，1元 = 100分） -/

/-- 单档行政处罚幅度结构（罚款单位为整数“分”，拘留单位为“日”）。 -/
@[legal_model] structure PenaltyBand where
  /-- 强制罚款下限（分）；“可以并处”或仅警告时强制下限为 0。 -/
  mandatoryFineMinFen : Nat
  /-- 法定罚款区间下限（分，含可并处罚款启动值）。 -/
  statedFineMinFen : Nat
  /-- 法定罚款上限（分）；无罚款时为 0。 -/
  fineMaxFen : Nat
  /-- 法定拘留最低日数（0 表示不适用拘留）。 -/
  detentionMinDays : Nat
  /-- 法定拘留最高日数（0 表示不适用拘留）。 -/
  detentionMaxDays : Nat
  /-- 是否法定配置警告。 -/
  includesWarning : Bool
  /-- 有违法所得时是否强制没收违法所得。 -/
  confiscateIllegalGains : Bool
  deriving DecidableEq, Repr

/-! ## 第70条：第七章行政处罚决定权限与5,000元出入境管理机构授权边界 -/

/-- 第70条处罚决定机关评估输入（拟处罚款单位：分）。 -/
@[legal_model] structure PenaltyCompetenceInput where
  /-- 本章另有特别规定（如第81条第2款公安部驱逐出境、第75条边检收缴/签发机关拒发）。 -/
  chapterSpecifiesOtherOrgan : FactStatus
  isCountyPlusPolice : FactStatus
  isBorderInspection : FactStatus
  isCountyPlusPoliceExitEntryAdmin : FactStatus
  isWarningOnly : Bool
  hasDetentionOrOtherMeasure : Bool
  proposedFineFen : Nat

@[legal_model] def art70PenaltyCompetence : LegalModel (PenaltyCompetenceInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 70, "1"⟩,
        "本章规定的行政处罚，除本章另有规定外，由县级以上地方人民政府公安机关或者出入境边防检查机关决定；其中警告或者五千元以下罚款，可以由县级以上地方人民政府公安机关出入境管理机构决定。"⟩
     methods := [.literal]
     conclusion := "除本章另有规定外，行政处罚由县级以上地方公安机关或边检机关决定；仅限警告或者不超过5,000元（500,000分，含本数）且不并处拘留等其他罚种的处罚，可由县级以上地方公安出入境管理机构决定。"
     scopeNote := "五千元以下含五千元整（500,000分），超出1分（500,001分）或并处拘留时公安出入境管理机构无独立决定权。"
     assumptions := ["金额以整数分计，5,000元 = 500,000分；并处拘留或其他非警告/罚款罚种不落入后半句委托权限。"]
     externalFacts := ["本章是否另有专属机关规定、作出决定机关类别与拟定处罚种类及数额。"] },
   fun r =>
     whenConfirmed r.chapterSpecifiesOtherOrgan.not
       ((r.isCountyPlusPolice.or r.isBorderInspection).or
         (r.isCountyPlusPoliceExitEntryAdmin.and
           (FactStatus.ofBool (!r.hasDetentionOrOtherMeasure &&
             (r.isWarningOnly || decide (r.proposedFineFen ≤ 500_000))))))⟩

/-- 公安机关出入境管理机构的5,000元（500,000分）精确上限边界：500,000分合法，500,001分越权，并处拘留越权。 -/
theorem art70ExitEntryAdmin_5000yuan_boundary :
    art70PenaltyCompetence.expected ⟨.negated, .negated, .negated, .established, false, false, 500_000⟩ = .established ∧
    art70PenaltyCompetence.expected ⟨.negated, .negated, .negated, .established, false, false, 500_001⟩ = .negated ∧
    art70PenaltyCompetence.expected ⟨.negated, .negated, .negated, .established, false, true, 100_000⟩ = .negated := by
  decide

/-! ## 第71条：四类非法出境入境行为与严重档“可以并处”最低罚款结构 -/

/-- 第71条四类非法出境入境行为输入。 -/
@[legal_model] structure Art71IllegalCrossingInput where
  usedForgedAlteredOrFraudDoc : FactStatus
  impersonatedOthersDoc : FactStatus
  evadedBorderInspection : FactStatus
  otherIllegalCrossing : FactStatus
  seriousCircumstances : Bool

@[legal_model] structure Art71Outcome where
  liabilityTriggered : FactStatus
  band : PenaltyBand

@[legal_model] def art71IllegalCrossingPenalty :
    LegalModel (Art71IllegalCrossingInput → Art71Outcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 71, "1"⟩,
        "有下列行为之一的，处一千元以上五千元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处二千元以上一万元以下罚款：\n（一）持用伪造、变造、骗取的出境入境证件出境入境的；\n（二）冒用他人出境入境证件出境入境的；\n（三）逃避出境入境边防检查的；\n（四）以其他方式非法出境入境的。"⟩
     methods := [.literal]
     conclusion := "四类非法出境入境行为之一成立即处罚：一般情形强制处1,000至5,000元罚款；情节严重处5至10日拘留，并可裁量并处2,000至10,000元罚款（因系“可以并处”，严重档单就罚款而言强制下限为0分）。"
     scopeNote := "《护照法》第19条明确转致本条处理伪造/变造/冒用护照出入国（边）境行为；严重档无强制并处罚款系以拘留为主罚之立法选择，是否构成结构瑕疵留交法学复核。"
     externalFacts := ["四项非法出入境行为事实及是否属于情节严重。"] },
   fun r =>
     let trig := (r.usedForgedAlteredOrFraudDoc.or r.impersonatedOthersDoc).or
       (r.evadedBorderInspection.or r.otherIllegalCrossing)
     let band := if r.seriousCircumstances then
         { mandatoryFineMinFen := 0, statedFineMinFen := 200_000, fineMaxFen := 1_000_000,
           detentionMinDays := 5, detentionMaxDays := 10,
           includesWarning := false, confiscateIllegalGains := false }
       else
         { mandatoryFineMinFen := 100_000, statedFineMinFen := 100_000, fineMaxFen := 500_000,
           detentionMinDays := 0, detentionMaxDays := 0,
           includesWarning := false, confiscateIllegalGains := false }
     { liabilityTriggered := trig, band := band }⟩

/-- 反隐藏冲突定理（第71条严重档“可以并处”罚款下限结构）：
一般档强制罚款下限为 1,000 元（100,000 分），情节严重档虽增设 5–10 日拘留且罚款上限升至 10,000 元，
但因采用“可以并处”，其强制罚款下限降为 0 分，严格低于一般档强制罚款下限。 -/
theorem art71_serious_optional_fine_floor_below_normal :
    let normal := (art71IllegalCrossingPenalty.expected ⟨.established, .negated, .negated, .negated, false⟩).band
    let serious := (art71IllegalCrossingPenalty.expected ⟨.established, .negated, .negated, .negated, true⟩).band
    normal.mandatoryFineMinFen = 100_000 ∧
    serious.mandatoryFineMinFen = 0 ∧
    serious.mandatoryFineMinFen < normal.mandatoryFineMinFen ∧
    normal.detentionMinDays < serious.detentionMinDays ∧
    normal.fineMaxFen < serious.fineMaxFen := by
  decide

/-- 第71条全分量全称刻画：对任意四项行为三态与严重情节标志，完整锁定触发判定及一般/严重两档全部罚则字段。 -/
theorem art71IllegalCrossingPenalty_spec (r : Art71IllegalCrossingInput) :
    ((art71IllegalCrossingPenalty.expected r).liabilityTriggered = .established ↔
      r.usedForgedAlteredOrFraudDoc = .established ∨ r.impersonatedOthersDoc = .established ∨
      r.evadedBorderInspection = .established ∨ r.otherIllegalCrossing = .established) ∧
    ((art71IllegalCrossingPenalty.expected r).liabilityTriggered = .negated ↔
      r.usedForgedAlteredOrFraudDoc = .negated ∧ r.impersonatedOthersDoc = .negated ∧
      r.evadedBorderInspection = .negated ∧ r.otherIllegalCrossing = .negated) ∧
    (r.seriousCircumstances = false →
      (art71IllegalCrossingPenalty.expected r).band =
        { mandatoryFineMinFen := 100_000, statedFineMinFen := 100_000, fineMaxFen := 500_000,
          detentionMinDays := 0, detentionMaxDays := 0,
          includesWarning := false, confiscateIllegalGains := false }) ∧
    (r.seriousCircumstances = true →
      (art71IllegalCrossingPenalty.expected r).band =
        { mandatoryFineMinFen := 0, statedFineMinFen := 200_000, fineMaxFen := 1_000_000,
          detentionMinDays := 5, detentionMaxDays := 10,
          includesWarning := false, confiscateIllegalGains := false }) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [art71IllegalCrossingPenalty, either_iff, or_assoc]
  · simp [art71IllegalCrossingPenalty, FactStatus.or_eq_negated_iff, and_assoc]
  · intro h; simp [art71IllegalCrossingPenalty, h]
  · intro h; simp [art71IllegalCrossingPenalty, h]

/-! ## 第72条：协助他人非法出境入境（个人一般/严重与单位双罚） -/

@[legal_model] structure DualSubjectLiabilityOutcome where
  individualBand : PenaltyBand
  unitFineMinFen : Nat
  unitFineMaxFen : Nat
  unitConfiscatesGains : Bool
  punishesResponsiblePersonsPerPara1 : Bool
  deriving DecidableEq, Repr

@[legal_model] def art72AssistingIllegalCrossing : LegalModel (Bool → Bool → DualSubjectLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 72, "1"⟩,
        "协助他人非法出境入境的，处二千元以上一万元以下罚款；情节严重的，处十日以上十五日以下拘留，并处五千元以上二万元以下罚款，有违法所得的，没收违法所得。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 72, "2"⟩,
         "单位有前款行为的，处一万元以上五万元以下罚款，有违法所得的，没收违法所得，并对其直接负责的主管人员和其他直接责任人员依照前款规定予以处罚。"⟩,
        .relatedProvision, "第72条第2款确立单位1万至5万元罚款、没收违法所得及责任人员双罚制。"⟩
     ]
     conclusion := "协助他人非法出入境：个人一般处2,000至10,000元罚款（无明文没收违法所得）；情节严重处10至15日拘留并处（强制）5,000至20,000元罚款且没收违法所得；单位一律处10,000至50,000元罚款、没收违法所得并对责任人员依第1款双罚。"
     scopeNote := "注意第1款一般档字面未写“有违法所得的，没收违法所得”，仅在情节严重档与第2款单位档明文规定没收违法所得（实务中可结合《行政处罚法》第28条第2款衔接）。"
     externalFacts := ["是否协助他人非法出入境、是否情节严重、是否单位实施。"] },
   fun isUnit serious =>
     let indiv := if serious then
         { mandatoryFineMinFen := 500_000, statedFineMinFen := 500_000, fineMaxFen := 2_000_000,
           detentionMinDays := 10, detentionMaxDays := 15,
           includesWarning := false, confiscateIllegalGains := true }
       else
         { mandatoryFineMinFen := 200_000, statedFineMinFen := 200_000, fineMaxFen := 1_000_000,
           detentionMinDays := 0, detentionMaxDays := 0,
           includesWarning := false, confiscateIllegalGains := false }
     { individualBand := indiv
       unitFineMinFen := if isUnit then 1_000_000 else 0
       unitFineMaxFen := if isUnit then 5_000_000 else 0
       unitConfiscatesGains := isUnit
       punishesResponsiblePersonsPerPara1 := isUnit }⟩

/-- 第72条严重档为强制“并处”（罚款下限单调上升），且一般个人档字面未单列没收违法所得而严重档与单位档单列。 -/
theorem art72_monotonic_mandatory_fine_and_confiscation_split :
    let g := (art72AssistingIllegalCrossing.expected false false).individualBand
    let s := (art72AssistingIllegalCrossing.expected false true).individualBand
    let u := art72AssistingIllegalCrossing.expected true false
    g.mandatoryFineMinFen < s.mandatoryFineMinFen ∧
    g.fineMaxFen < s.fineMaxFen ∧
    g.confiscateIllegalGains = false ∧
    s.confiscateIllegalGains = true ∧
    u.unitFineMinFen = 1_000_000 ∧ u.unitFineMaxFen = 5_000_000 ∧
    u.unitConfiscatesGains = true ∧ u.punishesResponsiblePersonsPerPara1 = true := by
  decide

/-! ## 第73条：弄虚作假骗取签证、停留居留证件等出境入境证件（与《护照法》第17条对照锚点） -/

@[legal_model] def art73FraudulentExitEntryDoc : LegalModel (Bool → Bool → DualSubjectLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 73, "1"⟩,
        "弄虚作假骗取签证、停留居留证件等出境入境证件的，处二千元以上五千元以下罚款；情节严重的，处十日以上十五日以下拘留，并处五千元以上二万元以下罚款。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 73, "2"⟩,
         "单位有前款行为的，处一万元以上五万元以下罚款，并对其直接负责的主管人员和其他直接责任人员依照前款规定予以处罚。"⟩,
        .relatedProvision, "第73条第2款规定单位骗取证件的1万至5万元罚款及责任人员双罚。"⟩
     ]
     conclusion := "骗取签证、停留居留证件等出境入境证件：个人一般处2,000至5,000元罚款；情节严重处10至15日拘留并处5,000至20,000元罚款；单位处10,000至50,000元罚款并对责任人员依第1款双罚。"
     scopeNote := "当涉案证件为中华人民共和国护照且情节严重时，与《护照法》第17条（仅2,000至5,000元罚款、无拘留与单位罚则）存在跨法竞合，具体多解释分歧在 `PassportAdministration` 专题显性证明。"
     externalFacts := ["弄虚作假骗取出境入境证件事实、是否情节严重、是否单位实施。"] },
   fun isUnit serious =>
     let indiv := if serious then
         { mandatoryFineMinFen := 500_000, statedFineMinFen := 500_000, fineMaxFen := 2_000_000,
           detentionMinDays := 10, detentionMaxDays := 15,
           includesWarning := false, confiscateIllegalGains := false }
       else
         { mandatoryFineMinFen := 200_000, statedFineMinFen := 200_000, fineMaxFen := 500_000,
           detentionMinDays := 0, detentionMaxDays := 0,
           includesWarning := false, confiscateIllegalGains := false }
     { individualBand := indiv
       unitFineMinFen := if isUnit then 1_000_000 else 0
       unitFineMaxFen := if isUnit then 5_000_000 else 0
       unitConfiscatesGains := false
       punishesResponsiblePersonsPerPara1 := isUnit }⟩

theorem art73_tiers_and_unit_dual_penalty :
    let g := (art73FraudulentExitEntryDoc.expected false false).individualBand
    let s := (art73FraudulentExitEntryDoc.expected false true).individualBand
    let u := art73FraudulentExitEntryDoc.expected true true
    g.mandatoryFineMinFen = 200_000 ∧ g.fineMaxFen = 500_000 ∧ g.detentionMaxDays = 0 ∧
    s.mandatoryFineMinFen = 500_000 ∧ s.fineMaxFen = 2_000_000 ∧
    s.detentionMinDays = 10 ∧ s.detentionMaxDays = 15 ∧
    u.unitFineMinFen = 1_000_000 ∧ u.unitFineMaxFen = 5_000_000 ∧
    u.punishesResponsiblePersonsPerPara1 = true := by
  decide

/-! ## 第74条：违法为外国人出具邀请函件或其他申请材料 -/

@[legal_model] structure Art74InvitationLiabilityOutcome where
  fineMinFen : Nat
  fineMaxFen : Nat
  confiscateIllegalGains : Bool
  mustBearForeignerExitCosts : Bool
  punishesResponsiblePersons : Bool
  deriving DecidableEq, Repr

@[legal_model] def art74UnlawfulInvitationPenalty :
    LegalModel (Bool → Art74InvitationLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 74, "1"⟩,
        "违反本法规定，为外国人出具邀请函件或者其他申请材料的，处五千元以上一万元以下罚款，有违法所得的，没收违法所得，并责令其承担所邀请外国人的出境费用。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 74, "2"⟩,
         "单位有前款行为的，处一万元以上五万元以下罚款，有违法所得的，没收违法所得，并责令其承担所邀请外国人的出境费用，对其直接负责的主管人员和其他直接责任人员依照前款规定予以处罚。"⟩,
        .relatedProvision, "第74条第2款规定单位违法出具邀请函件的1万至5万元罚款、没收违法所得、承担出境费用及责任人员双罚。"⟩
     ]
     conclusion := "个人违法出具邀请函件或其他申请材料处5,000至10,000元罚款，单位处10,000至50,000元罚款并双罚责任人，两类情形均须没收违法所得并责令承担所邀请外国人的出境费用。"
     scopeNote := "注意第74条个人档下限恰为5,000元，故仅恰罚5,000元整时才落入第70条公安出入境管理机构5,000元权限。"
     externalFacts := ["是否违反本法为外国人出具邀请函件或其他申请材料、是否单位实施。"] },
   fun isUnit =>
     if isUnit then
       { fineMinFen := 1_000_000, fineMaxFen := 5_000_000,
         confiscateIllegalGains := true, mustBearForeignerExitCosts := true,
         punishesResponsiblePersons := true }
     else
       { fineMinFen := 500_000, fineMaxFen := 1_000_000,
         confiscateIllegalGains := true, mustBearForeignerExitCosts := true,
         punishesResponsiblePersons := false }⟩

theorem art74_individual_vs_unit_and_art70_touchpoint :
    let ind := art74UnlawfulInvitationPenalty.expected false
    let unit := art74UnlawfulInvitationPenalty.expected true
    ind.fineMinFen = 500_000 ∧ ind.fineMaxFen = 1_000_000 ∧
    unit.fineMinFen = 1_000_000 ∧ unit.fineMaxFen = 5_000_000 ∧
    ind.mustBearForeignerExitCosts = true ∧ unit.mustBearForeignerExitCosts = true ∧
    art70PenaltyCompetence.expected ⟨.negated, .negated, .negated, .established, false, false, ind.fineMinFen⟩ = .established ∧
    art70PenaltyCompetence.expected ⟨.negated, .negated, .negated, .established, false, false, ind.fineMinFen + 1⟩ = .negated := by
  decide

/-! ## 第75条：中国公民出境后非法前往他国/地区被遣返（精确公历6个月至3年拒发期限） -/

/-- 第75条遣返收缴与6个月至3年不予签发出境入境证件输入。 -/
@[legal_model] structure Art75RepatriationInput where
  isChineseCitizen : FactStatus
  /-- 出境后非法前往其他国家或者地区被遣返。 -/
  repatriatedAfterIllegalTravelAbroad : FactStatus
  /-- 合法出境但在境外非法居留或非法就业被遣返（对照第12条第4项与《护照法》第14条）。 -/
  repatriatedForIllegalStayOrWorkOnly : FactStatus
  repatriationDate : Option Ymd
  /-- 个案确定的不予签发末日（须落在6个月至36个月公历区间内）；未核定用 none。 -/
  individualBanEnd : Option Ymd
  assessmentDate : Ymd

@[legal_model] structure Art75RepatriationOutcome where
  borderMustConfiscateDoc : FactStatus
  issuingBanActive : FactStatus

/-- 采用 `CnLaw.Kernel.TimePeriod.Ymd.addMonthsInclusive?` 精确计算6个自然月至36个自然月区间。 -/
@[legal_model] def art75RepatriationBanWindow (today : Ymd) (start stop? : Option Ymd) : FactStatus :=
  match start with
  | none => .undetermined
  | some s =>
    if !today.valid || !s.valid || today.lt s then .undetermined
    else
      match s.addMonthsInclusive? 6, s.addMonthsInclusive? 36 with
      | some lo, some hi =>
        match stop? with
        | some e =>
          if e.valid && lo.le e && e.le hi then FactStatus.ofBool (today.le e)
          else .undetermined
        | none =>
          if today.le lo then .established
          else if hi.lt today then .negated else .undetermined
      | _, _ => .undetermined

@[legal_model] def art75RepatriatedCitizenPenalty :
    LegalModel (Art75RepatriationInput → Art75RepatriationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 75, "1"⟩,
        "中国公民出境后非法前往其他国家或者地区被遣返的，出入境边防检查机关应当收缴其出境入境证件，出境入境证件签发机关自其被遣返之日起六个月至三年以内不予签发出境入境证件。"⟩
     methods := [.literal]
     conclusion := "中国公民出境后非法前往其他国家或者地区被遣返的，边检机关应当收缴其出境入境证件，签发机关自被遣返之日起6个自然月至3年（36个自然月）以内不予签发出境入境证件。"
     scopeNote := "本条字面仅写“出境后非法前往其他国家或者地区被遣返”，未并列写出“非法居留、非法就业”（对照第12条第4项与《护照法》第14条第2项均明文并列非法出境、非法居留、非法就业三项）；模型忠实按第75条字面建构，并将该文义范围收窄显性证明待法学复核。"
     assumptions := ["6个月与3年分别以内核 `addMonthsInclusive? 6` 与 `addMonthsInclusive? 36` 按公历自然月计算，起日与末日均含本数，不作天数硬编码近似。"]
     externalFacts := ["中国公民身份、被遣返原因类别、实际被遣返日、个案确定末日及核查日。"] },
   fun r =>
     let trig := r.isChineseCitizen.and r.repatriatedAfterIllegalTravelAbroad
     { borderMustConfiscateDoc := trig
       issuingBanActive := trig.and (art75RepatriationBanWindow r.assessmentDate r.repatriationDate r.individualBanEnd) }⟩

/-- 反隐藏冲突定理（第75条公历6个月至3年精确边界 & 仅非法居留/就业被遣返的文义落差）：
1. 2024-01-01 被遣返且个案末日未核定时，2024-06-30（满6个月）必在禁办期内，2024-07-01至2026-12-31未决，2027-01-01（满3年次日）已届满；
2. 合法出境后仅因境外非法居留或非法就业被遣返（未非法前往）时，字面上不触发第75条收缴与拒发，而《护照法》第14条与本法第12条第4项则明确涵摄该情形。 -/
theorem art75_calendar_boundaries_and_scope_narrowing :
    let mk (d : Ymd) (illegalTravel stayWorkOnly : FactStatus) : Art75RepatriationInput :=
      ⟨.established, illegalTravel, stayWorkOnly, some ⟨2024, 1, 1⟩, none, d⟩
    (art75RepatriatedCitizenPenalty.expected (mk ⟨2024, 6, 30⟩ .established .negated)).issuingBanActive = .established ∧
    (art75RepatriatedCitizenPenalty.expected (mk ⟨2024, 7, 1⟩ .established .negated)).issuingBanActive = .undetermined ∧
    (art75RepatriatedCitizenPenalty.expected (mk ⟨2026, 12, 31⟩ .established .negated)).issuingBanActive = .undetermined ∧
    (art75RepatriatedCitizenPenalty.expected (mk ⟨2027, 1, 1⟩ .established .negated)).issuingBanActive = .negated ∧
    (art75RepatriatedCitizenPenalty.expected (mk ⟨2024, 3, 1⟩ .negated .established)).borderMustConfiscateDoc = .negated ∧
    (art75RepatriatedCitizenPenalty.expected (mk ⟨2024, 3, 1⟩ .negated .established)).issuingBanActive = .negated := by
  decide

/-! ## 第76条：六项外国人登记查验违规与旅馆住宿登记/报送双轨罚则 -/

@[legal_model] structure Art76RegistrationOffenseInput where
  refusedCarryInspection : FactStatus
  refusedResidencePermitCheck : FactStatus
  failedBirthOrDeathFiling : FactStatus
  failedResidenceChangeFiling : FactStatus
  impersonatedDocInChina : FactStatus
  failedArt39p2Registration : FactStatus
  hotelFailedRegistration : FactStatus
  hotelFailedReportingInfo : FactStatus
  hotelReportingSerious : Bool

@[legal_model] structure Art76Outcome where
  para1Triggered : FactStatus
  para1Band : PenaltyBand
  hotelRoutedToSecurityAdminLaw : FactStatus
  hotelReportingBand : PenaltyBand

@[legal_model] def art76RegistrationPenalties :
    LegalModel (Art76RegistrationOffenseInput → Art76Outcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 76, "1"⟩,
        "有下列情形之一的，给予警告，可以并处二千元以下罚款：\n（一）外国人拒不接受公安机关查验其出境入境证件的；\n（二）外国人拒不交验居留证件的；\n（三）未按照规定办理外国人出生登记、死亡申报的；\n（四）外国人居留证件登记事项发生变更，未按照规定办理变更的；\n（五）在中国境内的外国人冒用他人出境入境证件的；\n（六）未按照本法第三十九条第二款规定办理登记的。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 76, "2"⟩,
         "旅馆未按照规定办理外国人住宿登记的，依照《中华人民共和国治安管理处罚法》的有关规定予以处罚；未按照规定向公安机关报送外国人住宿登记信息的，给予警告；情节严重的，处一千元以上五千元以下罚款。"⟩,
        .relatedProvision, "第76条第2款将旅馆未登记转致《治安管理处罚法》，并将未报送信息单列警告/1,000至5,000元罚款。"⟩
     ]
     conclusion := "第1款六项情形给予警告、可以并处2,000元以下罚款；第2款旅馆未办理住宿登记转致《治安管理处罚法》，未报送住宿登记信息一般予警告、情节严重处1,000至5,000元罚款。"
     scopeNote := "注意第1款第5项“在中国境内的外国人冒用他人出境入境证件”（最高2,000元）与第71条第2项“冒用他人出境入境证件出境入境”（1,000至5,000元、严重可拘留）按境内使用与口岸出入境区分。"
     externalFacts := ["六项个人违规事实、旅馆未登记或未报送事实及未报送是否情节严重。"] },
   fun r =>
     let p1 := ((r.refusedCarryInspection.or r.refusedResidencePermitCheck).or
       (r.failedBirthOrDeathFiling.or r.failedResidenceChangeFiling)).or
       (r.impersonatedDocInChina.or r.failedArt39p2Registration)
     let p1Band : PenaltyBand :=
       { mandatoryFineMinFen := 0, statedFineMinFen := 0, fineMaxFen := 200_000,
         detentionMinDays := 0, detentionMaxDays := 0,
         includesWarning := true, confiscateIllegalGains := false }
     let hotelBand : PenaltyBand :=
       if r.hotelReportingSerious then
         { mandatoryFineMinFen := 100_000, statedFineMinFen := 100_000, fineMaxFen := 500_000,
           detentionMinDays := 0, detentionMaxDays := 0,
           includesWarning := false, confiscateIllegalGains := false }
       else
         { mandatoryFineMinFen := 0, statedFineMinFen := 0, fineMaxFen := 0,
           detentionMinDays := 0, detentionMaxDays := 0,
           includesWarning := true, confiscateIllegalGains := false }
     { para1Triggered := p1
       para1Band := p1Band
       hotelRoutedToSecurityAdminLaw := r.hotelFailedRegistration
       hotelReportingBand := hotelBand }⟩

theorem art76RegistrationPenalties_spec (r : Art76RegistrationOffenseInput) :
    ((art76RegistrationPenalties.expected r).para1Triggered = .established ↔
      r.refusedCarryInspection = .established ∨ r.refusedResidencePermitCheck = .established ∨
      r.failedBirthOrDeathFiling = .established ∨ r.failedResidenceChangeFiling = .established ∨
      r.impersonatedDocInChina = .established ∨ r.failedArt39p2Registration = .established) ∧
    ((art76RegistrationPenalties.expected r).para1Triggered = .negated ↔
      r.refusedCarryInspection = .negated ∧ r.refusedResidencePermitCheck = .negated ∧
      r.failedBirthOrDeathFiling = .negated ∧ r.failedResidenceChangeFiling = .negated ∧
      r.impersonatedDocInChina = .negated ∧ r.failedArt39p2Registration = .negated) ∧
    (art76RegistrationPenalties.expected r).para1Band.fineMaxFen = 200_000 ∧
    (art76RegistrationPenalties.expected { r with hotelReportingSerious := true }).hotelReportingBand.mandatoryFineMinFen = 100_000 ∧
    (art76RegistrationPenalties.expected { r with hotelReportingSerious := true }).hotelReportingBand.fineMaxFen = 500_000 := by
  simp [art76RegistrationPenalties, either_iff, FactStatus.or_eq_negated_iff, or_assoc, and_assoc]

/-! ## 第77条：擅入限制区域与拒不执行限期迁离决定 -/

@[legal_model] structure Art77Outcome where
  orderImmediateLeave : Bool
  confiscateOrDestroyIllegallyObtainedMaterials : Bool
  confiscateTools : Bool
  forcibleRelocation : Bool
  band : PenaltyBand
  deriving DecidableEq, Repr

@[legal_model] def art77RestrictedAreaPenalties :
    LegalModel (Bool → Bool → Art77Outcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 77, "1"⟩,
        "外国人未经批准，擅自进入限制外国人进入的区域，责令立即离开；情节严重的，处五日以上十日以下拘留。对外国人非法获取的文字记录、音像资料、电子数据和其他物品，予以收缴或者销毁，所用工具予以收缴。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 77, "2"⟩,
         "外国人、外国机构违反本法规定，拒不执行公安机关、国家安全机关限期迁离决定的，给予警告并强制迁离；情节严重的，对有关责任人员处五日以上十五日以下拘留。"⟩,
        .relatedProvision, "第77条第2款规定拒不执行限期迁离决定的警告、强制迁离及严重情形5至15日拘留。"⟩
     ]
     conclusion := "第1款擅入限制区域责令立即离开、收缴销毁非法获取资料并收缴工具，情节严重处5至10日拘留；第2款拒不执行限期迁离决定予警告并强制迁离，情节严重对有关责任人员处5至15日拘留；两款均不设罚款。"
     scopeNote := "第一参数 `isRelocationRefusal` 区分第2款拒不迁离（true）与第1款擅入限制区（false），第二参数区分是否情节严重。"
     externalFacts := ["违法类型（擅入限制区或拒不迁离）及是否属于情节严重。"] },
   fun isRelocationRefusal serious =>
     if isRelocationRefusal then
       { orderImmediateLeave := false
         confiscateOrDestroyIllegallyObtainedMaterials := false
         confiscateTools := false
         forcibleRelocation := true
         band := { mandatoryFineMinFen := 0, statedFineMinFen := 0, fineMaxFen := 0,
                   detentionMinDays := if serious then 5 else 0,
                   detentionMaxDays := if serious then 15 else 0,
                   includesWarning := true, confiscateIllegalGains := false } }
     else
       { orderImmediateLeave := true
         confiscateOrDestroyIllegallyObtainedMaterials := true
         confiscateTools := true
         forcibleRelocation := false
         band := { mandatoryFineMinFen := 0, statedFineMinFen := 0, fineMaxFen := 0,
                   detentionMinDays := if serious then 5 else 0,
                   detentionMaxDays := if serious then 10 else 0,
                   includesWarning := false, confiscateIllegalGains := false } }⟩

theorem art77_detention_ceiling_comparison :
    (art77RestrictedAreaPenalties.expected false true).band.detentionMaxDays = 10 ∧
    (art77RestrictedAreaPenalties.expected true true).band.detentionMaxDays = 15 ∧
    (art77RestrictedAreaPenalties.expected false false).confiscateTools = true ∧
    (art77RestrictedAreaPenalties.expected true false).forcibleRelocation = true := by
  decide

/-! ## 第78条：外国人非法居留按日计罚（20日封顶饱和）与未满16周岁监护人责任 -/

@[legal_model] structure Art78IllegalStayOutcome where
  seriousFineFen : Nat
  seriousDetentionMinDays : Nat
  seriousDetentionMaxDays : Nat
  guardianPenaltyApplies : FactStatus
  guardianFineMaxFen : Nat

@[legal_model] def art78IllegalStayPenalty :
    LegalModel (Nat → Option Nat → FactStatus → Art78IllegalStayOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 78, "1"⟩,
        "外国人非法居留的，给予警告；情节严重的，处每非法居留一日五百元，总额不超过一万元的罚款或者五日以上十五日以下拘留。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 78, "2"⟩,
         "因监护人或者其他负有监护责任的人未尽到监护义务，致使未满十六周岁的外国人非法居留的，对监护人或者其他负有监护责任的人给予警告，可以并处一千元以下罚款。"⟩,
        .relatedProvision, "第78条第2款规定未满16周岁外国人因监护人失职非法居留时，对监护人予警告并可处1,000元以下罚款。"⟩
     ]
     conclusion := "外国人非法居留一般予警告；情节严重的，处每非法居留一日500元（50,000分）、总额不超过10,000元（1,000,000分）的罚款，或者5至15日拘留；未满16周岁外国人因监护人未尽义务非法居留的，对监护人予警告并可处1,000元（100,000分）以下罚款。"
     scopeNote := "按日罚款于第20日精确触达10,000元封顶，超过20日的边际罚款为0；且1日至10日落入第70条公安出入境管理机构5,000元权限内，第11日起超出。"
     assumptions := ["金额以整数分计：500元/日 = 50,000分/日，封顶10,000元 = 1,000,000分，监护人上限1,000元 = 100,000分。"]
     externalFacts := ["非法居留日数、外国人周岁数及监护人是否未尽监护义务。"] },
   fun illegalDays ageYears guardianNeglect =>
     let fine := Nat.min (50_000 * illegalDays) 1_000_000
     let minorGate := test? ageYears (fun a => decide (a < 16))
     { seriousFineFen := fine
       seriousDetentionMinDays := 5
       seriousDetentionMaxDays := 15
       guardianPenaltyApplies := minorGate.and guardianNeglect
       guardianFineMaxFen := 100_000 }⟩

/-- 精确算术定理（第78条20日封顶饱和、10日管辖分界与1日单日罚额低于监护人上限）：
1. 任意 `days ≥ 20`，罚款恒等于 1,000,000 分（10,000 元），新增非法居留日边际罚款为 0；
2. 第10日恰为 500,000 分（落入第70条5,000元权限），第11日为 550,000 分（超出第70条5,000元权限）；
3. 第1日非法居留罚款（50,000 分 = 500 元）严格低于第78条第2款监护人罚款上限（100,000 分 = 1,000 元），
   且15周岁触发监护人条款、16周岁不触发。 -/
theorem art78_saturation_competence_and_guardian_boundaries (days : Nat) (hSat : 20 ≤ days) :
    (art78IllegalStayPenalty.expected days none .negated).seriousFineFen = 1_000_000 ∧
    (art78IllegalStayPenalty.expected 10 none .negated).seriousFineFen = 500_000 ∧
    (art78IllegalStayPenalty.expected 11 none .negated).seriousFineFen = 550_000 ∧
    (art78IllegalStayPenalty.expected 1 none .negated).seriousFineFen <
      (art78IllegalStayPenalty.expected 1 (some 15) .established).guardianFineMaxFen ∧
    (art78IllegalStayPenalty.expected 1 (some 15) .established).guardianPenaltyApplies = .established ∧
    (art78IllegalStayPenalty.expected 1 (some 16) .established).guardianPenaltyApplies = .negated := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  simp [art78IllegalStayPenalty, Nat.min_def]
  omega

/-- 第78条全分量全称刻画：对任意非法居留日数、周岁选项及监护失职三态，完整锁定按日计罚封顶公式、严重档拘留上下界、监护人罚款上限及监护责任触发三态。 -/
theorem art78IllegalStayPenalty_spec (days : Nat) (ageYears : Option Nat) (guardianNeglect : FactStatus) :
    let out := art78IllegalStayPenalty.expected days ageYears guardianNeglect
    out.seriousFineFen = Nat.min (50_000 * days) 1_000_000 ∧
    out.seriousDetentionMinDays = 5 ∧
    out.seriousDetentionMaxDays = 15 ∧
    out.guardianFineMaxFen = 100_000 ∧
    out.guardianPenaltyApplies = (test? ageYears (fun a => decide (a < 16))).and guardianNeglect := by
  simp [art78IllegalStayPenalty]

/-! ## 第79条：容留藏匿、协助逃避检查及为非法居留外国人违法提供证件 -/

@[legal_model] def art79HarboringIllegalForeigner :
    LegalModel (Bool → Bool → DualSubjectLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 79, "1"⟩,
        "容留、藏匿非法入境、非法居留的外国人，协助非法入境、非法居留的外国人逃避检查，或者为非法居留的外国人违法提供出境入境证件的，处二千元以上一万元以下罚款；情节严重的，处五日以上十五日以下拘留，并处五千元以上二万元以下罚款，有违法所得的，没收违法所得。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 79, "2"⟩,
         "单位有前款行为的，处一万元以上五万元以下罚款，有违法所得的，没收违法所得，并对其直接负责的主管人员和其他直接责任人员依照前款规定予以处罚。"⟩,
        .relatedProvision, "第79条第2款规定单位容留藏匿等行为的1万至5万元罚款、没收违法所得及责任人员双罚。"⟩
     ]
     conclusion := "个人一般处2,000至10,000元罚款；情节严重处5至15日拘留并处5,000至20,000元罚款且没收违法所得；单位处10,000至50,000元罚款、没收违法所得并对责任人员双罚。"
     scopeNote := "对比第72条（严重档10–15日拘留），本条严重档拘留起点为5日（5–15日），罚款区间相同。"
     externalFacts := ["容留藏匿/协助逃避检查/违法提供证件事实、是否情节严重、是否单位实施。"] },
   fun isUnit serious =>
     let indiv := if serious then
         { mandatoryFineMinFen := 500_000, statedFineMinFen := 500_000, fineMaxFen := 2_000_000,
           detentionMinDays := 5, detentionMaxDays := 15,
           includesWarning := false, confiscateIllegalGains := true }
       else
         { mandatoryFineMinFen := 200_000, statedFineMinFen := 200_000, fineMaxFen := 1_000_000,
           detentionMinDays := 0, detentionMaxDays := 0,
           includesWarning := false, confiscateIllegalGains := false }
     { individualBand := indiv
       unitFineMinFen := if isUnit then 1_000_000 else 0
       unitFineMaxFen := if isUnit then 5_000_000 else 0
       unitConfiscatesGains := isUnit
       punishesResponsiblePersonsPerPara1 := isUnit }⟩

theorem art79_tiers_and_comparison_with_art72 :
    let s79 := (art79HarboringIllegalForeigner.expected false true).individualBand
    let s72 := (art72AssistingIllegalCrossing.expected false true).individualBand
    s79.detentionMinDays = 5 ∧ s79.detentionMaxDays = 15 ∧
    s79.detentionMinDays < s72.detentionMinDays ∧
    s79.mandatoryFineMinFen = s72.mandatoryFineMinFen ∧
    s79.fineMaxFen = s72.fineMaxFen := by
  decide

/-! ## 第80条：外国人非法就业、介绍非法就业与非法聘用（精确饱和阈值与单人反差） -/

@[legal_model] structure Art80IllegalWorkOutcome where
  workerBand : PenaltyBand
  introducerIndividualFineFen : Nat
  introducerUnitFineFen : Nat
  employerFineFen : Nat
  /-- 第80条第2款、第3款“有违法所得的，没收违法所得”：按是否查明违法所得三态输出，不推定已有所得。 -/
  introducerAndEmployerConfiscateGains : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art80IllegalEmploymentPenalties :
    LegalModel (Bool → Nat → FactStatus → Art80IllegalWorkOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 80, "1"⟩,
        "外国人非法就业的，处五千元以上二万元以下罚款；情节严重的，处五日以上十五日以下拘留，并处五千元以上二万元以下罚款。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 80, "2"⟩,
         "介绍外国人非法就业的，对个人处每非法介绍一人五千元，总额不超过五万元的罚款；对单位处每非法介绍一人五千元，总额不超过十万元的罚款；有违法所得的，没收违法所得。"⟩,
        .relatedProvision, "第80条第2款规定介绍非法就业个人/单位按人计罚与5万/10万元封顶。"⟩,
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 80, "3"⟩,
         "非法聘用外国人的，处每非法聘用一人一万元，总额不超过十万元的罚款；有违法所得的，没收违法所得。"⟩,
        .relatedProvision, "第80条第3款规定非法聘用每人1万元、总额封顶10万元及没收违法所得。"⟩
     ]
     conclusion := "外国人非法就业一般与情节严重档罚款区间均为5,000至20,000元（严重档新增5至15日拘留）；介绍非法就业每人5,000元（个人10人封顶5万元、单位20人封顶10万元）；非法聘用每人10,000元（10人封顶10万元）；介绍与聘用有违法所得的，没收违法所得（无所得或不明确时不推定已有所得）。"
     scopeNote := "精确刻画个人/单位介绍在1–10人区间数额完全相等、第11人起分化，及单人聘用定额（1万元）低于非法就业者个人上限（2万元）的结构特征；没收违法所得严格以违法所得三态为前提。"
     assumptions := ["金额以整数分计：5,000元 = 500,000分，10,000元 = 1,000,000分，50,000元 = 5,000,000分，100,000元 = 10,000,000分。"]
     externalFacts := ["外国人非法就业是否情节严重、非法介绍/聘用人数及是否存在违法所得。"] },
   fun workerSerious persons hasIllegalGains =>
     { workerBand :=
         { mandatoryFineMinFen := 500_000, statedFineMinFen := 500_000, fineMaxFen := 2_000_000,
           detentionMinDays := if workerSerious then 5 else 0,
           detentionMaxDays := if workerSerious then 15 else 0,
           includesWarning := false, confiscateIllegalGains := false }
       introducerIndividualFineFen := Nat.min (500_000 * persons) 5_000_000
       introducerUnitFineFen := Nat.min (500_000 * persons) 10_000_000
       employerFineFen := Nat.min (1_000_000 * persons) 10_000_000
       introducerAndEmployerConfiscateGains := hasIllegalGains }⟩

/-- 第80条全分量全称刻画与饱和阈值/单人反差定理：
对任意严重情节标志 `workerSerious`、任意人数 `n : Nat` 与任意违法所得三态 `hasIllegalGains`，同时锁定：
1. 三项按人乘算取封顶的完整等式：介绍个人 `min(500,000 * n, 5,000,000)`、介绍单位 `min(500,000 * n, 10,000,000)`、
   非法聘用 `min(1,000,000 * n, 10,000,000)`（排除 11 人起个人上限下移至 4.5 万元或聘用 2 人少计为 1 万元等错接）；
2. 非法就业者一般档（罚款 5,000–20,000 元、拘留 0 日）与严重档（罚款 5,000–20,000 元不变、拘留 5–15 日）的完整罚幅（排除拘留恒 0）；
3. 没收违法所得严格依 `hasIllegalGains` 三态决定（无所得为 `.negated`、未明为 `.undetermined`，绝不推定已有所得），就业者本人无没收配置；
4. 原饱和与比较结论：`n ≤ 10` 时介绍个人与单位等额、`11 ≤ n` 时单位严格大于个人，三项分别满 10/20/10 人后封顶，
   且单人聘用（1 万元）严格低于非法就业者个人上限（2 万元）。 -/
theorem art80_saturation_and_single_person_contrast
    (workerSerious : Bool) (n : Nat) (hasIllegalGains : FactStatus) :
    let out := art80IllegalEmploymentPenalties.expected workerSerious n hasIllegalGains
    out.introducerIndividualFineFen = Nat.min (500_000 * n) 5_000_000 ∧
    out.introducerUnitFineFen = Nat.min (500_000 * n) 10_000_000 ∧
    out.employerFineFen = Nat.min (1_000_000 * n) 10_000_000 ∧
    out.workerBand.mandatoryFineMinFen = 500_000 ∧
    out.workerBand.statedFineMinFen = 500_000 ∧
    out.workerBand.fineMaxFen = 2_000_000 ∧
    out.workerBand.includesWarning = false ∧
    out.workerBand.confiscateIllegalGains = false ∧
    (workerSerious = false → out.workerBand.detentionMinDays = 0 ∧ out.workerBand.detentionMaxDays = 0) ∧
    (workerSerious = true → out.workerBand.detentionMinDays = 5 ∧ out.workerBand.detentionMaxDays = 15) ∧
    out.introducerAndEmployerConfiscateGains = hasIllegalGains ∧
    (n ≤ 10 → out.introducerIndividualFineFen = out.introducerUnitFineFen) ∧
    (11 ≤ n → out.introducerIndividualFineFen < out.introducerUnitFineFen) ∧
    (10 ≤ n → out.introducerIndividualFineFen = 5_000_000) ∧
    (20 ≤ n → out.introducerUnitFineFen = 10_000_000) ∧
    (10 ≤ n → out.employerFineFen = 10_000_000) ∧
    (art80IllegalEmploymentPenalties.expected workerSerious 1 hasIllegalGains).employerFineFen <
      (art80IllegalEmploymentPenalties.expected workerSerious 1 hasIllegalGains).workerBand.fineMaxFen := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [art80IllegalEmploymentPenalties, h]
  · intro h; simp [art80IllegalEmploymentPenalties, h]
  · intro h; simp only [art80IllegalEmploymentPenalties, Nat.min_def]; split <;> split <;> omega
  · intro h; simp only [art80IllegalEmploymentPenalties, Nat.min_def]; split <;> split <;> omega
  · intro h; simp only [art80IllegalEmploymentPenalties, Nat.min_def]; split <;> omega
  · intro h; simp only [art80IllegalEmploymentPenalties, Nat.min_def]; split <;> omega
  · intro h; simp only [art80IllegalEmploymentPenalties, Nat.min_def]; split <;> omega
  · simp [art80IllegalEmploymentPenalties]

/-- 第80条关键边界跃迁与反模型排错校验：
显性复验 10→11 人、19→20 人、聘用 2 人（区分有/无/未明违法所得）及仅翻转严重位（一般档→严重档），
排除 11 人起个人上限错降 4.5 万元、拘留恒 0、聘用 2 人错计 1 万元与无所得时误推没收四种偏差。 -/
theorem art80_boundary_transitions_and_severe_toggle :
    (art80IllegalEmploymentPenalties.expected false 10 .negated).introducerIndividualFineFen = 5_000_000 ∧
    (art80IllegalEmploymentPenalties.expected false 11 .negated).introducerIndividualFineFen = 5_000_000 ∧
    (art80IllegalEmploymentPenalties.expected false 10 .negated).introducerUnitFineFen = 5_000_000 ∧
    (art80IllegalEmploymentPenalties.expected false 11 .negated).introducerUnitFineFen = 5_500_000 ∧
    (art80IllegalEmploymentPenalties.expected false 10 .negated).introducerAndEmployerConfiscateGains = .negated ∧
    (art80IllegalEmploymentPenalties.expected false 19 .negated).introducerUnitFineFen = 9_500_000 ∧
    (art80IllegalEmploymentPenalties.expected false 20 .negated).introducerUnitFineFen = 10_000_000 ∧
    (art80IllegalEmploymentPenalties.expected false 2 .established).employerFineFen = 2_000_000 ∧
    (art80IllegalEmploymentPenalties.expected false 2 .established).introducerAndEmployerConfiscateGains = .established ∧
    (art80IllegalEmploymentPenalties.expected false 2 .undetermined).introducerAndEmployerConfiscateGains = .undetermined ∧
    (art80IllegalEmploymentPenalties.expected false 1 .negated).workerBand.detentionMinDays = 0 ∧
    (art80IllegalEmploymentPenalties.expected false 1 .negated).workerBand.detentionMaxDays = 0 ∧
    (art80IllegalEmploymentPenalties.expected true 1 .negated).workerBand.mandatoryFineMinFen = 500_000 ∧
    (art80IllegalEmploymentPenalties.expected true 1 .negated).workerBand.fineMaxFen = 2_000_000 ∧
    (art80IllegalEmploymentPenalties.expected true 1 .negated).workerBand.detentionMinDays = 5 ∧
    (art80IllegalEmploymentPenalties.expected true 1 .negated).workerBand.detentionMaxDays = 15 := by
  decide

/-! ## 第81条：限期出境、公安部驱逐出境（最终决定）与精确公历10年不准入境 -/

@[legal_model] structure Art81ExpulsionInput where
  mismatchedActivityOrUnsuitable : FactStatus
  seriousViolationNotCrime : FactStatus
  decidedByMps : FactStatus
  expulsionDate : Option Ymd
  assessmentDate : Ymd

@[legal_model] structure Art81ExpulsionOutcome where
  mayOrderTimeLimitedDeparture : FactStatus
  expulsionLawfulAndFinal : FactStatus
  tenYearEntryBanActive : FactStatus

/-- 采用 `CnLaw.Kernel.TimePeriod.Ymd.addYearsInclusive? 10` 精确计算驱逐出境起10年公历期间。 -/
@[legal_model] def art81TenYearBan (today : Ymd) (expelledOn : Option Ymd) : FactStatus :=
  match expelledOn with
  | none => .undetermined
  | some s =>
    if !today.valid || !s.valid || today.lt s then .undetermined
    else
      match s.addYearsInclusive? 10 with
      | some last => FactStatus.ofBool (today.le last)
      | none => .undetermined

@[legal_model] def art81DepartureAndExpulsion :
    LegalModel (Art81ExpulsionInput → Art81ExpulsionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 81, "3"⟩,
        "被驱逐出境的外国人，自被驱逐出境之日起十年内不准入境。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 81, "1"⟩,
         "外国人从事与停留居留事由不相符的活动，或者有其他违反中国法律、法规规定，不适宜在中国境内继续停留居留情形的，可以处限期出境。"⟩,
        .relatedProvision, "第81条第1款规定限期出境的适用条件。"⟩,
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 81, "2"⟩,
         "外国人违反本法规定，情节严重，尚不构成犯罪的，公安部可以处驱逐出境。公安部的处罚决定为最终决定。"⟩,
        .relatedProvision, "第81条第2款规定驱逐出境专属公安部决定且为最终决定。"⟩
     ]
     conclusion := "事由不符或其他违法不适宜继续停留居留的，可处限期出境；违反本法情节严重尚不构成犯罪的，专属公安部决定驱逐出境且该决定为最终决定；被驱逐出境者自驱逐之日起10个公历年内不准入境。"
     scopeNote := "第81条第2款驱逐出境专属公安部（第70条“除本章另有规定外”之核心例外）；10年禁入境较第62条第3款遣送出境1–5年禁入境严格更长。"
     assumptions := ["10年期限使用内核 `Ymd.addYearsInclusive? 10` 按公历年含起日与末日精确计算，不作3650日硬编码近似。"]
     externalFacts := ["事由不符/不适宜停留事实、情节严重且尚不构成犯罪、公安部决定、驱逐出境日及核查日。"] },
   fun r =>
     let expOk := FactStatus.all [r.seriousViolationNotCrime, r.decidedByMps]
     { mayOrderTimeLimitedDeparture := r.mismatchedActivityOrUnsuitable
       expulsionLawfulAndFinal := expOk
       tenYearEntryBanActive := expOk.and (art81TenYearBan r.assessmentDate r.expulsionDate) }⟩

/-- 精确10年公历末日校验（同时覆盖常规首日 `2024-01-01` → `2033-12-31`/`2034-01-01` 与闰日 `2024-02-29` → `2034-02-28`/`2034-03-01` 边界），且非公安部作出决定时不构成合法驱逐出境。 -/
theorem art81_ten_year_calendar_and_mps_exclusivity :
    let mk (start d : Ymd) (mps : FactStatus) : Art81ExpulsionInput :=
      ⟨.negated, .established, mps, some start, d⟩
    (art81DepartureAndExpulsion.expected (mk ⟨2024, 1, 1⟩ ⟨2033, 12, 31⟩ .established)).tenYearEntryBanActive = .established ∧
    (art81DepartureAndExpulsion.expected (mk ⟨2024, 1, 1⟩ ⟨2034, 1, 1⟩ .established)).tenYearEntryBanActive = .negated ∧
    (art81DepartureAndExpulsion.expected (mk ⟨2024, 2, 29⟩ ⟨2034, 2, 28⟩ .established)).tenYearEntryBanActive = .established ∧
    (art81DepartureAndExpulsion.expected (mk ⟨2024, 2, 29⟩ ⟨2034, 3, 1⟩ .established)).tenYearEntryBanActive = .negated ∧
    (art81DepartureAndExpulsion.expected (mk ⟨2024, 1, 1⟩ ⟨2025, 1, 1⟩ .negated)).expulsionLawfulAndFinal = .negated := by
  decide

/-! ## 第82条：口岸秩序、外国船员未办临时入境登陆与未办登轮证上下外国船舶 -/

@[legal_model] structure Art82PortOffenseInput where
  disruptedPortRestrictedZoneOrder : FactStatus
  foreignCrewOrFamilyLandedWithoutTempEntry : FactStatus
  boardedForeignVesselWithoutPermit : FactStatus
  seriousCircumstances : Bool

@[legal_model] structure Art82Outcome where
  liabilityTriggered : FactStatus
  band : PenaltyBand

@[legal_model] def art82PortOffensePenalties :
    LegalModel (Art82PortOffenseInput → Art82Outcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 82, "1"⟩,
        "有下列情形之一的，给予警告，可以并处二千元以下罚款：\n（一）扰乱口岸限定区域管理秩序的；\n（二）外国船员及其随行家属未办理临时入境手续登陆的；\n（三）未办理登轮证件上下外国船舶的。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 82, "2"⟩,
         "违反前款第一项规定，情节严重的，可以并处五日以上十日以下拘留。"⟩,
        .relatedProvision, "第82条第2款仅对第1项扰乱口岸限定区域秩序情节严重增设5至10日可并处拘留。"⟩
     ]
     conclusion := "三类口岸/船舶违规予警告并可处2,000元以下罚款；仅第1项扰乱口岸限定区域秩序情节严重时可并处5至10日拘留，第2、3项情节严重亦无拘留授权。"
     scopeNote := "精确区分第1项与第2、3项在严重情形下是否触发拘留。"
     externalFacts := ["三项口岸违规事实及是否情节严重。"] },
   fun r =>
     let trig := r.disruptedPortRestrictedZoneOrder.or
       (r.foreignCrewOrFamilyLandedWithoutTempEntry.or r.boardedForeignVesselWithoutPermit)
     let detentionAllowed := r.disruptedPortRestrictedZoneOrder == .established && r.seriousCircumstances
     { liabilityTriggered := trig
       band := { mandatoryFineMinFen := 0, statedFineMinFen := 0, fineMaxFen := 200_000,
                 detentionMinDays := if detentionAllowed then 5 else 0,
                 detentionMaxDays := if detentionAllowed then 10 else 0,
                 includesWarning := true, confiscateIllegalGains := false } }⟩

/-- 第82条第2款仅限于第1项：仅第2项或第3项成立时，即便情节严重亦不可并处拘留。 -/
theorem art82_detention_restricted_to_item1 :
    (art82PortOffensePenalties.expected ⟨.established, .negated, .negated, true⟩).band.detentionMaxDays = 10 ∧
    (art82PortOffensePenalties.expected ⟨.negated, .established, .negated, true⟩).band.detentionMaxDays = 0 ∧
    (art82PortOffensePenalties.expected ⟨.negated, .negated, .established, true⟩).band.detentionMaxDays = 0 := by
  decide

/-! ## 第83条：交通运输工具违规罚款与载运不准出境入境人员（无封顶按人计罚 + 合理预防免减） -/

@[legal_model] structure Art83TransportPenaltyInput where
  unauthorizedCrossingOrPortChange : FactStatus
  untruthfulDeclOrRefusedAssistance : FactStatus
  unlawfulEmbarkDisembarkOrLoadUnload : FactStatus
  /-- 载运不准出境入境人员人数。 -/
  barredPersonsCarried : Nat
  provedReasonablePrecautions : FactStatus

@[legal_model] structure Art83TransportPenaltyOutcome where
  para1Triggered : FactStatus
  para1FineMinFen : Nat
  para1FineMaxFen : Nat
  para2UnmitigatedFineMinFen : Nat
  para2UnmitigatedFineMaxFen : Nat
  eligibleForMitigationOrExemption : FactStatus

@[legal_model] def art83TransportPenalties :
    LegalModel (Art83TransportPenaltyInput → Art83TransportPenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 83, "1"⟩,
        "交通运输工具有下列情形之一的，对其负责人处五千元以上五万元以下罚款：\n（一）未经查验准许擅自出境入境或者未经批准擅自改变出境入境口岸的；\n（二）未按照规定如实申报员工、旅客、货物或者物品等信息，或者拒绝协助出境入境边防检查的；\n（三）违反出境入境边防检查规定上下人员、装卸货物或者物品的。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 83, "2"⟩,
         "出境入境交通运输工具载运不准出境入境人员出境入境的，处每载运一人五千元以上一万元以下罚款。交通运输工具负责人证明其已经采取合理预防措施的，可以减轻或者免予处罚。"⟩,
        .relatedProvision, "第83条第2款规定按人处5,000至10,000元罚款（无总额封顶）及合理预防措施减轻/免罚抗辩。"⟩
     ]
     conclusion := "第1款三类交通工具违规对负责人处5,000至50,000元罚款；第2款载运不准出境入境人员按每人5,000至10,000元线性累计计罚（区别于第78、80条，本款不设总额上限），负责人证明已采取合理预防措施的，可以减轻或免予处罚。"
     scopeNote := "第2款无总额封顶系针对大型承运人批量载运风险的线性比例威慑设计，属立法结构特征而非必然瑕疵。"
     externalFacts := ["三项违规事实、载运不准出境入境人数及是否证明采取合理预防措施。"] },
   fun r =>
     let p1 := r.unauthorizedCrossingOrPortChange.or
       (r.untruthfulDeclOrRefusedAssistance.or r.unlawfulEmbarkDisembarkOrLoadUnload)
     { para1Triggered := p1
       para1FineMinFen := 500_000
       para1FineMaxFen := 5_000_000
       para2UnmitigatedFineMinFen := 500_000 * r.barredPersonsCarried
       para2UnmitigatedFineMaxFen := 1_000_000 * r.barredPersonsCarried
       eligibleForMitigationOrExemption := r.provedReasonablePrecautions }⟩

/-- 第83条第2款按人线性无封顶增长（区别于第80条10万元封顶）：超过20人时最低罚款亦突破10万元。 -/
theorem art83_para2_unbounded_linear_growth (n : Nat) (h : 21 ≤ n) :
    let out := art83TransportPenalties.expected ⟨.negated, .negated, .negated, n, .negated⟩
    out.para2UnmitigatedFineMinFen > 10_000_000 ∧
    out.para2UnmitigatedFineMaxFen = 2 * out.para2UnmitigatedFineMinFen := by
  simp [art83TransportPenalties]
  omega

/-- 第83条全分量全称刻画：对任意违规输入与载运人数，完整锁定第1款触发与罚幅、第2款按人线性上下界及合理预防免减标志。 -/
theorem art83TransportPenalties_spec (r : Art83TransportPenaltyInput) :
    let out := art83TransportPenalties.expected r
    (out.para1Triggered = .established ↔
      r.unauthorizedCrossingOrPortChange = .established ∨
      r.untruthfulDeclOrRefusedAssistance = .established ∨
      r.unlawfulEmbarkDisembarkOrLoadUnload = .established) ∧
    out.para1FineMinFen = 500_000 ∧
    out.para1FineMaxFen = 5_000_000 ∧
    out.para2UnmitigatedFineMinFen = 500_000 * r.barredPersonsCarried ∧
    out.para2UnmitigatedFineMaxFen = 1_000_000 * r.barredPersonsCarried ∧
    out.eligibleForMitigationOrExemption = r.provedReasonablePrecautions := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  simp [art83TransportPenalties, either_iff]

/-! ## 第84条：船舶搭靠、路线航线与驶入非开放口岸罚则 -/

@[legal_model] structure Art84VesselRouteOffenseInput where
  unauthorizedVesselBerthing : FactStatus
  deviatedFromPrescribedRoute : FactStatus
  unlawfullyEnteredNonOpenPortArea : FactStatus

@[legal_model] structure Art84Outcome where
  liabilityTriggered : FactStatus
  fineMinFen : Nat
  fineMaxFen : Nat

@[legal_model] def art84VesselRoutePenalties :
    LegalModel (Art84VesselRouteOffenseInput → Art84Outcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 84, "1"⟩,
        "交通运输工具有下列情形之一的，对其负责人处二千元以上二万元以下罚款：\n（一）中国或者外国船舶未经批准擅自搭靠外国船舶的；\n（二）外国船舶、航空器在中国境内未按照规定的路线、航线行驶的；\n（三）出境入境的船舶、航空器违反规定驶入对外开放口岸以外地区的。"⟩
     methods := [.literal]
     conclusion := "三类船舶/航空器航行搭靠违规行为之一成立，对交通运输工具负责人处2,000至20,000元罚款。"
     scopeNote := "因不可预见紧急情况或不可抗力驶入非开放口岸并履行第55条第2款报告监护义务者不构成第3项“违反规定”。"
     externalFacts := ["擅自搭靠、偏离规定路线航线或违规驶入非开放口岸事实。"] },
   fun r =>
     { liabilityTriggered := r.unauthorizedVesselBerthing.or
         (r.deviatedFromPrescribedRoute.or r.unlawfullyEnteredNonOpenPortArea)
       fineMinFen := 200_000
       fineMaxFen := 2_000_000 }⟩

theorem art84VesselRoutePenalties_iff (r : Art84VesselRouteOffenseInput) :
    ((art84VesselRoutePenalties.expected r).liabilityTriggered = .established ↔
      r.unauthorizedVesselBerthing = .established ∨
      r.deviatedFromPrescribedRoute = .established ∨
      r.unlawfullyEnteredNonOpenPortArea = .established) ∧
    ((art84VesselRoutePenalties.expected r).liabilityTriggered = .negated ↔
      r.unauthorizedVesselBerthing = .negated ∧
      r.deviatedFromPrescribedRoute = .negated ∧
      r.unlawfullyEnteredNonOpenPortArea = .negated) ∧
    (art84VesselRoutePenalties.expected r).fineMinFen = 200_000 ∧
    (art84VesselRoutePenalties.expected r).fineMaxFen = 2_000_000 := by
  simp [art84VesselRoutePenalties, either_iff, FactStatus.or_eq_negated_iff]

/-! ## 第85条：履行出境入境管理职责工作人员六项违法违纪处分 -/

@[legal_model] structure Art85OfficialMisconductInput where
  isExitEntryStaff : FactStatus
  unlawfulDocumentIssuance : FactStatus
  unlawfulClearanceOfPersonOrTransport : FactStatus
  leakedPersonalInfoHarmingRights : FactStatus
  failedTreasuryRemittance : FactStatus
  embezzledDivertedFinesOrFees : FactStatus
  otherAbuseNeglectOrFavoritism : FactStatus

@[legal_model] def art85OfficialMisconduct :
    LegalModel (Art85OfficialMisconductInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 85, "1"⟩,
        "履行出境入境管理职责的工作人员，有下列行为之一的，依法给予处分：\n（一）违反法律、行政法规，为不符合规定条件的外国人签发签证、外国人停留居留证件等出境入境证件的；\n（二）违反法律、行政法规，审核验放不符合规定条件的人员或者交通运输工具出境入境的；\n（三）泄露在出境入境管理工作中知悉的个人信息，侵害当事人合法权益的；\n（四）不按照规定将依法收取的费用、收缴的罚款及没收的违法所得、非法财物上缴国库的；\n（五）私分、侵占、挪用罚没、扣押的款物或者收取的费用的；\n（六）滥用职权、玩忽职守、徇私舞弊，不依法履行法定职责的其他行为。"⟩
     methods := [.literal]
     conclusion := "履职工作人员实施六项违法违纪行为之一的，依法给予处分；构成犯罪的另依第88条追究刑事责任。"
     scopeNote := "第3项泄露个人信息需同时伴随“侵害当事人合法权益”要件，与《护照法》第20条第5项保持一致。"
     externalFacts := ["履职工作人员身份及六项违纪行为事实。"] },
   fun r =>
     whenConfirmed r.isExitEntryStaff
       (((r.unlawfulDocumentIssuance.or r.unlawfulClearanceOfPersonOrTransport).or
         (r.leakedPersonalInfoHarmingRights.or r.failedTreasuryRemittance)).or
        (r.embezzledDivertedFinesOrFees.or r.otherAbuseNeglectOrFavoritism))⟩

theorem art85OfficialMisconduct_iff (r : Art85OfficialMisconductInput) :
    (art85OfficialMisconduct.expected r = .established ↔
      r.isExitEntryStaff = .established ∧
      (r.unlawfulDocumentIssuance = .established ∨
       r.unlawfulClearanceOfPersonOrTransport = .established ∨
       r.leakedPersonalInfoHarmingRights = .established ∨
       r.failedTreasuryRemittance = .established ∨
       r.embezzledDivertedFinesOrFees = .established ∨
       r.otherAbuseNeglectOrFavoritism = .established)) ∧
    (art85OfficialMisconduct.expected r = .negated ↔
      r.isExitEntryStaff = .established ∧
      r.unlawfulDocumentIssuance = .negated ∧
      r.unlawfulClearanceOfPersonOrTransport = .negated ∧
      r.leakedPersonalInfoHarmingRights = .negated ∧
      r.failedTreasuryRemittance = .negated ∧
      r.embezzledDivertedFinesOrFees = .negated ∧
      r.otherAbuseNeglectOrFavoritism = .negated) := by
  by_cases h : r.isExitEntryStaff = .established
  · simp [art85OfficialMisconduct, whenConfirmed, h,
      either_iff, FactStatus.or_eq_negated_iff, or_assoc, and_assoc]
  · simp [art85OfficialMisconduct, whenConfirmed, h]

/-! ## 第86–88条：边检500元以下当场处罚、15日缴款与当场收缴例外、刑事责任转致 -/

/-- 第86条：出入境边防检查机关对500元以下罚款当场作出处罚决定。 -/
@[legal_model] def art86BorderOnSiteDecision :
    LegalModel (FactStatus → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 86, "1"⟩,
        "对违反出境入境管理行为处五百元以下罚款的，出入境边防检查机关可以当场作出处罚决定。"⟩
     methods := [.literal]
     conclusion := "仅限出入境边防检查机关且拟处罚款不超过500元（50,000分，含本数）时，可依本条当场作出处罚决定。"
     scopeNote := "对照第七章全部罚则，本条在无减轻处罚前提下仅对第76、78条（首日500元与监护人）与第82条可达，第71–74、79–80、83(1)、84条强制下限均严格高于500元。"
     assumptions := ["500元以下含500元整（50,000分）。"]
     externalFacts := ["实施处罚机关是否为出入境边防检查机关及拟处罚款数额。"] },
   fun isBorderInspection fineFen =>
     isBorderInspection.and (FactStatus.ofBool (decide (fineFen ≤ 50_000)))⟩

/-- 第 86 条当场处罚决定全称触发/排除定理与全章强制下限对照：
对任意实施机关三态（`organ`）与拟处罚款额（`fineFen`，单位：分），精确刻画：
1. 触发（`.established`）当且仅当确系出入境边防检查机关且 `fineFen ≤ 50_000`；
2. 排除（`.negated`）当且仅当非出入境边防检查机关或 `50_000 < fineFen`（含非边检机关 500 元、任意机关 50,001 分）；
3. 未决（`.undetermined`）当且仅当机关未明（`.undetermined`）且 `fineFen ≤ 50_000`；
4. 500 元（50,000 分）与 500.01 元（50,001 分）及全章第 71/72/73/74/78/80/84 条法定最低罚款可达性对照；
5. 本条当场作出处罚决定（限边检机关且 500 元以下）与第 87 条当场收缴罚款（无 500 元上限）分属独立程序环节，详见 `art86_decision_distinct_from_art87_on_site_collection`。 -/
theorem art86_on_site_500yuan_reachability (organ : FactStatus) (fineFen : Nat) :
    (art86BorderOnSiteDecision.expected organ fineFen = .established ↔
      organ = .established ∧ fineFen ≤ 50_000) ∧
    (art86BorderOnSiteDecision.expected organ fineFen = .negated ↔
      organ = .negated ∨ 50_000 < fineFen) ∧
    (art86BorderOnSiteDecision.expected organ fineFen = .undetermined ↔
      organ = .undetermined ∧ fineFen ≤ 50_000) ∧
    art86BorderOnSiteDecision.expected .established 50_000 = .established ∧
    art86BorderOnSiteDecision.expected .established 50_001 = .negated ∧
    art86BorderOnSiteDecision.expected .negated 50_000 = .negated ∧
    art86BorderOnSiteDecision.expected .undetermined 50_000 = .undetermined ∧
    art86BorderOnSiteDecision.expected .undetermined 50_001 = .negated ∧
    art86BorderOnSiteDecision.expected .established
      ((art71IllegalCrossingPenalty.expected ⟨.established, .negated, .negated, .negated, false⟩).band.mandatoryFineMinFen) = .negated ∧
    art86BorderOnSiteDecision.expected .established
      ((art72AssistingIllegalCrossing.expected false false).individualBand.mandatoryFineMinFen) = .negated ∧
    art86BorderOnSiteDecision.expected .established
      ((art73FraudulentExitEntryDoc.expected false false).individualBand.mandatoryFineMinFen) = .negated ∧
    art86BorderOnSiteDecision.expected .established
      ((art74UnlawfulInvitationPenalty.expected false).fineMinFen) = .negated ∧
    art86BorderOnSiteDecision.expected .established
      ((art78IllegalStayPenalty.expected 1 none .negated).seriousFineFen) = .established ∧
    art86BorderOnSiteDecision.expected .established
      ((art78IllegalStayPenalty.expected 2 none .negated).seriousFineFen) = .negated ∧
    art86BorderOnSiteDecision.expected .established
      ((art80IllegalEmploymentPenalties.expected false 1 .negated).workerBand.mandatoryFineMinFen) = .negated ∧
    art86BorderOnSiteDecision.expected .established
      ((art84VesselRoutePenalties.expected ⟨.established, .negated, .negated⟩).fineMinFen) = .negated := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · by_cases h : fineFen ≤ 50_000 <;> cases organ <;>
      simp [art86BorderOnSiteDecision, FactStatus.ofBool, FactStatus.and, h]
  · by_cases h : fineFen ≤ 50_000
    · have hnot : ¬ (50_000 < fineFen) := by omega
      cases organ <;> simp [art86BorderOnSiteDecision, FactStatus.ofBool, FactStatus.and, h, hnot]
    · have hgt : 50_000 < fineFen := by omega
      cases organ <;> simp [art86BorderOnSiteDecision, FactStatus.ofBool, FactStatus.and, h, hgt]
  · by_cases h : fineFen ≤ 50_000 <;> cases organ <;>
      simp [art86BorderOnSiteDecision, FactStatus.ofBool, FactStatus.and, h]

/-- 第87条：15日银行缴款期限与两种当场收缴罚款情形。 -/
@[legal_model] structure Art87FinePaymentInput where
  daysSinceReceiptOfDecision : Option Nat
  paidToDesignatedBank : FactStatus
  noFixedLocalResidenceHardToEnforce : FactStatus
  genuineDifficultyPayingBankAtPort : FactStatus

@[legal_model] structure Art87FinePaymentOutcome where
  bankPaymentTimely : FactStatus
  onSiteCollectionAuthorized : FactStatus

@[legal_model] def art87FinePayment : LegalModel (Art87FinePaymentInput → Art87FinePaymentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 87, "1"⟩,
        "对违反出境入境管理行为处罚款的，被处罚人应当自收到处罚决定书之日起十五日内，到指定的银行缴纳罚款。被处罚人在所在地没有固定住所，不当场收缴罚款事后难以执行或者在口岸向指定银行缴纳罚款确有困难的，可以当场收缴。"⟩
     methods := [.literal]
     conclusion := "被处罚人须自收到处罚决定书起15日内（含第15日）到指定银行缴款；在所在地无固定住所且不当场收缴事后难以执行，或在口岸向指定银行缴款确有困难的，可以当场收缴。"
     scopeNote := "当场收缴与第86条当场作出决定系两个独立程序环节，当场收缴不限于500元以下罚款。"
     externalFacts := ["收到处罚决定书后经过日数、是否到指定银行缴款及两项当场收缴前提。"] },
   fun r =>
     { bankPaymentTimely := (test? r.daysSinceReceiptOfDecision (fun d => decide (d ≤ 15))).and r.paidToDesignatedBank
       onSiteCollectionAuthorized := r.noFixedLocalResidenceHardToEnforce.or r.genuineDifficultyPayingBankAtPort }⟩

theorem art87FinePayment_15day_boundary (r : Art87FinePaymentInput)
    (hp : r.paidToDesignatedBank = .established) :
    (art87FinePayment.expected { r with daysSinceReceiptOfDecision := some 15 }).bankPaymentTimely = .established ∧
    (art87FinePayment.expected { r with daysSinceReceiptOfDecision := some 16 }).bankPaymentTimely = .negated ∧
    ((art87FinePayment.expected r).onSiteCollectionAuthorized = .established ↔
      r.noFixedLocalResidenceHardToEnforce = .established ∨
      r.genuineDifficultyPayingBankAtPort = .established) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [art87FinePayment, hp, test?, FactStatus.ofBool, FactStatus.and]
  · simp [art87FinePayment, hp, test?, FactStatus.ofBool, FactStatus.and]
  · simp [art87FinePayment, either_iff]

/-- 第 86 条当场作出处罚决定与第 87 条当场收缴罚款的程序独立性证明：
即使罚款数额超过 500 元（如 `50_001` 分）导致第 86 条当场决定被排除（`.negated`），
只要满足第 87 条两项法定情形之一，仍可依法当场收缴罚款（`onSiteCollectionAuthorized = .established`）。 -/
theorem art86_decision_distinct_from_art87_on_site_collection :
    art86BorderOnSiteDecision.expected .established 50_001 = .negated ∧
    (art87FinePayment.expected ⟨none, .negated, .negated, .established⟩).onSiteCollectionAuthorized = .established := by
  decide

/-- 第88条：构成犯罪的依法追究刑事责任。 -/
@[legal_model] def art88CriminalReservation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 88, "1"⟩,
        "违反本法规定，构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定且构成犯罪的，依法追究刑事责任。"
     scopeNote := "罪名与量刑要件由《刑法》妨害国（边）境管理罪等具体规定另行核定。"
     externalFacts := ["违反本法事实及是否达到《刑法》入罪标准。"] },
   fun violatedLaw constitutesCrime => violatedLaw.and constitutesCrime⟩

theorem art88CriminalReservation_iff (v c : FactStatus) :
    (art88CriminalReservation.expected v c = .established ↔
      v = .established ∧ c = .established) ∧
    (art88CriminalReservation.expected v c = .negated ↔
      v = .negated ∨ c = .negated) :=
  ⟨both_iff v c, FactStatus.and_eq_negated_iff v c⟩

-- 回归检验：核对第70–88条全部19条法源定位。
example :
    [art70PenaltyCompetence.reading.source, art71IllegalCrossingPenalty.reading.source,
     art72AssistingIllegalCrossing.reading.source, art73FraudulentExitEntryDoc.reading.source,
     art74UnlawfulInvitationPenalty.reading.source, art75RepatriatedCitizenPenalty.reading.source,
     art76RegistrationPenalties.reading.source, art77RestrictedAreaPenalties.reading.source,
     art78IllegalStayPenalty.reading.source, art79HarboringIllegalForeigner.reading.source,
     art80IllegalEmploymentPenalties.reading.source, art81DepartureAndExpulsion.reading.source,
     art82PortOffensePenalties.reading.source, art83TransportPenalties.reading.source,
     art84VesselRoutePenalties.reading.source, art85OfficialMisconduct.reading.source,
     art86BorderOnSiteDecision.reading.source, art87FinePayment.reading.source,
     art88CriminalReservation.reading.source].map (fun s => s.provision.article) =
    [ArticleId.ordinary 70, ArticleId.ordinary 71, ArticleId.ordinary 72, ArticleId.ordinary 73,
     ArticleId.ordinary 74, ArticleId.ordinary 75, ArticleId.ordinary 76, ArticleId.ordinary 77,
     ArticleId.ordinary 78, ArticleId.ordinary 79, ArticleId.ordinary 80, ArticleId.ordinary 81,
     ArticleId.ordinary 82, ArticleId.ordinary 83, ArticleId.ordinary 84, ArticleId.ordinary 85,
     ArticleId.ordinary 86, ArticleId.ordinary 87, ArticleId.ordinary 88] := by
  decide

end CnLaw.Semantics.Administrative.ExitEntryAndPassport.LegalLiabilityAndDefects
