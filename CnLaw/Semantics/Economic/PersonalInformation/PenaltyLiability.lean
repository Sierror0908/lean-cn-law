import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国个人信息保护法》第66、67、68、
# 69、70、71条 · 罚款档次、信用档案、处分、赔偿与诉讼

2021年11月1日起施行，全法共74条。原文逐字核对
仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S064）。

本专题只核六条：第66条第1款违法处理或者未履行
保护义务、拒不改正时组织罚款一百万元以下与
责任人员罚款一万元以上十万元以下，第2款情节
严重时组织罚款五千万元以下或者上一年度营业额
百分之五以下、责任人员罚款十万元以上一百万元
以下及暂停业务、吊销与任职禁止触发；第67条
违法行为记入信用档案并公示触发；第68条国家
机关不履行保护义务的责令改正与处分触发、履行
职责部门工作人员玩忽职守、滥用职权、徇私舞弊
尚不构成犯罪的处分触发；第69条不能证明没有
过错的损害赔偿责任与按损失或者利益确定赔偿
数额；第70条侵害众多个人的权益时三类主体提起
诉讼触发；第71条构成违反治安管理行为与构成
犯罪两项转致触发。

既有登记第13、14、15、16、28、29、30、31、52、
54条不重证，故本专题不含该十条。

金额约定：罚款区间界限、上一年度营业额、损失与
利益均以整数分计，档次含本数；「一百万元以下」
「五千万元以下或者上一年度营业额百分之五以下」
下限为零，表示条文未设最低罚款额，不表示必然
处零元罚款。百分之五上限取不超过营业额百分之
五的最大整数分。责令改正、警告、没收违法所得、
暂停或者终止提供服务等非金额后果不在本专题
结论内；暂停业务、吊销、任职禁止、信用档案、
处分、提起诉讼与转致处罚只核触发结论，不建模
为必然执行，「可以」裁量不在结论内。情节严重、
拒不改正、尚不构成犯罪改变档次或者触发时，
未定使相应结果无确定值，不以普通档冒充。并列
触发情形各有独立三态入参，已确立分支不被其他
分支未定污染。区间或者数额无结果只表示本条
触发未成立或者尚不能确定，不编码为零罚款或者
零赔偿。上一年度营业额为负时组织罚款无结果，
但不污染不参与该计算的责任人员罚款与资格触发。
-/

namespace CnLaw.Semantics.Economic.PersonalInformation.PenaltyLiability
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floorCents : Nat
  ceilingCents : Nat
  deriving DecidableEq, Repr

/-- 第66条第1款的组织罚款与责任人员罚款区间。 -/
@[legal_model] structure Paragraph1Result where
  organizationFine : Option FineRange
  personFine : Option FineRange
  deriving DecidableEq, Repr

/-- 第66条第2款的组织罚款、责任人员罚款区间与
暂停相关业务或者停业整顿、吊销许可或者执照、
任职禁止两项触发结论。 -/
@[legal_model] structure Paragraph2Result where
  organizationFine : Option FineRange
  personFine : Option FineRange
  suspensionOrRevocation : FactStatus
  positionBan : FactStatus
  deriving DecidableEq, Repr

/-- 第70条三类主体依法向人民法院提起诉讼的触发
结论，逐类分列。 -/
@[legal_model] structure PublicInterestSuitResult where
  procuratorate : FactStatus
  consumerOrganization : FactStatus
  designatedOrganization : FactStatus
  deriving DecidableEq, Repr

/-- 第71条治安管理处罚与刑事责任两项转致触发
结论，逐项分列。 -/
@[legal_model] structure ReferralResult where
  publicSecurityPunishment : FactStatus
  criminalLiability : FactStatus
  deriving DecidableEq, Repr

/-! ## 第66条第1款：拒不改正时组织与责任人员罚款 -/

@[legal_model] def article66Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → Paragraph1Result) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 66, "1"⟩,
        "违反本法规定处理个人信息，或者处理个人信息未履行本法规定的个人信息保护义务的，由履行个人信息保护职责的部门责令改正，给予警告，没收违法所得，对违法处理个人信息的应用程序，责令暂停或者终止提供服务；拒不改正的，并处一百万元以下罚款；对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "违反本法规定处理个人信息，或者处理个人信息未履行本法规定的个人信息保护义务，任一确立且拒不改正时，组织罚款为一百万元以下，直接负责的主管人员和其他直接责任人员罚款为一万元以上十万元以下。"
     scopeNote := "只核第66条第1款两项罚款区间；责令改正、给予警告、没收违法所得、责令暂停或者终止提供服务不在本结论内；组织罚款下限为零表示条文未设最低额；责任人员罚款按本款句序与组织罚款同以拒不改正为前提，该前提范围有解释空间、待法学复核：已改正（拒不改正被否定）时本稿人员罚无区间，独立处罚读法仍给一万元以上十万元以下；拒不改正被否定或者未定时本稿两项区间均无结果，不编码为零罚款。"
     externalFacts := ["是否违反本法规定处理个人信息",
       "是否处理个人信息未履行本法规定的个人信息保护义务",
       "经责令改正后是否拒不改正"] },
   fun unlawfulProcessing failureOfDuty refusesCorrection =>
     match (unlawfulProcessing.or failureOfDuty).and refusesCorrection with
     | .established =>
         ⟨some ⟨0, 100000000⟩, some ⟨1000000, 10000000⟩⟩
     | _ => ⟨none, none⟩⟩

theorem article66Paragraph1_each_conduct_independent :
    article66Paragraph1.expected .established .undetermined .established =
        ⟨some ⟨0, 100000000⟩, some ⟨1000000, 10000000⟩⟩ ∧
      article66Paragraph1.expected .undetermined .established .established =
        ⟨some ⟨0, 100000000⟩, some ⟨1000000, 10000000⟩⟩ := by
  exact ⟨rfl, rfl⟩

theorem article66Paragraph1_gates :
    article66Paragraph1.expected .established .negated .negated =
        ⟨none, none⟩ ∧
      article66Paragraph1.expected .established .negated .undetermined =
        ⟨none, none⟩ ∧
      article66Paragraph1.expected .negated .negated .established =
        ⟨none, none⟩ ∧
      article66Paragraph1.expected .undetermined .negated .established =
        ⟨none, none⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article66Paragraph1_organization_characterization
    (unlawfulProcessing failureOfDuty refusesCorrection : FactStatus)
    (range : FineRange) :
    (article66Paragraph1.expected unlawfulProcessing failureOfDuty
        refusesCorrection).organizationFine = some range ↔
      (unlawfulProcessing = .established ∨
        failureOfDuty = .established) ∧
        refusesCorrection = .established ∧
        range = ⟨0, 100000000⟩ := by
  cases unlawfulProcessing <;> cases failureOfDuty <;>
    cases refusesCorrection <;>
    simp [article66Paragraph1, FactStatus.or, FactStatus.and, eq_comm]

theorem article66Paragraph1_person_ceiling_tenth_of_organization :
    (article66Paragraph1.expected .established .negated
        .established).personFine = some ⟨1000000, 10000000⟩ ∧
      (article66Paragraph1.expected .established .negated
        .established).organizationFine = some ⟨0, 100000000⟩ ∧
      (100000000 : Nat) = 10 * 10000000 := by
  exact ⟨rfl, rfl, rfl⟩

/-- 责任人员罚款的独立全称刻画：本稿按句序同以拒不改正为
前提（该前提范围待法学复核，已改正时本稿无区间、独立处罚
读法仍给一万元以上十万元以下）；拒不改正被否定或者未定时
人员罚无区间。 -/
theorem article66Paragraph1_person_characterization
    (unlawfulProcessing failureOfDuty refusesCorrection : FactStatus)
    (range : FineRange) :
    ((article66Paragraph1.expected unlawfulProcessing failureOfDuty
        refusesCorrection).personFine = some range ↔
      (unlawfulProcessing = .established ∨
        failureOfDuty = .established) ∧
        refusesCorrection = .established ∧
        range = ⟨1000000, 10000000⟩) ∧
    ((article66Paragraph1.expected unlawfulProcessing failureOfDuty
        refusesCorrection).personFine = none ↔
      ¬ ((unlawfulProcessing = .established ∨
          failureOfDuty = .established) ∧
        refusesCorrection = .established)) := by
  cases unlawfulProcessing <;> cases failureOfDuty <;>
    cases refusesCorrection <;>
    simp [article66Paragraph1, FactStatus.or, FactStatus.and, eq_comm]

theorem article66Paragraph1_only_failure_of_duty_person :
    article66Paragraph1.expected .negated .established .established =
        ⟨some ⟨0, 100000000⟩, some ⟨1000000, 10000000⟩⟩ ∧
      (article66Paragraph1.expected .negated .established
        .negated).personFine = none ∧
      (article66Paragraph1.expected .negated .established
        .undetermined).personFine = none := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第66条第2款：情节严重时五千万元或者营业额百分之五 -/

@[legal_model] def article66Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → Paragraph2Result) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 66, "2"⟩,
        "有前款规定的违法行为，情节严重的，由省级以上履行个人信息保护职责的部门责令改正，没收违法所得，并处五千万元以下或者上一年度营业额百分之五以下罚款，并可以责令暂停相关业务或者停业整顿、通报有关主管部门吊销相关业务许可或者吊销营业执照；对直接负责的主管人员和其他直接责任人员处十万元以上一百万元以下罚款，并可以决定禁止其在一定期限内担任相关企业的董事、监事、高级管理人员和个人信息保护负责人。"⟩
     methods := [.literal]
     conclusion := "有第66条第1款规定的违法行为且情节严重时，组织罚款为五千万元以下或者上一年度营业额百分之五以下，两上限取较大者为区间上限；直接负责的主管人员和其他直接责任人员罚款为十万元以上一百万元以下；暂停相关业务或者停业整顿、吊销相关业务许可或者吊销营业执照与一定期限内任职禁止的触发成立。"
     scopeNote := "只核第66条第2款两项罚款区间与两项资格触发；责令改正、没收违法所得不在本结论内，「可以」裁量与任职禁止期限不在结论内；组织罚款下限为零表示条文未设最低额，百分之五上限取不超过上一年度营业额百分之五的最大整数分；两上限取较大者只宜解释为两种许可范围的外包络，不能据此决定个案选档或者实罚零元，该口径待法学复核；上一年度营业额为负时组织罚款无结果，但责任人员罚款与资格触发不参与该计算、不受污染；情节严重未定时两项区间无结果、触发未定，不以第1款普通档冒充。"
     externalFacts := ["是否违反本法规定处理个人信息",
       "是否处理个人信息未履行本法规定的个人信息保护义务",
       "是否情节严重",
       "上一年度营业额（整数分，年度以本款所指上一年度为准）"] },
   fun unlawfulProcessing failureOfDuty serious priorYearTurnoverCents =>
     let gate := (unlawfulProcessing.or failureOfDuty).and serious
     ⟨match gate with
      | .established =>
          if 0 ≤ priorYearTurnoverCents then
            some ⟨0, max 5000000000 (priorYearTurnoverCents.toNat / 20)⟩
          else none
      | _ => none,
      match gate with
      | .established => some ⟨10000000, 100000000⟩
      | _ => none,
      gate, gate⟩⟩

theorem article66Paragraph2_ceiling_thresholds :
    (article66Paragraph2.expected .established .undetermined
        .established 0).organizationFine =
        some ⟨0, 5000000000⟩ ∧
      (article66Paragraph2.expected .established .negated
        .established 100000000000).organizationFine =
        some ⟨0, 5000000000⟩ ∧
      (article66Paragraph2.expected .undetermined .established
        .established 200000000000).organizationFine =
        some ⟨0, 10000000000⟩ ∧
      (article66Paragraph2.expected .established .negated
        .established 100000000019).organizationFine =
        some ⟨0, 5000000000⟩ := by
  decide

theorem article66Paragraph2_gates :
    article66Paragraph2.expected .established .negated .undetermined
        200000000000 =
        ⟨none, none, .undetermined, .undetermined⟩ ∧
      article66Paragraph2.expected .established .negated .negated
        200000000000 = ⟨none, none, .negated, .negated⟩ ∧
      article66Paragraph2.expected .negated .negated .established
        200000000000 = ⟨none, none, .negated, .negated⟩ ∧
      (article66Paragraph2.expected .established .negated
        .established (-1)).organizationFine = none ∧
      (article66Paragraph2.expected .established .negated
        .established (-1)).personFine =
        some ⟨10000000, 100000000⟩ ∧
      (article66Paragraph2.expected .established .negated
        .established (-1)).positionBan = .established := by
  decide

theorem article66Paragraph2_organization_characterization
    (unlawfulProcessing failureOfDuty serious : FactStatus)
    (priorYearTurnoverCents : Int) (range : FineRange) :
    (article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        priorYearTurnoverCents).organizationFine = some range ↔
      (unlawfulProcessing = .established ∨
        failureOfDuty = .established) ∧
        serious = .established ∧ 0 ≤ priorYearTurnoverCents ∧
        range = ⟨0, max 5000000000 (priorYearTurnoverCents.toNat / 20)⟩ := by
  cases unlawfulProcessing <;> cases failureOfDuty <;> cases serious <;>
    simp [article66Paragraph2, FactStatus.or, FactStatus.and, eq_comm] <;>
    omega

theorem article66Paragraph2_ceiling_monotone
    (turnover₁ turnover₂ : Int) (h : turnover₁ ≤ turnover₂)
    (h₁ : 0 ≤ turnover₁) :
    max 5000000000 (turnover₁.toNat / 20) ≤
      max 5000000000 (turnover₂.toNat / 20) ∧
      (article66Paragraph2.expected .established .negated
        .established turnover₁).organizationFine =
        some ⟨0, max 5000000000 (turnover₁.toNat / 20)⟩ := by
  constructor
  · have hdiv : turnover₁.toNat / 20 ≤ turnover₂.toNat / 20 :=
      Nat.div_le_div_right (Int.toNat_le_toNat h)
    omega
  · simp [article66Paragraph2, FactStatus.or, FactStatus.and, h₁]

/-- 责任人员罚款的独立全称刻画：对任意三态入参与任意
上一年度营业额（含负值）成立，营业额不参与人员罚计算。 -/
theorem article66Paragraph2_person_characterization
    (unlawfulProcessing failureOfDuty serious : FactStatus)
    (priorYearTurnoverCents : Int) (range : FineRange) :
    ((article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        priorYearTurnoverCents).personFine = some range ↔
      (unlawfulProcessing = .established ∨
        failureOfDuty = .established) ∧
        serious = .established ∧
        range = ⟨10000000, 100000000⟩) ∧
    ((article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        priorYearTurnoverCents).personFine = none ↔
      ¬ ((unlawfulProcessing = .established ∨
          failureOfDuty = .established) ∧
        serious = .established)) := by
  cases unlawfulProcessing <;> cases failureOfDuty <;> cases serious <;>
    simp [article66Paragraph2, FactStatus.or, FactStatus.and, eq_comm]

theorem article66Paragraph2_suspension_or_revocation_characterization
    (unlawfulProcessing failureOfDuty serious : FactStatus)
    (priorYearTurnoverCents : Int) :
    ((article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        priorYearTurnoverCents).suspensionOrRevocation = .established ↔
      (unlawfulProcessing = .established ∨
        failureOfDuty = .established) ∧ serious = .established) ∧
    ((article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        priorYearTurnoverCents).suspensionOrRevocation = .negated ↔
      (unlawfulProcessing = .negated ∧ failureOfDuty = .negated) ∨
        serious = .negated) ∧
    ((article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        priorYearTurnoverCents).suspensionOrRevocation = .undetermined ↔
      (((unlawfulProcessing = .undetermined ∨
            failureOfDuty = .undetermined) ∧
          unlawfulProcessing ≠ .established ∧
          failureOfDuty ≠ .established) ∧
        (serious = .established ∨ serious = .undetermined)) ∨
        ((unlawfulProcessing = .established ∨
            failureOfDuty = .established) ∧
          serious = .undetermined)) := by
  cases unlawfulProcessing <;> cases failureOfDuty <;> cases serious <;>
    simp [article66Paragraph2, FactStatus.or, FactStatus.and]

theorem article66Paragraph2_position_ban_characterization
    (unlawfulProcessing failureOfDuty serious : FactStatus)
    (priorYearTurnoverCents : Int) :
    ((article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        priorYearTurnoverCents).positionBan = .established ↔
      (unlawfulProcessing = .established ∨
        failureOfDuty = .established) ∧ serious = .established) ∧
    ((article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        priorYearTurnoverCents).positionBan = .negated ↔
      (unlawfulProcessing = .negated ∧ failureOfDuty = .negated) ∨
        serious = .negated) ∧
    ((article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        priorYearTurnoverCents).positionBan = .undetermined ↔
      (((unlawfulProcessing = .undetermined ∨
            failureOfDuty = .undetermined) ∧
          unlawfulProcessing ≠ .established ∧
          failureOfDuty ≠ .established) ∧
        (serious = .established ∨ serious = .undetermined)) ∨
        ((unlawfulProcessing = .established ∨
            failureOfDuty = .established) ∧
          serious = .undetermined)) := by
  cases unlawfulProcessing <;> cases failureOfDuty <;> cases serious <;>
    simp [article66Paragraph2, FactStatus.or, FactStatus.and]

/-- 仅未履行保护义务成立、违法处理被否定、情节严重成立的
对照：上一年度营业额二十亿元时组织上限一亿元、人员罚款
十万元以上一百万元以下、两项资格触发均成立；营业额为负时
组织区间无结果，人员罚款与两项资格触发不变。 -/
theorem article66Paragraph2_only_failure_of_duty_serious :
    article66Paragraph2.expected .negated .established .established
        200000000000 =
        ⟨some ⟨0, 10000000000⟩, some ⟨10000000, 100000000⟩,
          .established, .established⟩ ∧
      article66Paragraph2.expected .negated .established .established
          (-1) =
        ⟨none, some ⟨10000000, 100000000⟩,
          .established, .established⟩ := by
  decide

/-- 人员罚款与两项资格触发对任意营业额取值不变，负营业额
不污染其余输出。 -/
theorem article66Paragraph2_person_and_qualifications_turnover_independent
    (unlawfulProcessing failureOfDuty serious : FactStatus)
    (turnover₁ turnover₂ : Int) :
    (article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        turnover₁).personFine =
      (article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        turnover₂).personFine ∧
    (article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        turnover₁).suspensionOrRevocation =
      (article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        turnover₂).suspensionOrRevocation ∧
    (article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        turnover₁).positionBan =
      (article66Paragraph2.expected unlawfulProcessing failureOfDuty serious
        turnover₂).positionBan := by
  cases unlawfulProcessing <;> cases failureOfDuty <;> cases serious <;>
    simp [article66Paragraph2, FactStatus.or, FactStatus.and]

/-! ## 第67条：违法行为记入信用档案并公示 -/

@[legal_model] def article67 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 67, "1"⟩,
        "有本法规定的违法行为的，依照有关法律、行政法规的规定记入信用档案，并予以公示。"⟩
     methods := [.literal]
     conclusion := "违反本法规定处理个人信息、处理个人信息未履行本法规定的个人信息保护义务，或者有本法规定的其他违法行为，任一确立时，依照有关法律、行政法规的规定记入信用档案并予以公示的触发成立。"
     scopeNote := "只核第67条记入信用档案并公示的触发；有关法律、行政法规的具体记入与公示规则不在本结论内；三类违法行为逐项独立入参，均被否定时触发不成立，一类未定其余被否定时触发未定。"
     externalFacts := ["是否违反本法规定处理个人信息",
       "是否处理个人信息未履行本法规定的个人信息保护义务",
       "是否有本法规定的其他违法行为"] },
   fun unlawfulProcessing failureOfDuty otherViolation =>
     (unlawfulProcessing.or failureOfDuty).or otherViolation⟩

theorem article67_each_conduct_independent :
    article67.expected .established .undetermined .undetermined =
        .established ∧
      article67.expected .undetermined .established .undetermined =
        .established ∧
      article67.expected .undetermined .undetermined .established =
        .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem article67_gates :
    article67.expected .negated .negated .negated = .negated ∧
      article67.expected .undetermined .negated .negated =
        .undetermined := by
  exact ⟨rfl, rfl⟩

theorem article67_established_iff
    (unlawfulProcessing failureOfDuty otherViolation : FactStatus) :
    article67.expected unlawfulProcessing failureOfDuty otherViolation =
        .established ↔
      unlawfulProcessing = .established ∨
        failureOfDuty = .established ∨
        otherViolation = .established := by
  cases unlawfulProcessing <;> cases failureOfDuty <;>
    cases otherViolation <;> decide +revert

theorem article67_negated_iff
    (unlawfulProcessing failureOfDuty otherViolation : FactStatus) :
    article67.expected unlawfulProcessing failureOfDuty otherViolation =
        .negated ↔
      unlawfulProcessing = .negated ∧ failureOfDuty = .negated ∧
        otherViolation = .negated := by
  cases unlawfulProcessing <;> cases failureOfDuty <;>
    cases otherViolation <;> decide +revert

/-! ## 第68条第1款：国家机关不履行保护义务 -/

@[legal_model] def article68Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 68, "1"⟩,
        "国家机关不履行本法规定的个人信息保护义务的，由其上级机关或者履行个人信息保护职责的部门责令改正；对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal]
     conclusion := "主体为国家机关且不履行本法规定的个人信息保护义务时，责令改正并对直接负责的主管人员和其他直接责任人员依法给予处分的触发成立。"
     scopeNote := "只核第68条第1款责令改正与处分触发；主体类别为明示入参，非国家机关不触发本款，不表示其不受第66条等其他条款调整；处分种类不在本结论内。"
     externalFacts := ["主体是否为国家机关",
       "是否不履行本法规定的个人信息保护义务"] },
   fun isStateOrgan failsDuty => isStateOrgan.and failsDuty⟩

theorem article68Paragraph1_established :
    article68Paragraph1.expected .established .established =
      .established := rfl

theorem article68Paragraph1_gates :
    article68Paragraph1.expected .negated .established = .negated ∧
      article68Paragraph1.expected .established .negated = .negated ∧
      article68Paragraph1.expected .undetermined .established =
        .undetermined ∧
      article68Paragraph1.expected .established .undetermined =
        .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article68Paragraph1_established_iff
    (isStateOrgan failsDuty : FactStatus) :
    article68Paragraph1.expected isStateOrgan failsDuty =
        .established ↔
      isStateOrgan = .established ∧ failsDuty = .established := by
  cases isStateOrgan <;> cases failsDuty <;> decide +revert

theorem article68Paragraph1_negated_iff
    (isStateOrgan failsDuty : FactStatus) :
    article68Paragraph1.expected isStateOrgan failsDuty = .negated ↔
      isStateOrgan = .negated ∨ failsDuty = .negated := by
  cases isStateOrgan <;> cases failsDuty <;> decide +revert

/-! ## 第68条第2款：工作人员玩忽职守等尚不构成犯罪 -/

@[legal_model] def article68Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 68, "2"⟩,
        "履行个人信息保护职责的部门的工作人员玩忽职守、滥用职权、徇私舞弊，尚不构成犯罪的，依法给予处分。"⟩
     methods := [.literal]
     conclusion := "履行个人信息保护职责的部门的工作人员玩忽职守、滥用职权或者徇私舞弊任一确立且尚不构成犯罪时，依法给予处分的触发成立。"
     scopeNote := "只核第68条第2款处分触发；三类行为逐项独立入参；尚不构成犯罪被否定时本款处分触发不成立，表示转入刑事责任判断，不编码为无责任；尚不构成犯罪未定时触发未定。"
     externalFacts := ["履行个人信息保护职责的部门的工作人员是否玩忽职守",
       "履行个人信息保护职责的部门的工作人员是否滥用职权",
       "履行个人信息保护职责的部门的工作人员是否徇私舞弊",
       "是否尚不构成犯罪"] },
   fun neglect abuse favoritism notCrime =>
     ((neglect.or abuse).or favoritism).and notCrime⟩

theorem article68Paragraph2_each_conduct_independent :
    article68Paragraph2.expected .established .undetermined .undetermined
        .established = .established ∧
      article68Paragraph2.expected .undetermined .established .undetermined
        .established = .established ∧
      article68Paragraph2.expected .undetermined .undetermined .established
        .established = .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem article68Paragraph2_gates :
    article68Paragraph2.expected .established .negated .negated .negated =
        .negated ∧
      article68Paragraph2.expected .established .negated .negated
        .undetermined = .undetermined ∧
      article68Paragraph2.expected .negated .negated .negated
        .established = .negated ∧
      article68Paragraph2.expected .undetermined .negated .negated
        .established = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article68Paragraph2_established_iff
    (neglect abuse favoritism notCrime : FactStatus) :
    article68Paragraph2.expected neglect abuse favoritism notCrime =
        .established ↔
      (neglect = .established ∨ abuse = .established ∨
        favoritism = .established) ∧ notCrime = .established := by
  cases neglect <;> cases abuse <;> cases favoritism <;>
    cases notCrime <;> decide +revert

theorem article68Paragraph2_negated_iff
    (neglect abuse favoritism notCrime : FactStatus) :
    article68Paragraph2.expected neglect abuse favoritism notCrime =
        .negated ↔
      (neglect = .negated ∧ abuse = .negated ∧
        favoritism = .negated) ∨ notCrime = .negated := by
  cases neglect <;> cases abuse <;> cases favoritism <;>
    cases notCrime <;> decide +revert

/-! ## 第69条第1款：不能证明没有过错的赔偿责任 -/

@[legal_model] def article69Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 69, "1"⟩,
        "处理个人信息侵害个人信息权益造成损害，个人信息处理者不能证明自己没有过错的，应当承担损害赔偿等侵权责任。"⟩
     methods := [.literal]
     conclusion := "处理个人信息侵害个人信息权益、造成损害且个人信息处理者不能证明自己没有过错时，应当承担损害赔偿等侵权责任的触发成立。"
     scopeNote := "只核第69条第1款损害赔偿等侵权责任触发；侵害权益或者损害被否定时本条责任触发不成立；个人信息处理者能证明自己没有过错（不能证明被否定）时本条不给出结论、保留未定，不把前提被否定编码为责任被否定；过错证明的举证标准不在本结论内。"
     externalFacts := ["处理个人信息是否侵害个人信息权益",
       "是否造成损害",
       "个人信息处理者是否不能证明自己没有过错"] },
   fun infringement damage cannotProveNoFault =>
     match infringement, damage, cannotProveNoFault with
     | .established, .established, .established => .established
     | .negated, _, _ => .negated
     | _, .negated, _ => .negated
     | _, _, _ => .undetermined⟩

theorem article69Paragraph1_established :
    article69Paragraph1.expected .established .established .established =
      .established := rfl

theorem article69Paragraph1_gates :
    article69Paragraph1.expected .established .established .negated =
        .undetermined ∧
      article69Paragraph1.expected .established .established .undetermined =
        .undetermined ∧
      article69Paragraph1.expected .negated .established .established =
        .negated ∧
      article69Paragraph1.expected .established .negated .established =
        .negated ∧
      article69Paragraph1.expected .undetermined .established .established =
        .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article69Paragraph1_established_iff
    (infringement damage cannotProveNoFault : FactStatus) :
    article69Paragraph1.expected infringement damage cannotProveNoFault =
        .established ↔
      infringement = .established ∧ damage = .established ∧
        cannotProveNoFault = .established := by
  cases infringement <;> cases damage <;> cases cannotProveNoFault <;>
    decide +revert

theorem article69Paragraph1_negated_iff
    (infringement damage cannotProveNoFault : FactStatus) :
    article69Paragraph1.expected infringement damage cannotProveNoFault =
        .negated ↔
      infringement = .negated ∨ damage = .negated := by
  cases infringement <;> cases damage <;> cases cannotProveNoFault <;>
    decide +revert

/-! ## 第69条第2款：按损失或者利益确定赔偿数额 -/

@[legal_model] def article69Paragraph2 :
    LegalModel (FactStatus → Option Int → Option Int → Option Int) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 69, "2"⟩,
        "前款规定的损害赔偿责任按照个人因此受到的损失或者个人信息处理者因此获得的利益确定;个人因此受到的损失和个人信息处理者因此获得的利益难以确定的，根据实际情况确定赔偿数额。"⟩
     methods := [.literal]
     conclusion := "前款规定的损害赔偿责任成立时，赔偿数额按照个人因此受到的损失或者个人信息处理者因此获得的利益确定；仅一项数额确定时取该项，两项均确定且相等时取该共同数额，数额以整数分计。"
     scopeNote := "只核第69条第2款赔偿数额的确定基数；损失与利益入参为无值表示该数额难以确定或者尚未确定，两项均无值时按实际情况确定、不输出数额；两项均确定但不相等时条文未在本模型内选定基数、数额无结果，待法学复核择一标准；负数额为非法输入、数额无结果，不落入零赔偿；责任未成立或者未定时数额无结果。镜像本款分号为半角标点，引文已按原文标点核对。"
     externalFacts := ["第69条第1款规定的损害赔偿责任是否成立",
       "个人因此受到的损失（整数分，无值表示难以确定或者尚未确定）",
       "个人信息处理者因此获得的利益（整数分，无值表示难以确定或者尚未确定）"] },
   fun liability lossCents profitCents =>
     match liability with
     | .established =>
         match lossCents, profitCents with
         | some loss, some profit =>
             if loss = profit ∧ 0 ≤ loss then some loss else none
         | some loss, none => if 0 ≤ loss then some loss else none
         | none, some profit => if 0 ≤ profit then some profit else none
         | none, none => none
     | _ => none⟩

theorem article69Paragraph2_each_basis_independent :
    article69Paragraph2.expected .established (some 12345) none =
        some 12345 ∧
      article69Paragraph2.expected .established none (some 67890) =
        some 67890 ∧
      article69Paragraph2.expected .established (some 0) none =
        some 0 := by
  decide

theorem article69Paragraph2_gates :
    article69Paragraph2.expected .undetermined (some 12345) none = none ∧
      article69Paragraph2.expected .negated (some 12345) none = none ∧
      article69Paragraph2.expected .established none none = none ∧
      article69Paragraph2.expected .established (some (-1)) none = none ∧
      article69Paragraph2.expected .established none (some (-1)) = none ∧
      article69Paragraph2.expected .established (some 100) (some 200) =
        none := by
  decide

theorem article69Paragraph2_amount_characterization
    (liability : FactStatus) (lossCents profitCents : Option Int)
    (amountCents : Int) :
    article69Paragraph2.expected liability lossCents profitCents =
        some amountCents ↔
      liability = .established ∧ 0 ≤ amountCents ∧
        ((lossCents = some amountCents ∧
            (profitCents = none ∨ profitCents = some amountCents)) ∨
          (lossCents = none ∧ profitCents = some amountCents)) := by
  cases liability <;> cases lossCents <;> cases profitCents <;>
    simp [article69Paragraph2] <;> omega

theorem article69Paragraph2_equal_bases_agree (amountCents : Int)
    (h : 0 ≤ amountCents) :
    article69Paragraph2.expected .established (some amountCents)
        (some amountCents) = some amountCents ∧
      article69Paragraph2.expected .established (some amountCents) none =
        some amountCents := by
  simp [article69Paragraph2, h]

/-! ## 第70条：侵害众多个人的权益时三类主体提起诉讼 -/

@[legal_model] def article70 :
    LegalModel (FactStatus → FactStatus → PublicInterestSuitResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 70, "1"⟩,
        "个人信息处理者违反本法规定处理个人信息，侵害众多个人的权益的，人民检察院、法律规定的消费者组织和由国家网信部门确定的组织可以依法向人民法院提起诉讼。"⟩
     methods := [.literal]
     conclusion := "个人信息处理者违反本法规定处理个人信息且侵害众多个人的权益时，人民检察院、法律规定的消费者组织和由国家网信部门确定的组织三类主体依法向人民法院提起诉讼的触发均成立。"
     scopeNote := "只核第70条三类主体提起诉讼的触发，逐类分列；「可以」裁量、诉讼请求与程序不在本结论内；违反本法规定处理个人信息或者侵害众多个人的权益被否定时三项触发均不成立，任一未定且另一确立时三项触发均未定。"
     externalFacts := ["个人信息处理者是否违反本法规定处理个人信息",
       "是否侵害众多个人的权益"] },
   fun violation manyRightsInfringed =>
     let gate := violation.and manyRightsInfringed
     ⟨gate, gate, gate⟩⟩

theorem article70_established :
    article70.expected .established .established =
      ⟨.established, .established, .established⟩ := rfl

theorem article70_gates :
    article70.expected .negated .established =
        ⟨.negated, .negated, .negated⟩ ∧
      article70.expected .established .negated =
        ⟨.negated, .negated, .negated⟩ ∧
      article70.expected .undetermined .established =
        ⟨.undetermined, .undetermined, .undetermined⟩ ∧
      article70.expected .established .undetermined =
        ⟨.undetermined, .undetermined, .undetermined⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article70_procuratorate_iff
    (violation manyRightsInfringed : FactStatus) :
    (article70.expected violation manyRightsInfringed).procuratorate =
        .established ↔
      violation = .established ∧ manyRightsInfringed = .established := by
  cases violation <;> cases manyRightsInfringed <;> decide +revert

theorem article70_all_subjects_equal
    (violation manyRightsInfringed : FactStatus) :
    (article70.expected violation manyRightsInfringed).procuratorate =
        (article70.expected violation manyRightsInfringed).consumerOrganization ∧
      (article70.expected violation manyRightsInfringed).consumerOrganization =
        (article70.expected violation manyRightsInfringed).designatedOrganization := by
  exact ⟨rfl, rfl⟩

theorem article70_procuratorate_characterization
    (violation manyRightsInfringed : FactStatus) :
    ((article70.expected violation manyRightsInfringed).procuratorate =
        .established ↔
      violation = .established ∧ manyRightsInfringed = .established) ∧
    ((article70.expected violation manyRightsInfringed).procuratorate =
        .negated ↔
      violation = .negated ∨ manyRightsInfringed = .negated) ∧
    ((article70.expected violation manyRightsInfringed).procuratorate =
        .undetermined ↔
      (violation = .undetermined ∨ manyRightsInfringed = .undetermined) ∧
        violation ≠ .negated ∧ manyRightsInfringed ≠ .negated) := by
  cases violation <;> cases manyRightsInfringed <;> decide +revert

theorem article70_consumer_organization_characterization
    (violation manyRightsInfringed : FactStatus) :
    ((article70.expected violation manyRightsInfringed).consumerOrganization =
        .established ↔
      violation = .established ∧ manyRightsInfringed = .established) ∧
    ((article70.expected violation manyRightsInfringed).consumerOrganization =
        .negated ↔
      violation = .negated ∨ manyRightsInfringed = .negated) ∧
    ((article70.expected violation manyRightsInfringed).consumerOrganization =
        .undetermined ↔
      (violation = .undetermined ∨ manyRightsInfringed = .undetermined) ∧
        violation ≠ .negated ∧ manyRightsInfringed ≠ .negated) := by
  cases violation <;> cases manyRightsInfringed <;> decide +revert

theorem article70_designated_organization_characterization
    (violation manyRightsInfringed : FactStatus) :
    ((article70.expected violation manyRightsInfringed).designatedOrganization =
        .established ↔
      violation = .established ∧ manyRightsInfringed = .established) ∧
    ((article70.expected violation manyRightsInfringed).designatedOrganization =
        .negated ↔
      violation = .negated ∨ manyRightsInfringed = .negated) ∧
    ((article70.expected violation manyRightsInfringed).designatedOrganization =
        .undetermined ↔
      (violation = .undetermined ∨ manyRightsInfringed = .undetermined) ∧
        violation ≠ .negated ∧ manyRightsInfringed ≠ .negated) := by
  cases violation <;> cases manyRightsInfringed <;> decide +revert

/-! ## 第71条：治安管理处罚与刑事责任转致 -/

@[legal_model] def article71 :
    LegalModel (FactStatus → FactStatus → FactStatus → ReferralResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 71, "1"⟩,
        "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定且构成违反治安管理行为时依法给予治安管理处罚的触发成立；违反本法规定且构成犯罪时依法追究刑事责任的触发成立。"
     scopeNote := "只核第71条两项转致触发，逐项分列，不建模治安管理处罚或者刑罚的具体内容；构成违反治安管理行为与构成犯罪为并列情形、独立入参，一项确立不被另一项未定污染；未违反本法规定时两项触发均不成立。"
     externalFacts := ["是否违反本法规定",
       "是否构成违反治安管理行为",
       "是否构成犯罪"] },
   fun violation publicSecurityAct crime =>
     ⟨violation.and publicSecurityAct, violation.and crime⟩⟩

theorem article71_each_referral_independent :
    article71.expected .established .established .undetermined =
        ⟨.established, .undetermined⟩ ∧
      article71.expected .established .undetermined .established =
        ⟨.undetermined, .established⟩ := by
  exact ⟨rfl, rfl⟩

theorem article71_gates :
    article71.expected .negated .established .established =
        ⟨.negated, .negated⟩ ∧
      article71.expected .established .negated .negated =
        ⟨.negated, .negated⟩ ∧
      article71.expected .undetermined .established .established =
        ⟨.undetermined, .undetermined⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article71_public_security_iff
    (violation publicSecurityAct crime : FactStatus) :
    (article71.expected violation publicSecurityAct crime).publicSecurityPunishment =
        .established ↔
      violation = .established ∧ publicSecurityAct = .established := by
  cases violation <;> cases publicSecurityAct <;> cases crime <;>
    decide +revert

theorem article71_criminal_iff
    (violation publicSecurityAct crime : FactStatus) :
    (article71.expected violation publicSecurityAct crime).criminalLiability =
        .established ↔
      violation = .established ∧ crime = .established := by
  cases violation <;> cases publicSecurityAct <;> cases crime <;>
    decide +revert

theorem article71_public_security_characterization
    (violation publicSecurityAct crime : FactStatus) :
    ((article71.expected violation publicSecurityAct crime).publicSecurityPunishment =
        .established ↔
      violation = .established ∧ publicSecurityAct = .established) ∧
    ((article71.expected violation publicSecurityAct crime).publicSecurityPunishment =
        .negated ↔
      violation = .negated ∨ publicSecurityAct = .negated) ∧
    ((article71.expected violation publicSecurityAct crime).publicSecurityPunishment =
        .undetermined ↔
      (violation = .undetermined ∨ publicSecurityAct = .undetermined) ∧
        violation ≠ .negated ∧ publicSecurityAct ≠ .negated) := by
  cases violation <;> cases publicSecurityAct <;> cases crime <;>
    decide +revert

theorem article71_criminal_characterization
    (violation publicSecurityAct crime : FactStatus) :
    ((article71.expected violation publicSecurityAct crime).criminalLiability =
        .established ↔
      violation = .established ∧ crime = .established) ∧
    ((article71.expected violation publicSecurityAct crime).criminalLiability =
        .negated ↔
      violation = .negated ∨ crime = .negated) ∧
    ((article71.expected violation publicSecurityAct crime).criminalLiability =
        .undetermined ↔
      (violation = .undetermined ∨ crime = .undetermined) ∧
        violation ≠ .negated ∧ crime ≠ .negated) := by
  cases violation <;> cases publicSecurityAct <;> cases crime <;>
    decide +revert

end CnLaw.Semantics.Economic.PersonalInformation.PenaltyLiability
