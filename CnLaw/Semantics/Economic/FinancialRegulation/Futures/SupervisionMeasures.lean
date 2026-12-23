import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国期货和衍生品法》期货经营机构持续性监管与整改解除

2022 年 4 月 20 日通过，2022 年 8 月 1 日起施行，现行有效文本。
公开官方来源：https://flk.npc.gov.cn/（核对日期 2026-12-15）。
全国法律骨架：`CnLawNational.S.CivilCommercial.S023`，法律标识 `cn_03_023`。

本文件依次核对第 68 条至第 77 条，并以第 112 条承诺中止调查作必要衔接。
核心是第 73 条：持续性经营规则违反或经营风险先触发责令限期改正；逾期未改正、
严重危及稳健运行或损害交易者合法权益、涉嫌严重违法违规正在被调查三类情形，
监管机构才可以区别情形采取八项措施。第 73 条第 2 款的解除只明文覆盖“经过整改
符合要求并验收完毕”，第 3 款另行规定整改后仍不达标且严重影响正常经营时的许可
撤销与分支关闭。调查澄清但未整改的退出路径不在第 2 款明文射程内，本文件用候选
解释并列证明同案分歧，仅作待法学复核线索，不认定立法缺陷。

第 68 至 72 条分别核对股东及关联人融资担保禁止、从业人员诚信与私下受托禁止、
机构对从业人员违规的全部责任、持续性经营规则覆盖范围、信息报送真实准确完整、
重大事件五日书面报告与控股股东/实际控制人配合义务。第 74 至 77 条核对停业整顿、
托管接管、责任人员出境限制与财产处分禁止申请、股东虚假出资或抽逃出资的改正与
权利限制、业务许可证注销四类情形及注销前结清业务返还保证金、委托审计评估。
第 112 条核对承诺中止调查、履行承诺后终止调查、未履行或其他情形恢复调查及公开。

未建模边界：持续性经营规则的具体指标数值、调查程序与期限、行政处罚罚款、
“情节严重”等开放裁量、许可证注销的具体办理程序、审计评估具体办法、跨境监管
与民事责任范围。具体事实、机关权限、期间起算和个案适用均由外部核定；本文件
只检查列明要件与精确期间端点，不把候选解释写成现行规则。
-/
namespace CnLaw.Semantics.FuturesSupervision
open CnLaw CnLaw.Organization CnLaw.Semantics.Shared.ActionVocabulary

/-! ## 第 68 条：禁止违规为股东、实际控制人及其关联人融资担保 -/

@[legal_source] def art68 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 68, "1"⟩
  quotation := "期货经营机构不得违反规定为其股东、实际控制人或者股东、实际控制人的关联人提供融资或者担保，不得违反规定对外担保。"

/-- 两个禁止分支并列；任一分支的违规事实成立即构成本条禁止的行为。
“违反规定”作为外部要件保留，不在本函数内判断具体监管规定。 -/
@[legal_model] def art68Violation (relatedPartyFinancing externalGuarantee : FactStatus) : FactStatus :=
  relatedPartyFinancing.or externalGuarantee

@[legal_model] def art68Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art68, methods := [.literal]
     conclusion := "为股东、实际控制人或其关联人违规提供融资、担保，与违规对外担保两个分支并列，任一成立即触发本条禁止。"
     scopeNote := "只判断本条禁止行为的两个分支，不判断具体监管规定、担保效力、民事责任或行政处罚。"
     externalFacts := ["行为主体是否为期货经营机构；融资、担保是否违反具体监管规定；对外担保是否违规。"] },
    art68Violation⟩

/-- 第 68 条两个禁止分支的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem art68Violation_iff (f g : FactStatus) :
    art68Violation f g = .established ↔ f = .established ∨ g = .established := by
  cases f <;> cases g <;> decide

/-! ## 第 69 条：从业人员条件、私下受托禁止与机构责任 -/

@[legal_source] def art69p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 69, "1"⟩
  quotation := "期货经营机构从事期货业务的人员应当正直诚实、品行良好，具备从事期货业务所需的专业能力。"

@[legal_source] def art69p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 69, "2"⟩
  quotation := "期货经营机构从事期货业务的人员不得私下接受客户委托从事期货交易。"

@[legal_source] def art69p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 69, "3"⟩
  quotation := "期货经营机构从事期货业务的人员在从事期货业务活动中，执行所属的期货经营机构的指令或者利用职务违反期货交易规则的，由所属的期货经营机构承担全部责任。"

/-- 三款共享同一人员范围：第一款的三项条件与第二款的禁止私下受托合取，
第三款另列机构承担全部责任的两个触发分支。 -/
@[legal_model] def art69PersonnelCompliance (honest goodCharacter professional privateEntrustment : FactStatus) :
    FactStatus :=
  (FactStatus.all [honest, goodCharacter, professional]).and privateEntrustment.not

@[legal_model] def art69InstitutionResponsibility (executedInstruction abusedOffice : FactStatus) :
    FactStatus :=
  executedInstruction.or abusedOffice

@[legal_model] def art69Duties (honest goodCharacter professional privateEntrustment
    executedInstruction abusedOffice : FactStatus) : FactStatus × FactStatus :=
  (art69PersonnelCompliance honest goodCharacter professional privateEntrustment,
   art69InstitutionResponsibility executedInstruction abusedOffice)

@[legal_model] def art69Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := art69p1, methods := [.literal]
     supporting := [⟨art69p2, .relatedProvision, "第二款在相同人员范围内禁止私下接受客户委托。"⟩,
       ⟨art69p3, .relatedProvision, "第三款另设机构对两类从业人员违规承担全部责任。"⟩]
     conclusion := "人员合规须同时具备正直诚实、品行良好、专业能力且未私下接受委托；机构全部责任以执行所属机构指令或利用职务违反交易规则为并列触发。"
     scopeNote := "只核对三款的列明要件，不判断专业能力的具体标准、私下受托的民事效力、机构责任的赔偿范围或追偿。"
     assumptions := ["三项资格条件作为已核定事实输入；未核定事实保留待定。"]
     externalFacts := ["人员身份、三项资格事实、是否私下接受客户委托、是否执行所属机构指令、是否利用职务违反期货交易规则。"] },
    art69Duties⟩

/-- 第 69 条第 1、2 款四项合取的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem art69PersonnelCompliance_iff (h g p e : FactStatus) :
    art69PersonnelCompliance h g p e = .established ↔
      h = .established ∧ g = .established ∧ p = .established ∧ e = .negated := by
  cases h <;> cases g <;> cases p <;> cases e <;> decide

/-- 第 69 条第 3 款机构责任两分支的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem art69InstitutionResponsibility_iff (i a : FactStatus) :
    art69InstitutionResponsibility i a = .established ↔
      i = .established ∨ a = .established := by
  cases i <;> cases a <;> decide

/-- 合成对照：资格齐备但私下受托即不合规；机构责任不因从业人员个人行为而当然免除。防误报；不作为缺陷入库；待法学复核。 -/
theorem art69Examples :
    art69PersonnelCompliance .established .established .established .negated = .established ∧
    art69PersonnelCompliance .established .established .established .established = .negated ∧
    art69PersonnelCompliance .established .undetermined .established .negated = .undetermined ∧
    art69InstitutionResponsibility .negated .established = .established ∧
    art69InstitutionResponsibility .negated .negated = .negated := by decide

/-! ## 第 70 条：持续性经营规则的覆盖范围与机构遵守 -/

/-- 第 70 条明列的七类规则事项。原文以“等方面”收尾，本类型不把七项当作
封闭清单；未列的“等”范围留待具体持续性经营规则核定。 -/
@[legal_model, legal_non_action] inductive RuleAspect where
  | operatingConditions
  | riskManagement
  | internalControl
  | marginCustody
  | complianceManagement
  | riskIndicators
  | relatedPartyTransactions
  deriving DecidableEq, Repr

@[legal_model] def ruleAspects : List RuleAspect :=
  [.operatingConditions, .riskManagement, .internalControl, .marginCustody,
   .complianceManagement, .riskIndicators, .relatedPartyTransactions]

@[legal_source] def art70 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 70, "1"⟩
  quotation := "国务院期货监督管理机构应当制定期货经营机构持续性经营规则，对期货经营机构及其分支机构的经营条件、风险管理、内部控制、保证金存管、合规管理、风险监管指标、关联交易等方面作出规定。期货经营机构应当符合持续性经营规则。"

/-- 监管规则至少覆盖七项明列事项；covered 返回逐项是否已作规定。
“等”字不自动扩张为任何未列事项，也不把七项当作完整封闭范围。 -/
@[legal_model] def ruleCoverage (covered : RuleAspect → FactStatus) : FactStatus :=
  FactStatus.all (ruleAspects.map covered)

@[legal_model] def ruleCoverageBinding : LegalModel
    ((RuleAspect → FactStatus) → FactStatus) :=
  ⟨{ source := art70, methods := [.literal]
     conclusion := "持续性经营规则须对七项明列事项作出规定；机构应当符合该规则。"
     scopeNote := "只核对七项明列覆盖，不判断具体指标、数值、审批权限或“等”字范围；机构遵守以外部事实输入。"
     assumptions := ["逐项 covered 返回值表示该事项是否已被规则覆盖。"]
     externalFacts := ["持续性经营规则的实际文本、七项覆盖情况、机构是否符合规则。"] },
    ruleCoverage⟩

@[legal_model] def ruleAspectBinding : LegalModel (List RuleAspect) :=
  ⟨{ source := art70, methods := [.literal]
     conclusion := "第 70 条明列七类持续性经营规则事项。"
     scopeNote := "仅明列词项，不把“等”字解释为已穷尽或已授权任何具体指标。" }, ruleAspects⟩

@[legal_model] def ruleAspectMapping : LegalModel.EnumerationMapping ruleAspectBinding :=
  { entries := [("经营条件", [.operatingConditions]),
      ("风险管理", [.riskManagement]),
      ("内部控制", [.internalControl]),
      ("保证金存管", [.marginCustody]),
      ("合规管理", [.complianceManagement]),
      ("风险监管指标", [.riskIndicators]),
      ("关联交易", [.relatedPartyTransactions])] }

/-- 第 70 条七项明列事项覆盖的全称刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem ruleCoverage_iff (covered : RuleAspect → FactStatus) :
    ruleCoverage covered = .established ↔
      ∀ a ∈ ruleAspects, covered a = .established := by
  rw [ruleCoverage, FactStatus.all_eq_established_iff]
  constructor
  · intro h a ha
    exact h (covered a) (List.mem_map_of_mem ha)
  · intro h x hx
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    exact h a ha

/-- 缺少任一明列事项即不能认定全覆盖。防误报；不作为缺陷入库；待法学复核。 -/
theorem ruleCoverage_missing :
    ruleCoverage (fun a => if a = .relatedPartyTransactions then .negated else .established) =
      .negated := by decide

/-! ## 第 71 条：信息资料报送与真实准确完整 -/

@[legal_source] def art71p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 71, "1"⟩
  quotation := "期货经营机构应当按照规定向国务院期货监督管理机构报送业务、财务等经营管理信息和资料。国务院期货监督管理机构有权要求期货经营机构及其主要股东、实际控制人、其他关联人在指定的期限内提供有关信息、资料。"

@[legal_source] def art71p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 71, "2"⟩
  quotation := "期货经营机构及其主要股东、实际控制人或者其他关联人向国务院期货监督管理机构报送或者提供的信息、资料，应当真实、准确、完整。"

/-- required 指按规定应报送，submitted 指已报送；requested 指监管机构已要求，
provided 指已在指定期限内提供。两组义务分别核查，不互相替代。 -/
@[legal_model] def art71Provision (required submitted requested provided : FactStatus) :
    FactStatus × FactStatus :=
  (required.and submitted, requested.and provided)

/-- 真实、准确、完整三项并列，须同时成立。 -/
@[legal_model] def art71Quality (truthful accurate complete : FactStatus) : FactStatus :=
  FactStatus.all [truthful, accurate, complete]

@[legal_model] def art71ProvisionBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art71p1, methods := [.literal]
     conclusion := "机构按规定报送业务、财务信息和资料；监管机构要求主要股东、实际控制人、其他关联人在指定期限内提供时，被要求人负有提供义务。"
     scopeNote := "只核对两组列明义务，不判断“按照规定”的具体报送口径、指定期限是否合理或逾期责任。"
     externalFacts := ["报送义务的具体规定、实际报送与提供事实、指定期限及要求对象身份。"] },
    art71Provision⟩

@[legal_model] def art71QualityBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art71p2, methods := [.literal]
     conclusion := "信息、资料须同时真实、准确、完整。"
     scopeNote := "三项为并列质量要求，不判断具体审查标准、瑕疵程度或法律责任。"
     externalFacts := ["逐项信息资料的真实性、准确性、完整性核定。"] },
    art71Quality⟩

/-- 第 71 条第 1 款两组独立义务的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem art71Provision_iff (r s q p : FactStatus) :
    ((art71Provision r s q p).1 = .established ↔ r = .established ∧ s = .established) ∧
    ((art71Provision r s q p).2 = .established ↔ q = .established ∧ p = .established) := by
  simp [art71Provision, FactStatus.and_eq_established_iff]

/-- 第 71 条第 2 款真实、准确、完整三项合取的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem art71Quality_iff (t a c : FactStatus) :
    art71Quality t a c = .established ↔
      t = .established ∧ a = .established ∧ c = .established := by
  simp [art71Quality, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 已报送不能替代质量要求，质量合格也不能替代报送。防误报；不作为缺陷入库；待法学复核。 -/
theorem art71Examples :
    art71Quality .established .established .negated = .negated ∧
    art71Quality .established .undetermined .established = .undetermined ∧
    (art71Provision .established .negated .established .established).1 = .negated ∧
    (art71Provision .established .negated .established .established).2 = .established := by decide

/-! ## 第 72 条：重大事件五日书面报告与控股股东、实际控制人配合 -/

@[legal_source] def art72p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 72, "1"⟩
  quotation := "期货经营机构涉及重大诉讼、仲裁，股权被冻结或者用于担保，以及发生其他重大事件时，应当自该事件发生之日起五日内向国务院期货监督管理机构提交书面报告。"

@[legal_source] def art72p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 72, "2"⟩
  quotation := "期货经营机构的控股股东或者实际控制人应当配合期货经营机构履行前款规定的义务。"

/-- dayOffset 为事件发生日之后的第几个自然日，0 表示事件发生当日；本模型将
五日内表示为 0 至 5，即事件发生日次日起算满五日。起算日是否计入另待法学复核。 -/
@[legal_model] def art72Report (eventOccurred reported : FactStatus) (dayOffset : Nat) : FactStatus :=
  eventOccurred.and (reported.and (FactStatus.ofBool (dayOffset ≤ 5)))

@[legal_model] def art72Cooperation (eventOccurred cooperated : FactStatus) : FactStatus :=
  eventOccurred.and cooperated

@[legal_model] def art72ReportBinding : LegalModel
    (FactStatus → FactStatus → Nat → FactStatus) :=
  ⟨{ source := art72p1, methods := [.literal]
     conclusion := "重大事件发生之日起五日内应提交书面报告；第五日含本数，第六日起不再符合五日要求。"
     scopeNote := "只核对报告期限端点，不判断事件是否属于“其他重大事件”、报告内容是否完整或逾期责任。"
     assumptions := ["dayOffset 为事件发生日后的自然日数，0 表示当日；按次日起算满五日解释为 dayOffset ≤ 5。"]
     externalFacts := ["重大诉讼、仲裁、股权冻结或担保等事件是否发生，实际提交书面报告的事实与日期。"] },
    art72Report⟩

@[legal_model] def art72CooperationBinding : LegalModel
    (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art72p2, methods := [.literal]
     conclusion := "控股股东、实际控制人应当配合机构履行重大事件报告义务。"
     scopeNote := "只核对配合义务，不判断配合方式、程度或违反配合义务的责任；不因股东未配合免除机构自身报告义务。"
     externalFacts := ["控股股东或实际控制人身份、实际配合事实。"] },
    art72Cooperation⟩

/-- 第 72 条五日报送义务及端点全称刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem art72Report_iff (e r : FactStatus) (d : Nat) :
    art72Report e r d = .established ↔
      e = .established ∧ r = .established ∧ d ≤ 5 := by
  rw [art72Report, FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  by_cases h : d ≤ 5 <;> simp [FactStatus.ofBool, h]

/-- 第 72 条第 2 款配合义务的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem art72Cooperation_iff (e c : FactStatus) :
    art72Cooperation e c = .established ↔
      e = .established ∧ c = .established :=
  FactStatus.and_eq_established_iff e c

/-- 第五日与第六日的端点对照；另示机构报告成立而股东配合缺证时报告仍独立成立。防误报；不作为缺陷入库；待法学复核。 -/
theorem art72Boundaries :
    art72Report .established .established 0 = .established ∧
    art72Report .established .established 5 = .established ∧
    art72Report .established .established 6 = .negated ∧
    art72Report .established .undetermined 5 = .undetermined ∧
    art72Cooperation .established .negated = .negated ∧
    art72Report .established .established 5 = .established := by decide

/-- 第 72 条机构报告义务不因股东未配合而免除的对照：防误报；不作为缺陷入库；待法学复核。 -/
theorem art72Report_independent_of_cooperation (e r c : FactStatus) (d : Nat) :
    art72Report e r d = .established →
      art72Cooperation e c = .negated →
        art72Report e r d = .established := by
  intro h _
  exact h

/-! ## 第 73 条：持续性监管措施、整改解除与许可撤销 -/

@[legal_source] def art73p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 73, "1"⟩
  quotation := "期货经营机构不符合持续性经营规则或者出现经营风险的，国务院期货监督管理机构应当责令其限期改正；期货经营机构逾期未改正的，或者其行为严重危及该期货经营机构的稳健运行、损害交易者合法权益的，或者涉嫌严重违法违规正在被国务院期货监督管理机构调查的，国务院期货监督管理机构可以区别情形，对其采取下列措施：\n（一）限制或者暂停部分业务；\n（二）停止核准新增业务；\n（三）限制分配红利，限制向董事、监事、高级管理人员支付报酬、提供福利；\n（四）限制转让财产或者在财产上设定其他权利；\n（五）责令更换董事、监事、高级管理人员或者有关业务部门、分支机构的负责人员，或者限制其权利；\n（六）限制期货经营机构自有资金或者风险准备金的调拨和使用；\n（七）认定负有责任的董事、监事、高级管理人员为不适当人选；\n（八）责令负有责任的股东转让股权，限制负有责任的股东行使股东权利。"

@[legal_source] def art73p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 73, "2"⟩
  quotation := "对经过整改符合有关法律、行政法规规定以及持续性经营规则要求的期货经营机构，国务院期货监督管理机构应当自验收完毕之日起三日内解除对其采取的有关措施。"

@[legal_source] def art73p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 73, "3"⟩
  quotation := "对经过整改仍未达到持续性经营规则要求，严重影响正常经营的期货经营机构，国务院期货监督管理机构有权撤销其部分或者全部期货业务许可、关闭其部分或者全部分支机构。"

/-- 第 73 条第 1 款明列的八项监管措施。类型只表示措施种类，不表示可以
同时采取、必须采取或已经采取；具体选择由“区别情形”保留给监管机构。 -/
@[legal_model, legal_action] inductive Measure where
  | restrictOrSuspendPartialBusiness
  | stopApprovingNewBusiness
  | restrictDividendAndRemuneration
  | restrictPropertyTransfer
  | replaceOrRestrictResponsiblePersons
  | restrictOwnFundsOrRiskReserve
  | deemResponsiblePersonsUnfit
  | orderShareholderEquityTransferOrRestrictRights
  deriving DecidableEq, Repr

@[legal_model] def measureList : List Measure :=
  [.restrictOrSuspendPartialBusiness, .stopApprovingNewBusiness,
   .restrictDividendAndRemuneration, .restrictPropertyTransfer,
   .replaceOrRestrictResponsiblePersons, .restrictOwnFundsOrRiskReserve,
   .deemResponsiblePersonsUnfit, .orderShareholderEquityTransferOrRestrictRights]

@[legal_model] def measureBinding : LegalModel (List Measure) :=
  ⟨{ source := art73p1, methods := [.literal]
     conclusion := "第 73 条第 1 款明列八项监管措施，监管机构可以区别情形选择采取。"
     scopeNote := "只登记八项措施种类，不判断个案应选哪一项、能否并用或持续时间。"
     externalFacts := ["具体案件中的持续性经营规则违反、经营风险、逾期未改正、严重危及或损害、涉嫌严重违法违规调查等前提。"] },
    measureList⟩

@[legal_model] def measureMapping : LegalModel.EnumerationMapping measureBinding :=
  { entries := [("限制或者暂停部分业务", [.restrictOrSuspendPartialBusiness]),
      ("停止核准新增业务", [.stopApprovingNewBusiness]),
      ("限制分配红利，限制向董事、监事", [.restrictDividendAndRemuneration]),
      ("限制转让财产或者在财产上设定其他权利", [.restrictPropertyTransfer]),
      ("责令更换董事、监事、高级管理人员", [.replaceOrRestrictResponsiblePersons]),
      ("限制期货经营机构自有资金或者风险准备金", [.restrictOwnFundsOrRiskReserve]),
      ("认定负有责任的董事、监事", [.deemResponsiblePersonsUnfit]),
      ("责令负有责任的股东转让股权", [.orderShareholderEquityTransferOrRestrictRights])] }

/-- 只提供本条语境下各措施的抽象动作成分，不改变主体、对象、条件、期限或
法律效果；例如“停止核准新增业务”映射为约束而非核准本身。 -/
@[legal_model] def measureConcepts : LegalModel (Measure → List Action) :=
  LegalModel.mk measureBinding.reading
    (fun
      | .restrictOrSuspendPartialBusiness => [.constrain]
      | .stopApprovingNewBusiness => [.constrain, .approve]
      | .restrictDividendAndRemuneration => [.constrain, .award]
      | .restrictPropertyTransfer => [.constrain, .change]
      | .replaceOrRestrictResponsiblePersons => [.remove, .constrain]
      | .restrictOwnFundsOrRiskReserve => [.constrain]
      | .deemResponsiblePersonsUnfit => [.assess, .constrain]
      | .orderShareholderEquityTransferOrRestrictRights => [.change, .constrain])

/-- 记录监管机构实际选择的措施；每项独立取值，未选择、明确不采取与事实
未核定分别保留。 -/
@[legal_model] structure MeasureSelection where
  restrictOrSuspendPartialBusiness : FactStatus
  stopApprovingNewBusiness : FactStatus
  restrictDividendAndRemuneration : FactStatus
  restrictPropertyTransfer : FactStatus
  replaceOrRestrictResponsiblePersons : FactStatus
  restrictOwnFundsOrRiskReserve : FactStatus
  deemResponsiblePersonsUnfit : FactStatus
  orderShareholderEquityTransferOrRestrictRights : FactStatus

/-- 第一款前段：不符合持续性经营规则或者出现经营风险，即应责令限期改正。
两个触发分支并列，任一成立即触发。 -/
@[legal_model] def correctionOrder (nonCompliant businessRisk : FactStatus) : FactStatus :=
  nonCompliant.or businessRisk

/-- 第一款后段的三类措施前提：逾期未改正、严重危及稳健运行或损害交易者
合法权益、涉嫌严重违法违规正在被调查。三类并列，任一成立即可进入选择措施阶段。 -/
@[legal_model] def measureAuthority (overdueFailure seriousEndangerment seriousInvestigation :
    FactStatus) : FactStatus :=
  overdueFailure.or (seriousEndangerment.or seriousInvestigation)

/-- 对某一具体措施，监管机构有权采取须同时具备措施前提和实际选择该措施。
本函数不把“可以”写成必须，也不要求八项措施全部选择。 -/
@[legal_model] def measureDecision (authority : FactStatus) (selection : MeasureSelection)
    (m : Measure) : FactStatus :=
  authority.and
    (match m with
      | .restrictOrSuspendPartialBusiness => selection.restrictOrSuspendPartialBusiness
      | .stopApprovingNewBusiness => selection.stopApprovingNewBusiness
      | .restrictDividendAndRemuneration => selection.restrictDividendAndRemuneration
      | .restrictPropertyTransfer => selection.restrictPropertyTransfer
      | .replaceOrRestrictResponsiblePersons => selection.replaceOrRestrictResponsiblePersons
      | .restrictOwnFundsOrRiskReserve => selection.restrictOwnFundsOrRiskReserve
      | .deemResponsiblePersonsUnfit => selection.deemResponsiblePersonsUnfit
      | .orderShareholderEquityTransferOrRestrictRights =>
          selection.orderShareholderEquityTransferOrRestrictRights)

@[legal_model] def correctionOrderBinding : LegalModel
    (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art73p1, methods := [.literal]
     conclusion := "不符合持续性经营规则或者出现经营风险，任一成立即应责令限期改正。"
     scopeNote := "只核对责令限期改正的触发，不判断改正期限、改正是否完成或逾期后果。"
     externalFacts := ["是否符合持续性经营规则、是否出现经营风险、责令及期限事实。"] },
    correctionOrder⟩

@[legal_model] def measureAuthorityBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art73p1, methods := [.literal]
     conclusion := "逾期未改正、严重危及稳健运行或损害交易者合法权益、涉嫌严重违法违规正在被调查，三类情形任一成立，监管机构可以区别情形采取八项措施。"
     scopeNote := "只核对进入措施选择阶段的三类前提，不判断“严重”“严重危及”的裁量标准、调查程序或具体措施选择。"
     externalFacts := ["是否逾期未改正、是否严重危及稳健运行或损害交易者合法权益、是否涉嫌严重违法违规正在被调查。"] },
    measureAuthority⟩

@[legal_model] def measureDecisionBinding : LegalModel
    (FactStatus → MeasureSelection → Measure → FactStatus) :=
  ⟨{ source := art73p1, methods := [.literal]
     conclusion := "某一措施可被采取，须有第三类措施前提之一并实际选择该项措施；未选择的措施不因前提成立而自动采取。"
     scopeNote := "不判断选择是否适当、能否并用、措施持续期限或比例原则。"
     externalFacts := ["措施前提、监管机构实际选择的措施及个案裁量。"] },
    measureDecision⟩

/-- 第 73 条第 1 款责令限期改正触发分支的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem correctionOrder_iff (n r : FactStatus) :
    correctionOrder n r = .established ↔ n = .established ∨ r = .established := by
  cases n <;> cases r <;> decide

/-- 第 73 条第 1 款三类措施前提的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem measureAuthority_iff (o e i : FactStatus) :
    measureAuthority o e i = .established ↔
      o = .established ∨ e = .established ∨ i = .established := by
  cases o <;> cases e <;> cases i <;> decide

/-- 第 73 条第 1 款前提与实际选择共同决定某一措施的全称刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem measureDecision_iff (a : FactStatus) (s : MeasureSelection) (m : Measure) :
    measureDecision a s m = .established ↔
      a = .established ∧
        (match m with
          | .restrictOrSuspendPartialBusiness => s.restrictOrSuspendPartialBusiness
          | .stopApprovingNewBusiness => s.stopApprovingNewBusiness
          | .restrictDividendAndRemuneration => s.restrictDividendAndRemuneration
          | .restrictPropertyTransfer => s.restrictPropertyTransfer
          | .replaceOrRestrictResponsiblePersons => s.replaceOrRestrictResponsiblePersons
          | .restrictOwnFundsOrRiskReserve => s.restrictOwnFundsOrRiskReserve
          | .deemResponsiblePersonsUnfit => s.deemResponsiblePersonsUnfit
          | .orderShareholderEquityTransferOrRestrictRights =>
              s.orderShareholderEquityTransferOrRestrictRights) = .established := by
  cases m <;> simp [measureDecision, FactStatus.and_eq_established_iff]

/-- 第 73 条第 2 款的解除审查记录。rectifiedCompliant 表示经过整改后符合
有关法律、行政法规规定以及持续性经营规则要求；verificationCompleted 表示验收
完毕；daysSinceVerification 为验收完毕日后的自然日数，0 表示当日。 -/
@[legal_model] structure ReleaseReview where
  measuresInPlace : FactStatus
  rectifiedCompliant : FactStatus
  verificationCompleted : FactStatus
  daysSinceVerification : Nat
  released : FactStatus

/-- 第 2 款的解除义务触发：已有措施在身，且经过整改符合要求并验收完毕。
本函数严格按原文，不把“调查澄清”或“无需整改”作为触发条件。 -/
@[legal_model] def releaseObligation (r : ReleaseReview) : FactStatus :=
  FactStatus.all [r.measuresInPlace, r.rectifiedCompliant, r.verificationCompleted]

/-- 解除行为是否落在验收完毕之日起三日内；第三日含本数，第四日起不再符合。
本函数只核对期限端点，不判断解除是否已经实际作出。 -/
@[legal_model] def releaseTimely (r : ReleaseReview) : FactStatus :=
  r.released.and (FactStatus.ofBool (r.daysSinceVerification ≤ 3))

/-- 依第 2 款可被评价为合法的解除：解除义务已触发且解除行为在三日内作出。
不满足触发条件而解除，或超过三日才解除，均不能由本函数得到肯定。 -/
@[legal_model] def releaseLawful (r : ReleaseReview) : FactStatus :=
  (releaseObligation r).and (releaseTimely r)

@[legal_model] def releaseObligationBinding : LegalModel (ReleaseReview → FactStatus) :=
  ⟨{ source := art73p2, methods := [.literal]
     conclusion := "解除义务只在已有措施、经过整改符合有关法律、行政法规规定以及持续性经营规则要求并验收完毕时触发。"
     scopeNote := "严格按第 2 款明文，不把调查澄清、无需整改、未违法或措施基础消失自动补入解除条件；这些情形另作候选解释对照。"
     assumptions := ["“经过整改符合”与“验收完毕”分别作为已核定事实；未核定事实保留待定。"]
     externalFacts := ["是否已有监管措施、整改后是否符合要求、验收是否完毕。"] },
    releaseObligation⟩

@[legal_model] def releaseTimelyBinding : LegalModel (ReleaseReview → FactStatus) :=
  ⟨{ source := art73p2, methods := [.literal]
     conclusion := "解除应在验收完毕之日起三日内作出；第三日含本数。"
     scopeNote := "只核对解除期限端点，不判断解除决定的形式、送达或救济。"
     assumptions := ["daysSinceVerification 以验收完毕日为第 0 日，第三日含本数；起算日是否计入另待法学复核。"]
     externalFacts := ["验收完毕日、实际解除日及解除是否已作出。"] },
    releaseTimely⟩

@[legal_model] def releaseLawfulBinding : LegalModel (ReleaseReview → FactStatus) :=
  ⟨{ source := art73p2, methods := [.literal, .systematic]
     supporting := [⟨art73p1, .relatedProvision, "第 2 款解除的是第 1 款所采取的有关措施。"⟩]
     conclusion := "第 2 款评价为合法的解除须同时满足解除义务触发和三日期限。"
     scopeNote := "不把候选解释下的解除路径写成现行规则；调查澄清未整改的退出问题留待法学复核。"
     externalFacts := ["第 2 款触发事实、实际解除日及解除行为。"] },
    releaseLawful⟩

/-- 第 73 条第 2 款解除义务触发条件的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem releaseObligation_iff (r : ReleaseReview) :
    releaseObligation r = .established ↔
      r.measuresInPlace = .established ∧ r.rectifiedCompliant = .established ∧
        r.verificationCompleted = .established := by
  simp [releaseObligation, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第 73 条第 2 款三日期限的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem releaseTimely_iff (r : ReleaseReview) :
    releaseTimely r = .established ↔
      r.released = .established ∧ r.daysSinceVerification ≤ 3 := by
  by_cases h : r.daysSinceVerification ≤ 3 <;>
    simp [releaseTimely, FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

/-- 第 73 条第 2 款触发与期限共同评价的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem releaseLawful_iff (r : ReleaseReview) :
    releaseLawful r = .established ↔
      releaseObligation r = .established ∧ releaseTimely r = .established := by
  rw [releaseLawful, FactStatus.and_eq_established_iff]

/-- 第三日与第四日的端点对照。防误报；不作为缺陷入库；待法学复核。 -/
theorem releaseBoundaries :
    releaseTimely ⟨.established, .negated, .negated, 0, .established⟩ = .established ∧
    releaseTimely ⟨.established, .negated, .negated, 3, .established⟩ = .established ∧
    releaseTimely ⟨.established, .negated, .negated, 4, .established⟩ = .negated ∧
    releaseTimely ⟨.established, .negated, .negated, 3, .negated⟩ = .negated := by decide

/-- 调查澄清但未整改的合成场景。原文第 2 款只读取 ReleaseReview 的整改与验收
事实；本场景另存调查终结、未发现违法、无需整改、申请与批准等事实，供候选解释
并列对照，不把这些事实补入现行解除义务。 -/
@[legal_auxiliary "合成候选场景，非现行法定事实类型；用于并列候选解释对照"]
structure ClearedCase where
  review : ReleaseReview
  investigationClosed : FactStatus
  violationFound : FactStatus
  rectificationNeeded : FactStatus
  releaseApplication : FactStatus
  releaseApproval : FactStatus

/-- 候选解释 A：调查终结、未发现违法且无需整改时，措施基础消失，应当解除。
现行第 2 款未把该路径写入解除触发条件，故仅作候选对照。 -/
@[legal_auxiliary "候选解释对照：调查澄清即解除；非现行第 73 条第 2 款规则"]
def clearedBasisRelease (c : ClearedCase) : FactStatus :=
  FactStatus.all [c.review.measuresInPlace, c.investigationClosed,
    c.violationFound.not, c.rectificationNeeded.not]

/-- 候选解释 B：参照整改解除程序，在监管机构核验后解除。该解释需要本条未
明文的“核验”步骤，故仅作候选对照。 -/
@[legal_auxiliary "候选解释对照：参照整改验收程序解除；非现行第 73 条第 2 款规则"]
def analogyRelease (c : ClearedCase) : FactStatus :=
  FactStatus.all [c.review.measuresInPlace, c.investigationClosed,
    c.violationFound.not, c.review.verificationCompleted]

/-- 候选解释 C：当事人另行申请并经监管机构批准后解除。该路径同样不在第 2 款
明文中，故仅作候选对照。 -/
@[legal_auxiliary "候选解释对照：申请并批准后解除；非现行第 73 条第 2 款规则"]
def applicationRelease (c : ClearedCase) : FactStatus :=
  FactStatus.all [c.review.measuresInPlace, c.investigationClosed,
    c.violationFound.not, c.releaseApplication, c.releaseApproval]

/-- 原文严格读法与候选解释 A 在同案分歧：始终合规、调查澄清、无需整改，
但未经过整改，故严格读法不触发解除，候选 A 则触发。防误报；不作为缺陷入库；待法学复核。 -/
theorem clearedBasis_diverges :
    CnLaw.Interpretation.DisagreeOn (fun _ : ClearedCase => True)
      (fun c => releaseObligation c.review = .established)
      (fun c => clearedBasisRelease c = .established) := by
  refine ⟨⟨⟨.established, .negated, .negated, 1, .negated⟩,
    .established, .negated, .negated, .negated, .negated⟩, trivial, ?_⟩
  right
  exact ⟨by decide, by decide⟩

/-- 原文严格读法与候选解释 B 在同案分歧：验收已完成但未整改，严格读法不触发，
参照验收程序的候选 B 则触发。防误报；不作为缺陷入库；待法学复核。 -/
theorem analogy_diverges :
    CnLaw.Interpretation.DisagreeOn (fun _ : ClearedCase => True)
      (fun c => releaseObligation c.review = .established)
      (fun c => analogyRelease c = .established) := by
  refine ⟨⟨⟨.established, .negated, .established, 1, .negated⟩,
    .established, .negated, .negated, .negated, .negated⟩, trivial, ?_⟩
  right
  exact ⟨by decide, by decide⟩

/-- 原文严格读法与候选解释 C 在同案分歧：当事人已申请并获批准，但未整改，
严格读法不触发，申请批准路径的候选 C 则触发。防误报；不作为缺陷入库；待法学复核。 -/
theorem application_diverges :
    CnLaw.Interpretation.DisagreeOn (fun _ : ClearedCase => True)
      (fun c => releaseObligation c.review = .established)
      (fun c => applicationRelease c = .established) := by
  refine ⟨⟨⟨.established, .negated, .negated, 1, .negated⟩,
    .established, .negated, .negated, .established, .established⟩, trivial, ?_⟩
  right
  exact ⟨by decide, by decide⟩

/-- 第 73 条第 3 款：整改后仍未达到持续性经营规则要求且严重影响正常经营，
监管机构有权撤销部分或全部期货业务许可、关闭部分或全部分支机构。两个效果共用
同一触发，但是否部分、全部及具体范围仍由监管机构裁量。 -/
@[legal_model] def revocationEffects (stillNonCompliant seriousAffect : FactStatus) :
    FactStatus × FactStatus :=
  let trigger := stillNonCompliant.and seriousAffect
  (trigger, trigger)

@[legal_model] def revocationBinding : LegalModel
    (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art73p3, methods := [.literal]
     conclusion := "整改后仍未达到持续性经营规则要求且严重影响正常经营，监管机构有权撤销部分或全部期货业务许可、关闭部分或全部分支机构。"
     scopeNote := "只核对两个法律效果的共同触发，不判断部分或全部的范围、先后顺序、比例原则或救济。"
     externalFacts := ["整改后是否仍未达到持续性经营规则要求、是否严重影响正常经营、许可与分支机构的实际范围。"] },
    revocationEffects⟩

/-- 第 73 条第 3 款两个许可撤销效果的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem revocationEffects_iff (n a : FactStatus) :
    ((revocationEffects n a).1 = .established ↔ n = .established ∧ a = .established) ∧
    ((revocationEffects n a).2 = .established ↔ n = .established ∧ a = .established) := by
  simp [revocationEffects, FactStatus.and_eq_established_iff]

/-- 第 73 条合成对照：前提成立但未选择措施时不得推定已采取；第 2 款不因
调查澄清事实自动触发。防误报；不作为缺陷入库；待法学复核。 -/
theorem article73Examples :
    let s : MeasureSelection :=
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
    measureDecision (measureAuthority .negated .negated .established) s
      .restrictOrSuspendPartialBusiness = .negated ∧
    measureDecision (measureAuthority .negated .negated .established)
      { s with restrictOrSuspendPartialBusiness := .established }
      .restrictOrSuspendPartialBusiness = .established ∧
    releaseObligation ⟨.established, .negated, .undetermined, 2, .negated⟩ = .negated ∧
    releaseLawful ⟨.established, .established, .established, 3, .established⟩ = .established ∧
    releaseLawful ⟨.established, .established, .established, 4, .established⟩ = .negated := by
  decide

/-! ## 第 74 条：停业整顿、托管接管与责任人员措施 -/

@[legal_source] def art74p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 74, "1"⟩
  quotation := "期货经营机构违法经营或者出现重大风险，严重危害期货市场秩序、损害交易者利益的，国务院期货监督管理机构可以对该期货经营机构采取责令停业整顿、指定其他机构托管或者接管等监督管理措施。"

@[legal_source] def art74p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 74, "2"⟩
  quotation := "期货经营机构有前款所列情形，经国务院期货监督管理机构批准，可以对该期货经营机构直接负责的董事、监事、高级管理人员和其他直接责任人员采取以下措施：\n（一）决定并通知出境入境管理机关依法阻止其出境；\n（二）申请司法机关禁止其转移、转让或者以其他方式处分财产，或者在财产上设定其他权利。"

/-- 第 1 款前提：违法经营或者出现重大风险，并且严重危害期货市场秩序、
损害交易者利益。两个后果按原文并列合取；不把“或者”扩张到后果部分。 -/
@[legal_model] def reorganizationTrigger (illegalOperation majorRisk seriousMarketHarm
    traderHarm : FactStatus) : FactStatus :=
  (illegalOperation.or majorRisk).and (seriousMarketHarm.and traderHarm)

/-- 停业整顿、指定托管、接管三类措施共用第 1 款前提，分别记录是否选择。 -/
@[legal_model] def reorganizationMeasures (trigger stopBusiness designatedCustody takeover :
    FactStatus) : FactStatus × FactStatus × FactStatus :=
  (trigger.and stopBusiness, trigger.and designatedCustody, trigger.and takeover)

/-- 第 2 款对责任人员的两项措施：均须有前款情形、监管机构批准、人员属于
直接负责的董事、监事、高级管理人员或其他直接责任人员，并实际选择该措施。 -/
@[legal_model] def personnelMeasures (trigger approval responsiblePerson exitBan propertyFreeze :
    FactStatus) : FactStatus × FactStatus :=
  (FactStatus.all [trigger, approval, responsiblePerson, exitBan],
   FactStatus.all [trigger, approval, responsiblePerson, propertyFreeze])

@[legal_model] def reorganizationBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art74p1, methods := [.literal]
     conclusion := "违法经营或者出现重大风险，并严重危害期货市场秩序、损害交易者利益时，监管机构可以采取停业整顿、指定托管、接管等监管措施。"
     scopeNote := "只核对第 1 款前提，不判断“重大风险”“严重危害”的裁量标准、措施选择或期限。"
     externalFacts := ["违法经营或重大风险事实、对市场秩序和交易者利益的严重危害事实。"] },
    reorganizationTrigger⟩

@[legal_model] def reorganizationMeasuresBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art74p1, methods := [.literal]
     conclusion := "停业整顿、指定托管、接管三类措施分别以第 1 款前提和实际选择为条件。"
     scopeNote := "不把“等”字扩张为任何未列措施，也不判断措施并用、期限或接管机构的具体权限。"
     externalFacts := ["第 1 款前提、监管机构实际选择的措施。"] },
    reorganizationMeasures⟩

@[legal_model] def personnelMeasuresBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art74p2, methods := [.literal, .systematic]
     supporting := [⟨art74p1, .relatedProvision, "第 2 款以第 1 款所列情形为前提。"⟩]
     conclusion := "对直接负责的董事、监事、高级管理人员和其他直接责任人员，经监管机构批准，可以决定阻止出境，或申请司法机关禁止财产处分或设定权利。"
     scopeNote := "只核对两项措施的列明条件，不判断出境入境管理机关或司法机关的实际决定、措施期限或救济。"
     externalFacts := ["第 1 款情形、监管机构批准、人员属于直接负责人员、实际选择出境限制或财产处分禁止申请。"] },
    personnelMeasures⟩

/-- 第 74 条第 1 款前提的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem reorganizationTrigger_iff (i r m t : FactStatus) :
    reorganizationTrigger i r m t = .established ↔
      (i = .established ∨ r = .established) ∧ m = .established ∧ t = .established := by
  cases i <;> cases r <;> cases m <;> cases t <;> decide

/-- 第 74 条第 1 款三类措施条件的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem reorganizationMeasures_iff (t s c k : FactStatus) :
    ((reorganizationMeasures t s c k).1 = .established ↔ t = .established ∧ s = .established) ∧
    ((reorganizationMeasures t s c k).2.1 = .established ↔ t = .established ∧ c = .established) ∧
    ((reorganizationMeasures t s c k).2.2 = .established ↔ t = .established ∧ k = .established) := by
  simp [reorganizationMeasures, FactStatus.and_eq_established_iff]

/-- 第 74 条第 2 款两项责任人员措施条件的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem personnelMeasures_iff (t a p e f : FactStatus) :
    ((personnelMeasures t a p e f).1 = .established ↔
      t = .established ∧ a = .established ∧ p = .established ∧ e = .established) ∧
    ((personnelMeasures t a p e f).2 = .established ↔
      t = .established ∧ a = .established ∧ p = .established ∧ f = .established) := by
  simp [personnelMeasures, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 未获批准时两项责任人员措施均不得成立。防误报；不作为缺陷入库；待法学复核。 -/
theorem personnelMeasures_require_approval (t p e f : FactStatus) :
    (personnelMeasures t .negated p e f).1 = .negated ∧
    (personnelMeasures t .negated p e f).2 = .negated := by
  cases t <;> simp [personnelMeasures, FactStatus.all, FactStatus.and]

/-! ## 第 75 条：股东虚假出资、抽逃出资的改正、股权转让与权利限制 -/

@[legal_source] def art75p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 75, "1"⟩
  quotation := "期货经营机构的股东有虚假出资、抽逃出资行为的，国务院期货监督管理机构应当责令其限期改正，并可责令其转让所持期货经营机构的股权。"

@[legal_source] def art75p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 75, "2"⟩
  quotation := "在股东依照前款规定的要求改正违法行为、转让所持期货经营机构的股权前，国务院期货监督管理机构可以限制其股东权利。"

/-- 虚假出资与抽逃出资并列，任一成立即应责令限期改正。 -/
@[legal_model] def shareholderCorrectionOrder (falseContribution withdrawnContribution :
    FactStatus) : FactStatus :=
  falseContribution.or withdrawnContribution

/-- 责令转让股权是“可以”的附加措施，须已有改正命令并实际决定责令转让。 -/
@[legal_model] def shareholderTransferOrder (correctionTrigger decisionToOrder : FactStatus) :
    FactStatus :=
  correctionTrigger.and decisionToOrder

/-- 在第 1 款要求改正、转让完成前，可以限制股东权利。requiredActsDone 表示
已按第 1 款要求完成改正以及（如已责令）股权转让；未完成时才进入限制窗口。 -/
@[legal_model] def shareholderRightsRestriction (correctionTrigger requiredActsDone :
    FactStatus) : FactStatus :=
  correctionTrigger.and requiredActsDone.not

@[legal_model] def shareholderCorrectionBinding : LegalModel
    (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art75p1, methods := [.literal]
     conclusion := "股东虚假出资或抽逃出资，任一成立即应责令限期改正。"
     scopeNote := "只核对责令改正的触发，不判断出资瑕疵的认定、改正期限或逾期责任。"
     externalFacts := ["股东身份、虚假出资或抽逃出资事实、责令及期限。"] },
    shareholderCorrectionOrder⟩

@[legal_model] def shareholderTransferBinding : LegalModel
    (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art75p1, methods := [.literal]
     conclusion := "责令转让所持股权是改正命令之外的可以选择附加的措施。"
     scopeNote := "不把“可以”写成必须，也不判断转让价格、对象或程序。"
     externalFacts := ["改正命令、监管机构是否决定责令转让股权。"] },
    shareholderTransferOrder⟩

@[legal_model] def shareholderRestrictionBinding : LegalModel
    (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art75p2, methods := [.literal, .systematic]
     supporting := [⟨art75p1, .relatedProvision, "限制股东权利以第 1 款改正、转让要求尚未完成为前提。"⟩]
     conclusion := "在股东按第 1 款要求改正违法行为、转让所持股权前，监管机构可以限制其股东权利。"
     scopeNote := "requiredActsDone 作为整体核定；原文未明确改正与转让两项中仅完成一项时限制是否当然终止，该边界留待法学复核。"
     externalFacts := ["改正命令及要求、股权转让要求、股东是否已完成全部要求行为。"] },
    shareholderRightsRestriction⟩

/-- 第 75 条第 1 款责令改正触发分支的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem shareholderCorrectionOrder_iff (f w : FactStatus) :
    shareholderCorrectionOrder f w = .established ↔
      f = .established ∨ w = .established := by
  cases f <;> cases w <;> decide

/-- 第 75 条第 1 款责令转让股权附加性的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem shareholderTransferOrder_iff (c d : FactStatus) :
    shareholderTransferOrder c d = .established ↔
      c = .established ∧ d = .established :=
  FactStatus.and_eq_established_iff c d

/-- 第 75 条第 2 款限制股东权利条件的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem shareholderRightsRestriction_iff (c d : FactStatus) :
    shareholderRightsRestriction c d = .established ↔
      c = .established ∧ d = .negated := by
  cases c <;> cases d <;> decide

/-- 改正命令成立但要求行为未完成时才可限制；已完成时限制不成立。防误报；不作为缺陷入库；待法学复核。 -/
theorem shareholderRestriction_window :
    shareholderRightsRestriction .established .negated = .established ∧
    shareholderRightsRestriction .established .established = .negated ∧
    shareholderRightsRestriction .negated .negated = .negated ∧
    shareholderRightsRestriction .established .undetermined = .undetermined := by decide

/-! ## 第 76 条：业务许可证注销情形与注销前结清、返还义务 -/

@[legal_source] def art76p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 76, "1"⟩
  quotation := "期货经营机构有下列情形之一的，国务院期货监督管理机构应当依法办理相关业务许可证注销手续：\n（一）营业执照被依法吊销；\n（二）成立后无正当理由超过三个月未开始营业，或者开业后无正当理由停业连续三个月以上；\n（三）主动提出注销申请；\n（四）《中华人民共和国行政许可法》和国务院期货监督管理机构规定应当注销行政许可的其他情形。"

@[legal_source] def art76p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 76, "2"⟩
  quotation := "期货经营机构在注销相关业务许可证前，应当结清相关期货业务，并依法返还交易者的保证金和其他资产。"

/-- 成立后无正当理由超过三个月未开始营业；“超过三个月”以下一个月为单位按
严格大于三个月比较，第三个月末仍未开始营业本身不满足“超过三个月”。 -/
@[legal_model] def noStartGround (months : Nat) (justifiedReason : FactStatus) : FactStatus :=
  (FactStatus.ofBool (3 < months)).and justifiedReason.not

/-- 开业后无正当理由停业连续三个月以上；“三个月以上”含第三个月。 -/
@[legal_model] def suspensionGround (months : Nat) (justifiedReason : FactStatus) : FactStatus :=
  (FactStatus.ofBool (3 ≤ months)).and justifiedReason.not

/-- 第 76 条第 1 款五类事实条件：营业执照被吊销、超过三个月未开业、连续停业
三个月以上、主动申请、其他法定情形。任一成立即应办理注销；两类三个月边界
分别按“超过”和“以上”处理。 -/
@[legal_model] def cancellationGrounds (licenseRevoked : FactStatus)
    (noStartMonths : Nat) (noStartJustified : FactStatus)
    (suspendedMonths : Nat) (suspendedJustified : FactStatus)
    (voluntaryApplication otherStatutory : FactStatus) : FactStatus :=
  licenseRevoked.or
    ((noStartGround noStartMonths noStartJustified).or
      ((suspensionGround suspendedMonths suspendedJustified).or
        (voluntaryApplication.or otherStatutory)))

/-- 注销前须结清相关期货业务并依法返还交易者保证金和其他资产；两项均须成立。 -/
@[legal_model] def settlementDuty (cancellation settledBusiness returnedMarginAndAssets :
    FactStatus) : FactStatus :=
  FactStatus.all [cancellation, settledBusiness, returnedMarginAndAssets]

@[legal_model] def cancellationBinding : LegalModel
    (FactStatus → Nat → FactStatus → Nat → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art76p1, methods := [.literal]
     conclusion := "营业执照被吊销、无正当理由超过三个月未开业、无正当理由连续停业三个月以上、主动申请、其他法定情形，任一成立即应办理业务许可证注销。"
     scopeNote := "只核对五类事实条件及两类三个月的端点，不判断“正当理由”、其他法定情形、注销办理程序或公告。"
     assumptions := ["months 以完整月数计，未满一个月不计；第三个月末与超过三个月的边界按严格大于比较。"]
     externalFacts := ["营业执照吊销、未开业或停业的起止与正当理由、主动申请、其他法定注销情形。"] },
    cancellationGrounds⟩

@[legal_model] def settlementBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art76p2, methods := [.literal]
     conclusion := "注销业务许可证前，应结清相关期货业务并依法返还交易者保证金和其他资产。"
     scopeNote := "只核对注销前的两项义务，不判断结清范围、返还方式、顺序或违反义务的责任。"
     externalFacts := ["注销程序已启动、相关期货业务结清、保证金和其他资产已依法返还。"] },
    settlementDuty⟩

/-- 第 76 条第 1 款超过三个月未开业端点的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem noStartGround_iff (m : Nat) (j : FactStatus) :
    noStartGround m j = .established ↔ 3 < m ∧ j = .negated := by
  by_cases h : 3 < m <;> cases j <;>
    simp [noStartGround, FactStatus.ofBool, FactStatus.and, FactStatus.not, h]

/-- 第 76 条第 1 款连续停业三个月以上端点的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem suspensionGround_iff (m : Nat) (j : FactStatus) :
    suspensionGround m j = .established ↔ 3 ≤ m ∧ j = .negated := by
  by_cases h : 3 ≤ m <;> cases j <;>
    simp [suspensionGround, FactStatus.ofBool, FactStatus.and, FactStatus.not, h]

@[legal_auxiliary "纯 FactStatus 析取分解，仅辅助证明"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 第 76 条第 1 款五类注销情形的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem cancellationGrounds_iff (r : FactStatus) (m₁ : Nat) (j₁ : FactStatus)
    (m₂ : Nat) (j₂ : FactStatus) (v o : FactStatus) :
    cancellationGrounds r m₁ j₁ m₂ j₂ v o = .established ↔
      r = .established ∨ (3 < m₁ ∧ j₁ = .negated) ∨
        (3 ≤ m₂ ∧ j₂ = .negated) ∨ v = .established ∨ o = .established := by
  simp [cancellationGrounds, or_established_iff, noStartGround_iff, suspensionGround_iff]

/-- 第 76 条第 2 款注销前两项义务的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem settlementDuty_iff (c s r : FactStatus) :
    settlementDuty c s r = .established ↔
      c = .established ∧ s = .established ∧ r = .established := by
  simp [settlementDuty, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第 76 条两个三个月端点：超过三个月不含第三个月末，三个月以上含第三个月。防误报；不作为缺陷入库；待法学复核。 -/
theorem cancellationMonthBoundaries :
    noStartGround 3 .negated = .negated ∧
    noStartGround 4 .negated = .established ∧
    suspensionGround 2 .negated = .negated ∧
    suspensionGround 3 .negated = .established ∧
    noStartGround 4 .established = .negated ∧
    suspensionGround 3 .undetermined = .undetermined ∧
    settlementDuty .established .established .negated = .negated := by decide

/-! ## 第 77 条：委托期货服务机构审计或评估 -/

@[legal_source] def art77 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 77, "1"⟩
  quotation := "国务院期货监督管理机构认为必要时，可以委托期货服务机构对期货经营机构的财务状况、内部控制状况、资产价值进行审计或者评估。具体办法由国务院期货监督管理机构会同有关主管部门制定。"

/-- necessary 表示监管机构认为必要；methodSelected 表示已选择审计或者评估；
三项对象至少选择一项，不要求全部。具体办法由监管机构会同有关主管部门制定，
不在本函数内判断。 -/
@[legal_model] def mayEntrustAudit (necessary methodSelected financial internalControl assetValue :
    FactStatus) : FactStatus :=
  necessary.and (methodSelected.and (financial.or (internalControl.or assetValue)))

@[legal_model] def art77Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art77, methods := [.literal]
     conclusion := "监管机构认为必要时，可以委托期货服务机构对财务状况、内部控制状况、资产价值进行审计或评估；须已选择审计或者评估，且三项对象至少一项被选择。"
     scopeNote := "只核对委托审计评估的必要性、审计或评估方法及列明对象，不判断具体办法、服务机构资格、审计评估结论或责任。"
     externalFacts := ["监管机构是否认为必要、是否选择审计或评估、选择的审计评估对象、受托期货服务机构及具体办法。"] },
    mayEntrustAudit⟩

/-- 第 77 条委托审计评估条件与对象选择的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem mayEntrustAudit_iff (n m f i a : FactStatus) :
    mayEntrustAudit n m f i a = .established ↔
      n = .established ∧ m = .established ∧
        (f = .established ∨ i = .established ∨ a = .established) := by
  cases n <;> cases m <;> cases f <;> cases i <;> cases a <;> decide

/-- 无必要性前提时，任何审计评估方法与对象选择均不足以成立委托。防误报；不作为缺陷入库；待法学复核。 -/
theorem mayEntrustAudit_requires_necessity (m f i a : FactStatus) :
    mayEntrustAudit .negated m f i a = .negated := by
  simp [mayEntrustAudit, FactStatus.and]

/-- 未选择审计或者评估方法时，任何对象选择均不足以成立委托。防误报；不作为缺陷入库；待法学复核。 -/
theorem mayEntrustAudit_requires_method (n f i a : FactStatus) :
    mayEntrustAudit n .negated f i a = .negated := by
  cases n <;> simp [mayEntrustAudit, FactStatus.and]

/-! ## 第 112 条：承诺中止调查、终止调查与恢复调查 -/

@[legal_source] def art112p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 112, "1"⟩
  quotation := "国务院期货监督管理机构对涉嫌期货违法的单位或者个人进行调查期间，被调查的当事人书面申请，承诺在国务院期货监督管理机构认可的期限内纠正涉嫌违法行为，赔偿有关交易者损失，消除损害或者不良影响的，国务院期货监督管理机构可以决定中止调查。被调查的当事人履行承诺的，国务院期货监督管理机构可以决定终止调查；被调查的当事人未履行承诺或者有国务院规定的其他情形的，应当恢复调查。具体办法由国务院规定。"

@[legal_source] def art112p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", ArticleId.ordinary 112, "2"⟩
  quotation := "国务院期货监督管理机构中止或者终止调查的，应当按照规定公开相关信息。"

/-- 中止调查的列明条件：调查期间、书面申请、承诺在认可期限内纠正、赔偿损失、
消除损害或不良影响。五项均须成立；是否决定中止仍属监管机构裁量。 -/
@[legal_model] def suspensionDecision (investigating writtenApplication promiseCorrect
    promiseCompensate promiseEliminate : FactStatus) : FactStatus :=
  FactStatus.all [investigating, writtenApplication, promiseCorrect, promiseCompensate,
    promiseEliminate]

/-- 已中止调查且当事人履行承诺时，监管机构可以决定终止调查；本函数只表示
终止决定的条件，不表示必须终止。 -/
@[legal_model] def terminationDecision (suspended performed : FactStatus) : FactStatus :=
  suspended.and performed

/-- 已中止调查且当事人未履行承诺或有国务院规定的其他情形时，应当恢复调查。 -/
@[legal_model] def resumeDuty (suspended unperformed otherStatutory : FactStatus) : FactStatus :=
  suspended.and (unperformed.or otherStatutory)

/-- 中止或者终止调查的，均应按规定公开相关信息；两者任一成立即触发公开义务。 -/
@[legal_model] def art112Disclosure (suspended terminated : FactStatus) : FactStatus :=
  suspended.or terminated

@[legal_model] def suspensionDecisionBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art112p1, methods := [.literal]
     conclusion := "调查期间，当事人书面申请并承诺在认可期限内纠正、赔偿损失、消除损害或不良影响，监管机构可以决定中止调查。"
     scopeNote := "只核对中止调查的列明条件，不判断“认可期限”“有关交易者损失”的具体认定、裁量或具体办法。"
     externalFacts := ["调查正在进行、书面申请、承诺内容与期限、损失赔偿及损害消除事实。"] },
    suspensionDecision⟩

@[legal_model] def terminationBinding : LegalModel
    (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art112p1, methods := [.literal]
     conclusion := "已中止调查且当事人履行承诺，监管机构可以决定终止调查。"
     scopeNote := "只核对终止调查的条件，不把“可以”写成必须，也不判断履行是否充分。"
     externalFacts := ["中止调查决定、当事人实际履行承诺的事实。"] },
    terminationDecision⟩

@[legal_model] def resumeBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art112p1, methods := [.literal]
     conclusion := "已中止调查，当事人未履行承诺或有国务院规定的其他情形，应当恢复调查。"
     scopeNote := "只核对恢复调查的列明条件，不判断“其他情形”的具体范围或恢复后的程序。"
     externalFacts := ["中止调查决定、承诺未履行或国务院规定的其他情形。"] },
    resumeDuty⟩

@[legal_model] def disclosureBinding : LegalModel
    (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art112p2, methods := [.literal]
     conclusion := "中止或者终止调查的，均应按规定公开相关信息。"
     scopeNote := "只核对公开义务的触发，不判断公开内容、方式、期限或例外。"
     externalFacts := ["中止或终止调查的决定及公开规定的具体内容。"] },
    art112Disclosure⟩

/-- 第 112 条第 1 款中止调查五项条件的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem suspensionDecision_iff (i w c m e : FactStatus) :
    suspensionDecision i w c m e = .established ↔
      i = .established ∧ w = .established ∧ c = .established ∧
        m = .established ∧ e = .established := by
  simp [suspensionDecision, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第 112 条第 1 款终止调查条件的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem terminationDecision_iff (s p : FactStatus) :
    terminationDecision s p = .established ↔ s = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff s p

/-- 第 112 条第 1 款恢复调查义务的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem resumeDuty_iff (s u o : FactStatus) :
    resumeDuty s u o = .established ↔
      s = .established ∧ (u = .established ∨ o = .established) := by
  cases s <;> cases u <;> cases o <;> decide

/-- 第 112 条第 2 款公开义务触发的精确刻画：防误报；不作为缺陷入库；待法学复核。 -/
theorem disclosure_iff (s t : FactStatus) :
    art112Disclosure s t = .established ↔
      s = .established ∨ t = .established := by
  cases s <;> cases t <;> decide

/-- 未履行承诺即应恢复调查，不因终止决定缺证而免除恢复义务。防误报；不作为缺陷入库；待法学复核。 -/
theorem resume_on_unperformed (o : FactStatus) :
    resumeDuty .established .established o = .established := by
  cases o <;> decide


/-! ## NormVerify 逐条原文—规则对照投影（第 68、69、70、71、72、73、74、75、76、77、112 条） -/

/-- 第 68、69、70、71、72、73、74、75、76、77、112 条逐条机器核验规范项。 -/
@[legal_model, legal_non_action] inductive FuturesNormClause where
  | art68p1r0
  | art69p1r0
  | art69p2r0
  | art69p3r0
  | art70p1r0
  | art70p1r1
  | art71p1r0
  | art71p1r1
  | art71p2r0
  | art72p1r0
  | art72p2r0
  | art73p1r0
  | art73p1r1
  | art73p2r0
  | art73p3r0
  | art73p1i1TruncItem
  | art73p1i2TruncItem
  | art73p1i3TruncItem
  | art73p1i4TruncItem
  | art73p1i5TruncItem
  | art73p1i6TruncItem
  | art73p1i7TruncItem
  | art73p1i8TruncItem
  | art74p1r0
  | art74p2r0
  | art74p2i1TruncItem
  | art74p2i2TruncItem
  | art75p1r0
  | art75p2r0
  | art76p1r0
  | art76p2r0
  | art76p1i1TruncItem
  | art76p1i2TruncItem
  | art76p1i3TruncItem
  | art76p1i4TruncItem
  | art77p1r0
  | art77p1TruncSeg1
  | art112p1r0
  | art112p1r1
  | art112p1r2
  | art112p1r3
  | art112p2r0
  | art112p1TruncSeg0
  deriving DecidableEq

-- 第 68 条
@[legal_model] def nvart68p1r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 68 "1" "期货经营机构不得违反规定为其股东、实际控制人或者股东、实际控制人的关联人提供融资或者担保，不得违反规定对外担保。").literalModel
    "第 68 条第 1 款/项规范（记录 0）。"
    "仅核对第 68 条第 1 款/项对应规范。"
    [.art68p1r0]

@[legal_model] def nvart68p1r0Mapping : LegalModel.EnumerationMapping nvart68p1r0Model :=
  nvart68p1r0Model.mapSingleExplicit "期货经营机构不得违反规定为其股东、实际控制人或者股东、实际控制人的关联人提供融资或者担保，不得违反规定对外担保" [.art68p1r0]

@[norm_projection] def nvart68p1r0Projection : LegalModel.EnumerationProjection nvart68p1r0Model :=
  nvart68p1r0Mapping.statement .prohibition "期货经营机构"
    (decode := nvart68p1r0Mapping.decodeExact "不得违反规定为其股东、实际控制人或者股东、实际控制人的关联人提供融资或者担保，不得违反规定对外担保" "期货经营机构不得违反规定为其股东、实际控制人或者股东、实际控制人的关联人提供融资或者担保，不得违反规定对外担保")

-- 第 69 条
@[legal_model] def nvart69p1r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 69 "1" "期货经营机构从事期货业务的人员应当正直诚实、品行良好，具备从事期货业务所需的专业能力。").literalModel
    "第 69 条第 1 款/项规范（记录 0）。"
    "仅核对第 69 条第 1 款/项对应规范。"
    [.art69p1r0]

@[legal_model] def nvart69p1r0Mapping : LegalModel.EnumerationMapping nvart69p1r0Model :=
  nvart69p1r0Model.mapSingleExplicit "期货经营机构从事期货业务的人员应当正直诚实、品行良好，具备从事期货业务所需的专业能力" [.art69p1r0]

@[norm_projection] def nvart69p1r0Projection : LegalModel.EnumerationProjection nvart69p1r0Model :=
  nvart69p1r0Mapping.statement .duty "期货经营机构从事期货业务的人员"
    (decode := nvart69p1r0Mapping.decodeExact "应当正直诚实、品行良好，具备从事期货业务所需的专业能力" "期货经营机构从事期货业务的人员应当正直诚实、品行良好，具备从事期货业务所需的专业能力")

@[legal_model] def nvart69p2r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 69 "2" "期货经营机构从事期货业务的人员不得私下接受客户委托从事期货交易。").literalModel
    "第 69 条第 2 款/项规范（记录 0）。"
    "仅核对第 69 条第 2 款/项对应规范。"
    [.art69p2r0]

@[legal_model] def nvart69p2r0Mapping : LegalModel.EnumerationMapping nvart69p2r0Model :=
  nvart69p2r0Model.mapSingleExplicit "期货经营机构从事期货业务的人员不得私下接受客户委托从事期货交易" [.art69p2r0]

@[norm_projection] def nvart69p2r0Projection : LegalModel.EnumerationProjection nvart69p2r0Model :=
  nvart69p2r0Mapping.statement .prohibition "期货经营机构从事期货业务的人员"
    (decode := nvart69p2r0Mapping.decodeExact "不得私下接受客户委托从事期货交易" "期货经营机构从事期货业务的人员不得私下接受客户委托从事期货交易")

@[legal_model] def nvart69p3r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 69 "3" "期货经营机构从事期货业务的人员在从事期货业务活动中，执行所属的期货经营机构的指令或者利用职务违反期货交易规则的，由所属的期货经营机构承担全部责任。").literalModel
    "第 69 条第 3 款/项规范（记录 0）。"
    "仅核对第 69 条第 3 款/项对应规范。"
    [.art69p3r0]

@[legal_model] def nvart69p3r0Mapping : LegalModel.EnumerationMapping nvart69p3r0Model :=
  nvart69p3r0Model.mapSingleExplicit "期货经营机构从事期货业务的人员在从事期货业务活动中，执行所属的期货经营机构的指令或者利用职务违反期货交易规则的，由所属的期货经营机构承担全部责任"
  [.art69p3r0]

@[norm_projection] def nvart69p3r0Projection : LegalModel.EnumerationProjection nvart69p3r0Model :=
  nvart69p3r0Mapping.statement .other "所属的期货经营机构"
    (decode := nvart69p3r0Mapping.decodeExact "承担全部责任" "期货经营机构从事期货业务的人员在从事期货业务活动中，执行所属的期货经营机构的指令或者利用职务违反期货交易规则的，由所属的期货经营机构承担全部责任")
    (prerequisites := ["期货经营机构从事期货业务的人员在从事期货业务活动中，执行所属的期货经营机构的指令或者利用职务违反期货交易规则"])

-- 第 70 条
@[legal_model] def nvart70p1r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 70 "1" "国务院期货监督管理机构应当制定期货经营机构持续性经营规则，对期货经营机构及其分支机构的经营条件、风险管理、内部控制、保证金存管、合规管理、风险监管指标、关联交易等方面作出规定。").literalModel
    "第 70 条第 1 款/项规范（记录 0）。"
    "仅核对第 70 条第 1 款/项对应规范。"
    [.art70p1r0]

@[legal_model] def nvart70p1r0Mapping : LegalModel.EnumerationMapping nvart70p1r0Model :=
  nvart70p1r0Model.mapSingleExplicit "国务院期货监督管理机构应当制定期货经营机构持续性经营规则，对期货经营机构及其分支机构的经营条件、风险管理、内部控制、保证金存管、合规管理、风险监管指标、关联交易等方面作出规定"
  [.art70p1r0]

@[norm_projection] def nvart70p1r0Projection : LegalModel.EnumerationProjection nvart70p1r0Model :=
  nvart70p1r0Mapping.statement .duty "国务院期货监督管理机构"
    (decode := nvart70p1r0Mapping.decodeExact "应当制定期货经营机构持续性经营规则，对期货经营机构及其分支机构的经营条件、风险管理、内部控制、保证金存管、合规管理、风险监管指标、关联交易等方面作出规定" "国务院期货监督管理机构应当制定期货经营机构持续性经营规则，对期货经营机构及其分支机构的经营条件、风险管理、内部控制、保证金存管、合规管理、风险监管指标、关联交易等方面作出规定")

@[legal_model] def nvart70p1r1Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 70 "1" "期货经营机构应当符合持续性经营规则。").literalModel
    "第 70 条第 1 款/项规范（记录 1）。"
    "仅核对第 70 条第 1 款/项对应规范。"
    [.art70p1r1]

@[legal_model] def nvart70p1r1Mapping : LegalModel.EnumerationMapping nvart70p1r1Model :=
  nvart70p1r1Model.mapSingleExplicit "期货经营机构应当符合持续性经营规则" [.art70p1r1]

@[norm_projection] def nvart70p1r1Projection : LegalModel.EnumerationProjection nvart70p1r1Model :=
  nvart70p1r1Mapping.statement .duty "期货经营机构"
    (decode := nvart70p1r1Mapping.decodeExact "应当符合持续性经营规则" "期货经营机构应当符合持续性经营规则")

-- 第 71 条
@[legal_model] def nvart71p1r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 71 "1" "期货经营机构应当按照规定向国务院期货监督管理机构报送业务、财务等经营管理信息和资料。").literalModel
    "第 71 条第 1 款/项规范（记录 0）。"
    "仅核对第 71 条第 1 款/项对应规范。"
    [.art71p1r0]

@[legal_model] def nvart71p1r0Mapping : LegalModel.EnumerationMapping nvart71p1r0Model :=
  nvart71p1r0Model.mapSingleExplicit "期货经营机构应当按照规定向国务院期货监督管理机构报送业务、财务等经营管理信息和资料" [.art71p1r0]

@[norm_projection] def nvart71p1r0Projection : LegalModel.EnumerationProjection nvart71p1r0Model :=
  nvart71p1r0Mapping.statement .duty "期货经营机构"
    (decode := nvart71p1r0Mapping.decodeExact "应当按照规定向国务院期货监督管理机构报送业务、财务等经营管理信息和资料" "期货经营机构应当按照规定向国务院期货监督管理机构报送业务、财务等经营管理信息和资料")

@[legal_model] def nvart71p1r1Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 71 "1" "国务院期货监督管理机构有权要求期货经营机构及其主要股东、实际控制人、其他关联人在指定的期限内提供有关信息、资料。").literalModel
    "第 71 条第 1 款/项规范（记录 1）。"
    "仅核对第 71 条第 1 款/项对应规范。"
    [.art71p1r1]

@[legal_model] def nvart71p1r1Mapping : LegalModel.EnumerationMapping nvart71p1r1Model :=
  nvart71p1r1Model.mapSingleExplicit "国务院期货监督管理机构有权要求期货经营机构及其主要股东、实际控制人、其他关联人在指定的期限内提供有关信息、资料" [.art71p1r1]

@[norm_projection] def nvart71p1r1Projection : LegalModel.EnumerationProjection nvart71p1r1Model :=
  nvart71p1r1Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvart71p1r1Mapping.decodeExact "有权要求期货经营机构及其主要股东、实际控制人、其他关联人在指定的期限内提供有关信息、资料" "国务院期货监督管理机构有权要求期货经营机构及其主要股东、实际控制人、其他关联人在指定的期限内提供有关信息、资料")
    (proceduralTiming := some "指定的期限内")

@[legal_model] def nvart71p2r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 71 "2" "期货经营机构及其主要股东、实际控制人或者其他关联人向国务院期货监督管理机构报送或者提供的信息、资料，应当真实、准确、完整。").literalModel
    "第 71 条第 2 款/项规范（记录 0）。"
    "仅核对第 71 条第 2 款/项对应规范。"
    [.art71p2r0]

@[legal_model] def nvart71p2r0Mapping : LegalModel.EnumerationMapping nvart71p2r0Model :=
  nvart71p2r0Model.mapSingleExplicit "期货经营机构及其主要股东、实际控制人或者其他关联人向国务院期货监督管理机构报送或者提供的信息、资料，应当真实、准确、完整" [.art71p2r0]

@[norm_projection] def nvart71p2r0Projection : LegalModel.EnumerationProjection nvart71p2r0Model :=
  nvart71p2r0Mapping.statement .duty "期货经营机构及其主要股东、实际控制人或者其他关联人"
    (decode := nvart71p2r0Mapping.decodeExact "向国务院期货监督管理机构报送或者提供的信息、资料，应当真实、准确、完整" "期货经营机构及其主要股东、实际控制人或者其他关联人向国务院期货监督管理机构报送或者提供的信息、资料，应当真实、准确、完整")

-- 第 72 条
@[legal_model] def nvart72p1r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 72 "1" "期货经营机构涉及重大诉讼、仲裁，股权被冻结或者用于担保，以及发生其他重大事件时，应当自该事件发生之日起五日内向国务院期货监督管理机构提交书面报告。").literalModel
    "第 72 条第 1 款/项规范（记录 0）。"
    "仅核对第 72 条第 1 款/项对应规范。"
    [.art72p1r0]

@[legal_model] def nvart72p1r0Mapping : LegalModel.EnumerationMapping nvart72p1r0Model :=
  nvart72p1r0Model.mapSingleExplicit "期货经营机构涉及重大诉讼、仲裁，股权被冻结或者用于担保，以及发生其他重大事件时，应当自该事件发生之日起五日内向国务院期货监督管理机构提交书面报告"
  [.art72p1r0]

@[norm_projection] def nvart72p1r0Projection : LegalModel.EnumerationProjection nvart72p1r0Model :=
  nvart72p1r0Mapping.statement .duty "期货经营机构"
    (decode := nvart72p1r0Mapping.decodeExact "应当自该事件发生之日起五日内向国务院期货监督管理机构提交书面报告" "期货经营机构涉及重大诉讼、仲裁，股权被冻结或者用于担保，以及发生其他重大事件时，应当自该事件发生之日起五日内向国务院期货监督管理机构提交书面报告")
    (prerequisites := ["涉及重大诉讼、仲裁，股权被冻结或者用于担保，以及发生其他重大事件"])
    (proceduralTiming := some "自该事件发生之日起五日内")
    (quantityConstraint := some "五日")

@[legal_model] def nvart72p2r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 72 "2" "期货经营机构的控股股东或者实际控制人应当配合期货经营机构履行前款规定的义务。").literalModel
    "第 72 条第 2 款/项规范（记录 0）。"
    "仅核对第 72 条第 2 款/项对应规范。"
    [.art72p2r0]

@[legal_model] def nvart72p2r0Mapping : LegalModel.EnumerationMapping nvart72p2r0Model :=
  nvart72p2r0Model.mapSingleExplicit "期货经营机构的控股股东或者实际控制人应当配合期货经营机构履行前款规定的义务" [.art72p2r0]

@[norm_projection] def nvart72p2r0Projection : LegalModel.EnumerationProjection nvart72p2r0Model :=
  nvart72p2r0Mapping.statement .duty "期货经营机构的控股股东或者实际控制人"
    (decode := nvart72p2r0Mapping.decodeExact "应当配合期货经营机构履行前款规定的义务" "期货经营机构的控股股东或者实际控制人应当配合期货经营机构履行前款规定的义务")

-- 第 73 条
@[legal_model] def nvart73p1r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 73 "1" "期货经营机构不符合持续性经营规则或者出现经营风险的，国务院期货监督管理机构应当责令其限期改正；").literalModel
    "第 73 条第 1 款/项规范（记录 0）。"
    "仅核对第 73 条第 1 款/项对应规范。"
    [.art73p1r0]

@[legal_model] def nvart73p1r0Mapping : LegalModel.EnumerationMapping nvart73p1r0Model :=
  nvart73p1r0Model.mapSingleExplicit "期货经营机构不符合持续性经营规则或者出现经营风险的，国务院期货监督管理机构应当责令其限期改正" [.art73p1r0]

@[norm_projection] def nvart73p1r0Projection : LegalModel.EnumerationProjection nvart73p1r0Model :=
  nvart73p1r0Mapping.statement .duty "国务院期货监督管理机构"
    (decode := nvart73p1r0Mapping.decodeExact "责令期货经营机构限期改正" "期货经营机构不符合持续性经营规则或者出现经营风险的，国务院期货监督管理机构应当责令其限期改正")
    (prerequisites := ["期货经营机构不符合持续性经营规则或者出现经营风险"])

@[legal_model] def nvart73p1r1Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 73 "1" "期货经营机构逾期未改正的，或者其行为严重危及该期货经营机构的稳健运行、损害交易者合法权益的，或者涉嫌严重违法违规正在被国务院期货监督管理机构调查的，国务院期货监督管理机构可以区别情形，对其采取下列措施：").literalModel
    "第 73 条第 1 款/项规范（记录 1）。"
    "仅核对第 73 条第 1 款/项对应规范。"
    [.art73p1r1]

@[legal_model] def nvart73p1r1Mapping : LegalModel.EnumerationMapping nvart73p1r1Model :=
  nvart73p1r1Model.mapSingleExplicit "期货经营机构逾期未改正的，或者其行为严重危及该期货经营机构的稳健运行、损害交易者合法权益的，或者涉嫌严重违法违规正在被国务院期货监督管理机构调查的，国务院期货监督管理机构可以区别情形，对其采取下列措施"
  [.art73p1r1]

@[norm_projection] def nvart73p1r1Projection : LegalModel.EnumerationProjection nvart73p1r1Model :=
  nvart73p1r1Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvart73p1r1Mapping.decodeExact "区别情形采取限制业务、停止核准新增业务、限制分配红利、限制转让财产、责令更换人员、限制资金调拨、认定不适当人选、责令转让股权等措施" "期货经营机构逾期未改正的，或者其行为严重危及该期货经营机构的稳健运行、损害交易者合法权益的，或者涉嫌严重违法违规正在被国务院期货监督管理机构调查的，国务院期货监督管理机构可以区别情形，对其采取下列措施")
    (prerequisites := ["期货经营机构逾期未改正", "行为严重危及稳健运行、损害交易者合法权益", "涉嫌严重违法违规正在被调查"])

@[legal_model] def nvart73p2r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 73 "2" "对经过整改符合有关法律、行政法规规定以及持续性经营规则要求的期货经营机构，国务院期货监督管理机构应当自验收完毕之日起三日内解除对其采取的有关措施。").literalModel
    "第 73 条第 2 款/项规范（记录 0）。"
    "仅核对第 73 条第 2 款/项对应规范。"
    [.art73p2r0]

@[legal_model] def nvart73p2r0Mapping : LegalModel.EnumerationMapping nvart73p2r0Model :=
  nvart73p2r0Model.mapSingleExplicit "对经过整改符合有关法律、行政法规规定以及持续性经营规则要求的期货经营机构，国务院期货监督管理机构应当自验收完毕之日起三日内解除对其采取的有关措施"
  [.art73p2r0]

@[norm_projection] def nvart73p2r0Projection : LegalModel.EnumerationProjection nvart73p2r0Model :=
  nvart73p2r0Mapping.statement .duty "国务院期货监督管理机构"
    (decode := nvart73p2r0Mapping.decodeExact "解除对期货经营机构采取的有关措施" "对经过整改符合有关法律、行政法规规定以及持续性经营规则要求的期货经营机构，国务院期货监督管理机构应当自验收完毕之日起三日内解除对其采取的有关措施")
    (prerequisites := ["期货经营机构经过整改符合有关法律、行政法规规定以及持续性经营规则要求"])
    (proceduralTiming := some "自验收完毕之日起三日内")
    (quantityConstraint := some "三日")

@[legal_model] def nvart73p3r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 73 "3" "对经过整改仍未达到持续性经营规则要求，严重影响正常经营的期货经营机构，国务院期货监督管理机构有权撤销其部分或者全部期货业务许可、关闭其部分或者全部分支机构。").literalModel
    "第 73 条第 3 款/项规范（记录 0）。"
    "仅核对第 73 条第 3 款/项对应规范。"
    [.art73p3r0]

@[legal_model] def nvart73p3r0Mapping : LegalModel.EnumerationMapping nvart73p3r0Model :=
  nvart73p3r0Model.mapSingleExplicit "对经过整改仍未达到持续性经营规则要求，严重影响正常经营的期货经营机构，国务院期货监督管理机构有权撤销其部分或者全部期货业务许可、关闭其部分或者全部分支机构"
  [.art73p3r0]

@[norm_projection] def nvart73p3r0Projection : LegalModel.EnumerationProjection nvart73p3r0Model :=
  nvart73p3r0Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvart73p3r0Mapping.decodeExact "撤销部分或者全部期货业务许可、关闭部分或者全部分支机构" "对经过整改仍未达到持续性经营规则要求，严重影响正常经营的期货经营机构，国务院期货监督管理机构有权撤销其部分或者全部期货业务许可、关闭其部分或者全部分支机构")
    (prerequisites := ["期货经营机构经过整改仍未达到持续性经营规则要求，严重影响正常经营"])

@[legal_model] def nvart73p1i1TruncItemModel : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 73 "1.1" "（一）限制或者暂停部分业务；").literalModel
    "第 73 条第 1.1 项上游抽取截断原文的本地完整映射。"
    "仅核对第 73 条第 1.1 项上游抽取截断正文。"
    [.art73p1i1TruncItem]

@[legal_model] def nvart73p1i1TruncItemMapping : LegalModel.EnumerationMapping nvart73p1i1TruncItemModel :=
  nvart73p1i1TruncItemModel.mapSingleExplicit "限制或者暂停部分业务" [.art73p1i1TruncItem]

@[legal_model] def nvart73p1i2TruncItemModel : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 73 "1.2" "（二）停止核准新增业务；").literalModel
    "第 73 条第 1.2 项上游抽取截断原文的本地完整映射。"
    "仅核对第 73 条第 1.2 项上游抽取截断正文。"
    [.art73p1i2TruncItem]

@[legal_model] def nvart73p1i2TruncItemMapping : LegalModel.EnumerationMapping nvart73p1i2TruncItemModel :=
  nvart73p1i2TruncItemModel.mapSingleExplicit "停止核准新增业务" [.art73p1i2TruncItem]

@[legal_model] def nvart73p1i3TruncItemModel : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 73 "1.3" "（三）限制分配红利，限制向董事、监事、高级管理人员支付报酬、提供福利；").literalModel
    "第 73 条第 1.3 项上游抽取截断原文的本地完整映射。"
    "仅核对第 73 条第 1.3 项上游抽取截断正文。"
    [.art73p1i3TruncItem]

@[legal_model] def nvart73p1i3TruncItemMapping : LegalModel.EnumerationMapping nvart73p1i3TruncItemModel :=
  nvart73p1i3TruncItemModel.mapSingleExplicit "限制分配红利，限制向董事、监事、高级管理人员支付报酬、提供福利" [.art73p1i3TruncItem]

@[legal_model] def nvart73p1i4TruncItemModel : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 73 "1.4" "（四）限制转让财产或者在财产上设定其他权利；").literalModel
    "第 73 条第 1.4 项上游抽取截断原文的本地完整映射。"
    "仅核对第 73 条第 1.4 项上游抽取截断正文。"
    [.art73p1i4TruncItem]

@[legal_model] def nvart73p1i4TruncItemMapping : LegalModel.EnumerationMapping nvart73p1i4TruncItemModel :=
  nvart73p1i4TruncItemModel.mapSingleExplicit "限制转让财产或者在财产上设定其他权利" [.art73p1i4TruncItem]

@[legal_model] def nvart73p1i5TruncItemModel : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 73 "1.5" "（五）责令更换董事、监事、高级管理人员或者有关业务部门、分支机构的负责人员，或者限制其权利；").literalModel
    "第 73 条第 1.5 项上游抽取截断原文的本地完整映射。"
    "仅核对第 73 条第 1.5 项上游抽取截断正文。"
    [.art73p1i5TruncItem]

@[legal_model] def nvart73p1i5TruncItemMapping : LegalModel.EnumerationMapping nvart73p1i5TruncItemModel :=
  nvart73p1i5TruncItemModel.mapSingleExplicit "责令更换董事、监事、高级管理人员或者有关业务部门、分支机构的负责人员，或者限制其权利" [.art73p1i5TruncItem]

@[legal_model] def nvart73p1i6TruncItemModel : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 73 "1.6" "（六）限制期货经营机构自有资金或者风险准备金的调拨和使用；").literalModel
    "第 73 条第 1.6 项上游抽取截断原文的本地完整映射。"
    "仅核对第 73 条第 1.6 项上游抽取截断正文。"
    [.art73p1i6TruncItem]

@[legal_model] def nvart73p1i6TruncItemMapping : LegalModel.EnumerationMapping nvart73p1i6TruncItemModel :=
  nvart73p1i6TruncItemModel.mapSingleExplicit "限制期货经营机构自有资金或者风险准备金的调拨和使用" [.art73p1i6TruncItem]

@[legal_model] def nvart73p1i7TruncItemModel : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 73 "1.7" "（七）认定负有责任的董事、监事、高级管理人员为不适当人选；").literalModel
    "第 73 条第 1.7 项上游抽取截断原文的本地完整映射。"
    "仅核对第 73 条第 1.7 项上游抽取截断正文。"
    [.art73p1i7TruncItem]

@[legal_model] def nvart73p1i7TruncItemMapping : LegalModel.EnumerationMapping nvart73p1i7TruncItemModel :=
  nvart73p1i7TruncItemModel.mapSingleExplicit "认定负有责任的董事、监事、高级管理人员为不适当人选" [.art73p1i7TruncItem]

@[legal_model] def nvart73p1i8TruncItemModel : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 73 "1.8" "（八）责令负有责任的股东转让股权，限制负有责任的股东行使股东权利。").literalModel
    "第 73 条第 1.8 项上游抽取截断原文的本地完整映射。"
    "仅核对第 73 条第 1.8 项上游抽取截断正文。"
    [.art73p1i8TruncItem]

@[legal_model] def nvart73p1i8TruncItemMapping : LegalModel.EnumerationMapping nvart73p1i8TruncItemModel :=
  nvart73p1i8TruncItemModel.mapSingleExplicit "责令负有责任的股东转让股权，限制负有责任的股东行使股东权利" [.art73p1i8TruncItem]

-- 第 74 条
@[legal_model] def nvart74p1r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 74 "1" "期货经营机构违法经营或者出现重大风险，严重危害期货市场秩序、损害交易者利益的，国务院期货监督管理机构可以对该期货经营机构采取责令停业整顿、指定其他机构托管或者接管等监督管理措施。").literalModel
    "第 74 条第 1 款/项规范（记录 0）。"
    "仅核对第 74 条第 1 款/项对应规范。"
    [.art74p1r0]

@[legal_model] def nvart74p1r0Mapping : LegalModel.EnumerationMapping nvart74p1r0Model :=
  nvart74p1r0Model.mapSingleExplicit "期货经营机构违法经营或者出现重大风险，严重危害期货市场秩序、损害交易者利益的，国务院期货监督管理机构可以对该期货经营机构采取责令停业整顿、指定其他机构托管或者接管等监督管理措施"
  [.art74p1r0]

@[norm_projection] def nvart74p1r0Projection : LegalModel.EnumerationProjection nvart74p1r0Model :=
  nvart74p1r0Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvart74p1r0Mapping.decodeExact "对期货经营机构采取责令停业整顿、指定其他机构托管或者接管等监督管理措施" "期货经营机构违法经营或者出现重大风险，严重危害期货市场秩序、损害交易者利益的，国务院期货监督管理机构可以对该期货经营机构采取责令停业整顿、指定其他机构托管或者接管等监督管理措施")
    (prerequisites := ["期货经营机构违法经营或者出现重大风险，严重危害期货市场秩序、损害交易者利益"])

@[legal_model] def nvart74p2r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 74 "2" "期货经营机构有前款所列情形，经国务院期货监督管理机构批准，可以对该期货经营机构直接负责的董事、监事、高级管理人员和其他直接责任人员采取以下措施：").literalModel
    "第 74 条第 2 款/项规范（记录 0）。"
    "仅核对第 74 条第 2 款/项对应规范。"
    [.art74p2r0]

@[legal_model] def nvart74p2r0Mapping : LegalModel.EnumerationMapping nvart74p2r0Model :=
  nvart74p2r0Model.mapSingleExplicit "期货经营机构有前款所列情形，经国务院期货监督管理机构批准，可以对该期货经营机构直接负责的董事、监事、高级管理人员和其他直接责任人员采取以下措施"
  [.art74p2r0]

@[norm_projection] def nvart74p2r0Projection : LegalModel.EnumerationProjection nvart74p2r0Model :=
  nvart74p2r0Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvart74p2r0Mapping.decodeExact "对直接负责的董事、监事、高级管理人员和其他直接责任人员采取决定并通知出境入境管理机关依法阻止其出境、申请司法机关禁止其转移、转让或者以其他方式处分财产，或者在财产上设定其他权利的措施" "期货经营机构有前款所列情形，经国务院期货监督管理机构批准，可以对该期货经营机构直接负责的董事、监事、高级管理人员和其他直接责任人员采取以下措施")
    (prerequisites := ["期货经营机构有前款所列情形", "经国务院期货监督管理机构批准"])

@[legal_model] def nvart74p2ItemsModel : LegalModel (List FuturesNormClause) :=
  art74p2.literalModel
    "第 74 条第 2 款列明对直接责任人员可采取的两项措施。"
    "逐项覆盖第 74 条第 2 款第 1 项至第 2 项上游抽取截断正文。"
    [.art74p2i1TruncItem, .art74p2i2TruncItem]

@[legal_model] def nvart74p2ItemsMapping : LegalModel.EnumerationMapping nvart74p2ItemsModel :=
  nvart74p2ItemsModel.mapAtoms [
    ("决定并通知出境入境管理机关依法阻止其出境", .art74p2i1TruncItem),
    ("申请司法机关禁止其转移、转让或者以其他方式处分财产，或者在财产上设定其他权利", .art74p2i2TruncItem)]

-- 第 75 条
@[legal_model] def nvart75p1r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 75 "1" "期货经营机构的股东有虚假出资、抽逃出资行为的，国务院期货监督管理机构应当责令其限期改正，并可责令其转让所持期货经营机构的股权。").literalModel
    "第 75 条第 1 款/项规范（记录 0）。"
    "仅核对第 75 条第 1 款/项对应规范。"
    [.art75p1r0]

@[legal_model] def nvart75p1r0Mapping : LegalModel.EnumerationMapping nvart75p1r0Model :=
  nvart75p1r0Model.mapSingleExplicit "期货经营机构的股东有虚假出资、抽逃出资行为的，国务院期货监督管理机构应当责令其限期改正，并可责令其转让所持期货经营机构的股权" [.art75p1r0]

@[norm_projection] def nvart75p1r0Projection : LegalModel.EnumerationProjection nvart75p1r0Model :=
  nvart75p1r0Mapping.statement .duty "国务院期货监督管理机构"
    (decode := nvart75p1r0Mapping.decodeExact "责令股东限期改正，并可责令其转让所持期货经营机构的股权" "期货经营机构的股东有虚假出资、抽逃出资行为的，国务院期货监督管理机构应当责令其限期改正，并可责令其转让所持期货经营机构的股权")
    (prerequisites := ["期货经营机构的股东有虚假出资、抽逃出资行为"])

@[legal_model] def nvart75p2r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 75 "2" "在股东依照前款规定的要求改正违法行为、转让所持期货经营机构的股权前，国务院期货监督管理机构可以限制其股东权利。").literalModel
    "第 75 条第 2 款/项规范（记录 0）。"
    "仅核对第 75 条第 2 款/项对应规范。"
    [.art75p2r0]

@[legal_model] def nvart75p2r0Mapping : LegalModel.EnumerationMapping nvart75p2r0Model :=
  nvart75p2r0Model.mapSingleExplicit "在股东依照前款规定的要求改正违法行为、转让所持期货经营机构的股权前，国务院期货监督管理机构可以限制其股东权利" [.art75p2r0]

@[norm_projection] def nvart75p2r0Projection : LegalModel.EnumerationProjection nvart75p2r0Model :=
  nvart75p2r0Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvart75p2r0Mapping.decodeExact "限制股东权利" "在股东依照前款规定的要求改正违法行为、转让所持期货经营机构的股权前，国务院期货监督管理机构可以限制其股东权利")
    (prerequisites := ["在股东依照前款规定的要求改正违法行为、转让所持期货经营机构的股权前"])

-- 第 76 条
@[legal_model] def nvart76p1r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 76 "1" "期货经营机构有下列情形之一的，国务院期货监督管理机构应当依法办理相关业务许可证注销手续：").literalModel
    "第 76 条第 1 款/项规范（记录 0）。"
    "仅核对第 76 条第 1 款/项对应规范。"
    [.art76p1r0]

@[legal_model] def nvart76p1r0Mapping : LegalModel.EnumerationMapping nvart76p1r0Model :=
  nvart76p1r0Model.mapSingleExplicit "期货经营机构有下列情形之一的，国务院期货监督管理机构应当依法办理相关业务许可证注销手续" [.art76p1r0]

@[norm_projection] def nvart76p1r0Projection : LegalModel.EnumerationProjection nvart76p1r0Model :=
  nvart76p1r0Mapping.statement .duty "国务院期货监督管理机构"
    (decode := nvart76p1r0Mapping.decodeExact "依法办理相关业务许可证注销手续" "期货经营机构有下列情形之一的，国务院期货监督管理机构应当依法办理相关业务许可证注销手续")
    (prerequisites := ["期货经营机构有下列情形之一：营业执照被依法吊销；成立后无正当理由超过三个月未开始营业，或者开业后无正当理由停业连续三个月以上；主动提出注销申请；《中华人民共和国行政许可法》和国务院期货监督管理机构规定应当注销行政许可的其他情形"])

@[legal_model] def nvart76p2r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 76 "2" "期货经营机构在注销相关业务许可证前，应当结清相关期货业务，并依法返还交易者的保证金和其他资产。").literalModel
    "第 76 条第 2 款/项规范（记录 0）。"
    "仅核对第 76 条第 2 款/项对应规范。"
    [.art76p2r0]

@[legal_model] def nvart76p2r0Mapping : LegalModel.EnumerationMapping nvart76p2r0Model :=
  nvart76p2r0Model.mapSingleExplicit "期货经营机构在注销相关业务许可证前，应当结清相关期货业务，并依法返还交易者的保证金和其他资产" [.art76p2r0]

@[norm_projection] def nvart76p2r0Projection : LegalModel.EnumerationProjection nvart76p2r0Model :=
  nvart76p2r0Mapping.statement .duty "期货经营机构"
    (decode := nvart76p2r0Mapping.decodeExact "结清相关期货业务，并依法返还交易者的保证金和其他资产" "期货经营机构在注销相关业务许可证前，应当结清相关期货业务，并依法返还交易者的保证金和其他资产")
    (prerequisites := ["在注销相关业务许可证前"])

@[legal_model] def nvart76p1ItemsModel : LegalModel (List FuturesNormClause) :=
  art76p1.literalModel
    "第 76 条第 1 款列明办理相关业务许可证注销手续的四项情形。"
    "逐项覆盖第 76 条第 1 款第 1 项至第 4 项上游抽取截断正文。"
    [.art76p1i1TruncItem, .art76p1i2TruncItem, .art76p1i3TruncItem, .art76p1i4TruncItem]

@[legal_model] def nvart76p1ItemsMapping : LegalModel.EnumerationMapping nvart76p1ItemsModel :=
  nvart76p1ItemsModel.mapAtoms [
    ("营业执照被依法吊销", .art76p1i1TruncItem),
    ("成立后无正当理由超过三个月未开始营业，或者开业后无正当理由停业连续三个月以上", .art76p1i2TruncItem),
    ("主动提出注销申请", .art76p1i3TruncItem),
    ("《中华人民共和国行政许可法》和国务院期货监督管理机构规定应当注销行政许可的其他情形", .art76p1i4TruncItem)]

-- 第 77 条
@[legal_model] def nvart77p1r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 77 "1" "国务院期货监督管理机构认为必要时，可以委托期货服务机构对期货经营机构的财务状况、内部控制状况、资产价值进行审计或者评估。").literalModel
    "第 77 条第 1 款/项规范（记录 0）。"
    "仅核对第 77 条第 1 款/项对应规范。"
    [.art77p1r0]

@[legal_model] def nvart77p1r0Mapping : LegalModel.EnumerationMapping nvart77p1r0Model :=
  nvart77p1r0Model.mapSingleExplicit "国务院期货监督管理机构认为必要时，可以委托期货服务机构对期货经营机构的财务状况、内部控制状况、资产价值进行审计或者评估" [.art77p1r0]

@[norm_projection] def nvart77p1r0Projection : LegalModel.EnumerationProjection nvart77p1r0Model :=
  nvart77p1r0Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvart77p1r0Mapping.decodeExact "委托期货服务机构对期货经营机构的财务状况、内部控制状况、资产价值进行审计或者评估" "国务院期货监督管理机构认为必要时，可以委托期货服务机构对期货经营机构的财务状况、内部控制状况、资产价值进行审计或者评估")
    (prerequisites := ["认为必要时"])

@[legal_model] def nvart77p1TruncSeg1Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 77 "1" "具体办法由国务院期货监督管理机构会同有关主管部门制定。").literalModel
    "第 77 条第 1 款上游抽取截断片段的本地完整映射。"
    "仅核对第 77 条第 1 款上游抽取截断正文。"
    [.art77p1TruncSeg1]

@[legal_model] def nvart77p1TruncSeg1Mapping : LegalModel.EnumerationMapping nvart77p1TruncSeg1Model :=
  nvart77p1TruncSeg1Model.mapSingleExplicit "具体办法由国务院期货监督管理机构会同有关主管部门制定" [.art77p1TruncSeg1]

-- 第 112 条
@[legal_model] def nvart112p1r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 112 "1" "国务院期货监督管理机构可以决定中止调查。").literalModel
    "第 112 条第 1 款/项规范（记录 0）。"
    "仅核对第 112 条第 1 款/项对应规范。"
    [.art112p1r0]

@[legal_model] def nvart112p1r0Mapping : LegalModel.EnumerationMapping nvart112p1r0Model :=
  nvart112p1r0Model.mapSingleExplicit "国务院期货监督管理机构可以决定中止调查" [.art112p1r0]

@[norm_projection] def nvart112p1r0Projection : LegalModel.EnumerationProjection nvart112p1r0Model :=
  nvart112p1r0Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvart112p1r0Mapping.decodeExact "决定中止调查" "国务院期货监督管理机构可以决定中止调查")
    (prerequisites := ["对涉嫌期货违法的单位或者个人进行调查期间", "被调查的当事人书面申请", "承诺在认可的期限内纠正涉嫌违法行为、赔偿有关交易者损失、消除损害或者不良影响"])

@[legal_model] def nvart112p1r1Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 112 "1" "被调查的当事人履行承诺的，国务院期货监督管理机构可以决定终止调查；").literalModel
    "第 112 条第 1 款/项规范（记录 1）。"
    "仅核对第 112 条第 1 款/项对应规范。"
    [.art112p1r1]

@[legal_model] def nvart112p1r1Mapping : LegalModel.EnumerationMapping nvart112p1r1Model :=
  nvart112p1r1Model.mapSingleExplicit "被调查的当事人履行承诺的，国务院期货监督管理机构可以决定终止调查" [.art112p1r1]

@[norm_projection] def nvart112p1r1Projection : LegalModel.EnumerationProjection nvart112p1r1Model :=
  nvart112p1r1Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvart112p1r1Mapping.decodeExact "决定终止调查" "被调查的当事人履行承诺的，国务院期货监督管理机构可以决定终止调查")
    (prerequisites := ["被调查的当事人履行承诺"])

@[legal_model] def nvart112p1r2Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 112 "1" "被调查的当事人未履行承诺或者有国务院规定的其他情形的，应当恢复调查。").literalModel
    "第 112 条第 1 款/项规范（记录 2）。"
    "仅核对第 112 条第 1 款/项对应规范。"
    [.art112p1r2]

@[legal_model] def nvart112p1r2Mapping : LegalModel.EnumerationMapping nvart112p1r2Model :=
  nvart112p1r2Model.mapSingleExplicit "被调查的当事人未履行承诺或者有国务院规定的其他情形的，应当恢复调查" [.art112p1r2]

@[norm_projection] def nvart112p1r2Projection : LegalModel.EnumerationProjection nvart112p1r2Model :=
  nvart112p1r2Mapping.statement .duty "国务院期货监督管理机构"
    (decode := nvart112p1r2Mapping.decodeExact "恢复调查" "被调查的当事人未履行承诺或者有国务院规定的其他情形的，应当恢复调查")
    (prerequisites := ["被调查的当事人未履行承诺或者有国务院规定的其他情形"])

@[legal_model] def nvart112p1r3Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 112 "1" "具体办法由国务院规定。").literalModel
    "第 112 条第 1 款/项规范（记录 3）。"
    "仅核对第 112 条第 1 款/项对应规范。"
    [.art112p1r3]

@[legal_model] def nvart112p1r3Mapping : LegalModel.EnumerationMapping nvart112p1r3Model :=
  nvart112p1r3Model.mapSingleExplicit "具体办法由国务院规定" [.art112p1r3]

@[norm_projection] def nvart112p1r3Projection : LegalModel.EnumerationProjection nvart112p1r3Model :=
  nvart112p1r3Mapping.statement .other "国务院"
    (decode := nvart112p1r3Mapping.decodeExact "规定具体办法" "具体办法由国务院规定")

@[legal_model] def nvart112p2r0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 112 "2" "国务院期货监督管理机构中止或者终止调查的，应当按照规定公开相关信息。").literalModel
    "第 112 条第 2 款/项规范（记录 0）。"
    "仅核对第 112 条第 2 款/项对应规范。"
    [.art112p2r0]

@[legal_model] def nvart112p2r0Mapping : LegalModel.EnumerationMapping nvart112p2r0Model :=
  nvart112p2r0Model.mapSingleExplicit "国务院期货监督管理机构中止或者终止调查的，应当按照规定公开相关信息" [.art112p2r0]

@[norm_projection] def nvart112p2r0Projection : LegalModel.EnumerationProjection nvart112p2r0Model :=
  nvart112p2r0Mapping.statement .duty "国务院期货监督管理机构"
    (decode := nvart112p2r0Mapping.decodeExact "按照规定公开相关信息" "国务院期货监督管理机构中止或者终止调查的，应当按照规定公开相关信息")
    (prerequisites := ["中止或者终止调查"])

@[legal_model] def nvart112p1TruncSeg0Model : LegalModel (List FuturesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ 112 "1" "国务院期货监督管理机构对涉嫌期货违法的单位或者个人进行调查期间，被调查的当事人书面申请，承诺在国务院期货监督管理机构认可的期限内纠正涉嫌违法行为，赔偿有关交易者损失，消除损害或者不良影响的，").literalModel
    "第 112 条第 1 款上游抽取截断片段的本地完整映射。"
    "仅核对第 112 条第 1 款上游抽取截断正文。"
    [.art112p1TruncSeg0]

@[legal_model] def nvart112p1TruncSeg0Mapping : LegalModel.EnumerationMapping nvart112p1TruncSeg0Model :=
  nvart112p1TruncSeg0Model.mapSingleExplicit "国务院期货监督管理机构对涉嫌期货违法的单位或者个人进行调查期间，被调查的当事人书面申请，承诺在国务院期货监督管理机构认可的期限内纠正涉嫌违法行为，赔偿有关交易者损失，消除损害或者不良影响的"
  [.art112p1TruncSeg0]

end CnLaw.Semantics.FuturesSupervision
