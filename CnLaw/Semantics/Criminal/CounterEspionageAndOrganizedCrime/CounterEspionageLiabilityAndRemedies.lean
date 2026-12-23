import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.CounterEspionageInvestigationAndSafeguards

/-!
# 《中华人民共和国反间谍法》法律责任、涉案财物处置、驱逐出境期限与复议诉讼（第53至71条）

2023-04-26 修订，2023-07-01 施行（全国目录 `cn_08_002`）。
原文逐字核对自全国人大公布的有效文本与仓库固定镜像 `法律/反间谍法`。

本模块建模第五章法律责任（第53至69条）与第六章附则（第70、71条）：
1. 间谍行为刑事追责与个人/单位行政处罚双档精细算术模型（第53、54条，金额统一为整数“分”，拘留为整日），
   严格证出 5 万元与 50 万元阈值处的五倍罚款上限跳变断崖，以及单位双罚制下责任人员罚款基数的双解释分歧；
2. 自首立功减免奖励与境外受胁迫诱骗如实说明不予追究（第55条）；
3. 安全防范四级递进追责、安全控制区域违建、第41条协助义务违约与拒不配合数据调取转致（第56至59条）；
4. 第60条六项妨害行为与第61条涉密/专用间谍器材行政责任，并严格证出三项跨条文文本不对称：
   - 第32条“有关间谍行为”如实提供义务与第60条第（二）项“间谍犯罪行为”罚则口径缺口（附注2017年实施细则第21条对照）；
   - 第52条第2款“依法检举、控告”反打击报复保护与第60条第（六）项罚则漏列检举控告人；
   - 第14、15条约束“任何个人和组织”与第61条仅设警告/拘留、未设罚款所致的组织无罚款可罚不对称；
5. 第62至65条涉案财物处置、法定追缴没收三情形、境外利益全额追缴与上缴国库，以及第62条第（二）（三）项对“非罪+有违法事实+与案有关+不应没收销毁”财物的字面处置空缺（附注行政强制法第28条一般法兜底供复核）；
6. 第66条境外人员限期出境、遣送出境与驱逐出境（采用 `CnLaw.Kernel.TimePeriod` 精确计算十年自然年不准入境期限，含闰日收束），以及第66条第2款“最终决定”与第68条复议前置/15日起诉之间的字面冲突张力；
7. 第67条处罚前告知听证、第69条工作人员违法责任、第70条准用范围与第71条施行日期（2023-07-01）。
-/

namespace CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.CounterEspionageLiabilityAndRemedies
open CnLaw Organization TimePeriod Shared.ActionVocabulary
open CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.CounterEspionageInvestigationAndSafeguards

@[legal_auxiliary "三值判断的适用域保护，主体或前提未核实时保持未决"]
def inScope (domain result : FactStatus) : FactStatus :=
  match domain with
  | .established => result
  | _ => .undetermined

@[legal_auxiliary "三值析取成立的等价展开，供证明复用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的等价展开，供证明复用"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 一、第53、54条：刑事追责与个人/单位阶梯罚款模型及断崖/分歧定理 -/

@[legal_model] def criminalEspionageLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 53, "1"⟩,
        "实施间谍行为，构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "实施间谍行为且构成犯罪的，依法追究刑事责任，不以行政处罚代替。"
     scopeNote := "具体罪名与刑罚幅度依刑法另行核定。"
     externalFacts := ["实施间谍行为、依法构成犯罪。"] },
   fun committedEspionage constitutesCrime => committedEspionage.and constitutesCrime⟩

/-- 第54条第1款（个人）与第3款（单位）法定罚款上下限（精确整数“分”）。
个人分界点为 50,000 元（5,000,000 分），单位分界点为 500,000 元（50,000,000 分）；
“以上”“以下”均按中国成文法惯例包含本数。 -/
@[legal_model] def individualFineRangeFen : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 54, "1"⟩,
        "个人实施间谍行为，尚不构成犯罪的，由国家安全机关予以警告或者处十五日以下行政拘留，单处或者并处五万元以下罚款，违法所得在五万元以上的，单处或者并处违法所得一倍以上五倍以下罚款，并可以由有关部门依法予以处分。"⟩
     methods := [.literal]
     conclusion := "违法所得不足 5 万元时罚款区间为 [0, 5000000] 分；违法所得在 5 万元以上（含 5 万元）时，按违法所得 1 倍至 5 倍计算罚款区间。"
     scopeNote := "返回法定允许的闭区间 [minFen, maxFen]（分）。0 分仅表示条文未设正数下限，不赋予零元罚款独立执行效力。"
     externalFacts := ["经核实的违法所得数额（分）。"] },
   fun illegalGainFen =>
     if illegalGainFen < 5_000_000 then (0, 5_000_000)
     else (illegalGainFen, 5 * illegalGainFen)⟩

@[legal_model] def individualAdminPenaltyValid :
    LegalModel (FactStatus → FactStatus → Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := individualFineRangeFen.reading.source
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_002", "2023-07-01", 54, "2"⟩,
        "明知他人实施间谍行为，为其提供信息、资金、物资、劳务、技术、场所等支持、协助，或者窝藏、包庇，尚不构成犯罪的，依照前款的规定处罚。"⟩,
        .relatedProvision, "第54条第2款对明知提供支持协助或窝藏包庇者准用第1款处罚幅度。"⟩]
     conclusion := "个人实施间谍行为或第2款明知协助窝藏包庇、尚不构成犯罪时，行政拘留不得超过 15 日，罚款须落在对应档位闭区间内。"
     scopeNote := "仅核拘留日数上限与罚款幅度；警告、单处并处选择及有关部门处分另核。"
     externalFacts := ["个人实施间谍行为或第2款行为、尚不构成犯罪、拟处拘留日数、违法所得（分）与拟处罚款（分）。"] },
   fun qualifiesAct notCrime detentionDays illegalGainFen fineFen =>
     let (lo, hi) := individualFineRangeFen.expected illegalGainFen
     inScope (qualifiesAct.and notCrime)
       (.ofBool (decide (detentionDays ≤ 15 ∧ lo ≤ fineFen ∧ fineFen ≤ hi)))⟩

@[legal_model] def unitFineRangeFen : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 54, "3"⟩,
        "单位有前两款行为的，由国家安全机关予以警告，单处或者并处五十万元以下罚款，违法所得在五十万元以上的，单处或者并处违法所得一倍以上五倍以下罚款，并对直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_002", "2023-07-01", 54, "4"⟩,
        "国家安全机关根据相关单位、人员违法情节和后果，可以建议有关主管部门依法责令停止从事相关业务、提供相关服务或者责令停产停业、吊销有关证照、撤销登记。有关主管部门应当将作出行政处理的情况及时反馈国家安全机关。"⟩,
        .relatedProvision, "第54条第4款规定资质与停产停业行政处理建议及反馈义务。"⟩]
     conclusion := "单位违法所得不足 50 万元时罚款区间为 [0, 50000000] 分；在 50 万元以上（含 50 万元）时按 1 倍至 5 倍计算。"
     scopeNote := "单位不适用行政拘留，须对直接负责的主管人员和其他直接责任人员另依第1款双罚。"
     externalFacts := ["经核实的单位违法所得数额（分）。"] },
   fun unitGainFen =>
     if unitGainFen < 50_000_000 then (0, 50_000_000)
     else (unitGainFen, 5 * unitGainFen)⟩

/-- 第54条第3款单位双罚制下，直接负责的主管人员和其他直接责任人员“依照第一款的规定处罚”时的违法所得计罚基数两种竞争解释。 -/
@[legal_model, legal_non_action] inductive DualPenaltyGainBasis where
  | personalGainOnly
  | unitGainAttributed
  deriving DecidableEq

@[legal_model] def dualPenaltyGainBases : LegalModel (List DualPenaltyGainBasis) :=
  ⟨{ source := unitFineRangeFen.reading.source
     methods := [.literal, .systematic]
     conclusion := "第54条第3款“依照第一款的规定处罚”存在以责任人员个人违法所得计罚或归责单位违法所得计罚两种法学解释口径，列出供法学复核而不预设采纳。"
     scopeNote := "仅对照直接责任人员罚款档位的计罚基数分歧。" },
   [.personalGainOnly, .unitGainAttributed]⟩

@[legal_model] def dualPenaltyGainBasesMapping :
    LegalModel.EnumerationMapping dualPenaltyGainBases :=
  { entries := [("对直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚",
      [.personalGainOnly, .unitGainAttributed])] }

@[legal_model] def responsiblePersonFineRangeFen :
    LegalModel (DualPenaltyGainBasis → Nat → Nat → Nat × Nat) :=
  ⟨{ source := unitFineRangeFen.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨individualFineRangeFen.reading.source, .relatedProvision, "被转引的第1款个人罚款档位规则。"⟩]
     conclusion := "个人基数读法按个人违法所得套用第1款，单位基数读法按单位违法所得套用第1款。"
     scopeNote := "两种读法均未增删法条文字，呈现文本未明示基数归属所产生的幅度落差。"
     externalFacts := ["单位违法所得（分）与直接责任人员个人实际违法所得（分）。"] },
   fun basis unitGainFen personalGainFen =>
     match basis with
     | .personalGainOnly => individualFineRangeFen.expected personalGainFen
     | .unitGainAttributed => individualFineRangeFen.expected unitGainFen⟩

/-- 第54条五倍上限断崖定理（精确算术见证）：
1. 个人违法所得由 49,999.99 元（4,999,999 分）增加 1 分至 50,000.00 元（5,000,000 分），
   法定罚款上限从 5 万元骤升至 25 万元（+20 万元），法定下限同步由 0 跃升至 5 万元；
2. 单位违法所得由 499,999.99 元增加 1 分至 500,000.00 元，
   法定罚款上限从 50 万元骤升至 250 万元（+200 万元）。 -/
theorem art54_threshold_fivefold_ceiling_cliff :
    individualFineRangeFen.expected 4_999_999 = (0, 5_000_000) ∧
    individualFineRangeFen.expected 5_000_000 = (5_000_000, 25_000_000) ∧
    unitFineRangeFen.expected 49_999_999 = (0, 50_000_000) ∧
    unitFineRangeFen.expected 50_000_000 = (50_000_000, 250_000_000) := by
  decide

/-- 第54条个人与单位罚款区间全称公式定理：对任意自然数违法所得精确锁定低档封顶与高档 1 倍至 5 倍公式及双罚基数分派。 -/
theorem art54_fine_ranges_eq (g u p : Nat) :
    (g < 5_000_000 → individualFineRangeFen.expected g = (0, 5_000_000)) ∧
    (5_000_000 ≤ g → individualFineRangeFen.expected g = (g, 5 * g)) ∧
    (g < 50_000_000 → unitFineRangeFen.expected g = (0, 50_000_000)) ∧
    (50_000_000 ≤ g → unitFineRangeFen.expected g = (g, 5 * g)) ∧
    responsiblePersonFineRangeFen.expected .personalGainOnly u p = individualFineRangeFen.expected p ∧
    responsiblePersonFineRangeFen.expected .unitGainAttributed u p = individualFineRangeFen.expected u := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro h; simp [individualFineRangeFen, h]
  · intro h; have h' : ¬ (g < 5_000_000) := by omega
    simp [individualFineRangeFen, h']
  · intro h; simp [unitFineRangeFen, h]
  · intro h; have h' : ¬ (g < 50_000_000) := by omega
    simp [unitFineRangeFen, h']

/-- 第54条第3款单位双罚制基数分歧定理：
当单位违法所得达 60 万元（60,000,000 分）且直接责任人员个人违法所得为 0 分时，
“个人基数读法”给出上限 5 万元 [0, 5,000,000]，而“归责单位基数读法”给出 [60,000,000, 300,000,000]，
两区间严格不相交（后者下限高于前者上限 12 倍）。 -/
theorem art54_dual_penalty_gain_basis_divergence (unitGain : Nat) (hUnit : 5_000_000 < unitGain) :
    (responsiblePersonFineRangeFen.expected .personalGainOnly unitGain 0).2 <
    (responsiblePersonFineRangeFen.expected .unitGainAttributed unitGain 0).1 := by
  have hge : ¬ (unitGain < 5_000_000) := by omega
  simp [responsiblePersonFineRangeFen, individualFineRangeFen, hge]
  omega

theorem art54_individual_bounds_iff (d gain fine : Nat) :
    individualAdminPenaltyValid.expected .established .established d gain fine = .established ↔
      d ≤ 15 ∧
      (gain < 5_000_000 → fine ≤ 5_000_000) ∧
      (5_000_000 ≤ gain → gain ≤ fine ∧ fine ≤ 5 * gain) := by
  have ok (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp only [individualAdminPenaltyValid, individualFineRangeFen, inScope, FactStatus.and]
  split <;> simp only [ok, decide_eq_true_eq] <;> omega

/-! ## 二、第55至59条：从宽免责、重点防范递进追责与行业违约责任 -/

/-- 第55条：自首立功从宽奖励及境外受胁迫诱骗如实说明不予追究。 -/
@[legal_model] structure LeniencyAndExemptionFact where
  committedEspionage : FactStatus
  voluntarySurrender : FactStatus
  meritoriousService : FactStatus
  majorMerit : FactStatus
  coercedOrDeceivedAbroad : FactStatus
  disclosedTimelyToEmbassy : FactStatus
  disclosedTimelyAfterEntryToMss : FactStatus
  showsRepentance : FactStatus

@[legal_model] def espionageLeniencyAndExemption :
    LegalModel (LeniencyAndExemptionFact → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 55, "1"⟩,
        "实施间谍行为，有自首或者立功表现的，可以从轻、减轻或者免除处罚；有重大立功表现的，给予奖励。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_002", "2023-07-01", 55, "2"⟩,
        "在境外受胁迫或者受诱骗参加间谍组织、敌对组织，从事危害中华人民共和国国家安全的活动，及时向中华人民共和国驻外机构如实说明情况，或者入境后直接或者通过所在单位及时向国家安全机关如实说明情况，并有悔改表现的，可以不予追究。"⟩,
        .relatedProvision, "第55条第2款规定境外受胁迫或诱骗并及时如实说明且有悔改表现时的不予追究条件。"⟩]
     conclusion := "分别核对：自首或立功触发可从轻减轻免除处罚、重大立功触发给予奖励、境外受胁迫或诱骗+任一途径及时如实说明+悔改表现共同触发可不予追究。"
     scopeNote := "第2款缺少悔改表现或未及时如实说明时，不满足可以不予追究条件。"
     externalFacts := ["间谍行为、自首、立功、重大立功、境外受胁迫或诱骗、驻外机构或入境后向国家安全机关及时如实说明、悔改表现。"] },
   fun f =>
     (inScope f.committedEspionage (f.voluntarySurrender.or f.meritoriousService),
      inScope f.committedEspionage f.majorMerit,
      FactStatus.all [f.coercedOrDeceivedAbroad,
        f.disclosedTimelyToEmbassy.or f.disclosedTimelyAfterEntryToMss, f.showsRepentance])⟩

theorem art55_leniency_and_exemption_iff (f : LeniencyAndExemptionFact) :
    ((espionageLeniencyAndExemption.expected f).1 = .established ↔
      f.committedEspionage = .established ∧
      (f.voluntarySurrender = .established ∨ f.meritoriousService = .established)) ∧
    ((espionageLeniencyAndExemption.expected f).2.2 = .established ↔
      f.coercedOrDeceivedAbroad = .established ∧
      (f.disclosedTimelyToEmbassy = .established ∨ f.disclosedTimelyAfterEntryToMss = .established) ∧
      f.showsRepentance = .established) := by
  refine ⟨?_, ?_⟩
  · simp only [espionageLeniencyAndExemption, inScope]
    cases f.committedEspionage <;> simp [either]
  · simp [espionageLeniencyAndExemption, FactStatus.all, FactStatus.and_eq_established_iff, either]

/-- 第55条三分量全称等式：独立锁定自首/立功从宽、重大立功奖励及境外受胁迫诱骗不予追究全部三项输出。 -/
theorem art55_leniency_and_exemption_eq (f : LeniencyAndExemptionFact) :
    espionageLeniencyAndExemption.expected f =
      (inScope f.committedEspionage (f.voluntarySurrender.or f.meritoriousService),
       inScope f.committedEspionage f.majorMerit,
       FactStatus.all [f.coercedOrDeceivedAbroad,
         f.disclosedTimelyToEmbassy.or f.disclosedTimelyAfterEntryToMss, f.showsRepentance]) := rfl

/-- 第56至59条：安全防范义务违约、安全控制区域违建、第41条协助违约与拒不配合数据调取。 -/
@[legal_model] structure ComplianceBreachEscalationFact where
  breachedPreventionDuty : FactStatus
  failedToCorrect : FactStatus
  harmOrAdverseImpact : FactStatus
  seriousCircumstances : FactStatus
  violatedArt21Construction : FactStatus
  violatedArt41Support : FactStatus
  refusedDataRetrieval : FactStatus

@[legal_model] def preventionDutyEscalation :
    LegalModel (ComplianceBreachEscalationFact → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 56, "1"⟩,
        "国家机关、人民团体、企业事业组织和其他社会组织未按照本法规定履行反间谍安全防范义务的，国家安全机关可以责令改正；未按照要求改正的，国家安全机关可以约谈相关负责人，必要时可以将约谈情况通报该单位上级主管部门；产生危害后果或者不良影响的，国家安全机关可以予以警告、通报批评；情节严重的，对负有责任的领导人员和直接责任人员，由有关部门依法予以处分。"⟩
     methods := [.literal]
     conclusion := "第56条设置四级递进追责：违约可责令改正；未按要求改正可约谈并必要时通报上级；产生危害后果或不良影响可警告/通报批评；情节严重由有关部门对负责领导与直接责任人员予以处分。"
     scopeNote := "四级触发条件各自分立核定，不要求全部同时具备。"
     externalFacts := ["未履行防范义务、未按要求改正、产生危害后果或不良影响、情节严重。"] },
   fun f =>
     (f.breachedPreventionDuty,
      f.breachedPreventionDuty.and f.failedToCorrect,
      f.breachedPreventionDuty.and f.harmOrAdverseImpact,
      f.breachedPreventionDuty.and f.seriousCircumstances)⟩

@[legal_model] def art57ConstructionBreach :
    LegalModel (ComplianceBreachEscalationFact → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 57, "1"⟩,
        "违反本法第二十一条规定新建、改建、扩建建设项目的，由国家安全机关责令改正，予以警告；拒不改正或者情节严重的，责令停止建设或者使用、暂扣或者吊销许可证件，或者建议有关主管部门依法予以处理。"⟩
     methods := [.literal]
     conclusion := "违反第21条未经许可新建改建扩建的，基础档责令改正并警告；拒不改正或情节严重触发停建停用、暂扣吊销许可证件或建议处理。"
     scopeNote := "第一项为基础档触发，第二项为升级档触发。"
     externalFacts := ["违反第21条新建改建扩建、拒不改正、情节严重。"] },
   fun f =>
     (f.violatedArt21Construction,
      f.violatedArt21Construction.and (f.failedToCorrect.or f.seriousCircumstances))⟩

@[legal_model] def art58SupportBreach :
    LegalModel (ComplianceBreachEscalationFact → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 58, "1"⟩,
        "违反本法第四十一条规定的，由国家安全机关责令改正，予以警告或者通报批评；拒不改正或者情节严重的，由有关主管部门依照相关法律法规予以处罚。"⟩
     methods := [.literal]
     conclusion := "违反第41条物流电信互联网协助义务的，国家安全机关责令改正并警告或通报批评；拒不改正或情节严重时转由有关主管部门处罚。"
     scopeNote := "升级处罚主体为有关主管部门，而非国家安全机关直接罚款。"
     externalFacts := ["违反第41条协助义务、拒不改正、情节严重。"] },
   fun f =>
     (f.violatedArt41Support,
      f.violatedArt41Support.and (f.failedToCorrect.or f.seriousCircumstances))⟩

@[legal_model] def art59DataRetrievalRefusal :
    LegalModel (ComplianceBreachEscalationFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 59, "1"⟩,
        "违反本法规定，拒不配合数据调取的，由国家安全机关依照《中华人民共和国数据安全法》的有关规定予以处罚。"⟩
     methods := [.literal]
     conclusion := "拒不配合数据调取的，由国家安全机关直接转致《数据安全法》有关规定处罚。"
     scopeNote := "具体罚则档位依《数据安全法》相关条款另核。"
     externalFacts := ["违反本法规定拒不配合数据调取。"] },
   fun f => f.refusedDataRetrieval⟩

theorem art56_prevention_escalation_iff (f : ComplianceBreachEscalationFact) :
    (preventionDutyEscalation.expected f).2.2.2 = .established ↔
      f.breachedPreventionDuty = .established ∧ f.seriousCircumstances = .established := by
  simp [preventionDutyEscalation, FactStatus.and_eq_established_iff]

theorem art57_construction_breach_iff (f : ComplianceBreachEscalationFact) :
    (art57ConstructionBreach.expected f).2 = .established ↔
      f.violatedArt21Construction = .established ∧
      (f.failedToCorrect = .established ∨ f.seriousCircumstances = .established) := by
  simp [art57ConstructionBreach, FactStatus.and_eq_established_iff, either]

theorem art58_support_breach_iff (f : ComplianceBreachEscalationFact) :
    (art58SupportBreach.expected f).2 = .established ↔
      f.violatedArt41Support = .established ∧
      (f.failedToCorrect = .established ∨ f.seriousCircumstances = .established) := by
  simp [art58SupportBreach, FactStatus.and_eq_established_iff, either]

theorem art59_data_retrieval_refusal_iff (f : ComplianceBreachEscalationFact) :
    art59DataRetrievalRefusal.expected f = f.refusedDataRetrieval := rfl

/-- 第56至58条全分量全称等式：独立锁定第56条四级递进追责及第57、58条基础档与升级档全部输出。 -/
theorem art56_to_art58_full_components_eq (f : ComplianceBreachEscalationFact) :
    preventionDutyEscalation.expected f =
      (f.breachedPreventionDuty,
       f.breachedPreventionDuty.and f.failedToCorrect,
       f.breachedPreventionDuty.and f.harmOrAdverseImpact,
       f.breachedPreventionDuty.and f.seriousCircumstances) ∧
    art57ConstructionBreach.expected f =
      (f.violatedArt21Construction,
       f.violatedArt21Construction.and (f.failedToCorrect.or f.seriousCircumstances)) ∧
    art58SupportBreach.expected f =
      (f.violatedArt41Support,
       f.violatedArt41Support.and (f.failedToCorrect.or f.seriousCircumstances)) :=
  ⟨rfl, rfl, rfl⟩

/-! ## 三、第60、61条：六项妨害行为、涉密与专用间谍器材处罚及三项跨条不对称定理 -/

/-- 第60条：六项妨害反间谍工作违法行为类别。 -/
@[legal_model, legal_non_action] inductive Art60Offense where
  | leakCounterespionageSecret
  | refuseEvidenceOnEspionageCrime
  | obstructLawfulMission
  | hideDisposeRestrainedProperty
  | concealEspionageProperty
  | retaliateAgainstSupporterOrAssistant
  deriving DecidableEq

@[legal_model] def art60Offenses : LegalModel (List Art60Offense) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 60, "1"⟩,
        "违反本法规定，有下列行为之一，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由国家安全机关予以警告或者处十日以下行政拘留，可以并处三万元以下罚款：\n（一）泄露有关反间谍工作的国家秘密；\n（二）明知他人有间谍犯罪行为，在国家安全机关向其调查有关情况、收集有关证据时，拒绝提供；\n（三）故意阻碍国家安全机关依法执行任务；\n（四）隐藏、转移、变卖、损毁国家安全机关依法查封、扣押、冻结的财物；\n（五）明知是间谍行为的涉案财物而窝藏、转移、收购、代为销售或者以其他方法掩饰、隐瞒；\n（六）对依法支持、协助国家安全机关工作的个人和组织进行打击报复。"⟩
     methods := [.literal]
     conclusion := "第60条详列六项违法行为，尚不构成犯罪时可处警告或 10 日以下行政拘留，并可并处 3 万元以下罚款。"
     scopeNote := "第（二）项字面限定为明知他人有“间谍犯罪行为”；第（六）项字面仅列“依法支持、协助国家安全机关工作的个人和组织”，未列第52条第2款中的检举控告人。" },
   [.leakCounterespionageSecret, .refuseEvidenceOnEspionageCrime, .obstructLawfulMission,
    .hideDisposeRestrainedProperty, .concealEspionageProperty, .retaliateAgainstSupporterOrAssistant]⟩

@[legal_model] def art60OffensesMapping : LegalModel.EnumerationMapping art60Offenses :=
  { entries := [
      ("泄露有关反间谍工作的国家秘密", [.leakCounterespionageSecret]),
      ("明知他人有间谍犯罪行为", [.refuseEvidenceOnEspionageCrime]),
      ("故意阻碍国家安全机关依法执行任务", [.obstructLawfulMission]),
      ("隐藏、转移、变卖、损毁", [.hideDisposeRestrainedProperty]),
      ("明知是间谍行为的涉案财物", [.concealEspionageProperty]),
      ("对依法支持、协助国家安全机关工作的个人和组织进行打击报复", [.retaliateAgainstSupporterOrAssistant])] }

/-- 第60条罚则检查（拘留上限 10 日，可选并处罚款上限 3,000,000 分）。 -/
@[legal_model] def art60AdminPenaltyValid :
    LegalModel (Art60Offense → FactStatus → FactStatus → Nat → Nat → FactStatus) :=
  ⟨{ source := art60Offenses.reading.source
     methods := [.literal]
     conclusion := "属于第60条六项之一且尚不构成犯罪的，行政拘留不得超过 10 日，可选并处罚款不得超过 3 万元（3,000,000 分）。"
     scopeNote := "罚款为“可以并处”，故 0 分（不并处罚款）亦合法。"
     externalFacts := ["落入第60条对应项、尚不构成犯罪、拟处拘留日数与罚款额（分）。"] },
   fun off actProven notCrime detentionDays fineFen =>
     inScope (FactStatus.all [.ofBool (decide (off ∈ art60Offenses.expected)), actProven, notCrime])
       (.ofBool (decide (detentionDays ≤ 10 ∧ fineFen ≤ 3_000_000)))⟩

/-- 第60条第（二）项对拒不提供证据行为的字面适用前提（要求“间谍犯罪行为”而非一般间谍行为）。 -/
@[legal_model] def art60Item2LiteralApplies :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art60Offenses.reading.source
     methods := [.literal]
     supporting := [⟨truthfulEvidenceProvision.reading.source, .relatedProvision,
        "第32条如实提供证据义务适用于全部“有关间谍行为”，不限于“间谍犯罪行为”。"⟩]
     conclusion := "第60条第（二）项字面仅在行为人明知他人有“间谍犯罪行为”且拒绝提供时适用。"
     scopeNote := "附注：2017年《反间谍法实施细则》第21条曾就2014年旧法第29条作“知道他人有间谍行为”的配套细化，但2023年修订后的法律正文第60条第（二）项仍保留“间谍犯罪行为”表述，该衔接差异留供法学复核。"
     externalFacts := ["他人实施的是构成犯罪的间谍行为、行为人明知、在国家安全机关调查收集证据时拒绝提供。"] },
   fun otherCommittedEspionageCrime knowsIt refused =>
     FactStatus.all [otherCommittedEspionageCrime, knowsIt, refused]⟩

/-- 跨条文不对称定理 1（第32条 × 第60条第（二）项）：
当他人实施尚不构成犯罪的行政间谍行为（非间谍犯罪行为），有关人员明知并拒绝向国家安全机关提供证据时，
明确违反第32条如实提供义务，却严格落空第60条第（二）项字面适用条件。 -/
theorem art32_art60_noncriminal_refusal_gap :
    truthfulEvidenceProvision.expected .established .established .negated = .negated ∧
    art60Item2LiteralApplies.expected .negated .established .established = .negated := by
  decide

/-- 第60条第（六）项对打击报复行为的字面适用范围（仅含支持协助者，不含单纯依法检举控告者）。 -/
@[legal_model] def art60Item6LiteralApplies :
    LegalModel (AntiRetaliationSubject → FactStatus → FactStatus) :=
  ⟨{ source := art60Offenses.reading.source
     methods := [.literal]
     supporting := [⟨antiRetaliationSubjects.reading.source, .relatedProvision,
        "第52条第2款同时禁止对支持协助者及依法检举控告者压制和打击报复。"⟩]
     conclusion := "第60条第（六）项字面仅覆盖对支持、协助国家安全机关工作者进行打击报复，未覆盖对依法检举、控告国家安全机关违法行为者进行打击报复。"
     scopeNote := "不排除其他法律（如监察法、刑法报复陷害罪）另行追责，仅刻画本法第52条第2款与第60条第（六）项的字面衔接缺口。"
     externalFacts := ["受害主体类别、是否存在打击报复行为。"] },
   fun role retaliated =>
     match role with
     | .supporterOrAssistant => retaliated
     | .lawfulComplainantOrAccuser => .negated⟩

/-- 跨条文不对称定理 2（第52条第2款 × 第60条第（六）项）：
对依法检举、控告国家安全机关违法行为的个人或组织实施打击报复，明确违反第52条第2款禁令，
却不被第60条第（六）项字面罚则涵盖。 -/
theorem art52_art60_whistleblower_retaliation_asymmetry :
    (complaintAndAntiRetaliation.expected
      ⟨.established, .established, .established, .established, .established,
       .lawfulComplainantOrAccuser, .negated, .established⟩).2 = .negated ∧
    art60Item6LiteralApplies.expected .lawfulComplainantOrAccuser .established = .negated ∧
    art60Item6LiteralApplies.expected .supporterOrAssistant .established = .established := by
  decide

/-- 第61条：非法获取持有国家秘密载体及非法生产销售持有使用专用间谍器材的行政罚则与主体类型。 -/
@[legal_model, legal_non_action] inductive Art61OffenderKind where
  | individual
  | organization
  deriving DecidableEq

@[legal_model] def art61OffenderKinds : LegalModel (List Art61OffenderKind) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 14, "1"⟩,
        "任何个人和组织都不得非法获取、持有属于国家秘密的文件、数据、资料、物品。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_002", "2023-07-01", 15, "1"⟩,
        "任何个人和组织都不得非法生产、销售、持有、使用间谍活动特殊需要的专用间谍器材。专用间谍器材由国务院国家安全主管部门依照国家有关规定确认。"⟩,
        .relatedProvision, "第15条同样约束任何个人和组织。"⟩]
     conclusion := "第14、15条义务主体同等包含个人与组织两类。"
     scopeNote := "用于对照第61条行政罚则对两类主体的可执行处罚种类。" },
   [.individual, .organization]⟩

@[legal_model] def art61OffenderKindsMapping :
    LegalModel.EnumerationMapping art61OffenderKinds :=
  { entries := [("个人", [.individual]), ("组织", [.organization])] }

/-- 第61条罚则核验：返回 `(可否适用行政拘留, 可否适用罚款, 合法拘留上限日数)`。
行政拘留属限制人身自由处罚，依法仅能适用于自然人，不能适用于法人或非法人组织；
第61条原文仅规定“予以警告或者处十日以下行政拘留”，未授权任何罚款。 -/
@[legal_model] def art61SanctionCapabilities :
    LegalModel (Art61OffenderKind → FactStatus → FactStatus → FactStatus × FactStatus × Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 61, "1"⟩,
        "非法获取、持有属于国家秘密的文件、数据、资料、物品，以及非法生产、销售、持有、使用专用间谍器材，尚不构成犯罪的，由国家安全机关予以警告或者处十日以下行政拘留。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨art61OffenderKinds.reading.source, .relatedProvision, "第14、15条对个人和组织同等设禁。"⟩]
     conclusion := "第61条对自然人可处警告或 10 日以下行政拘留、无罚款授权；对组织则既无法适用限制人身自由的行政拘留，亦无罚款授权，仅余警告（另依第63条没收物品/器材）。"
     scopeNote := "此为法条责任配置结构不对称，属立法有意留白抑或衔接缺口留交法学复核。"
     externalFacts := ["行为人类型（个人或组织）、违反第14或第15条事实、尚不构成犯罪。"] },
   fun kind violated notCrime =>
     let scope := violated.and notCrime
     match kind with
     | .individual => (inScope scope .established, inScope scope .negated, 10)
     | .organization => (inScope scope .negated, inScope scope .negated, 0)⟩

/-- 跨条文不对称定理 3（第14、15条 × 第61条）：
组织违反第14条或第15条且尚不构成犯罪时，在第61条下既不可施以行政拘留亦不可施以罚款（与第54条第3款单位高额罚款、第60条可选并处3万元罚款形成鲜明对照）。 -/
theorem art14_art15_art61_organization_no_fine_asymmetry :
    art61SanctionCapabilities.expected .organization .established .established = (.negated, .negated, 0) ∧
    art61SanctionCapabilities.expected .individual .established .established = (.established, .negated, 10) ∧
    art60AdminPenaltyValid.expected .obstructLawfulMission .established .established 10 3_000_000 = .established := by
  decide

/-! ## 四、第62至65条：涉案财物处置、追缴没收三情形、境外利益追缴与上缴国库 -/

/-- 第62条：查封扣押冻结财物的三项法定处置分支。 -/
@[legal_model, legal_non_action] inductive Art62DisposalBranch where
  | criminalProcedureTransfer
  | confiscateOrDestroy
  | releaseAndReturn
  deriving DecidableEq

@[legal_model] def art62DisposalBranches : LegalModel (List Art62DisposalBranch) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 62, "1"⟩,
        "国家安全机关对依照本法查封、扣押、冻结的财物，应当妥善保管，并按照下列情形分别处理：\n（一）涉嫌犯罪的，依照《中华人民共和国刑事诉讼法》等有关法律的规定处理；\n（二）尚不构成犯罪，有违法事实的，对依法应当没收的予以没收，依法应当销毁的予以销毁；\n（三）没有违法事实的，或者与案件无关的，应当解除查封、扣押、冻结，并及时返还相关财物；造成损失的，应当依法予以赔偿。"⟩
     methods := [.literal]
     conclusion := "第62条列明移送刑诉程序、没收/销毁、解除返还三项处置路径。"
     scopeNote := "第（二）（三）项交界处对“尚不构成犯罪、有违法事实、与案件有关、但不属依法应当没收或销毁”的财物未明文规定解除返还。" },
   [.criminalProcedureTransfer, .confiscateOrDestroy, .releaseAndReturn]⟩

@[legal_model] def art62DisposalBranchesMapping :
    LegalModel.EnumerationMapping art62DisposalBranches :=
  { entries := [
      ("依照《中华人民共和国刑事诉讼法》等有关法律的规定处理", [.criminalProcedureTransfer]),
      ("予以没收", [.confiscateOrDestroy]),
      ("解除查封、扣押、冻结，并及时返还相关财物", [.releaseAndReturn])] }

/-- 第63条：应当依法追缴、没收或者采取措施消除隐患的三类涉案财物。 -/
@[legal_model, legal_non_action] inductive Art63ConfiscationGround where
  | illegalGainOrOwnToolForEspionage
  | illegalStateSecretCarrier
  | illegalSpyEquipment
  deriving DecidableEq

@[legal_model] def art63ConfiscationGrounds : LegalModel (List Art63ConfiscationGround) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 63, "1"⟩,
        "涉案财物符合下列情形之一的，应当依法予以追缴、没收，或者采取措施消除隐患：\n（一）违法所得的财物及其孳息、收益，供实施间谍行为所用的本人财物；\n（二）非法获取、持有的属于国家秘密的文件、数据、资料、物品；\n（三）非法生产、销售、持有、使用的专用间谍器材。"⟩
     methods := [.literal]
     conclusion := "第63条三项界定依法应当追缴、没收或消除隐患的涉案财物范围。"
     scopeNote := "不属于此三项且无其他没收销毁依据的涉案财物，在第62条第（二）项下不得没收销毁。" },
   [.illegalGainOrOwnToolForEspionage, .illegalStateSecretCarrier, .illegalSpyEquipment]⟩

@[legal_model] def art63ConfiscationGroundsMapping :
    LegalModel.EnumerationMapping art63ConfiscationGrounds :=
  { entries := [
      ("违法所得的财物及其孳息、收益", [.illegalGainOrOwnToolForEspionage]),
      ("非法获取、持有的属于国家秘密的文件、数据、资料、物品", [.illegalStateSecretCarrier]),
      ("非法生产、销售、持有、使用的专用间谍器材", [.illegalSpyEquipment])] }

@[legal_model] structure RestrainedPropertyFact where
  suspectedCrime : FactStatus
  hasIllegalFact : FactStatus
  relatedToCase : FactStatus
  matchesArt63OrDestroyable : FactStatus
  properlyKept : FactStatus
  lossCaused : FactStatus
  compensated : FactStatus
  obtainedFromSpyOrgByRelatedParty : FactStatus
  recoveredOrConfiscated : FactStatus
  depositedToTreasury : FactStatus

@[legal_model] def art62LiteralPropertyDisposal :
    LegalModel (RestrainedPropertyFact → Option Art62DisposalBranch) :=
  ⟨{ source := art62DisposalBranches.reading.source
     methods := [.literal]
     supporting := [⟨art63ConfiscationGrounds.reading.source, .relatedProvision,
        "第63条界定依法应当追缴、没收或消除隐患的具体涉案财物范围。"⟩]
     conclusion := "忠实按第62条第（一）至（三）项字面分支映射处置结论：涉嫌犯罪移送刑诉；非罪+有违法事实+应没收销毁则没收销毁；非罪且无违法事实或与案无关则解除返还；其余情形（含非罪+有违法事实+与案有关+不应没收销毁）在字面分支中返回 none。"
     scopeNote := "不擅自添加法外解除规则掩盖缺口；《行政强制法》第28条可作一般法兜底对照，留交法学复核。"
     externalFacts := ["是否涉嫌犯罪、是否有违法事实、是否与案件有关、是否属第63条等依法应没收销毁对象。"] },
   fun f =>
     if f.suspectedCrime = .established then some .criminalProcedureTransfer
     else if f.suspectedCrime = .negated then
       if f.hasIllegalFact = .established ∧ f.matchesArt63OrDestroyable = .established then
         some .confiscateOrDestroy
       else if f.hasIllegalFact = .negated ∨ f.relatedToCase = .negated then
         some .releaseAndReturn
       else none
     else none⟩

@[legal_model] def art63MandatoryConfiscation :
    LegalModel (Art63ConfiscationGround → FactStatus → FactStatus) :=
  ⟨{ source := art63ConfiscationGrounds.reading.source
     methods := [.literal]
     conclusion := "涉案财物符合第63条三项法定情形之一即触发依法追缴、没收或采取措施消除隐患义务。"
     scopeNote := "不属于此三项的涉案财物不得援引第63条没收。"
     externalFacts := ["财物所属类别及对应情形核实状态。"] },
   fun g matched => inScope (.ofBool (decide (g ∈ art63ConfiscationGrounds.expected))) matched⟩

@[legal_model] def art64SpyOrgBenefitRecovery : LegalModel (RestrainedPropertyFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 64, "1"⟩,
        "行为人及其近亲属或者其他相关人员，因行为人实施间谍行为从间谍组织及其代理人获取的所有利益，由国家安全机关依法采取追缴、没收等措施。"⟩
     methods := [.literal]
     conclusion := "行为人及其近亲属或其他相关人员因行为人实施间谍行为从间谍组织及其代理人获取的所有利益，均由国家安全机关依法追缴没收。"
     scopeNote := "对象不限于行为人本人名下。"
     externalFacts := ["利益来源关联事实及已采取追缴没收等措施事实。"] },
   fun f => inScope f.obtainedFromSpyOrgByRelatedParty f.recoveredOrConfiscated⟩

@[legal_model] def art65StateTreasuryDeposit : LegalModel (RestrainedPropertyFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 65, "1"⟩,
        "国家安全机关依法收缴的罚款以及没收的财物，一律上缴国库。"⟩
     methods := [.literal]
     conclusion := "国家安全机关依法收缴的罚款与没收的财物一律上缴国库，不得截留坐支。"
     scopeNote := "适用于本法各项罚款与没收财物。"
     externalFacts := ["依法收缴罚款及没收财物上缴国库事实。"] },
   fun f => f.depositedToTreasury⟩

/-- 第62条 × 第63条三值字面处置空缺定理：
当涉案财物经确认为“尚不构成犯罪、有违法事实、与案件有关、但不属于第63条等依法应当没收或销毁对象”时，
第62条第（一）至（三）项字面分支精确返回 `none`。 -/
theorem art62_art63_nonconfiscable_related_property_gap (f : RestrainedPropertyFact)
    (hNoCrime : f.suspectedCrime = .negated) (hIllegal : f.hasIllegalFact = .established)
    (hRel : f.relatedToCase = .established) (hNoConf : f.matchesArt63OrDestroyable = .negated) :
    art62LiteralPropertyDisposal.expected f = none := by
  simp [art62LiteralPropertyDisposal, hNoCrime, hIllegal, hRel, hNoConf]

theorem art63_confiscation_grounds_iff (g : Art63ConfiscationGround) (m : FactStatus) :
    art63MandatoryConfiscation.expected g m = m := by
  cases g <;> rfl

theorem art64_spy_benefit_recovery_iff (f : RestrainedPropertyFact) :
    art64SpyOrgBenefitRecovery.expected f = .established ↔
      f.obtainedFromSpyOrgByRelatedParty = .established ∧ f.recoveredOrConfiscated = .established := by
  simp only [art64SpyOrgBenefitRecovery, inScope]
  cases f.obtainedFromSpyOrgByRelatedParty <;> simp

theorem art65_treasury_deposit_iff (f : RestrainedPropertyFact) :
    art65StateTreasuryDeposit.expected f = f.depositedToTreasury := rfl

/-! ## 五、第66至71条：境外人员驱逐十年自然年禁入、复议前置与字面冲突张力、施行日期 -/

@[legal_model] def foreignDeportationAndExpulsion :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Ymd → FactStatus × TimeOutcome Ymd) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 66, "2"⟩,
        "对违反本法的境外人员，国务院国家安全主管部门决定驱逐出境的，自被驱逐出境之日起十年内不准入境，国务院国家安全主管部门的处罚决定为最终决定。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_002", "2023-07-01", 66, "1"⟩,
        "境外人员违反本法的，国务院国家安全主管部门可以决定限期出境，并决定其不准入境的期限。未在规定期限内离境的，可以遣送出境。"⟩,
        .relatedProvision, "第66条第1款规定限期出境与逾期未离境时的遣送出境。"⟩]
     conclusion := "第一项核对第1款未在规定期限内离境时的遣送出境条件；第二项使用精确公历年（PeriodSpec.years 10，含起始日规则或对应日收束）计算第2款自被驱逐出境之日起十年不准入境届满日，拒绝固定日数近似。"
     scopeNote := "第66条第2款驱逐出境十年禁入自“被驱逐出境之日起”起算，而非决定书作出之日；且国务院国家安全主管部门的处罚决定为最终决定。"
     externalFacts := ["境外人员违反本法、国务院国家安全主管部门决定、限期出境后逾期未离境、实际被驱逐出境公历日期。"] },
   fun foreignViolator centralMss orderedDeparture overdueDeparture expulsionDate =>
     let deportOk := FactStatus.all [foreignViolator, centralMss, orderedDeparture, overdueDeparture]
     let banEnd := computePeriodEnd expulsionDate (.years 10) .excludeStartDay .noRollover (fun _ => .workday)
     (deportOk, banEnd)⟩

/-- 第66条第2款十年自然年精确日历定理：
闰日 2024-02-29 被驱逐出境时，十年自然年不准入境届满日精确收束至 2034-02-28；
平年 2025-07-01 被驱逐出境时，届满日为 2035-07-01；非法日期 fail-closed 返回 `.unknown .invalidDate`。 -/
theorem art66_ten_year_ban_exact_calendar :
    (foreignDeportationAndExpulsion.expected .established .established .established .established
      ⟨2024, 2, 29⟩).2 = .determined ⟨2034, 2, 28⟩ ∧
    (foreignDeportationAndExpulsion.expected .established .established .established .established
      ⟨2025, 7, 1⟩).2 = .determined ⟨2035, 7, 1⟩ ∧
    (foreignDeportationAndExpulsion.expected .established .established .established .established
      ⟨2025, 2, 29⟩).2 = .unknown .invalidDate := by
  decide

/-- 第66条双分量全称等式：同时锁定第1款逾期遣送出境条件与第2款十年自然年禁入届满日计算。 -/
theorem art66_deportation_expulsion_eq (v c o d : FactStatus) (expulsionDate : Ymd) :
    foreignDeportationAndExpulsion.expected v c o d expulsionDate =
      (FactStatus.all [v, c, o, d],
       computePeriodEnd expulsionDate (.years 10) .excludeStartDay .noRollover (fun _ => .workday)) := rfl

/-- 第67条：作出行政处罚决定前的告知与陈述申辩听证权利保障。 -/
@[legal_model] def prePenaltyNoticeAndHearing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 67, "1"⟩,
        "国家安全机关作出行政处罚决定之前，应当告知当事人拟作出的行政处罚内容及事实、理由、依据，以及当事人依法享有的陈述、申辩、要求听证等权利，并依照《中华人民共和国行政处罚法》的有关规定实施。"⟩
     methods := [.literal]
     conclusion := "作出行政处罚决定前，须同时告知拟处罚内容与事实理由依据、告知陈述申辩听证等权利，并依照行政处罚法实施。"
     scopeNote := "缺任一项告知义务即不满足第67条前置程序要求。"
     externalFacts := ["已告知拟处罚内容及事实理由依据、已告知陈述申辩及要求听证权利、依照行政处罚法实施。"] },
   fun informedContentAndBasis informedRights followedApl =>
     FactStatus.all [informedContentAndBasis, informedRights, followedApl]⟩

/-- 第68条：可申请复议的三类具体行政决定。 -/
@[legal_model, legal_non_action] inductive Art68DecisionKind where
  | adminPenalty
  | adminCompulsionMeasure
  | adminLicense
  deriving DecidableEq

@[legal_model] def art68DecisionKinds : LegalModel (List Art68DecisionKind) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 68, "1"⟩,
        "当事人对行政处罚决定、行政强制措施决定、行政许可决定不服的，可以自收到决定书之日起六十日内，依法申请复议；对复议决定不服的，可以自收到复议决定书之日起十五日内，依法向人民法院提起诉讼。"⟩
     methods := [.literal]
     conclusion := "第68条涵盖行政处罚决定、行政强制措施决定与行政许可决定三类，实行复议前置（收到决定书起 60 日内复议，收到复议决定书起 15 日内诉讼）。"
     scopeNote := "第68条原文未设置“本法另有规定的除外”但书，与第66条第2款“最终决定”的字面张力见下项定理。" },
   [.adminPenalty, .adminCompulsionMeasure, .adminLicense]⟩

@[legal_model] def art68DecisionKindsMapping :
    LegalModel.EnumerationMapping art68DecisionKinds :=
  { entries := [
      ("行政处罚决定", [.adminPenalty]),
      ("行政强制措施决定", [.adminCompulsionMeasure]),
      ("行政许可决定", [.adminLicense])] }

/-- 第68条复议前置与法定期限模型：返回 `(60日复议截止日, 15日诉讼截止日, 复议前置下可否起诉)`。
此处 60 日与 15 日为第68条原文直写的日数，使用 `TimePeriod.PeriodSpec.days` 精确公历计算。 -/
@[legal_model] def art68ReviewAndLitigation :
    LegalModel (Art68DecisionKind → Ymd → Option Ymd → FactStatus →
      TimeOutcome Ymd × Option (TimeOutcome Ymd) × FactStatus) :=
  ⟨{ source := art68DecisionKinds.reading.source
     methods := [.literal]
     conclusion := "自收到原决定书之日起 60 日内可申请复议；须经复议并收到复议决定书后，方可自收到复议决定书之日起 15 日内提起行政诉讼，不能跳过复议直接起诉。"
     scopeNote := "日期计算按不计起算日（excludeStartDay）且不含节假日顺延的基础公历日；遇法定节假日顺延由外部结合行政复议法/行政诉讼法与法定节假日表另核。"
     externalFacts := ["决定类型、收到原决定书日期、是否已收到复议决定书及日期、是否不服决定。"] },
   fun kind decisionReceived reviewDecisionReceived dissatisfied =>
     let validKind := FactStatus.ofBool (decide (kind ∈ art68DecisionKinds.expected))
     let reviewDeadline := computePeriodEnd decisionReceived (.days 60) .excludeStartDay .noRollover (fun _ => .workday)
     let suitDeadline := reviewDecisionReceived.map (fun rd =>
       computePeriodEnd rd (.days 15) .excludeStartDay .noRollover (fun _ => .workday))
     let maySue := match reviewDecisionReceived with
       | none => inScope (validKind.and dissatisfied) .negated
       | some rd => inScope (validKind.and dissatisfied) (.ofBool rd.valid)
     (reviewDeadline, suitDeadline, maySue)⟩

/-- 第66条第2款“最终决定”与第68条字面复议权碰撞模型。 -/
@[legal_model] def art66FinalityVsArt68Literal :
    LegalModel (FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := foreignDeportationAndExpulsion.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨art68DecisionKinds.reading.source, .relatedProvision,
        "第68条赋予全部行政处罚决定当事人复议与诉讼权利，条文未加除外但书。"⟩]
     conclusion := "第一项刻画第66条第2款对驱逐出境处罚决定“为最终决定”（排除复议诉讼）的效果；第二项刻画第68条字面无但书下对“行政处罚决定”普遍授予复议权的效果。"
     scopeNote := "实务中通常按特别规定优先于一般规定调和；此处如实证出两条款在纯字面上的直接冲突张力，留交法学复核定性。"
     externalFacts := ["争议决定系国务院国家安全主管部门依据第66条第2款作出的驱逐出境行政处罚决定。"] },
   fun isArt66ExpulsionPenalty =>
     (inScope isArt66ExpulsionPenalty .negated,
      inScope isArt66ExpulsionPenalty .established)⟩

/-- 第66条第2款 × 第68条字面冲突与复议前置定理：
1. 对驱逐出境行政处罚决定，第66条第2款字面否定复议诉讼救济（最终决定），而第68条字面（无除外但书）肯定复议权，二者产生直接字面张力；
2. 对一般行政处罚决定，未经复议直接起诉在第68条复议前置下被否定；收到复议决定书后即触发 15 日诉讼期。 -/
theorem art66_art68_finality_tension_and_reconsideration_first :
    art66FinalityVsArt68Literal.expected .established = (.negated, .established) ∧
    (art68ReviewAndLitigation.expected .adminPenalty ⟨2025, 1, 1⟩ none .established).2.2 = .negated ∧
    (art68ReviewAndLitigation.expected .adminPenalty ⟨2025, 1, 1⟩ (some ⟨2025, 3, 1⟩) .established).1 =
      .determined ⟨2025, 3, 2⟩ ∧
    (art68ReviewAndLitigation.expected .adminPenalty ⟨2025, 1, 1⟩ (some ⟨2025, 3, 1⟩) .established).2.1 =
      some (.determined ⟨2025, 3, 16⟩) ∧
    (art68ReviewAndLitigation.expected .adminPenalty ⟨2025, 1, 1⟩ (some ⟨2025, 3, 1⟩) .established).2.2 =
      .established := by
  decide

/-- 第69、70、71条：国家安全机关工作人员违法责任、非间谍危害国家安全准用与施行日期。 -/
@[legal_model] def staffMisconductLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 69, "1"⟩,
        "国家安全机关工作人员滥用职权、玩忽职守、徇私舞弊，或者有非法拘禁、刑讯逼供、暴力取证、违反规定泄露国家秘密、工作秘密、商业秘密和个人隐私、个人信息等行为，依法予以处分，构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "国家安全机关工作人员有本条所列违法失职或侵权泄密行为的，依法予以处分；构成犯罪的，依法追究刑事责任。"
     scopeNote := "处分与刑事追责分别核定。"
     externalFacts := ["工作人员身份、存在本条所列违法行为、是否构成犯罪。"] },
   fun isMssStaff hasMisconduct constitutesCrime =>
     (inScope isMssStaff hasMisconduct,
      inScope isMssStaff (hasMisconduct.and constitutesCrime))⟩

@[legal_model] def mutatisMutandisApplication :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 70, "1"⟩,
        "国家安全机关依照法律、行政法规和国家有关规定，履行防范、制止和惩治间谍行为以外的危害国家安全行为的职责，适用本法的有关规定。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_002", "2023-07-01", 70, "2"⟩,
        "公安机关在依法履行职责过程中发现、惩治危害国家安全的行为，适用本法的有关规定。"⟩,
        .relatedProvision, "第70条第2款规定公安机关依法履职中发现惩治危害国家安全行为时适用本法有关规定。"⟩]
     conclusion := "第一项核对国家安全机关履职处理间谍行为以外危害国家安全行为的准用；第二项核对公安机关依法履职发现惩治危害国家安全行为的准用。"
     scopeNote := "具体“有关规定”的范围须结合实体职权条款逐项核定。"
     externalFacts := ["国家安全机关履行非间谍国安职责事实、公安机关履职发现惩治危害国安行为事实。"] },
   fun mssNonEspionageDuty policeNatSecDuty => (mssNonEspionageDuty, policeNatSecDuty)⟩

@[legal_model] def effectiveDateInForce : LegalModel (Ymd → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 71, "1"⟩,
        "本法自2023年7月1日起施行。"⟩
     methods := [.literal]
     conclusion := "2023年修订《反间谍法》自 2023-07-01（含当日）起施行；无效公历日期返回未决。"
     scopeNote := "仅核对文本施行日边界，不判定个案溯及力或旧法过渡适用。"
     externalFacts := ["待核对的有效公历日期。"] },
   fun d =>
     if !d.valid then .undetermined
     else .ofBool (Ymd.le ⟨2023, 7, 1⟩ d)⟩

theorem art53_criminal_liability_iff (a b : FactStatus) :
    criminalEspionageLiability.expected a b = .established ↔
      a = .established ∧ b = .established := by
  simp [criminalEspionageLiability, FactStatus.and_eq_established_iff]

theorem art67_pre_penalty_notice_iff (a b c : FactStatus) :
    prePenaltyNoticeAndHearing.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp [prePenaltyNoticeAndHearing, FactStatus.all, FactStatus.and_eq_established_iff]

theorem art69_staff_misconduct_iff (a b c : FactStatus) :
    (staffMisconductLiability.expected a b c).2 = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp only [staffMisconductLiability, inScope]
  cases a <;> simp [FactStatus.and_eq_established_iff]

theorem art70_mutatis_mutandis_iff (a b : FactStatus) :
    mutatisMutandisApplication.expected a b = (a, b) := rfl

theorem art71_effective_date_boundaries :
    effectiveDateInForce.expected ⟨2023, 6, 30⟩ = .negated ∧
    effectiveDateInForce.expected ⟨2023, 7, 1⟩ = .established ∧
    effectiveDateInForce.expected ⟨2023, 2, 29⟩ = .undetermined := by
  decide

-- 回归检验：核对第53至71条全部19个主法源定位无错位
example :
    [criminalEspionageLiability.reading.source, individualFineRangeFen.reading.source,
     unitFineRangeFen.reading.source, espionageLeniencyAndExemption.reading.source,
     preventionDutyEscalation.reading.source, art57ConstructionBreach.reading.source,
     art58SupportBreach.reading.source, art59DataRetrievalRefusal.reading.source,
     art60Offenses.reading.source, art61SanctionCapabilities.reading.source,
     art62DisposalBranches.reading.source, art63ConfiscationGrounds.reading.source,
     art64SpyOrgBenefitRecovery.reading.source, art65StateTreasuryDeposit.reading.source,
     foreignDeportationAndExpulsion.reading.source, prePenaltyNoticeAndHearing.reading.source,
     art68DecisionKinds.reading.source, staffMisconductLiability.reading.source,
     mutatisMutandisApplication.reading.source, effectiveDateInForce.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(53, "1"), (54, "1"), (54, "3"), (55, "1"), (56, "1"), (57, "1"), (58, "1"),
     (59, "1"), (60, "1"), (61, "1"), (62, "1"), (63, "1"), (64, "1"), (65, "1"),
     (66, "2"), (67, "1"), (68, "1"), (69, "1"), (70, "1"), (71, "1")] := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art53_criminal_liability_negated_iff (a b : FactStatus) :
    criminalEspionageLiability.expected a b = .negated ↔ a = .negated ∨ b = .negated := by
  simp [criminalEspionageLiability, FactStatus.and_eq_negated_iff]

theorem art54_individual_bounds_tristate_iff (q nc : FactStatus) (d gain fine : Nat) :
    (q ≠ .established ∨ nc ≠ .established →
      individualAdminPenaltyValid.expected q nc d gain fine = .undetermined) ∧
    (individualAdminPenaltyValid.expected .established .established d gain fine = .negated ↔
      15 < d ∨ (gain < 5_000_000 ∧ 5_000_000 < fine) ∨
      (5_000_000 ≤ gain ∧ (fine < gain ∨ 5 * gain < fine))) := by
  constructor
  · intro hne
    cases q <;> cases nc <;> simp [individualAdminPenaltyValid, inScope, FactStatus.and] at hne ⊢
  · by_cases hg : gain < 5_000_000
    · simp [individualAdminPenaltyValid, individualFineRangeFen, inScope, FactStatus.and, hg,
        FactStatus.ofBool_eq_negated_iff]
      omega
    · simp [individualAdminPenaltyValid, individualFineRangeFen, inScope, FactStatus.and, hg,
        FactStatus.ofBool_eq_negated_iff]
      omega

theorem art60_admin_penalty_tristate_iff (off : Art60Offense) (a nc : FactStatus) (d fine : Nat) :
    (a ≠ .established ∨ nc ≠ .established →
      art60AdminPenaltyValid.expected off a nc d fine = .undetermined) ∧
    (art60AdminPenaltyValid.expected off .established .established d fine = .established ↔
      d ≤ 10 ∧ fine ≤ 3_000_000) ∧
    (art60AdminPenaltyValid.expected off .established .established d fine = .negated ↔
      10 < d ∨ 3_000_000 < fine) := by
  have hoff : FactStatus.ofBool (decide (off ∈ art60Offenses.expected)) = .established := by
    cases off <;> decide
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases a <;> cases nc <;>
      simp [art60AdminPenaltyValid, inScope, hoff, FactStatus.all, FactStatus.and] at hne ⊢
  · simp [art60AdminPenaltyValid, inScope, hoff, FactStatus.all, FactStatus.and,
      FactStatus.ofBool_eq_established_iff]
  · simp [art60AdminPenaltyValid, inScope, hoff, FactStatus.all, FactStatus.and,
      FactStatus.ofBool_eq_negated_iff]
    omega

theorem art60_item2_literal_tristate_iff (c k r : FactStatus) :
    (art60Item2LiteralApplies.expected c k r = .established ↔
      c = .established ∧ k = .established ∧ r = .established) ∧
    (art60Item2LiteralApplies.expected c k r = .negated ↔
      c = .negated ∨ k = .negated ∨ r = .negated) := by
  simp [art60Item2LiteralApplies, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem art60_item6_literal_eq (role : AntiRetaliationSubject) (r : FactStatus) :
    art60Item6LiteralApplies.expected role r =
      match role with
      | .supporterOrAssistant => r
      | .lawfulComplainantOrAccuser => .negated := by
  cases role <;> rfl

theorem art61_sanction_capabilities_tristate_eq (kind : Art61OffenderKind) (v nc : FactStatus) :
    art61SanctionCapabilities.expected kind v nc =
      match kind with
      | .individual => (inScope (v.and nc) .established, inScope (v.and nc) .negated, 10)
      | .organization => (inScope (v.and nc) .negated, inScope (v.and nc) .negated, 0) := by
  cases kind <;> rfl

theorem art64_spy_benefit_recovery_negated_iff (f : RestrainedPropertyFact) :
    (art64SpyOrgBenefitRecovery.expected f = .negated ↔
      f.obtainedFromSpyOrgByRelatedParty = .established ∧ f.recoveredOrConfiscated = .negated) ∧
    (f.obtainedFromSpyOrgByRelatedParty ≠ .established →
      art64SpyOrgBenefitRecovery.expected f = .undetermined) := by
  constructor
  · cases ho : f.obtainedFromSpyOrgByRelatedParty <;>
      simp [art64SpyOrgBenefitRecovery, inScope, ho]
  · intro hne
    cases ho : f.obtainedFromSpyOrgByRelatedParty
    · exact absurd ho hne
    · simp [art64SpyOrgBenefitRecovery, inScope, ho]
    · simp [art64SpyOrgBenefitRecovery, inScope, ho]

theorem art67_pre_penalty_notice_negated_iff (a b c : FactStatus) :
    prePenaltyNoticeAndHearing.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  simp [prePenaltyNoticeAndHearing, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art68_review_and_litigation_tristate_iff (kind : Art68DecisionKind)
    (dRec : Ymd) (rRec : Option Ymd) (dis : FactStatus) :
    (dis ≠ .established →
      (art68ReviewAndLitigation.expected kind dRec rRec dis).2.2 = .undetermined) ∧
    ((art68ReviewAndLitigation.expected kind dRec rRec .established).2.2 = .established ↔
      ∃ rd, rRec = some rd ∧ rd.valid = true) ∧
    ((art68ReviewAndLitigation.expected kind dRec rRec .established).2.2 = .negated ↔
      rRec = none ∨ ∃ rd, rRec = some rd ∧ rd.valid = false) := by
  have hk : FactStatus.ofBool (decide (kind ∈ art68DecisionKinds.expected)) = .established := by
    cases kind <;> decide
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases dis
    · exact absurd rfl hne
    · cases rRec <;> simp [art68ReviewAndLitigation, inScope, hk, FactStatus.and]
    · cases rRec <;> simp [art68ReviewAndLitigation, inScope, hk, FactStatus.and]
  · cases rRec <;>
      simp [art68ReviewAndLitigation, inScope, hk, FactStatus.and,
        FactStatus.ofBool_eq_established_iff]
  · cases rRec <;>
      simp [art68ReviewAndLitigation, inScope, hk, FactStatus.and,
        FactStatus.ofBool_eq_negated_iff]

theorem art66_finality_vs_art68_tristate_eq (e : FactStatus) :
    art66FinalityVsArt68Literal.expected e =
      match e with
      | .established => (.negated, .established)
      | _ => (.undetermined, .undetermined) := by
  cases e <;> rfl

theorem art69_staff_misconduct_tristate_iff (a b c : FactStatus) :
    (a ≠ .established → staffMisconductLiability.expected a b c = (.undetermined, .undetermined)) ∧
    ((staffMisconductLiability.expected a b c).1 = .established ↔
      a = .established ∧ b = .established) ∧
    ((staffMisconductLiability.expected a b c).1 = .negated ↔
      a = .established ∧ b = .negated) ∧
    ((staffMisconductLiability.expected a b c).2 = .negated ↔
      a = .established ∧ (b = .negated ∨ c = .negated)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne
    cases a
    · exact absurd rfl hne
    · rfl
    · rfl
  · cases a <;> simp [staffMisconductLiability, inScope]
  · cases a <;> simp [staffMisconductLiability, inScope]
  · cases a <;> simp [staffMisconductLiability, inScope, FactStatus.and_eq_negated_iff]

theorem art71_effective_date_tristate_iff (d : Ymd) :
    (d.valid = false → effectiveDateInForce.expected d = .undetermined) ∧
    (d.valid = true →
      (effectiveDateInForce.expected d = .established ↔ Ymd.le ⟨2023, 7, 1⟩ d = true) ∧
      (effectiveDateInForce.expected d = .negated ↔ Ymd.le ⟨2023, 7, 1⟩ d = false)) := by
  constructor
  · intro hinv
    simp [effectiveDateInForce, hinv]
  · intro hv
    simp [effectiveDateInForce, hv, FactStatus.ofBool_eq_established_iff,
      FactStatus.ofBool_eq_negated_iff]

end CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.CounterEspionageLiabilityAndRemedies
