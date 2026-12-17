import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国银行业监督管理法》准入、风险处置与调查权限
2006 年修正，2007-01-01 起施行。https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=12539

第 17、18、22 条分开审查对象、程序和期限。第 37–41 条检验权限触发，
第 42 条区分调查依据、手续和拒绝事由。各判断只问本条所列条件。
参数 scope 核定主体、对象与同案事实一致性，范围不明、越界或证据矛盾时留待核实。
-/

namespace CnLaw.Semantics.BankingSupervision.Intervention
open CnLaw CnLaw.Organization

@[legal_auxiliary "通用三值输入校验，只有已确认适用且一致的记录才返回计算结果"]
def inScope (scope result : FactStatus) : FactStatus :=
  match scope with
  | .established => result
  | _ => .undetermined

@[legal_auxiliary "把可缺失的比较结果转为三值，未知时不作大小判断"]
def atLeast : Option Ordering → FactStatus
  | none => .undetermined
  | some .lt => .negated
  | some _ => .established

/-- 核对设立申请或股东变更是否触发资金来源、财务状况、资本补充能力和诚信审查。
资本、股份分别与适用规定比例作精确比较。 -/
@[legal_model] def shareholderReview :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Ordering → Option Ordering → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 17 "1"
        "申请设立银行业金融机构，或者银行业金融机构变更持有资本总额或者股份总额达到规定比例以上的股东的，国务院银行业监督管理机构应当对股东的资金来源、财务状况、资本补充能力和诚信状况进行审查。"
     methods := [.literal]
     conclusion := "设立申请独立触发。变更股东时资本或股份达到规定比例即可，以上含相等。"
     scopeNote := "仅核国务院银行业监督管理机构的审查义务，不自行设定比例。"
     externalFacts := ["主体及记录一致性、设立申请、变更股东、两种持有比例与规定比例的比较。"] },
   fun scope formation change capital shares =>
     inScope scope (formation.or (change.and ((atLeast capital).or (atLeast shares))))⟩

theorem shareholder_threshold (c s : Option Ordering) :
    shareholderReview.expected .established .established .negated c s = .established ∧
    (shareholderReview.expected .established .negated .established c s = .established ↔
      c = some .eq ∨ c = some .gt ∨ s = some .eq ∨ s = some .gt) ∧
    (shareholderReview.expected .established .negated .established c s = .negated ↔
      c = some .lt ∧ s = some .lt) := by
  cases c with
  | none => cases s with
    | none => decide
    | some y => cases y <;> decide
  | some x =>
    cases s with
    | none => cases x <;> decide
    | some y => cases x <;> cases y <;> decide

/-- 在业务范围内，按已公布规定核对所需手续。true 表示须批准，false 表示须备案。 -/
@[legal_model] def productProcedure :
    LegalModel (FactStatus → Option Bool → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 18 "1"
        "银行业金融机构业务范围内的业务品种，应当按照规定经国务院银行业监督管理机构审查批准或者备案。需要审查批准或者备案的业务品种，由国务院银行业监督管理机构依照法律、行政法规作出规定并公布。"
     methods := [.literal]
     conclusion := "由公布的规定确定品种所走程序，不能任择已办的一项替代。"
     scopeNote := "限范围内适用单一程序的品种，分类不清或规则冲突时未决。"
     externalFacts := ["机构和品种范围、适用规定、实际获批和备案事实。"] },
   fun scope route approved filed => inScope scope (match route with
     | some true => approved
     | some false => filed
     | none => .undetermined)⟩

theorem filing_cannot_replace_approval (a f : FactStatus) :
    productProcedure.expected .established none a f = .undetermined ∧
    productProcedure.expected .established (some true) .negated f = .negated ∧
    productProcedure.expected .established (some false) a .established = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-- 一次申请的事项类别。单纯备案不作为申请批准输入。 -/
@[legal_model, legal_non_action] inductive Matter where
  | formation | change | termination | businessScope | addedProduct | director | executive
  deriving DecidableEq, Repr

@[legal_model] def formationCases : LegalModel (List Matter) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 22 "1.1"
        "（一）银行业金融机构的设立，自收到申请文件之日起六个月内；"
     methods := [.literal]
     conclusion := "本项申请自收到申请文件之日起六个月内决定。"
     scopeNote := "仅列第1项申请类别，实际收件及期间计算另核。" },
   [.formation]⟩

@[legal_model] def formationCasesMapping : LegalModel.EnumerationMapping formationCases :=
  { entries := [("银行业金融机构的设立", [.formation])] }

@[legal_model] def businessCases : LegalModel (List Matter) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 22 "1.2"
        "（二）银行业金融机构的变更、终止，以及业务范围和增加业务范围内的业务品种，自收到申请文件之日起三个月内；"
     methods := [.literal]
     conclusion := "本项申请自收到申请文件之日起三个月内决定。"
     scopeNote := "仅列第2项申请类别，实际收件及期间计算另核。" },
   [.change, .termination, .businessScope, .addedProduct]⟩

@[legal_model] def businessCasesMapping : LegalModel.EnumerationMapping businessCases :=
  { entries := [("变更", [.change]),
                ("终止", [.termination]),
                ("业务范围", [.businessScope]),
                ("增加业务范围内的业务品种", [.addedProduct])] }

@[legal_model] def officeCases : LegalModel (List Matter) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 22 "1.3"
        "（三）审查董事和高级管理人员的任职资格，自收到申请文件之日起三十日内。"
     methods := [.literal]
     conclusion := "本项申请自收到申请文件之日起三十日内决定。"
     scopeNote := "仅列第3项申请类别，实际收件及期间计算另核。" },
   [.director, .executive]⟩

@[legal_model] def officeCasesMapping : LegalModel.EnumerationMapping officeCases :=
  { entries := [("董事", [.director]),
                ("高级管理人员", [.executive])] }

@[legal_auxiliary "自然数闭上界比较，缺少计量值时不推断是否超限"]
def withinLimit (n : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some x => .ofBool (decide (x ≤ n))

/-- 收件至决定的法定用时。月档输入能涵盖该用时的最小整月数，日档输入计入日数。
返回期限与书面说明手续两项，拒批必须说明理由。 -/
@[legal_model] def decision :
    LegalModel (FactStatus → Matter → Option Nat → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 22 "1"
        "国务院银行业监督管理机构应当在规定的期限，对下列申请事项作出批准或者不批准的书面决定；决定不批准的，应当说明理由："
     methods := [.literal]
     supporting := [⟨formationCases.reading.source, .relatedProvision, "设立期限。"⟩,
       ⟨businessCases.reading.source, .relatedProvision, "变更等期限。"⟩,
       ⟨officeCases.reading.source, .relatedProvision, "任职资格期限。"⟩]
     conclusion := "按申请事项选择含本数的期限。批准与不批准均须书面，只有后者须说明理由。"
     scopeNote := "限国务院银行业监督管理机构已作的决定。月不折日，不推定逾期即批准。"
     externalFacts := ["主体、申请及记录一致性，收件后计入的用时（含起算、顺延及扣除核定），书面、批准、说明理由。"] },
   fun scope matter elapsed written approved reasons =>
     let limit := match matter with
       | .formation => 6
       | .change | .termination | .businessScope | .addedProduct => 3
       | .director | .executive => 30
     (inScope scope (withinLimit limit elapsed), inScope scope (written.and (approved.or reasons)))⟩

theorem decision_limits (m : Matter) (n : Nat) (w a r : FactStatus) :
    ((decision.expected .established m (some n) w a r).1 = .established ↔
      (m ∈ formationCases.expected ∧ n < 7) ∨ (m ∈ businessCases.expected ∧ n < 4) ∨
      (m ∈ officeCases.expected ∧ n < 31)) ∧
    (decision.expected .established m none w a r).1 = .undetermined := by
  cases m <;> simp [decision, inScope, withinLimit, FactStatus.ofBool, formationCases,
    businessCases, officeCases] <;> split <;> simp_all <;> omega

theorem written_refusal (m : Matter) (n : Option Nat) (w r : FactStatus) :
    (decision.expected .established m n w .negated r).2 = .established ↔
      w = .established ∧ r = .established := by
  cases w <;> cases r <;> simp [decision, inScope, FactStatus.and, FactStatus.or]

/-- 两个并列后果按累积或择一理解。参数 true 取累积，false 取择一。 -/
@[legal_auxiliary "按外部选择组合两个三值，具体并列语义分别由各条绑定"]
def combine (both : Bool) (a b : FactStatus) : FactStatus :=
  if both then a.and b else a.or b

/-- 第一个输出为责令限期改正义务，第二个为采取第一款措施的共同权限条件。 -/
@[legal_model] def correction :
    LegalModel (Bool → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 37 "1"
        "银行业金融机构违反审慎经营规则的，国务院银行业监督管理机构或者其省一级派出机构应当责令限期改正；逾期未改正的，或者其行为严重危及该银行业金融机构的稳健运行、损害存款人和其他客户合法权益的，经国务院银行业监督管理机构或者其省一级派出机构负责人批准，可以区别情形，采取下列措施："
     methods := [.literal]
     conclusion := "违反即须责令改正。经批准，逾期未改或达到风险条件均可进入措施阶段。顿号连接的两种后果并列测试累积与择一。"
     scopeNote := "限国务院银行业监督管理机构或其省一级派出机构，不决定具体选哪一项措施。"
     externalFacts := ["主体及记录一致性、违规、经责令后逾期未改、严重危及稳健运行、损害存款人和其他客户合法权益、上述层级负责人批准。"] },
   fun both scope breach overdue danger harm approval =>
     match breach, overdue with
     | .negated, .established => (.undetermined, .undetermined)
     | _, _ => (inScope scope breach,
         inScope scope (breach.and (approval.and (overdue.or (combine both danger harm)))))⟩

theorem overdue_or_urgent (b : Bool) (x y z : FactStatus) :
    correction.expected b .established .established .established x y z = (.established, z) ∧
    correction.expected b .established .established x .established .established z =
      (.established, z) ∧
    correction.expected b .established .established x y z .negated = (.established, .negated) := by
  cases b <;> cases x <;> cases z <;> exact ⟨rfl, rfl, rfl⟩

theorem conflicting_correction (b : Bool) (d h a : FactStatus) :
    correction.expected b .established .negated .established d h a =
      (.undetermined, .undetermined) := by rfl

theorem danger_alone (approval : FactStatus) :
    (correction.expected true .established .established .negated .established .negated approval).2 =
      .negated ∧
    (correction.expected false .established .established .negated .established .negated approval).2 =
      approval := by
  cases approval <;> exact ⟨rfl, rfl⟩

/-- 分别返回整改后报告义务、解除义务和已解除时的时限检验。 -/
@[legal_model] def release :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Option Nat →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 37 "2"
        "银行业金融机构整改后，应当向国务院银行业监督管理机构或者其省一级派出机构提交报告。国务院银行业监督管理机构或者其省一级派出机构经验收，符合有关审慎经营规则的，应当自验收完毕之日起三日内解除对其采取的前款规定的有关措施。"
     methods := [.literal]
     supporting := [⟨correction.reading.source, .relatedProvision, "解除对象限前款有关措施。"⟩]
     conclusion := "整改后须报告。前款措施经验收完毕且合规须解除，三日含本数，报告日不启动三日。"
     scopeNote := "限国务院银行业监督管理机构或其省一级派出机构验收。未核时长不改变解除义务。"
     externalFacts := ["主体和记录一致性、已整改、存在前款措施、验收完毕、符合规则、验收完毕至解除计入日数。"] },
   fun scope corrected imposed finished compliant elapsed =>
     let duty := inScope scope (imposed.and (finished.and compliant))
     (inScope scope corrected, duty, inScope duty (withinLimit 3 elapsed))⟩

theorem release_after_acceptance (r i f c : FactStatus) (n : Nat) :
    ((release.expected .established r i f c (some n)).2.2 = .established ↔
      i = .established ∧ f = .established ∧ c = .established ∧ n < 4) ∧
    (release.expected .established r i f c none).2.2 = .undetermined := by
  change (inScope (i.and (f.and c)) (withinLimit 3 (some n)) = .established ↔ _) ∧
    inScope (i.and (f.and c)) (withinLimit 3 none) = .undetermined
  have h := FactStatus.and_eq_established_iff i (f.and c)
  rw [FactStatus.and_eq_established_iff f c] at h
  rw [← and_assoc (b := c = .established), ← and_assoc, ← h]
  cases i.and (f.and c) <;> simp [inScope, withinLimit, FactStatus.ofBool] <;>
    split <;> simp_all <;> omega

@[legal_model] def takeover :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 38 "1"
        "银行业金融机构已经或者可能发生信用危机，严重影响存款人和其他客户合法权益的，国务院银行业监督管理机构可以依法对该银行业金融机构实行接管或者促成机构重组，接管和机构重组依照有关法律和国务院的规定执行。"
     methods := [.literal]
     conclusion := "已发生或可能发生信用危机，另须严重影响存款人和其他客户合法权益。"
     scopeNote := "仅核国务院银行业监督管理机构接管或促成重组的共同条件，不推断已经接管。"
     externalFacts := ["主体和记录一致性、已发生危机、存在发生风险、严重影响。"] },
   fun scope actual possible impact => inScope scope ((actual.or possible).and impact)⟩

theorem prospective_crisis (a p i : FactStatus) :
    takeover.expected .established a p i = .established ↔
      (a = .established ∨ p = .established) ∧ i = .established := by
  cases a <;> cases p <;> cases i <;> decide

/-- 其他相当情形由外部核实，不把“等”封闭为两个例子。 -/
@[legal_model] def revocation :
    LegalModel (Bool → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 39 "1"
        "银行业金融机构有违法经营、经营管理不善等情形，不予撤销将严重危害金融秩序、损害公众利益的，国务院银行业监督管理机构有权予以撤销。"
     methods := [.literal]
     conclusion := "经营情形与不撤销的预期后果须同时核实。对后果间顿号分别测试累积和择一。"
     scopeNote := "限国务院银行业监督管理机构的撤销权限，不以接管作为必要条件。"
     externalFacts := ["主体和记录一致性、违法经营、经营管理不善、其他相当情形、不撤销将严重危害金融秩序、损害公众利益。"] },
   fun both scope illegal poor other disorder harm =>
     inScope scope (((illegal.or poor).or other).and (combine both disorder harm))⟩

theorem open_revocation (b : Bool) (other : FactStatus) :
    revocation.expected b .established .negated .negated other .established .established = other ∧
    revocation.expected true .established .negated .established other .established .negated = .negated ∧
    revocation.expected false .established .negated .established other .established .negated =
      .established := by
  cases b <;> cases other <;> decide

/-- 第一款的履职要求覆盖其他工作人员，不要求直接责任。 -/
@[legal_model] def service :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 40 "1"
        "银行业金融机构被接管、重组或者被撤销的，国务院银行业监督管理机构有权要求该银行业金融机构的董事、高级管理人员和其他工作人员，按照国务院银行业监督管理机构的要求履行职责。"
     methods := [.literal]
     conclusion := "被接管、重组或被撤销任一事实支持要求履职。"
     scopeNote := "限国务院银行业监督管理机构对该机构董事、高管和其他工作人员。"
     externalFacts := ["主体对象及记录一致性、实际被接管、重组、被撤销。"] },
   fun scope t r w => inScope scope ((t.or r).or w)⟩

/-- 分别输出通知出境管理机关和向司法机关申请财产限制的权限。 -/
@[legal_model] def restraints :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 40 "2"
        "在接管、机构重组或者撤销清算期间，经国务院银行业监督管理机构负责人批准，对直接负责的董事、高级管理人员和其他直接责任人员，可以采取下列措施："
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_035", "2007-01-01"⟩ 40 "2.1"
        "（一）直接负责的董事、高级管理人员和其他直接责任人员出境将对国家利益造成重大损失的，通知出境管理机关依法阻止其出境；", .relatedProvision, "通知阻止出境另需重大损失。"⟩,
       ⟨.inEdition ⟨"cn_05_035", "2007-01-01"⟩ 40 "2.2"
        "（二）申请司法机关禁止其转移、转让财产或者对其财产设定其他权利。", .relatedProvision, "向司法机关申请财产限制。"⟩]
     conclusion := "两项均须处于法定期间、本人直接负责且获中央监管机构负责人批准。仅出境分支另查重大损失。"
     scopeNote := "分别判断通知和申请，不代出境管理机关或司法机关决定。"
     externalFacts := ["主体和记录一致性、接管或机构重组或撤销清算期间、直接责任身份、国务院银行业监督管理机构负责人批准、出境将对国家利益造成重大损失。"] },
   fun scope period direct central loss =>
     let common := period.and (direct.and central)
     (inScope scope (common.and loss), inScope scope common)⟩

theorem personal_limits (p d a l : FactStatus) :
    ((restraints.expected .established p d a l).2 = .established ↔
      p = .established ∧ d = .established ∧ a = .established) ∧
    ((restraints.expected .established p d a l).1 = .established ↔
      (p = .established ∧ d = .established ∧ a = .established) ∧ l = .established) := by
  simp [restraints, inScope, FactStatus.and_eq_established_iff]

theorem service_without_restraints (t r a l : FactStatus) :
    service.expected .established t r .established = .established ∧
    restraints.expected .established .established .negated a l = (.negated, .negated) := by
  cases t <;> cases r <;> exact ⟨rfl, rfl⟩

/-- 查询与申请冻结分别核准，不能用查询批准代替冻结申请批准。 -/
@[legal_model] def accounts :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 41 "1"
        "经国务院银行业监督管理机构或者其省一级派出机构负责人批准，银行业监督管理机构有权查询涉嫌金融违法的银行业金融机构及其工作人员以及关联行为人的账户；对涉嫌转移或者隐匿违法资金的，经银行业监督管理机构负责人批准，可以申请司法机关予以冻结。"
     methods := [.literal]
     conclusion := "查询须中央或省级派出机构负责人批准。申请司法冻结须涉嫌转移或隐匿违法资金并另核监管机构负责人批准。"
     scopeNote := "限本条账户，不推出自行冻结权，不从第二分句推定具体签批层级。"
     externalFacts := ["监管主体及记录一致性、涉嫌金融违法机构或其工作人员或关联行为人账户、中央和省级查询批准、涉嫌转移、涉嫌隐匿、申请冻结所需负责人批准。"] },
   fun scope target central provincial transfer conceal approval =>
     (inScope (scope.and target) (central.or provincial),
      inScope (scope.and target) ((transfer.or conceal).and approval))⟩

theorem account_scope (t : FactStatus) (h : t ≠ .established) (c p x y a : FactStatus) :
    accounts.expected .established t c p x y a = (.undetermined, .undetermined) := by
  cases t <;> first | contradiction | rfl

theorem provincial_query (x y a : FactStatus) :
    accounts.expected .established .established .negated .established x y a =
      (.established, .established) ↔ (x = .established ∨ y = .established) ∧ a = .established := by
  cases x <;> cases y <;> cases a <;> decide


/-- 比较作出批准的负责人所属机构与设区的市一级的层级。
输出询问及查阅复制的共同授权条件、先行登记保存的附加风险审查结果。 -/
@[legal_model] def investigation :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Ordering → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 42 "1"
        "银行业监督管理机构依法对银行业金融机构进行检查时，经设区的市一级以上银行业监督管理机构负责人批准，可以对与涉嫌违法事项有关的单位和个人采取下列措施："
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_035", "2007-01-01"⟩ 42 "1.1"
        "（一）询问有关单位或者个人，要求其对有关情况作出说明；", .relatedProvision, "询问说明。"⟩,
       ⟨.inEdition ⟨"cn_05_035", "2007-01-01"⟩ 42 "1.2"
        "（二）查阅、复制有关财务会计、财产权登记等文件、资料；", .relatedProvision, "查阅复制相关文件资料。"⟩,
       ⟨.inEdition ⟨"cn_05_035", "2007-01-01"⟩ 42 "1.3"
        "（三）对可能被转移、隐匿、毁损或者伪造的文件、资料，予以先行登记保存。", .relatedProvision, "先行登记保存还需特定风险。"⟩]
     conclusion := "依法检查时须获设区的市一级或以上负责人批准。先行登记保存另核资料风险。"
     scopeNote := "限与涉嫌违法事项有关的单位或个人及相应资料。第二款的调查手续另核。"
     externalFacts := ["监管机构、相关对象及记录一致性、依法检查银行业金融机构、负责人批准、批准层级、资料可能被转移、隐匿、毁损或伪造。"] },
   fun scope checking approved level risk =>
     let base := checking.and (approved.and (atLeast level))
     (inScope scope base, inScope scope (base.and risk))⟩

theorem city_boundary (risk : FactStatus) :
    let check := fun level => investigation.expected .established .established .established level risk
    check (some .lt) = (.negated, .negated) ∧
    check (some .eq) = (.established, risk) ∧ check (some .gt) = (.established, risk) ∧
    (check none).1 = .undetermined := by
  cases risk <;> decide

/-- 对相关单位或个人实际接受的调查，独立核验手续及本款明示拒绝事由。
true 按未完整出示，false 按两件均未出示。 -/
@[legal_model] def formalities :
    LegalModel (Bool → FactStatus → Option Nat → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 42 "2"
        "银行业监督管理机构采取前款规定措施，调查人员不得少于二人，并应当出示合法证件和调查通知书；调查人员少于二人或者未出示合法证件和调查通知书的，有关单位或者个人有权拒绝。对依法采取的措施，有关单位和个人应当配合，如实说明有关情况并提供有关文件、资料，不得拒绝、阻碍和隐瞒。"
     methods := [.literal]
     conclusion := "手续须至少二人且两件齐全。拒绝事由中，否定可作用于整体或分别作用于两件，保留两种测试。"
     scopeNote := "仅判人数和出示要求。未命中拒绝事由不证明调查合法，不能据此推出配合义务。"
     externalFacts := ["调查主体对象及记录一致性、调查人数、出示合法证件、出示调查通知书。"] },
   fun incomplete scope count credentials notice =>
     let short := withinLimit 1 count
     let missing := (combine incomplete credentials notice).not
     (inScope scope (short.not.and (credentials.and notice)), inScope scope (short.or missing))⟩

/-- 先检查本款手续，再结合其余合法性事实判断配合义务，不以未能拒绝替代合法性。 -/
@[legal_model] def cooperation :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ 42 "2"
        "银行业监督管理机构采取前款规定措施，调查人员不得少于二人，并应当出示合法证件和调查通知书；调查人员少于二人或者未出示合法证件和调查通知书的，有关单位或者个人有权拒绝。对依法采取的措施，有关单位和个人应当配合，如实说明有关情况并提供有关文件、资料，不得拒绝、阻碍和隐瞒。"
     methods := [.literal]
     conclusion := "对依法采取的措施须配合、如实说明并提供资料。两种拒绝读法下的正面手续相同。"
     scopeNote := "只判本款义务，不评价阻碍行为的处罚。"
     externalFacts := ["相关单位个人及记录一致性、人数、合法证件、调查通知书、包括第一款授权在内的其余合法性条件。"] },
   fun scope count c d lawful =>
     inScope scope ((formalities.expected true scope count c d).1.and lawful)⟩

theorem cooperation_requires_both (n : Nat) (lawful : FactStatus) :
    cooperation.expected .established (some n) .established .negated lawful = .negated ∧
    (cooperation.expected .established (some n) .established .established lawful = .established ↔
      2 ≤ n ∧ lawful = .established) ∧
    cooperation.expected .established none .established .established lawful ≠ .established := by
  by_cases h : n ≤ 1 <;> cases lawful <;>
    simp [cooperation, formalities, inScope, withinLimit, h, FactStatus.ofBool, FactStatus.and,
      FactStatus.not] <;> omega

theorem team_requirements (n : Nat) (c d : FactStatus) (b : Bool) :
    (formalities.expected b .established (some n) c d).1 = .established ↔
      2 ≤ n ∧ c = .established ∧ d = .established := by
  simp [formalities, inScope, withinLimit, FactStatus.and_eq_established_iff]
  by_cases h : n ≤ 1 <;> simp [h, FactStatus.ofBool, FactStatus.not] <;> omega

theorem unknown_team (b : Bool) (c d : FactStatus) :
    (formalities.expected b .established none c d).1 ≠ .established ∧
    (formalities.expected b .established none .established .established).2 = .undetermined ∧
    (formalities.expected b .established none .negated .negated).2 = .established := by
  cases b <;> cases c <;> cases d <;> decide

/-- 同一证件已出示、通知书未出示的记录。人数不足时两种读法均允许拒绝。 -/
theorem notice_disagreement (n : Nat) :
    Interpretation.DisagreeOn (fun x : Nat => x = n)
      (fun x => (formalities.expected true .established (some x) .established .negated).2 =
        .established)
      (fun x => (formalities.expected false .established (some x) .established .negated).2 =
        .established) ↔ 2 ≤ n := by
  by_cases h : n ≤ 1 <;> simp [Interpretation.DisagreeOn, formalities, inScope, withinLimit,
    h, combine, FactStatus.ofBool, FactStatus.not, FactStatus.and, FactStatus.or] <;> omega

theorem outside_investigation (s : FactStatus) (h : s ≠ .established)
    (b : Bool) (n : Option Nat) (c d : FactStatus) :
    formalities.expected b s n c d = (.undetermined, .undetermined) := by
  cases s <;> first | contradiction | rfl

-- 风险后果只有一项成立，其他要件相同。两处顿号分别复核，不推定解释已获采纳。
example : Interpretation.DisagreeOn (fun a : FactStatus => a = .established)
    (fun a => (correction.expected false .established .established .negated .established .negated a).2 =
      .established)
    (fun a => (correction.expected true .established .established .negated .established .negated a).2 =
      .established) := by
  exact ⟨.established, rfl, Or.inl ⟨rfl, by decide⟩⟩

example : Interpretation.DisagreeOn (fun poor : FactStatus => poor = .established)
    (fun p => revocation.expected false .established .negated p .negated .established .negated =
      .established)
    (fun p => revocation.expected true .established .negated p .negated .established .negated =
      .established) := by
  exact ⟨.established, rfl, Or.inl ⟨rfl, by decide⟩⟩

-- 独立核对主条款与列项，避免计算不变时错引邻条或相邻款项。
example :
    [shareholderReview.reading, productProcedure.reading, formationCases.reading,
     businessCases.reading, officeCases.reading, decision.reading, correction.reading,
     release.reading, takeover.reading, revocation.reading, service.reading, restraints.reading,
     accounts.reading, investigation.reading, formalities.reading, cooperation.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(17,"1"), (18,"1"), (22,"1.1"), (22,"1.2"), (22,"1.3"), (22,"1"),
     (37,"1"), (37,"2"), (38,"1"), (39,"1"), (40,"1"), (40,"2"),
     (41,"1"), (42,"1"), (42,"2"), (42,"2")] := by rfl

example :
    (restraints.reading.supporting ++ investigation.reading.supporting).map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(40,"2.1"), (40,"2.2"), (42,"1.1"), (42,"1.2"), (42,"1.3")] := by rfl

end CnLaw.Semantics.BankingSupervision.Intervention
