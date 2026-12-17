import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民营经济促进法》市场参与和涉企措施的边界
2025-04-30 通过，2025-05-20 施行。https://www.stats.gov.cn/gk/tjfg/xgfxfg/202506/t20250609_1960123.html

第10、11、14、71条先区分准入、审查与交易，再核责令改正的两项依据。
第24、61、62、64、70条分别核对贷款、收费等负担、财物措施、异地执法和承诺变更。
每次核定同一行为及对应事实。否定只针对所问要件或路径，主体不符或待核时不作个案结论。
-/

namespace CnLaw.Semantics.PrivateEconomy.MarketSafeguards
open CnLaw CnLaw.Organization

@[legal_auxiliary "仅在输入适用性已确证时传递三值结果"]
private def withinScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

@[legal_auxiliary "三值析取的确证条件"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

/-- 清单内、清单归属不明均不从本句推出准入结论。 -/
@[legal_model] def equalEntry : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 10 "1"
        "国家实行全国统一的市场准入负面清单制度。市场准入负面清单以外的领域，包括民营经济组织在内的各类经济组织可以依法平等进入。"
     methods := [.literal]
     conclusion := "清单外各类经济组织同受保护，仍须依法进入。"
     scopeNote := "只核本次进入能否援引本句，不推定清单内一律禁止。"
     externalFacts := ["经济组织身份、领域在清单外、此次进入符合法定要求。"] },
   fun organization outside lawful => withinScope (organization.and outside) lawful⟩

theorem entry_iff (o f l : FactStatus) :
    equalEntry.expected o f l = .established ↔
      o = .established ∧ f = .established ∧ l = .established := by
  cases o <;> cases f <;> cases l <;> decide

theorem listed_open (o l : FactStatus) :
    equalEntry.expected o .negated l = .undetermined ∧
    equalEntry.expected o .undetermined l = .undetermined := by
  cases o <;> constructor <;> rfl

/-- 制定阶段的审查义务。主体指各级人民政府及其有关部门。 -/
@[legal_model] def reviewDue : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 11 "1"
        "各级人民政府及其有关部门落实公平竞争审查制度，制定涉及经营主体生产经营活动的政策措施应当经过公平竞争审查，并定期评估，及时清理、废除含有妨碍全国统一市场和公平竞争内容的政策措施，保障民营经济组织公平参与市场竞争。"
     methods := [.literal]
     conclusion := "制定涉及经营主体生产经营活动的政策措施时即须审查。"
     scopeNote := "只核制定阶段，不推定已经出台，不处理后续评估和清理。"
     externalFacts := ["制定主体、制定政策措施、涉及经营主体生产经营活动。"] },
   fun actor drafting concerns => withinScope actor (drafting.and concerns)⟩

theorem drafting_iff (a d c : FactStatus) :
    reviewDue.expected a d c = .established ↔
      a = .established ∧ d = .established ∧ c = .established := by
  cases a <;> cases d <;> cases c <;> decide

/-- 两种明列交易场景，允许同一项目兼具两种属性。 -/
@[legal_model, legal_non_action] inductive Market where
  | tender | procurement
  deriving DecidableEq

@[legal_model] def markets : LegalModel (List Market) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 14 "2"
        "招标投标、政府采购等公共资源交易"
     methods := [.literal]
     conclusion := "招标投标与政府采购均为公共资源交易例示。"
     scopeNote := "其他公共资源交易另核。" }, [.tender, .procurement]⟩

@[legal_model] def marketsMapping : LegalModel.EnumerationMapping markets where
  entries := [("招标投标", [.tender]), ("政府采购", [.procurement])]

/-- 以同一民营经济组织为限制或排斥的对象。 -/
@[legal_model] structure Trade where
  privateTarget : FactStatus
  kind : Market → FactStatus
  otherPublicTrade : FactStatus
  restricts : FactStatus
  excludes : FactStatus
  statutoryException : FactStatus

@[legal_model] def tradeBreach : LegalModel (Trade → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 14 "2"
        "除法律另有规定外，招标投标、政府采购等公共资源交易不得有限制或者排斥民营经济组织的行为。"
     methods := [.literal]
     conclusion := "明列或其他公共资源交易中，限制、排斥任一即可，但须排除法律另有规定。"
     scopeNote := "仅判断第二款禁令，例外不证明符合第一款。"
     externalFacts := ["对象资格、交易归类、限制或排斥事实、法律例外是否适用。"] },
   fun x =>
     let publicTrade := markets.expected.foldr (fun k r => (x.kind k).or r) x.otherPublicTrade
     withinScope x.privateTarget
       ((publicTrade.and (x.restricts.or x.excludes)).and x.statutoryException.not)⟩

theorem trade_iff (x : Trade) :
    tradeBreach.expected x = .established ↔
      x.privateTarget = .established ∧
      ((x.kind .tender = .established ∨ x.kind .procurement = .established ∨
        x.otherPublicTrade = .established) ∧
        (x.restricts = .established ∨ x.excludes = .established)) ∧
      x.statutoryException = .negated := by
  simp only [tradeBreach, markets, List.foldr, withinScope]
  split <;> rename_i h <;> cases he : x.statutoryException <;>
    simp [h, FactStatus.and_eq_established_iff, either, FactStatus.not]

/-- 核对出台时的同一次审查。“通过”与“未经”同时确证时不能据此认定违规。 -/
@[legal_model] def policyGround :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 71 "1.1"
        "（一）未经公平竞争审查或者未通过公平竞争审查出台政策措施；"
     supporting := [⟨.inEdition ⟨"cn_05_068", "2025-04-30"⟩ 71 "1"
        "违反本法规定，有下列情形之一的，由有权机关责令改正，造成不良后果或者影响的，对负有责任的领导人员和直接责任人员依法给予处分：", .relatedProvision, "第71条责令改正的共同前提。"⟩,
                    ⟨reviewDue.reading.source, .relatedProvision, "第11条第1款的审查范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "出台时已制定。应审而未经或未通过审查才构成第一项责令改正的依据。"
     scopeNote := "通过蕴含经过审查。证据矛盾时暂不判断。"
     externalFacts := ["制定主体、涉及生产经营、出台事实、出台时是否经过审查及是否通过。"] },
   fun actor concerns issued reviewed passed =>
     if reviewed = .negated ∧ passed = .established then .undetermined
     else withinScope actor ((reviewDue.expected actor .established concerns).and
       (issued.and (reviewed.not.or passed.not)))⟩

theorem policy_iff (a c i r p : FactStatus) :
    policyGround.expected a c i r p = .established ↔
      a = .established ∧ c = .established ∧ i = .established ∧
      (r = .negated ∧ p ≠ .established ∨ p = .negated) := by
  cases a <;> cases c <;> cases i <;> cases r <;> cases p <;> decide

theorem draft_only (r p : FactStatus) :
    reviewDue.expected .established .established .established = .established ∧
    policyGround.expected .established .established .negated r p ≠ .established := by
  cases r <;> cases p <;> decide

theorem inconsistent_review (a c i : FactStatus) :
    policyGround.expected a c i .negated .established = .undetermined := by rfl

/-- 单查第二项的责令改正，不从未命中推断第一项的结果。 -/
@[legal_model] def tradeCorrection : LegalModel (Trade → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 71 "1.2"
        "（二）在招标投标、政府采购等公共资源交易中限制或者排斥民营经济组织。"
     supporting := [⟨.inEdition ⟨"cn_05_068", "2025-04-30"⟩ 71 "1"
        "违反本法规定，有下列情形之一的，由有权机关责令改正，造成不良后果或者影响的，对负有责任的领导人员和直接责任人员依法给予处分：", .relatedProvision, "第71条统领句要求违反本法。"⟩,
                    ⟨tradeBreach.reading.source, .relatedProvision, "第14条第2款保留法律例外。"⟩]
     methods := [.literal, .systematic]
     conclusion := "区分限制或排斥的行为事实与有权机关责令改正的依据。"
     scopeNote := "第一项输出仅为行为，第二项输出才考虑对象、场景及例外。不判断处分。"
     externalFacts := ["同一交易的行为、主体及例外。"] },
   fun x => (x.restricts.or x.excludes, tradeBreach.expected x)⟩

theorem exception_controls (x : Trade) (h : x.privateTarget = .established)
    (k : x.kind .procurement = .established) (e : x.excludes = .established) :
    tradeCorrection.expected x = (.established, x.statutoryException.not) := by
  simp only [tradeCorrection, tradeBreach, markets, List.foldr, h, k, e, withinScope]
  cases x.kind .tender <;> cases x.restricts <;> cases x.statutoryException <;> rfl

/-- 只查提前收贷。约定是否被此次收贷违反须单独核实。 -/
@[legal_model] def recallLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 24 "2"
        "金融机构违反与民营经济组织借款人的约定，单方面增加发放贷款条件、中止发放贷款或者提前收回贷款的，依法承担违约责任。"
     methods := [.literal]
     conclusion := "金融机构提前收贷须违反与该民营借款人的约定，才据此承担违约责任。"
     scopeNote := "仅查金融机构自行提前收贷，不处理合意变更、增加条件或中止发放。"
     externalFacts := ["金融机构身份、民营经济组织借款人身份、自行提前收贷、依约是否不得在该时点收回。"] },
   fun lender borrower early breach => withinScope (lender.and borrower) (early.and breach)⟩

theorem recall_iff (l b e v : FactStatus) :
    recallLiability.expected l b e v = .established ↔
      l = .established ∧ b = .established ∧ e = .established ∧ v = .established := by
  cases l <;> cases b <;> cases e <;> cases v <;> decide

example : recallLiability.expected .established .established .established .undetermined =
    .undetermined := by decide

/-- 分别审查收费、罚款和摊派。罚款分句没有另写收取对象。 -/
@[legal_model] structure Burdens where
  fee : FactStatus
  feeContraryToLawOrRegulation : FactStatus
  fine : FactStatus
  fineHasLawOrRegulation : FactStatus
  levyInMoneyOrKind : FactStatus

@[legal_model] def prohibitedBurdens :
    LegalModel (FactStatus → FactStatus → Burdens → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 61 "3"
        "任何单位不得违反法律、法规向民营经济组织收取费用，不得实施没有法律、法规依据的罚款，不得向民营经济组织摊派财物。"
     methods := [.literal]
     conclusion := "收费另查违反法律、法规，罚款另查欠缺法律、法规依据，摊派财物不附这两项条件。"
     scopeNote := "依次输出收费、罚款、摊派。只查单位对民营经济组织的行为，不推论其他对象。"
     externalFacts := ["单位与民营经济组织身份、三项行为、收费违法性和罚款依据。"] },
   fun unit privateTarget x =>
     let check := withinScope (unit.and privateTarget)
     (check (x.fee.and x.feeContraryToLawOrRegulation),
      check (x.fine.and x.fineHasLawOrRegulation.not), check x.levyInMoneyOrKind)⟩

theorem independent_burdens (x : Burdens) :
    prohibitedBurdens.expected .established .established
      { x with fee := .established, fine := .established, levyInMoneyOrKind := .established } =
      (x.feeContraryToLawOrRegulation, x.fineHasLawOrRegulation.not, .established) := by
  cases x <;> simp [prohibitedBurdens, withinScope, FactStatus.established_and]

theorem outside_unit (a b : FactStatus) (x : Burdens) (h : a ≠ .established ∨ b ≠ .established) :
    prohibitedBurdens.expected a b x = (.undetermined, .undetermined, .undetermined) := by
  cases a <;> cases b <;> first | rfl | simp at h

/-- 同一财物须分别核实的三组区分，不能以权属代替案件关联。 -/
@[legal_model, legal_non_action] inductive Distinction where
  | proceeds | ownership | party
  deriving DecidableEq

@[legal_model] def distinctions : LegalModel (List Distinction) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 62 "1"
        "严格区分违法所得、其他涉案财物与合法财产，民营经济组织财产与民营经济组织经营者个人财产，涉案人财产与案外人财产"
     methods := [.literal]
     conclusion := "分别核实财物性质、组织与经营者个人权属、涉案人与案外人权属。"
     scopeNote := "核查是否履行区分义务，不将三组分类合并为排他的财产类别。" },
   [.proceeds, .ownership, .party]⟩

@[legal_model] def distinctionsMapping : LegalModel.EnumerationMapping distinctions where
  entries := [("违法所得、其他涉案财物与合法财产", [.proceeds]),
              ("民营经济组织财产与民营经济组织经营者个人财产", [.ownership]),
              ("涉案人财产与案外人财产", [.party])]

@[legal_model, legal_non_action] inductive Excess where
  | authority | scope | amount | duration
  deriving DecidableEq

@[legal_model] def excesses : LegalModel (List Excess) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 62 "1"
        "不得超权限、超范围、超数额、超时限"
     methods := [.literal]
     conclusion := "四类超限各自受禁。"
     scopeNote := "本条未提供具体上限。" }, [.authority, .scope, .amount, .duration]⟩

@[legal_model] def excessesMapping : LegalModel.EnumerationMapping excesses where
  entries := [("超权限", [.authority]), ("超范围", [.scope]), ("超数额", [.amount]), ("超时限", [.duration])]

/-- 针对一项查封、扣押或冻结。权限以超权限一项核查，不重复输入正反两个事实。 -/
@[legal_model] structure Restraint where
  applicable : FactStatus
  conditionsMet : FactStatus
  procedureFollowed : FactStatus
  distinguished : Distinction → FactStatus
  exceeded : Excess → FactStatus

@[legal_model] def safeguardsMet : LegalModel (Restraint → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 62 "1"
        "查封、扣押、冻结涉案财物，应当遵守法定权限、条件和程序，严格区分违法所得、其他涉案财物与合法财产，民营经济组织财产与民营经济组织经营者个人财产，涉案人财产与案外人财产，不得超权限、超范围、超数额、超时限查封、扣押、冻结财物。"
     methods := [.literal]
     conclusion := "条件与程序合规、三组均已区分且无一超限，才满足所查要求。"
     scopeNote := "按已核定的法定权限查超权限。未取得权限也按超权限处理。不判断保管义务。"
     externalFacts := ["主体与措施适用性、法定条件和程序、三组区分、四项超限。"] },
   fun x => withinScope x.applicable (FactStatus.all
     ([x.conditionsMet, x.procedureFollowed] ++ distinctions.expected.map x.distinguished ++
      excesses.expected.map (fun k => (x.exceeded k).not)))⟩

theorem safeguards_iff (x : Restraint) :
    safeguardsMet.expected x = .established ↔
      x.applicable = .established ∧ x.conditionsMet = .established ∧
      x.procedureFollowed = .established ∧
      (∀ d, x.distinguished d = .established) ∧ (∀ k, x.exceeded k = .negated) := by
  have neg (v : FactStatus) : v.not = .established ↔ v = .negated := by cases v <;> decide
  simp only [safeguardsMet, withinScope]
  split <;> rename_i h
  · simp [h, distinctions, excesses, FactStatus.all, FactStatus.and_eq_established_iff,
      neg]
    intro _ _
    constructor
    · rintro ⟨a,b,c,d,e,f,g⟩
      exact ⟨fun k => by cases k <;> assumption, fun k => by cases k <;> assumption⟩
    · rintro ⟨d,e⟩
      exact ⟨d _, d _, d _, e _, e _, e _, e _⟩
  · simp [h]

/-- 即使其余检查全部通过，组织与个人财产未分清仍会改变结果。 -/
theorem ownership_matters (v : FactStatus) :
    safeguardsMet.expected ⟨.established, .established, .established,
      fun d => if d = .ownership then v else .established, fun _ => .negated⟩ = v := by
  cases v <;> rfl

theorem any_excess (x : Restraint) (a : x.applicable = .established)
    (k : Excess) (h : x.exceeded k = .established) :
    safeguardsMet.expected x = .negated := by
  have absorb (v : FactStatus) : v.and .negated = .negated := by cases v <;> rfl
  cases k <;> simp [safeguardsMet, withinScope, a, distinctions, excesses, FactStatus.all,
    h, FactStatus.not, absorb, show ∀ v : FactStatus, FactStatus.negated.and v = .negated from
      fun _ => rfl]

/-- 国家机关间管辖争议的通常路径。协商不成指已经协商但未达成一致。 -/
@[legal_model] def referral :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 64 "1"
        "规范异地执法行为，建立健全异地执法协助制度。办理案件需要异地执法的，应当遵守法定权限、条件和程序。国家机关之间对案件管辖有争议的，可以进行协商，协商不成的，提请共同的上级机关决定，法律另有规定的从其规定。"
     methods := [.literal]
     conclusion := "争议发生可协商，协商不成才提请共同上级决定。法律另有规定时转查特别规则。"
     scopeNote := "依次判断通常程序下能否协商、是否提请。特别规则内容及执法权限另核。"
     externalFacts := ["国家机关之间的案件、管辖争议、协商不成、法律另有规定。"] },
   fun organs dispute failed special =>
     if organs ≠ .established ∨ special ≠ .negated ∨
        (dispute = .negated ∧ failed = .established) then (.undetermined, .undetermined)
     else (dispute, dispute.and failed)⟩

theorem referral_iff (a d f s : FactStatus) :
    (referral.expected a d f s).2 = .established ↔
      a = .established ∧ d = .established ∧ f = .established ∧ s = .negated := by
  cases a <;> cases d <;> cases f <;> cases s <;> decide

theorem negotiation_stage (f : FactStatus) :
    referral.expected .established .established f .negated = (.established, f) := by
  cases f <;> rfl

theorem special_rule (a d f s : FactStatus) (h : s ≠ .negated) :
    referral.expected a d f s = (.undetermined, .undetermined) := by
  simp [referral, h]

/-- 异地执法本身的权限、条件和程序，与案件管辖争议分开判断。 -/
@[legal_model] def remoteCompliance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 64 "1"
        "办理案件需要异地执法的，应当遵守法定权限、条件和程序。"
     methods := [.literal]
     conclusion := "需要异地执法时，权限、条件和程序缺一不可。"
     scopeNote := "不得由协商结果推定授权。目的与滥权禁令另查。"
     externalFacts := ["办案主体与异地执法需要、法定权限、条件和程序。"] },
   fun applicable power conditions procedure =>
     withinScope applicable (power.and (conditions.and procedure))⟩

theorem remote_iff (a p c r : FactStatus) :
    remoteCompliance.expected a p c r = .established ↔
      a = .established ∧ p = .established ∧ c = .established ∧ r = .established := by
  cases a <;> cases p <;> cases c <;> cases r <;> decide

/-- 变更对象按同一事件逐项核实。 -/
@[legal_model, legal_non_action] inductive Commitment where
  | promise | term
  deriving DecidableEq

@[legal_model] def commitments : LegalModel (List Commitment) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 70 "2"
        "政策承诺、合同约定"
     methods := [.literal]
     conclusion := "政策承诺与合同约定均为本款调整对象。"
     scopeNote := "不由对象类型推定变更事由。" }, [.promise, .term]⟩

@[legal_model] def commitmentsMapping : LegalModel.EnumerationMapping commitments where
  entries := [("政策承诺", [.promise]), ("合同约定", [.term])]

/-- 法定变更事由，须有相应需要。 -/
@[legal_model, legal_non_action] inductive Interest where
  | national | publicInterest
  deriving DecidableEq

@[legal_model] def interests : LegalModel (List Interest) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 70 "2"
        "国家利益、社会公共利益"
     methods := [.literal]
     conclusion := "两种利益需要分别核定，任一成立即可。"
     scopeNote := "不以机关自行声明代替核实。" }, [.national, .publicInterest]⟩

@[legal_model] def interestsMapping : LegalModel.EnumerationMapping interests where
  entries := [("国家利益", [.national]), ("社会公共利益", [.publicInterest])]

/-- 地方各级人民政府及其有关部门与民营经济组织之间的一次变更。 -/
@[legal_model] structure Change where
  localAuthority : FactStatus
  privateCounterparty : FactStatus
  changed : Commitment → FactStatus
  need : Interest → FactStatus
  authorized : FactStatus
  regularProcedure : FactStatus
  resultingLoss : FactStatus

@[legal_model] def changeDuties : LegalModel (Change → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_068", "2025-04-30"⟩ 70 "2"
        "因国家利益、社会公共利益需要改变政策承诺、合同约定的，应当依照法定权限和程序进行，并对民营经济组织因此受到的损失予以补偿。"
     supporting := [⟨.inEdition ⟨"cn_05_068", "2025-04-30"⟩ 70 "1"
        "地方各级人民政府及其有关部门应当履行依法向民营经济组织作出的政策承诺和与民营经济组织订立的合同，不得以行政区划调整、政府换届、机构或者职能调整以及相关人员更替等为由违约、毁约。", .relatedProvision, "第一款确定履行主体和承诺、合同关系。"⟩]
     methods := [.literal, .systematic]
     conclusion := "因国家利益或社会公共利益需要改变承诺或约定，须依法定权限和程序进行，并补偿因此受到的损失。"
     scopeNote := "依次查权限或程序违反、因果损失补偿。不以程序合规作为补偿前提，不评价变更效力。"
     externalFacts := ["双方身份、所改变的政策承诺或合同约定、利益需要、权限、程序及所致损失。"] },
   fun x =>
     let check := withinScope (x.localAuthority.and x.privateCounterparty)
     let objects := commitments.expected.map x.changed
     let basis := (objects.foldr FactStatus.or .negated).and ((interests.expected.map x.need).foldr FactStatus.or .negated)
     (check (basis.and (x.authorized.and x.regularProcedure).not),
      check (basis.and x.resultingLoss))⟩

theorem compensation_iff (x : Change) :
    (changeDuties.expected x).2 = .established ↔
      (x.localAuthority = .established ∧ x.privateCounterparty = .established) ∧
      ((x.changed .promise = .established ∨ x.changed .term = .established) ∧
       (x.need .national = .established ∨ x.need .publicInterest = .established)) ∧
      x.resultingLoss = .established := by
  have identity (v : FactStatus) : v.or .negated = v := by cases v <;> rfl
  simp only [changeDuties, commitments, interests, List.map, List.foldr, identity, withinScope, FactStatus.and_eq_established_iff]
  split <;> simp_all [FactStatus.and_eq_established_iff, either]

theorem regular_change (x : Change) (a : x.localAuthority = .established)
    (b : x.privateCounterparty = .established) (c : x.changed .term = .established)
    (n : x.need .national = .established) (p : x.authorized = .established) :
    changeDuties.expected x = (x.regularProcedure.not, x.resultingLoss) := by
  simp only [changeDuties, commitments, interests, List.map, List.foldr, a, b, c, n, p, FactStatus.established_and]
  cases x.changed .promise <;> simp [withinScope, FactStatus.or, FactStatus.established_and]

example :
    let x : Trade := ⟨.established, fun _ => .negated, .established,
      .established, .negated, .undetermined⟩
    (tradeCorrection.expected x).2 = .undetermined ∧
    (tradeCorrection.expected {x with statutoryException := .negated}).2 = .established ∧
    (tradeCorrection.expected {x with statutoryException := .established}).2 = .negated := by decide

example : referral.expected .established .negated .established .negated =
    (.undetermined, .undetermined) := by decide

-- 规则计算不读取条号，单独防止法源错位。
example :
    equalEntry.reading.source.provision.article = 10 ∧
    reviewDue.reading.source.provision.article = 11 ∧
    markets.reading.source.provision.article = 14 ∧
    tradeBreach.reading.source.provision.article = 14 ∧
    policyGround.reading.source.provision.article = 71 ∧
    tradeCorrection.reading.source.provision.article = 71 ∧
    recallLiability.reading.source.provision.article = 24 ∧
    prohibitedBurdens.reading.source.provision.article = 61 ∧
    distinctions.reading.source.provision.article = 62 ∧
    excesses.reading.source.provision.article = 62 ∧
    safeguardsMet.reading.source.provision.article = 62 ∧
    referral.reading.source.provision.article = 64 ∧
    remoteCompliance.reading.source.provision.article = 64 ∧
    commitments.reading.source.provision.article = 70 ∧
    interests.reading.source.provision.article = 70 ∧
    policyGround.reading.supporting.map (·.source.provision.article) = [71, 11] ∧
    tradeCorrection.reading.supporting.map (·.source.provision.article) = [71, 14] ∧
    changeDuties.reading.supporting.map (·.source.provision.article) = [70] ∧
    changeDuties.reading.source.provision.article = 70 := by decide

end CnLaw.Semantics.PrivateEconomy.MarketSafeguards
