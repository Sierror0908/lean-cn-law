import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 中小企业的预算支持、融资与采购回款
《中华人民共和国中小企业促进法》2017-09-01 修订，2018-01-01 施行。
https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958895.html

第8、10条区分预算义务与设立基金的权限，第16、20条分清金融机构和付款方。
第40条按同部门同年度的整数分核两层比例，第53条对同一笔款项分开核请求。
事实未查清用未定表示。主体不符不作免责推断。以下均只判断所引分句。
-/

namespace CnLaw.Semantics.Economic.SMESupport.FundingAndPayment
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans (localGovernmentType)

/-- 中央财政在本级预算中的两项安排是否齐备。 -/
@[legal_model] def centralBudget : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_033", "2017-09-01"⟩ 8 "1"
        "中央财政应当在本级预算中设立中小企业科目，安排中小企业发展专项资金。"
     methods := [.literal]
     conclusion := "设科目与安排专项资金分别查证，两者缺一即不齐备。"
     scopeNote := "仅核中央财政，不据此给地方加设科目要求。"
     externalFacts := ["本级预算设科目、安排专项资金的事实。"] },
   fun account allocation => account.and allocation⟩

theorem central_both (a b : FactStatus) :
    centralBudget.expected a b = .established ↔ a = .established ∧ b = .established :=
  FactStatus.and_eq_established_iff a b

@[legal_model] def localBodies : LegalModel (List OrgType) :=
  ⟨{ source := centralBudget.reading.source.atPosition 8 "2"
        "县级以上地方各级人民政府应当根据实际情况，在本级财政预算中安排中小企业发展专项资金。"
     methods := [.literal]
     conclusion := "主体为地方政府，县级亦在内。"
     scopeNote := "类别不替代个案层级核实。" }, [localGovernmentType]⟩

@[legal_model] def localTerms : LegalModel.EnumerationMapping localBodies :=
  { entries := [("地方各级人民政府", [localGovernmentType])] }

@[legal_model, legal_organization_use] def localRefs : OrganizationReferences localTerms :=
  ⟨fun t => some (.organizationType t)⟩

/-- 分别查询本级预算安排义务和根据实际情况履行该义务的状态。 -/
@[legal_model] def localBudget :
    LegalModel (OrgType → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ localBodies.reading with
     conclusion := "应当安排是义务，安排与当地实际情况是否相符另核。"
     scopeNote := "不设最低金额。主体或层级不符、待查时均不评价履行。"
     externalFacts := ["已识别的机关类别、县级以上、已在本级预算安排、符合实际情况。"] },
   fun actor county allocated appropriate =>
     if actor ∈ localBodies.expected ∧ county = .established then
       (.established, allocated.and appropriate)
     else (.undetermined, .undetermined)⟩

theorem local_performance (a b : FactStatus) :
    (localBudget.expected localGovernmentType .established a b).2 = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

/-- 同一地方政府是否有设立发展基金的明示权限。 -/
@[legal_model] def fundPermission : LegalModel (OrgType → FactStatus → FactStatus) :=
  ⟨{ source := centralBudget.reading.source.atPosition 10 "2"
        "县级以上地方各级人民政府可以设立中小企业发展基金。"
     methods := [.literal, .systematic]
     supporting := [⟨localBodies.reading.source, .relatedProvision, "同一地方政府类别和层级。"⟩]
     conclusion := "可以设立赋予选择权，不以先履行专项资金预算义务为条件。"
     scopeNote := "未获本句支持时不推断禁止。"
     externalFacts := ["地方政府类别及是否达到县级。"] },
   fun actor county =>
     if actor ∈ localBodies.expected ∧ county = .established then .established else .undetermined⟩

theorem permission_despite_omission (b : FactStatus) :
    localBudget.expected localGovernmentType .established .negated b =
      (.established, .negated) ∧
    fundPermission.expected localGovernmentType .established = .established := by
  cases b <;> decide

theorem local_scope (o : OrgType) (c a b : FactStatus)
    (h : o ≠ localGovernmentType ∨ c ≠ .established) :
    localBudget.expected o c a b = (.undetermined, .undetermined) ∧
    fundPermission.expected o c = .undetermined := by
  rcases h with h | h <;> simp [localBudget, localBodies, fundPermission, h]

/-- 针对一类业务，分别核业务范围内的服务义务及服务对象、形式要求的落实。 -/
@[legal_model] def policyService :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := centralBudget.reading.source.atPosition 16 "2"
        "国家政策性金融机构应当在其业务经营范围内，采取多种形式，为中小企业提供金融服务。"
     methods := [.literal]
     conclusion := "先核机构性质和业务范围，再查有无为中小企业提供金融服务及是否采取多种形式。"
     scopeNote := "核机构的服务安排，不推导单笔贷款必须获批。"
     externalFacts := ["国家政策性金融机构身份、业务范围、向中小企业提供服务、多种形式。"] },
   fun institution withinScope served varied =>
     if institution = .established ∧ withinScope = .established then
       (.established, served.and varied)
     else (.undetermined, .undetermined)⟩

theorem service_requirements (w s v : FactStatus) :
    (policyService.expected .established w s v).2 = .established ↔
      w = .established ∧ s = .established ∧ v = .established := by
  cases w <;> cases s <;> cases v <;> decide

theorem service_actor (i w s v : FactStatus) (h : i ≠ .established ∨ w ≠ .established) :
    policyService.expected i w s v = (.undetermined, .undetermined) := by
  rcases h with h | h <;> simp [policyService, h]

/-- 同一应收账款。返回及时确认义务及该义务已触发而未及时履行的状态。 -/
@[legal_model] def confirmation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := centralBudget.reading.source.atPosition 20 "1"
        "中小企业以应收账款申请担保融资时，其应收账款的付款方，应当及时确认债权债务关系，支持中小企业融资。"
     methods := [.literal]
     conclusion := "申请即触发，不等放款。须为该笔应收账款的付款方。"
     scopeNote := "不要求使用平台，不把配套条例的特定期限推广至所有付款方。"
     externalFacts := ["中小企业身份、付款方对应关系、以该应收账款申请担保融资、是否及时确认。"] },
   fun sme payer application timely =>
     if sme = .established ∧ payer = .established then
       (application, application.and timely.not)
     else (.undetermined, .undetermined)⟩

theorem confirmation_missed (s p a t : FactStatus) :
    (confirmation.expected s p a t).2 = .established ↔
      s = .established ∧ p = .established ∧ a = .established ∧ t = .negated := by
  cases s <;> cases p <;> cases a <;> cases t <;> decide

theorem timing_unknown (a : FactStatus) :
    (confirmation.expected .established .established a .undetermined).2 ≠ .established := by
  cases a <;> decide

/-- 同一部门年度金额，单位为分。预留额均按剔除例外后的项目统计。 -/
@[legal_model] structure Budget where
  total : Nat
  unavailableGoodsAndServices : Nat
  reserved : Nat
  smallMicro : Nat

/-- 两层各自报告。资料不全、金额矛盾或无可计预算时均不确认达标或不达标。 -/
@[legal_model] def shares : LegalModel (Option Budget → FactStatus × FactStatus) :=
  ⟨{ source := centralBudget.reading.source.atPosition 40 "2"
        "向中小企业预留的采购份额应当占本部门年度政府采购项目预算总额的百分之三十以上；其中，预留给小型微型企业的比例不低于百分之六十。中小企业无法提供的商品和服务除外。"
     methods := [.literal]
     conclusion := "除外部分不计入年度基数。其中指实际向中小企业预留的份额。以上和不低于均含等号。"
     assumptions := ["一次核对完整同口径报表，交叉相乘，不作百分数舍入。"]
     scopeNote := "只核本款两项比例。零分母对应比例未定，正预算未作预留仍不满足第一层。"
     externalFacts := ["年度政府采购项目预算、无法提供的商品和服务预算、两层预留金额。"] },
   fun report =>
     match report with
     | none => (.undetermined, .undetermined)
     | some b =>
       let base := b.total - b.unavailableGoodsAndServices
       if b.unavailableGoodsAndServices < b.total ∧ b.reserved ≤ base ∧ b.smallMicro ≤ b.reserved then
         (FactStatus.ofBool (decide (30 * base ≤ 100 * b.reserved)),
          if b.reserved = 0 then .undetermined
          else FactStatus.ofBool (decide (60 * b.reserved ≤ 100 * b.smallMicro)))
       else (.undetermined, .undetermined)⟩

@[legal_auxiliary "将布尔值的三值嵌入还原为算术命题。"]
private theorem yes (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .established ↔ p := by
  by_cases h : p <;> simp [h, FactStatus.ofBool]

@[legal_auxiliary "将布尔值的三值嵌入还原为算术命题。"]
private theorem no (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .negated ↔ ¬p := by
  by_cases h : p <;> simp [h, FactStatus.ofBool]

theorem both_shares (t e r m : Nat) :
    shares.expected (some ⟨t,e,r,m⟩) = (.established, .established) ↔
      e < t ∧ r + e ≤ t ∧ m ≤ r ∧ 3 * (t - e) ≤ 10 * r ∧ 3 * r ≤ 5 * m := by
  simp only [shares]
  split
  · simp only [Prod.mk.injEq, yes]
    split <;> simp only [yes, reduceCtorEq] <;> omega
  · simp; omega

theorem unusable_report (b : Option Budget)
    (h : ∀ x, b = some x → x.total ≤ x.unavailableGoodsAndServices ∨
      x.total < x.reserved + x.unavailableGoodsAndServices ∨ x.reserved < x.smallMicro) :
    shares.expected b = (.undetermined, .undetermined) := by
  cases b with
  | none => rfl
  | some x =>
    specialize h x rfl
    simp only [shares]
    split
    · omega
    · rfl

theorem zero_reserved (t e : Nat) (h : e < t) :
    shares.expected (some ⟨t,e,0,0⟩) = (.negated, .undetermined) := by
  have pos : ¬ 30 * (t - e) ≤ 100 * 0 := by omega
  simp only [shares, h, Nat.zero_le, and_self, ↓reduceIte, pos, decide_false]
  rfl

/-- 在允许恰好达到三成的正基数上，逐分核对，例外金额任意。 -/
theorem annual_edges (k e : Nat) (h : 0 < k) :
    (shares.expected (some ⟨10*k+e,e,3*k-1,0⟩)).1 = .negated ∧
    (shares.expected (some ⟨10*k+e,e,3*k,0⟩)).1 = .established ∧
    (shares.expected (some ⟨10*k+e,e,3*k+1,0⟩)).1 = .established := by
  simp only [shares]; repeat' first | omega | split | simp only [yes, no]

/-- 小微比例以实际预留为基数，即便第一层不足也单独核算。 -/
theorem inner_edges (k t : Nat) (h : 0 < k) (ht : 5*k ≤ t) :
    (shares.expected (some ⟨t,0,5*k,3*k-1⟩)).2 = .negated ∧
    (shares.expected (some ⟨t,0,5*k,3*k⟩)).2 = .established ∧
    (shares.expected (some ⟨t,0,5*k,3*k+1⟩)).2 = .established := by
  simp only [shares]; repeat' first | omega | split | simp only [yes, no]

/-- 同样留出总基数的18%，增加中小企业预留会使小微比例不再达标。 -/
theorem fixed_eighteen (k : Nat) (h : 0 < k) :
    shares.expected (some ⟨100*k,0,30*k,18*k⟩) = (.established, .established) ∧
    shares.expected (some ⟨100*k,0,40*k,18*k⟩) = (.established, .negated) := by
  constructor
  · rw [both_shares]; omega
  · simp only [shares]; repeat' first | omega | split | simp only [Prod.mk.injEq, yes, no]

example : shares.expected (some ⟨101,0,30,18⟩) = (.negated,.established) := by decide
example : shares.expected (some ⟨101,1,30,18⟩) = (.established,.established) := by decide

/-- 第53条第1款的付款主体和合同款项类别。 -/
@[legal_model, legal_non_action] inductive Payer where
  | stateOrgan | publicInstitution | largeEnterprise
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Payment where
  | goods | works | services
  deriving DecidableEq, Repr

@[legal_model] def payers : LegalModel (List Payer) :=
  ⟨{ source := centralBudget.reading.source.atPosition 53 "1"
        "国家机关、事业单位和大型企业不得违约拖欠中小企业的货物、工程、服务款项。"
     methods := [.literal]
     conclusion := "三类付款主体任一均受约束。"
     scopeNote := "不把这一列举移作第20条的付款方范围。" },
   [.stateOrgan, .publicInstitution, .largeEnterprise]⟩

@[legal_model] def payerTerms : LegalModel.EnumerationMapping payers :=
  { entries := [("国家机关", [.stateOrgan]), ("事业单位", [.publicInstitution]),
                ("大型企业", [.largeEnterprise])] }

@[legal_model] def payments : LegalModel (List Payment) :=
  ⟨{ payers.reading with
     conclusion := "三类款项分别受保护，工程款也在内。"
     scopeNote := "须核实款项归类，不能推及所有债务。" },
   [.goods, .works, .services]⟩

@[legal_model] def paymentTerms : LegalModel.EnumerationMapping payments :=
  { entries := [("货物", [.goods]), ("工程", [.works]), ("服务款项", [.services])] }

/-- 未能归入所列主体或款项（包括待核）用 none。违约与拖欠针对同一支付义务。 -/
@[legal_model] structure Debt where
  payer : Option Payer
  payment : Option Payment
  smeCreditor : FactStatus
  arrears : FactStatus
  contractualBreach : FactStatus

@[legal_model] def defaulted : LegalModel (Debt → FactStatus) :=
  ⟨{ payers.reading with
     conclusion := "先核主体和款项，再核拖欠及该拖欠的违约性。"
     scopeNote := "不从未付事实自动推出违约，不判断其他债权。"
     externalFacts := ["付款主体类别、款项性质、中小企业身份、拖欠及其违约性。"] },
   fun d =>
     if d.payer.any (payers.expected.contains ·) &&
        d.payment.any (payments.expected.contains ·) && d.smeCreditor == .established then
       d.arrears.and d.contractualBreach
     else .undetermined⟩

/-- 仅核前款违约拖欠下的两项请求。若未证成前款，不从中推断第2款权利不存在。 -/
@[legal_model] def claims : LegalModel (Debt → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := payers.reading.source.atPosition 53 "2"
        "中小企业有权要求拖欠方支付拖欠款并要求对拖欠造成的损失进行赔偿。"
     methods := [.literal, .systematic]
     supporting := [⟨payers.reading.source, .relatedProvision, "以前款成立作为本次检验的充分情形。"⟩]
     conclusion := "请求支付拖欠款无需证明损失，赔偿针对该拖欠造成的损失。"
     scopeNote := "不推断其他拖欠情形下请求权被排除，不计算赔偿额。"
     externalFacts := ["有无该次拖欠造成的损失，包括因果关系。"] },
   fun d causedLoss =>
     if defaulted.expected d = .established then (.established, causedLoss)
     else (.undetermined, .undetermined)⟩

theorem default_elements (p : Payer) (k : Payment) (a b : FactStatus) :
    defaulted.expected ⟨some p,some k,.established,a,b⟩ = .established ↔
      a = .established ∧ b = .established := by
  cases p <;> cases k <;> exact FactStatus.and_eq_established_iff a b

theorem outside_or_unknown (d : Debt) (loss : FactStatus)
    (h : d.payer = none ∨ d.payment = none ∨ d.smeCreditor ≠ .established) :
    defaulted.expected d = .undetermined ∧
    claims.expected d loss = (.undetermined, .undetermined) := by
  have hu : defaulted.expected d = .undetermined := by
    rcases h with h | h | h <;> simp [defaulted, h]
  simp [claims, hu]

theorem independent_loss (p : Payer) (k : Payment) (loss : FactStatus) :
    claims.expected ⟨some p,some k,.established,.established,.established⟩ loss =
      (.established, loss) := by
  simp only [claims, default_elements, and_self, ↓reduceIte]

/-- 已及时确认债权仍可能违约拖欠，不因确认免除付款。 -/
theorem confirmation_and_default (p : Payer) (k : Payment) :
    confirmation.expected .established .established .established .established =
      (.established,.negated) ∧
    claims.expected ⟨some p,some k,.established,.established,.established⟩ .undetermined =
      (.established,.undetermined) := ⟨rfl, independent_loss p k _⟩

example : claims.expected ⟨some .publicInstitution, some .works, .established,
    .established, .negated⟩ .established = (.undetermined, .undetermined) := by decide

-- 固定各款定位，防止改错条号后算术回归仍全部通过。
example : [centralBudget.reading.source, localBodies.reading.source,
    fundPermission.reading.source, policyService.reading.source, confirmation.reading.source,
    shares.reading.source, payers.reading.source, claims.reading.source].map
    (fun q => (q.provision.article, q.provision.paragraph)) =
    [(8,"1"), (8,"2"), (10,"2"), (16,"2"), (20,"1"), (40,"2"), (53,"1"), (53,"2")] := by rfl

example : localRefs.referent localGovernmentType =
    some (.organizationType localGovernmentType) := by rfl

/-! ## 逐条机器核验投影（第8、10、16、20、40、53条） -/

@[legal_model, legal_non_action] inductive SupportNormClause where
  | art8p1CentralBudget
  | art8p2LocalBudget
  | art10p1NationalFund
  | art10p2LocalFundPermission
  | art10p3FundRulesByStateCouncil
  | art16p1EncourageFinancialProducts
  | art16p2PolicyBankServices
  | art20p1PayerTimelyConfirmation
  | art20p2PlatformConfirmationEncourage
  | art40p1PreferentialProcurementPolicy
  | art40p2ReservedProcurementShares
  | art40p3NoDiscriminationInProcurement
  | art40p4PublishProcurementInfo
  | art53p1NoArrears
  | art53p2RightToPaymentAndDamages
  deriving DecidableEq, Repr

@[legal_model] def art8p1Model : LegalModel (List SupportNormClause) :=
  centralBudget.reading.source.literalModel
    "中央财政应当在本级预算中设立中小企业科目并安排中小企业发展专项资金。"
    "仅核对第8条第1款。"
    [.art8p1CentralBudget]

@[legal_model] def art8p1Mapping : LegalModel.EnumerationMapping art8p1Model :=
  art8p1Model.mapSingleExplicit "中央财政应当在本级预算中设立中小企业科目，安排中小企业发展专项资金" [.art8p1CentralBudget]

@[norm_projection] def art8p1Projection : LegalModel.EnumerationProjection art8p1Model :=
  art8p1Mapping.statement .duty "中央财政"
    (decode := art8p1Mapping.decodeExact
      "在本级预算中设立中小企业科目，安排中小企业发展专项资金"
      "中央财政应当在本级预算中设立中小企业科目，安排中小企业发展专项资金")

@[legal_model] def art8p2Model : LegalModel (List SupportNormClause) :=
  localBodies.reading.source.literalModel
    "县级以上地方各级人民政府应当根据实际情况在本级财政预算中安排中小企业发展专项资金。"
    "仅核对第8条第2款。"
    [.art8p2LocalBudget]

@[legal_model] def art8p2Mapping : LegalModel.EnumerationMapping art8p2Model :=
  art8p2Model.mapSingleExplicit "县级以上地方各级人民政府应当根据实际情况，在本级财政预算中安排中小企业发展专项资金" [.art8p2LocalBudget]

@[norm_projection] def art8p2Projection : LegalModel.EnumerationProjection art8p2Model :=
  art8p2Mapping.statement .duty "县级以上地方各级人民政府"
    (decode := art8p2Mapping.decodeExact
      "在本级财政预算中安排中小企业发展专项资金"
      "县级以上地方各级人民政府应当根据实际情况，在本级财政预算中安排中小企业发展专项资金")
    (prerequisites := ["根据实际情况"])

@[legal_model] def art10p1Model : LegalModel (List SupportNormClause) :=
  (centralBudget.reading.source.atPosition 10 "1"
    "国家设立中小企业发展基金。国家中小企业发展基金应当遵循政策性导向和市场化运作原则，主要用于引导和带动社会资金支持初创期中小企业，促进创业创新。").literalModel
    "国家设立中小企业发展基金，遵循政策性导向与市场化运作原则，主要用于支持初创期中小企业。"
    "仅核对第10条第1款。"
    [.art10p1NationalFund]

@[legal_model] def art10p1Mapping : LegalModel.EnumerationMapping art10p1Model :=
  art10p1Model.mapSingleExplicit "国家设立中小企业发展基金。国家中小企业发展基金应当遵循政策性导向和市场化运作原则，主要用于引导和带动社会资金支持初创期中小企业，促进创业创新"
  [.art10p1NationalFund]

@[norm_projection] def art10p1Projection : LegalModel.EnumerationProjection art10p1Model :=
  art10p1Mapping.statement .purpose "国家"
    (decode := art10p1Mapping.decodeExact
      "设立中小企业发展基金，遵循政策性导向和市场化运作原则，主要用于引导和带动社会资金支持初创期中小企业，促进创业创新"
      "国家设立中小企业发展基金。国家中小企业发展基金应当遵循政策性导向和市场化运作原则，主要用于引导和带动社会资金支持初创期中小企业，促进创业创新")

@[legal_model] def art10p2Model : LegalModel (List SupportNormClause) :=
  fundPermission.reading.source.literalModel
    "县级以上地方各级人民政府可以设立中小企业发展基金。"
    "仅核对第10条第2款。"
    [.art10p2LocalFundPermission]

@[legal_model] def art10p2Mapping : LegalModel.EnumerationMapping art10p2Model :=
  art10p2Model.mapSingleExplicit "县级以上地方各级人民政府可以设立中小企业发展基金" [.art10p2LocalFundPermission]

@[norm_projection] def art10p2Projection : LegalModel.EnumerationProjection art10p2Model :=
  art10p2Mapping.statement .permission "县级以上地方各级人民政府"
    (decode := art10p2Mapping.decodeExact
      "可以设立中小企业发展基金"
      "县级以上地方各级人民政府可以设立中小企业发展基金")

@[legal_model] def art10p3Model : LegalModel (List SupportNormClause) :=
  (centralBudget.reading.source.atPosition 10 "3"
    "中小企业发展基金的设立和使用管理办法由国务院规定。").literalModel
    "中小企业发展基金的设立和使用管理办法由国务院规定。"
    "仅核对第10条第3款。"
    [.art10p3FundRulesByStateCouncil]

@[legal_model] def art10p3Mapping : LegalModel.EnumerationMapping art10p3Model :=
  art10p3Model.mapSingleExplicit "中小企业发展基金的设立和使用管理办法由国务院规定" [.art10p3FundRulesByStateCouncil]

@[norm_projection] def art10p3Projection : LegalModel.EnumerationProjection art10p3Model :=
  art10p3Mapping.statement .authority "国务院"
    (decode := art10p3Mapping.decodeExact
      "规定中小企业发展基金的设立和使用管理办法"
      "中小企业发展基金的设立和使用管理办法由国务院规定")

@[legal_model] def art16p1Model : LegalModel (List SupportNormClause) :=
  (centralBudget.reading.source.atPosition 16 "1"
    "国家鼓励各类金融机构开发和提供适合中小企业特点的金融产品和服务。").literalModel
    "国家鼓励各类金融机构开发和提供适合中小企业特点的金融产品和服务。"
    "仅核对第16条第1款。"
    [.art16p1EncourageFinancialProducts]

@[legal_model] def art16p1Mapping : LegalModel.EnumerationMapping art16p1Model :=
  art16p1Model.mapSingleExplicit "国家鼓励各类金融机构开发和提供适合中小企业特点的金融产品和服务" [.art16p1EncourageFinancialProducts]

@[norm_projection] def art16p1Projection : LegalModel.EnumerationProjection art16p1Model :=
  art16p1Mapping.statement .purpose "国家"
    (decode := art16p1Mapping.decodeExact
      "鼓励各类金融机构开发和提供适合中小企业特点的金融产品和服务"
      "国家鼓励各类金融机构开发和提供适合中小企业特点的金融产品和服务")

@[legal_model] def art16p2Model : LegalModel (List SupportNormClause) :=
  policyService.reading.source.literalModel
    "国家政策性金融机构应当在业务经营范围内采取多种形式为中小企业提供金融服务。"
    "仅核对第16条第2款。"
    [.art16p2PolicyBankServices]

@[legal_model] def art16p2Mapping : LegalModel.EnumerationMapping art16p2Model :=
  art16p2Model.mapSingleExplicit "国家政策性金融机构应当在其业务经营范围内，采取多种形式，为中小企业提供金融服务" [.art16p2PolicyBankServices]

@[norm_projection] def art16p2Projection : LegalModel.EnumerationProjection art16p2Model :=
  art16p2Mapping.statement .duty "国家政策性金融机构"
    (decode := art16p2Mapping.decodeExact
      "在其业务经营范围内，采取多种形式，为中小企业提供金融服务"
      "国家政策性金融机构应当在其业务经营范围内，采取多种形式，为中小企业提供金融服务")
    (territorialScope := some "业务经营范围内")

@[legal_model] def art20p1Model : LegalModel (List SupportNormClause) :=
  confirmation.reading.source.literalModel
    "中小企业以应收账款申请担保融资时，付款方应当及时确认债权债务关系。"
    "仅核对第20条第1款。"
    [.art20p1PayerTimelyConfirmation]

@[legal_model] def art20p1Mapping : LegalModel.EnumerationMapping art20p1Model :=
  art20p1Model.mapSingleExplicit "中小企业以应收账款申请担保融资时，其应收账款的付款方，应当及时确认债权债务关系，支持中小企业融资" [.art20p1PayerTimelyConfirmation]

@[norm_projection] def art20p1Projection : LegalModel.EnumerationProjection art20p1Model :=
  art20p1Mapping.statement .duty "应收账款的付款方"
    (decode := art20p1Mapping.decodeExact
      "及时确认债权债务关系，支持中小企业融资"
      "中小企业以应收账款申请担保融资时，其应收账款的付款方，应当及时确认债权债务关系，支持中小企业融资")
    (prerequisites := ["中小企业以应收账款申请担保融资"])

@[legal_model] def art20p2Model : LegalModel (List SupportNormClause) :=
  (centralBudget.reading.source.atPosition 20 "2"
    "国家鼓励中小企业及付款方通过应收账款融资服务平台确认债权债务关系，提高融资效率，降低融资成本。").literalModel
    "国家鼓励中小企业及付款方通过应收账款融资服务平台确认债权债务关系。"
    "仅核对第20条第2款。"
    [.art20p2PlatformConfirmationEncourage]

@[legal_model] def art20p2Mapping : LegalModel.EnumerationMapping art20p2Model :=
  art20p2Model.mapSingleExplicit "国家鼓励中小企业及付款方通过应收账款融资服务平台确认债权债务关系，提高融资效率，降低融资成本"
  [.art20p2PlatformConfirmationEncourage]

@[norm_projection] def art20p2Projection : LegalModel.EnumerationProjection art20p2Model :=
  art20p2Mapping.statement .purpose "国家"
    (decode := art20p2Mapping.decodeExact
      "鼓励中小企业及付款方通过应收账款融资服务平台确认债权债务关系，提高融资效率，降低融资成本"
      "国家鼓励中小企业及付款方通过应收账款融资服务平台确认债权债务关系，提高融资效率，降低融资成本")

@[legal_model] def art40p1Model : LegalModel (List SupportNormClause) :=
  (centralBudget.reading.source.atPosition 40 "1"
    "国务院有关部门应当制定中小企业政府采购的相关优惠政策，通过制定采购需求标准、预留采购份额、价格评审优惠、优先采购等措施，提高中小企业在政府采购中的份额。").literalModel
    "国务院有关部门应当制定中小企业政府采购优惠政策以提高中小企业在政府采购中的份额。"
    "仅核对第40条第1款。"
    [.art40p1PreferentialProcurementPolicy]

@[legal_model] def art40p1Mapping : LegalModel.EnumerationMapping art40p1Model :=
  art40p1Model.mapSingleExplicit "国务院有关部门应当制定中小企业政府采购的相关优惠政策，通过制定采购需求标准、预留采购份额、价格评审优惠、优先采购等措施，提高中小企业在政府采购中的份额"
  [.art40p1PreferentialProcurementPolicy]

@[norm_projection] def art40p1Projection : LegalModel.EnumerationProjection art40p1Model :=
  art40p1Mapping.statement .duty "国务院有关部门"
    (decode := art40p1Mapping.decodeExact
      "制定中小企业政府采购的相关优惠政策，通过制定采购需求标准、预留采购份额、价格评审优惠、优先采购等措施，提高中小企业在政府采购中的份额"
      "国务院有关部门应当制定中小企业政府采购的相关优惠政策，通过制定采购需求标准、预留采购份额、价格评审优惠、优先采购等措施，提高中小企业在政府采购中的份额")

@[legal_model] def art40p2Model : LegalModel (List SupportNormClause) :=
  shares.reading.source.literalModel
    "向中小企业预留采购份额应占本部门年度政府采购项目预算总额30%以上，其中小微企业不低于60%，无法提供的除外。"
    "仅核对第40条第2款。"
    [.art40p2ReservedProcurementShares]

@[legal_model] def art40p2Mapping : LegalModel.EnumerationMapping art40p2Model :=
  art40p2Model.mapSingleExplicit "向中小企业预留的采购份额应当占本部门年度政府采购项目预算总额的百分之三十以上；其中，预留给小型微型企业的比例不低于百分之六十。中小企业无法提供的商品和服务除外"
  [.art40p2ReservedProcurementShares]

@[norm_projection] def art40p2Projection : LegalModel.EnumerationProjection art40p2Model :=
  art40p2Mapping.statement .duty "政府采购部门"
    (decode := art40p2Mapping.decodeExact
      "向中小企业预留的采购份额应当占本部门年度政府采购项目预算总额的百分之三十以上；其中，预留给小型微型企业的比例不低于百分之六十"
      "向中小企业预留的采购份额应当占本部门年度政府采购项目预算总额的百分之三十以上；其中，预留给小型微型企业的比例不低于百分之六十。中小企业无法提供的商品和服务除外")
    (exceptions := ["中小企业无法提供的商品和服务除外"])
    (quantityConstraint := some "百分之三十以上；百分之六十")

@[legal_model] def art40p3Model : LegalModel (List SupportNormClause) :=
  (centralBudget.reading.source.atPosition 40 "3"
    "政府采购不得在企业股权结构、经营年限、经营规模和财务指标等方面对中小企业实行差别待遇或者歧视待遇。").literalModel
    "政府采购不得在股权结构、经营年限、规模与财务指标等方面对中小企业实行差别或歧视待遇。"
    "仅核对第40条第3款。"
    [.art40p3NoDiscriminationInProcurement]

@[legal_model] def art40p3Mapping : LegalModel.EnumerationMapping art40p3Model :=
  art40p3Model.mapSingleExplicit "政府采购不得在企业股权结构、经营年限、经营规模和财务指标等方面对中小企业实行差别待遇或者歧视待遇"
  [.art40p3NoDiscriminationInProcurement]

@[norm_projection] def art40p3Projection : LegalModel.EnumerationProjection art40p3Model :=
  art40p3Mapping.statement .prohibition "政府采购"
    (decode := art40p3Mapping.decodeExact
      "不得在企业股权结构、经营年限、经营规模和财务指标等方面对中小企业实行差别待遇或者歧视待遇"
      "政府采购不得在企业股权结构、经营年限、经营规模和财务指标等方面对中小企业实行差别待遇或者歧视待遇")

@[legal_model] def art40p4Model : LegalModel (List SupportNormClause) :=
  (centralBudget.reading.source.atPosition 40 "4"
    "政府采购部门应当在政府采购监督管理部门指定的媒体上及时向社会公开发布采购信息，为中小企业获得政府采购合同提供指导和服务。").literalModel
    "政府采购部门应当在指定媒体及时公开发布采购信息并为中小企业提供指导和服务。"
    "仅核对第40条第4款。"
    [.art40p4PublishProcurementInfo]

@[legal_model] def art40p4Mapping : LegalModel.EnumerationMapping art40p4Model :=
  art40p4Model.mapSingleExplicit "政府采购部门应当在政府采购监督管理部门指定的媒体上及时向社会公开发布采购信息，为中小企业获得政府采购合同提供指导和服务"
  [.art40p4PublishProcurementInfo]

@[norm_projection] def art40p4Projection : LegalModel.EnumerationProjection art40p4Model :=
  art40p4Mapping.statement .duty "政府采购部门"
    (decode := art40p4Mapping.decodeExact
      "在政府采购监督管理部门指定的媒体上及时向社会公开发布采购信息，为中小企业获得政府采购合同提供指导和服务"
      "政府采购部门应当在政府采购监督管理部门指定的媒体上及时向社会公开发布采购信息，为中小企业获得政府采购合同提供指导和服务")

@[legal_model] def art53p1Model : LegalModel (List SupportNormClause) :=
  payers.reading.source.literalModel
    "国家机关、事业单位和大型企业不得违约拖欠中小企业的货物、工程、服务款项。"
    "仅核对第53条第1款。"
    [.art53p1NoArrears]

@[legal_model] def art53p1Mapping : LegalModel.EnumerationMapping art53p1Model :=
  art53p1Model.mapSingleExplicit "国家机关、事业单位和大型企业不得违约拖欠中小企业的货物、工程、服务款项" [.art53p1NoArrears]

@[norm_projection] def art53p1Projection : LegalModel.EnumerationProjection art53p1Model :=
  art53p1Mapping.statement .prohibition "国家机关、事业单位和大型企业"
    (decode := art53p1Mapping.decodeExact
      "违约拖欠中小企业的货物、工程、服务款项"
      "国家机关、事业单位和大型企业不得违约拖欠中小企业的货物、工程、服务款项")

@[legal_model] def art53p2Model : LegalModel (List SupportNormClause) :=
  claims.reading.source.literalModel
    "中小企业有权要求拖欠方支付拖欠款并要求对拖欠造成的损失进行赔偿。"
    "仅核对第53条第2款。"
    [.art53p2RightToPaymentAndDamages]

@[legal_model] def art53p2Mapping : LegalModel.EnumerationMapping art53p2Model :=
  art53p2Model.mapSingleExplicit "中小企业有权要求拖欠方支付拖欠款并要求对拖欠造成的损失进行赔偿" [.art53p2RightToPaymentAndDamages]

@[norm_projection] def art53p2Projection : LegalModel.EnumerationProjection art53p2Model :=
  art53p2Mapping.statement .right "中小企业"
    (decode := art53p2Mapping.decodeExact
      "要求拖欠方支付拖欠款并要求对拖欠造成的损失进行赔偿"
      "中小企业有权要求拖欠方支付拖欠款并要求对拖欠造成的损失进行赔偿")

end CnLaw.Semantics.Economic.SMESupport.FundingAndPayment
