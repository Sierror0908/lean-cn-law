import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 肢解发包、联合承包与分包的不同判断

《中华人民共和国建筑法》2019-04-23 第二次修正并施行，第24至29条。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230719_3165353.html

沿发包单位、共同承包人、总承包单位和分包单位四个位置检查。
资质只比较同一专业中业务许可范围确实嵌套的情形。
第29条核法律的字面条件，钢结构和劳务作业的行政查处口径另查。
不推导合同效力、赔偿数额和行政处罚。
-/

namespace CnLaw.Semantics.Economic.Construction.JointContracting
open CnLaw CnLaw.Organization

@[legal_auxiliary "在本专题的三值析取证明中拆分已证成的备选事实"]
private theorem or_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "把本专题中已证成的否定条件还原为有证据支持的否定事实"]
private theorem not_yes (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

@[legal_source] def divisionText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 24, "2"⟩
  quotation := "建筑工程的发包单位可以将建筑工程的勘察、设计、施工、设备采购一并发包给一个工程总承包单位，也可以将建筑工程勘察、设计、施工、设备采购的一项或者多项发包给一个工程总承包单位；但是，不得将应当由一个承包单位完成的建筑工程肢解成若干部分发包给几个承包单位。"

/-- 发包单位把同一建筑工程拆给数个承包单位。按实际不同承包单位计数，
不把合同份数、工程专业数或联合体内部成员数当成收受发包的单位数。 -/
@[legal_model] def dividedAward : LegalModel (FactStatus → FactStatus → Nat → FactStatus) :=
  ⟨{ source := divisionText
     methods := [.literal]
     conclusion := "应由一个单位完成的工程被拆分发包给多个承包单位，命中第24条禁令。"
     scopeNote := "只查肢解发包。核定单位数为零表示没有发包，不用于缺失数据。"
     externalFacts := ["应当由一个单位完成", "拆成若干部分发包", "不同承包单位数"] },
   fun indivisible splitUp recipients =>
     indivisible.and (splitUp.and (FactStatus.ofBool (decide (2 ≤ recipients))))⟩

theorem division_iff (u s : FactStatus) (n : Nat) :
    dividedAward.expected u s n = .established ↔
      u = .established ∧ s = .established ∧ 2 ≤ n := by
  by_cases h : 2 ≤ n <;>
    simp [dividedAward, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

theorem one_recipient (u s : FactStatus) :
    dividedAward.expected u s 1 = .negated := by cases u <;> cases s <;> rfl

@[legal_source] def procurementText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 25, "1"⟩
  quotation := "按照合同约定，建筑材料、建筑构配件和设备由工程承包单位采购的，发包单位不得指定承包单位购入用于工程的建筑材料、建筑构配件和设备或者指定生产厂、供应商。"

/-- 限用于工程的材料、构配件和设备。发包单位指定购入对象与指定来源分别核实。 -/
@[legal_model] def designation : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := procurementText
     methods := [.literal]
     conclusion := "约定由承包单位采购时，指定具体物品、生产厂或供应商任一项即触发禁止。"
     scopeNote := "未核定采购分工时，不从指定事实倒推采购约定。"
     externalFacts := ["该采购项目按约归承包单位", "发包单位指定物品、生产厂或供应商"] },
   fun contractorBuys goods factory supplier => contractorBuys.and (goods.or (factory.or supplier))⟩

theorem designation_iff (c g f s : FactStatus) :
    designation.expected c g f s = .established ↔
      c = .established ∧ (g = .established ∨ f = .established ∨ s = .established) := by
  simp only [designation, FactStatus.and_eq_established_iff, or_yes]

theorem supplier_alone :
    designation.expected .established .negated .negated .established = .established ∧
    designation.expected .undetermined .negated .negated .established = .undetermined := by decide

@[legal_source] def certificateText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 26, "1"⟩
  quotation := "承包建筑工程的单位应当持有依法取得的资质证书，并在其资质等级许可的业务范围内承揽工程。"

@[legal_source] def jointText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 27, "1"⟩
  quotation := "大型建筑工程或者结构复杂的建筑工程，可以由两个以上的承包单位联合共同承包。共同承包的各方对承包合同的履行承担连带责任。"

@[legal_source] def lowerText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 27, "2"⟩
  quotation := "两个以上不同资质等级的单位实行联合共同承包的，应当按照资质等级低的单位的业务许可范围承揽工程。"

/-- 每个不同承包单位一行。level 是经核定的业务许可能力顺序，较小表示范围较窄。
仅限同一专业且可按该顺序比较的许可档次，不以证书等级字面序号替代。 -/
@[legal_model] structure Contractor where
  lawfulCertificate : FactStatus
  level : Nat

/-- 单一单位就该工程同时满足证书和业务范围要求。 -/
@[legal_model] def qualified : LegalModel (Nat → Contractor → FactStatus) :=
  ⟨{ source := certificateText
     methods := [.literal]
     conclusion := "有依法取得的证书并且该工程在许可范围内才通过。"
     scopeNote := "需求档次和许可档次均须已核。只使用顺序，不把差值解释为工程量。"
     externalFacts := ["依法取得资质证书", "同专业工程最低所需档次及证书许可档次"] },
   fun required firm =>
     firm.lawfulCertificate.and (FactStatus.ofBool (decide (required ≤ firm.level)))⟩

theorem qualification_iff (q : Nat) (x : Contractor) :
    qualified.expected q x = .established ↔
      x.lawfulCertificate = .established ∧ q ≤ x.level := by
  by_cases h : q ≤ x.level <;>
    simp [qualified, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

/-- 在嵌套的许可范围中逐家核验，恰好实施最低档限制，同时逐家检查持证。
只核联合承包许可条件，连带责任另据已经发生的共同承包核验。 -/
@[legal_model] def jointGate :
    LegalModel (FactStatus → FactStatus → Nat → List Contractor → FactStatus) :=
  ⟨{ source := jointText
     methods := [.literal, .systematic]
     supporting := [⟨lowerText, .relatedProvision, "不同档次共同承包时以较低单位的范围为限。"⟩,
       ⟨certificateText, .relatedProvision, "加入联合承包不消除各单位的持证与范围要求。"⟩]
     conclusion := "大型或结构复杂的工程可由至少两家单位联合承包，所有单位均须满足资质条件。"
     scopeNote := "只核第27条联合路径，不判断其他法律下的联合体投标。空表和单家均非联合。"
     externalFacts := ["大型工程", "结构复杂", "去重的全部拟共同承包单位和同专业资质资料"] },
   fun large complex required firms =>
     (large.or complex).and ((FactStatus.ofBool (decide (2 ≤ firms.length))).and
       (FactStatus.all (firms.map (qualified.expected required))))⟩

theorem joint_iff (l c : FactStatus) (q : Nat) (xs : List Contractor) :
    jointGate.expected l c q xs = .established ↔
      (l = .established ∨ c = .established) ∧ 2 ≤ xs.length ∧
      ∀ x ∈ xs, x.lawfulCertificate = .established ∧ q ≤ x.level := by
  by_cases h : 2 ≤ xs.length <;>
    simp [jointGate, FactStatus.and_eq_established_iff, or_yes, h, FactStatus.ofBool,
      FactStatus.all_eq_established_iff, qualification_iff]

theorem lower_limit (q a b : Nat) :
    jointGate.expected .negated .established q [⟨.established, a⟩, ⟨.established, b⟩] =
      .established ↔ q ≤ min a b := by
  simp [joint_iff, Nat.le_min]

/-- 任意追加更高资质的单位也不能消除原单位的超范围。 -/
theorem no_upgrade (l c : FactStatus) (q : Nat) (x : Contractor) (xs ys : List Contractor)
    (h : x ∈ xs) (low : x.level < q) :
    jointGate.expected l c q (xs ++ ys) ≠ .established := by
  intro passed
  have every := (joint_iff ..).mp passed
  exact (Nat.not_le_of_lt low) (every.2.2 x (List.mem_append_left ys h)).2

theorem two_firms_boundary :
    jointGate.expected .established .negated 2 [⟨.established, 2⟩] = .negated ∧
    jointGate.expected .established .negated 2 [⟨.established, 2⟩, ⟨.established, 3⟩] = .established ∧
    jointGate.expected .established .negated 2 [⟨.established, 2⟩, ⟨.undetermined, 3⟩] =
      .undetermined := by decide

@[legal_source] def passText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 28, "1"⟩
  quotation := "禁止承包单位将其承包的全部建筑工程转包给他人，禁止承包单位将其承包的全部建筑工程肢解以后以分包的名义分别转包给他人。"

/-- 承包单位对已经承包的全部工程直接转给他人，或拆分后以分包名义分别转给他人。 -/
@[legal_model] def passThrough :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := passText
     methods := [.literal]
     conclusion := "全部工程整体转包与全部肢解后假借分包分别转包均受禁止。"
     scopeNote := "第一项输入须已核定全部工程直接转包。第二路径分别检查全量肢解、名义和实际转包。"
     externalFacts := ["全部直接转包", "全部肢解", "以分包名义", "向他人分别转包"] },
   fun direct entireSplit labelAsSub separate =>
     direct.or (entireSplit.and (labelAsSub.and separate))⟩

theorem pass_iff (d e l s : FactStatus) :
    passThrough.expected d e l s = .established ↔
      d = .established ∨ e = .established ∧ l = .established ∧ s = .established := by
  simp only [passThrough, or_yes, FactStatus.and_eq_established_iff]

theorem award_and_pass_differ :
    dividedAward.expected .established .negated 1 = .negated ∧
    passThrough.expected .negated .established .established .established = .established ∧
    passThrough.expected .negated .negated .established .established = .negated := by decide

@[legal_source] def subText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 29, "1"⟩
  quotation := "建筑工程总承包单位可以将承包工程中的部分工程发包给具有相应资质条件的分包单位；但是，除总承包合同中约定的分包外，必须经建设单位认可。施工总承包的，建筑工程主体结构的施工必须由总承包单位自行完成。"

@[legal_source] def prohibitionText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 29, "3"⟩
  quotation := "禁止总承包单位将工程分包给不具备相应资质条件的单位。禁止分包单位将其承包的工程再分包。"

/-- 总承包单位拟把某一部分交给分包单位。施工总承包和主体结构施工须各自认定。
partialWork 排除实质上转包全部工程的情形。 -/
@[legal_model] structure Subcontract where
  partialWork : FactStatus
  suitableQualification : FactStatus
  providedInContract : FactStatus
  ownerApproval : FactStatus
  generalConstruction : FactStatus
  structuralWork : FactStatus

@[legal_model] def subcontractGate : LegalModel (Subcontract → FactStatus) :=
  ⟨{ source := subText
     methods := [.literal, .systematic]
     supporting := [⟨prohibitionText, .relatedProvision, "总承包合同和建设单位均不能豁免分包单位资质。"⟩,
       ⟨passText, .relatedProvision, "转包全部工程不能当成部分工程分包。"⟩]
     conclusion := "限部分工程、有相应资质、合同已约定或建设单位认可，且未触及施工总承包主体结构自行完成要求。"
     scopeNote := "仅查建筑法字面要求，不判断钢结构、劳务等行政认定或合同效力。"
     externalFacts := ["部分工程", "分包资质", "总承包合同约定的具体分包", "建设单位认可", "施工总承包", "主体结构施工"] },
   fun f => FactStatus.all [f.partialWork, f.suitableQualification,
     f.providedInContract.or f.ownerApproval, (f.generalConstruction.and f.structuralWork).not]⟩

theorem subcontract_iff (f : Subcontract) :
    subcontractGate.expected f = .established ↔
      f.partialWork = .established ∧ f.suitableQualification = .established ∧
      (f.providedInContract = .established ∨ f.ownerApproval = .established) ∧
      (f.generalConstruction = .negated ∨ f.structuralWork = .negated) := by
  have h (a b : FactStatus) : a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    cases a <;> cases b <;> decide
  simp only [subcontractGate, FactStatus.all, FactStatus.and_eq_established_iff, or_yes,
    not_yes, h, and_true]

theorem approval_limits :
    subcontractGate.expected ⟨.established,.established,.established,.negated,.established,.negated⟩ =
      .established ∧
    subcontractGate.expected ⟨.established,.established,.negated,.established,.established,.negated⟩ =
      .established ∧
    subcontractGate.expected ⟨.established,.negated,.established,.established,.established,.negated⟩ =
      .negated ∧
    subcontractGate.expected ⟨.established,.established,.established,.established,.established,.established⟩ =
      .negated := by decide

/-- 总承包单位违法选任和分包单位再次分包分别判断。 -/
@[legal_model] def subBars : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := prohibitionText
     methods := [.literal]
     conclusion := "总包实际交给无相应资质的单位与分包单位再分包各有独立禁令。"
     scopeNote := "再分包须另核行为性质，不从初次分包违法推定。"
     externalFacts := ["总承包单位已经分包", "该分包单位有相应资质", "分包单位把所承包的工程再分包"] },
   fun awarded competent further => (awarded.and competent.not, further)⟩

theorem independent_bars :
    subBars.expected .established .negated .negated = (.established, .negated) ∧
    subBars.expected .established .established .established = (.negated, .established) ∧
    subBars.expected .established .undetermined .established = (.undetermined, .established) := by
  decide

@[legal_source] def liabilityText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 29, "2"⟩
  quotation := "建筑工程总承包单位按照总承包合同的约定对建设单位负责；分包单位按照分包合同的约定对总承包单位负责。总承包单位和分包单位就分包工程对建设单位承担连带责任。"

/-- 就同一履行事项，分开共同承包各方对承包合同履行的连带责任，
以及总包、分包就分包工程对建设单位的连带责任。 -/
@[legal_model] def jointLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := liabilityText
     methods := [.literal, .systematic]
     supporting := [⟨jointText, .relatedProvision, "共同承包各方以承包合同的履行为责任范围。"⟩]
     conclusion := "分别依已经形成的共同承包和分包关系，核对所问事项是否在相应连带责任范围内。"
     scopeNote := "以关系已成立且可据其追究履行责任为输入。不裁断无效合同、损害因果、数额、内部追偿。"
     externalFacts := ["有共同承包关系", "属承包合同履行", "有总包分包关系", "属分包工程对建设单位的责任"] },
   fun joint performance sub toOwnerOnPart =>
     (joint.and performance, sub.and toOwnerOnPart)⟩

theorem shared_scope (j p s o : FactStatus) :
    jointLiability.expected j p s o = (.established, .established) ↔
      (j = .established ∧ p = .established) ∧ (s = .established ∧ o = .established) := by
  simp [jointLiability, FactStatus.and_eq_established_iff]

theorem separate_scopes :
    jointLiability.expected .established .established .established .negated =
      (.established, .negated) ∧
    jointLiability.expected .negated .established .established .established =
      (.negated, .established) := by decide

/-! ## NormVerify 逐条原文—规则机器对照投影（第24至29条） -/

@[legal_source] def art24p1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", .ordinary 24, "1"⟩
  quotation := "提倡对建筑工程实行总承包，禁止将建筑工程肢解发包。"

@[legal_model, legal_non_action] inductive ContractingRuleClause where
  | art24p1AdvocateGeneralContracting
  | art24p1ForbidDismemberedAward
  | art24p2AllowIntegratedAward
  | art24p2ForbidSplitAward
  | art25ForbidDesignatingMaterials
  | art26p1HoldQualificationCertificate
  | art26p2ForbidExceedOrBorrowName
  | art26p2ForbidLendingCertificate
  | art27p1AllowJointContracting
  | art27p1JointPerformanceLiability
  | art27p2LowerQualificationLimit
  | art28DirectSublettingBar
  | art28DisguisedSublettingBar
  | art29p1AllowPartialSubcontract
  | art29p1MainStructureSelfPerform
  | art29p2GeneralContractorDuty
  | art29p2SubcontractorDuty
  | art29p2JointSubcontractLiability
  | art29p3ForbidUnqualifiedSubcontract
  | art29p3ForbidReSubcontract
  deriving DecidableEq, Repr

@[legal_model] def art24p1PurposeScope : LegalModel (List ContractingRuleClause) :=
  art24p1Text.literalModel
    "提倡对建筑工程实行总承包。"
    "对应第24条第1款前段关于实行总承包的倡导性规范。"
    [.art24p1AdvocateGeneralContracting]

@[legal_model] def art24p1PurposeMap : LegalModel.EnumerationMapping art24p1PurposeScope :=
  art24p1PurposeScope.mapSingleExplicit "提倡对建筑工程实行总承包" [.art24p1AdvocateGeneralContracting]

@[norm_projection] def art24p1PurposeProj : LegalModel.EnumerationProjection art24p1PurposeScope :=
  art24p1PurposeMap.statement .purpose "建筑工程发包活动"

@[legal_model] def art24p1ProhibitionScope : LegalModel (List ContractingRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_029", "2019-04-23"⟩ (.ordinary 24) "1"
    "禁止将建筑工程肢解发包。").literalModel
    "禁止将建筑工程肢解发包。"
    "对应第24条第1款后段关于禁止肢解发包的强制性规范。"
    [.art24p1ForbidDismemberedAward]

@[legal_model] def art24p1ProhibitionMap : LegalModel.EnumerationMapping art24p1ProhibitionScope :=
  art24p1ProhibitionScope.mapSingleExplicit "禁止将建筑工程肢解发包" [.art24p1ForbidDismemberedAward]

@[norm_projection] def art24p1ProhibitionProj : LegalModel.EnumerationProjection art24p1ProhibitionScope :=
  art24p1ProhibitionMap.statement .prohibition "发包单位"

@[legal_model] def art24p2PermScope : LegalModel (List ContractingRuleClause) :=
  ⟨dividedAward.reading, [.art24p2AllowIntegratedAward]⟩

@[legal_model] def art24p2PermMap : LegalModel.EnumerationMapping art24p2PermScope :=
  art24p2PermScope.mapSingleExplicit
    "建筑工程的发包单位可以将建筑工程的勘察、设计、施工、设备采购一并发包给一个工程总承包单位，也可以将建筑工程勘察、设计、施工、设备采购的一项或者多项发包给一个工程总承包单位"
    [.art24p2AllowIntegratedAward]

@[norm_projection] def art24p2PermProj : LegalModel.EnumerationProjection art24p2PermScope :=
  art24p2PermMap.statement .permission "建筑工程的发包单位"
    (decode := art24p2PermMap.decodeWrapped "建筑工程的发包单位")
    (paragraphRelations := [.permission, .prohibition])

@[legal_model] def art24p2BarScope : LegalModel (List ContractingRuleClause) :=
  ⟨dividedAward.reading, [.art24p2ForbidSplitAward]⟩

@[legal_model] def art24p2BarMap : LegalModel.EnumerationMapping art24p2BarScope :=
  art24p2BarScope.mapSingleExplicit
    "但是，不得将应当由一个承包单位完成的建筑工程肢解成若干部分发包给几个承包单位"
    [.art24p2ForbidSplitAward]

@[norm_projection] def art24p2BarProj : LegalModel.EnumerationProjection art24p2BarScope :=
  art24p2BarMap.statement .prohibition "发包单位"
    (decode := art24p2BarMap.decodeWrapped "但是，")
    (prerequisites := ["应当由一个承包单位完成的建筑工程"])
    (paragraphRelations := [.permission, .prohibition])

@[legal_model] def art25CondScope : LegalModel (List ContractingRuleClause) :=
  ⟨designation.reading, [.art25ForbidDesignatingMaterials]⟩

@[legal_model] def art25CondMap : LegalModel.EnumerationMapping art25CondScope :=
  art25CondScope.mapSingleExplicit "按照合同约定，建筑材料、建筑构配件和设备由工程承包单位采购的" [.art25ForbidDesignatingMaterials]

@[legal_model] def art25Scope : LegalModel (List ContractingRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_029", "2019-04-23"⟩ (.ordinary 25) "1"
    "发包单位不得指定承包单位购入用于工程的建筑材料、建筑构配件和设备或者指定生产厂、供应商。").literalModel
    "发包单位不得指定承包单位购入用于工程的建筑材料、建筑构配件和设备或者指定生产厂、供应商。"
    "对应第25条核心禁止句（前段合同约定采购前提已由 art25CondMap 映射）。"
    [.art25ForbidDesignatingMaterials]

@[legal_model] def art25Map : LegalModel.EnumerationMapping art25Scope :=
  art25Scope.mapSingleExplicit
    "发包单位不得指定承包单位购入用于工程的建筑材料、建筑构配件和设备或者指定生产厂、供应商"
    [.art25ForbidDesignatingMaterials]

@[norm_projection] def art25Proj : LegalModel.EnumerationProjection art25Scope :=
  art25Map.statement .prohibition "发包单位"
    (decode := art25Map.decodeWrapped "发包单位不得")
    (prerequisites := ["按照合同约定，建筑材料、建筑构配件和设备由工程承包单位采购"])

@[legal_model] def art26p1Scope : LegalModel (List ContractingRuleClause) :=
  ⟨qualified.reading, [.art26p1HoldQualificationCertificate]⟩

@[legal_model] def art26p1Map : LegalModel.EnumerationMapping art26p1Scope :=
  art26p1Scope.mapSingleExplicit
    "承包建筑工程的单位应当持有依法取得的资质证书，并在其资质等级许可的业务范围内承揽工程"
    [.art26p1HoldQualificationCertificate]

@[norm_projection] def art26p1Proj : LegalModel.EnumerationProjection art26p1Scope :=
  art26p1Map.statement .duty "承包建筑工程的单位"
    (decode := art26p1Map.decodeWrapped "承包建筑工程的单位应当")

@[legal_model] def art26p2ExceedScope : LegalModel (List ContractingRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_029", "2019-04-23"⟩ (.ordinary 26) "2"
    "禁止建筑施工企业超越本企业资质等级许可的业务范围或者以任何形式用其他建筑施工企业的名义承揽工程。").literalModel
    "禁止建筑施工企业超越本企业资质等级许可的业务范围或者以任何形式用其他建筑施工企业的名义承揽工程。"
    "对应第26条第2款前句禁止越级或借名承揽规范。"
    [.art26p2ForbidExceedOrBorrowName]

@[legal_model] def art26p2ExceedMap : LegalModel.EnumerationMapping art26p2ExceedScope :=
  art26p2ExceedScope.mapSingleExplicit
    "禁止建筑施工企业超越本企业资质等级许可的业务范围或者以任何形式用其他建筑施工企业的名义承揽工程"
    [.art26p2ForbidExceedOrBorrowName]

@[norm_projection] def art26p2ExceedProj : LegalModel.EnumerationProjection art26p2ExceedScope :=
  art26p2ExceedMap.statement .prohibition "建筑施工企业"
    (decode := art26p2ExceedMap.decodeWrapped "禁止建筑施工企业")

@[legal_model] def art26p2LendScope : LegalModel (List ContractingRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_029", "2019-04-23"⟩ (.ordinary 26) "2"
    "禁止建筑施工企业以任何形式允许其他单位或者个人使用本企业的资质证书、营业执照，以本企业的名义承揽工程。").literalModel
    "禁止建筑施工企业以任何形式允许其他单位或者个人使用本企业的资质证书、营业执照，以本企业的名义承揽工程。"
    "对应第26条第2款后句禁止出借资质证书、营业执照规范。"
    [.art26p2ForbidLendingCertificate]

@[legal_model] def art26p2LendMap : LegalModel.EnumerationMapping art26p2LendScope :=
  art26p2LendScope.mapSingleExplicit
    "禁止建筑施工企业以任何形式允许其他单位或者个人使用本企业的资质证书、营业执照，以本企业的名义承揽工程"
    [.art26p2ForbidLendingCertificate]

@[norm_projection] def art26p2LendProj : LegalModel.EnumerationProjection art26p2LendScope :=
  art26p2LendMap.statement .prohibition "建筑施工企业"
    (decode := art26p2LendMap.decodeWrapped "禁止建筑施工企业")

@[legal_model] def art27p1PermScope : LegalModel (List ContractingRuleClause) :=
  ⟨jointGate.reading, [.art27p1AllowJointContracting]⟩

@[legal_model] def art27p1PermMap : LegalModel.EnumerationMapping art27p1PermScope :=
  art27p1PermScope.mapSingleExplicit
    "大型建筑工程或者结构复杂的建筑工程，可以由两个以上的承包单位联合共同承包"
    [.art27p1AllowJointContracting]

@[norm_projection] def art27p1PermProj : LegalModel.EnumerationProjection art27p1PermScope :=
  art27p1PermMap.statement .permission "两个以上的承包单位"
    (decode := art27p1PermMap.decodeExact
      "联合共同承包大型建筑工程或者结构复杂的建筑工程"
      "大型建筑工程或者结构复杂的建筑工程，可以由两个以上的承包单位联合共同承包")
    (prerequisites := ["大型建筑工程或者结构复杂的建筑工程"])
    (paragraphRelations := [.permission, .duty])

@[legal_model] def art27p1LiabilityScope : LegalModel (List ContractingRuleClause) :=
  ⟨jointGate.reading, [.art27p1JointPerformanceLiability]⟩

@[legal_model] def art27p1LiabilityMap : LegalModel.EnumerationMapping art27p1LiabilityScope :=
  art27p1LiabilityScope.mapSingleExplicit "共同承包的各方对承包合同的履行承担连带责任" [.art27p1JointPerformanceLiability]

@[norm_projection] def art27p1LiabilityProj : LegalModel.EnumerationProjection art27p1LiabilityScope :=
  art27p1LiabilityMap.statement .duty "共同承包的各方"
    (decode := art27p1LiabilityMap.decodeWrapped "共同承包的各方")
    (paragraphRelations := [.permission, .duty])

@[legal_model] def art27p2Scope : LegalModel (List ContractingRuleClause) :=
  lowerText.literalModel
    "两个以上不同资质等级的单位实行联合共同承包的，应当按照资质等级低的单位的业务许可范围承揽工程。"
    "对应第27条第2款从低确定联合承包业务许可范围义务。"
    [.art27p2LowerQualificationLimit]

@[legal_model] def art27p2Map : LegalModel.EnumerationMapping art27p2Scope :=
  art27p2Scope.mapSingleExplicit
    "两个以上不同资质等级的单位实行联合共同承包的，应当按照资质等级低的单位的业务许可范围承揽工程"
    [.art27p2LowerQualificationLimit]

@[norm_projection] def art27p2Proj : LegalModel.EnumerationProjection art27p2Scope :=
  art27p2Map.statement .duty "两个以上不同资质等级的单位"
    (decode := art27p2Map.decodeWrapped "两个以上不同资质等级的单位实行联合共同承包的，应当")
    (prerequisites := ["实行联合共同承包"])

@[legal_model] def art28DirectScope : LegalModel (List ContractingRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_029", "2019-04-23"⟩ (.ordinary 28) "1"
    "禁止承包单位将其承包的全部建筑工程转包给他人").literalModel
    "禁止承包单位将其承包的全部建筑工程转包给他人。"
    "对应第28条前句禁止直接转包规范。"
    [.art28DirectSublettingBar]

@[legal_model] def art28DirectMap : LegalModel.EnumerationMapping art28DirectScope :=
  art28DirectScope.mapSingleExplicit "禁止承包单位将其承包的全部建筑工程转包给他人" [.art28DirectSublettingBar]

@[norm_projection] def art28DirectProj : LegalModel.EnumerationProjection art28DirectScope :=
  art28DirectMap.statement .prohibition "承包单位"
    (decode := art28DirectMap.decodeWrapped "禁止承包单位")

@[legal_model] def art28DisguisedScope : LegalModel (List ContractingRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_029", "2019-04-23"⟩ (.ordinary 28) "1"
    "禁止承包单位将其承包的全部建筑工程肢解以后以分包的名义分别转包给他人。").literalModel
    "禁止承包单位将其承包的全部建筑工程肢解以后以分包的名义分别转包给他人。"
    "对应第28条后句禁止肢解后以分包名义分别转包规范。"
    [.art28DisguisedSublettingBar]

@[legal_model] def art28DisguisedMap : LegalModel.EnumerationMapping art28DisguisedScope :=
  art28DisguisedScope.mapSingleExplicit "禁止承包单位将其承包的全部建筑工程肢解以后以分包的名义分别转包给他人" [.art28DisguisedSublettingBar]

@[norm_projection] def art28DisguisedProj : LegalModel.EnumerationProjection art28DisguisedScope :=
  art28DisguisedMap.statement .prohibition "承包单位"
    (decode := art28DisguisedMap.decodeWrapped "禁止承包单位")

@[legal_model] def art29p1PermScope : LegalModel (List ContractingRuleClause) :=
  ⟨subcontractGate.reading, [.art29p1AllowPartialSubcontract]⟩

@[legal_model] def art29p1PermMap : LegalModel.EnumerationMapping art29p1PermScope :=
  art29p1PermScope.mapSingleExplicit
    "建筑工程总承包单位可以将承包工程中的部分工程发包给具有相应资质条件的分包单位；但是，除总承包合同中约定的分包外，必须经建设单位认可"
    [.art29p1AllowPartialSubcontract]

@[norm_projection] def art29p1PermProj : LegalModel.EnumerationProjection art29p1PermScope :=
  art29p1PermMap.statement .permission "建筑工程总承包单位"
    (decode := art29p1PermMap.decodeWrapped
      "建筑工程总承包单位可以" "；但是，除总承包合同中约定的分包外，必须经建设单位认可")
    (exceptions := ["除总承包合同中约定的分包外，必须经建设单位认可"])
    (paragraphRelations := [.permission, .duty])

@[legal_model] def art29p1MainScope : LegalModel (List ContractingRuleClause) :=
  ⟨subcontractGate.reading, [.art29p1MainStructureSelfPerform]⟩

@[legal_model] def art29p1MainMap : LegalModel.EnumerationMapping art29p1MainScope :=
  art29p1MainScope.mapSingleExplicit
    "施工总承包的，建筑工程主体结构的施工必须由总承包单位自行完成"
    [.art29p1MainStructureSelfPerform]

@[norm_projection] def art29p1MainProj : LegalModel.EnumerationProjection art29p1MainScope :=
  art29p1MainMap.statement .duty "总承包单位"
    (decode := art29p1MainMap.decodeExact
      "自行完成建筑工程主体结构的施工"
      "施工总承包的，建筑工程主体结构的施工必须由总承包单位自行完成")
    (prerequisites := ["施工总承包"])
    (paragraphRelations := [.permission, .duty])

@[legal_model] def art29p2GeneralScope : LegalModel (List ContractingRuleClause) :=
  ⟨jointLiability.reading, [.art29p2GeneralContractorDuty]⟩

@[legal_model] def art29p2GeneralMap : LegalModel.EnumerationMapping art29p2GeneralScope :=
  art29p2GeneralScope.mapSingleExplicit "建筑工程总承包单位按照总承包合同的约定对建设单位负责" [.art29p2GeneralContractorDuty]

@[norm_projection] def art29p2GeneralProj : LegalModel.EnumerationProjection art29p2GeneralScope :=
  art29p2GeneralMap.statement .duty "建筑工程总承包单位"
    (decode := art29p2GeneralMap.decodeWrapped "建筑工程总承包单位")
    (paragraphRelations := [.duty, .duty, .duty])

@[legal_model] def art29p2SubScope : LegalModel (List ContractingRuleClause) :=
  ⟨jointLiability.reading, [.art29p2SubcontractorDuty]⟩

@[legal_model] def art29p2SubMap : LegalModel.EnumerationMapping art29p2SubScope :=
  art29p2SubScope.mapSingleExplicit "分包单位按照分包合同的约定对总承包单位负责" [.art29p2SubcontractorDuty]

@[norm_projection] def art29p2SubProj : LegalModel.EnumerationProjection art29p2SubScope :=
  art29p2SubMap.statement .duty "分包单位"
    (decode := art29p2SubMap.decodeWrapped "分包单位")
    (paragraphRelations := [.duty, .duty, .duty])

@[legal_model] def art29p2JointScope : LegalModel (List ContractingRuleClause) :=
  ⟨jointLiability.reading, [.art29p2JointSubcontractLiability]⟩

@[legal_model] def art29p2JointMap : LegalModel.EnumerationMapping art29p2JointScope :=
  art29p2JointScope.mapSingleExplicit "总承包单位和分包单位就分包工程对建设单位承担连带责任" [.art29p2JointSubcontractLiability]

@[norm_projection] def art29p2JointProj : LegalModel.EnumerationProjection art29p2JointScope :=
  art29p2JointMap.statement .duty "总承包单位和分包单位"
    (decode := art29p2JointMap.decodeWrapped "总承包单位和分包单位")
    (paragraphRelations := [.duty, .duty, .duty])

@[legal_model] def art29p3UnqualScope : LegalModel (List ContractingRuleClause) :=
  ⟨subBars.reading, [.art29p3ForbidUnqualifiedSubcontract]⟩

@[legal_model] def art29p3UnqualMap : LegalModel.EnumerationMapping art29p3UnqualScope :=
  art29p3UnqualScope.mapSingleExplicit "禁止总承包单位将工程分包给不具备相应资质条件的单位" [.art29p3ForbidUnqualifiedSubcontract]

@[norm_projection] def art29p3UnqualProj : LegalModel.EnumerationProjection art29p3UnqualScope :=
  art29p3UnqualMap.statement .prohibition "总承包单位"
    (decode := art29p3UnqualMap.decodeWrapped "禁止总承包单位")
    (paragraphRelations := [.prohibition, .prohibition])

@[legal_model] def art29p3ResubScope : LegalModel (List ContractingRuleClause) :=
  ⟨subBars.reading, [.art29p3ForbidReSubcontract]⟩

@[legal_model] def art29p3ResubMap : LegalModel.EnumerationMapping art29p3ResubScope :=
  art29p3ResubScope.mapSingleExplicit "禁止分包单位将其承包的工程再分包" [.art29p3ForbidReSubcontract]

@[norm_projection] def art29p3ResubProj : LegalModel.EnumerationProjection art29p3ResubScope :=
  art29p3ResubMap.statement .prohibition "分包单位"
    (decode := art29p3ResubMap.decodeWrapped "禁止分包单位")
    (paragraphRelations := [.prohibition, .prohibition])

end CnLaw.Semantics.Economic.Construction.JointContracting
