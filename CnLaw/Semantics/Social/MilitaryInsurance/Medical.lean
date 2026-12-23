import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国军人保险法》退役医疗保险
2012-04-27 通过，按全国目录施行日 2012-07-01 标识版本。
原文 https://rsj.gz.gov.cn/zcfg/flfg/content/post_7993648.html
第20、21条区分缴费和补助依据，第32条第1款衔接代扣，第23条处理职工医保。
-/

namespace CnLaw.Semantics.MilitaryInsurance
open CnLaw CnLaw.Organization

@[legal_source] def art20p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_021", "2012-04-27", .ordinary 20, "1"⟩
  quotation := "参加军人退役医疗保险的军官、文职干部和士官应当缴纳军人退役医疗保险费，国家按照个人缴纳的军人退役医疗保险费的同等数额给予补助。"
@[legal_source] def art20p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_021", "2012-04-27", .ordinary 20, "2"⟩
  quotation := "义务兵和供给制学员不缴纳军人退役医疗保险费，国家按照规定的标准给予军人退役医疗保险补助。"
@[legal_source] def art21p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_021", "2012-04-27", .ordinary 21, "1"⟩
  quotation := "军人退役医疗保险个人缴费标准和国家补助标准，由中国人民解放军总后勤部会同国务院有关部门，按照国家规定的缴费比例、军人工资水平等因素确定。"

/-- 保留第20条原称。other 表示已知不属明列身份，none 表示身份未核。 -/
@[legal_model, legal_non_action] inductive Role where
  | officer | civilianCadre | nco | conscript | supplyCadet | other
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非第20条明列身份的外部归类，用作适用范围外边界"] Role.other

/-- 金额待核不影响已确定的缴费义务。outside 只表示本条没有触发。 -/
@[legal_model, legal_non_action] inductive Financing where
  | contributory (matchedFen : Option Nat)
  | exempt (standardFen : Option Nat)
  | outside
  | pending
  deriving DecidableEq, Repr

attribute [legal_auxiliary "缴费与补助计算结果分类构造子，非条文明列枚举词项"]
  Financing.contributory Financing.exempt Financing.outside Financing.pending

/-- 参保条件只修饰第一款三类主体。paid 是已核实的个人缴纳额，不是工资。 -/
@[legal_model] def finance (role : Option Role) (insured : FactStatus)
    (paid standard : Option Nat) : Financing :=
  match role with
  | some .officer | some .civilianCadre | some .nco =>
    match insured with
    | .established => .contributory paid
    | .negated => .outside
    | .undetermined => .pending
  | some .conscript | some .supplyCadet => .exempt standard
  | some .other => .outside
  | none => .pending

@[legal_model] def financingRule :
    LegalModel (Option Role → FactStatus → Option Nat → Option Nat → Financing) :=
  ⟨{ source := art20p1
     methods := [.literal, .systematic]
     supporting := [⟨art20p2, .relatedProvision, "同条第二款另列不缴费且按标准补助的两类人。"⟩,
       ⟨art21p1, .relatedProvision, "同版第21条另定标准的确定机制，不从工资反推比例。"⟩]
     conclusion := "参保军官、文职干部、士官应缴费，国家按个人缴纳额等额补助。义务兵和供给制学员不缴费，国家按规定标准补助。"
     assumptions := ["按分输入，金额缺证保留 none。零仅检验等额关系，不判定足额缴纳。"]
     scopeNote := "限第20条身份和该险种，不裁断欠费、支付时点或身份沿革。"
     externalFacts := ["身份、参保事实、个人缴纳额和适用标准金额。"] },
   finance⟩

theorem matching_iff (r : Option Role) (i : FactStatus) (p s a : Option Nat) :
    finance r i p s = .contributory a ↔
    (r = some .officer ∨ r = some .civilianCadre ∨ r = some .nco) ∧
      i = .established ∧ p = a := by
  cases r with
  | none => simp [finance]
  | some r => cases r <;> cases i <;> simp [finance]

theorem exemption_iff (r : Option Role) (i : FactStatus) (p s a : Option Nat) :
    finance r i p s = .exempt a ↔
    (r = some .conscript ∨ r = some .supplyCadet) ∧ s = a := by
  cases r with
  | none => simp [finance]
  | some r => cases r <;> cases i <;> simp [finance]

theorem pending_iff (r : Option Role) (i : FactStatus) (p s : Option Nat) :
    finance r i p s = .pending ↔ r = none ∨
      ((r = some .officer ∨ r = some .civilianCadre ∨ r = some .nco) ∧ i = .undetermined) := by
  cases r with
  | none => simp [finance]
  | some r => cases r <;> cases i <;> simp [finance]

@[legal_source] def art32p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_021", "2012-04-27", .ordinary 32, "1"⟩
  quotation := "军人应当缴纳的保险费，由其所在单位代扣代缴。"

/-- 只判断本险种是否触发军人所在单位代扣代缴义务，非履行记录。 -/
@[legal_model] def unitWithholding : Financing → FactStatus
  | .contributory _ => .established
  | .exempt _ | .outside => .negated
  | .pending => .undetermined

@[legal_model] def withholdingRule : LegalModel (Financing → FactStatus) :=
  ⟨{ source := art32p1
     methods := [.systematic]
     supporting := [⟨art20p1, .relatedProvision, "本险种应缴主体。"⟩,
       ⟨art20p2, .relatedProvision, "不缴费者无此项代扣。"⟩]
     conclusion := "所在单位代扣代缴取决于个人应缴义务，不取决于国家补助数额。"
     scopeNote := "仅第20条产生的保险费，不及配偶或其他险种。"
     externalFacts := ["军人身份和参保情况。"] },
   unitWithholding⟩

theorem withholding_iff (r : Option Role) (i : FactStatus) (p s : Option Nat) :
    unitWithholding (finance r i p s) = .established ↔
    (r = some .officer ∨ r = some .civilianCadre ∨ r = some .nco) ∧ i = .established := by
  cases r with
  | none => simp [finance, unitWithholding]
  | some r => cases r <;> cases i <;> simp [finance, unitWithholding]

/-- 合成边界。免缴不等于补助为零，未核金额也不消灭代扣义务。 -/
example :
    finance (some .officer) .established (some 0) (some 9) = .contributory (some 0) ∧
    finance (some .nco) .established (some 1) (some 9) = .contributory (some 1) ∧
    finance (some .conscript) .undetermined (some 0) (some 9) = .exempt (some 9) ∧
    finance (some .supplyCadet) .negated (some 1) none = .exempt none ∧
    unitWithholding (finance (some .civilianCadre) .established none none) = .established ∧
    unitWithholding (finance (some .officer) .negated none none) = .negated ∧
    unitWithholding (finance none .established none none) = .undetermined := by decide

@[legal_source] def art23p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_021", "2012-04-27", .ordinary 23, "1"⟩
  quotation := "军人退出现役后参加职工基本医疗保险的，由军队后勤（联勤）机关财务部门将军人退役医疗保险关系和相应资金转入地方社会保险经办机构，地方社会保险经办机构办理相应的转移接续手续。"

/-- 军队后勤（联勤）机关财务部门转关系及资金，地方社保经办机构接续。 -/
@[legal_model] def transferDuty (released employeeCoverAfter : FactStatus) : FactStatus :=
  released.and employeeCoverAfter

@[legal_model] def transferRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art23p1
     methods := [.literal]
     conclusion := "退出现役且其后参加职工基本医疗保险，触发军方转出关系及相应资金和地方经办机构接续的成套义务。"
     scopeNote := "只判两方义务共同触发，不推定实际履行或其他医保路径。"
     externalFacts := ["是否退出现役、退役后是否参加职工基本医疗保险。"] },
   transferDuty⟩

theorem transfer_iff (r e : FactStatus) :
    transferDuty r e = .established ↔ r = .established ∧ e = .established :=
  FactStatus.and_eq_established_iff r e

theorem transfer_pending_iff (r e : FactStatus) :
    transferDuty r e = .undetermined ↔
      r ≠ .negated ∧ e ≠ .negated ∧ (r = .undetermined ∨ e = .undetermined) := by
  cases r <;> cases e <;> decide

@[legal_source] def art23p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_021", "2012-04-27", .ordinary 23, "2"⟩
  quotation := "军人服现役年限视同职工基本医疗保险缴费年限，与入伍前和退出现役后参加职工基本医疗保险的缴费年限合并计算。"

/-- 在职工医保年限核算中单独计算，不把手续完成或实际个人缴费设为门槛。 -/
@[legal_model] def credited (prior active later : Option Nat) : Option Nat := do
  let a ← prior
  let b ← active
  let c ← later
  return a + b + c

@[legal_model] def creditRule : LegalModel (Option Nat → Option Nat → Option Nat → Option Nat) :=
  ⟨{ source := art23p2
     methods := [.literal]
     conclusion := "职工医保缴费年限合并时，服现役年限视同缴费，计入入伍前、退役后两段缴费年限之和。"
     assumptions := ["各段采用同一精确计量单位，合成例用月。无该段为零，未知则总数待核。"]
     scopeNote := "仅核算职工医保年限，不决定折算、待遇门槛或接续手续状态。"
     externalFacts := ["已核定的前后职工医保缴费时长和服现役时长。"] },
   credited⟩

theorem missing_period_iff (a b c : Option Nat) :
    credited a b c = none ↔ a = none ∨ b = none ∨ c = none := by
  cases a <;> cases b <;> cases c <;> simp [credited]

/-- 对任意前后缴费时长，遗漏服现役段恰在该段为零时不影响总数。 -/
theorem service_omission_iff (a b c : Nat) :
    credited (some a) (some b) (some c) = some (a + c) ↔ b = 0 := by
  simp [credited]

theorem service_credit (a b c extra : Nat) :
    credited (some a) (some (b + extra)) (some c) = some (a + b + c + extra) := by
  simp [credited]
  omega

example :
    transferDuty .established .undetermined = .undetermined ∧
    transferDuty .established .negated = .negated ∧
    credited (some 0) (some 1) (some 0) = some 1 ∧
    credited (some 2) (some 3) (some 4) = some 9 ∧
    credited (some 2) none (some 4) = none := by decide

section NormVerifyProjections

@[legal_model] def art20p1RoleScope : LegalModel (List Role) :=
  art20p1.literalModel "第20条第1款明列三类应缴费身份。" "仅映射第20条第1款明列身份。"
    [.officer, .civilianCadre, .nco]
@[legal_model] def art20p1RoleMap : LegalModel.EnumerationMapping art20p1RoleScope :=
  art20p1RoleScope.mapAtoms [("军官", .officer), ("文职干部", .civilianCadre), ("士官", .nco)]

@[legal_model] def art20p2RoleScope : LegalModel (List Role) :=
  art20p2.literalModel "第20条第2款明列两类免缴费身份。" "仅映射第20条第2款明列身份。"
    [.conscript, .supplyCadet]
@[legal_model] def art20p2RoleMap : LegalModel.EnumerationMapping art20p2RoleScope :=
  art20p2RoleScope.mapAtoms [("义务兵", .conscript), ("供给制学员", .supplyCadet)]

@[legal_model, legal_non_action] inductive MedicalNormClause where
  | nvArt20P1R1
  | nvArt20P1R2
  | nvArt20P2R1
  | nvArt20P2R2
  | nvArt23P1R1
  | nvArt23P2R1
  | nvArt32P1R1
  | nvArt32P2R1
  deriving DecidableEq

@[legal_model] def nvArt20P1R1Model : LegalModel (List MedicalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_021", "2012-04-27"⟩ 20 "1"
    "参加军人退役医疗保险的军官、文职干部和士官应当缴纳军人退役医疗保险费，国家按照个人缴纳的军人退役医疗保险费的同等数额给予补助。").literalModel
    "第20条（1）条文规范语义映射。"
    "仅承接第20条（1）对应条文原文。"
    [.nvArt20P1R1]
@[legal_model] def nvArt20P1R1Map : LegalModel.EnumerationMapping nvArt20P1R1Model :=
  nvArt20P1R1Model.mapSingleExplicit "参加军人退役医疗保险的军官、文职干部和士官应当缴纳军人退役医疗保险费，国家按照个人缴纳的军人退役医疗保险费的同等数额给予补助" [.nvArt20P1R1]
@[norm_projection] def nvArt20P1R1Projection : LegalModel.EnumerationProjection nvArt20P1R1Model :=
  nvArt20P1R1Map.statement .duty "参加军人退役医疗保险的军官、文职干部和士官"
    (decode := nvArt20P1R1Map.decodeExact "缴纳军人退役医疗保险费" "参加军人退役医疗保险的军官、文职干部和士官应当缴纳军人退役医疗保险费，国家按照个人缴纳的军人退役医疗保险费的同等数额给予补助")

@[legal_model] def nvArt20P1R2Model : LegalModel (List MedicalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_021", "2012-04-27"⟩ 20 "1"
    "国家按照个人缴纳的军人退役医疗保险费的同等数额给予补助。").literalModel
    "第20条（1）条文规范语义映射。"
    "仅承接第20条（1）对应条文原文。"
    [.nvArt20P1R2]
@[legal_model] def nvArt20P1R2Map : LegalModel.EnumerationMapping nvArt20P1R2Model :=
  nvArt20P1R2Model.mapSingleExplicit "国家按照个人缴纳的军人退役医疗保险费的同等数额给予补助" [.nvArt20P1R2]
@[norm_projection] def nvArt20P1R2Projection : LegalModel.EnumerationProjection nvArt20P1R2Model :=
  nvArt20P1R2Map.statement .right "参加军人退役医疗保险的军官、文职干部和士官"
    (decode := nvArt20P1R2Map.decodeExact "获得国家按照个人缴纳的军人退役医疗保险费的同等数额给予的补助" "国家按照个人缴纳的军人退役医疗保险费的同等数额给予补助")
    (quantityConstraint := some "个人缴纳的军人退役医疗保险费的同等数额")

@[legal_model] def nvArt20P2R1Model : LegalModel (List MedicalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_021", "2012-04-27"⟩ 20 "2"
    "义务兵和供给制学员不缴纳军人退役医疗保险费，国家按照规定的标准给予军人退役医疗保险补助。").literalModel
    "第20条（2）条文规范语义映射。"
    "仅承接第20条（2）对应条文原文。"
    [.nvArt20P2R1]
@[legal_model] def nvArt20P2R1Map : LegalModel.EnumerationMapping nvArt20P2R1Model :=
  nvArt20P2R1Model.mapSingleExplicit "义务兵和供给制学员不缴纳军人退役医疗保险费，国家按照规定的标准给予军人退役医疗保险补助" [.nvArt20P2R1]
@[norm_projection] def nvArt20P2R1Projection : LegalModel.EnumerationProjection nvArt20P2R1Model :=
  nvArt20P2R1Map.statement .exemption "义务兵和供给制学员"
    (decode := nvArt20P2R1Map.decodeExact "不缴纳军人退役医疗保险费" "义务兵和供给制学员不缴纳军人退役医疗保险费，国家按照规定的标准给予军人退役医疗保险补助")

@[legal_model] def nvArt20P2R2Model : LegalModel (List MedicalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_021", "2012-04-27"⟩ 20 "2"
    "国家按照规定的标准给予军人退役医疗保险补助。").literalModel
    "第20条（2）条文规范语义映射。"
    "仅承接第20条（2）对应条文原文。"
    [.nvArt20P2R2]
@[legal_model] def nvArt20P2R2Map : LegalModel.EnumerationMapping nvArt20P2R2Model :=
  nvArt20P2R2Model.mapSingleExplicit "国家按照规定的标准给予军人退役医疗保险补助" [.nvArt20P2R2]
@[norm_projection] def nvArt20P2R2Projection : LegalModel.EnumerationProjection nvArt20P2R2Model :=
  nvArt20P2R2Map.statement .right "义务兵和供给制学员"
    (decode := nvArt20P2R2Map.decodeExact "获得国家按照规定的标准给予的军人退役医疗保险补助" "国家按照规定的标准给予军人退役医疗保险补助")
    (quantityConstraint := some "规定的标准")

@[legal_model] def nvArt23P1R1Model : LegalModel (List MedicalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_021", "2012-04-27"⟩ 23 "1"
    "军人退出现役后参加职工基本医疗保险的，由军队后勤（联勤）机关财务部门将军人退役医疗保险关系和相应资金转入地方社会保险经办机构，地方社会保险经办机构办理相应的转移接续手续。").literalModel
    "第23条（1）条文规范语义映射。"
    "仅承接第23条（1）对应条文原文。"
    [.nvArt23P1R1]
@[legal_model] def nvArt23P1R1Map : LegalModel.EnumerationMapping nvArt23P1R1Model :=
  nvArt23P1R1Model.mapSingleExplicit "军人退出现役后参加职工基本医疗保险的，由军队后勤（联勤）机关财务部门将军人退役医疗保险关系和相应资金转入地方社会保险经办机构，地方社会保险经办机构办理相应的转移接续手续"
  [.nvArt23P1R1]
@[norm_projection] def nvArt23P1R1Projection : LegalModel.EnumerationProjection nvArt23P1R1Model :=
  nvArt23P1R1Map.statement .procedure "军队后勤（联勤）机关财务部门、地方社会保险经办机构"
    (decode := nvArt23P1R1Map.decodeExact "将军人退役医疗保险关系和相应资金转入地方社会保险经办机构，地方社会保险经办机构办理相应的转移接续手续" "军人退出现役后参加职工基本医疗保险的，由军队后勤（联勤）机关财务部门将军人退役医疗保险关系和相应资金转入地方社会保险经办机构，地方社会保险经办机构办理相应的转移接续手续")
    (prerequisites := ["军人退出现役后参加职工基本医疗保险"])

@[legal_model] def nvArt23P2R1Model : LegalModel (List MedicalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_021", "2012-04-27"⟩ 23 "2"
    "军人服现役年限视同职工基本医疗保险缴费年限，与入伍前和退出现役后参加职工基本医疗保险的缴费年限合并计算。").literalModel
    "第23条（2）条文规范语义映射。"
    "仅承接第23条（2）对应条文原文。"
    [.nvArt23P2R1]
@[legal_model] def nvArt23P2R1Map : LegalModel.EnumerationMapping nvArt23P2R1Model :=
  nvArt23P2R1Model.mapSingleExplicit "军人服现役年限视同职工基本医疗保险缴费年限，与入伍前和退出现役后参加职工基本医疗保险的缴费年限合并计算" [.nvArt23P2R1]
@[norm_projection] def nvArt23P2R1Projection : LegalModel.EnumerationProjection nvArt23P2R1Model :=
  nvArt23P2R1Map.statement .other "军人"
    (decode := nvArt23P2R1Map.decodeExact "服现役年限视同职工基本医疗保险缴费年限，与入伍前和退出现役后参加职工基本医疗保险的缴费年限合并计算" "军人服现役年限视同职工基本医疗保险缴费年限，与入伍前和退出现役后参加职工基本医疗保险的缴费年限合并计算")

@[legal_model] def nvArt32P1R1Model : LegalModel (List MedicalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_021", "2012-04-27"⟩ 32 "1"
    "军人应当缴纳的保险费，由其所在单位代扣代缴。").literalModel
    "第32条（1）条文规范语义映射。"
    "仅承接第32条（1）对应条文原文。"
    [.nvArt32P1R1]
@[legal_model] def nvArt32P1R1Map : LegalModel.EnumerationMapping nvArt32P1R1Model :=
  nvArt32P1R1Model.mapSingleExplicit "军人应当缴纳的保险费，由其所在单位代扣代缴" [.nvArt32P1R1]
@[norm_projection] def nvArt32P1R1Projection : LegalModel.EnumerationProjection nvArt32P1R1Model :=
  nvArt32P1R1Map.statement .duty "军人所在单位"
    (decode := nvArt32P1R1Map.decodeExact "代扣代缴军人应当缴纳的保险费" "军人应当缴纳的保险费，由其所在单位代扣代缴")

@[legal_model] def nvArt32P2R1Model : LegalModel (List MedicalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_021", "2012-04-27"⟩ 32 "2"
    "随军未就业的军人配偶应当缴纳的保险费，由军人所在单位代扣代缴。").literalModel
    "第32条（2）条文规范语义映射。"
    "仅承接第32条（2）对应条文原文。"
    [.nvArt32P2R1]
@[legal_model] def nvArt32P2R1Map : LegalModel.EnumerationMapping nvArt32P2R1Model :=
  nvArt32P2R1Model.mapSingleExplicit "随军未就业的军人配偶应当缴纳的保险费，由军人所在单位代扣代缴" [.nvArt32P2R1]
@[norm_projection] def nvArt32P2R1Projection : LegalModel.EnumerationProjection nvArt32P2R1Model :=
  nvArt32P2R1Map.statement .duty "军人所在单位"
    (decode := nvArt32P2R1Map.decodeExact "代扣代缴随军未就业的军人配偶应当缴纳的保险费" "随军未就业的军人配偶应当缴纳的保险费，由军人所在单位代扣代缴")

end NormVerifyProjections

end CnLaw.Semantics.MilitaryInsurance
