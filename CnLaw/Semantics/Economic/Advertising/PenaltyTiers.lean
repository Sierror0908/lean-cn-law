import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国广告法》第55、58、61、62、63、64、65条 ·
广告违法罚款档次、没收与不受理期限

2021-04-29 第二次修正并施行，全法共74条。原文逐字核对
仓库固定镜像的逐条规范层（CnLawNational.N.Economic.S022，
锚点 lexifina/china-law@8cfb75cfc5）。

本专题只核七条的罚款幅度与并列后果：第55条发布虚假广告
的广告主（第1款）与明知或者应知仍设计、制作、代理、发布
的广告经营者、广告发布者（第3款）两档罚款；第58条列举
行为的广告主（第1款）与明知或者应知的经营者、发布者
（第3款）两档罚款；第61条广告代言人没收违法所得并处
违法所得一倍以上二倍以下罚款；第62条违反第43条发送
广告与违反第44条第2款互联网广告未显著标明关闭标志的
罚款；第63条公共场所管理者等明知或者应知广告活动违法
不予制止的没收与按违法所得五万元分档罚款；第64条隐瞒
真实情况或者提供虚假材料申请审查与以欺骗、贿赂等不正当
手段取得批准的两条独立后果；第65条伪造、变造或者转让
广告审查批准文件的没收与罚款。

既有登记第15、16、18、22、28、34、38、44、45、46条不
重证。第55条第2款医疗机构吊销、第4款刑事责任，第57条
禁止类广告、第59、60条较低罚款，第66条信用档案、第67
至74条不在本专题内；施行效力不另设本地日期比较。

金额约定：罚款区间界限与广告费用、违法所得均以整数分
计。「三倍以上五倍以下」等倍数档的下限与上限分别为广告
费用或者违法所得的相应倍数，含本数。广告费用无法计算
或者明显偏低时改处固定金额档，此时广告费用数值不参与
计算。事实未定时按强克莱尼三值语义传播：未定只在可能
影响结论时使罚款区间无结果，已有并列触发确立或者已有
合取项被否定时不污染结果。罚款区间无结果只表示本条
触发未成立或者尚不能确定，不编码为零罚款，也不表示
行为人不负其他条款的责任。「可以吊销营业执照」「可以
由有关部门暂停广告发布业务」属裁量事项，不建模为必然
结论；责令停止发布、消除影响等非金额后果不在本专题
结论内。
-/

namespace CnLaw.Semantics.Economic.Advertising.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floorCents : Nat
  ceilingCents : Nat
  deriving DecidableEq, Repr

/-! ## 第55条：虚假广告 -/

/-- 第55条第1款：发布虚假广告的广告主，基准档处广告费用
三倍以上五倍以下罚款，广告费用无法计算或者明显偏低的处
二十万元以上一百万元以下；两年内有三次以上违法行为或者
有其他严重情节的，处广告费用五倍以上十倍以下，广告费用
无法计算或者明显偏低的处一百万元以上二百万元以下。
两年内三次以上与其他严重情节并列独立入参。 -/
@[legal_model] def article55Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      Nat → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 55, "1"⟩,
        "违反本法规定，发布虚假广告的，由市场监督管理部门责令停止发布广告，责令广告主在相应范围内消除影响，处广告费用三倍以上五倍以下的罚款，广告费用无法计算或者明显偏低的，处二十万元以上一百万元以下的罚款；两年内有三次以上违法行为或者有其他严重情节的，处广告费用五倍以上十倍以下的罚款，广告费用无法计算或者明显偏低的，处一百万元以上二百万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "发布虚假广告确立时，基准档为广告费用三倍至五倍（费用无法计算或者明显偏低时为二十万元至一百万元）；两年内三次以上违法行为或者其他严重情节任一确立时升为广告费用五倍至十倍（费用无法计算或者明显偏低时为一百万元至二百万元）。"
     scopeNote := "只核第55条第1款广告主罚款幅度；责令停止发布、消除影响、可以吊销营业执照与撤销审查批准文件不在本结论内；虚假广告、两年内三次以上的计数与严重情节认定属外部事实。"
     externalFacts := ["是否违反本法规定发布虚假广告",
       "是否属于本法第五十五条第一款所称两年内有三次以上违法行为",
       "是否属于本法第五十五条第一款所称其他严重情节",
       "广告费用是否属于本法第五十五条第一款所称无法计算或者明显偏低",
       "广告费用金额（整数分）"] },
   fun violation repeatOffense otherSerious feeUncalculable feeCents =>
     match violation, repeatOffense.or otherSerious, feeUncalculable with
     | .established, .established, .established =>
         some ⟨100000000, 200000000⟩
     | .established, .established, .negated =>
         some ⟨5 * feeCents, 10 * feeCents⟩
     | .established, .negated, .established =>
         some ⟨20000000, 100000000⟩
     | .established, .negated, .negated =>
         some ⟨3 * feeCents, 5 * feeCents⟩
     | _, _, _ => none⟩

theorem article55Paragraph1_base_fee (feeCents : Nat) :
    article55Paragraph1.expected .established .negated .negated
        .negated feeCents = some ⟨3 * feeCents, 5 * feeCents⟩ := rfl

theorem article55Paragraph1_base_fixed (feeCents : Nat) :
    article55Paragraph1.expected .established .negated .negated
        .established feeCents = some ⟨20000000, 100000000⟩ := rfl

theorem article55Paragraph1_serious_each_trigger (feeCents : Nat) :
    article55Paragraph1.expected .established .established .undetermined
        .negated feeCents = some ⟨5 * feeCents, 10 * feeCents⟩ ∧
      article55Paragraph1.expected .established .undetermined .established
        .established feeCents = some ⟨100000000, 200000000⟩ := by
  exact ⟨rfl, rfl⟩

theorem article55Paragraph1_undetermined_none (feeCents : Nat) :
    article55Paragraph1.expected .undetermined .negated .negated
        .negated feeCents = none ∧
      article55Paragraph1.expected .established .undetermined .negated
        .negated feeCents = none ∧
      article55Paragraph1.expected .established .negated .negated
        .undetermined feeCents = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article55Paragraph1_negated_none
    (repeatOffense otherSerious feeUncalculable : FactStatus) (feeCents : Nat) :
    article55Paragraph1.expected .negated repeatOffense otherSerious
        feeUncalculable feeCents = none := by
  cases repeatOffense <;> cases otherSerious <;> cases feeUncalculable <;> rfl

theorem article55Paragraph1_fee_irrelevant_when_uncalculable
    (fee1 fee2 : Nat) :
    article55Paragraph1.expected .established .negated .negated
        .established fee1 =
      article55Paragraph1.expected .established .negated .negated
        .established fee2 := rfl

theorem article55Paragraph1_tiers_meet (feeCents : Nat) :
    (article55Paragraph1.expected .established .negated .negated
        .negated feeCents).map FineRange.ceilingCents =
      (article55Paragraph1.expected .established .established .negated
        .negated feeCents).map FineRange.floorCents ∧
      (article55Paragraph1.expected .established .negated .negated
        .established feeCents).map FineRange.ceilingCents =
      (article55Paragraph1.expected .established .established .negated
        .established feeCents).map FineRange.floorCents := by
  exact ⟨rfl, rfl⟩

theorem article55Paragraph1_floor_le_ceiling
    (violation repeatOffense otherSerious feeUncalculable : FactStatus)
    (feeCents : Nat) (range : FineRange)
    (h : article55Paragraph1.expected violation repeatOffense otherSerious
      feeUncalculable feeCents = some range) :
    range.floorCents ≤ range.ceilingCents := by
  cases violation <;> cases repeatOffense <;> cases otherSerious <;>
    cases feeUncalculable <;> simp only [article55Paragraph1] at h <;>
    cases h <;> dsimp only <;> omega

theorem article55Paragraph1_complete
    (violation repeatOffense otherSerious feeUncalculable : FactStatus)
    (feeCents : Nat) :
    article55Paragraph1.expected violation repeatOffense otherSerious
        feeUncalculable feeCents =
      if violation = .established ∧
            (repeatOffense = .established ∨
              otherSerious = .established) ∧
            feeUncalculable = .established then
        some ⟨100000000, 200000000⟩
      else if violation = .established ∧
            (repeatOffense = .established ∨
              otherSerious = .established) ∧
            feeUncalculable = .negated then
        some ⟨5 * feeCents, 10 * feeCents⟩
      else if violation = .established ∧
            repeatOffense = .negated ∧ otherSerious = .negated ∧
            feeUncalculable = .established then
        some ⟨20000000, 100000000⟩
      else if violation = .established ∧
            repeatOffense = .negated ∧ otherSerious = .negated ∧
            feeUncalculable = .negated then
        some ⟨3 * feeCents, 5 * feeCents⟩
      else
        none := by
  cases violation <;> cases repeatOffense <;> cases otherSerious <;>
    cases feeUncalculable <;> rfl

/-- 第55条第3款结果：没收广告费用触发与罚款区间。 -/
@[legal_model] structure OperatorResult where
  confiscateFee : FactStatus
  fine : Option FineRange
  deriving DecidableEq, Repr

/-- 第55条第3款：广告经营者、广告发布者明知或者应知广告
虚假仍设计、制作、代理、发布的，没收广告费用并按与第1款
相同的两档罚款。明知与应知并列独立入参。 -/
@[legal_model] def article55Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → Nat → OperatorResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 55, "3"⟩,
        "广告经营者、广告发布者明知或者应知广告虚假仍设计、制作、代理、发布的，由市场监督管理部门没收广告费用，并处广告费用三倍以上五倍以下的罚款，广告费用无法计算或者明显偏低的，处二十万元以上一百万元以下的罚款；两年内有三次以上违法行为或者有其他严重情节的，处广告费用五倍以上十倍以下的罚款，广告费用无法计算或者明显偏低的，处一百万元以上二百万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "广告经营者或者广告发布者明知或者应知广告虚假仍设计、制作、代理、发布确立时，没收广告费用成立，罚款档次与第55条第1款相同。"
     scopeNote := "只核第55条第3款没收触发与罚款幅度；并可以暂停广告发布业务、吊销营业执照属裁量，不在本结论内；明知、应知与虚假认定属外部事实。"
     externalFacts := ["是否仍设计、制作、代理、发布虚假广告",
       "是否明知广告虚假", "是否应知广告虚假",
       "是否属于本法第五十五条第三款所称两年内有三次以上违法行为",
       "是否属于本法第五十五条第三款所称其他严重情节",
       "广告费用是否属于本法第五十五条第三款所称无法计算或者明显偏低",
       "广告费用金额（整数分）"] },
   fun violation knowing shouldKnow repeatOffense otherSerious
       feeUncalculable feeCents =>
     { confiscateFee := violation.and (knowing.or shouldKnow)
       fine :=
         match violation.and (knowing.or shouldKnow),
             repeatOffense.or otherSerious, feeUncalculable with
         | .established, .established, .established =>
             some ⟨100000000, 200000000⟩
         | .established, .established, .negated =>
             some ⟨5 * feeCents, 10 * feeCents⟩
         | .established, .negated, .established =>
             some ⟨20000000, 100000000⟩
         | .established, .negated, .negated =>
             some ⟨3 * feeCents, 5 * feeCents⟩
         | _, _, _ => none }⟩

theorem article55Paragraph3_knowing_each_independent (feeCents : Nat) :
    (article55Paragraph3.expected .established .established .undetermined
        .negated .negated .negated feeCents).fine =
        some ⟨3 * feeCents, 5 * feeCents⟩ ∧
      (article55Paragraph3.expected .established .undetermined .established
        .established .undetermined .established feeCents).fine =
        some ⟨100000000, 200000000⟩ ∧
      (article55Paragraph3.expected .established .established .undetermined
        .negated .negated .negated feeCents).confiscateFee =
        .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem article55Paragraph3_serious_tiers (feeCents : Nat) :
    (article55Paragraph3.expected .established .established .negated
        .established .negated .negated feeCents).fine =
        some ⟨5 * feeCents, 10 * feeCents⟩ ∧
      (article55Paragraph3.expected .established .negated .established
        .negated .established .established feeCents).fine =
        some ⟨100000000, 200000000⟩ ∧
      (article55Paragraph3.expected .established .established .negated
        .negated .negated .established feeCents).fine =
        some ⟨20000000, 100000000⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article55Paragraph3_unknown_no_fine (feeCents : Nat) :
    (article55Paragraph3.expected .established .negated .negated
        .established .established .negated feeCents).fine = none ∧
      (article55Paragraph3.expected .established .negated .negated
        .established .established .negated feeCents).confiscateFee =
        .negated ∧
      (article55Paragraph3.expected .established .undetermined .negated
        .negated .negated .negated feeCents).fine = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article55Paragraph3_confiscate_eq
    (violation knowing shouldKnow repeatOffense otherSerious
      feeUncalculable : FactStatus) (feeCents : Nat) :
    (article55Paragraph3.expected violation knowing shouldKnow
        repeatOffense otherSerious feeUncalculable feeCents).confiscateFee =
      violation.and (knowing.or shouldKnow) := rfl

theorem article55Paragraph3_knowing_only_complete_tiers (feeCents : Nat) :
    article55Paragraph3.expected .established .established .negated
          .negated .negated .negated feeCents =
        { confiscateFee := .established
          fine := some ⟨3 * feeCents, 5 * feeCents⟩ } ∧
      article55Paragraph3.expected .established .established .negated
          .negated .negated .established feeCents =
        { confiscateFee := .established
          fine := some ⟨20000000, 100000000⟩ } ∧
      article55Paragraph3.expected .established .established .negated
          .established .negated .negated feeCents =
        { confiscateFee := .established
          fine := some ⟨5 * feeCents, 10 * feeCents⟩ } ∧
      article55Paragraph3.expected .established .established .negated
          .negated .established .established feeCents =
        { confiscateFee := .established
          fine := some ⟨100000000, 200000000⟩ } := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article55Paragraph3_shouldKnow_only_complete_tiers
    (feeCents : Nat) :
    article55Paragraph3.expected .established .negated .established
          .negated .negated .negated feeCents =
        { confiscateFee := .established
          fine := some ⟨3 * feeCents, 5 * feeCents⟩ } ∧
      article55Paragraph3.expected .established .negated .established
          .negated .negated .established feeCents =
        { confiscateFee := .established
          fine := some ⟨20000000, 100000000⟩ } ∧
      article55Paragraph3.expected .established .negated .established
          .negated .established .negated feeCents =
        { confiscateFee := .established
          fine := some ⟨5 * feeCents, 10 * feeCents⟩ } ∧
      article55Paragraph3.expected .established .negated .established
          .established .negated .established feeCents =
        { confiscateFee := .established
          fine := some ⟨100000000, 200000000⟩ } := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article55Paragraph3_fine_complete
    (violation knowing shouldKnow repeatOffense otherSerious
      feeUncalculable : FactStatus) (feeCents : Nat) :
    (article55Paragraph3.expected violation knowing shouldKnow
        repeatOffense otherSerious feeUncalculable feeCents).fine =
      if violation = .established ∧
            (knowing = .established ∨ shouldKnow = .established) ∧
            (repeatOffense = .established ∨
              otherSerious = .established) ∧
            feeUncalculable = .established then
        some ⟨100000000, 200000000⟩
      else if violation = .established ∧
            (knowing = .established ∨ shouldKnow = .established) ∧
            (repeatOffense = .established ∨
              otherSerious = .established) ∧
            feeUncalculable = .negated then
        some ⟨5 * feeCents, 10 * feeCents⟩
      else if violation = .established ∧
            (knowing = .established ∨ shouldKnow = .established) ∧
            repeatOffense = .negated ∧ otherSerious = .negated ∧
            feeUncalculable = .established then
        some ⟨20000000, 100000000⟩
      else if violation = .established ∧
            (knowing = .established ∨ shouldKnow = .established) ∧
            repeatOffense = .negated ∧ otherSerious = .negated ∧
            feeUncalculable = .negated then
        some ⟨3 * feeCents, 5 * feeCents⟩
      else
        none := by
  cases violation <;> cases knowing <;> cases shouldKnow <;>
    cases repeatOffense <;> cases otherSerious <;>
    cases feeUncalculable <;>
    rfl

/-! ## 第58条：列举行为 -/

/-- 第58条第1款：有本条列举行为之一的广告主，基准档处
广告费用一倍以上三倍以下罚款，广告费用无法计算或者明显
偏低的处十万元以上二十万元以下；情节严重的处广告费用
三倍以上五倍以下，广告费用无法计算或者明显偏低的处
二十万元以上一百万元以下。 -/
@[legal_model] def article58Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat →
      Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 58, "1"⟩,
        "有下列行为之一的，由市场监督管理部门责令停止发布广告，责令广告主在相应范围内消除影响，处广告费用一倍以上三倍以下的罚款，广告费用无法计算或者明显偏低的，处十万元以上二十万元以下的罚款；情节严重的，处广告费用三倍以上五倍以下的罚款，广告费用无法计算或者明显偏低的，处二十万元以上一百万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "广告主有第58条第1款列举行为之一确立时，基准档为广告费用一倍至三倍（费用无法计算或者明显偏低时为十万元至二十万元）；情节严重确立时升为广告费用三倍至五倍（费用无法计算或者明显偏低时为二十万元至一百万元）。"
     scopeNote := "只核第58条第1款广告主罚款幅度；列举行为的具体认定、情节严重认定属外部事实；责令停止发布、消除影响、可以吊销营业执照与撤销审查批准文件不在本结论内。"
     externalFacts := ["是否有本法第五十八条第一款列举行为之一",
       "是否属于本法第五十八条第一款所称情节严重",
       "广告费用是否属于本法第五十八条第一款所称无法计算或者明显偏低",
       "广告费用金额（整数分）"] },
   fun violation serious feeUncalculable feeCents =>
     match violation, serious, feeUncalculable with
     | .established, .established, .established =>
         some ⟨20000000, 100000000⟩
     | .established, .established, .negated =>
         some ⟨3 * feeCents, 5 * feeCents⟩
     | .established, .negated, .established =>
         some ⟨10000000, 20000000⟩
     | .established, .negated, .negated =>
         some ⟨feeCents, 3 * feeCents⟩
     | _, _, _ => none⟩

theorem article58Paragraph1_tiers (feeCents : Nat) :
    article58Paragraph1.expected .established .negated .negated feeCents =
        some ⟨feeCents, 3 * feeCents⟩ ∧
      article58Paragraph1.expected .established .negated .established
        feeCents = some ⟨10000000, 20000000⟩ ∧
      article58Paragraph1.expected .established .established .negated
        feeCents = some ⟨3 * feeCents, 5 * feeCents⟩ ∧
      article58Paragraph1.expected .established .established .established
        feeCents = some ⟨20000000, 100000000⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article58Paragraph1_undetermined_and_negated_none
    (feeCents : Nat) :
    article58Paragraph1.expected .established .undetermined .negated
        feeCents = none ∧
      article58Paragraph1.expected .established .negated .undetermined
        feeCents = none ∧
      article58Paragraph1.expected .negated .established .established
        feeCents = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article58Paragraph1_tiers_meet (feeCents : Nat) :
    (article58Paragraph1.expected .established .negated .negated
        feeCents).map FineRange.ceilingCents =
      (article58Paragraph1.expected .established .established .negated
        feeCents).map FineRange.floorCents ∧
      (article58Paragraph1.expected .established .negated .established
        feeCents).map FineRange.ceilingCents =
      (article58Paragraph1.expected .established .established .established
        feeCents).map FineRange.floorCents := by
  exact ⟨rfl, rfl⟩

theorem article58Paragraph1_below_article55_base (feeCents : Nat) :
    (article58Paragraph1.expected .established .negated .negated
        feeCents).map FineRange.ceilingCents =
      (article55Paragraph1.expected .established .negated .negated
        .negated feeCents).map FineRange.floorCents := rfl

theorem article58Paragraph1_complete
    (violation serious feeUncalculable : FactStatus) (feeCents : Nat) :
    article58Paragraph1.expected violation serious feeUncalculable
        feeCents =
      if violation = .established ∧ serious = .established ∧
            feeUncalculable = .established then
        some ⟨20000000, 100000000⟩
      else if violation = .established ∧ serious = .established ∧
            feeUncalculable = .negated then
        some ⟨3 * feeCents, 5 * feeCents⟩
      else if violation = .established ∧ serious = .negated ∧
            feeUncalculable = .established then
        some ⟨10000000, 20000000⟩
      else if violation = .established ∧ serious = .negated ∧
            feeUncalculable = .negated then
        some ⟨feeCents, 3 * feeCents⟩
      else
        none := by
  cases violation <;> cases serious <;> cases feeUncalculable <;>
    rfl

/-- 第58条第3款：广告经营者、广告发布者明知或者应知有
本条第1款规定违法行为仍设计、制作、代理、发布的，没收
广告费用并按与第1款相同的两档罚款。 -/
@[legal_model] def article58Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → Nat → OperatorResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 58, "3"⟩,
        "广告经营者、广告发布者明知或者应知有本条第一款规定违法行为仍设计、制作、代理、发布的，由市场监督管理部门没收广告费用，并处广告费用一倍以上三倍以下的罚款，广告费用无法计算或者明显偏低的，处十万元以上二十万元以下的罚款；情节严重的，处广告费用三倍以上五倍以下的罚款，广告费用无法计算或者明显偏低的，处二十万元以上一百万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "广告经营者或者广告发布者明知或者应知有第58条第1款违法行为仍设计、制作、代理、发布确立时，没收广告费用成立，罚款档次与第58条第1款相同。"
     scopeNote := "只核第58条第3款没收触发与罚款幅度；并可以暂停广告发布业务、吊销营业执照属裁量，不在本结论内；明知、应知与列举行为认定属外部事实。"
     externalFacts := ["是否仍设计、制作、代理、发布有本法第五十八条第一款规定违法行为的广告",
       "是否明知有本法第五十八条第一款规定违法行为",
       "是否应知有本法第五十八条第一款规定违法行为",
       "是否属于本法第五十八条第三款所称情节严重",
       "广告费用是否属于本法第五十八条第三款所称无法计算或者明显偏低",
       "广告费用金额（整数分）"] },
   fun violation knowing shouldKnow serious feeUncalculable feeCents =>
     { confiscateFee := violation.and (knowing.or shouldKnow)
       fine :=
         match violation.and (knowing.or shouldKnow), serious,
             feeUncalculable with
         | .established, .established, .established =>
             some ⟨20000000, 100000000⟩
         | .established, .established, .negated =>
             some ⟨3 * feeCents, 5 * feeCents⟩
         | .established, .negated, .established =>
             some ⟨10000000, 20000000⟩
         | .established, .negated, .negated =>
             some ⟨feeCents, 3 * feeCents⟩
         | _, _, _ => none }⟩

theorem article58Paragraph3_serious_tiers (feeCents : Nat) :
    (article58Paragraph3.expected .established .established .negated
        .established .established feeCents).fine =
        some ⟨20000000, 100000000⟩ ∧
      (article58Paragraph3.expected .established .negated .established
        .established .negated feeCents).fine =
        some ⟨3 * feeCents, 5 * feeCents⟩ ∧
      (article58Paragraph3.expected .established .established .negated
        .negated .established feeCents).fine =
        some ⟨10000000, 20000000⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article58Paragraph3_knowing_and_unknown (feeCents : Nat) :
    (article58Paragraph3.expected .established .undetermined .established
        .negated .negated feeCents).fine =
        some ⟨feeCents, 3 * feeCents⟩ ∧
      (article58Paragraph3.expected .established .negated .negated
        .established .negated feeCents).fine = none ∧
      (article58Paragraph3.expected .established .negated .negated
        .established .negated feeCents).confiscateFee = .negated := by
  exact ⟨rfl, rfl, rfl⟩

theorem article58Paragraph3_confiscate_eq
    (violation knowing shouldKnow serious feeUncalculable : FactStatus)
    (feeCents : Nat) :
    (article58Paragraph3.expected violation knowing shouldKnow serious
        feeUncalculable feeCents).confiscateFee =
      violation.and (knowing.or shouldKnow) := rfl

theorem article58Paragraph3_knowing_only_complete_tiers (feeCents : Nat) :
    article58Paragraph3.expected .established .established .negated
          .negated .negated feeCents =
        { confiscateFee := .established
          fine := some ⟨feeCents, 3 * feeCents⟩ } ∧
      article58Paragraph3.expected .established .established .negated
          .negated .established feeCents =
        { confiscateFee := .established
          fine := some ⟨10000000, 20000000⟩ } ∧
      article58Paragraph3.expected .established .established .negated
          .established .negated feeCents =
        { confiscateFee := .established
          fine := some ⟨3 * feeCents, 5 * feeCents⟩ } ∧
      article58Paragraph3.expected .established .established .negated
          .established .established feeCents =
        { confiscateFee := .established
          fine := some ⟨20000000, 100000000⟩ } := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article58Paragraph3_shouldKnow_only_complete_tiers
    (feeCents : Nat) :
    article58Paragraph3.expected .established .negated .established
          .negated .negated feeCents =
        { confiscateFee := .established
          fine := some ⟨feeCents, 3 * feeCents⟩ } ∧
      article58Paragraph3.expected .established .negated .established
          .negated .established feeCents =
        { confiscateFee := .established
          fine := some ⟨10000000, 20000000⟩ } ∧
      article58Paragraph3.expected .established .negated .established
          .established .negated feeCents =
        { confiscateFee := .established
          fine := some ⟨3 * feeCents, 5 * feeCents⟩ } ∧
      article58Paragraph3.expected .established .negated .established
          .established .established feeCents =
        { confiscateFee := .established
          fine := some ⟨20000000, 100000000⟩ } := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article58Paragraph3_fine_complete
    (violation knowing shouldKnow serious feeUncalculable : FactStatus)
    (feeCents : Nat) :
    (article58Paragraph3.expected violation knowing shouldKnow serious
        feeUncalculable feeCents).fine =
      if violation = .established ∧
            (knowing = .established ∨ shouldKnow = .established) ∧
            serious = .established ∧
            feeUncalculable = .established then
        some ⟨20000000, 100000000⟩
      else if violation = .established ∧
            (knowing = .established ∨ shouldKnow = .established) ∧
            serious = .established ∧
            feeUncalculable = .negated then
        some ⟨3 * feeCents, 5 * feeCents⟩
      else if violation = .established ∧
            (knowing = .established ∨ shouldKnow = .established) ∧
            serious = .negated ∧
            feeUncalculable = .established then
        some ⟨10000000, 20000000⟩
      else if violation = .established ∧
            (knowing = .established ∨ shouldKnow = .established) ∧
            serious = .negated ∧
            feeUncalculable = .negated then
        some ⟨feeCents, 3 * feeCents⟩
      else
        none := by
  cases violation <;> cases knowing <;> cases shouldKnow <;>
    cases serious <;> cases feeUncalculable <;>
    rfl

/-! ## 第61条：广告代言人 -/

/-- 第61条结果：没收违法所得触发与罚款区间。 -/
@[legal_model] structure EndorserResult where
  confiscateIncome : FactStatus
  fine : Option FineRange
  deriving DecidableEq, Repr

/-- 第61条：广告代言人有本条列举情形之一的，没收违法
所得，并处违法所得一倍以上二倍以下的罚款。 -/
@[legal_model] def article61 :
    LegalModel (FactStatus → Nat → EndorserResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 61, "1"⟩,
        "广告代言人有下列情形之一的，由市场监督管理部门没收违法所得，并处违法所得一倍以上二倍以下的罚款"⟩
     methods := [.literal]
     conclusion := "广告代言人有第61条列举情形之一确立时，没收违法所得成立，罚款为违法所得一倍至二倍；情形被否定时本条不触发，未定时没收结论未定且罚款区间无结果。"
     scopeNote := "只核第61条没收触发与罚款幅度；列举情形的具体认定与违法所得核定属外部事实。"
     externalFacts := ["广告代言人是否有本法第六十一条列举情形之一",
       "违法所得金额（整数分）"] },
   fun listed incomeCents =>
     match listed with
     | .established =>
         { confiscateIncome := .established
           fine := some ⟨incomeCents, 2 * incomeCents⟩ }
     | .negated =>
         { confiscateIncome := .negated, fine := none }
     | .undetermined =>
         { confiscateIncome := .undetermined, fine := none }⟩

theorem article61_established (incomeCents : Nat) :
    article61.expected .established incomeCents =
      { confiscateIncome := .established
        fine := some ⟨incomeCents, 2 * incomeCents⟩ } := rfl

theorem article61_negated_undetermined (incomeCents : Nat) :
    article61.expected .negated incomeCents =
        { confiscateIncome := .negated, fine := none } ∧
      article61.expected .undetermined incomeCents =
        { confiscateIncome := .undetermined, fine := none } := by
  exact ⟨rfl, rfl⟩

theorem article61_zero_income :
    (article61.expected .established 0).fine = some ⟨0, 0⟩ := rfl

theorem article61_floor_le_ceiling (incomeCents : Nat)
    (range : FineRange)
    (h : (article61.expected .established incomeCents).fine =
      some range) :
    range.floorCents ≤ range.ceilingCents := by
  simp only [article61] at h
  cases h
  dsimp only
  omega

theorem article61_complete (listed : FactStatus) (incomeCents : Nat) :
    article61.expected listed incomeCents =
      if listed = .established then
        { confiscateIncome := .established
          fine := some ⟨incomeCents, 2 * incomeCents⟩ }
      else if listed = .negated then
        { confiscateIncome := .negated, fine := none }
      else
        { confiscateIncome := .undetermined, fine := none } := by
  cases listed <;> rfl

/-! ## 第62条：发送广告与互联网广告关闭标志 -/

/-- 第62条：违反第43条规定发送广告的，对广告主处五千元
以上三万元以下罚款（第1款）；违反第44条第2款规定利用
互联网发布广告未显著标明关闭标志确保一键关闭的，责令
改正，对广告主处五千元以上三万元以下罚款（第2款）。
两款行为并列独立入参，分别给出罚款区间。 -/
@[legal_model] def article62 :
    LegalModel (FactStatus → FactStatus →
      Option FineRange × Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 62, "1"⟩,
        "违反本法第四十三条规定发送广告的，由有关部门责令停止违法行为，对广告主处五千元以上三万元以下的罚款"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_022", "2021-04-29", 62, "2"⟩,
       "违反本法第四十四条第二款规定，利用互联网发布广告，未显著标明关闭标志，确保一键关闭的，由市场监督管理部门责令改正，对广告主处五千元以上三万元以下的罚款"⟩,
       .relatedProvision, "第62条第2款与第1款罚款幅度相同，触发行为不同。"⟩]
     conclusion := "违反第43条发送广告与违反第44条第2款未显著标明关闭标志两项行为各自确立时，分别对广告主处五千元至三万元罚款；一项未定不阻断另一项已确立的区间。"
     scopeNote := "只核第62条两款罚款幅度；责令停止违法行为、责令改正不在本结论内；第43条、第44条第2款行为认定属外部事实。"
     externalFacts := ["是否违反本法第四十三条规定发送广告",
       "是否违反本法第四十四条第二款规定利用互联网发布广告未显著标明关闭标志确保一键关闭"] },
   fun sendingViolation closingViolation =>
     (match sendingViolation with
      | .established => some ⟨500000, 3000000⟩
      | _ => none,
      match closingViolation with
      | .established => some ⟨500000, 3000000⟩
      | _ => none)⟩

theorem article62_each_independent :
    article62.expected .established .undetermined =
        (some ⟨500000, 3000000⟩, none) ∧
      article62.expected .undetermined .established =
        (none, some ⟨500000, 3000000⟩) ∧
      article62.expected .established .negated =
        (some ⟨500000, 3000000⟩, none) ∧
      article62.expected .negated .established =
        (none, some ⟨500000, 3000000⟩) ∧
      article62.expected .negated .negated = (none, none) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article62_complete
    (sendingViolation closingViolation : FactStatus) :
    article62.expected sendingViolation closingViolation =
      (if sendingViolation = .established then
          some ⟨500000, 3000000⟩
        else
          none,
        if closingViolation = .established then
          some ⟨500000, 3000000⟩
        else
          none) := by
  cases sendingViolation <;> cases closingViolation <;> rfl

theorem article62_first_some_iff
    (sendingViolation closingViolation : FactStatus) :
    (article62.expected sendingViolation closingViolation).1 =
        some ⟨500000, 3000000⟩ ↔
      sendingViolation = .established := by
  cases sendingViolation <;> cases closingViolation <;> decide

theorem article62_second_some_iff
    (sendingViolation closingViolation : FactStatus) :
    (article62.expected sendingViolation closingViolation).2 =
        some ⟨500000, 3000000⟩ ↔
      closingViolation = .established := by
  cases sendingViolation <;> cases closingViolation <;> decide

/-! ## 第63条：不予制止 -/

/-- 第63条：违反第45条规定，公共场所的管理者和电信业务
经营者、互联网信息服务提供者明知或者应知广告活动违法
不予制止的，没收违法所得，违法所得五万元以上的并处违法
所得一倍以上三倍以下罚款，违法所得不足五万元的并处
一万元以上五万元以下罚款。主体、明知、应知、不予制止
分别入参。 -/
@[legal_model] def article63 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      Nat → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 63, "1"⟩,
        "违反本法第四十五条规定，公共场所的管理者和电信业务经营者、互联网信息服务提供者，明知或者应知广告活动违法不予制止的，由市场监督管理部门没收违法所得，违法所得五万元以上的，并处违法所得一倍以上三倍以下的罚款，违法所得不足五万元的，并处一万元以上五万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "公共场所管理者或者电信业务经营者、互联网信息服务提供者明知或者应知广告活动违法不予制止确立时，违法所得五万元以上（含五万元）罚款为违法所得一倍至三倍，不足五万元时为一万元至五万元。"
     scopeNote := "只核第63条罚款幅度；没收违法所得与情节严重停止相关业务不在本结论内；主体类别、明知、应知、不予制止与违法所得核定属外部事实。"
     externalFacts := ["行为主体是否为公共场所的管理者或者电信业务经营者、互联网信息服务提供者",
       "是否明知广告活动违法", "是否应知广告活动违法",
       "是否不予制止违法广告活动",
       "违法所得金额（整数分）"] },
   fun subject knowing shouldKnow notStopped incomeCents =>
     match subject.and ((knowing.or shouldKnow).and notStopped) with
     | .established =>
         if 5000000 ≤ incomeCents then
           some ⟨incomeCents, 3 * incomeCents⟩
         else
           some ⟨1000000, 5000000⟩
     | _ => none⟩

theorem article63_at_threshold :
    article63.expected .established .established .undetermined
        .established 5000000 = some ⟨5000000, 15000000⟩ := rfl

theorem article63_below_threshold :
    article63.expected .established .undetermined .established
        .established 4999999 = some ⟨1000000, 5000000⟩ := rfl

theorem article63_threshold_floor_meets_below_ceiling :
    (article63.expected .established .established .negated
        .established 5000000).map FineRange.floorCents =
      (article63.expected .established .established .negated
        .established 4999999).map FineRange.ceilingCents := rfl

theorem article63_above_threshold (incomeCents : Nat)
    (h : 5000000 ≤ incomeCents) :
    article63.expected .established .established .negated
        .established incomeCents =
      some ⟨incomeCents, 3 * incomeCents⟩ := by
  simp only [article63, FactStatus.and, FactStatus.or]
  simp [h]

theorem article63_gate_none (incomeCents : Nat) :
    article63.expected .negated .established .established
        .established incomeCents = none ∧
      article63.expected .established .negated .negated
        .established incomeCents = none ∧
      article63.expected .established .established .negated
        .undetermined incomeCents = none ∧
      article63.expected .established .undetermined .negated
        .established incomeCents = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article63_below_threshold_all (incomeCents : Nat)
    (h : incomeCents < 5000000) :
    article63.expected .established .established .negated
          .established incomeCents = some ⟨1000000, 5000000⟩ ∧
      article63.expected .established .negated .established
          .established incomeCents = some ⟨1000000, 5000000⟩ := by
  have h' : ¬ 5000000 ≤ incomeCents := Nat.not_le.mpr h
  simp only [article63, FactStatus.and, FactStatus.or]
  simp [h']

theorem article63_zero_income_lower :
    article63.expected .established .established .negated
          .established 0 = some ⟨1000000, 5000000⟩ ∧
      article63.expected .established .negated .established
          .established 0 = some ⟨1000000, 5000000⟩ := by
  exact ⟨rfl, rfl⟩

theorem article63_complete
    (subject knowing shouldKnow notStopped : FactStatus)
    (incomeCents : Nat) :
    article63.expected subject knowing shouldKnow notStopped incomeCents =
      if subject = .established ∧
            (knowing = .established ∨ shouldKnow = .established) ∧
            notStopped = .established then
        if 5000000 ≤ incomeCents then
          some ⟨incomeCents, 3 * incomeCents⟩
        else
          some ⟨1000000, 5000000⟩
      else
        none := by
  cases subject <;> cases knowing <;> cases shouldKnow <;>
    cases notStopped <;> simp [article63, FactStatus.and, FactStatus.or]

theorem article63_none_iff
    (subject knowing shouldKnow notStopped : FactStatus)
    (incomeCents : Nat) :
    article63.expected subject knowing shouldKnow notStopped incomeCents =
        none ↔
      ¬ (subject = .established ∧
          (knowing = .established ∨ shouldKnow = .established) ∧
          notStopped = .established) := by
  rw [article63_complete]
  constructor
  · intro hnone hgate
    rw [ite_eq_left hgate] at hnone
    split at hnone <;> simp at hnone
  · intro hnot
    rw [ite_eq_right hnot]

/-! ## 第64条：广告审查申请与批准 -/

/-- 第64条结果：两条独立后果分别给出，不合并期限。 -/
@[legal_model] structure ReviewResult where
  concealNonAcceptYears : Option Nat
  fraudFine : Option FineRange
  fraudNonAcceptYears : Option Nat
  deriving DecidableEq, Repr

/-- 第64条：隐瞒真实情况或者提供虚假材料申请广告审查的，
不予受理或者不予批准，予以警告，一年内不受理该申请人的
广告审查申请；以欺骗、贿赂等不正当手段取得广告审查批准
的，予以撤销，处十万元以上二十万元以下罚款，三年内不
受理该申请人的广告审查申请。两类行为并列独立入参。 -/
@[legal_model] def article64 :
    LegalModel (FactStatus → FactStatus → ReviewResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 64, "1"⟩,
        "违反本法规定，隐瞒真实情况或者提供虚假材料申请广告审查的，广告审查机关不予受理或者不予批准，予以警告，一年内不受理该申请人的广告审查申请；以欺骗、贿赂等不正当手段取得广告审查批准的，广告审查机关予以撤销，处十万元以上二十万元以下的罚款，三年内不受理该申请人的广告审查申请"⟩
     methods := [.literal]
     conclusion := "隐瞒真实情况或者提供虚假材料申请审查确立时一年内不受理其申请且本条不设罚款；以欺骗、贿赂等不正当手段取得批准确立时处十万元至二十万元罚款且三年内不受理其申请；两项同时确立时分别成立，条文未规定合并期限。"
     scopeNote := "只核第64条不受理年限与罚款幅度；不予受理或者不予批准的选择、警告、撤销批准不在本结论内；两类行为认定属外部事实。"
     externalFacts := ["是否隐瞒真实情况或者提供虚假材料申请广告审查",
       "是否以欺骗、贿赂等不正当手段取得广告审查批准"] },
   fun conceal fraud =>
     { concealNonAcceptYears :=
         match conceal with
         | .established => some 1
         | _ => none
       fraudFine :=
         match fraud with
         | .established => some ⟨10000000, 20000000⟩
         | _ => none
       fraudNonAcceptYears :=
         match fraud with
         | .established => some 3
         | _ => none }⟩

theorem article64_conceal_only :
    article64.expected .established .negated =
      { concealNonAcceptYears := some 1
        fraudFine := none
        fraudNonAcceptYears := none } := rfl

theorem article64_fraud_only :
    article64.expected .negated .established =
      { concealNonAcceptYears := none
        fraudFine := some ⟨10000000, 20000000⟩
        fraudNonAcceptYears := some 3 } := rfl

theorem article64_both_independent :
    article64.expected .established .established =
      { concealNonAcceptYears := some 1
        fraudFine := some ⟨10000000, 20000000⟩
        fraudNonAcceptYears := some 3 } ∧
      article64.expected .undetermined .established =
        { concealNonAcceptYears := none
          fraudFine := some ⟨10000000, 20000000⟩
          fraudNonAcceptYears := some 3 } ∧
      article64.expected .established .undetermined =
        { concealNonAcceptYears := some 1
          fraudFine := none
          fraudNonAcceptYears := none } := by
  exact ⟨rfl, rfl, rfl⟩

theorem article64_complete (conceal fraud : FactStatus) :
    article64.expected conceal fraud =
      { concealNonAcceptYears :=
          if conceal = .established then some 1 else none
        fraudFine :=
          if fraud = .established then
            some ⟨10000000, 20000000⟩
          else
            none
        fraudNonAcceptYears :=
          if fraud = .established then some 3 else none } := by
  cases conceal <;> cases fraud <;> rfl

/-! ## 第65条：伪造、变造、转让审查批准文件 -/

/-- 第65条结果：没收违法所得触发与罚款区间。 -/
@[legal_model] structure ForgeryResult where
  confiscateIncome : FactStatus
  fine : Option FineRange
  deriving DecidableEq, Repr

/-- 第65条：伪造、变造或者转让广告审查批准文件的，没收
违法所得，并处一万元以上十万元以下的罚款。三类行为并列
独立入参。 -/
@[legal_model] def article65 :
    LegalModel (FactStatus → FactStatus → FactStatus → ForgeryResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_022", "2021-04-29", 65, "1"⟩,
        "违反本法规定，伪造、变造或者转让广告审查批准文件的，由市场监督管理部门没收违法所得，并处一万元以上十万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "伪造、变造、转让广告审查批准文件任一确立时，没收违法所得成立，罚款为一万元至十万元；三项均被否定时本条不触发。"
     scopeNote := "只核第65条没收触发与罚款幅度；三类行为的具体认定属外部事实。"
     externalFacts := ["是否伪造广告审查批准文件",
       "是否变造广告审查批准文件",
       "是否转让广告审查批准文件"] },
   fun forge alter transfer =>
     match (forge.or alter).or transfer with
     | .established =>
         { confiscateIncome := .established
           fine := some ⟨1000000, 10000000⟩ }
     | .negated =>
         { confiscateIncome := .negated, fine := none }
     | .undetermined =>
         { confiscateIncome := .undetermined, fine := none }⟩

theorem article65_each_independent :
    article65.expected .established .undetermined .undetermined =
        { confiscateIncome := .established
          fine := some ⟨1000000, 10000000⟩ } ∧
      article65.expected .undetermined .established .undetermined =
        { confiscateIncome := .established
          fine := some ⟨1000000, 10000000⟩ } ∧
      article65.expected .undetermined .undetermined .established =
        { confiscateIncome := .established
          fine := some ⟨1000000, 10000000⟩ } ∧
      article65.expected .negated .negated .established =
        { confiscateIncome := .established
          fine := some ⟨1000000, 10000000⟩ } := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article65_complete (forge alter transfer : FactStatus) :
    article65.expected forge alter transfer =
      if forge = .established ∨ alter = .established ∨
            transfer = .established then
        { confiscateIncome := .established
          fine := some ⟨1000000, 10000000⟩ }
      else if forge = .negated ∧ alter = .negated ∧
            transfer = .negated then
        { confiscateIncome := .negated, fine := none }
      else
        { confiscateIncome := .undetermined, fine := none } := by
  cases forge <;> cases alter <;> cases transfer <;>
    rfl

theorem article65_confiscate_eq (forge alter transfer : FactStatus) :
    (article65.expected forge alter transfer).confiscateIncome =
      (forge.or alter).or transfer := by
  cases forge <;> cases alter <;> cases transfer <;> rfl

theorem article65_fine_some_iff (forge alter transfer : FactStatus) :
    (article65.expected forge alter transfer).fine =
        some ⟨1000000, 10000000⟩ ↔
      forge = .established ∨ alter = .established ∨
        transfer = .established := by
  cases forge <;> cases alter <;> cases transfer <;>
    decide

theorem article65_negated_undetermined :
    article65.expected .negated .negated .negated =
        { confiscateIncome := .negated, fine := none } ∧
      article65.expected .undetermined .negated .negated =
        { confiscateIncome := .undetermined, fine := none } := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Economic.Advertising.PenaltyTiers
