import CnLaw.Semantics.Social.LaborContract.LaborContract
import CnLaw.Semantics.Economic.Taxation.IncomeTax
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilCodeTimeEffect
import CnLaw.Semantics.CivilCommercial.Family.BridePriceRules

/-!
最高人民法院指导性案例（第 18 号、第 183 号）与最高人民法院两件司法解释
（法释〔2020〕15号《民法典时间效力规定》、法释〔2024〕1号《涉彩礼纠纷规定》）回放校验。
运行：`lake env lean --run scripts/judgments/guiding_cases_labor_and_time_effect.lean`
金额统一以“分”计（1 元 = 100 分）。任一核对与预期不符即返回非零退出码。
-/

open CnLaw.Semantics.LaborContract
open CnLaw.Semantics.IncomeTax
open CnLaw.Semantics.CivilCodeTimeEffect
open CnLaw.Semantics.BridePriceRules

private def checkEq {α : Type} [DecidableEq α] [Repr α]
    (label : String) (actual expected : α) : IO Bool := do
  let ok := decide (actual = expected)
  let tag := if ok then "一致" else "差异"
  IO.println s!"[{tag}] {label}  实际={repr actual}  预期={repr expected}"
  return ok

/--
最高人民法院指导性案例 18 号（2013 年第 5 批之二）：
中兴通讯（杭州）有限责任公司诉王鹏劳动合同纠纷案，浙江省杭州市滨江区人民法院
（2011）杭滨民初字第 885 号民事判决。
官方裁判要点：劳动者在用人单位等级考核中居于末位等次（本案 C 类（含 C1、C2）合计占 10%），
不等同于《劳动合同法》第 40 条第（二）项“不能胜任工作”，且因分销科解散转岗不能证明系因不胜任工作转岗，
用人单位单方解除构成违法解除，须依《劳动合同法》第 87 条支付经济补偿标准二倍（2N）的赔偿金（扣除已支付部分）。
-/
private def guidingCase18 : IO Bool := do
  -- 说明（参数反推一致性检验）：公开判决文本载明 2005-07 入职、基本工资每月 3,840 元（销售岗另有提成/绩效未单独拆列），
  -- 用人单位已支付部分经济补偿金，生效判决判付违法解除赔偿金余额 36,596.28 元。
  -- 在“折算工龄 6 年、已付补偿恰为 1N、前 12 个月实发月均工资低于杭州三倍社平上限”的显式反推假设下，
  -- 对应反推月均工资为 6,099.38 元（609,938 分），验证 2N = 2 × 1N 且扣除 1N 后差额恰与判决余额 36,596.28 元一致。
  let tenure : Tenure := ⟨6, 0⟩
  let impliedAvgWageFen := 609_938
  let localAvgFen := 350_000
  let nFen := severanceFen tenure impliedAvgWageFen localAvgFen
  let twoNFen := unlawfulTerminationDamagesFen tenure impliedAvgWageFen localAvgFen
  let okRatio ← checkEq "指导性案例18号：违法解除赔偿金严格等于经济补偿 2N" twoNFen (2 * nFen)
  let okBalance ← checkEq "指导性案例18号（显式反推一致性校验）：扣除 1N 后余额匹配判决 36,596.28 元（分）"
    (twoNFen - nFen) 3_659_628
  return okRatio && okBalance

/--
最高人民法院指导性案例 183 号（2022 年第 32 批之五）：
房玥诉中美联泰大都会人寿保险有限公司劳动合同纠纷案，上海市第二中级人民法院
（2018）沪 02 民终 11292 号民事判决（2019-03-04 作出，维持一审（2018）沪 0101 民初 10726 号第一项并改判支持年终奖）。
- 官方裁判要点：劳动合同解除非因劳动者单方过失或主动辞职所致，且劳动者已完成年度工作任务，
  用人单位不能证明其业绩不达标的，劳动者主张支付年终奖的应予支持。
- 裁判结果中的量化判项：
  1. 维持一审关于 2017 年 8–12 月共 5 个月未续签书面劳动合同二倍工资差额 192,500 元（月薪 38,500 元 × 5）；
  2. 改判支付 2017 年度税前年终奖 138,600 元（2019-03-04 终审生效后支付，适用 2019 年起施行的财税〔2018〕164号表）。
-/
private def guidingCase183 : IO Bool := do
  -- 1. 核对裁判结果中的 5 个月未签书面劳动合同二倍工资差额 192,500 元：
  -- 说明：LaborContract.doubleWagePenaltyMonths 按第 82 条第 1 款“入职首月宽限 + 最多 11 个月”建模；
  -- 本案系前份合同 2017-06-30 期满后未续签（2017-07 至 2017-12 共 6 个月，上海实务自期满次月满一个月起计 5 个月），
  -- 计罚月数与 doubleWagePenaltyMonths 6 = 5 在数值上一致。
  let penaltyMonths := doubleWagePenaltyMonths 6
  let monthlyWageFen := 3_850_000  -- 38,500 元/月
  let diffFen := penaltyMonths * monthlyWageFen
  let okDiff ← checkEq "指导性案例183号：5个月未续签书面劳动合同二倍工资差额（分）" diffFen 19_250_000
  -- 2. 补充税后模型分析（判决仅裁定税前 138,600 元，以下为 2019-03-04 判决后按财税〔2018〕164号单独计税模型的延伸复算）：
  -- 138,600 元（月均 11,550 元）落入 10% 档（速算扣除 210 元），税额 13,650 元，税后 124,950 元；
  -- 若奖金高至 144,001 元，则触发 144,000→144,001 元年终奖税后断崖（反少拿 13,199.20 元）。
  let bonusNet := bonusSeparateNetFen 13_860_000
  let okBonusNet ← checkEq "指导性案例183号（补充税后复算）：138,600元税前年终奖单独计税税后净额（分）" bonusNet 12_495_000
  let okCliff ← checkEq "指导性案例183号（断崖对照）：144,001元税后净额低于144,000元"
    (decide (bonusSeparateNetFen 14_400_100 < bonusSeparateNetFen 14_400_000)) true
  return okDiff && okBonusNet && okCliff

/-- 最高人民法院《民法典时间效力规定》（法释〔2020〕15号）与《涉彩礼纠纷规定》（法释〔2024〕1号）核心边界回放。 -/
private def judicialInterpretationReplays : IO Bool := do
  -- 法释〔2020〕15号第5条：施行前已终审案件再审不适用民法典
  let okRetrial ← checkEq "时间效力第5条：施行前已终审再审不溯及"
    (resolveGeneral ⟨true, .beforeCommencement, .gap, true, false, true, false⟩) .oldLaw
  -- 法释〔2020〕15号第23条：跨法公证遗嘱（2018公证 + 2021新遗嘱 + 2021死亡）适用民法典最后遗嘱
  let okWill ← checkEq "时间效力第23条：施行后新遗嘱适用民法典第1142条第3款"
    (resolveArt23NotarizedWill false 20180501 20210201 20210601) .civilCodeLatestWill
  -- 法释〔2020〕15号第25条与第27条：前提完备下的临界切换校验
  let okArt25 ← checkEq "时间效力第25条：施行前知悉自施行日起算一年"
    (resolveArt25TerminationWindow ⟨false, true, true, true, true, 20201231⟩) .oneYearFromCommencement
  let okArt27 ← checkEq "时间效力第27条：施行前成立且已届满之保证合同旧法过渡期间"
    (art27SupportedTransitionalMonths ⟨false, true, true, .ambiguous, 23⟩,
     art27SupportedTransitionalMonths ⟨false, true, true, .ambiguous, 24⟩)
    (some 24, none)
  -- 法释〔2024〕1号第4条：离婚诉讼不得将父母列为共同当事人，婚约财产纠纷可列实际给付/接收父母
  let okParty ← checkEq "涉彩礼第4条：婚约财产纠纷与离婚纠纷主体二分"
    (parentsCanBeCoParties .engagementProperty true, parentsCanBeCoParties .divorceAction true)
    (true, false)
  -- 法释〔2024〕1号第5条联动婚姻家庭编解释（一）第5条：未离婚门槛、生活困难支持返还、离婚后单要件不足边界
  let okBride ← checkEq "涉彩礼第5条：未离婚门槛、生活困难支持与双要件但书边界"
    (decideReturn ⟨.customBridePrice, true, true, false, false, true, true⟩,
     decideReturn ⟨.customBridePrice, true, true, true, true, false, false⟩,
     decideReturn ⟨.customBridePrice, true, true, true, false, true, false⟩,
     decideReturn ⟨.customBridePrice, true, true, true, false, true, true⟩)
    (.requiresDivorceCondition, .returnSupported, .generallyDenied, .discretionaryWhetherAndProportion)
  return okRetrial && okWill && okArt25 && okArt27 && okParty && okBride

def main : IO UInt32 := do
  let r1 ← guidingCase18
  let r2 ← guidingCase183
  let r3 ← judicialInterpretationReplays
  return if r1 && r2 && r3 then 0 else 1
