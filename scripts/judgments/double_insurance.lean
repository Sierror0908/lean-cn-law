import CnLaw.Semantics.CivilCommercial.Insurance.DoubleInsurance

/-! 德惠、上海两案的重复保险争点回放。运行 `lake env lean --run scripts/judgments/double_insurance.lean`。
金额以分计。任一项与预期不符即返回非零退出码。 -/

open CnLaw.Semantics.DoubleInsurance

private def compareResult {α : Type} [DecidableEq α] [Repr α]
    (label : String) (actual expected : α) : IO Bool := do
  let agrees := decide (actual = expected)
  let status := if agrees then "一致" else "差异"
  IO.println s!"[{status}] {label}  实际={repr actual}  预期={repr expected}"
  return agrees

-- 德惠市法院审理的家庭财产保险案。两份家庭财产保单均承保这位房主的房屋。
-- 只把房屋的保险价值与房屋的保额放入同一组。法院另用多项目合计保额分摊含鉴定费的损失。
-- https://zh.wikisource.org/wiki/Special:PermanentLink/8252941
private def dehui : IO Bool := do
  let house : Risk := ⟨1, 1, some ⟨1, .ownership⟩, 1⟩
  let facts : Portfolio := ⟨[⟨1, house, 11_000_000⟩, ⟨2, house, 5_500_000⟩], 11_967_733, some 2⟩
  let qualifies ← compareResult "德惠：房屋分项构成重复保险" (decide (Qualifies facts)) true
  -- 判决采用的总损失及权重。此处独立算到分，不把房屋价值冒充整个组合的价值。
  let denominator := 156_000 + 82_000
  let amountFen := (13_228_533 * 156_000 + denominator / 2) / denominator
  let amountMatches ← compareResult "德惠：按裁判的多项目公式独立复算（分）" amountFen 8_670_803
  return qualifies && amountMatches

-- 上海金融法院审理的工程设备搬运案。以下编号只编码相同／不同。
-- 设备业主和搬运商分别投保。同一套传输腔室、同一所有权利益、同一事故。
-- 法院认定两单均足额。02M 有六家共保人，首席承保 30%；055 由另一保险人承保。
-- https://www.hshfy.sh.cn/shfy/web/flws_view.jsp?pa=adGFoPaOoMjAyNaOpu6Y3NMPx1tUxNDe6xSZ3c3hoPTIPdcssz
private def shanghai : IO Bool := do
  let ownerPolicy : Risk := ⟨1, 1, some ⟨1, .ownership⟩, 1⟩
  let moverPolicy : Risk := ⟨2, 1, some ⟨1, .ownership⟩, 1⟩
  let valueFen := 1_645_413_000
  let lead02M : Cover := ⟨1, ownerPolicy, valueFen * 30 / 100⟩
  let insurer055 : Cover := ⟨2, moverPolicy, valueFen⟩
  -- 仅取两个不同保险人分别在两单承保的已知份额，保额下界已经超过保险价值。
  let known : Portfolio := ⟨[lead02M, insurer055], valueFen, some 2⟩
  let contracts ← compareResult "上海：02M共保单与055保单为两份独立合同"
    (multipleContracts known) (some true)
  let matching ← compareResult "上海：投保人不同，两单就同一套腔室、同一业主的所有权和同一事故重合"
    (ownerPolicy.policyholder != moverPolicy.policyholder, sameRisk known.rows) (true, true)
  let lowerBoundExceedsValue := validLedger known && decide (exceedsValueWithMultipleInsurers known)
  let threshold ← compareResult "上海：两个不同保险人的已知保额下界已经超过腔室价值"
    lowerBoundExceedsValue true
  let qualifies ← compareResult "上海：用上述两份已知承保份额核对法院的重复保险认定"
    (decide (Qualifies known)) true
  -- 逐保险人结算还需归并两单下各主体的有效保额。目前仅录入两个已知份额。
  -- 判决另列定损、免赔和保险人间追偿，均不能直接充当此入口的应赔总额。
  let route := settle .ordinaryProperty .incomplete (some known) none .otherAgreement
  let pending ← compareResult "上海：共保份额未完整归并时，逐保险人结算待核" route .pending
  return contracts && matching && threshold && qualifies && pending

def main : IO UInt32 := do
  let dehuiOk ← dehui
  let shanghaiOk ← shanghai
  return if dehuiOk && shanghaiOk then 0 else 1
