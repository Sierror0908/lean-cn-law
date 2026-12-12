import Init

/-!
《上海市工伤保险辅助器具配置管理实施办法》沪人社规〔2024〕23号
https://rsj.sh.gov.cn/tshbx_17729/20241220/t0035_1429542.html
第十五、二十条。限第 2、24 条适用范围内已确认需要、在外省市配置或更换的个案。
2024-11-30 至 2029-11-29（含），施行前确认按第 24 条第 2 款衔接。
外部先排除第 13 条第 2 款规定的最低使用年限内因质量、服务或本人使用不当而维修、更换的费用。
核付标准不等于实付额，不推断第 13、22 条的支付主体。
-/

namespace CnLaw.Semantics.ShanghaiAwayDevice

structure Facts where
  longResidence : Bool
  stationed : Bool
  referralOrTransfer : Bool
  municipalConsent : Bool
  /-- 已核实的外省市协议资格，未知与明确无协议分开。 -/
  contracted : Option Bool
  denture : Bool

/-- 第十五条的异地路径。配置与更换共用，其他手续另核。 -/
def eligible (f : Facts) : Bool :=
  !f.denture && (f.longResidence || f.stationed || f.referralOrTransfer) &&
    f.municipalConsent && f.contracted == some true

/-- 对本笔费用的外部认定。两种超标均指超出配置项目范围和最高限额标准；
不在此解释单项超出或划分费用。 -/
inductive Charge where
  | ordinary -- 其余手续及项目、限额已核实，异地条件仍须独立检查
  | providerUnauthorized
  | workerRequested
  | unresolved

inductive Outcome where
  | shanghaiStandard (fen : Option Nat)
  | worker
  | provider
  | review
  deriving Repr, DecidableEq

/-- 第十四条假牙另核。第二十条独立分配费用，缺少同意本身不推出自费。 -/
def assess (f : Facts) (c : Charge) (standard : Option Nat) : Outcome :=
  if f.denture then .review else
  match f.contracted with
  | none => .review
  | some false => .worker
  | some true =>
    match c with
    | .providerUnauthorized => .provider
    | .workerRequested => .worker
    | .unresolved => .review
    | .ordinary => if eligible f then .shanghaiStandard standard else .review

theorem eligible_iff (f : Facts) :
    eligible f = true ↔ f.denture = false ∧
      (f.longResidence = true ∨ f.stationed = true ∨ f.referralOrTransfer = true) ∧
      f.municipalConsent = true ∧ f.contracted = some true := by
  simp [eligible, and_assoc, or_assoc]

theorem standard_iff (f : Facts) (c : Charge) (input output : Option Nat) :
    assess f c input = .shanghaiStandard output ↔
      eligible f = true ∧ c = .ordinary ∧ input = output := by
  cases h : f.contracted with
  | none => simp [assess, eligible, h]
  | some b =>
    cases b <;> cases c <;> cases hd : f.denture <;>
      simp [assess, eligible, h, hd] <;> split <;> simp_all

theorem noncontracted (f : Facts) (c : Charge) (s : Option Nat) :
    assess { f with denture := false, contracted := some false } c s = .worker := by
  rfl

theorem unknown_provider (f : Facts) (c : Charge) (s : Option Nat) :
    assess { f with contracted := none } c s = .review := by
  simp [assess]

theorem dentures_separate (f : Facts) (c : Charge) (s : Option Nat) :
    assess { f with denture := true } c s = .review := by
  rfl

theorem contracted_charges (f : Facts) (s : Option Nat)
    (hd : f.denture = false) (hp : f.contracted = some true) :
    assess f .providerUnauthorized s = .provider ∧
    assess f .workerRequested s = .worker ∧
    assess f .unresolved s = .review ∧
    (assess f .ordinary s = .review ↔
      f.municipalConsent = false ∨
      (f.longResidence = false ∧ f.stationed = false ∧ f.referralOrTransfer = false)) := by
  cases he : f.municipalConsent <;> simp [assess, hd, hp, eligible, he, and_assoc]

example :
    let f : Facts := ⟨false, true, false, true, some true, false⟩
    assess f .ordinary (some 300000) = .shanghaiStandard (some 300000) ∧
    assess { f with contracted := some false } .ordinary (some 300000) = .worker := by
  decide

end CnLaw.Semantics.ShanghaiAwayDevice
