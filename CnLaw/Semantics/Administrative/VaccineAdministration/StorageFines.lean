import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国疫苗管理法》第八十五、八十六条第一款的单位罚款

2019-06-29 通过，按全国目录施行日 2019-12-01 定位版本。
原文见 https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_dde03480953841a5912c864dc29003d0.html

按单个行为、单一被评价身份分别检查两条。先区分基础措施与罚款的主体，
再分别输出拒不改正、情节严重两档的触发状态和法定闭区间，最后核验档间关系。
-/

namespace CnLaw.Semantics.VaccineAdministration
open CnLaw CnLaw.Organization

@[legal_source] def art85 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ⟨85, 0⟩, "1"⟩
  quotation := "疾病预防控制机构、接种单位、疫苗上市许可持有人、疫苗配送单位违反疫苗储存、运输管理规范有关冷链储存、运输要求的，由县级以上人民政府药品监督管理部门责令改正，给予警告，对违法储存、运输的疫苗予以销毁，没收违法所得；拒不改正的，对接种单位、疫苗上市许可持有人、疫苗配送单位处二十万元以上一百万元以下的罚款；情节严重的，对接种单位、疫苗上市许可持有人、疫苗配送单位处违法储存、运输疫苗货值金额十倍以上三十倍以下的罚款，货值金额不足十万元的，按十万元计算，责令疫苗上市许可持有人、疫苗配送单位停产停业整顿，直至吊销药品相关批准证明文件、药品生产许可证等，对疫苗上市许可持有人、疫苗配送单位的法定代表人、主要负责人、直接负责的主管人员和关键岗位人员以及其他责任人员依照本法第八十二条规定给予处罚。"

@[legal_model] inductive Role where
  | diseaseControl | vaccinationUnit | holder | distributor | outside

/-- breach 指储运规范违反，cold 指该行为涉及违反冷链要求。未查明身份用 none。 -/
@[legal_model] structure Facts where
  role : Option Role
  breach : FactStatus
  cold : FactStatus
  refusal : FactStatus
  serious : FactStatus

/-- 两端均含本数，以分计。 -/
@[legal_model] structure Band where
  lower : Nat
  upper : Nat
  deriving DecidableEq, Repr

/-- base 为责令改正、警告、没收违法所得的适用状态。仅在相应条件成立时
才能援引该档。货值缺证时仍保留严重档的触发状态，不据此推算金额。 -/
@[legal_model] structure Assessment where
  base : FactStatus
  refusal : FactStatus
  serious : FactStatus
  fixedBand : Band
  multipleBand : Option Band

/-- 疾控机构在首句中列名，在两个罚款分句中均未列名。 -/
@[legal_model] def listed (forFine : Bool) : Option Role → FactStatus
  | none => .undetermined
  | some .outside => .negated
  | some .diseaseControl => if forFine then .negated else .established
  | some .vaccinationUnit | some .holder | some .distributor => .established

/-- 两条共用主体筛选和十万元计价下限。value 为违法储运疫苗货值（分）。 -/
@[legal_model] def assess (f : Facts) (kind : FactStatus) (value : Option Nat)
    (fixed : Band) (low high : Nat) : Assessment :=
  let violation := f.breach.and kind
  let eligible := (listed true f.role).and violation
  { base := (listed false f.role).and violation
    refusal := eligible.and f.refusal
    serious := eligible.and f.serious
    fixedBand := fixed
    multipleBand := value.map fun v =>
      let b := max 10000000 v
      ⟨low * b, high * b⟩ }

@[legal_model] def coldChain (f : Facts) (value : Option Nat) : Assessment :=
  assess f f.cold value ⟨20000000, 100000000⟩ 10 30

@[legal_model] def coldRule : LegalModel (Facts → Option Nat → Assessment) :=
  ⟨{ source := art85
     methods := [.literal]
     conclusion := "冷链违法的基础措施及于四类主体。两处罚款另列三类主体，拒不改正为20万至100万元，情节严重为至少按10万元计价的10至30倍。"
     scopeNote := "仅核对第一款共有基础措施和单位罚款，不处理销毁、停产、吊证、个人责任或最终裁量。"
     assumptions := ["按行为和身份逐一评价，两个罚款条件分别检查，金额以分计。"]
     externalFacts := ["主体身份、储运及冷链违规认定、拒不改正、情节严重、违法储运疫苗货值。"] },
   coldChain⟩

@[legal_source] def art86 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ⟨86, 0⟩, "1"⟩
  quotation := "疾病预防控制机构、接种单位、疫苗上市许可持有人、疫苗配送单位有本法第八十五条规定以外的违反疫苗储存、运输管理规范行为的，由县级以上人民政府药品监督管理部门责令改正，给予警告，没收违法所得；拒不改正的，对接种单位、疫苗上市许可持有人、疫苗配送单位处十万元以上三十万元以下的罚款；情节严重的，对接种单位、疫苗上市许可持有人、疫苗配送单位处违法储存、运输疫苗货值金额三倍以上十倍以下的罚款，货值金额不足十万元的，按十万元计算。"

/-- 第八十五条以外的储运违法。冷链性质未核定时不能默认归入本条。 -/
@[legal_model] def otherStorage (f : Facts) (value : Option Nat) : Assessment :=
  assess f f.cold.not value ⟨10000000, 30000000⟩ 3 10

@[legal_model] def otherRule : LegalModel (Facts → Option Nat → Assessment) :=
  ⟨{ source := art86
     methods := [.literal, .systematic]
     supporting := [⟨art85, .relatedProvision, "同版第八十五条第一款界定排除的冷链行为。"⟩]
     conclusion := "其余储运违法适用同样的四类基础措施主体和三类罚款主体，拒不改正为10万至30万元，情节严重为至少按10万元计价的3至10倍。"
     scopeNote := "限第一款共有基础措施和单位罚款，不处理第二款责任或决定两档竞合时如何处罚。"
     assumptions := ["单个行为按被评价身份检查，两档独立，金额以分计。"]
     externalFacts := ["主体身份、储运违法及是否属于冷链违规、拒不改正、情节严重和货值。"] },
   otherStorage⟩

open FactStatus

/-- 两档分别以法定三类主体、相应违法和该档事实为充分必要条件。 -/
theorem cold_triggers (f : Facts) (v : Option Nat) :
    let ok := (f.role = some .vaccinationUnit ∨ f.role = some .holder ∨
      f.role = some .distributor) ∧ f.breach = established ∧ f.cold = established
    ((coldChain f v).refusal = established ↔ ok ∧ f.refusal = established) ∧
    ((coldChain f v).serious = established ↔ ok ∧ f.serious = established) := by
  cases h : f.role with
  | none => simp [coldChain, assess, and_eq_established_iff, h, listed]
  | some r => cases r <;> simp [coldChain, assess, and_eq_established_iff, h, listed]

theorem other_triggers (f : Facts) (v : Option Nat) :
    let ok := (f.role = some .vaccinationUnit ∨ f.role = some .holder ∨
      f.role = some .distributor) ∧ f.breach = established ∧ f.cold = negated
    ((otherStorage f v).refusal = established ↔ ok ∧ f.refusal = established) ∧
    ((otherStorage f v).serious = established ↔ ok ∧ f.serious = established) := by
  have hn : f.cold.not = established ↔ f.cold = negated := by cases f.cold <;> decide
  cases h : f.role with
  | none => simp [otherStorage, assess, and_eq_established_iff, h, listed]
  | some r => cases r <;> simp [otherStorage, assess, and_eq_established_iff, h, listed, hn]

/-- 疾控机构仍受基础措施约束，即使两个加重事实均成立也不进入单位罚款名单。 -/
theorem disease_control (c r s : FactStatus) (v : Option Nat) :
    let f : Facts := ⟨some .diseaseControl, established, c, r, s⟩
    (coldChain f v).base = c ∧ (otherStorage f v).base = c.not ∧
    (coldChain f v).refusal = negated ∧ (coldChain f v).serious = negated ∧
    (otherStorage f v).refusal = negated ∧ (otherStorage f v).serious = negated := by
  cases c <;> cases r <;> cases s <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem missing_value (f : Facts) (v : Option Nat) :
    ((coldChain f v).multipleBand = none ↔ v = none) ∧
    ((otherStorage f v).multipleBand = none ↔ v = none) := by
  cases v <;> simp [coldChain, otherStorage, assess]

/-- 严重档下限与拒不改正档上限只在货值不超过十万元时相接。 -/
theorem cold_bands (f : Facts) (v : Nat) :
    let result := coldChain f (some v)
    result.fixedBand = ⟨20000000, 100000000⟩ ∧
    ∃ band, result.multipleBand = some band ∧
      band.lower = 10 * max 10000000 v ∧ band.upper = 30 * max 10000000 v ∧
      result.fixedBand.upper ≤ band.lower ∧ band.lower ≤ band.upper ∧
      (result.fixedBand.upper = band.lower ↔ v ≤ 10000000) := by
  refine ⟨rfl, _, rfl, rfl, rfl, ?_⟩
  simp only [coldChain, assess]
  omega

theorem other_bands (f : Facts) (v : Nat) :
    let result := otherStorage f (some v)
    result.fixedBand = ⟨10000000, 30000000⟩ ∧
    ∃ band, result.multipleBand = some band ∧
      band.lower = 3 * max 10000000 v ∧ band.upper = 10 * max 10000000 v ∧
      result.fixedBand.upper ≤ band.lower ∧ band.lower ≤ band.upper ∧
      (result.fixedBand.upper = band.lower ↔ v ≤ 10000000) := by
  refine ⟨rfl, _, rfl, rfl, rfl, ?_⟩
  simp only [otherStorage, assess]
  omega

/-- 同一行为的两条基础措施不能同时成立，缺证也不能使排除条款失效。 -/
theorem exclusive (f : Facts) (v : Option Nat) :
    (coldChain f v).base = established → (otherStorage f v).base ≠ established := by
  simp only [coldChain, otherStorage, assess, and_eq_established_iff]
  intro h h'
  rw [h.2.2] at h'
  simp [and_eq_established_iff, FactStatus.not] at h'

theorem unknown_cold (role : Option Role) (r s : FactStatus) (v : Option Nat)
    (h : listed true role = established) :
    let f : Facts := ⟨role, established, undetermined, r, s⟩
    (coldChain f v).base = undetermined ∧ (otherStorage f v).base = undetermined ∧
    (otherStorage f v).serious ≠ established := by
  cases role with
  | none => contradiction
  | some a =>
    cases a <;> first | contradiction | exact ⟨rfl, rfl, by cases s <;> intro he <;> contradiction⟩

/-- 反例：不能以先匹配拒不改正为由漏检情节严重。此处不决定是否并罚。 -/
theorem both_conditions (v : Option Nat) :
    let f : Facts := ⟨some .distributor, established, established, established, established⟩
    (coldChain f v).refusal = established ∧ (coldChain f v).serious = established ∧
    (otherStorage f v).refusal = negated ∧ (otherStorage f v).serious = negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- 合成输入：零货值和一分均按十万元计价；未拒不改正不排除情节严重。
example :
    let f : Facts := ⟨some .holder, established, negated, negated, established⟩
    (otherStorage f (some 0)).multipleBand = some ⟨30000000, 100000000⟩ ∧
    (otherStorage f (some 1)).multipleBand = some ⟨30000000, 100000000⟩ ∧
    (otherStorage f none).serious = established ∧ (otherStorage f none).refusal = negated := by
  decide

example :
    let f : Facts := ⟨some .vaccinationUnit, established, established, negated, established⟩
    (coldChain f (some 9999999)).multipleBand = some ⟨100000000, 300000000⟩ ∧
    (coldChain f (some 10000000)).multipleBand = some ⟨100000000, 300000000⟩ ∧
    (coldChain f (some 10000001)).multipleBand = some ⟨100000010, 300000030⟩ := by
  decide

example :
    let f : Facts := ⟨some .vaccinationUnit, established, negated, negated, established⟩
    (otherStorage f (some 9999999)).multipleBand = some ⟨30000000, 100000000⟩ ∧
    (otherStorage f (some 10000000)).multipleBand = some ⟨30000000, 100000000⟩ ∧
    (otherStorage f (some 10000001)).multipleBand = some ⟨30000003, 100000010⟩ := by
  decide

end CnLaw.Semantics.VaccineAdministration
