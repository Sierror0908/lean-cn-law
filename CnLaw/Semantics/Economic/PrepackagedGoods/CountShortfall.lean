import CnLaw.Kernel.LegalModel.Attributes

/-!
# 计数定量包装商品的单件短缺与整批平均

《定量包装商品计量监督管理办法》（市场监管总局令第70号，2023年6月1日起施行）。
只比较已核实的计数，不认定包装标注、抽样检验结论或处罚。
附件3的表格逐格引用，定位中的 8 指引入该表的正文第八条。
-/

namespace CnLaw.Semantics.PrepackagedGoods.CountShortfall
open CnLaw

/-- 附件3计数栏。q 是标注的内装商品个数，非包装件数。 -/
@[legal_model] def tolerance : LegalModel (Nat → Nat) :=
  ⟨{ source := ⟨⟨.pending "samr-order-70" "定量包装商品计量监督管理办法",
                  "2023-06-01", 8, "附件3计数栏注**"⟩,
       "注**：以计数方式标注的商品，其净含量乘以1%，如果允许短缺量出现小数，就把该小数进位到下一个紧邻的整数。这个数值可能大于1%，这是可以允许的，因为商品的个数只能为整数，不能为小数。"⟩
     supporting := [
       ⟨⟨⟨.pending "samr-order-70" "定量包装商品计量监督管理办法", "2023-06-01", 8, "附件3计数首行左格"⟩,
          "Qn≤50"⟩, .relatedProvision, "含50。"⟩,
       ⟨⟨⟨.pending "samr-order-70" "定量包装商品计量监督管理办法", "2023-06-01", 8, "附件3计数首行右格"⟩,
          "不允许出现短缺量"⟩, .relatedProvision, "首行短缺上限为零。"⟩,
       ⟨⟨⟨.pending "samr-order-70" "定量包装商品计量监督管理办法", "2023-06-01", 8, "附件3计数次行左格"⟩,
          "Qn＞50"⟩, .relatedProvision, "次行严格大于50。"⟩,
       ⟨⟨⟨.pending "samr-order-70" "定量包装商品计量监督管理办法", "2023-06-01", 8, "附件3计数次行右格"⟩,
          "Qn×1%**"⟩, .relatedProvision, "只有次行引用进位注。"⟩]
     methods := [.literal]
     conclusion := "标注至多50个不许短缺，超过50个按百分之一向上取整，整除时不再加一。"
     scopeNote := "仅附件3计数表，零输入按首行计算，不判断零标注是否合法。"
     externalFacts := ["按个数标注的净含量。"] },
   fun q => if q ≤ 50 then 0 else (q + 99) / 100⟩

/-- 只问强制性国家标准是否对允许短缺量已有规定。 -/
@[legal_model, legal_non_action] inductive Standard where
  | absent | prescribed | unknown
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Result where
  | within | below | referToStandard | unresolved | samplingRules | noData | excluded
  deriving DecidableEq, Repr

attribute [legal_auxiliary "尚未查明强制性国家标准是否规定允许短缺量"] Standard.unknown
attribute [legal_auxiliary "标准适用情况、数据来源或实际含量尚未核实，暂缓相应比较"] Result.unresolved
attribute [legal_auxiliary "整批列表为空，无法计算平均数"] Result.noData

/-- 第十条的两种前提仅就允许短缺量区分。 -/
@[legal_model] def standards : LegalModel (List Standard) :=
  ⟨{ source := tolerance.reading.source.atPosition 10 "1"
         "强制性国家标准中对定量包装商品的净含量标注、允许短缺量以及法定计量单位的选择已有规定的，从其规定；没有规定的按照本办法执行。"
     methods := [.literal]
     conclusion := "强制性国家标准已有短缺规定时从其规定，没有规定才按附件3计算。"
     scopeNote := "仅区分允许短缺量的适用依据，不判断标注或计量单位。"
     externalFacts := ["是否有适用的强制性国家标准规定允许短缺量。"] },
   [.prescribed, .absent]⟩

@[legal_model] def standardTerms : LegalModel.EnumerationMapping standards :=
  { entries := [("已有规定的", [.prescribed]), ("没有规定的", [.absent])] }

@[legal_model] def single : LegalModel (Standard → Nat → Nat → Result) :=
  ⟨{ source := tolerance.reading.source.atPosition 8 "1"
       "单件定量包装商品的实际含量应当准确反映其标注净含量，标注净含量与实际含量之差不得大于本办法附件3规定的允许短缺量。"
     supporting := [
       ⟨tolerance.reading.source, .relatedProvision, "计数进位。"⟩,
       ⟨standards.reading.source,
         .relatedProvision, "按事项核实优先规定。"⟩,
       ⟨tolerance.reading.source.atPosition 20 "1.5"
         "（五）允许短缺量是指单件定量包装商品的标注净含量与其实际含量之差的最大允许量值（或者数量）。",
         .relatedProvision, "只限制短缺方向。"⟩]
     methods := [.literal, .systematic]
     conclusion := "适用附件时，实际个数加允许短缺量达到标注即可满足差额条件。"
     scopeNote := "不处理准确反映的其余要求，不推断超装是否合法。"
     externalFacts := ["强制性国家标准适用情况、标注和检验确定的实际个数。"] },
   fun s q a => match s with
     | .prescribed => .referToStandard
     | .unknown => .unresolved
     | .absent => if q ≤ a + tolerance.expected q then .within else .below⟩

@[legal_model, legal_non_action] inductive Evidence where
  | whole | sample | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "尚未核实数据覆盖整批还是仅为样本"] Evidence.unknown

@[legal_model] def average : LegalModel (Evidence → Nat → List Nat → Result) :=
  ⟨{ source := single.reading.source.atPosition 9 "1"
       "批量定量包装商品的平均实际含量应当大于或者等于其标注净含量。"
     supporting := [
       ⟨single.reading.source.atPosition 9 "2"
         "用抽样的方法评定一个检验批的定量包装商品，应当符合定量包装商品净含量计量检验规则等系列计量技术规范。",
         .relatedProvision, "样本不直接代入整批比较。"⟩]
     methods := [.literal, .systematic]
     conclusion := "非空整批以总个数比较，不扣单件允许短缺量，不舍入平均数。"
     scopeNote := "仅同一标注的整批，抽样另按技术规范评定。"
     externalFacts := ["检验批、同种商品、数据完整性与取样方式均由外部核实。"] },
   fun e q xs => match e with
     | .sample => .samplingRules
     | .unknown => .unresolved
     | .whole => if xs.isEmpty then .noData
       else if q * xs.length ≤ xs.sum then .within else .below⟩

/-- otherScope 表示除两项排除外已满足第二条且为计数商品。
verified 表示所列数据均为按规定检验确定的实际含量，未核实不得代入。 -/
@[legal_model] structure Context where
  otherScope : Bool
  medicine : Bool
  hazardousChemical : Bool
  verified : Bool
  standard : Standard
  evidence : Evidence

/-- 第一项逐件报告，第二项单独报告批平均。 -/
@[legal_model] def assess : LegalModel (Context → Nat → List Nat → List Result × Result) :=
  ⟨{ source := single.reading.source.atPosition 2 "2"
       "本办法所称定量包装商品是指以销售为目的，在一定量限范围内具有统一的质量、体积、长度、面积、计数标注等标识内容的预包装商品。药品、危险化学品除外。"
     supporting := [
       ⟨single.reading.source.atPosition 2 "1"
         "在中华人民共和国境内，生产、销售定量包装商品，以及对定量包装商品实施计量监督管理，应当遵守本办法。",
         .relatedProvision, "地域和活动范围。"⟩,
       ⟨single.reading.source.atPosition 20 "1.3"
         "（三）实际含量是指市场监督管理部门授权的计量检定机构按照定量包装商品净含量计量检验规则等系列计量技术规范，通过计量检验确定的商品实际所包含的商品内容物的量。",
         .relatedProvision, "普通自数不能替代检验确定的实际含量。"⟩,
       ⟨single.reading.source, .relatedProvision, "逐件差额。"⟩,
       ⟨average.reading.source, .relatedProvision, "整批平均。"⟩]
     methods := [.literal, .systematic]
     conclusion := "先核范围和检验事实，再分别给出单件差额与批平均比较。"
     scopeNote := "排除或缺证时不生成逐件判断。抽样时逐件比较只描述已检样品。"
     externalFacts := ["范围和排除事实已知，检验机构授权、技术规范执行、环境与水分影响由外部核实。"] },
   fun c q xs =>
     if !c.otherScope || c.medicine || c.hazardousChemical then ([], .excluded)
     else if !c.verified then ([], .unresolved)
     else (xs.map (single.expected c.standard q), average.expected c.evidence q xs)⟩

@[legal_model] def evidenceKinds : LegalModel (List Evidence) :=
  ⟨{ average.reading with
     conclusion := "第一款的平均数用完整批量数据计算，第二款的抽样数据另按技术规范评定。" },
   [.whole, .sample]⟩

@[legal_model] def evidenceTerms : LegalModel.EnumerationMapping evidenceKinds :=
  { entries := [("批量定量包装商品的平均实际含量", [.whole]), ("用抽样的方法", [.sample])] }

-- 同一比较词项关联条件成立和不成立两种结果，后者由取反得到。
@[legal_model] def singleResults : LegalModel (List Result) :=
  ⟨{ single.reading with
     conclusion := "差额未超限或超限分别对应界内或不足。标准已有规定时转按标准判断。" },
   [.within, .below, .referToStandard]⟩

@[legal_model] def singleResultTerms : LegalModel.EnumerationMapping singleResults :=
  { entries := [("不得大于本办法附件3规定的允许短缺量", [.within, .below]),
                ("从其规定", [.referToStandard])] }

@[legal_model] def averageResults : LegalModel (List Result) :=
  ⟨{ average.reading with
     conclusion := "整批平均达到标注或低于标注分别对应界内或不足。抽样评定转按技术规范。" },
   [.within, .below, .samplingRules]⟩

@[legal_model] def averageResultTerms : LegalModel.EnumerationMapping averageResults :=
  { entries := [("应当大于或者等于其标注净含量", [.within, .below]),
                ("应当符合定量包装商品净含量计量检验规则等系列计量技术规范", [.samplingRules])] }

@[legal_model] def scopeResults : LegalModel (List Result) :=
  ⟨{ assess.reading with
     conclusion := "不满足第二条地域、活动或商品范围，或属于明文排除的两类商品，均退出本模型。" },
   [.excluded]⟩

@[legal_model] def scopeTerms : LegalModel.EnumerationMapping scopeResults :=
  { entries := [("药品、危险化学品除外", [.excluded])] }

theorem no_shortfall_through_fifty (q a : Nat) (h : q ≤ 50) :
    single.expected .absent q a = .within ↔ q ≤ a := by
  simp [single, tolerance, h]

/-- 上限是覆盖百分之一所需的最小整数，包括整百时恰好相等。 -/
theorem least_whole_count (q k : Nat) (h : 50 < q) :
    tolerance.expected q ≤ k ↔ q ≤ 100 * k := by
  simp [tolerance, Nat.not_le.mpr h]
  omega

theorem hundred_step (n : Nat) (h : 0 < n) :
    tolerance.expected (100 * n) = n ∧
    tolerance.expected (100 * n + 1) = n + 1 := by
  have ha : ¬ 100 * n ≤ 50 := by omega
  have hb : ¬ 100 * n + 1 ≤ 50 := by omega
  simp [tolerance, ha, hb] <;> omega

/-- 没有专门标准时，恰好短缺允许的个数仍在界内。 -/
theorem within_iff (q a : Nat) :
    single.expected .absent q a = .within ↔ q ≤ a + tolerance.expected q := by
  change (if q ≤ a + tolerance.expected q then Result.within else Result.below) = _ ↔ _
  split <;> simp_all

theorem shortage_iff (q a : Nat) :
    single.expected .absent q a = .below ↔ tolerance.expected q < q - a := by
  change (if q ≤ a + tolerance.expected q then Result.within else Result.below) = _ ↔ _
  split <;> simp <;> omega

theorem standard_priority (q a : Nat) :
    single.expected .prescribed q a = .referToStandard ∧
    single.expected .unknown q a = .unresolved := by
  exact ⟨rfl, rfl⟩

theorem whole_iff (q : Nat) (xs : List Nat) :
    average.expected .whole q xs = .within ↔ xs ≠ [] ∧ q * xs.length ≤ xs.sum := by
  by_cases h : q * xs.length ≤ xs.sum <;> simp [average, h]
  split <;> simp

theorem incomplete_evidence (q : Nat) (xs : List Nat) :
    average.expected .whole q [] = .noData ∧
    average.expected .sample q xs = .samplingRules ∧
    average.expected .unknown q xs = .unresolved := by
  exact ⟨rfl, rfl, rfl⟩

theorem outside_scope (c : Context) (q : Nat) (xs : List Nat)
    (h : c.otherScope = false ∨ c.medicine = true ∨ c.hazardousChemical = true) :
    assess.expected c q xs = ([], .excluded) := by
  rcases h with h | h | h <;> simp [assess, h]

theorem unverified (s : Standard) (e : Evidence) (q : Nat) (xs : List Nat) :
    assess.expected ⟨true, false, false, false, s, e⟩ q xs = ([], .unresolved) := by
  rfl

theorem standard_keeps_average (q : Nat) (xs : List Nat) :
    assess.expected ⟨true, false, false, true, .prescribed, .whole⟩ q xs =
      (xs.map (fun _ => .referToStandard), average.expected .whole q xs) := by
  rfl

/-- 所有超过50的标注，每包都少一个即可分离两层结论。 -/
theorem each_within_batch_below (q : Nat) (h : 50 < q) :
    assess.expected ⟨true, false, false, true, .absent, .whole⟩ q [q-1, q-1] =
      ([.within, .within], .below) := by
  have ht : 1 ≤ tolerance.expected q := by
    have := least_whole_count q 0 h
    omega
  have ha : q ≤ q - 1 + tolerance.expected q := by omega
  have hb : ¬ q * 2 ≤ q - 1 + (q - 1) := by omega
  simp [assess, single, average, ha, hb]

/-- 首包超限而第二包等量多装，整批恰达标注。 -/
theorem batch_equal_first_below (q d : Nat) (hd : tolerance.expected q < d) (hq : d ≤ q) :
    assess.expected ⟨true, false, false, true, .absent, .whole⟩ q [q-d, q+d] =
      ([.below, .within], .within) := by
  have ha : ¬ q ≤ q - d + tolerance.expected q := by omega
  have hb : q ≤ q + d + tolerance.expected q := by omega
  have hc : q * 2 ≤ q - d + (q + d) := by omega
  simp [assess, single, average, ha, hb, hc]

-- 计数表端点、整百及刚越过整百，均同时检查界内与界外。
example :
    single.expected .absent 50 49 = .below ∧
    single.expected .absent 51 50 = .within ∧
    single.expected .absent 100 98 = .below ∧
    single.expected .absent 101 99 = .within ∧
    single.expected .absent 101 98 = .below := by decide

example :
    assess.expected ⟨true, false, false, true, .absent, .sample⟩ 101 [98, 104] =
      ([.below, .within], .samplingRules) ∧
    average.expected .whole 101 [100, 101] = .below := by decide

theorem each_position (s : Standard) (e : Evidence) (q : Nat) (xs : List Nat) (i : Nat) :
    (assess.expected ⟨true, false, false, true, s, e⟩ q xs).1[i]? =
      xs[i]?.map (single.expected s q) := by
  simp [assess]

/-- 适用且检验已核实的整批，单件短缺标准的状态不改变报告中的批平均结果。 -/
theorem report_whole_average (s : Standard) (q : Nat) (xs : List Nat) :
    (assess.expected ⟨true, false, false, true, s, .whole⟩ q xs).2 =
      average.expected .whole q xs := by
  rfl

theorem whole_below_iff (s : Standard) (q : Nat) (xs : List Nat) :
    (assess.expected ⟨true, false, false, true, s, .whole⟩ q xs).2 = .below ↔
      xs ≠ [] ∧ xs.sum < q * xs.length := by
  cases xs with
  | nil => simp [assess, average]
  | cons x xs =>
    by_cases h : q * (xs.length + 1) ≤ x + xs.sum
    · simp [assess, average, h, Nat.not_lt_of_ge h]
    · simp [assess, average, h, Nat.lt_of_not_ge h]

theorem report_boundaries (s : Standard) (q : Nat) (xs : List Nat) :
    (assess.expected ⟨true, false, false, true, s, .whole⟩ q []).2 = .noData ∧
    (assess.expected ⟨true, false, false, true, s, .sample⟩ q xs).2 = .samplingRules ∧
    (assess.expected ⟨true, false, false, true, s, .unknown⟩ q xs).2 = .unresolved :=
  ⟨rfl, rfl, rfl⟩

example : assess.expected ⟨true, false, false, true, .absent, .whole⟩ 101 [98, 104, 101] =
    ([.below, .within, .within], .within) := by decide

example :
    (assess.expected ⟨true, false, false, true, .absent, .whole⟩ 101 [101, 101, 101]).2 =
      .within := by decide

example : assess.expected ⟨true, false, false, true, .absent, .whole⟩ 102 [100, 104] =
    ([.within, .within], .within) := by decide

end CnLaw.Semantics.PrepackagedGoods.CountShortfall
