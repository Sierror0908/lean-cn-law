import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 低浓度排放的环境保护税减征

《中华人民共和国环境保护税法》（2025-10-28 第二次修正）第十三条。
对同一纳税人同一月，逐排放口、逐种应税大气或水污染物判断。
税目、适用标准和监测资料效力须先核定。排除另行免税、挥发性有机物试点等情形。
输出是按原税额征收的百分数。100 仅表示本条不减征，none 表示待核。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxReduction

open CnLaw CnLaw.Organization

/-- n 是一组浓度值之和，d 是同组适用限值乘样本数，两者同尺度。
仅当 d 为正时比较。includeEqual 对两档均取含等号或均取严格超过降幅的读法。 -/
@[legal_model] def rate : LegalModel (Bool → Nat → Nat → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 13 "1"
       "纳税人排放应税大气污染物或者水污染物的浓度值低于国家和地方规定的污染物排放标准百分之三十的，减按百分之七十五征收环境保护税。纳税人排放应税大气污染物或者水污染物的浓度值低于国家和地方规定的污染物排放标准百分之五十的，减按百分之五十征收环境保护税。"
     methods := [.literal, .systematic]
     conclusion := "按相对标准降低的幅度分档。降幅五成对应月均值占限值五成，降幅三成对应占七成。优先适用更大降幅的一档，两档不叠加。"
     scopeNote := "仅比较正分母下的两种临界读法。原文两句句式一致，均未另列等号。单一读法不能自行作为申报结论。"
     assumptions := ["true 表示达到相应降幅即入档，false 表示须超过该降幅。"]
     externalFacts := ["同一尺度上的当月监测总和与正限值乘样本数。"] },
   fun includeEqual n d =>
     if 2 * n < d ∨ (includeEqual = true ∧ 2 * n = d) then 50
     else if 10 * n < 7 * d ∨ (includeEqual = true ∧ 10 * n = 7 * d) then 75
     else 100⟩

/-- 包含等号与严格读法分别锁定。以降幅三成和五成的字面数值独立验算。 -/
theorem rate_iff (incl : Bool) (n d : Nat) (hd : 0 < d) :
    let meets50 := 100 * n < (100 - 50) * d ∨ (incl = true ∧ 100 * n = (100 - 50) * d)
    let meets30 := 100 * n < (100 - 30) * d ∨ (incl = true ∧ 100 * n = (100 - 30) * d)
    (rate.expected incl n d = 50 ↔ meets50) ∧
    (rate.expected incl n d = 75 ↔ ¬meets50 ∧ meets30) ∧
    (rate.expected incl n d = 100 ↔ ¬meets30) := by
  cases incl <;> simp [rate]
  all_goals repeat' split
  all_goals omega

/-- 两个候选都只用于核对临界点。命题询问给定的征收百分数是否符合该读法。 -/
@[legal_model] def candidate :
    LegalModel (Bool → Interpretation.Candidate (Nat × Nat × Nat)) :=
  ⟨{ rate.reading with
     conclusion := "两种读法均待有权依据核实。用同一组数据及同一征收比例比较分歧。" },
   fun incl =>
     { id := if incl then "environmental-tax-13-at-least" else "environmental-tax-13-strict"
       provisionId := "cn_05_049:2025-10-28:13.1"
       methods := [.literal, .systematic]
       basis := { kind := .statutoryText
                  sourceTitle := "《中华人民共和国环境保护税法》第十三条"
                  effectiveDate := some 20251028
                  scopeNote := if incl then "将降幅理解为达到所列比例。" else "将降幅理解为超过所列比例。" }
       status := .unverified
       applies := fun (_, d, _) => 0 < d
       holds := fun (n, d, p) => rate.expected incl n d = p }⟩

theorem readings_differ :
    (candidate.expected true).isCurrent = false ∧ (candidate.expected false).isCurrent = false ∧
    Interpretation.DisagreeOn (fun x => x = (70, 100, 75))
      (candidate.expected true).holds (candidate.expected false).holds ∧
    Interpretation.DisagreeOn (fun x => x = (50, 100, 50))
      (candidate.expected true).holds (candidate.expected false).holds := by
  refine ⟨rfl, rfl, ⟨_, rfl, Or.inl ⟨rfl, ?_⟩⟩, ⟨_, rfl, Or.inl ⟨rfl, ?_⟩⟩⟩ <;>
    simp [candidate, rate]

/-- 只返回两种计算共同得到的比例，保留恰好两档临界值。 -/
@[legal_model] def agreed : LegalModel (Nat → Nat → Option Nat) :=
  ⟨{ rate.reading with
     conclusion := "分母非正或者两种计算有分歧时保留待核。交叉相乘，不先对月均浓度取整。" },
   fun n d =>
     let a := rate.expected true n d
     let b := rate.expected false n d
     if 0 < d ∧ a = b then some a else none⟩

theorem agreed_iff (n d : Nat) :
    (agreed.expected n d = some 50 ↔ 2 * n < d) ∧
    (agreed.expected n d = some 75 ↔ d < 2 * n ∧ 10 * n < 7 * d) ∧
    (agreed.expected n d = some 100 ↔ 0 < d ∧ 7 * d < 10 * n) ∧
    (agreed.expected n d = none ↔ d = 0 ∨ 2 * n = d ∨ 10 * n = 7 * d) := by
  simp [agreed, rate]
  repeat' split
  all_goals omega

/-- 一组是同月同排放口同种污染物。无排放口的大气排放也须参与超标核查。
limit 用正值表示已核定的适用上限，零表示无法作比例比较。values 只包含已核有效读数。
complete 为真表示已经查全本月记录。byAgency 表示按监测机构数据申报。 -/
@[legal_model] structure Series where
  limit : Nat
  values : List Nat
  complete : Bool
  byAgency : Bool
  deriving Repr

@[legal_model] def withinLimit : LegalModel (Series → FactStatus) :=
  ⟨{ rate.reading with
     supporting := [
       ⟨⟨⟨.pending "moj-435" "中华人民共和国环境保护税法实施条例", "2018-01-01", 10, "1"⟩,
         "环境保护税法第十三条所称应税大气污染物或者水污染物的浓度值，是指纳税人安装使用的污染物自动监测设备当月自动监测的应税大气污染物浓度值的小时平均值再平均所得数值或者应税水污染物浓度值的日平均值再平均所得数值，或者监测机构当月监测的应税大气污染物、水污染物浓度值的平均值。"⟩,
         .companionNorm, "自动监测大气用小时均值、水用日均值，机构监测用当月各次值。"⟩,
       ⟨⟨⟨.pending "moj-435" "中华人民共和国环境保护税法实施条例", "2018-01-01", 10, "2"⟩,
         "依照环境保护税法第十三条的规定减征环境保护税的，前款规定的应税大气污染物浓度值的小时平均值或者应税水污染物浓度值的日平均值，以及监测机构当月每次监测的应税大气污染物、水污染物的浓度值，均不得超过国家和地方规定的污染物排放标准。"⟩,
         .companionNorm, "逐值核验，等于标准不算超过。"⟩]
     conclusion := "任何一次确认超标即可否定全组达标。空清单、缺证和无可比限值不能证明达标。"
     scopeNote := "只核有统一正限值的一组。不同污染物、不同排放口和不同月份不能合并平均。"
     assumptions := ["各值与适用限值按相同单位等比例放大为非负整数。"]
     externalFacts := ["污染物、排放口、适用国家和地方标准、当月有效监测值及完整性。"] },
   fun row =>
     if row.limit = 0 then .undetermined
     else if ∃ v ∈ row.values, row.limit < v then .negated
     else if row.complete ∧ row.values ≠ [] then .established else .undetermined⟩

theorem within_iff (r : Series) :
    (withinLimit.expected r = .established ↔
      0 < r.limit ∧ r.complete = true ∧ r.values ≠ [] ∧ ∀ v ∈ r.values, v ≤ r.limit) ∧
    (withinLimit.expected r = .negated ↔ 0 < r.limit ∧ ∃ v ∈ r.values, r.limit < v) := by
  by_cases h : r.limit = 0
  · simp [withinLimit, h]
  have hp := Nat.pos_of_ne_zero h
  by_cases he : ∃ v ∈ r.values, r.limit < v
  · simp [withinLimit, h, hp, he]
  · have hall : ∀ v ∈ r.values, v ≤ r.limit := by simpa using he
    simp [withinLimit, h, hp, he]
    exact ⟨fun _ _ => hall, by split <;> decide⟩

/-- 目标排放口、目标污染物的单独计算。机构监测当月确认无数据与未查全分开处理。 -/
@[legal_model] def individual : LegalModel (Series → Option Nat) :=
  ⟨{ withinLimit.reading with
     supporting := [
       ⟨⟨⟨.pending "moj-435" "中华人民共和国环境保护税法实施条例", "2018-01-01", 11, "1"⟩,
         "依照环境保护税法第十三条的规定减征环境保护税的，应当对每一排放口排放的不同应税污染物分别计算。"⟩,
         .companionNorm, "只使用本组样本计算降幅。"⟩,
       ⟨⟨⟨.pending "caishui-2018-117" "财政部 税务总局 生态环境部关于明确环境保护税应税污染物适用等有关问题的通知",
         "2018-10-25", 3, "1.2"⟩,
         "纳税人采用监测机构出具的监测数据申报减免环境保护税的，应当取得申报当月的监测数据；当月无监测数据的，不予减免环境保护税。"⟩,
         .companionNorm, "第三部分第二项。沿用旧值计算排放量不能代替申报减免所需的当月监测值。"⟩]
       ++ withinLimit.reading.supporting
     conclusion := "机构监测当月确认无数据或本组有超标时，不予减征。其余在完整、有效、未超标的监测记录下按月均降幅比较两档。"
     scopeNote := "本组结果还须合并其他排放的超标核查。自动监测空表不能证明达标。" },
   fun r =>
     if r.byAgency ∧ r.complete ∧ r.values = [] then some 100
     else match withinLimit.expected r with
       | .negated => some 100
       | .undetermined => none
       | .established => agreed.expected r.values.sum (r.limit * r.values.length)⟩

theorem individual_exact (r : Series) :
    individual.expected r =
      if (r.byAgency ∧ r.complete ∧ r.values = []) ∨
         (0 < r.limit ∧ ∃ v ∈ r.values, r.limit < v) then some 100
      else if 0 < r.limit ∧ r.complete ∧ r.values ≠ [] ∧ (∀ v ∈ r.values, v ≤ r.limit) then
        agreed.expected r.values.sum (r.limit * r.values.length)
      else none := by
  simp only [← (within_iff r).1, ← (within_iff r).2, individual]
  cases withinLimit.expected r <;> simp

/-- 其他各组包括同一排放口的其他污染物、其他排放口和无排放口的大气排放。
allListed 只指组的清单完整性，各组内部仍须核查数据是否完整。 -/
@[legal_model] def otherGroups : LegalModel (Bool → List Series → FactStatus) :=
  ⟨{ withinLimit.reading with
     supporting :=
       ⟨⟨⟨.pending "caishui-2018-117" "财政部 税务总局 生态环境部关于明确环境保护税应税污染物适用等有关问题的通知",
         "2018-10-25", 2, "1"⟩,
         "纳税人任何一个排放口排放应税大气污染物、水污染物的浓度值，以及没有排放口排放应税大气污染物的浓度值，超过国家和地方规定的污染物排放标准的，依法不予减征环境保护税。"⟩,
         .companionNorm, "第二部分。按同一纳税人当月任一组超标阻断减征的口径核验。"⟩
       :: withinLimit.reading.supporting
     conclusion := "其他组任一超标即不通过。全部记录查全且逐一达标才通过，未查全且未发现超标保留待核。"
     scopeNote := "仅汇总同一纳税人同月有无超标，不合并各组浓度。"
     externalFacts := ["同月其他各组监测资料、适用限值及清单完整性。"] },
   fun allListed others =>
     let known := FactStatus.all (others.map withinLimit.expected)
     if allListed then known else known.and .undetermined⟩

theorem other_groups_iff (allListed : Bool) (others : List Series) :
    (otherGroups.expected allListed others = .established ↔ allListed = true ∧
      ∀ r ∈ others, 0 < r.limit ∧ r.complete = true ∧ r.values ≠ [] ∧
        ∀ v ∈ r.values, v ≤ r.limit) ∧
    (otherGroups.expected allListed others = .negated ↔
      ∃ r ∈ others, 0 < r.limit ∧ ∃ v ∈ r.values, r.limit < v) := by
  cases allListed <;> simp [otherGroups, FactStatus.all_eq_established_iff,
    FactStatus.all_eq_negated_iff, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    (within_iff _).1, (within_iff _).2]

/-- 一次核一组。其他组只影响超标条件。 -/
@[legal_model] def review : LegalModel (Series → Bool → List Series → Option Nat) :=
  ⟨{ individual.reading with
     supporting := individual.reading.supporting ++ otherGroups.reading.supporting.take 1
     conclusion := "本组已排除减征或任一其他组超标均不予减征。只有其他组已确认达标才能采用本组减征档。"
     scopeNote := "同一纳税人同月逐组重复本核查，不裁断适用标准、应税项目排序、减免冲突或税款舍入。"
     externalFacts := ["目标组与其他组当月的全部监测事实，按各自适用限值核对。"] },
   fun r allListed others =>
     let own := individual.expected r
     let rest := otherGroups.expected allListed others
     if own = some 100 ∨ rest = .negated then some 100
     else if rest = .established then own else none⟩

theorem review_iff (r : Series) (allListed : Bool) (others : List Series) :
    let own := individual.expected r
    let rest := otherGroups.expected allListed others
    let result := review.expected r allListed others
    (result = some 50 ↔ own = some 50 ∧ rest = .established) ∧
    (result = some 75 ↔ own = some 75 ∧ rest = .established) ∧
    (result = some 100 ↔ own = some 100 ∨ rest = .negated) ∧
    (result = none ↔ rest ≠ .negated ∧ own ≠ some 100 ∧
      (own = none ∨ rest = .undetermined)) := by
  simp only [review]
  cases otherGroups.expected allListed others <;> by_cases h : individual.expected r = some 100 <;>
    simp [h]

/-- 一次达到标准和一次超过标准产生不同后果。样本均值 50.5 不能截断为 50。 -/
theorem concentrations :
    review.expected ⟨100, [100, 1], true, true⟩ true [] = some 75 ∧
    review.expected ⟨100, [101, 0], true, true⟩ true [] = some 100 ∧
    review.expected ⟨100, [49], true, true⟩ true [] = some 50 ∧
    review.expected ⟨100, [50], true, true⟩ true [] = none ∧
    review.expected ⟨100, [70], true, true⟩ true [] = none ∧
    review.expected ⟨100, [71], true, true⟩ true [] = some 100 := by
  decide

/-- 第二组只参与超标核验。第二组未达到降幅、已经超标、证据欠缺分别处理。 -/
theorem no_pooling :
    let first : Series := ⟨100, [40], true, false⟩
    review.expected first true [⟨100, [90], true, true⟩] = some 50 ∧
    review.expected first false [⟨100, [101], false, true⟩] = some 100 ∧
    review.expected first false [⟨100, [90], true, true⟩] = none ∧
    review.expected ⟨100, [], true, true⟩ false [] = some 100 ∧
    review.expected ⟨100, [], false, true⟩ true [] = none := by
  decide

/-- 按两句中的完整限定语区分降幅和征收比例。百分之五十在第二句中分别出现两次。 -/
@[legal_model, legal_non_action] inductive RateTerm where
  | reduction (percent : Nat)
  | collection (percent : Nat)
  deriving DecidableEq, Repr

@[legal_model] def rateClauses : LegalModel (List RateTerm) :=
  ⟨{ rate.reading with
     scopeNote := "逐句核对降幅与征收比例。仅标出原文中的阈值，等号解释仍待核。" },
   [.reduction 30, .collection 75, .reduction 50, .collection 50]⟩

@[legal_model] def rateTerms : LegalModel.EnumerationMapping rateClauses :=
  rateClauses.mapAtoms
    [("纳税人排放应税大气污染物或者水污染物的浓度值低于国家和地方规定的污染物排放标准百分之三十的",
      .reduction 30),
     ("减按百分之七十五征收环境保护税", .collection 75),
     ("纳税人排放应税大气污染物或者水污染物的浓度值低于国家和地方规定的污染物排放标准百分之五十的",
      .reduction 50),
     ("减按百分之五十征收环境保护税", .collection 50)]

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxReduction
