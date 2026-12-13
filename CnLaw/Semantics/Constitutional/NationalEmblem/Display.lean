import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国徽法》悬挂用国徽的制作、尺度与禁挂事由

2020-10-17 第二次修正，修正决定自 2021-01-01 施行。
先按第十六条核对制作主体、标称直径和非通用尺度要求，再按第十四条判断禁挂事由。
只处理拟悬挂的实物。实测公差、具体规格鉴定及某场所是否负有悬挂义务另行核定。
原文见全国人大常委会公报 2020 年第 5 期：
https://wb.flk.npc.gov.cn/flfg/PDF/c42d9adfc948404c993f5587a800b67a.pdf
-/

namespace CnLaw.Semantics.NationalEmblem
open CnLaw CnLaw.Organization

/-! ## 第十六条第一款 -/

@[legal_source] def art16p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_021", "2020-10-17", ⟨16, 0⟩, "1"⟩
  quotation := "悬挂的国徽由国家指定的企业统一制作，其直径的通用尺度为下列三种：（一）一百厘米；（二）八十厘米；（三）六十厘米。"

/-- 标称直径 n/d 厘米。缺记录或任一数为零均无法分类；不对实测值取整。 -/
@[legal_model] def standard : Option (Nat × Nat) → FactStatus
  | none => .undetermined
  | some (n, d) =>
    if n = 0 ∨ d = 0 then .undetermined
    else if n = 100*d ∨ n = 80*d ∨ n = 60*d then .established else .negated

/-- 国家指定和实际由该企业统一制作须指向同一企业，适用于两类尺度。 -/
@[legal_model] def production (designated madeByIt : FactStatus) : FactStatus :=
  designated.and madeByIt

@[legal_model] def manufactureBinding :=
  LegalModel.mk
    { source := art16p1
      methods := [.literal]
      conclusion := "制作主体要求覆盖所有悬挂用国徽；下列三种限定通用直径，不能据此排除其他尺度。"
      scopeNote := "第一款仅核制作主体和通用尺度分类，二者分别输出。"
      assumptions := ["以正有理数厘米表示标称直径，缺失或无效记录保留未定。"]
      externalFacts := ["国家指定资格、实际统一制作关系及标称直径。"] }
    (production, standard)

/-- 任一制作要件均不可省略。 -/
theorem production_iff (a b : FactStatus) :
    production a b = .established ↔ a = .established ∧ b = .established :=
  FactStatus.and_eq_established_iff a b

/-- 完整分类，包含零分母和零直径。 -/
theorem standard_iff (n d : Nat) :
    standard (some (n,d)) = .established ↔
      0 < n ∧ 0 < d ∧ (n = 60*d ∨ n = 80*d ∨ n = 100*d) := by
  simp only [standard]
  split <;> (try split) <;> simp <;> omega

theorem unclassified_iff (x : Option (Nat × Nat)) :
    standard x = .undetermined ↔ x = none ∨ (∃ d, x = some (0,d)) ∨ (∃ n, x = some (n,0)) := by
  rcases x with _ | ⟨n,d⟩
  · simp [standard]
  · simp only [standard]
    split <;> (try split) <;> simp <;> omega

/-! ## 第十六条第二款 -/

@[legal_source] def art16p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_021", "2020-10-17", ⟨16, 0⟩, "2"⟩
  quotation := "需要悬挂非通用尺度国徽的，应当按照通用尺度成比例适当放大或者缩小，并与使用目的、所在建筑物、周边环境相适应。"

/-- 需要性独立核定。否定表示本款义务未触发，不据此认定允许悬挂。 -/
@[legal_model] def specialDuty (size : Option (Nat × Nat)) (need : FactStatus) : FactStatus :=
  (standard size).not.and need

/-- scaled 指以通用尺度为基准成比例适当放大或缩小；后三项分别核对适应性。 -/
@[legal_model] def specialFailure (size : Option (Nat × Nat))
    (need scaled purpose building surroundings : FactStatus) : FactStatus :=
  (specialDuty size need).and (FactStatus.all [scaled, purpose, building, surroundings]).not

@[legal_model] def specialBinding :=
  LegalModel.mk
    { source := art16p2
      methods := [.literal, .systematic]
      conclusion := "需要悬挂非通用尺度时，“应当”引出义务，“并”连接适当等比缩放和三项适应性要求，任一不满足即未履行该要求。"
      scopeNote := "分别判断义务触发和未履行；不从直径推定需要性，也不推定第十四条的不合规格。"
      supporting := [⟨art16p1, .relatedProvision, "同版第一款列出判断非通用尺度所需的全部通用尺度。"⟩]
      externalFacts := ["需要性、缩放基准与比例及适当性、用途、建筑物和周边环境的适应性。"] }
    (specialDuty, specialFailure)

/-- 不是区间判断。有效直径须与三档逐一不同，且需要性已核实。 -/
theorem duty_iff (n d : Nat) (need : FactStatus) :
    specialDuty (some (n,d)) need = .established ↔
      0 < n ∧ 0 < d ∧ n ≠ 60*d ∧ n ≠ 80*d ∧ n ≠ 100*d ∧ need = .established := by
  unfold specialDuty
  rw [FactStatus.and_eq_established_iff]
  simp only [standard]
  cases need <;> split <;> (try split) <;> simp [FactStatus.not] <;> omega

private theorem all_negated (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ .negated ∈ xs := by
  induction xs with
  | nil => simp [FactStatus.all]
  | cons x xs ih =>
    simp only [FactStatus.all, List.mem_cons, ← ih]
    cases x <;> cases FactStatus.all xs <;> decide

/-- 有已知的不符合项时，其他项目缺证不掩盖该项；单纯缺证不足以认定未履行。 -/
theorem failure_iff (size : Option (Nat × Nat)) (need s p b e : FactStatus) :
    specialFailure size need s p b e = .established ↔
      specialDuty size need = .established ∧
      (s = .negated ∨ p = .negated ∨ b = .negated ∨ e = .negated) := by
  have h (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  rw [specialFailure, FactStatus.and_eq_established_iff, h, all_negated]
  simp [eq_comm]

/-- 在需要性成立时，资料不足不能反推为非通用尺度。 -/
theorem missing_size (size : Option (Nat × Nat)) (h : standard size = .undetermined) :
    specialDuty size .established = .undetermined := by rw [specialDuty, h]; rfl

/-! ## 第十四条 -/

/-- 不合规格由外部鉴定；三项分别表示破损、污损、不合规格。 -/
@[legal_model] def prohibited (damaged soiled outOfSpec : FactStatus) : FactStatus :=
  damaged.or (soiled.or outOfSpec)

@[legal_model] def prohibitionBinding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := {
       provision := ⟨.registered "cn_02_021", "2020-10-17", ⟨14, 0⟩, "1"⟩
       quotation := "不得悬挂破损、污损或者不合规格的国徽。" }
     methods := [.literal, .systematic]
     conclusion := "或者表示任一项成立即触发禁令。另有非通用尺度规则，故仅凭非通用不能推定不合规格。"
     scopeNote := "仅核本条禁挂事由；全部排除也不授予悬挂许可。"
     supporting := [⟨art16p2, .relatedProvision, "同版第十六条第二款明确规范非通用尺度的缩放和适应性。"⟩]
     externalFacts := ["破损、污损和规格鉴定分别核实。"] }, prohibited⟩

theorem prohibited_iff (a b c : FactStatus) :
    prohibited a b c = .established ↔ a = .established ∨ b = .established ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem excluded_iff (a b c : FactStatus) :
    prohibited a b c = .negated ↔ a = .negated ∧ b = .negated ∧ c = .negated := by
  simp [prohibited, FactStatus.or_eq_negated_iff]

/-- 合成边界：80 厘米两侧各差 0.1 厘米，另核对等值分数、缺证及无效值。 -/
theorem diameter_examples :
    standard (some (60,1)) = .established ∧ standard (some (100,1)) = .established ∧
    standard (some (799,10)) = .negated ∧ standard (some (800,10)) = .established ∧
    standard (some (801,10)) = .negated ∧ standard none = .undetermined ∧
    standard (some (0,1)) = .undetermined ∧ standard (some (80,0)) = .undetermined := by decide

/-- 合成对照：只改变环境适应性，或只改变需要性。 -/
theorem special_examples :
    let check := fun need env => specialFailure (some (90,1)) need .established .established .established env
    check .established .established = .negated ∧ check .established .negated = .established ∧
    check .established .undetermined = .undetermined ∧ check .negated .negated = .negated ∧
    check .undetermined .negated = .undetermined := by decide

/-- 同一非通用标称直径，符合第二款仍不能排除破损禁挂。 -/
theorem display_examples :
    specialDuty (some (90,1)) .established = .established ∧
    specialFailure (some (90,1)) .established .established .established .established .established = .negated ∧
    prohibited .negated .negated .negated = .negated ∧
    prohibited .negated .negated .undetermined = .undetermined ∧
    prohibited .established .negated .negated = .established := by decide

end CnLaw.Semantics.NationalEmblem
