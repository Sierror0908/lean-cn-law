import CnLaw.Generated.EditionHistory
import CnLaw.Generated.ValidityEvents
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国劳动争议调解仲裁法》统一版别与整法施行（第54条）

- 官方法名：《中华人民共和国劳动争议调解仲裁法》（`cn_09_007`）
- 文本版别：2007年12月29日第十届全国人民代表大会常务委员会第三十一次会议通过（中华人民共和国主席令第八十号），
  2008年5月1日起施行；固定语料 `corpus/labor_arbitration_law.md`（SHA-256 与
  `CnLaw.Generated.EditionHistory.editionVersion_labor_arbitration_law` 一致）。
- 本文件统一声明本法版别家族 `laborDisputeArbitrationFamily`（单所有权），并按固定效力登记建模第54条整法施行规定；
  个案溯及力与跨期过渡适用由具体争议法源另行判断。
-/

namespace CnLaw.Semantics.Procedural.LaborDisputeArbitration.Editions

open CnLaw.Generated.EditionHistory
open CnLaw.Generated.ValidityEvents
open CnLaw.LawSource

/-- 本法已核对的唯一现行版别（2007年制定，2008年5月1日施行）。 -/
inductive Edition where
  | enacted2007
  deriving DecidableEq, Repr

/-- 《劳动争议调解仲裁法》统一版别家族，关联固定语料摘要与整法效力窗口。 -/
@[legal_edition_family]
def laborDisputeArbitrationFamily : CnLaw.Edition.Family Edition :=
  { instrument := edition_labor_arbitration_law_2007_12_29.instrument
    registered := [(.enacted2007, ⟨edition_labor_arbitration_law_2007_12_29, "中华人民共和国劳动争议调解仲裁法"⟩)]
    nonempty := by decide
    sameInstrument := by decide
    uniqueKeys := by decide
    uniqueValues := by decide
    pinnedVersions := [(.enacted2007, ⟨edition_labor_arbitration_law_2007_12_29, editionVersion_labor_arbitration_law⟩)] }

/-- 第54条：本法自2008年5月1日起施行（关联 `ValidityEvents` 固定效力登记）。 -/
@[legal_model, legal_validity_event]
def art54Commencement : LegalModel CnLaw.TemporalValidity.Directive :=
  LegalModel.validity
    { source := review_labor_arbitration_law_2007_12_29_54_1.source
      methods := [.literal]
      conclusion := "第54条明确规定本法自2008年5月1日起施行。"
      scopeNote := "仅刻画整法文本施行起算日，不替代跨期劳动争议的个案程序衔接或溯及力判断。" }
    review_labor_arbitration_law_2007_12_29_54_1 rfl

/-- 第54条所载整法施行事件精确指向 `labor_arbitration_law` 语料于 2008-05-01 起施行。 -/
theorem art54_commencement_directive :
    art54Commencement.expected =
      ⟨[⟨.corpus "labor_arbitration_law", 20080501, .commencement⟩]⟩ := rfl

/-- 施行日前一日（2008-04-30）尚未落入已记录施行窗口；施行当日（2008-05-01）与第54条施行登记一致，唯一确定为现行制定版。 -/
theorem art54_effective_date_boundary :
    art54Commencement.expected = ⟨[⟨.corpus "labor_arbitration_law", 20080501, .commencement⟩]⟩ ∧
    laborDisputeArbitrationFamily.textAt [.enacted2007] 20080430 = .outsideRecordedPeriods ∧
    laborDisputeArbitrationFamily.textAt [.enacted2007] 20080501 =
      .unique editionVersion_labor_arbitration_law := by
  decide

/-- 三值事实强克林合取否定的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实强克林合取否定的纯逻辑展开引理"]
theorem factAnd_eq_negated_iff (a b : CnLaw.Organization.FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-- 三值事实强克林析取成立的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实强克林析取成立的纯逻辑展开引理"]
theorem factOr_eq_established_iff (a b : CnLaw.Organization.FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 三值事实强克林列表合取否定的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实强克林列表合取否定的纯逻辑展开引理"]
theorem factAll_eq_negated_iff : ∀ (xs : List CnLaw.Organization.FactStatus),
    CnLaw.Organization.FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [CnLaw.Organization.FactStatus.all]
  | x :: xs => by
    simp only [CnLaw.Organization.FactStatus.all, factAnd_eq_negated_iff, List.mem_cons,
      exists_eq_or_imp]
    rw [factAll_eq_negated_iff xs]

end CnLaw.Semantics.Procedural.LaborDisputeArbitration.Editions
