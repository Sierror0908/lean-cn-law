import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国邮政法》统一版别身份与公共辅助引理

全国人大常委会 2015 年 4 月 24 日第二次修正，同日施行。
正文逐字核对仓库固定全国法律镜像 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`
之 `法律/邮政法/第001条.md` 至 `第087条.md`（与全国人大现行有效法律目录登记版别一致）。

本文件提供全专题共享的唯一 `@[legal_edition_family]` 声明（`postalLawFamily`）以及
纯三值逻辑（`FactStatus`）代数辅助引理，不重复声明法源常量，也不替代具体条文模型。
-/

namespace CnLaw.Semantics.Economic.PostalLaw
open CnLaw CnLaw.Organization

/-- 《中华人民共和国邮政法》已核对版别身份。 -/
inductive PostalEdition where
  | amended2015
  deriving DecidableEq, Repr

/-- 《中华人民共和国邮政法》（`cn_05_006`）唯一版别家族声明。
仅登记已核对版别身份，未在公开仓库固定全文摘要时不虚构正文指纹。 -/
@[legal_edition_family] def postalLawFamily : CnLaw.Edition.Family PostalEdition :=
  { instrument := "cn_05_006"
    registered := [(.amended2015, ⟨⟨"cn_05_006", "2015-04-24"⟩, "中华人民共和国邮政法"⟩)]
    nonempty := by decide
    sameInstrument := by decide
    uniqueKeys := by decide
    uniqueValues := by decide }

@[legal_auxiliary "三值逻辑合取成立的等价展开"]
theorem fs_and_established (x y : FactStatus) :
    x.and y = .established ↔ x = .established ∧ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值逻辑合取否定的等价展开"]
theorem fs_and_negated (x y : FactStatus) :
    x.and y = .negated ↔ x = .negated ∨ y = .negated := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值逻辑析取成立的等价展开"]
theorem fs_or_established (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值逻辑析取否定的等价展开"]
theorem fs_or_negated (x y : FactStatus) :
    x.or y = .negated ↔ x = .negated ∧ y = .negated := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值逻辑否定成立的等价展开"]
theorem fs_not_established (x : FactStatus) :
    x.not = .established ↔ x = .negated := by
  cases x <;> decide

@[legal_auxiliary "三值逻辑否定否定的等价展开"]
theorem fs_not_negated (x : FactStatus) :
    x.not = .negated ↔ x = .established := by
  cases x <;> decide

@[legal_auxiliary "条件分支下的三值肯定等价展开"]
theorem fs_guarded_established (p : Prop) [Decidable p] (x : FactStatus) :
    (if p then x else FactStatus.undetermined) = .established ↔ p ∧ x = .established := by
  split <;> simp_all

@[legal_auxiliary "条件分支投影到二元组第一分量"]
theorem pair_fst_ite {α β : Type} (p : Prop) [Decidable p] (x y : α × β) :
    (if p then x else y).1 = if p then x.1 else y.1 := by
  split <;> rfl

@[legal_auxiliary "条件分支投影到二元组第二分量"]
theorem pair_snd_ite {α β : Type} (p : Prop) [Decidable p] (x y : α × β) :
    (if p then x else y).2 = if p then x.2 else y.2 := by
  split <;> rfl

end CnLaw.Semantics.Economic.PostalLaw
