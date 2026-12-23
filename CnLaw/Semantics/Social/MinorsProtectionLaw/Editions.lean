import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国未成年人保护法》统一版别身份与公共三值组合子

本文件登记《中华人民共和国未成年人保护法》（`cn_06_005`）2024 年 4 月 26 日第二次修正版的
唯一版别身份家族 `minorsProtectionFamily`，并提供各章语义模型共用的三值事实逻辑辅助函数。

- 法源编号：`cn_06_005`
- 现行版本：2024-04-26 第二次修正并施行（第十四届全国人大常委会第九次会议决定修改第九条，
  其余条款承继 2020-10-17 修订、2021-06-01 施行文本）
- 正文摘要：`cfde9ee1f16f2d7b24c28a30c4dde8d74a93e8d0c1b6f72f4a19c5ae4430acf8`
- 适用边界：本文件仅维护版别身份与纯逻辑辅助算子，不替代具体条款的法源与解释绑定，
  亦不与既有的 `CnLaw.Semantics.Social.MinorsProtection.Safeguards`（第 22、61、62、92–94 条）
  或 `CnLaw.Semantics.Social.CareAndAccess.Care`（第 21 条）冲突。
-/

namespace CnLaw.Semantics.Social.MinorsProtectionLaw

open CnLaw CnLaw.Organization

/-- 《中华人民共和国未成年人保护法》已固定正文的版别身份。 -/
inductive MinorsProtectionEdition where
  | amended2024
  deriving DecidableEq, Repr

/-- 2024 年 4 月 26 日第二次修正文本的全国目录固定版本元数据。 -/
@[legal_auxiliary "全国目录固定正文及第二次修正版的施行起点，个案适用另查"]
def edition2024 : Edition.Version :=
  ⟨"cn_06_005", "lexifina/china-law@8cfb75cf/法律/未成年人保护法",
   "cfde9ee1f16f2d7b24c28a30c4dde8d74a93e8d0c1b6f72f4a19c5ae4430acf8", 20240426, none⟩

/-- 《中华人民共和国未成年人保护法》唯一版别身份家族。 -/
@[legal_edition_family]
def minorsProtectionFamily : Edition.Family MinorsProtectionEdition :=
  let r : Edition.Reference := ⟨edition2024.instrument, "2024-04-26"⟩
  ⟨r.instrument, [(.amended2024, ⟨r, "中华人民共和国未成年人保护法"⟩)],
   by decide, by decide, by decide, by decide, [(.amended2024, ⟨r, edition2024⟩)]⟩

/-- 三值事实列表析取（强 Kleene 析取，空列表为已排除）。 -/
@[legal_auxiliary "对列表逐元素作三值析取，空列表无命中"]
def anyOf {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

/-- 三值事实列表合取（强 Kleene 合取，空列表为已证实）。 -/
@[legal_auxiliary "对列表逐元素作三值合取，空列表无额外约束"]
def allOf {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).and acc) .established

/-- 主体或场景适用前提未获确证时，拒绝输出确定法律判断（fail-closed）。 -/
@[legal_auxiliary "适用前提未确证时保持未决，避免将缺证误判为否定或成立"]
def checked (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 强 Kleene 析取的确证等价刻画。 -/
@[legal_auxiliary "三值析取的确证条件"]
theorem factStatus_or_established_iff (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

/-- 强 Kleene 否定的确证等价刻画。 -/
@[legal_auxiliary "三值否定的确证条件"]
theorem factStatus_not_established_iff (x : FactStatus) :
    x.not = .established ↔ x = .negated := by
  cases x <;> decide

/-- `checked` 在前提已证实时的化简。 -/
@[legal_auxiliary "前提确证时退化为内部三值判断"]
theorem checked_established (r : FactStatus) :
    checked .established r = r := rfl

/-- `checked` 在前提未证实时的未决性。 -/
@[legal_auxiliary "前提未确证时输出未决"]
theorem checked_not_established {s : FactStatus} (h : s ≠ .established) (r : FactStatus) :
    checked s r = .undetermined := by
  simp [checked, h]

example : minorsProtectionFamily.reference? .amended2024 =
    some ⟨"cn_06_005", "2024-04-26"⟩ := by decide

example : minorsProtectionFamily.pinnedText .amended2024 = some edition2024 := by decide

end CnLaw.Semantics.Social.MinorsProtectionLaw
