import Init

/-!
# CnLaw.Semantics.ThirdPartyFraudVoidable — 《民法典》第三人欺诈可撤销要件的语义建模、善意悬崖与一致性证明

本模块基于仓库已收录的 `corpus/civil_code_general.md`（第 149 条，第 553 行），对《中华人民共和国民法典》
（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）第三人实施欺诈时受欺诈方撤销权的成立要件进行 Lean 4 正面核验。
第 149 条规定：“第三人实施欺诈行为，使一方在违背真实意思的情况下实施的民事法律行为，对方知道或者应当知道该欺诈行为的，
受欺诈方有权请求人民法院或者仲裁机构予以撤销。”

计量口径：日期以“日序号”自然数表示；可选日期一律以 `Option Nat` 承载，`none` 表示该日期事实尚未查明或者尚未发生，
不静默归零。本模块只核验撤销权的成立要件，不计算期间：第 152 条除斥期间（一年、九十日与五年最长期间）以及
第 188、192、195、199 条时效规则已由 `CnLaw/Semantics/CivilTimeLimits.lean` 参数化建模，本模块与之互补，不重复建模。

## 编号发现列表
1. **第三人欺诈与违背真实意思的构成**（第 149 条）：第三人实施欺诈行为，使一方在违背真实意思的情况下实施民事法律行为的，
   方进入第 149 条的评价范围。证明全称边界定理 `art149_third_party_fraud_required`、`art149_against_true_intent_required`，
   并以具体算例核验第三人未实施欺诈或者未致违背真实意思时撤销权不成立。
2. **相对人非善意要件的“知道或者应当知道”择一结构**（第 149 条但书）：对方知道该欺诈行为与应当知道该欺诈行为任一成立，
   撤销权即告成立；两者均不成立的，撤销权不成立。证明充要条件 `art149_counterparty_bad_faith_iff`，
   并以算例核验“明知”（知道为真、应当知道为假）与应知而不知（知道为假、应当知道为真）两侧均成立。
3. **相对人善意的布尔悬崖**（第 149 条）：相对人既不知道且不应当知道该欺诈行为的，为善意，撤销权不成立；
   相对人知道或者应当知道其一的，为非善意，撤销权成立。证明 `art149_good_faith_bars` 与悬崖算例
   `art149_revocation_cliffs_concrete`：同一欺诈事实下，相对人善意无过失时撤销权不成立，相对人明知时成立。
4. **四要件充要条件**（第 149 条）：证明 `art149_revocable_iff`——撤销权成立，当且仅当第三人实施欺诈行为、
   使一方违背真实意思实施、民事法律行为已实施、且对方知道或者应当知道该欺诈行为四者同时具备。
5. **择一充分性**（第 149 条但书）：证明 `art149_knew_suffices`、`art149_ought_to_know_suffices`——
   在前三要件齐备时，“知道”与“应当知道”各自独立足以使撤销权成立，彼此不以另一者为前提。
6. **善意与非善意的互补守恒**（第 149 条）：证明 `art149_good_faith_iff_not_bad_faith` 与 `art149_faith_exhaustive`——
   相对人善意当且仅当非善意不成立，且善意与非善意必居其一，二者既互斥又穷尽，无第三种状态。
7. **要件齐备下的非善意等价**（第 149 条）：证明 `art149_given_elements_revocable_iff_bad_faith`——
   前三要件齐备时，撤销权成立与非善意成立互为充要。
8. **撤销请求的现实可提性**（第 149 条后段）：受欺诈方请求人民法院或者仲裁机构撤销的，以撤销权成立且已提出请求为限。
   证明 `art149_request_day_none_unavailable`（请求日为 `none` 时，即使撤销权成立亦不可提）与 `art149_request_available_iff`，
   并以 `art149_request_cliffs_concrete` 核验 `some` 与 `none` 两支。

## 建模边界
建模边界：本模块不建模撤销权的行使期间与起算（第 152 条除斥期间、五年最长期间）——该部分由
`CnLaw/Semantics/CivilTimeLimits.lean` 以 `Calendar` 参数化建模，本模块仅在成立要件层面与其互补；不建模第 148 条
一方欺诈、第 150 条胁迫、第 151 条显失公平的构成要件（同批 `duress-revocable-window` 专题负责第 150 条，
与本模块条不同、起算点不同，仅互相声明边界）；不建模“应当知道”的个案认定标准、欺诈事实的举证责任分配、
撤销声明的具体方式以及人民法院或者仲裁机构的程序规则——该等裁量与程序事实由审理者认定，不在本模块建模。
-/

namespace CnLaw.Semantics.ThirdPartyFraudVoidable

/-- 第 149 条第三人欺诈撤销权成立要件输入：第三人是否实施欺诈行为、是否使一方在违背真实意思的情况下实施、
民事法律行为是否已实施、对方是否知道该欺诈行为、对方是否应当知道该欺诈行为。 -/
structure FraudElements where
  thirdPartyCommittedFraud : Bool
  causedAgainstTrueIntent : Bool
  juristicActPerformed : Bool
  counterpartyKnew : Bool
  counterpartyOughtToKnow : Bool
  deriving Repr, DecidableEq

/-- 第 149 条但书“对方知道或者应当知道该欺诈行为”：知道与应当知道任一成立即属非善意。 -/
def counterpartyBadFaith (e : FraudElements) : Bool :=
  e.counterpartyKnew || e.counterpartyOughtToKnow

/-- 第 149 条相对人善意：既不知道且不应当知道该欺诈行为。 -/
def counterpartyGoodFaith (e : FraudElements) : Bool :=
  !e.counterpartyKnew && !e.counterpartyOughtToKnow

/-- 第 149 条前三项构成要件：第三人实施欺诈行为、使一方在违背真实意思的情况下实施、民事法律行为已实施。 -/
def fraudElementsComplete (e : FraudElements) : Bool :=
  e.thirdPartyCommittedFraud && e.causedAgainstTrueIntent && e.juristicActPerformed

/-- 《民法典》第 149 条：
“第三人实施欺诈行为，使一方在违背真实意思的情况下实施的民事法律行为，对方知道或者应当知道该欺诈行为的，受欺诈方有权请求人民法院或者仲裁机构予以撤销。”
四项要件——第三人实施欺诈行为、使一方在违背真实意思的情况下实施、民事法律行为已实施、对方知道或者应当知道
该欺诈行为——全部齐备的，受欺诈方的撤销权成立；相对人善意（既不知道且不应当知道）的，撤销权不成立。 -/
def revocable (e : FraudElements) : Bool :=
  fraudElementsComplete e && counterpartyBadFaith e

/-- 撤销请求输入：成立要件与请求撤销之日（`none` 表示尚未向人民法院或者仲裁机构请求）。 -/
structure RevocationRequest where
  elements : FraudElements
  requestDay : Option Nat
  deriving Repr, DecidableEq

/-- 第 149 条撤销请求的现实可提性：撤销权成立且已提出请求（请求之日非 `none`）。 -/
def revocationRequestAvailable (r : RevocationRequest) : Bool :=
  revocable r.elements && r.requestDay.isSome

/-- 反空洞锚定理（`decide` 枚举锚 #1）：第 149 条四要件与相对人善恶的真值组合双向边界。
前三要件齐备且相对人明知的撤销权成立；相对人应知而不知的同样成立；相对人善意无过失的不成立；
第三人未实施欺诈、未致违背真实意思或者民事法律行为未实施的均不成立。 -/
theorem art149_revocation_cliffs_concrete :
    revocable ⟨true, true, true, true, false⟩ = true ∧
    revocable ⟨true, true, true, false, true⟩ = true ∧
    revocable ⟨true, true, true, false, false⟩ = false ∧
    revocable ⟨false, true, true, true, false⟩ = false ∧
    revocable ⟨true, false, true, true, false⟩ = false ∧
    revocable ⟨true, true, false, true, false⟩ = false := by
  decide

/-- 接口与边界规格定理：第 149 条撤销权成立的充要条件——四要件同时具备，且相对人非善意以“知道或者应当知道”
择一成立为足。 -/
theorem art149_revocable_iff (e : FraudElements) :
    revocable e = true ↔
      e.thirdPartyCommittedFraud = true ∧ e.causedAgainstTrueIntent = true ∧
        e.juristicActPerformed = true ∧
        (e.counterpartyKnew = true ∨ e.counterpartyOughtToKnow = true) := by
  cases e with
  | mk a b c d f => cases a <;> cases b <;> cases c <;> cases d <;> cases f <;>
      simp [revocable, fraudElementsComplete, counterpartyBadFaith]

/-- 接口与边界规格定理：第 149 条相对人善意的布尔悬崖——既不知道且不应当知道的，撤销权不成立。 -/
theorem art149_good_faith_bars (e : FraudElements)
    (h : counterpartyGoodFaith e = true) : revocable e = false := by
  rcases e with ⟨a, b, c, d, f⟩
  cases d <;> cases f <;>
    simp [revocable, fraudElementsComplete, counterpartyGoodFaith, counterpartyBadFaith] at h ⊢

/-- 接口与边界规格定理：第 149 条但书非善意要件的充要刻画——知道或者应当知道任一成立。 -/
theorem art149_counterparty_bad_faith_iff (knew oughtToKnow : Bool) :
    counterpartyBadFaith ⟨true, true, true, knew, oughtToKnow⟩ = true ↔
      knew = true ∨ oughtToKnow = true := by
  cases knew <;> cases oughtToKnow <;> simp [counterpartyBadFaith]

/-- 接口与边界规格定理：第 149 条择一充分性——前三要件齐备且相对人知道的，撤销权成立。 -/
theorem art149_knew_suffices (e : FraudElements)
    (h1 : e.thirdPartyCommittedFraud = true) (h2 : e.causedAgainstTrueIntent = true)
    (h3 : e.juristicActPerformed = true) (h4 : e.counterpartyKnew = true) :
    revocable e = true := by
  simp [revocable, fraudElementsComplete, counterpartyBadFaith, h1, h2, h3, h4]

/-- 接口与边界规格定理：第 149 条择一充分性——前三要件齐备且相对人应当知道的，撤销权成立。 -/
theorem art149_ought_to_know_suffices (e : FraudElements)
    (h1 : e.thirdPartyCommittedFraud = true) (h2 : e.causedAgainstTrueIntent = true)
    (h3 : e.juristicActPerformed = true) (h4 : e.counterpartyOughtToKnow = true) :
    revocable e = true := by
  simp [revocable, fraudElementsComplete, counterpartyBadFaith, h1, h2, h3, h4]

/-- 接口与边界规格定理：第 149 条全称边界——第三人未实施欺诈行为的，撤销权不成立。 -/
theorem art149_third_party_fraud_required (e : FraudElements)
    (h : e.thirdPartyCommittedFraud = false) : revocable e = false := by
  simp [revocable, fraudElementsComplete, h]

/-- 接口与边界规格定理：第 149 条全称边界——未使一方在违背真实意思的情况下实施的，撤销权不成立。 -/
theorem art149_against_true_intent_required (e : FraudElements)
    (h : e.causedAgainstTrueIntent = false) : revocable e = false := by
  simp [revocable, fraudElementsComplete, h]

/-- 守恒与一致性定理：第 149 条相对人善意当且仅当非善意不成立——善意与非善意互补，无第三种状态。 -/
theorem art149_good_faith_iff_not_bad_faith (e : FraudElements) :
    counterpartyGoodFaith e = true ↔ counterpartyBadFaith e = false := by
  cases e with
  | mk a b c d f => cases d <;> cases f <;>
      simp [counterpartyGoodFaith, counterpartyBadFaith]

/-- 守恒与一致性定理：第 149 条善意与非善意必居其一——相对人要么善意，要么知道或者应当知道该欺诈行为。 -/
theorem art149_faith_exhaustive (e : FraudElements) :
    counterpartyGoodFaith e = true ∨ counterpartyBadFaith e = true := by
  cases e with
  | mk a b c d f => cases d <;> cases f <;>
      simp [counterpartyGoodFaith, counterpartyBadFaith]

/-- 接口与边界规格定理：第 149 条前三要件齐备时，撤销权成立与非善意成立互为充要。 -/
theorem art149_given_elements_revocable_iff_bad_faith (e : FraudElements)
    (h : fraudElementsComplete e = true) :
    revocable e = true ↔ counterpartyBadFaith e = true := by
  simp [revocable, h]

/-- 反空洞锚定理（`Option Nat` `none` 分支）：请求日为 `none` 时，即使撤销权成立，亦无可提出的撤销请求。 -/
theorem art149_request_day_none_unavailable (e : FraudElements)
    (h : revocable e = true) :
    revocationRequestAvailable ⟨e, none⟩ = false := by
  simp [revocationRequestAvailable, h]

/-- 接口与边界规格定理：第 149 条撤销请求可提性的充要刻画——撤销权成立且请求日非 `none`。 -/
theorem art149_request_available_iff (r : RevocationRequest) :
    revocationRequestAvailable r = true ↔
      revocable r.elements = true ∧ r.requestDay.isSome = true := by
  cases r with
  | mk e d => cases d <;> simp [revocationRequestAvailable]

/-- 反空洞锚定理（`decide` 枚举锚 #2）：第 149 条撤销请求的 `some` 与 `none` 两支双向边界。
撤销权成立且已请求的可以提出；撤销权成立但未请求（`none`）的不可提出；撤销权不成立的无论是否请求均不可提出。 -/
theorem art149_request_cliffs_concrete :
    revocationRequestAvailable ⟨⟨true, true, true, true, false⟩, some 100⟩ = true ∧
    revocationRequestAvailable ⟨⟨true, true, true, true, false⟩, none⟩ = false ∧
    revocationRequestAvailable ⟨⟨true, true, true, false, false⟩, some 100⟩ = false ∧
    revocationRequestAvailable ⟨⟨true, true, true, false, false⟩, none⟩ = false := by
  decide

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 149 条锚点算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第149条第三人欺诈可撤销要件：相对人善意悬崖与撤销请求"
  IO.println s!"    - 第149条四要件(明知/应知而不知/善意无过失): {CnLaw.Semantics.ThirdPartyFraudVoidable.revocable ⟨true, true, true, true, false⟩} / {CnLaw.Semantics.ThirdPartyFraudVoidable.revocable ⟨true, true, true, false, true⟩} / {CnLaw.Semantics.ThirdPartyFraudVoidable.revocable ⟨true, true, true, false, false⟩}"
  IO.println s!"    - 第149条要件缺失(无第三人欺诈/未违背真实意思/未实施): {CnLaw.Semantics.ThirdPartyFraudVoidable.revocable ⟨false, true, true, true, false⟩} / {CnLaw.Semantics.ThirdPartyFraudVoidable.revocable ⟨true, false, true, true, false⟩} / {CnLaw.Semantics.ThirdPartyFraudVoidable.revocable ⟨true, true, false, true, false⟩}"
  IO.println s!"    - 第149条善意非善意(善意 iff 非善意不成立; 必居其一): {CnLaw.Semantics.ThirdPartyFraudVoidable.counterpartyGoodFaith ⟨true, true, true, false, false⟩} / {CnLaw.Semantics.ThirdPartyFraudVoidable.counterpartyBadFaith ⟨true, true, true, false, false⟩}"
  IO.println s!"    - 第149条撤销请求(有权且第100日请求 vs 未请求none; 善意者有权? ): {CnLaw.Semantics.ThirdPartyFraudVoidable.revocationRequestAvailable ⟨⟨true, true, true, true, false⟩, some 100⟩} / {CnLaw.Semantics.ThirdPartyFraudVoidable.revocationRequestAvailable ⟨⟨true, true, true, true, false⟩, none⟩} / {CnLaw.Semantics.ThirdPartyFraudVoidable.revocationRequestAvailable ⟨⟨true, true, true, false, false⟩, some 100⟩}"

end CnLaw.Semantics.ThirdPartyFraudVoidable
