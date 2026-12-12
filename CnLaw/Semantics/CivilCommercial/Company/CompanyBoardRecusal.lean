import CnLaw.Semantics.CivilCommercial.Company.CompanyLaw

/-!
# CnLaw.Semantics.CompanyBoardRecusal — 《公司法》第68、73、120、124、125、139条董事会表决与关联董事回避

本模块依据 2023 年修订、2024 年 7 月 1 日施行的《中华人民共和国公司法》（`corpus/company_law.md`），
对依法设董事会公司的普通董事会表决门槛与上市公司关联董事回避及决策机关移交规则进行形式化核验：

1. **普通董事会双过半与一人一票**（第68条第1款、第73条第2–3款、第120条第2款、第124条第1–2款；
   不含第75条、第128条不设董事会仅设一名董事的小规模公司）：
   - 出席门槛：`total < 2 * present`（过半数董事出席方可举行）；
   - 通过门槛：`total < 2 * yes`（全体董事过半数通过，一人一票）；
   - 完整刻画 `none` / `quorumNotMet` / `approved` / `rejected` 充要条件、赞成过半蕴含出席过半、
     出席过半但未达全体过半的 4 人董事会最小反例，以及偶数董事会 `k:k` 对半僵局。

2. **上市公司关联董事回避与决策机关切换**（第125条第1款、第139条）：
   - 关联董事不得行使表决权，亦不得代理其他董事行使表决权；
   - 出席无关联关系董事人数不足 3 人的，应当将该事项提交上市公司股东会审议（决策机关切换为股东会）；
   - 出席无关联关系董事满 3 人时，须过半数无关联关系董事出席方可举行，并经全体无关联关系董事过半数通过；
   - 证明无关联董事总数不足 3 人时恒移交股东会、零关联董事且满 3 人出席时与第124条普通规则完全等价，
     并给出“无关联董事从 3 人减至 2 人”及“3 名无关联董事中出席从 3 人减至 2 人（赞成票本身已过半）”
     时决策机关从董事会切换至股东会的全称与席位级对偶算例。
-/

namespace CnLaw.Semantics.CompanyLaw.BoardRecusal

/-! ## 一、普通董事会表决规则（第68、73、120、124条） -/

/-- 普通董事会单次议案计票记录（适用于依法设董事会、成员三人以上的公司）。 -/
structure OrdinaryBoardTally where
  total : Nat
  present : Nat
  yes : Nat
  deriving DecidableEq, Repr

/-- 数字自洽性：董事会成员不少于 3 人，且赞成人数 ≤ 出席人数 ≤ 全体董事人数。 -/
def OrdinaryBoardTally.valid (t : OrdinaryBoardTally) : Bool :=
  decide (3 ≤ t.total ∧ t.yes ≤ t.present ∧ t.present ≤ t.total)

/-- 普通董事会表决结果。 -/
inductive OrdinaryBoardResult where
  | quorumNotMet  -- 出席董事未过全体董事半数，会议不得举行
  | approved      -- 过半数董事出席且经全体董事过半数通过
  | rejected      -- 过半数董事出席但赞成票未过全体董事半数
  deriving DecidableEq, Repr

/-- 第73条第2–3款、第124条第1–2款（无回避情形）。非法或不足 3 人输入返回 `none`。 -/
def ordinaryBoardVote (t : OrdinaryBoardTally) : Option OrdinaryBoardResult :=
  if !t.valid then none
  else if 2 * t.present ≤ t.total then some .quorumNotMet
  else if t.total < 2 * t.yes then some .approved
  else some .rejected

/-- 普通董事会返回 `none` 的充要条件。 -/
theorem ordinary_none_iff (t : OrdinaryBoardTally) :
    ordinaryBoardVote t = none ↔
      t.total < 3 ∨ t.present < t.yes ∨ t.total < t.present := by
  unfold ordinaryBoardVote OrdinaryBoardTally.valid
  by_cases hv : 3 ≤ t.total ∧ t.yes ≤ t.present ∧ t.present ≤ t.total
  · by_cases hq : 2 * t.present ≤ t.total <;>
    by_cases hy : t.total < 2 * t.yes <;>
    simp [hv, hq, hy] <;> omega
  · simp [hv]
    omega

/-- 普通董事会决议通过的充要条件：因 `yes ≤ present`，全体过半赞成自动蕴含出席过半。 -/
theorem ordinary_approved_iff (t : OrdinaryBoardTally) :
    ordinaryBoardVote t = some .approved ↔
      3 ≤ t.total ∧ t.yes ≤ t.present ∧ t.present ≤ t.total ∧ t.total < 2 * t.yes := by
  unfold ordinaryBoardVote OrdinaryBoardTally.valid
  by_cases hv : 3 ≤ t.total ∧ t.yes ≤ t.present ∧ t.present ≤ t.total
  · by_cases hq : 2 * t.present ≤ t.total
    · simp [hv, hq]
      omega
    · by_cases hy : t.total < 2 * t.yes
      · simp [hv, hq, hy]
      · simp [hv, hq, hy]
  · simp [hv]
    omega

/-- 普通董事会未达举行门槛（`quorumNotMet`）的充要条件。 -/
theorem ordinary_quorum_not_met_iff (t : OrdinaryBoardTally) :
    ordinaryBoardVote t = some .quorumNotMet ↔
      3 ≤ t.total ∧ t.yes ≤ t.present ∧ t.present ≤ t.total ∧ 2 * t.present ≤ t.total := by
  unfold ordinaryBoardVote OrdinaryBoardTally.valid
  by_cases hv : 3 ≤ t.total ∧ t.yes ≤ t.present ∧ t.present ≤ t.total
  · by_cases hq : 2 * t.present ≤ t.total
    · simp [hv, hq]
    · by_cases hy : t.total < 2 * t.yes
      · simp [hv, hq, hy]
      · simp [hv, hq, hy]
  · simp [hv]
    omega

/-- 普通董事会有效举行但未通过（`rejected`）的充要条件。 -/
theorem ordinary_rejected_iff (t : OrdinaryBoardTally) :
    ordinaryBoardVote t = some .rejected ↔
      3 ≤ t.total ∧ t.yes ≤ t.present ∧ t.present ≤ t.total ∧
        t.total < 2 * t.present ∧ 2 * t.yes ≤ t.total := by
  unfold ordinaryBoardVote OrdinaryBoardTally.valid
  by_cases hv : 3 ≤ t.total ∧ t.yes ≤ t.present ∧ t.present ≤ t.total
  · by_cases hq : 2 * t.present ≤ t.total
    · simp [hv, hq]
      omega
    · by_cases hy : t.total < 2 * t.yes
      · simp [hv, hq, hy]
      · simp [hv, hq, hy]
        omega
  · simp [hv]
    omega

/-- 赞成票超过全体董事半数时，出席人数必然已经超过全体董事半数。 -/
theorem ordinary_approval_implies_quorum (t : OrdinaryBoardTally)
    (h : ordinaryBoardVote t = some .approved) :
    t.total < 2 * t.present := by
  rw [ordinary_approved_iff] at h
  omega

/-- 分母辨析最小算例（4 人董事会、3 人出席、2 人赞成）：
出席人数与出席者中的赞成比例均过半（`3 > 4/2` 且 `2 > 3/2`），但未过全体董事半数（`2 ≤ 4/2`），决议未通过。 -/
theorem ordinary_attending_majority_insufficient :
    ordinaryBoardVote ⟨4, 3, 2⟩ = some .rejected ∧
    ordinaryBoardVote ⟨4, 3, 3⟩ = some .approved := by
  decide

/-- 偶数董事会对半僵局：对任意 `k ≥ 2`（`2 * k` 名董事全员出席，`k` 票赞成），
虽达到二分之一，但因法定“过半数”且“一人一票”，决议恒不通过。 -/
theorem ordinary_even_board_split_deadlock (k : Nat) (hk : 2 ≤ k) :
    ordinaryBoardVote ⟨2 * k, 2 * k, k⟩ = some .rejected := by
  rw [ordinary_rejected_iff]
  dsimp only
  omega

/-! ## 二、上市公司关联董事回避与决策机关移交（第125条第1款、第139条） -/

/-- 上市公司就特定决议事项核定关联回避后的计票记录。 -/
structure ListedRecusalTally where
  total : Nat
  related : Nat
  unrelatedPresent : Nat
  unrelatedYes : Nat
  deriving DecidableEq, Repr

/-- 无关联关系董事总人数。 -/
def ListedRecusalTally.unrelatedTotal (t : ListedRecusalTally) : Nat :=
  t.total - t.related

/-- 数字自洽性：董事会成员不少于 3 人，关联人数 ≤ 总人数，无关联赞成 ≤ 无关联出席 ≤ 无关联总数。 -/
def ListedRecusalTally.valid (t : ListedRecusalTally) : Bool :=
  decide (3 ≤ t.total ∧ t.related ≤ t.total ∧
    t.unrelatedYes ≤ t.unrelatedPresent ∧ t.unrelatedPresent ≤ t.total - t.related)

/-- 有权对该事项作出实体决议的公司机关。 -/
inductive DecisionOrgan where
  | board
  | shareholdersMeeting
  deriving DecidableEq, Repr

/-- 《公司法》第139条董事会阶段处理结果。 -/
inductive Art139Outcome where
  | referToShareholders  -- 出席无关联关系董事不足三人，须提交上市公司股东会审议
  | quorumNotMet         -- 出席无关联关系董事满三人但未过无关联董事半数，会议不得举行
  | boardApproved        -- 满足出席门槛且经全体无关联关系董事过半数通过
  | boardRejected        -- 满足出席门槛但未获全体无关联关系董事过半数通过
  deriving DecidableEq, Repr

/-- 从第139条处理结果提取当前有权作出实体决定的机关（未达举行门槛时为 `none`）。 -/
def Art139Outcome.decisionOrgan : Art139Outcome → Option DecisionOrgan
  | .referToShareholders => some .shareholdersMeeting
  | .boardApproved | .boardRejected => some .board
  | .quorumNotMet => none

/-- 《公司法》第139条计票与移交判定（以会议依法召集通知且关联关系已核实为前提）。 -/
def art139BoardVote (t : ListedRecusalTally) : Option Art139Outcome :=
  if !t.valid then none
  else if t.unrelatedPresent < 3 then some .referToShareholders
  else if 2 * t.unrelatedPresent ≤ t.unrelatedTotal then some .quorumNotMet
  else if t.unrelatedTotal < 2 * t.unrelatedYes then some .boardApproved
  else some .boardRejected

/-- 第139条返回 `none` 的充要条件。 -/
theorem art139_none_iff (t : ListedRecusalTally) :
    art139BoardVote t = none ↔
      t.total < 3 ∨ t.total < t.related ∨
        t.unrelatedPresent < t.unrelatedYes ∨ t.total - t.related < t.unrelatedPresent := by
  unfold art139BoardVote ListedRecusalTally.valid
  by_cases hv : 3 ≤ t.total ∧ t.related ≤ t.total ∧
      t.unrelatedYes ≤ t.unrelatedPresent ∧ t.unrelatedPresent ≤ t.total - t.related
  · by_cases hlt : t.unrelatedPresent < 3 <;>
    by_cases hq : 2 * t.unrelatedPresent ≤ t.unrelatedTotal <;>
    by_cases hy : t.unrelatedTotal < 2 * t.unrelatedYes <;>
    simp [hv, hlt, hq, hy] <;> omega
  · simp [hv]
    omega

/-- 触发移交上市公司股东会审议（`referToShareholders`）的充要条件。 -/
theorem art139_refer_iff (t : ListedRecusalTally) :
    art139BoardVote t = some .referToShareholders ↔
      t.valid = true ∧ t.unrelatedPresent < 3 := by
  unfold art139BoardVote
  by_cases hv : t.valid = true
  · by_cases hlt : t.unrelatedPresent < 3
    · simp [hv, hlt]
    · by_cases hq : 2 * t.unrelatedPresent ≤ t.unrelatedTotal <;>
      by_cases hy : t.unrelatedTotal < 2 * t.unrelatedYes <;>
      simp [hv, hlt, hq, hy]
  · simp [hv]

/-- 出席满 3 人但未达无关联董事过半数（`quorumNotMet`）的充要条件（仅在无关联董事不少于 6 人时可发生）。 -/
theorem art139_quorum_not_met_iff (t : ListedRecusalTally) :
    art139BoardVote t = some .quorumNotMet ↔
      t.valid = true ∧ 3 ≤ t.unrelatedPresent ∧ 2 * t.unrelatedPresent ≤ t.unrelatedTotal := by
  unfold art139BoardVote
  by_cases hv : t.valid = true
  · by_cases hlt : t.unrelatedPresent < 3
    · simp [hv, hlt]
      omega
    · by_cases hq : 2 * t.unrelatedPresent ≤ t.unrelatedTotal
      · simp [hv, hlt, hq]
        omega
      · by_cases hy : t.unrelatedTotal < 2 * t.unrelatedYes <;>
        simp [hv, hlt, hq, hy]
  · simp [hv]

/-- 董事会层面直接通过（`boardApproved`）的充要条件。 -/
theorem art139_approved_iff (t : ListedRecusalTally) :
    art139BoardVote t = some .boardApproved ↔
      t.valid = true ∧ 3 ≤ t.unrelatedPresent ∧ t.unrelatedTotal < 2 * t.unrelatedYes := by
  unfold art139BoardVote
  by_cases hv : t.valid = true
  · have hv' : 3 ≤ t.total ∧ t.related ≤ t.total ∧
        t.unrelatedYes ≤ t.unrelatedPresent ∧ t.unrelatedPresent ≤ t.unrelatedTotal := by
      simpa [ListedRecusalTally.valid, ListedRecusalTally.unrelatedTotal] using hv
    by_cases hlt : t.unrelatedPresent < 3
    · simp [hv, hlt]
      omega
    · by_cases hq : 2 * t.unrelatedPresent ≤ t.unrelatedTotal
      · simp [hv, hlt, hq]
        omega
      · by_cases hy : t.unrelatedTotal < 2 * t.unrelatedYes <;>
        simp [hv, hlt, hq, hy] <;> omega
  · simp [hv]

/-- 董事会有效审议但未通过（`boardRejected`）的充要条件。 -/
theorem art139_rejected_iff (t : ListedRecusalTally) :
    art139BoardVote t = some .boardRejected ↔
      t.valid = true ∧ 3 ≤ t.unrelatedPresent ∧
        t.unrelatedTotal < 2 * t.unrelatedPresent ∧ 2 * t.unrelatedYes ≤ t.unrelatedTotal := by
  unfold art139BoardVote
  by_cases hv : t.valid = true
  · by_cases hlt : t.unrelatedPresent < 3
    · simp [hv, hlt]
      omega
    · by_cases hq : 2 * t.unrelatedPresent ≤ t.unrelatedTotal
      · simp [hv, hlt, hq]
        omega
      · by_cases hy : t.unrelatedTotal < 2 * t.unrelatedYes <;>
        simp [hv, hlt, hq, hy] <;> omega
  · simp [hv]

/-- 结构性移交定理：只要回避后无关联关系董事总数不足 3 人（`total - related < 3`），
无论无关联董事如何全员出席或全票赞成，董事会均无权表决，必须提交股东会审议。 -/
theorem art139_unrelated_total_lt_three_always_refers (t : ListedRecusalTally)
    (hv : t.valid = true) (hlt : t.unrelatedTotal < 3) :
    art139BoardVote t = some .referToShareholders ∧
    (art139BoardVote t).bind Art139Outcome.decisionOrgan = some .shareholdersMeeting := by
  have hv' : 3 ≤ t.total ∧ t.related ≤ t.total ∧
      t.unrelatedYes ≤ t.unrelatedPresent ∧ t.unrelatedPresent ≤ t.unrelatedTotal := by
    simpa [ListedRecusalTally.valid, ListedRecusalTally.unrelatedTotal] using hv
  have hp : t.unrelatedPresent < 3 := by omega
  have hr : art139BoardVote t = some .referToShareholders :=
    (art139_refer_iff t).mpr ⟨hv, hp⟩
  simp [hr, Art139Outcome.decisionOrgan]

/-- 与第124条的一致性定理：当不存在关联董事（`related = 0`）且出席董事满 3 人时，
第139条规则与第124条普通董事会规则的通过、否决、未达举行门槛三种结论逐一等价。 -/
theorem art139_zero_related_agrees_with_ordinary (total present yes : Nat)
    (hp3 : 3 ≤ present) :
    (art139BoardVote ⟨total, 0, present, yes⟩ = some .boardApproved ↔
      ordinaryBoardVote ⟨total, present, yes⟩ = some .approved) ∧
    (art139BoardVote ⟨total, 0, present, yes⟩ = some .boardRejected ↔
      ordinaryBoardVote ⟨total, present, yes⟩ = some .rejected) ∧
    (art139BoardVote ⟨total, 0, present, yes⟩ = some .quorumNotMet ↔
      ordinaryBoardVote ⟨total, present, yes⟩ = some .quorumNotMet) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [art139_approved_iff, ordinary_approved_iff]
    simp [ListedRecusalTally.valid, ListedRecusalTally.unrelatedTotal, hp3]
    omega
  · rw [art139_rejected_iff, ordinary_rejected_iff]
    simp [ListedRecusalTally.valid, ListedRecusalTally.unrelatedTotal, hp3]
    omega
  · rw [art139_quorum_not_met_iff, ordinary_quorum_not_met_iff]
    simp [ListedRecusalTally.valid, ListedRecusalTally.unrelatedTotal, hp3]
    omega

/-- 对偶转换定理（一：关联回避使无关联董事从 3 人减至 2 人，决策机关由董事会切换为股东会）：
对任意规模 `total ≥ 3` 的上市公司董事会：
- 当 `total - 3` 名董事回避（余 **3 名**无关联董事）、3 人全席且 **2 人赞成**时，由**董事会**直接通过（尽管在 `total ≥ 4` 时 2 票并不超过全体董事半数）；
- 当再多 1 名董事回避（`total - 2` 名回避，无关联董事从 **3 人减至 2 人**），即便 2 人**全员出席且全票赞成**（出席率与赞成率均达无关联董事的 100%），仍须移交**股东会**审议。 -/
theorem art139_three_to_two_recusal_organ_shift (total : Nat) (ht : 3 ≤ total) :
    let threeUnrelated : ListedRecusalTally := ⟨total, total - 3, 3, 2⟩
    let twoUnrelated : ListedRecusalTally := ⟨total, total - 2, 2, 2⟩
    art139BoardVote threeUnrelated = some .boardApproved ∧
    (art139BoardVote threeUnrelated).bind Art139Outcome.decisionOrgan = some .board ∧
    art139BoardVote twoUnrelated = some .referToShareholders ∧
    (art139BoardVote twoUnrelated).bind Art139Outcome.decisionOrgan = some .shareholdersMeeting := by
  dsimp only
  have h1 : art139BoardVote ⟨total, total - 3, 3, 2⟩ = some .boardApproved := by
    rw [art139_approved_iff]
    simp [ListedRecusalTally.valid, ListedRecusalTally.unrelatedTotal]
    omega
  have h2 : art139BoardVote ⟨total, total - 2, 2, 2⟩ = some .referToShareholders := by
    rw [art139_refer_iff]
    simp [ListedRecusalTally.valid]
    omega
  simp [h1, h2, Art139Outcome.decisionOrgan]

/-- 对偶转换定理（二：同样 3 名无关联董事、同样 2 票赞成，出席人数从 3 人减至 2 人触发移交）：
5 人上市公司董事会中有 2 名关联董事回避、余 3 名无关联董事且已有 2 票赞成（赞成票 `2/3` 已过无关联董事半数）：
- 3 名无关联董事均出席（2 赞成、1 反对或弃权）→ 董事会有效通过；
- 第 3 名无关联董事缺席，出席无关联董事从 **3 人减至 2 人**（`2/3` 出席亦已过半，且 2 票全赞成）→ 因出席无关联董事不足 3 人，决策机关仍由董事会切换至股东会。 -/
theorem art139_three_unrelated_attendance_three_to_two_shift :
    let allThreeAttend : ListedRecusalTally := ⟨5, 2, 3, 2⟩
    let twoOfThreeAttend : ListedRecusalTally := ⟨5, 2, 2, 2⟩
    twoOfThreeAttend.unrelatedTotal < 2 * twoOfThreeAttend.unrelatedPresent ∧
    twoOfThreeAttend.unrelatedTotal < 2 * twoOfThreeAttend.unrelatedYes ∧
    art139BoardVote allThreeAttend = some .boardApproved ∧
    (art139BoardVote allThreeAttend).bind Art139Outcome.decisionOrgan = some .board ∧
    art139BoardVote twoOfThreeAttend = some .referToShareholders ∧
    (art139BoardVote twoOfThreeAttend).bind Art139Outcome.decisionOrgan = some .shareholdersMeeting := by
  decide

/-- 4 名无关联董事中恰有 3 人出席时的实质全票门槛：
出席 3 人（`3 > 4/2` 且 `≥ 3`）满足举行条件，但因通过分母是全体 4 名无关联董事而非出席 3 人，
2 票赞成被否决，须出席的 3 人全票赞成方可通过。 -/
theorem art139_four_unrelated_three_present_requires_unanimous :
    art139BoardVote ⟨5, 1, 3, 2⟩ = some .boardRejected ∧
    art139BoardVote ⟨5, 1, 3, 3⟩ = some .boardApproved := by
  decide

/-! ## 三、逐席位参会与关联代理禁令核验（第125条第1款、第139条第2句） -/

/-- 单个董事席位就该议案的参会与表决行为。 -/
inductive SeatAction where
  | recused                                   -- 关联董事依法回避，不行使表决权
  | absent                                    -- 缺席且未委托任何人就该议案表决
  | inPerson (votesYes : Bool)                -- 无关联董事本人出席并表决
  | byProxy (proxyIsRelated : Bool) (votesYes : Bool) -- 已核实委托其他实际参会董事及授权范围
  deriving DecidableEq, Repr

/-- 单个董事席位记录。 -/
structure DirectorSeat where
  related : Bool
  action : SeatAction
  deriving DecidableEq, Repr

/-- 第125条第1款与第139条第2句席位合规性：
关联董事本人、委托或作为代理人表决均受限制。缺席且未委托的关联席位无需计作违规。 -/
def DirectorSeat.compliant : DirectorSeat → Bool
  | ⟨true, .recused⟩ | ⟨true, .absent⟩ => true
  | ⟨true, _⟩ => false
  | ⟨false, .recused⟩ => false
  | ⟨false, .absent⟩ => true
  | ⟨false, .inPerson _⟩ => true
  | ⟨false, .byProxy proxyIsRelated _⟩ => !proxyIsRelated

/-- 合规无关联席位是否计入有效出席。 -/
def DirectorSeat.countsPresent : DirectorSeat → Bool
  | ⟨false, .inPerson _⟩ => true
  | ⟨false, .byProxy false _⟩ => true
  | _ => false

/-- 合规无关联席位是否计入有效赞成票。 -/
def DirectorSeat.countsYes : DirectorSeat → Bool
  | ⟨false, .inPerson true⟩ => true
  | ⟨false, .byProxy false true⟩ => true
  | _ => false

/-- 汇总全体董事席位记录；人数不足 3 人或任一席位违反回避/代理禁令时返回 `none`。 -/
def tallySeats (seats : List DirectorSeat) : Option ListedRecusalTally :=
  if seats.length < 3 || !seats.all DirectorSeat.compliant then none
  else
    some
      { total := seats.length
        related := seats.countP (fun s => s.related)
        unrelatedPresent := seats.countP DirectorSeat.countsPresent
        unrelatedYes := seats.countP DirectorSeat.countsYes }

/-- 从逐席位记录直接求取第139条结果。 -/
def evalListedBoardSeats (seats : List DirectorSeat) : Option Art139Outcome :=
  (tallySeats seats).bind art139BoardVote

/-- 关联董事试图本人或委托表决时，席位核验拒绝。 -/
theorem seat_related_nonrecusal_rejected (seats : List DirectorSeat) (a : SeatAction)
    (hmem : (⟨true, a⟩ : DirectorSeat) ∈ seats) (hne : a ≠ .recused)
    (habs : a ≠ .absent) :
    evalListedBoardSeats seats = none := by
  have hcomp : DirectorSeat.compliant ⟨true, a⟩ = false := by
    cases a <;> simp [DirectorSeat.compliant] at hne habs ⊢
  have hall : seats.all DirectorSeat.compliant = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    have hx := List.all_eq_true.mp htrue ⟨true, a⟩ hmem
    simp [hcomp] at hx
  simp [evalListedBoardSeats, tallySeats, hall]

/-- 第139条第2句代理禁令：任何无关联董事委托关联董事代理表决时，席位核验一律拒绝（`none`）。 -/
theorem seat_related_proxy_rejected (seats : List DirectorSeat) (votesYes : Bool)
    (hmem : (⟨false, .byProxy true votesYes⟩ : DirectorSeat) ∈ seats) :
    evalListedBoardSeats seats = none := by
  have hall : seats.all DirectorSeat.compliant = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    have hx := List.all_eq_true.mp htrue ⟨false, .byProxy true votesYes⟩ hmem
    simp [DirectorSeat.compliant] at hx
  simp [evalListedBoardSeats, tallySeats, hall]

/-- 任意席位列表中，计入有效赞成的席位数不超过计入有效出席的席位数，且有效出席与关联席位之和不超过总席位数。 -/
theorem seat_counts_consistent (seats : List DirectorSeat) :
    seats.countP DirectorSeat.countsYes ≤ seats.countP DirectorSeat.countsPresent ∧
    seats.countP DirectorSeat.countsPresent + seats.countP (fun s => s.related) ≤ seats.length := by
  induction seats with
  | nil => simp
  | cons s ss ih =>
    have hstep :
        (if DirectorSeat.countsYes s then 1 else 0) ≤ (if DirectorSeat.countsPresent s then 1 else 0) ∧
        (if DirectorSeat.countsPresent s then 1 else 0) + (if s.related then 1 else 0) ≤ 1 := by
      rcases s with ⟨rel, act⟩
      cases rel <;> cases act <;> decide +revert
    simp only [List.countP_cons, List.length_cons]
    omega

/-- 合规席位汇总出的计票结构恒满足 `ListedRecusalTally.valid`。 -/
theorem tallySeats_produces_valid_tally (seats : List DirectorSeat) (t : ListedRecusalTally)
    (h : tallySeats seats = some t) :
    t.valid = true := by
  unfold tallySeats at h
  by_cases hbad : (seats.length < 3 || !seats.all DirectorSeat.compliant) = true
  · simp [hbad] at h
  · simp [hbad] at h
    subst h
    have hlen : 3 ≤ seats.length := by
      cases hlt : decide (seats.length < 3)
      · simp only [decide_eq_false_iff_not] at hlt; omega
      · simp [hlt] at hbad
    have hrel_le : seats.countP (fun s => s.related) ≤ seats.length := List.countP_le_length
    have hcounts := seat_counts_consistent seats
    unfold ListedRecusalTally.valid
    simp only [decide_eq_true_eq]
    omega

/-- 席位级四态对偶算例（5 人上市公司董事会，固定前 2 名关联董事回避、2 名无关联董事本人出席并赞成，仅改变第 5 席状态）：
1. 第 5 席无关联董事本人出席（或委托无关联董事代理）并投反对票 → 3 人出席、2 票赞成 → **董事会通过**；
2. 第 5 席无关联董事缺席 → 出席无关联董事降至 2 人 → **移交股东会审议**；
3. 第 5 席也具有关联关系而回避 → 无关联董事总数降至 2 人（全席全票赞成）→ **移交股东会审议**；
4. 第 5 席无关联董事违规委托关联董事代理投票 → 违反第139条第2句代理禁令 → **拒绝计票（`none`）**。 -/
theorem seat_level_fifth_director_four_way_contrast :
    let base : List DirectorSeat :=
      [ ⟨true, .recused⟩
      , ⟨true, .recused⟩
      , ⟨false, .inPerson true⟩
      , ⟨false, .inPerson true⟩ ]
    evalListedBoardSeats (base ++ [⟨false, .inPerson false⟩]) = some .boardApproved ∧
    evalListedBoardSeats (base ++ [⟨false, .byProxy false false⟩]) = some .boardApproved ∧
    evalListedBoardSeats (base ++ [⟨false, .absent⟩]) = some .referToShareholders ∧
    evalListedBoardSeats (base ++ [⟨true, .recused⟩]) = some .referToShareholders ∧
    evalListedBoardSeats (base ++ [⟨false, .byProxy true true⟩]) = none := by
  decide

/-- A non-voting related seat has the same tally whether the director is absent or recused. -/
theorem related_absence_agrees_with_recusal (seats : List DirectorSeat) :
    evalListedBoardSeats (⟨true, .absent⟩ :: seats) =
      evalListedBoardSeats (⟨true, .recused⟩ :: seats) := by
  simp [evalListedBoardSeats, tallySeats, DirectorSeat.compliant,
    DirectorSeat.countsPresent, DirectorSeat.countsYes]

/-- Only the attendance of non-related directors changes these outcomes. -/
theorem related_absence_does_not_shift_decision_organ :
    evalListedBoardSeats [⟨true, .absent⟩, ⟨false, .inPerson true⟩,
      ⟨false, .inPerson true⟩, ⟨false, .inPerson false⟩] = some .boardApproved ∧
    evalListedBoardSeats [⟨true, .absent⟩, ⟨false, .inPerson true⟩,
      ⟨false, .inPerson true⟩, ⟨false, .absent⟩] = some .referToShareholders := by
  decide

end CnLaw.Semantics.CompanyLaw.BoardRecusal
