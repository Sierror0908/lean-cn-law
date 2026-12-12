import CnLaw.Semantics.CivilCommercial.Property.OwnersVoting
import Std.Data.TreeMap
import Std.Data.TreeSet

/-!
# 业主共同决定前的名册与纸质表决票核对

适用于已核实完整的专有部分名册、单一议题与合法有效的明示回票。采用区分所有权司法解释
第8、9条允许的计算方式，将同一依法计数主体的面积合并、人数只记一人。上海示范文本
须经小区依法选用。模型对同一主体表态不一致、送达未明、规则或多数未明等情况留待核实。
第278条的双参与与同意门槛由 OwnersVoting 统一判断。输出仅为数量结果。
-/

namespace CnLaw.Semantics.OwnersBallots

open CnLaw.Semantics.OwnersVoting (Measure Ballot Matter numericalResult)

inductive AreaEvidence where
  | unknown
  | absent
  | value (area : Nat)
  deriving DecidableEq, Repr

private def positiveArea (n : Nat) : Option Nat := if 0 < n then some n else none

/-- “尚未登记／尚未实测”须有事实依据；高顺位资料待查或所选面积为零时不降级。 -/
def parcelArea (registered measured : AreaEvidence) (contract : Option Nat) : Option Nat :=
  match registered with
  | .unknown => none
  | .value n => positiveArea n
  | .absent => match measured with
    | .unknown => none
    | .value n => positiveArea n
    | .absent => contract.bind positiveArea

theorem area_source_priority (registered measured : Nat) (hp : 0 < registered) (hm : 0 < measured)
    (other : AreaEvidence) (contract : Option Nat) :
    parcelArea (.value registered) other contract = some registered ∧
    parcelArea .absent (.value measured) contract = some measured ∧
    parcelArea .unknown other contract = none ∧ parcelArea .absent .unknown contract = none := by
  simp [parcelArea, positiveArea, hp, hm]

/-- 面积待核的充要条件。已确知高顺位资料不存在时，才考察下一顺位。 -/
theorem missing_area_iff (r m : AreaEvidence) (c : Option Nat) :
    parcelArea r m c = none ↔
      match r with
      | .unknown => True
      | .value a => a = 0
      | .absent => match m with
        | .unknown => True
        | .value a => a = 0
        | .absent => c = none ∨ c = some 0 := by
  cases r <;> cases m <;> cases c <;> simp [parcelArea, positiveArea]

inductive Title where
  | delivered (owner : Nat)
  | developerUnsold (developer : Nat)
  | soldUndelivered (developer : Nat)
  | unknown
  deriving Repr

/-- 身份编号在同一名册中唯一，并跨房屋和身份角色一致。共有关系须先依法确认代表。 -/
def voterId : Title → Option Nat
  | .delivered n | .developerUnsold n | .soldUndelivered n => some n
  | .unknown => none

inductive Vote where
  | yes | no | abstain | silent
  deriving DecidableEq, Repr

structure Parcel where
  parcelId : Nat
  title : Title
  registered : AreaEvidence
  measured : AreaEvidence
  contract : Option Nat
  /-- 仅载入核实有效的回票，或已确认未回复的事实；争议票留作 none。 -/
  vote : Option Vote
  /-- 对沉默票须有有效送达证据；已经核实的明示回票直接计入。 -/
  delivered : Bool
  deriving Repr

structure OwnerVote where
  area : Nat
  vote : Vote
  deriving DecidableEq, Repr

/-- 每种意见在一个维度的权重；尚未归类的沉默票保持单独的分量。 -/
structure Votes where
  yes : Nat := 0
  no : Nat := 0
  abstain : Nat := 0
  silent : Nat := 0
  deriving DecidableEq, Repr

private def Votes.add (votes : Votes) (v : Vote) (weight : Nat) : Votes :=
  match v with
  | .yes => { votes with yes := votes.yes + weight }
  | .no => { votes with no := votes.no + weight }
  | .abstain => { votes with abstain := votes.abstain + weight }
  | .silent => { votes with silent := votes.silent + weight }

private structure Register where
  parcelIds : Std.TreeSet Nat := ∅
  voters : Std.TreeMap Nat OwnerVote := ∅
  paper : Votes := {}

/-- 同一主体的多份票在本模型支持的场景内表态一致，合并面积后人数仍计一人。 -/
def combineVote (previous : Option OwnerVote) (area : Nat) (v : Vote) : Option OwnerVote :=
  match previous with
  | none => some ⟨area, v⟩
  | some p => if p.vote = v then some ⟨p.area + area, v⟩ else none

theorem same_voter_preserves_area (a b : Nat) (v w : Vote) :
    combineVote (some ⟨a, v⟩) b v = some ⟨a+b, v⟩ ∧
    (v ≠ w → combineVote (some ⟨a, v⟩) b w = none) := by simp [combineVote]

private def record (r : Register) (p : Parcel) : Option Register := do
  guard (!r.parcelIds.contains p.parcelId)
  let owner ← voterId p.title
  let area ← parcelArea p.registered p.measured p.contract
  let v ← p.vote
  guard (v != .silent || p.delivered)
  let entry ← combineVote (r.voters.get? owner) area v
  return ⟨r.parcelIds.insert p.parcelId, r.voters.insert owner entry, r.paper.add v 1⟩

structure Counts where
  area : Votes := {}
  owners : Votes := {}
  /-- 每个专有部分一张票，独立保留票张数以核对“多数票”。 -/
  paper : Votes := {}
  deriving DecidableEq, Repr

/-- 要求名册完整。每套专有部分只接收一次，每位业主只贡献一个人数权重。 -/
def countRegister (parcels : List Parcel) : Option Counts := do
  guard (!parcels.isEmpty)
  let r ← parcels.foldlM record {}
  return r.voters.foldl (fun (c : Counts) _ p =>
    {c with area := c.area.add p.vote p.area, owners := c.owners.add p.vote 1}) {paper := r.paper}

/-- 缺身份、无有效面积、票据待核或沉默送达未确立，是任一位置都不能略过的证据缺口。 -/
abbrev MissingEvidence (p : Parcel) : Prop :=
  voterId p.title = none ∨ parcelArea p.registered p.measured p.contract = none ∨
    p.vote = none ∨ (p.vote = some .silent ∧ p.delivered = false)

private theorem record_rejects_missing (r : Register) (p : Parcel) (h : MissingEvidence p) :
    record r p = none := by
  unfold MissingEvidence at h
  cases hd : r.parcelIds.contains p.parcelId <;> cases ht : voterId p.title <;>
    cases ha : parcelArea p.registered p.measured p.contract <;> cases hv : p.vote <;>
    simp_all [record, guard]

private theorem fold_rejects_missing (p : Parcel) (h : MissingEvidence p)
    (before after : List Parcel) (r : Register) : (before ++ p :: after).foldlM record r = none := by
  induction before generalizing r with
  | nil => simp [List.foldlM_cons, record_rejects_missing r p h]
  | cons first rest ih =>
    cases hf : record r first <;> simp [List.foldlM_cons, hf, ih]

theorem missing_evidence_blocks_count (p : Parcel) (h : MissingEvidence p)
    (before after : List Parcel) : countRegister (before ++ p :: after) = none := by
  simp [countRegister, fold_rejects_missing p h, guard]

inductive ShanghaiRule where
  | exclude | abstain | followMajority | custom
  deriving DecidableEq, Repr

inductive LocalRule where
  | dongguan
  /-- some 表示小区已依法采用这一条款；不是市级示范文本自行生效。 -/
  | shanghai (adopted : Option ShanghaiRule)
  | unverified
  deriving DecidableEq, Repr

inductive SilentTreatment where
  | exclude | participate | approve
  deriving DecidableEq, Repr

def Votes.expressed (v : Votes) : Nat := v.yes + v.no + v.abstain

/-- 将已选的沉默票处理同时应用于人数与面积。反对和弃权均不增加同意分子。 -/
def Votes.measure (v : Votes) (t : SilentTreatment) : Measure :=
  let total := v.expressed + v.silent
  match t with
  | .exclude => ⟨total, v.expressed, v.yes⟩
  | .participate => ⟨total, total, v.yes⟩
  | .approve => ⟨total, total, v.yes + v.silent⟩

/-- 随多数仅处理明确的共同方向：同一意见在已表态业主人数、面积和原始纸票张数上均严格过半。
其他多数定义、并列及方向分歧留给实际议事规则与法学判断。 -/
private def majority (c : Counts) : Option SilentTreatment :=
  let wins (pick : Votes → Nat) := decide
    (c.owners.expressed < 2 * pick c.owners ∧ c.area.expressed < 2 * pick c.area ∧
      c.paper.expressed < 2 * pick c.paper)
  if wins Votes.yes then some .approve
  else if wins Votes.no || wins Votes.abstain then some .participate
  else none

private def treatment (rule : LocalRule) (c : Counts) : Option SilentTreatment :=
  match rule with
  | .unverified => none
  | .dongguan => some .exclude
  | .shanghai adopted =>
    if c.owners.silent = 0 then some .exclude else
    match adopted with
    | some .exclude => some .exclude
    | some .abstain => some .participate
    | some .followMajority => majority c
    | some .custom | none => none

private def summarize (c : Counts) (t : SilentTreatment) : Ballot :=
  ⟨c.area.measure t, c.owners.measure t⟩

/-- 未截止或证据不足时返回 none；完成归集后交给原有第278条门槛。 -/
def tally (closed : Bool) (rule : LocalRule) (parcels : List Parcel) : Option Ballot := do
  guard closed
  let c ← countRegister parcels
  return summarize c (← treatment rule c)

def decision (matter : Matter) (closed : Bool) (rule : LocalRule) (parcels : List Parcel) :
    Option Bool := (tally closed rule parcels).bind (numericalResult matter)

theorem before_deadline (m : Matter) (rule : LocalRule) (ps : List Parcel) :
    decision m false rule ps = none := by rfl

theorem abstention_and_silence (v : Votes) :
    (v.measure .exclude).participating = v.yes + v.no + v.abstain ∧
    (v.measure .participate).participating = (v.measure .exclude).participating + v.silent ∧
    (v.measure .participate).approving = (v.measure .exclude).approving ∧
    (v.measure .approve).approving = v.yes + v.silent := by simp [Votes.measure, Votes.expressed]

theorem missing_silence_rule (ps : List Parcel) (c : Counts) (hc : countRegister ps = some c)
    (hs : c.owners.silent ≠ 0) : tally true (.shanghai none) ps = none ∧
      tally true (.shanghai (some .custom)) ps = none := by
  simp [tally, hc, treatment, hs]

private def sampleParcel (id : Nat) (title : Title) (a : Nat) (v : Vote) : Parcel :=
  ⟨id, title, .value a, .unknown, none, some v, true⟩

private def buyerParcel (id owner area : Nat) (v : Vote) : Parcel :=
  sampleParcel id (.delivered owner) area v

/-- 同人三套、建设单位未售及已售未交付各一套，另一套已交付买受人。 -/
theorem title_grouping_example :
    countRegister [buyerParcel 1 10 20 .yes, buyerParcel 2 10 30 .yes, buyerParcel 3 10 40 .yes,
      sampleParcel 4 (.developerUnsold 40) 50 .no, sampleParcel 5 (.soldUndelivered 40) 60 .no,
      buyerParcel 6 50 70 .abstain] =
      some ⟨⟨90, 110, 70, 0⟩, ⟨1, 1, 1, 0⟩, ⟨3, 2, 1, 0⟩⟩ := by decide

theorem incomplete_register_examples :
    countRegister [] = none ∧
    countRegister [buyerParcel 1 8 20 .yes, buyerParcel 1 8 20 .yes] = none ∧
    countRegister [buyerParcel 1 8 20 .yes, buyerParcel 2 8 10 .no] = none ∧
    countRegister [{buyerParcel 1 8 20 .silent with delivered := false}] = none ∧
    countRegister [{buyerParcel 2 9 10 .yes with title := .unknown}] = none ∧
    parcelArea (.value 0) (.value 20) (some 30) = none ∧
    parcelArea .absent .absent (some 30) = some 30 := by decide

/-- 100位不同业主、等面积、一人一套，续聘物业。票序只用于还原议题举例。 -/
def renewalParcels : List Parcel := (List.range 100).map fun i =>
  buyerParcel i i 1 (if i < 35 then .yes else if i < 60 then .no else .silent)

def renewalResult (rule : LocalRule) : Option Bool :=
  decision .propertyServiceProvider true rule renewalParcels

/-- 逐套读入原始百户名册后，面积、人数、纸票张数的四种权重完全相同。 -/
theorem renewal_register_counts :
    countRegister renewalParcels = some ⟨⟨35, 25, 0, 40⟩, ⟨35, 25, 0, 40⟩, ⟨35, 25, 0, 40⟩⟩ := by decide

/-- 对已经核实的35/25/40统计量逐项核对分母、分子和法定数量结论。 -/
theorem three_renewal_tallies :
    let v : Votes := ⟨35, 25, 0, 40⟩
    v.measure .exclude = ⟨100, 60, 35⟩ ∧ v.measure .participate = ⟨100, 100, 35⟩ ∧
    v.measure .approve = ⟨100, 100, 75⟩ ∧
    numericalResult .propertyServiceProvider (summarize ⟨v, v, v⟩ .exclude) = some false ∧
    numericalResult .propertyServiceProvider (summarize ⟨v, v, v⟩ .participate) = some false ∧
    numericalResult .propertyServiceProvider (summarize ⟨v, v, v⟩ .approve) = some true := by decide

theorem unequal_areas_and_unresolved_majorities :
    let ps := [buyerParcel 1 1 1 .yes, buyerParcel 2 2 1 .yes, buyerParcel 3 3 10 .no,
               buyerParcel 4 4 1 .silent]
    decision .propertyServiceProvider true .dongguan ps = some false ∧
    decision .propertyServiceProvider true (.shanghai (some .followMajority)) ps = none ∧
    decision .propertyServiceProvider true (.shanghai (some .followMajority))
      [buyerParcel 1 1 2 .yes, buyerParcel 2 2 2 .no, buyerParcel 3 3 2 .silent] = none := by decide

/-- 两位业主赞成、一位业主的三张票均反对。人数和面积同向，纸票多数方向相反。 -/
theorem paper_majority_conflict :
    let ps := [buyerParcel 1 9 1 .no, buyerParcel 2 9 1 .no, buyerParcel 3 9 1 .no,
      buyerParcel 4 10 10 .yes, buyerParcel 5 11 10 .yes, buyerParcel 6 12 8 .silent]
    countRegister ps = some ⟨⟨20, 3, 0, 8⟩, ⟨2, 1, 0, 1⟩, ⟨2, 3, 0, 1⟩⟩ ∧
      decision .propertyServiceProvider true (.shanghai (some .followMajority)) ps = none := by decide

theorem renewal_decisions :
    renewalResult .dongguan = some false ∧ renewalResult (.shanghai (some .exclude)) = some false ∧
    renewalResult (.shanghai (some .abstain)) = some false ∧
    renewalResult (.shanghai (some .followMajority)) = some true := by
  simp only [renewalResult, decision, tally, renewal_register_counts, guard, pure, Option.bind]
  decide

end CnLaw.Semantics.OwnersBallots
