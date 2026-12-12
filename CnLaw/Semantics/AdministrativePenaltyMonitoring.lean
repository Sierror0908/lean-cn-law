import CnLaw.Kernel.Basic

/-!
《中华人民共和国行政处罚法》（2021 年修订，2021-07-15 施行）第四十一条。
对应 corpus/administrative_penalty_law/第041条.md。限行政机关以电子技术监控设备
收集、固定违法事实的情形。三个输出分别核验三款，不判定最终可采性或处罚效力。
-/

namespace CnLaw.Semantics.AdministrativePenaltyMonitoring

/-- 仅列实际为本次使用提供依据的规定。空表表示未提供依据。 -/
structure Device where
  bases : List NormLevel
  legalReview : Bool
  technicalReview : Bool
  meetsStandards : Bool
  reasonablePlacement : Bool
  visibleSigns : Bool
  locationPublished : Bool

def Device.compliant (d : Device) : Bool :=
  d.bases.any (fun b => b == .nationalLaw || b == .adminRegulation) &&
  d.legalReview && d.technicalReview && d.meetsStandards &&
  d.reasonablePlacement && d.visibleSigns && d.locationPublished

theorem device_iff (d : Device) :
    d.compliant = true ↔
      (.nationalLaw ∈ d.bases ∨ .adminRegulation ∈ d.bases) ∧
      d.legalReview ∧ d.technicalReview ∧ d.meetsStandards ∧
      d.reasonablePlacement ∧ d.visibleSigns ∧ d.locationPublished := by
  simp [Device.compliant, List.any_eq_true, and_assoc, and_or_left, exists_or]

/-- 同一当事人的程序保障。限制指对陈述权、申辩权中任一权利的限制。 -/
structure Safeguards where
  timelyNoticeOfFacts : Bool
  digitalMeasures : Bool
  otherMeasures : Bool
  facilitatesQuery : Bool
  facilitatesStatement : Bool
  facilitatesDefense : Bool
  directRestriction : Bool
  disguisedRestriction : Bool

def Safeguards.met (s : Safeguards) : Bool :=
  s.timelyNoticeOfFacts && (s.digitalMeasures || s.otherMeasures) &&
  s.facilitatesQuery && s.facilitatesStatement && s.facilitatesDefense &&
  !s.directRestriction && !s.disguisedRestriction

/-- 由外部认定四项质量事实。未审时即使四项均为真也不得使用。 -/
structure Record where
  id : Nat
  reviewed : Bool
  truthful : Bool
  clear : Bool
  complete : Bool
  accurate : Bool
  deriving DecidableEq, Repr

inductive Outcome where
  | unreviewed | deficient | passes
  deriving DecidableEq, Repr

def assess (r : Record) : Outcome :=
  if !r.reviewed then .unreviewed
  else if r.truthful && r.clear && r.complete && r.accurate then .passes
  else .deficient

structure Report where
  deviceOK : Bool
  passing : List Record
  safeguardsMet : Bool

/-- 同一设备、同一当事人。保留完整记录，不按编号合并或推定同批通过。 -/
def check (d : Device) (rs : List Record) (s : Safeguards) : Report :=
  ⟨d.compliant, rs.filter (fun r => assess r == .passes), s.met⟩

theorem safeguards_iff (d : Device) (rs : List Record) (s : Safeguards) :
    (check d rs s).safeguardsMet = true ↔
      s.timelyNoticeOfFacts ∧ (s.digitalMeasures ∨ s.otherMeasures) ∧
      s.facilitatesQuery ∧ s.facilitatesStatement ∧ s.facilitatesDefense ∧
      s.directRestriction = false ∧ s.disguisedRestriction = false := by
  simp [check, Safeguards.met, and_assoc]

theorem unreviewed_iff (r : Record) :
    assess r = .unreviewed ↔ r.reviewed = false := by
  unfold assess
  split <;> simp_all <;> split <;> simp

theorem deficient_iff (r : Record) :
    assess r = .deficient ↔ r.reviewed ∧
      (r.truthful = false ∨ r.clear = false ∨ r.complete = false ∨ r.accurate = false) := by
  unfold assess
  split <;> simp_all
  grind

theorem passing_iff (d : Device) (rs : List Record) (s : Safeguards) (r : Record) :
    r ∈ (check d rs s).passing ↔
      r ∈ rs ∧ r.reviewed ∧ r.truthful ∧ r.clear ∧ r.complete ∧ r.accurate := by
  simp [check, assess, and_assoc]
  grind

/-- 任意位置插入一条未审或经审不合格记录，原筛选结果（含顺序、重数）不变。 -/
theorem excluded_insert (d : Device) (s : Safeguards) (xs ys : List Record) (r : Record)
    (h : assess r = .unreviewed ∨ assess r = .deficient) :
    (check d (xs ++ r :: ys) s).passing = (check d (xs ++ ys) s).passing := by
  cases h with
  | inl hu => simp [check, List.filter_append, hu]
  | inr hd => simp [check, List.filter_append, hd]

/-- 设备合规，第二条未审，第三条经审模糊。即使仅首条通过，迟延告知仍不合规。 -/
theorem three_records :
    let d : Device := ⟨[.nationalLaw], true, true, true, true, true, true⟩
    let a : Record := ⟨1, true, true, true, true, true⟩
    let b := { a with id := 2, reviewed := false }
    let c := { a with id := 3, clear := false }
    let s : Safeguards := ⟨false, false, true, true, true, true, false, false⟩
    let result := check d [a, b, c] s
    result.deviceOK = true ∧ result.passing = [a] ∧
      assess b = .unreviewed ∧ assess c = .deficient ∧ result.safeguardsMet = false ∧
      (check d [a, b, c] { s with timelyNoticeOfFacts := true }).safeguardsMet = true := by
  decide

end CnLaw.Semantics.AdministrativePenaltyMonitoring
