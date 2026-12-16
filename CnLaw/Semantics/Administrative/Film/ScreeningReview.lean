import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电影产业促进法》公映审查、专家人数与变更重报
本版自2017-03-01施行。https://www.chinafilm.gov.cn/xxgk/zcfg/flfg/201611/t20161107_1460.html

第17至19条。以同一法人或其他组织摄制完成的电影为对象，逐轮查明送审、
人数证据、意见作用和决定手续，另判对专家意见提出异议及持证后变更。
送审和受理分别取证；尚未核定的程序事实保留未定。
-/

namespace CnLaw.Semantics.Film.ScreeningReview
open CnLaw CnLaw.Organization

@[legal_source] def submission : LawSource.SourceText where
  provision := ⟨.registered "cn_04_062", "2017-03-01", 17, "1"⟩
  quotation := "法人、其他组织应当将其摄制完成的电影送国务院电影主管部门或者省、自治区、直辖市人民政府电影主管部门审查。"
@[legal_source] def decision : LawSource.SourceText where
  provision := ⟨.registered "cn_04_062", "2017-03-01", 17, "2"⟩
  quotation := "国务院电影主管部门或者省、自治区、直辖市人民政府电影主管部门应当自受理申请之日起三十日内作出审查决定。对符合本法规定的，准予公映，颁发电影公映许可证，并予以公布；对不符合本法规定的，不准予公映，书面通知申请人并说明理由。"

/-- 所查送审行为的去向，按国务院和省级电影主管部门分别核实。 -/
@[legal_model] def delivery : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := submission
     methods := [.literal]
     conclusion := "向国务院电影主管部门或省、自治区、直辖市人民政府电影主管部门任一路径实际送审即可满足本款去向要求。"
     scopeNote := "对象限法人、其他组织摄制完成的电影。具体管辖、材料齐备及实际受理另核。"
     externalFacts := ["是否已送达每一法定类别的主管部门。"] },
   fun central provincial => central.or provincial⟩

theorem destination_iff (c p : FactStatus) :
    delivery.expected c p = .established ↔ c = .established ∨ p = .established := by
  cases c <;> cases p <;> decide

/-- 已经受理且作出审查决定。输入为自受理起依法计入决定期间的日数，非摄制后
自然日。仅在已核定起算、日历、除外期间与终点后给出 some。 -/
@[legal_model] def timely : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := decision
     methods := [.literal]
     conclusion := "法定期间从受理申请起算，作出审查决定的三十日上限包含本数。"
     scopeNote := "只检查已作决定是否在限内，不把受理前时间或未核准的除外日数代入。"
     externalFacts := ["法定计入日数的核定，包括工作日口径、专家评审用时和其他期间规则能否适用。"] },
   fun elapsed => match elapsed with
    | none => .undetermined
    | some d => .ofBool (decide (d ≤ 30))⟩

theorem late_iff (d : Nat) :
    timely.expected (some d) = .negated ↔ 31 ≤ d := by
  by_cases h : d ≤ 30
  · simp [timely, h, FactStatus.ofBool]
    omega
  · simp [timely, h, FactStatus.ofBool]
    omega

theorem last_counted_day :
    timely.expected (some 30) = .established ∧ timely.expected (some 31) = .negated ∧
    timely.expected none = .undetermined := by decide

/-- 检查决定方向及该方向的必备手续。granted 为否指已明确决定不准公映。 -/
@[legal_model] structure Disposition where
  granted : FactStatus
  permitIssued : FactStatus
  publicized : FactStatus
  writtenNotice : FactStatus
  reasonsGiven : FactStatus

@[legal_model] def dispositionCheck : LegalModel (FactStatus → Disposition → FactStatus) :=
  ⟨{ source := decision
     methods := [.literal]
     conclusion := "符合本法要求时，准予公映、发证和公布须同时具备；不符合时须不准公映、书面通知申请人并说明理由。"
     scopeNote := "核对已有决定的必要步骤，不判断内容合规本身。合规性未明时分别保留两条路径。"
     externalFacts := ["电影是否符合本法规定、审查决定方向、许可证颁发、公布、书面通知和理由说明。"] },
   fun conforms d =>
     (conforms.and (d.granted.and (d.permitIssued.and d.publicized))).or
       (conforms.not.and (d.granted.not.and (d.writtenNotice.and d.reasonsGiven)))⟩

theorem grant_steps (d : Disposition) :
    dispositionCheck.expected .established d = .established ↔
      d.granted = .established ∧ d.permitIssued = .established ∧
      d.publicized = .established := by
  change ((_ : FactStatus).or .negated) = .established ↔ _
  have hn (x : FactStatus) : x.or .negated = x := by cases x <;> rfl
  rw [hn]
  simp [FactStatus.and_eq_established_iff]

theorem refusal_steps (d : Disposition) :
    dispositionCheck.expected .negated d = .established ↔
      d.granted = .negated ∧ d.writtenNotice = .established ∧
      d.reasonsGiven = .established := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  have ho (x : FactStatus) : FactStatus.negated.or x = x := by cases x <;> rfl
  change FactStatus.negated.or (FactStatus.established.and
    (d.granted.not.and (d.writtenNotice.and d.reasonsGiven))) = .established ↔ _
  rw [ho]
  simp [FactStatus.and_eq_established_iff, hn]

theorem no_reasons (notice : FactStatus) :
    dispositionCheck.expected .negated
      ⟨.negated, .negated, .negated, notice, .negated⟩ = .negated := by
  cases notice <;> rfl

@[legal_source] def expert : LawSource.SourceText where
  provision := ⟨.registered "cn_04_062", "2017-03-01", 18, "1"⟩
  quotation := "进行电影审查应当组织不少于五名专家进行评审，由专家提出评审意见。法人、其他组织对专家评审意见有异议的，国务院电影主管部门或者省、自治区、直辖市人民政府电影主管部门可以另行组织专家再次评审。专家的评审意见应当作为作出审查决定的重要依据。"
@[legal_source] def sourcePool : LawSource.SourceText where
  provision := ⟨.registered "cn_04_062", "2017-03-01", 18, "2"⟩
  quotation := "前款规定的评审专家包括专家库中的专家和根据电影题材特别聘请的专家。专家遴选和评审的具体办法由国务院电影主管部门制定。"

/-- 同一轮实际参评的完整去重名册。confirmed 为资格已证实人数，pending 为可能具备
资格但未能核定的人数。明确不合格者不计。名册不全由调用者传 none。 -/
@[legal_model] structure Panel where
  confirmed : Nat
  pending : Nat

@[legal_model] def quorum : LegalModel (Option Panel → FactStatus) :=
  ⟨{ source := expert
     methods := [.literal, .systematic]
     supporting := [⟨sourcePool, .relatedProvision, "区分专家库专家和按电影题材特别聘请的专家，按人计数。"⟩]
     conclusion := "已确认至少五人即满足人数下限；即使全部待核者具备资格仍不足五人时明确不满足。"
     scopeNote := "只核一轮人数，不另设两种来源的配额，不判断具体遴选程序。"
     externalFacts := ["实际评审、每位专家资格及去重名册完整性，双重身份只计一名。"] },
   fun people => match people with
     | none => .undetermined
     | some p =>
       if 5 ≤ p.confirmed then .established
       else if p.confirmed + p.pending < 5 then .negated
       else .undetermined⟩

theorem not_enough (p : Panel) :
    quorum.expected (some p) = .negated ↔ p.confirmed + p.pending ≤ 4 := by
  simp only [quorum]
  split <;> simp <;> omega

theorem pivotal (p : Panel) :
    quorum.expected (some p) = .undetermined ↔
      p.confirmed < 5 ∧ 5 ≤ p.confirmed + p.pending := by
  simp only [quorum]
  split <;> simp <;> omega

theorem qualify_one (c n : Nat) (h : 4 ≤ c) :
    quorum.expected (some ⟨c + 1, n⟩) = .established ∧
      (quorum.expected (some ⟨c, n + 1⟩) = .undetermined ↔ c = 4) := by
  constructor
  · simp [quorum, show 5 ≤ c + 1 by omega]
  · rw [pivotal]
    dsimp
    omega

/-- 有了足够人数仍须有评审意见，且实际作为决定的重要依据。 -/
@[legal_model] def assessed :
    LegalModel (Option Panel → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := expert
     methods := [.literal]
     conclusion := "专家人数、提出意见、作为决定重要依据三项分别核验，人数充足不推定意见已被考虑。"
     scopeNote := "不要求一致表决，也不以专家意见直接替代公映决定。"
     externalFacts := ["本轮专家人数证据、是否实际提出意见及决定对意见的依据关系。"] },
   fun roster issued relied => (quorum.expected roster).and (issued.and relied)⟩

theorem review_iff (p : Panel) (i r : FactStatus) :
    assessed.expected (some p) i r = .established ↔
      5 ≤ p.confirmed ∧ i = .established ∧ r = .established := by
  simp only [assessed, FactStatus.and_eq_established_iff, quorum]
  by_cases h : 5 ≤ p.confirmed
  · simp [h]
  · by_cases h' : p.confirmed + p.pending < 5 <;> simp [h, h']

theorem review_controls :
    assessed.expected (some ⟨4,0⟩) .established .established = .negated ∧
    assessed.expected (some ⟨4,1⟩) .established .established = .undetermined ∧
    assessed.expected (some ⟨5,0⟩) .established .established = .established ∧
    assessed.expected (some ⟨5,0⟩) .established .negated = .negated ∧
    assessed.expected none .established .established = .undetermined := by decide

/-- 针对专家意见的异议。competent 限条内所列并具备本案权限的电影主管部门。 -/
@[legal_model] def reassessment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := expert
     methods := [.literal]
     conclusion := "法人、其他组织对专家评审意见有异议时，有权主管部门可以另行组织专家再次评审。"
     scopeNote := "仅核此项裁量入口，不推定必然再次评审，不处理针对最终决定的救济。"
     externalFacts := ["具体电影主管部门权限、异议人的法定身份及异议是否针对评审意见。"] },
   fun competent qualifiedObjection => competent.and qualifiedObjection⟩

theorem reassessment_iff (c o : FactStatus) :
    reassessment.expected c o = .established ↔
      c = .established ∧ o = .established := FactStatus.and_eq_established_iff _ _

@[legal_source] def revision : LawSource.SourceText where
  provision := ⟨.registered "cn_04_062", "2017-03-01", 19, "1"⟩
  quotation := "取得电影公映许可证的电影需要变更内容的，应当依照本法规定重新报送审查。"

@[legal_model] def resubmit : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := revision
     methods := [.literal]
     conclusion := "取得电影公映许可证后需要变更内容即应重新报送审查，未要求存在评审异议。"
     scopeNote := "限本条重报义务，不判断何种修改属于内容变更或原许可证效力。"
     externalFacts := ["同一电影是否取得公映许可证及是否需要变更内容。"] },
   fun licensed changeNeeded => licensed.and changeNeeded⟩

theorem resubmit_iff (l c : FactStatus) :
    resubmit.expected l c = .established ↔
      l = .established ∧ c = .established := FactStatus.and_eq_established_iff _ _

theorem separate_routes (o c : FactStatus) :
    reassessment.expected .established o = o ∧
    resubmit.expected .established c = c := by
  cases o <;> cases c <;> decide

theorem objection_without_permit (c : FactStatus) :
    reassessment.expected .established .established = .established ∧
    resubmit.expected .negated c = .negated := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Film.ScreeningReview
