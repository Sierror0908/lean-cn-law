import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 中华人民共和国海域使用管理法 · 项目用海申请、报批与发证
2001-10-27 通过，2002-01-01 施行。全国人大常委会公报
https://wb.flk.npc.gov.cn/flfg/PDF/1460f204a43b464398da60eb2d5fa838.pdf

第16、17条核材料和审核手续，第18条分流报批权限，第19、21条核发证职责。
另对照2024-12-30海上风电用海通知第（九）项的面积端点。
各阶段分别取证。面积按非负有理数公顷比较，未知事实不作否定处理。
仅分析本法申请路径，不推定实际批准、登记效力或机构改革后的具体承办机关。
-/

namespace CnLaw.Semantics.MarineProject.Approval
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans

/-- 申请书、论证、资信和其他法定书面材料。末项按适用的法律、法规逐案核定。 -/
@[legal_model, legal_non_action] inductive Document where
  | application | assessment | credit | additional
  deriving DecidableEq

@[legal_model] def documents : LegalModel (List Document) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2001-10-27", 16, "2"⟩,
        "申请使用海域的，申请人应当提交下列书面材料："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_07_013", "2001-10-27", 16, "2.1"⟩, "（一）海域使用申请书；"⟩, .relatedProvision, "申请书。"⟩,
       ⟨⟨⟨.registered "cn_07_013", "2001-10-27", 16, "2.2"⟩, "（二）海域使用论证材料；"⟩, .relatedProvision, "用海论证。"⟩,
       ⟨⟨⟨.registered "cn_07_013", "2001-10-27", 16, "2.3"⟩, "（三）相关的资信证明材料；"⟩, .relatedProvision, "资信证明。"⟩,
       ⟨⟨⟨.registered "cn_07_013", "2001-10-27", 16, "2.4"⟩, "（四）法律、法规规定的其他书面材料。"⟩, .relatedProvision, "其他要求须有依据。"⟩]
     conclusion := "各类材料累积要求，其他材料限法律、法规规定。"
     scopeNote := "只核申请材料，不判断受理或批准。" },
    [.application, .assessment, .credit, .additional]⟩

@[legal_model] def documentTerms : LegalModel.EnumerationMapping documents :=
  { entries := [("海域使用申请书", [.application]), ("海域使用论证材料", [.assessment]),
      ("相关的资信证明材料", [.credit]), ("法律、法规规定的其他书面材料", [.additional])] }

@[legal_model] def completeFile : LegalModel ((Document → FactStatus) → FactStatus) :=
  ⟨{ documents.reading with
     conclusion := "书面提交要求须全部满足。已查明无额外要求时末项满足，未查明时待定。"
     externalFacts := ["各项书面材料是否按要求提交，含其他法定要求的适用范围。"] },
   fun met => FactStatus.all (documents.expected.map met)⟩

theorem file_iff (met : Document → FactStatus) :
    completeFile.expected met = .established ↔ ∀ d, met d = .established := by
  simp only [completeFile, documents, FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · intro h d
    apply h
    exact ⟨d, by cases d <;> simp, rfl⟩
  · rintro h _ ⟨d, _, rfl⟩
    exact h d

example : completeFile.expected (fun | .additional => .undetermined | _ => .established)
    = .undetermined := by decide

/-- 核对本次审核和报送，不要求被征求意见的部门同意。 -/
@[legal_model] def review : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := documents.reading.source.atPosition 17 "1"
       "县级以上人民政府海洋行政主管部门依据海洋功能区划，对海域使用申请进行审核，并依照本法和省、自治区、直辖市人民政府的规定，报有批准权的人民政府批准。"
     methods := [.literal, .systematic]
     supporting := [⟨documents.reading.source.atPosition 17 "2"
       "海洋行政主管部门审核海域使用申请，应当征求同级有关部门的意见。", .relatedProvision, "审核时的征求意见义务。"⟩]
     conclusion := "依区划审核、审核时征求同级有关部门意见、按规定报有权政府批准均须落实。"
     scopeNote := "限县级以上人民政府海洋行政主管部门。报送到位不代表获批。"
     externalFacts := ["依区划审核、征求意见、按规定向有权政府报批的事实。"] },
   fun zoning consulted referred => zoning.and (consulted.and referred)⟩

theorem review_iff (z c r : FactStatus) :
    review.expected z c r = .established ↔
      z = .established ∧ c = .established ∧ r = .established := by
  simp [review, FactStatus.and_eq_established_iff]

/-- 填海、围海和不改变海域自然属性的用海。各类分别查证，可同时命中。 -/
@[legal_model, legal_non_action] inductive AreaKind where
  | fill | enclosure | unchanged
  deriving DecidableEq

@[legal_model] def thresholds : LegalModel (List (AreaKind × Nat)) :=
  ⟨{ source := documents.reading.source.atPosition 18 "1" "下列项目用海，应当报国务院审批："
     methods := [.literal]
     supporting := [
       ⟨documents.reading.source.atPosition 18 "1.1" "（一）填海五十公顷以上的项目用海；", .relatedProvision, "填海下限。"⟩,
       ⟨documents.reading.source.atPosition 18 "1.2" "（二）围海一百公顷以上的项目用海；", .relatedProvision, "围海下限。"⟩,
       ⟨documents.reading.source.atPosition 18 "1.3" "（三）不改变海域自然属性的用海七百公顷以上的项目用海；", .relatedProvision, "自然属性不变的下限。"⟩]
     conclusion := "前三项各自以公顷为单位，以上包括本数。"
     scopeNote := "面积仅与相应类别配对，后两项另判。" },
   [(.fill, 50), (.enclosure, 100), (.unchanged, 700)]⟩

@[legal_model] def thresholdTerms : LegalModel.EnumerationMapping thresholds :=
  { entries := [("填海五十公顷以上", [(.fill, 50)]), ("围海一百公顷以上", [(.enclosure, 100)]),
      ("不改变海域自然属性的用海七百公顷以上", [(.unchanged, 700)])] }

/-- 分子和正分母表示公顷数。无面积证据时仍可排除已知不属该类的项目。 -/
@[legal_model] def areaGround :
    LegalModel (AreaKind → FactStatus → Option (Nat × {d : Nat // 0 < d}) → FactStatus) :=
  ⟨{ thresholds.reading with
     conclusion := "类别成立且相应面积达到该项下限才命中。"
     assumptions := ["用交叉相乘比较，不取整。"]
     externalFacts := ["各类用海性质及各自依法核定的面积，不自行合并或拆分项目。"] },
   fun k applies area => applies.and (match area with
     | none => .undetermined
     | some (n, d) => .ofBool (thresholds.expected.any fun p =>
         decide (k = p.1 ∧ p.2 * d.val ≤ n)))⟩

theorem area_iff (k : AreaKind) (a : FactStatus) (n d : Nat) (hd : 0 < d) :
    areaGround.expected k a (some (n, ⟨d, hd⟩)) = .established ↔
      a = .established ∧
      (match k with | .fill => 50 | .enclosure => 100 | .unchanged => 700) * d ≤ n := by
  cases k <;> simp [areaGround, thresholds, FactStatus.and_eq_established_iff, FactStatus.ofBool]
    <;> split <;> simp_all

theorem missing_area (k : AreaKind) (a : FactStatus) :
    areaGround.expected k a none =
      if a = .negated then .negated else .undetermined := by
  cases a <;> rfl

theorem endpoints (k : AreaKind) (d : Nat) (hd : 0 < d) :
    let n := (match k with | .fill => 50 | .enclosure => 100 | .unchanged => 700) * d
    let test := fun x => areaGround.expected k .established (some (x, ⟨d, hd⟩))
    test 0 = .negated ∧ test (n - 1) = .negated ∧
      test n = .established ∧ test (n + 1) = .established := by
  cases k <;> simp (disch := omega) [areaGround, thresholds, FactStatus.ofBool, FactStatus.established_and,
    Nat.ne_of_gt (show 0 < 50 * d by omega),
    Nat.ne_of_gt (show 0 < 100 * d by omega),
    Nat.ne_of_gt (show 0 < 700 * d by omega),
    show ∀ n : Nat, 0 < n → ¬ n ≤ n - 1 from by omega]

/-- 无面积门槛的独立事由，后一项要求有国务院规定。 -/
@[legal_model, legal_non_action] inductive Special where
  | nationalMajor | designated
  deriving DecidableEq

@[legal_model] def specialGrounds : LegalModel (List Special) :=
  ⟨{ source := thresholds.reading.source
     methods := [.literal]
     supporting := [
       ⟨documents.reading.source.atPosition 18 "1.4" "（四）国家重大建设项目用海；", .relatedProvision, "国家重大建设项目。"⟩,
       ⟨documents.reading.source.atPosition 18 "1.5" "（五）国务院规定的其他项目用海。", .relatedProvision, "须查具体规定。"⟩]
     conclusion := "后两项各自足以触发报批，不附加面积要件。"
     scopeNote := "不推定普通重点项目属于国家重大建设项目。" },
   [.nationalMajor, .designated]⟩

@[legal_model] def specialTerms : LegalModel.EnumerationMapping specialGrounds :=
  { entries := [("国家重大建设项目用海", [.nationalMajor]), ("国务院规定的其他项目用海", [.designated])] }

@[legal_model] structure Project where
  applies : AreaKind → FactStatus
  hectares : AreaKind → Option (Nat × {d : Nat // 0 < d})
  special : Special → FactStatus

/-- 第一分量为应报国务院审批，第二分量为进入授权规定权限的范围。 -/
@[legal_model] def route : LegalModel (Project → FactStatus × FactStatus) :=
  ⟨{ source := thresholds.reading.source
     methods := [.literal, .systematic]
     supporting := thresholds.reading.supporting ++ specialGrounds.reading.supporting ++
       [⟨documents.reading.source.atPosition 18 "2"
          "前款规定以外的项目用海的审批权限，由国务院授权省、自治区、直辖市人民政府规定。",
          .relatedProvision, "仅在第一款全部排除后确定属于第二款。"⟩]
     conclusion := "任一项成立即应报国务院。其余项目由国务院授权省级政府规定审批权限。"
     scopeNote := "第二款不直接指定批准机关。具体授权、委托及受理机关另查。"
     externalFacts := ["各类性质、对应面积、国家重大建设项目资格及国务院其他规定的适用性。"] },
   fun p =>
     let hit := fun k => areaGround.expected k (p.applies k) (p.hectares k)
     let central := (hit .fill).or ((hit .enclosure).or ((hit .unchanged).or
       (specialGrounds.expected.foldr (fun s acc => (p.special s).or acc) .negated)))
     (central, central.not)⟩

theorem central_iff (p : Project) :
    (route.expected p).1 = .established ↔
      (∃ k, areaGround.expected k (p.applies k) (p.hectares k) = .established) ∨
      ∃ s, p.special s = .established := by
  have hit (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp only [route, specialGrounds, List.foldr, hit]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact .inl ⟨.fill, h⟩
    · exact .inl ⟨.enclosure, h⟩
    · exact .inl ⟨.unchanged, h⟩
    · exact .inr ⟨.nationalMajor, h⟩
    · exact .inr ⟨.designated, h⟩
    · contradiction
  · rintro (⟨k, h⟩ | ⟨s, h⟩)
    · cases k <;> simp [h]
    · cases s <;> simp [h]

theorem residual_iff (p : Project) :
    (route.expected p).2 = .established ↔
      (∀ k, areaGround.expected k (p.applies k) (p.hectares k) = .negated) ∧
      ∀ s, p.special s = .negated := by
  have excluded (x : FactStatus) : x.not = .established ↔ x = .negated := by
    cases x <;> decide
  simp only [route, specialGrounds, List.foldr, excluded, FactStatus.or_eq_negated_iff]
  constructor
  · rintro ⟨a,b,c,d,e,_⟩
    exact ⟨by intro k; cases k <;> assumption, by intro s; cases s <;> assumption⟩
  · exact fun ⟨h,g⟩ => ⟨h _, h _, h _, g _, g _, trivial⟩

/-- 其他四项均排除时，仅改变国家重大建设项目资格便改变报批路径。 -/
theorem major_switch (n d : Nat) (hd : 0 < d) (small : n < 50 * d) :
    let check := fun m => route.expected
      ⟨(fun | .fill => .established | _ => .negated), fun _ => some (n, ⟨d, hd⟩),
       (fun | .nationalMajor => m | _ => .negated)⟩
    check .negated = (.negated, .established) ∧
    check .undetermined = (.undetermined, .undetermined) ∧
    check .established = (.established, .negated) := by
  simp [route, specialGrounds, areaGround, thresholds, Nat.not_le.mpr small,
    FactStatus.ofBool, FactStatus.and, FactStatus.or, FactStatus.not]

/-- 即使其他事由全未查明，任一类达到下限仍须报国务院。 -/
theorem sufficient_area (p : Project) (k : AreaKind) (n d : Nat) (hd : 0 < d)
    (kind : p.applies k = .established) (measured : p.hectares k = some (n, ⟨d, hd⟩))
    (size : (match k with | .fill => 50 | .enclosure => 100 | .unchanged => 700) * d ≤ n) :
    (route.expected p).1 = .established := by
  apply (central_iff p).mpr
  refine .inl ⟨k, ?_⟩
  rw [measured, area_iff]
  exact ⟨kind, by cases k <;> exact size⟩

/-! ### 第18条与海上风电项目用海通知第（九）项的衔接
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=101534
下列两种读法仅用于核对文字边界，不以通知改变本法权限。
-/

/-- includeLimit 为真按含本数试读地方分句，为假按与上句互补试读。
两个结果依次为国务院分句、地方分句是否命中。 -/
@[legal_model] def windClauses :
    LegalModel (Bool → FactStatus → FactStatus → Option (Nat × {d : Nat // 0 < d}) →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "mnr-offshore-wind-2024" "自然资源部关于进一步加强海上风电项目用海管理的通知",
          "2024-12-30", .body, "9"⟩,
        "用海总面积700公顷以上、省级管理海域以外或跨省级管理海域的海上风电项目用海，须报国务院审批，严禁越权审批、分散审批及化整为零；用海总面积700公顷以下和省管海域以内且不涉及跨省级管理海域的海上风电项目，由省级及以下人民政府按规定审批。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨thresholds.reading.source.atPosition 18 "1.3"
        "（三）不改变海域自然属性的用海七百公顷以上的项目用海；", .relatedProvision, "仅在性质及面积口径相符时对照法定下限。"⟩]
     conclusion := "国务院分句三事由择一，地方分句三条件并用。以下分别按含本数和排除已由以上涵盖的本数试读。"
     scopeNote := "限内水和领海海上风电项目。比较通知第（九）项首句，不断言两级都有权限。"
     assumptions := ["两种读法并列，不自动择一。省管以内与以外互补，跨省另核。"]
     externalFacts := ["省管以内、跨省级管理海域、总面积（非负有理数公顷）。"] },
   fun includeLimit inside crosses total =>
     let bounds : FactStatus × FactStatus := match total with
       | none => (.undetermined, .undetermined)
       | some (n, d) =>
         (.ofBool (decide (700 * d.val ≤ n)),
          .ofBool (if includeLimit then decide (n ≤ 700 * d.val) else decide (n < 700 * d.val)))
     (bounds.1.or (inside.not.or crosses), bounds.2.and (inside.and crosses.not))⟩

/-- 对每一种面积精度，只有恰在端点才改变省管以内、不跨省项目的地方分句。 -/
theorem wind_difference_iff (n d : Nat) (hd : 0 < d) :
    let test := fun b => windClauses.expected b .established .negated (some (n, ⟨d, hd⟩))
    test true ≠ test false ↔ n = 700 * d := by
  rcases Nat.lt_trichotomy n (700 * d) with h | h | h
  · simp [windClauses, Nat.le_of_lt h, h, Nat.ne_of_lt h]
  · subst n
    simp [windClauses, FactStatus.ofBool, FactStatus.and, FactStatus.not]
  · simp [windClauses, Nat.not_le.mpr h, Nat.not_lt.mpr (Nat.le_of_lt h), Nat.ne_of_gt h]

/-- 同一面积也属第18条第一款第三项时，含本数试读会同时命中两个分句。 -/
theorem wind_overlap (d : Nat) (hd : 0 < d) :
    let total := some (700 * d, (⟨d, hd⟩ : {d : Nat // 0 < d}))
    areaGround.expected .unchanged .established total = .established ∧
    windClauses.expected true .established .negated total = (.established, .established) ∧
    windClauses.expected false .established .negated total = (.established, .negated) := by
  simp [areaGround, thresholds, windClauses, FactStatus.ofBool, FactStatus.and,
    FactStatus.or, FactStatus.not]

theorem wind_neighbors (b : Bool) (d : Nat) (hd : 0 < d) :
    let test := fun n => windClauses.expected b .established .negated (some (n, ⟨d, hd⟩))
    test (700 * d - 1) = (.negated, .established) ∧
    test (700 * d + 1) = (.established, .negated) := by
  have lo : 700 * d - 1 < 700 * d := by omega
  have hi : 700 * d < 700 * d + 1 := by omega
  cases b <;> simp [windClauses, lo, Nat.le_of_lt lo, Nat.not_le.mpr lo,
    Nat.not_le.mpr hi, Nat.not_lt.mpr (Nat.le_of_lt hi), FactStatus.ofBool,
    FactStatus.and, FactStatus.or, FactStatus.not]

theorem wind_unknown (b : Bool) (i c : FactStatus) :
    windClauses.expected b i c none =
      if i = .negated ∨ c = .established then (.established, .negated)
      else (.undetermined, .undetermined) := by
  cases i <;> cases c <;> simp [windClauses, FactStatus.and, FactStatus.or, FactStatus.not]

example : windClauses.expected false .undetermined .established none =
    (.established, .negated) := by decide

/-- 第19条的批准主体。地方一支指作出该批准的地方人民政府。 -/
@[legal_model, legal_non_action] inductive Approver where
  | council | local
  deriving DecidableEq

@[legal_model] def approvers : LegalModel (List Approver) :=
  ⟨{ source := documents.reading.source.atPosition 19 "1"
       "海域使用申请经依法批准后，国务院批准用海的，由国务院海洋行政主管部门登记造册，向海域使用申请人颁发海域使用权证书；地方人民政府批准用海的，由地方人民政府登记造册，向海域使用申请人颁发海域使用权证书。"
     methods := [.literal]
     conclusion := "按实际依法批准的主体区分国务院和地方人民政府。"
     scopeNote := "限申请路径的登记造册和发证分工，不据此判断领取和取得权利的时间。" },
   [.council, .local]⟩

@[legal_model] def approverTerms : LegalModel.EnumerationMapping approvers :=
  { entries := [("国务院", [.council]), ("地方人民政府", [.local])] }

@[legal_model, legal_organization_use] def approverRefs : OrganizationReferences approverTerms :=
  ⟨fun | .council => some (.organization stateCouncilOrgId)
       | .local => some (.organizationType localGovernmentType)⟩

/-- 对每一候选批准主体核其依法批准事实，再检查应负责机关的两项手续。 -/
@[legal_model] structure IssueRecord where
  approvedBy : Approver → FactStatus
  registeredByCouncilDepartment : FactStatus
  issuedByCouncilDepartment : FactStatus
  registeredByLocalGovernment : FactStatus
  issuedByLocalGovernment : FactStatus

@[legal_model] def completed : LegalModel (IssueRecord → Approver → FactStatus) :=
  ⟨{ approvers.reading with
     conclusion := "国务院依法批准后由国务院海洋行政主管部门登记并发证，地方依法批准后由该地方人民政府办理两项手续。"
     externalFacts := ["各主体的依法批准事实，主管部门或该地方政府登记造册及向申请人发证的事实。"] },
   fun r a => (r.approvedBy a).and (match a with
     | .council => r.registeredByCouncilDepartment.and r.issuedByCouncilDepartment
     | .local => r.registeredByLocalGovernment.and r.issuedByLocalGovernment)⟩

theorem council_steps (r : IssueRecord) :
    completed.expected r .council = .established ↔
      r.approvedBy .council = .established ∧ r.registeredByCouncilDepartment = .established ∧
      r.issuedByCouncilDepartment = .established := by
  simp [completed, FactStatus.and_eq_established_iff]

theorem local_steps (r : IssueRecord) :
    completed.expected r .local = .established ↔
      r.approvedBy .local = .established ∧ r.registeredByLocalGovernment = .established ∧
      r.issuedByLocalGovernment = .established := by
  simp [completed, FactStatus.and_eq_established_iff]

/-- 实际发证时分别核未公告及收费越界。每次只查一笔收费。 -/
@[legal_model] def issueBreaches :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := documents.reading.source.atPosition 21 "1" "颁发海域使用权证书，应当向社会公告。"
     methods := [.literal, .systematic]
     supporting := [⟨documents.reading.source.atPosition 21 "2"
       "颁发海域使用权证书，除依法收取海域使用金外，不得收取其他费用。", .relatedProvision, "核对收费例外。"⟩]
     conclusion := "发证须公告，发证收费仅依法收取海域使用金例外。公告和收费互不替代。"
     scopeNote := "只核发证环节，不判断海域使用金应缴金额或证书效力。"
     externalFacts := ["实际发证、向社会公告、收费及该笔是否属于依法收取的海域使用金。"] },
   fun issued announced charged lawfulFee =>
     (issued.and announced.not, issued.and (charged.and lawfulFee.not))⟩

theorem notice_missing (i a c f : FactStatus) :
    (issueBreaches.expected i a c f).1 = .established ↔
      i = .established ∧ a = .negated := by
  simp only [issueBreaches, FactStatus.and_eq_established_iff]
  cases a <;> simp [FactStatus.not]

theorem charge_outside_exception (i a c f : FactStatus) :
    (issueBreaches.expected i a c f).2 = .established ↔
      i = .established ∧ c = .established ∧ f = .negated := by
  simp only [issueBreaches, FactStatus.and_eq_established_iff]
  cases f <;> simp [FactStatus.not]

example : issueBreaches.expected .established .negated .established .undetermined =
    (.established, .undetermined) := by decide

-- 防止申请材料、审批权限和发证手续的引文因相邻条号错移而失去对应关系。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun s =>
        (s.provision.article, s.provision.paragraph)
    [documents.reading, review.reading, route.reading, approvers.reading,
      issueBreaches.reading, windClauses.reading].map positions =
      [[(16, "2"), (16, "2.1"), (16, "2.2"), (16, "2.3"), (16, "2.4")],
       [(17, "1"), (17, "2")],
       [(18, "1"), (18, "1.1"), (18, "1.2"), (18, "1.3"), (18, "1.4"), (18, "1.5"), (18, "2")],
       [(19, "1")], [(21, "1"), (21, "2")], [(.body, "9"), (18, "1.3")]] := by decide

example : approverRefs.referent .council = some (.organization stateCouncilOrgId) ∧
    approverRefs.referent .local = some (.organizationType localGovernmentType) := by decide

/-! ## NormVerify 逐条原文—规则机器对照投影（第16、17、18、19、21条） -/

/-- 第16条第1款：单位和个人申请使用海域许可。 -/
@[legal_model, legal_non_action] inductive Art16p1Perm where
  | applyToMarineDepartment
  deriving DecidableEq, Repr

@[legal_model] def art16p1Scope : LegalModel (List Art16p1Perm) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_013", "2001-10-27"⟩ (.ordinary 16) "1"
    "单位和个人可以向县级以上人民政府海洋行政主管部门申请使用海域。").literalModel
    "单位和个人可以向县级以上人民政府海洋行政主管部门申请使用海域。"
    "对应第16条第1款。"
    [.applyToMarineDepartment]

@[legal_model] def art16p1Mapping : LegalModel.EnumerationMapping art16p1Scope :=
  art16p1Scope.mapSingle "单位和个人可以向县级以上人民政府海洋行政主管部门申请使用海域"

@[norm_projection] def art16p1Projection : LegalModel.EnumerationProjection art16p1Scope :=
  art16p1Mapping.statement .permission "单位和个人"
    (decode := art16p1Mapping.decodeWrapped "单位和个人可以")

/-- 第16条第2款：申请使用海域提交四类书面材料义务。 -/
@[legal_model, legal_non_action] inductive Art16p2Duty where
  | submitWrittenMaterials
  deriving DecidableEq, Repr

@[legal_model] def art16p2Scope : LegalModel (List Art16p2Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_013", "2001-10-27"⟩ (.ordinary 16) "2"
    "申请使用海域的，申请人应当提交下列书面材料：\n（一）海域使用申请书；\n（二）海域使用论证材料；\n（三）相关的资信证明材料；\n（四）法律、法规规定的其他书面材料。").literalModel
    "申请使用海域的申请人应当提交申请书、论证材料、资信证明及其他法定书面材料。"
    "对应第16条第2款全文与全部四项列举。"
    [.submitWrittenMaterials]

@[legal_model] def art16p2Mapping : LegalModel.EnumerationMapping art16p2Scope :=
  art16p2Scope.mapSingle "申请使用海域的，申请人应当提交下列书面材料：\n（一）海域使用申请书；\n（二）海域使用论证材料；\n（三）相关的资信证明材料；\n（四）法律、法规规定的其他书面材料"

@[norm_projection] def art16p2Projection : LegalModel.EnumerationProjection art16p2Scope :=
  art16p2Mapping.statement .duty "申请人"
    (decode := art16p2Mapping.decodeExact
      "提交书面材料：海域使用申请书、海域使用论证材料、相关的资信证明材料、法律、法规规定的其他书面材料"
      "申请使用海域的，申请人应当提交下列书面材料：\n（一）海域使用申请书；\n（二）海域使用论证材料；\n（三）相关的资信证明材料；\n（四）法律、法规规定的其他书面材料")
    (prerequisites := ["申请使用海域"])
    (joinPrintedLines := true)

/-- 第17条第1款：海洋行政主管部门依区划审核并报批职权。 -/
@[legal_model, legal_non_action] inductive Art17p1Power where
  | reviewAndReportForApproval
  deriving DecidableEq, Repr

@[legal_model] def art17p1Scope : LegalModel (List Art17p1Power) :=
  ⟨review.reading, [.reviewAndReportForApproval]⟩

@[legal_model] def art17p1Mapping : LegalModel.EnumerationMapping art17p1Scope :=
  art17p1Scope.mapSingle "县级以上人民政府海洋行政主管部门依据海洋功能区划，对海域使用申请进行审核，并依照本法和省、自治区、直辖市人民政府的规定，报有批准权的人民政府批准"

@[norm_projection] def art17p1Projection : LegalModel.EnumerationProjection art17p1Scope :=
  art17p1Mapping.statement .authority "县级以上人民政府海洋行政主管部门"
    (decode := art17p1Mapping.decodeExact
      "依据海洋功能区划对海域使用申请进行审核，并依照本法和省、自治区、直辖市人民政府的规定，报有批准权的人民政府批准"
      "县级以上人民政府海洋行政主管部门依据海洋功能区划，对海域使用申请进行审核，并依照本法和省、自治区、直辖市人民政府的规定，报有批准权的人民政府批准")

/-- 第17条第2款：海洋行政主管部门审核时征求同级有关部门意见义务。 -/
@[legal_model, legal_non_action] inductive Art17p2Duty where
  | consultPeerDepartments
  deriving DecidableEq, Repr

@[legal_model] def art17p2Scope : LegalModel (List Art17p2Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_013", "2001-10-27"⟩ (.ordinary 17) "2"
    "海洋行政主管部门审核海域使用申请，应当征求同级有关部门的意见。").literalModel
    "海洋行政主管部门审核海域使用申请应当征求同级有关部门意见。"
    "对应第17条第2款。"
    [.consultPeerDepartments]

@[legal_model] def art17p2Mapping : LegalModel.EnumerationMapping art17p2Scope :=
  art17p2Scope.mapSingle "海洋行政主管部门审核海域使用申请，应当征求同级有关部门的意见"

@[norm_projection] def art17p2Projection : LegalModel.EnumerationProjection art17p2Scope :=
  art17p2Mapping.statement .duty "海洋行政主管部门"
    (decode := art17p2Mapping.decodeWrapped "海洋行政主管部门审核海域使用申请，应当")
    (prerequisites := ["审核海域使用申请"])

/-- 第18条第1款：五类项目用海报国务院审批程序。 -/
@[legal_model, legal_non_action] inductive Art18p1Proc where
  | reportToStateCouncilApproval
  deriving DecidableEq, Repr

@[legal_model] def art18p1Scope : LegalModel (List Art18p1Proc) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_013", "2001-10-27"⟩ (.ordinary 18) "1"
    "下列项目用海，应当报国务院审批：\n（一）填海五十公顷以上的项目用海；\n（二）围海一百公顷以上的项目用海；\n（三）不改变海域自然属性的用海七百公顷以上的项目用海；\n（四）国家重大建设项目用海；\n（五）国务院规定的其他项目用海。").literalModel
    "五类项目用海应当报国务院审批。"
    "对应第18条第1款全文与全部五项列举。"
    [.reportToStateCouncilApproval]

@[legal_model] def art18p1Mapping : LegalModel.EnumerationMapping art18p1Scope :=
  art18p1Scope.mapSingle "下列项目用海，应当报国务院审批：\n（一）填海五十公顷以上的项目用海；\n（二）围海一百公顷以上的项目用海；\n（三）不改变海域自然属性的用海七百公顷以上的项目用海；\n（四）国家重大建设项目用海；\n（五）国务院规定的其他项目用海"

@[norm_projection] def art18p1Projection : LegalModel.EnumerationProjection art18p1Scope :=
  art18p1Mapping.statement .procedure "国务院"
    (decode := art18p1Mapping.decodeExact
      "审批下列项目用海：填海五十公顷以上的项目用海；围海一百公顷以上的项目用海；不改变海域自然属性的用海七百公顷以上的项目用海；国家重大建设项目用海；国务院规定的其他项目用海"
      "下列项目用海，应当报国务院审批：\n（一）填海五十公顷以上的项目用海；\n（二）围海一百公顷以上的项目用海；\n（三）不改变海域自然属性的用海七百公顷以上的项目用海；\n（四）国家重大建设项目用海；\n（五）国务院规定的其他项目用海")
    (prerequisites := ["项目用海属于所列情形之一"])
    (quantityConstraint := some "填海五十公顷以上；围海一百公顷以上；不改变海域自然属性的用海七百公顷以上")
    (joinPrintedLines := true)

/-- 第18条第2款：国务院授权省级政府规定其余项目用海审批权限。 -/
@[legal_model, legal_non_action] inductive Art18p2Power where
  | authorizeProvincialApprovalRules
  deriving DecidableEq, Repr

@[legal_model] def art18p2Scope : LegalModel (List Art18p2Power) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_013", "2001-10-27"⟩ (.ordinary 18) "2"
    "前款规定以外的项目用海的审批权限，由国务院授权省、自治区、直辖市人民政府规定。").literalModel
    "前款规定以外项目用海的审批权限由国务院授权省级人民政府规定。"
    "对应第18条第2款。"
    [.authorizeProvincialApprovalRules]

@[legal_model] def art18p2Mapping : LegalModel.EnumerationMapping art18p2Scope :=
  art18p2Scope.mapSingle "前款规定以外的项目用海的审批权限，由国务院授权省、自治区、直辖市人民政府规定"

@[norm_projection] def art18p2Projection : LegalModel.EnumerationProjection art18p2Scope :=
  art18p2Mapping.statement .authority "国务院"
    (decode := art18p2Mapping.decodeExact
      "授权省、自治区、直辖市人民政府规定前款规定以外的项目用海的审批权限"
      "前款规定以外的项目用海的审批权限，由国务院授权省、自治区、直辖市人民政府规定")

/-- 第19条第1句：依法批准后登记造册并颁发海域使用权证书程序。 -/
@[legal_model, legal_non_action] inductive Art19Register where
  | registerAndIssueCertificate
  deriving DecidableEq, Repr

@[legal_model] def art19RegisterScope : LegalModel (List Art19Register) :=
  ⟨approvers.reading, [.registerAndIssueCertificate]⟩

@[legal_model] def art19RegisterMapping : LegalModel.EnumerationMapping art19RegisterScope :=
  art19RegisterScope.mapSingle "海域使用申请经依法批准后，国务院批准用海的，由国务院海洋行政主管部门登记造册，向海域使用申请人颁发海域使用权证书；地方人民政府批准用海的，由地方人民政府登记造册，向海域使用申请人颁发海域使用权证书"

@[norm_projection] def art19RegisterProjection : LegalModel.EnumerationProjection art19RegisterScope :=
  art19RegisterMapping.statement .procedure "国务院海洋行政主管部门或地方人民政府"
    (decode := art19RegisterMapping.decodeExact
      "登记造册，向海域使用申请人颁发海域使用权证书"
      "海域使用申请经依法批准后，国务院批准用海的，由国务院海洋行政主管部门登记造册，向海域使用申请人颁发海域使用权证书；地方人民政府批准用海的，由地方人民政府登记造册，向海域使用申请人颁发海域使用权证书")
    (prerequisites := ["海域使用申请经依法批准"])

/-- 第19条第2句：海域使用申请人自领取证书之日起取得海域使用权。 -/
@[legal_model, legal_non_action] inductive Art19Acquire where
  | acquireSeaUseRightUponReceipt
  deriving DecidableEq, Repr

@[legal_model] def art19AcquireScope : LegalModel (List Art19Acquire) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_013", "2001-10-27"⟩ (.ordinary 19) "1"
    "海域使用申请人自领取海域使用权证书之日起，取得海域使用权。").literalModel
    "海域使用申请人自领取海域使用权证书之日起取得海域使用权。"
    "对应第19条第2句。"
    [.acquireSeaUseRightUponReceipt]

@[legal_model] def art19AcquireMapping : LegalModel.EnumerationMapping art19AcquireScope :=
  art19AcquireScope.mapSingle "海域使用申请人自领取海域使用权证书之日起，取得海域使用权"

@[norm_projection] def art19AcquireProjection : LegalModel.EnumerationProjection art19AcquireScope :=
  art19AcquireMapping.statement .right "海域使用申请人"
    (decode := art19AcquireMapping.decodeWrapped "海域使用申请人自领取海域使用权证书之日起，")
    (prerequisites := ["自领取海域使用权证书之日起"])
    (proceduralTiming := some "自领取海域使用权证书之日起")

/-- 第21条第1款：颁发海域使用权证书应当向社会公告。 -/
@[legal_model, legal_non_action] inductive Art21p1Notice where
  | announceCertificateIssuance
  deriving DecidableEq, Repr

@[legal_model] def art21p1Scope : LegalModel (List Art21p1Notice) :=
  ⟨issueBreaches.reading, [.announceCertificateIssuance]⟩

@[legal_model] def art21p1Mapping : LegalModel.EnumerationMapping art21p1Scope :=
  art21p1Scope.mapSingle "颁发海域使用权证书，应当向社会公告"

@[norm_projection] def art21p1Projection : LegalModel.EnumerationProjection art21p1Scope :=
  art21p1Mapping.statement .duty "颁发海域使用权证书的机关"
    (decode := art21p1Mapping.decodeWrapped "颁发海域使用权证书，应当")
    (prerequisites := ["颁发海域使用权证书"])

/-- 第21条第2款：除依法收取海域使用金外不得收取其他费用。 -/
@[legal_model, legal_non_action] inductive Art21p2Ban where
  | forbidOtherCertificateFees
  deriving DecidableEq, Repr

@[legal_model] def art21p2Scope : LegalModel (List Art21p2Ban) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_013", "2001-10-27"⟩ (.ordinary 21) "2"
    "颁发海域使用权证书，除依法收取海域使用金外，不得收取其他费用。").literalModel
    "颁发海域使用权证书除依法收取海域使用金外不得收取其他费用。"
    "对应第21条第2款。"
    [.forbidOtherCertificateFees]

@[legal_model] def art21p2Mapping : LegalModel.EnumerationMapping art21p2Scope :=
  art21p2Scope.mapSingle "颁发海域使用权证书，除依法收取海域使用金外，不得收取其他费用"

@[norm_projection] def art21p2Projection : LegalModel.EnumerationProjection art21p2Scope :=
  art21p2Mapping.statement .prohibition "颁发海域使用权证书的机关"
    (decode := art21p2Mapping.decodeWrapped "颁发海域使用权证书，除依法收取海域使用金外，不得")
    (prerequisites := ["除依法收取海域使用金外"])
    (exceptions := ["依法收取海域使用金"])

/-- 第21条第3款：国务院规定海域使用权证书发放和管理办法。 -/
@[legal_model, legal_non_action] inductive Art21p3Power where
  | prescribeCertificateRules
  deriving DecidableEq, Repr

@[legal_model] def art21p3Scope : LegalModel (List Art21p3Power) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_013", "2001-10-27"⟩ (.ordinary 21) "3"
    "海域使用权证书的发放和管理办法，由国务院规定。").literalModel
    "海域使用权证书的发放和管理办法由国务院规定。"
    "对应第21条第3款。"
    [.prescribeCertificateRules]

@[legal_model] def art21p3Mapping : LegalModel.EnumerationMapping art21p3Scope :=
  art21p3Scope.mapSingle "海域使用权证书的发放和管理办法，由国务院规定"

@[norm_projection] def art21p3Projection : LegalModel.EnumerationProjection art21p3Scope :=
  art21p3Mapping.statement .authority "国务院"
    (decode := art21p3Mapping.decodeExact
      "规定海域使用权证书的发放和管理办法"
      "海域使用权证书的发放和管理办法，由国务院规定")

end CnLaw.Semantics.MarineProject.Approval
