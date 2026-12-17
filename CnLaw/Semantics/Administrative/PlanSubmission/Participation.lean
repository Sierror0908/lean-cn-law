import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国城乡规划法》规划报批中的参与程序与公布
2019-04-23 第二次修正施行。https://www.thnet.gov.cn/gzthgh/gkmlpt/content/6/6914/post_6914834.html

先核第26条共同要求，再分查第15、16条镇总体规划和第22条村庄规划。
第27条另核批准前审查，第8条按批准后具体内容判断公布义务。
同一轮规划的程序事实分开取证，未核定保留未定。各项检查不决定审批效力。
-/

namespace CnLaw.Semantics.PlanSubmission.Participation
open CnLaw CnLaw.Organization

@[legal_source] def notice : LawSource.SourceText where
  provision := ⟨.registered "cn_04_050", "2019-04-23", 26, "1"⟩
  quotation := "城乡规划报送审批前，组织编制机关应当依法将城乡规划草案予以公告，并采取论证会、听证会或者其他方式征求专家和公众的意见。公告的时间不得少于三十日。"

@[legal_source] def response : LawSource.SourceText where
  provision := ⟨.registered "cn_04_050", "2019-04-23", 26, "2"⟩
  quotation := "组织编制机关应当充分考虑专家和公众的意见，并在报送审批的材料中附具意见采纳情况及理由。"

/-- 组织编制机关在报送前依法公告草案的事实与计入日数分别核定。 -/
@[legal_model] def announced : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := notice
     methods := [.literal]
     conclusion := "草案须在报批前公告，公告至少三十日，包含本数。"
     scopeNote := "只查公告环节，不判断征求意见是否充分。"
     externalFacts := ["公告主体、对象、时点及除时长外的合法性，依法计入的公告日数。"] },
   fun prior days => prior.and (match days with
     | none => .undetermined
     | some d => .ofBool (decide (30 ≤ d)))⟩

theorem notice_iff (p : FactStatus) (d : Nat) :
    announced.expected p (some d) = .established ↔ p = .established ∧ 30 ≤ d := by
  by_cases h : 30 ≤ d <;> simp [announced, h, FactStatus.and_eq_established_iff, FactStatus.ofBool]

theorem notice_edges (p : FactStatus) :
    announced.expected p (some 29) = .negated ∧
    announced.expected p (some 30) = p ∧ announced.expected p (some 31) = p ∧
    announced.expected p none = (if p = .negated then .negated else .undetermined) := by
  cases p <;> decide

/-- 前两项记公告。两类征求意见均限报批前采取法定允许的方式，包括其他方式。
后四项分别核对两类意见的考虑情况和随报材料。 -/
@[legal_model] structure Draft where
  priorNotice : FactStatus
  days : Option Nat
  askedExperts : FactStatus
  askedPublic : FactStatus
  consideredExperts : FactStatus
  consideredPublic : FactStatus
  adoptionRecord : FactStatus
  reasons : FactStatus

@[legal_model] def participation : LegalModel (Draft → FactStatus) :=
  ⟨{ source := response
     methods := [.literal, .systematic]
     supporting := [⟨notice, .relatedProvision, "先核公告和两类征求意见对象。"⟩]
     conclusion := "专家和公众均须征求意见并充分考虑，报送时附采纳情况和理由，不要求采纳全部意见。"
     scopeNote := "仅核第26条，不把听证会作为唯一方式。"
     externalFacts := ["征求方式、时序、充分考虑的实际情况及所附材料。"] },
   fun f => FactStatus.all [announced.expected f.priorNotice f.days, f.askedExperts,
     f.askedPublic, f.consideredExperts, f.consideredPublic, f.adoptionRecord, f.reasons]⟩

theorem participation_iff (f : Draft) :
    participation.expected f = .established ↔
    announced.expected f.priorNotice f.days = .established ∧ f.askedExperts = .established ∧
    f.askedPublic = .established ∧ f.consideredExperts = .established ∧
    f.consideredPublic = .established ∧ f.adoptionRecord = .established ∧
    f.reasons = .established := by
  simp [participation, FactStatus.all, FactStatus.and_eq_established_iff]

theorem missing_reasons (f : Draft) :
    participation.expected { f with reasons := .negated } = .negated := by
  have h (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  simp [participation, FactStatus.all, FactStatus.and_established, h]

@[legal_source] def town : LawSource.SourceText where
  provision := ⟨.registered "cn_04_050", "2019-04-23", 15, "1"⟩
  quotation := "县人民政府组织编制县人民政府所在地镇的总体规划，报上一级人民政府审批。其他镇的总体规划由镇人民政府组织编制，报上一级人民政府审批。"

/-- 对同一镇总体规划分别核实县、镇两条路径。上一级相对该路径的组织编制机关确定。 -/
@[legal_model] structure Route where
  organized : FactStatus
  sentUp : FactStatus

@[legal_model] def submission : LegalModel (FactStatus → Route → Route → FactStatus) :=
  ⟨{ source := town
     methods := [.literal]
     conclusion := "县政府所在地镇由县政府组织编制并报上一级审批，其他镇由镇政府组织编制并报上一级审批。"
     scopeNote := "只查镇总体规划。所在地待核时不能凭某一路径成功认定分工正确。"
     externalFacts := ["是否县政府所在地镇，县、镇各自组织编制与报送去向。"] },
   fun seat county localGov =>
     (seat.and (county.organized.and county.sentUp)).or
       (seat.not.and (localGov.organized.and localGov.sentUp))⟩

@[legal_auxiliary "三值析取的确证条件，供不同程序路径的证明复用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem submission_iff (s : FactStatus) (c t : Route) :
    submission.expected s c t = .established ↔
      (s = .established ∧ c.organized = .established ∧ c.sentUp = .established) ∨
      (s = .negated ∧ t.organized = .established ∧ t.sentUp = .established) := by
  cases s <;> simp [either, submission, FactStatus.and_eq_established_iff, FactStatus.not]

@[legal_source] def standing : LawSource.SourceText where
  provision := ⟨.registered "cn_04_050", "2019-04-23", 16, "1"⟩
  quotation := "省、自治区人民政府组织编制的省域城镇体系规划，城市、县人民政府组织编制的总体规划，在报上一级人民政府审批前，应当先经本级人民代表大会常务委员会审议，常务委员会组成人员的审议意见交由本级人民政府研究处理。"

@[legal_source] def assembly : LawSource.SourceText where
  provision := ⟨.registered "cn_04_050", "2019-04-23", 16, "2"⟩
  quotation := "镇人民政府组织编制的镇总体规划，在报上一级人民政府审批前，应当先经镇人民代表大会审议，代表的审议意见交由本级人民政府研究处理。"

@[legal_source] def attachments : LawSource.SourceText where
  provision := ⟨.registered "cn_04_050", "2019-04-23", 16, "3"⟩
  quotation := "规划的组织编制机关报送审批省域城镇体系规划、城市总体规划或者镇总体规划，应当将本级人民代表大会常务委员会组成人员或者镇人民代表大会代表的审议意见和根据审议意见修改规划的情况一并报送。"

/-- 每条路径依次核对报批前审议、意见交本级政府研究处理、随报对应意见和修改情况。
县路径查本级人大常委会及其组成人员，镇路径查镇人大及其代表。 -/
@[legal_model] structure Deliberation where
  beforeSubmission : FactStatus
  referred : FactStatus
  opinions : FactStatus
  changes : FactStatus

@[legal_model] def townChecks :
    LegalModel (FactStatus → Route → Route → Deliberation → Deliberation → FactStatus) :=
  ⟨{ source := attachments
     methods := [.literal, .systematic]
     supporting := [⟨town, .relatedProvision, "先按所在地分流组织编制与报批。"⟩,
       ⟨standing, .relatedProvision, "县组织编制的总体规划由本级人大常委会审议。"⟩,
       ⟨assembly, .relatedProvision, "镇组织编制的镇总体规划由镇人大审议。"⟩]
     conclusion := "组织编制与审议路径须对应，同一路径的意见和修改情况一并报送。"
     scopeNote := "仅查镇总体规划的分工、审议、交办与随报，不要求实际修改或审议通过。"
     externalFacts := ["各机关身份、审议时间、意见交办与两项材料是否对应本轮审议。"] },
   fun s c t committee deputies =>
     let complete := fun (d : Deliberation) =>
       FactStatus.all [d.beforeSubmission, d.referred, d.opinions, d.changes]
     -- 同一路径内合取，避免所在地未定时拼接两套手续。
     (s.and ((submission.expected .established c t).and (complete committee))).or
       (s.not.and ((submission.expected .negated c t).and (complete deputies)))⟩

theorem county_seat (c t : Route) (d other : Deliberation) :
    townChecks.expected .established c t d other = .established ↔
    (c.organized = .established ∧ c.sentUp = .established) ∧
    d.beforeSubmission = .established ∧ d.referred = .established ∧
    d.opinions = .established ∧ d.changes = .established := by
  simp [townChecks, submission_iff, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.not, either]

theorem other_town (c t : Route) (other d : Deliberation) :
    townChecks.expected .negated c t other d = .established ↔
    (t.organized = .established ∧ t.sentUp = .established) ∧
    d.beforeSubmission = .established ∧ d.referred = .established ∧
    d.opinions = .established ∧ d.changes = .established := by
  simp [townChecks, submission_iff, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.not, either]

/-- 即使镇人大手续齐全，也不能替代所在地镇所需的县人大常委会审议。 -/
theorem wrong_body (t : Route) (d : Deliberation) :
    townChecks.expected .established ⟨.established, .established⟩ t
      { d with beforeSubmission := .negated }
      ⟨.established, .established, .established, .established⟩ = .negated := by
  rfl

/-- 县报送却缺县级审议，镇未报送。即使所在地未核，也可排除两条路径。 -/
theorem crossed_paths (s : FactStatus) (d e : Deliberation) :
    townChecks.expected s ⟨.established, .established⟩ ⟨.established, .negated⟩
      { d with beforeSubmission := .negated } e = .negated := by
  cases s <;> rfl

example : townChecks.expected .undetermined ⟨.established, .established⟩
    ⟨.negated, .negated⟩ ⟨.established, .established, .established, .established⟩
    ⟨.negated, .negated, .negated, .negated⟩ = .undetermined := by decide

/-- 乡、镇政府组织编制的村庄规划。两种会议各自记录报送前是否讨论同意。 -/
@[legal_model] def villageChecks :
    LegalModel (Draft → Route → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "cn_04_050", "2019-04-23", 22, "1"⟩,
                   quotation := "乡、镇人民政府组织编制乡规划、村庄规划，报上一级人民政府审批。村庄规划在报送审批前，应当经村民会议或者村民代表会议讨论同意。" }
     methods := [.literal, .systematic]
     supporting := [⟨notice, .relatedProvision, "村庄规划也须履行一般草案程序。"⟩,
       ⟨response, .relatedProvision, "随报意见材料与村民讨论同意分查。"⟩]
     conclusion := "乡或镇政府组织编制并报上一级审批，报送前两类会议任一讨论同意，另核一般参与要求。"
     scopeNote := "只查村庄规划，未将村民同意扩张到乡规划。"
     externalFacts := ["乡或镇政府的组织编制和报送事实，两类会议的程序、权限、时间与同意结果。"] },
   fun f r villagers representatives =>
     (participation.expected f).and
       ((r.organized.and r.sentUp).and (villagers.or representatives))⟩

theorem village_iff (f : Draft) (r : Route) (v w : FactStatus) :
    villageChecks.expected f r v w = .established ↔
    participation.expected f = .established ∧
    (r.organized = .established ∧ r.sentUp = .established) ∧
    (v = .established ∨ w = .established) := by
  simp only [villageChecks, FactStatus.and_eq_established_iff, either]

theorem consent_insufficient (f : Draft) (r : Route) (v w : FactStatus) :
    villageChecks.expected { f with days := some 29 } r v w = .negated := by
  cases f with | mk p _ _ _ _ _ _ _ => cases p <;> rfl

theorem consent_pending (f : Draft) (h : participation.expected f = .established) :
    villageChecks.expected f ⟨.established, .established⟩ .negated .undetermined =
      .undetermined := by
  simp only [villageChecks, h]
  rfl

example : villageChecks.expected
    ⟨.established, some 30, .established, .established, .established, .established,
      .established, .established⟩ ⟨.established, .established⟩ .negated .established =
    .established := by decide

/-- 对镇总体规划汇总报送与批准前的检查。最后两项只记审批机关组织的批准前审查。 -/
@[legal_model] def townReview : LegalModel (Draft → FactStatus → Route → Route →
    Deliberation → Deliberation → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "cn_04_050", "2019-04-23", 27, "1"⟩,
                   quotation := "省域城镇体系规划、城市总体规划、镇总体规划批准前，审批机关应当组织专家和有关部门进行审查。" }
     methods := [.literal, .systematic]
     supporting := [⟨town, .relatedProvision, "按镇别确定报送路径。"⟩,
       ⟨standing, .relatedProvision, "县组织编制时的审议。"⟩,
       ⟨assembly, .relatedProvision, "镇组织编制时的审议。"⟩,
       ⟨attachments, .relatedProvision, "审议材料随报。"⟩,
       ⟨notice, .relatedProvision, "报送前的征求意见与审批机关组织的审查分开。"⟩,
       ⟨response, .relatedProvision, "意见处理与随报材料。"⟩]
     conclusion := "即使报送手续具备，批准前仍须审批机关组织专家和有关部门审查。"
     scopeNote := "限镇总体规划，不推定应予批准，也不要求两阶段专家身份不同。"
     externalFacts := ["审批机关组织审查的时间、专家和有关部门的实际参与。"] },
   fun f s c t d e experts departments =>
     ((participation.expected f).and (townChecks.expected s c t d e)).and
       (experts.and departments)⟩

theorem review_iff (f : Draft) (s : FactStatus) (c t : Route) (d e : Deliberation)
    (x y : FactStatus) :
    townReview.expected f s c t d e x y = .established ↔
      (participation.expected f = .established ∧ townChecks.expected s c t d e = .established) ∧
      x = .established ∧ y = .established := by
  simp only [townReview, FactStatus.and_eq_established_iff]

theorem consultation_cannot_replace_review (f : Draft) (s : FactStatus) (c t : Route)
    (d e : Deliberation) (y : FactStatus) :
    townReview.expected { f with askedExperts := .established } s c t d e .negated y =
      .negated := by
  have h (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  exact h _

/-- 按具体内容判断组织编制机关及时公布的义务，后两项分别为法律、行政法规禁止公开。 -/
@[legal_model] def publish : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "cn_04_050", "2019-04-23", 8, "1"⟩,
                   quotation := "城乡规划组织编制机关应当及时公布经依法批准的城乡规划。但是，法律、行政法规规定不得公开的内容除外。" }
     methods := [.literal]
     conclusion := "经依法批准后须及时公布，法律或行政法规禁止公开的内容除外。"
     scopeNote := "只判断本条义务，不推断其他内容也豁免，不给及时设固定天数。"
     externalFacts := ["是否依法批准，针对该内容适用的两类禁止公开规定。"] },
   fun approved law regulation => approved.and (law.or regulation).not⟩

theorem publish_iff (a l r : FactStatus) :
    publish.expected a l r = .established ↔
      a = .established ∧ l = .negated ∧ r = .negated := by
  cases a <;> cases l <;> cases r <;> decide

theorem content_exception (r : FactStatus) :
    publish.expected .established .negated r = r.not ∧
    publish.expected .established .established r = .negated := by
  cases r <;> decide

-- 条款定位回归。尤其防止第16条两种审议路径及第26条两阶段错引。
example :
    [publish.reading.source, submission.reading.source, standing, assembly,
      townChecks.reading.source, villageChecks.reading.source, announced.reading.source,
      participation.reading.source, townReview.reading.source].map
        (fun x => (x.provision.article, x.provision.paragraph)) =
    [(8, "1"), (15, "1"), (16, "1"), (16, "2"), (16, "3"), (22, "1"),
      (26, "1"), (26, "2"), (27, "1")] := by decide

end CnLaw.Semantics.PlanSubmission.Participation
