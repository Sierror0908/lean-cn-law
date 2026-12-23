import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政处罚法》实施权限、委托与机关协作
2021年修订，2021-07-15施行。第19至21条区分直接授权、受托资格与实际执行，
第26、27条分辨协助与移送，第34条区分制定权限和公布义务。
https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html

每次核对同一事项。三值只回答所列根据或义务，事实冲突待核，不决定处罚效力。
-/

namespace CnLaw.Semantics.AdministrativePenalty.EntrustmentAndCooperation
open CnLaw CnLaw.Organization
open FactStatus (established negated undetermined)

/-- 核对某组织的公共事务管理职能、法律或法规授权以及本事项是否在授权内。 -/
@[legal_model] def directPower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 19 "1"
        "法律、法规授权的具有管理公共事务职能的组织可以在法定授权范围内实施行政处罚。"
     methods := [.literal]
     conclusion := "授权来源与事项范围均须满足，规章单独授权不足。"
     scopeNote := "限组织直接实施，不判断受托途径。" },
   fun publicFunction grant covered => (publicFunction.and grant).and covered⟩

theorem penalty_direct_power_test (f g c : FactStatus) :
    (directPower.expected f g c = established ↔ f = established ∧ g = established ∧ c = established) ∧
    (directPower.expected f g c = negated ↔ f = negated ∨ g = negated ∨ c = negated) := by
  cases f <;> cases g <;> cases c <;> decide

/-- 每一类技术事项分别核对需要和组织能力。 -/
@[legal_model] structure TechnicalTask where
  needed : FactStatus
  capable : FactStatus

@[legal_model] def TechnicalTask.satisfied (t : TechnicalTask) : FactStatus :=
  t.needed.not.or t.capable

/-- 人员条件按同一工作人员核定，不能拼合两人的知识和资格。 -/
@[legal_model] structure Candidate where
  formedLawfully : FactStatus
  publicFunction : FactStatus
  hasKnowledgeableQualifiedStaff : FactStatus
  inspection : TechnicalTask
  appraisal : TechnicalTask

@[legal_model] def eligibility : LegalModel (Candidate → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 21 "1"
        "受委托组织必须符合以下条件："
     supporting := [
       ⟨.inEdition ⟨"cn_04_026", "2021-07-15"⟩ 21 "1.1"
        "（一）依法成立并具有管理公共事务职能；", .relatedProvision, "组织条件。"⟩,
       ⟨.inEdition ⟨"cn_04_026", "2021-07-15"⟩ 21 "1.2"
        "（二）有熟悉有关法律、法规、规章和业务并取得行政执法资格的工作人员；", .relatedProvision, "人员条件。"⟩,
       ⟨.inEdition ⟨"cn_04_026", "2021-07-15"⟩ 21 "1.3"
        "（三）需要进行技术检查或者技术鉴定的，应当有条件组织进行相应的技术检查或者技术鉴定。", .relatedProvision, "逐类核对相应能力。"⟩]
     methods := [.literal]
     conclusion := "前两项必备，第三项按实际需要分别核对，能检查不代表能鉴定。"
     scopeNote := "只查拟受托组织的资格。"
     externalFacts := ["是否有工作人员同时熟悉有关法律、法规、规章和业务并取得行政执法资格。"] },
   fun x => (((x.formedLawfully.and x.publicFunction).and x.hasKnowledgeableQualifiedStaff).and
     x.inspection.satisfied).and x.appraisal.satisfied⟩

theorem penalty_technical_task_test (t : TechnicalTask) :
    (t.satisfied = established ↔ t.needed = negated ∨ t.capable = established) ∧
    (t.satisfied = negated ↔ t.needed = established ∧ t.capable = negated) := by
  rcases t with ⟨n, c⟩
  cases n <;> cases c <;> decide

theorem penalty_entrustee_requirements (x : Candidate) :
    eligibility.expected x = established ↔
      x.formedLawfully = established ∧ x.publicFunction = established ∧
      x.hasKnowledgeableQualifiedStaff = established ∧
      (x.inspection.needed = negated ∨ x.inspection.capable = established) ∧
      (x.appraisal.needed = negated ∨ x.appraisal.capable = established) := by
  simp only [eligibility, FactStatus.and_eq_established_iff, and_assoc,
    (penalty_technical_task_test _).1]

/-- 任一必备条件已否定才排除资格。未能证明齐备不等于已证明不合格。 -/
theorem penalty_entrustee_disqualified (x : Candidate) :
    eligibility.expected x = negated ↔
      x.formedLawfully = negated ∨ x.publicFunction = negated ∨
      x.hasKnowledgeableQualifiedStaff = negated ∨
      (x.inspection.needed = established ∧ x.inspection.capable = negated) ∨
      (x.appraisal.needed = established ∧ x.appraisal.capable = negated) := by
  have h (a b : FactStatus) : a.and b = negated ↔ a = negated ∨ b = negated := by
    cases a <;> cases b <;> decide
  simp only [eligibility, h, or_assoc, (penalty_technical_task_test _).2]

/-- 组织身份、资格、委托依据、本机关权限及书面形式。另报对象禁令。 -/
@[legal_model] def entrust :
    LegalModel (FactStatus → Candidate → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 20 "1"
        "行政机关依照法律、法规、规章的规定，可以在其法定权限内书面委托符合本法第二十一条规定条件的组织实施行政处罚。行政机关不得委托其他组织或者个人实施行政处罚。"
     supporting := [⟨eligibility.reading.source, .relatedProvision, "受托资格由三项共同确定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "个人和不合条件的组织均属禁止对象。欠缺书面形式本身不改变对象资格。"
     scopeNote := "限行政机关，依次输出本款委托条件是否齐备和对象是否被禁止。"
     externalFacts := ["依照法律、法规、规章规定的委托依据与法定权限分别核定。"] },
   fun organization x basis power written =>
     let target := organization.and (eligibility.expected x)
     (target.and ((basis.and power).and written), target.not)⟩

theorem penalty_written_entrustment (o : FactStatus) (x : Candidate) (b p w : FactStatus) :
    (entrust.expected o x b p w).1 = established ↔
      o = established ∧ eligibility.expected x = established ∧
      b = established ∧ p = established ∧ w = established := by
  simp only [entrust, FactStatus.and_eq_established_iff, and_assoc]

theorem penalty_entrustment_denial (o : FactStatus) (x : Candidate) (b p w : FactStatus) :
    let result := entrust.expected o x b p w
    (result.1 = negated ↔ o = negated ∨ eligibility.expected x = negated ∨
      b = negated ∨ p = negated ∨ w = negated) ∧
    result.2 = (o.and (eligibility.expected x)).not := by
  have h (a b : FactStatus) : a.and b = negated ↔ a = negated ∨ b = negated := by
    cases a <;> cases b <;> decide
  simp only [entrust, h, or_assoc, and_true]

theorem penalty_individual_bar (x : Candidate) (b p w : FactStatus) :
    entrust.expected negated x b p w = (negated, established) := by rfl

theorem penalty_unverified_appraisal (b p w i : FactStatus) :
    entrust.expected established ⟨established, established, established,
      ⟨negated, i⟩, ⟨undetermined, negated⟩⟩ b p w =
      (if b = negated ∨ p = negated ∨ w = negated then negated else undetermined,
       undetermined) := by
  cases b <;> cases p <;> cases w <;> rfl

/-- 对已出具的委托书，分列三项明示内容是否齐备、机关与组织各自是否尚未公布。 -/
@[legal_model] def mandate :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 20 "2"
        "委托书应当载明委托的具体事项、权限、期限等内容。委托行政机关和受委托组织应当将委托书向社会公布。"
     methods := [.literal]
     conclusion := "双方均须公布，载明事项的缺漏不取消公布要求。"
     scopeNote := "只核明列内容，不封闭等字所及范围，不推定委托有效。" },
   fun matter power term byAgency byOrganization =>
     ((matter.and power).and term, byAgency.not, byOrganization.not)⟩

theorem penalty_mandate_contents (m p t a o : FactStatus) :
    (mandate.expected m p t a o).1 = established ↔
      m = established ∧ p = established ∧ t = established := by
  simp only [mandate, FactStatus.and_eq_established_iff, and_assoc]

theorem penalty_mandate_contents_status (m p t a o : FactStatus) :
    (mandate.expected m p t a o).1 =
      if m = negated ∨ p = negated ∨ t = negated then negated
      else if m = established ∧ p = established ∧ t = established then established
      else undetermined := by
  cases m <;> cases p <;> cases t <;> rfl

-- 权限待核时，期限尚未查明与确认漏写期限的结论不同。
example (a o : FactStatus) :
    (mandate.expected established undetermined undetermined a o).1 = undetermined ∧
    (mandate.expected established undetermined negated a o).1 = negated := by
  exact ⟨rfl, rfl⟩

theorem penalty_mandate_publication (m p t a o : FactStatus) :
    (mandate.expected m p t a o).2 = (a.not, o.not) ∧
    (mandate.expected m p t established negated).2 = (negated, established) := by
  exact ⟨rfl, rfl⟩

/-- 对受托组织的一次实施行为分别查权限及名义、再委托禁令是否被违反。 -/
@[legal_model] def execution :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 20 "4"
        "受委托组织在委托范围内，以委托行政机关名义实施行政处罚；不得再委托其他组织或者个人实施行政处罚。"
     methods := [.literal]
     conclusion := "范围与名义须同时符合，再委托他人另行违反禁令。"
     scopeNote := "限已受托组织，不裁判处罚效力或责任。" },
   fun covered agencyName delegatedAgain => (covered.and agencyName, delegatedAgain)⟩

theorem penalty_entrusted_execution (c n d : FactStatus) :
    ((execution.expected c n d).1 = established ↔ c = established ∧ n = established) ∧
    execution.expected established established d = (established, d) := by
  exact ⟨FactStatus.and_eq_established_iff _ _, rfl⟩

theorem penalty_execution_scope_name_status (c n d : FactStatus) :
    (execution.expected c n d).1 =
      if c = negated ∨ n = negated then negated
      else if c = established ∧ n = established then established
      else undetermined := by
  cases c <;> cases n <;> rfl

theorem penalty_redelegation_independent (c n d : FactStatus) :
    (execution.expected c n d).2 = d := by
  rfl

-- 范围待核时，已知名义不符仍足以否定首项。
example (d : FactStatus) :
    (execution.expected undetermined undetermined d).1 = undetermined ∧
    (execution.expected undetermined negated d).1 = negated := by
  exact ⟨rfl, rfl⟩

-- 名义不符或待核时，均不能漏报已经确认的再委托。
example :
    execution.expected established negated established = (negated, established) ∧
    execution.expected established undetermined established = (undetermined, established) := by
  exact ⟨rfl, rfl⟩

/-- 已有委托关系时，区分监督义务尚未履行与对受托实施行为后果的责任归属。 -/
@[legal_model] def oversight : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 20 "3"
        "委托行政机关对受委托组织实施行政处罚的行为应当负责监督，并对该行为的后果承担法律责任。"
     methods := [.literal]
     conclusion := "监督已履行不解除委托机关对受托行为后果的责任。"
     scopeNote := "第一项查监督缺漏，第二项查所审后果是否归委托机关负责，不判责任种类。"
     externalFacts := ["监督履行情况、所审后果是否由该受托处罚行为产生。"] },
   fun supervised attributable => (supervised.not, attributable)⟩

theorem penalty_oversight_independent (s : FactStatus) :
    oversight.expected s negated = (s.not, negated) ∧
    oversight.expected s established = (s.not, established) ∧
    oversight.expected s undetermined = (s.not, undetermined) := by
  exact ⟨rfl, rfl, rfl⟩

/-- 对同一有关机关，依次判断请求许可和收到请求后依法协助的义务。 -/
@[legal_model] def assistance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 26 "1"
        "行政机关因实施行政处罚的需要，可以向有关机关提出协助请求。协助事项属于被请求机关职权范围内的，应当依法予以协助。"
     methods := [.literal]
     conclusion := "实施需要支持提出请求，实际被请求且事项属职权范围才触发本句协助义务。"
     scopeNote := "限行政机关向有关机关请求协助。请求端需要和受请求端职权分别核实，不裁判瑕疵请求的效力。"
     externalFacts := ["实施处罚的需要、是否实际收到本条协助请求、事项是否在职权内。"] },
   fun need received competent => (need, received.and competent)⟩

theorem penalty_assistance_trigger (n r c : FactStatus) :
    (assistance.expected n r c).1 = n ∧
    ((assistance.expected n r c).2 = established ↔ r = established ∧ c = established) ∧
    ((assistance.expected n r c).2 = negated ↔ r = negated ∨ c = negated) := by
  cases n <;> cases r <;> cases c <;> decide

/-- 同案两个阶段。前项为行政机关移交司法机关，后项为司法机关移回有关行政机关。 -/
@[legal_model] def referrals :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 27 "1"
        "违法行为涉嫌犯罪的，行政机关应当及时将案件移送司法机关，依法追究刑事责任。对依法不需要追究刑事责任或者免予刑事处罚，但应当给予行政处罚的，司法机关应当及时将案件移送有关行政机关。"
     methods := [.literal]
     conclusion := "涉嫌犯罪即须及时移送。反向移送的两项刑事事由择一，并须应予行政处罚。"
     scopeNote := "分别检查两端及时移送的义务，不推定已经履行，不从涉嫌推导有罪。"
     externalFacts := ["涉嫌犯罪、依法不需要追究刑事责任、免予刑事处罚、应予行政处罚。"] },
   fun suspected unnecessary exempt administrative =>
     (suspected, (unnecessary.or exempt).and administrative)⟩

theorem penalty_two_way_referral (s u e a : FactStatus) :
    (referrals.expected s u e a).1 = s ∧
    ((referrals.expected s u e a).2 = established ↔
      (u = established ∨ e = established) ∧ a = established) ∧
    ((referrals.expected s u e a).2 = negated ↔
      (u = negated ∧ e = negated) ∨ a = negated) := by
  refine ⟨rfl, ?_⟩
  change (((u.or e).and a = established ↔ _) ∧ ((u.or e).and a = negated ↔ _))
  cases u <;> cases e <;> cases a <;> decide

/-- 按行政机关拟制定或已制定的同一裁量基准，查制定许可、公布义务和公布缺漏。 -/
@[legal_model] def benchmarks :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 34 "1"
        "行政机关可以依法制定行政处罚裁量基准，规范行使行政处罚裁量权。行政处罚裁量基准应当向社会公布。"
     methods := [.literal]
     conclusion := "依法制定属许可，已有裁量基准就须公布，未制定却已公布的记录相互冲突，公布义务与缺漏均待核。"
     scopeNote := "限行政机关的行政处罚裁量基准，不判基准效力。"
     externalFacts := ["制定是否符合法律要求、基准是否已经制定、是否已向社会公布。"] },
   fun lawful adopted published =>
     if adopted = negated ∧ published = established then (lawful, undetermined, undetermined)
     else (lawful, adopted, adopted.and published.not)⟩

theorem penalty_benchmark_conflict (l : FactStatus) :
    benchmarks.expected l negated established = (l, undetermined, undetermined) := by rfl

theorem penalty_benchmark_disclosure (l a p : FactStatus)
    (consistent : ¬ (a = negated ∧ p = established)) :
    (benchmarks.expected l a p).1 = l ∧ (benchmarks.expected l a p).2.1 = a ∧
    ((benchmarks.expected l a p).2.2 = established ↔ a = established ∧ p = negated) ∧
    ((benchmarks.expected l a p).2.2 = negated ↔ a = negated ∨ p = established) := by
  cases l <;> cases a <;> cases p <;> first | decide | exact (consistent ⟨rfl, rfl⟩).elim

-- 同一组织能检查但不能鉴定。改变鉴定需要，书面委托的结论随之改变。
example :
    let x : Candidate := ⟨established, established, established,
      ⟨established, established⟩, ⟨negated, negated⟩⟩
    entrust.expected established x established established established = (established, negated) ∧
    entrust.expected established x established established negated = (negated, negated) ∧
    entrust.expected established { x with appraisal := ⟨established, negated⟩ }
      established established established = (negated, established) := by decide

example : assistance.expected established established undetermined = (established, undetermined) ∧
    referrals.expected established undetermined established negated = (established, negated) ∧
    benchmarks.expected undetermined established negated =
      (undetermined, established, established) := by decide

-- 主法源在前，逐一核对辅助依据的条、款、项。
example :
    [directPower.reading, entrust.reading, mandate.reading, oversight.reading, execution.reading,
     eligibility.reading, assistance.reading, referrals.reading, benchmarks.reading].map (fun r =>
        (r.source :: r.supporting.map (·.source)).map fun s =>
          (s.provision.article, s.provision.paragraph)) =
    [[(19, "1")], [(20, "1"), (21, "1")], [(20, "2")], [(20, "3")], [(20, "4")],
     [(21, "1"), (21, "1.1"), (21, "1.2"), (21, "1.3")], [(26, "1")], [(27, "1")],
     [(34, "1")]] := by rfl

end CnLaw.Semantics.AdministrativePenalty.EntrustmentAndCooperation
