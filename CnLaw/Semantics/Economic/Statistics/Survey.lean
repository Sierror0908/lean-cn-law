import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国统计法》调查项目、拒填、资料保护与干预责任
2024-09-13 修正，第14、15、17、28、40、42条。
https://www.stats.gov.cn/xxgk/zcfggz/tjfl2020/202410/P020241211632705411409.pdf

每次核对同一项目、同一表或同一行为。先查报送路径，再查审批决定。
拒填与停止调查共用法定事由。资料禁令、处分和负责人干预各有独立要件。
三值中的否定仅表示未命中该条件，不表示许可或免责。
-/

namespace CnLaw.Semantics.Statistics.Survey
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "展开三值析取的确证条件，供不同条文的证明复用"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

/-! ## 第14条，分别核对各类项目。 -/

/-- 国家统计局单独制定，或与国务院有关部门共同制定。 -/
@[legal_model, legal_non_action] inductive NationalMaker where
  | bureau | joint
  deriving DecidableEq, Repr

@[legal_model] def nationalMakers : LegalModel (List NationalMaker) :=
  ⟨{ source := .inEdition ⟨"cn_05_003", "2024-09-13"⟩ 14 "1" "国家统计调查项目由国家统计局制定，或者由国家统计局和国务院有关部门共同制定，报国务院备案；重大的国家统计调查项目报国务院审批。"
     methods := [.literal]
     conclusion := "两种制定方式均有国家统计局参与。"
     scopeNote := "仅指国家项目的制定组合。" }, [.bureau, .joint]⟩

@[legal_model] def makerTerms : LegalModel.EnumerationMapping nationalMakers :=
  { entries := [("国家统计局制定", [.bureau]), ("国家统计局和国务院有关部门共同制定", [.joint])] }

@[legal_model] def recipient : LegalModel (List OrgId) :=
  ⟨{ nationalMakers.reading with
     conclusion := "重大与一般项目的受报机关相同。"
     scopeNote := "国务院的身份沿用宪法第85条登记，报送依据限于本款。" }, [stateCouncilOrgId]⟩

@[legal_model] def recipientTerm : LegalModel.EnumerationMapping recipient :=
  { entries := [("国务院", [stateCouncilOrgId])] }

@[legal_model, legal_organization_use] def councilRef : OrganizationReferences recipientTerm :=
  ⟨fun id => some (.organization id)⟩

/-- 返回受报机关、备案要求和审批要求。无法归入法定制定组合时不指定机关。 -/
@[legal_model] def national :
    LegalModel (Option NationalMaker → FactStatus → List OrgId × FactStatus × FactStatus) :=
  ⟨{ nationalMakers.reading with
     conclusion := "重大项目适用特别审批分支，重大性未核定仍可确定受报机关。"
     scopeNote := "空列表表示制定主体待核或不匹配。"
     externalFacts := ["国家项目制定组合和重大性。"] },
   fun maker major => match maker with
   | none => ([], .undetermined, .undetermined)
   | some _ => (recipient.expected, major.not, major)⟩

theorem national_switch (m : NationalMaker) :
    national.expected (some m) .established = ([stateCouncilOrgId], .negated, .established) ∧
    national.expected (some m) .negated = ([stateCouncilOrgId], .established, .negated) ∧
    national.expected (some m) .undetermined = ([stateCouncilOrgId], .undetermined, .undetermined) :=
  ⟨rfl, rfl, rfl⟩

theorem national_unclassified (major : FactStatus) :
    national.expected none major = ([], .undetermined, .undetermined) := rfl

/-- 分开记录向国家统计局备案、审批的法律条件及部门规章备案文字的命中情况。 -/
@[legal_model] structure DepartmentResult where
  filing : FactStatus
  approval : FactStatus
  ruleFiling : FactStatus
  deriving DecidableEq, Repr

/-- inside 指对象全在系统内，outside 指至少有系统外对象。
无直接调查对象可两者均否。records 指确有利用行政记录加工获取统计资料。 -/
@[legal_model] def department :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → DepartmentResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_003", "2024-09-13"⟩ 14 "2" "部门统计调查项目由国务院有关部门制定。统计调查对象属于本部门管辖系统的，报国家统计局备案；统计调查对象超出本部门管辖系统的，报国家统计局审批。"
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "nbs-order-22" "部门统计调查项目管理办法", "2017-07-14", 14, "1"⟩,
       "国务院有关部门制定的统计调查项目，统计调查对象属于本部门管辖系统或者利用行政记录加工获取统计资料的，报国家统计局备案；统计调查对象超出本部门管辖系统的，报国家统计局审批。"⟩,
       .companionNorm, "另列第22号令备案文字，未判混合项目能否适用或以备案替代审批。"⟩]
     conclusion := "法律按管辖范围分流。规章备案文字另含行政记录路径，分列以免覆盖法律审批要求。"
     scopeNote := "只核国务院有关部门制定的部门项目。相互冲突的范围证据退回待核。"
     externalFacts := ["制定机关、按规章第14条第2款核实的范围及获取资料方式。"] },
   fun maker inside outside records =>
     if maker != .established || (inside == .established && outside == .established) then
       ⟨.undetermined, .undetermined, .undetermined⟩
     else ⟨inside, outside, inside.or records⟩⟩

theorem system_switch (r : FactStatus) :
    department.expected .established .established .negated r = ⟨.established, .negated, .established⟩ ∧
    department.expected .established .negated .established r = ⟨.negated, .established, r⟩ := by
  cases r <;> decide

/-- 合成边界，刻画两个文字条件同时成立的全部输入，不证明现实中存在双重手续。 -/
theorem mixed_overlap (m i o r : FactStatus) :
    let d := department.expected m i o r
    d.approval = .established ∧ d.ruleFiling = .established ↔
      m = .established ∧ i ≠ .established ∧ o = .established ∧ r = .established := by
  cases m <;> cases i <;> cases o <;> cases r <;> decide

theorem department_uncertain (m i o r : FactStatus)
    (h : m ≠ .established ∨ (i = .established ∧ o = .established)) :
    department.expected m i o r = ⟨.undetermined, .undetermined, .undetermined⟩ := by
  simp [department, h]

/-- 前两类均含统计机构单独或与有关部门共同制定。末类为有关部门自行制定。 -/
@[legal_model, legal_non_action] inductive LocalMaker where
  | provincialStats | lowerStats | departmentOnly
  deriving DecidableEq, Repr

/-- 审批机关按相对层级表示，同级在特定案件中也可能是省级。 -/
@[legal_model, legal_non_action] inductive Reviewer where
  | nationalBureau | provincialStats | sameLevelStats
  deriving DecidableEq, Repr

@[legal_model] def localPairs : LegalModel (List (LocalMaker × Reviewer)) :=
  ⟨{ source := .inEdition ⟨"cn_05_003", "2024-09-13"⟩ 14 "3" "地方统计调查项目由县级以上地方人民政府统计机构和有关部门分别制定或者共同制定。其中，由省级人民政府统计机构单独制定或者和有关部门共同制定的，报国家统计局审批；由省级以下人民政府统计机构单独制定或者和有关部门共同制定的，报省级人民政府统计机构审批；由县级以上地方人民政府有关部门制定的，报本级人民政府统计机构审批。"
     methods := [.literal, .systematic]
     conclusion := "省级单列，省级以下按低于省级理解。与统计机构共同制定按统计机构层级报批。"
     scopeNote := "限县级以上地方项目，部门自行制定报本级统计机构。"
     externalFacts := ["制定机关层级及共同制定关系。"] },
   [(.provincialStats, .nationalBureau), (.lowerStats, .provincialStats),
    (.departmentOnly, .sameLevelStats)]⟩

@[legal_model] def localTerms : LegalModel.EnumerationMapping localPairs :=
  { entries := [
    ("由省级人民政府统计机构单独制定或者和有关部门共同制定的，报国家统计局审批",
      [(.provincialStats, .nationalBureau)]),
    ("由省级以下人民政府统计机构单独制定或者和有关部门共同制定的，报省级人民政府统计机构审批",
      [(.lowerStats, .provincialStats)]),
    ("由县级以上地方人民政府有关部门制定的，报本级人民政府统计机构审批",
      [(.departmentOnly, .sameLevelStats)])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

@[legal_model] def localReview : LegalModel (Option LocalMaker → Option Reviewer) :=
  ⟨{ localPairs.reading with scopeNote := "制定组合不明、矛盾或主体不合时不指定审批机关。" },
   fun maker => maker.bind fun m => localPairs.expected.lookup m⟩

theorem local_routes (m : Option LocalMaker) :
    localReview.expected m = match m with
      | some .provincialStats => some .nationalBureau
      | some .lowerStats => some .provincialStats
      | some .departmentOnly => some .sameLevelStats
      | none => none := by
  cases m with
  | none => rfl
  | some k => cases k <;> rfl

/-! ## 第15条，审查事项与决定手续分别核对。 -/

/-- 已进入审批程序。前三项指已审查相应事项，不是审查结论。
approved 指实际决定为批准，否定指不批准，未作决定或证据冲突记待核。 -/
@[legal_model] structure Decision where
  necessity : FactStatus
  feasibility : FactStatus
  scientific : FactStatus
  eligible : FactStatus
  approved : FactStatus
  written : FactStatus
  published : FactStatus
  reasons : FactStatus

@[legal_model] def decisionCheck : LegalModel (FactStatus → Decision → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_003", "2024-09-13"⟩ 15 "1" "统计调查项目的审批机关应当对调查项目的必要性、可行性、科学性进行审查，对符合法定条件的，作出予以批准的书面决定，并公布；对不符合法定条件的，作出不予批准的书面决定，并说明理由。"
     methods := [.literal]
     conclusion := "三项均须审查。符合条件应书面批准并公布，不符合应书面不批准并说明理由。"
     scopeNote := "仅核审批机关的这组要求。无权机关、备案事项或资格条件待核时不判手续齐备。"
     externalFacts := ["是否为本项目审批机关、依实施条例第9条等核定的法定条件及实际审查决定情况。"] },
   fun competent d =>
     if competent != .established then .undetermined else
     let common := (d.necessity.and d.feasibility).and (d.scientific.and d.written)
     match d.eligible with
     | .established => common.and (d.approved.and d.published)
     | .negated => common.and (d.approved.not.and d.reasons)
     | .undetermined => .undetermined⟩

theorem decision_iff (c : FactStatus) (d : Decision) :
    decisionCheck.expected c d = .established ↔
      c = .established ∧ ((d.necessity = .established ∧ d.feasibility = .established) ∧
      (d.scientific = .established ∧ d.written = .established)) ∧
      ((d.eligible = .established ∧ d.approved = .established ∧ d.published = .established) ∨
       (d.eligible = .negated ∧ d.approved = .negated ∧ d.reasons = .established)) := by
  cases c <;> cases h : d.eligible <;> cases a : d.approved <;>
    simp [decisionCheck, h, a, FactStatus.and_eq_established_iff, FactStatus.not]

theorem decision_pending (c : FactStatus) (d : Decision)
    (h : c ≠ .established ∨ d.eligible = .undetermined) :
    decisionCheck.expected c d = .undetermined := by
  rcases h with h | h <;> simp [decisionCheck, h]

/-! ## 第17条，拒填权与责令停止义务的共同事由。 -/

@[legal_model, legal_non_action] inductive Mark where
  | number | maker | document | validity
  deriving DecidableEq, Repr

@[legal_model] def marks : LegalModel (List Mark) :=
  ⟨{ source := .inEdition ⟨"cn_05_003", "2024-09-13"⟩ 17 "1" "统计调查表应当标明表号、制定机关、批准或者备案文号、有效期限等标志。"
     methods := [.literal]
     conclusion := "文号按适用的批准或备案程序核对，两类文号不要求并列。"
     scopeNote := "仅列点名的四类，等字涵盖的其他应标事项另核。" },
   [.number, .maker, .document, .validity]⟩

@[legal_model] def markTerms : LegalModel.EnumerationMapping marks :=
  { entries := [("表号", [.number]), ("制定机关", [.maker]),
      ("批准或者备案文号", [.document]), ("有效期限", [.validity])] }

/-- offset 为填报日减已核实的有效期末日，单位为日。无可靠末日记 none。
标注情况和表的实际有效期分开，未标有效期限也可能从批准文件查到末日。 -/
@[legal_model] def formGround :
    LegalModel ((Mark → FactStatus) → FactStatus → Option Int → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_003", "2024-09-13"⟩ 17 "2" "对未标明前款规定的标志或者超过有效期限的统计调查表，统计调查对象有权拒绝填报；县级以上人民政府统计机构应当依法责令停止有关统计调查活动。"
     methods := [.literal, .systematic]
     supporting := [⟨marks.reading.source, .relatedProvision, "前款列明的标志及其他应标标志。"⟩]
     conclusion := "任一应标标志缺失或已超过期限即可。超过不含末日。"
     scopeNote := "只判调查对象有权拒填和县级以上政府统计机构应责令停止的共同事由。"
     externalFacts := ["各项是否标明，其他应标事项是否齐全（无额外要求按齐全），实际日差。"] },
   fun shown other offset =>
     let complete := (FactStatus.all (marks.expected.map shown)).and other
     complete.not.or (match offset with
       | none => .undetermined
       | some days => .ofBool (decide (0 < days)))⟩

theorem missing_mark (shown : Mark → FactStatus) (other : FactStatus) (offset : Option Int)
    (k : Mark) (h : shown k = .negated) :
    formGround.expected shown other offset = .established := by
  cases k <;> simp [formGround, marks, FactStatus.all, h, FactStatus.and, FactStatus.not,
    FactStatus.or] <;> cases shown .number <;> cases shown .maker <;>
      cases shown .document <;> rfl

theorem unknown_end (shown : Mark → FactStatus) (other : FactStatus) :
    formGround.expected shown other none =
      match (FactStatus.all (marks.expected.map shown)).and other with
      | .negated => .established
      | _ => .undetermined := by
  unfold formGround
  dsimp only
  cases (FactStatus.all (marks.expected.map shown)).and other <;> rfl

theorem expiry_iff (days : Int) :
    formGround.expected (fun _ => .established) .established (some days) = .established ↔
      0 < days := by
  by_cases h : 0 < days <;> simp [formGround, marks, FactStatus.all, FactStatus.and,
    FactStatus.not, FactStatus.or, h, FactStatus.ofBool]

theorem expiry_edges (other : FactStatus) :
    let check := formGround.expected (fun _ => .established) other
    check (some (-1)) = other.not ∧ check (some 0) = other.not ∧
    check (some 1) = .established := by
  cases other <;> decide

example : formGround.expected (fun _ => .established) .established none = .undetermined := rfl

/-! ## 第28条和第42条，同一份资料上的禁令与处分事由。 -/

/-- 指向同一单位或个人的行为。推断包括可推断身份的汇总资料。
outside 和 leak 分别为对外提供和泄露，otherUse 为用于统计以外的目的。 -/
@[legal_model] structure DataEvent where
  fromSurvey : FactStatus
  identifiable : FactStatus
  inferable : FactStatus
  outside : FactStatus
  leak : FactStatus
  otherUse : FactStatus

/-- 第一项为违反对外提供或泄露禁令，第二项为违反用途禁令。 -/
@[legal_model] def prohibitions : LegalModel (DataEvent → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_003", "2024-09-13"⟩ 28 "1" "统计调查中获得的能够识别或者推断单个统计调查对象身份的资料，任何单位和个人不得对外提供、泄露，不得用于统计以外的目的。"
     methods := [.literal]
     conclusion := "调查取得且可识别或可推断单个对象身份即受保护，两类禁令互不附加目的或披露条件。"
     scopeNote := "适用于任何单位和个人。未命中不推定公开合法。"
     externalFacts := ["资料来源、单个对象身份的可识别性与可推断性、行为性质及用途。"] },
   fun e =>
     let protectedData := e.fromSurvey.and (e.identifiable.or e.inferable)
     (protectedData.and (e.outside.or e.leak), protectedData.and e.otherUse)⟩

theorem disclosure_iff (e : DataEvent) :
    (prohibitions.expected e).1 = .established ↔
      (e.fromSurvey = .established ∧
       (e.identifiable = .established ∨ e.inferable = .established)) ∧
      (e.outside = .established ∨ e.leak = .established) := by
  simp only [prohibitions, FactStatus.and_eq_established_iff, either]

theorem inference_suffices (id use : FactStatus) :
    prohibitions.expected ⟨.established, id, .established, .established, .negated, use⟩ =
      (.established, use) := by
  cases id <;> cases use <;> rfl

/-- 第42条第1款第3项的行为条件独立于人员归责。 -/
@[legal_model] def disclosureGround : LegalModel (DataEvent → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_003", "2024-09-13"⟩ 42 "1.3" "（三）对外提供、泄露在统计调查中获得的能够识别或者推断单个统计调查对象身份的资料的；"
     methods := [.literal, .systematic]
     supporting := [⟨prohibitions.reading.source, .relatedProvision, "复用对外提供、泄露的要件。"⟩]
     conclusion := "本项列举的行为限于对外提供或泄露。"
     scopeNote := "不处理其他项或其他法律责任。" },
   fun e => (prohibitions.expected e).1⟩

/-- 对单位行为查该人是否为负有责任的领导人员或直接责任人员。 -/
@[legal_model] def unitDiscipline :
    LegalModel (DataEvent → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_003", "2024-09-13"⟩ 42 "1" "县级以上人民政府统计机构或者有关部门有下列行为之一的，对负有责任的领导人员和直接责任人员由任免机关或者监察机关依法给予处分："
     methods := [.literal, .systematic]
     supporting := [⟨disclosureGround.reading.source, .relatedProvision, "限第三项。"⟩]
     conclusion := "单位属于本款主体且有第三项行为时，仍须核定人员责任身份。"
     scopeNote := "仅核由任免机关或者监察机关依法处分的该项事由，主体不符不判。"
     externalFacts := ["行为归属于县级以上人民政府统计机构或有关部门、个人的两种责任身份。"] },
   fun e unit leader direct =>
     if unit == .established then (disclosureGround.expected e).and (leader.or direct)
     else .undetermined⟩

/-- 这里的事件须为统计人员自己的行为，不用单位行为替代。 -/
@[legal_model] def staffDiscipline : LegalModel (DataEvent → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_003", "2024-09-13"⟩ 42 "2" "统计人员有前款所列行为之一的，依法给予处分。"
     methods := [.literal, .systematic]
     supporting := [⟨disclosureGround.reading.source, .relatedProvision, "前款第三项。"⟩]
     conclusion := "统计人员本人实施该项行为即进入依法处分路径，无需再证明领导身份。"
     scopeNote := "本人身份不符或未核定时不判。"
     externalFacts := ["实施该行为者是否统计人员。"] },
   fun e staff => if staff == .established then disclosureGround.expected e else .undetermined⟩

theorem responsibility_paths (e : DataEvent) (u l d s : FactStatus)
    (h : (prohibitions.expected e).1 = .established) :
    (unitDiscipline.expected e u l d = .established ↔
      u = .established ∧ (l = .established ∨ d = .established)) ∧
    (staffDiscipline.expected e s = .established ↔ s = .established) := by
  cases u <;> cases s <;> simp [unitDiscipline, staffDiscipline, disclosureGround, h,
    FactStatus.and_eq_established_iff, either]

theorem use_alone (id l d : FactStatus) :
    let e : DataEvent := ⟨.established, id, .established, .negated, .negated, .established⟩
    (prohibitions.expected e).2 = .established ∧
    unitDiscipline.expected e .established l d = .negated ∧
    staffDiscipline.expected e .established = .negated := by
  cases id <;> exact ⟨rfl, rfl, rfl⟩

theorem outside_roles (e : DataEvent) (u l d s : FactStatus)
    (hu : u ≠ .established) (hs : s ≠ .established) :
    unitDiscipline.expected e u l d = .undetermined ∧
    staffDiscipline.expected e s = .undetermined := by
  simp [unitDiscipline, staffDiscipline, hu, hs]

/-! ## 第40条，负责人干预填报。 -/

/-- 只核同一次指示的对象、表达方式和所要求的填报内容，不推断实际填报结果。 -/
@[legal_model] structure Direction where
  subordinateUnit : FactStatus
  subordinateStaff : FactStatus
  respondent : FactStatus
  explicit : FactStatus
  implicit : FactStatus
  falseReportRequested : FactStatus

@[legal_model] def interference : LegalModel (Direction → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_003", "2024-09-13"⟩ 40 "1.3" "（三）明示、暗示下级单位及其人员或者统计调查对象填报虚假统计数据的；"
     methods := [.literal]
     conclusion := "明示或暗示均可，须指向列明对象并要求填报虚假统计数据。"
     scopeNote := "仅核第三项行为。表达方式按同一指示的不同表现分别取证。"
     externalFacts := ["下级单位、其人员或统计调查对象身份，表达方式及内容。"] },
   fun d => ((d.subordinateUnit.or d.subordinateStaff).or d.respondent).and
     ((d.explicit.or d.implicit).and d.falseReportRequested)⟩

@[legal_model] def disciplineAndNotice : LegalModel (FactStatus → Direction → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_003", "2024-09-13"⟩ 40 "1" "地方各级人民政府、县级以上人民政府统计机构或者有关部门、单位的负责人有下列行为之一的，由任免机关、单位或者监察机关依法给予处分，并由县级以上人民政府统计机构予以通报："
     methods := [.literal, .systematic]
     supporting := [⟨interference.reading.source, .relatedProvision, "只接入第三项行为。"⟩]
     conclusion := "列明负责人有第三项行为，依法处分和统计机构通报并行。"
     scopeNote := "仅判两项后果的共同触发条件，不判处分种类或其他项。"
     externalFacts := ["行为人是否为本款列明的负责人。"] },
   fun head d => if head == .established then interference.expected d else .undetermined⟩

theorem intervention_iff (head : FactStatus) (d : Direction) :
    disciplineAndNotice.expected head d = .established ↔
      head = .established ∧
      ((d.subordinateUnit = .established ∨ d.subordinateStaff = .established) ∨
        d.respondent = .established) ∧
      (d.explicit = .established ∨ d.implicit = .established) ∧
      d.falseReportRequested = .established := by
  cases head <;> simp [disciplineAndNotice, interference, FactStatus.and_eq_established_iff, either]

theorem implicit_direction (head : FactStatus) :
    let d : Direction := ⟨.negated, .negated, .established, .negated, .established, .established⟩
    interference.expected d = .established ∧
    disciplineAndNotice.expected head d =
      if head = .established then .established else .undetermined := by
  cases head <;> decide

-- 区分报送机关与制定机关，防止身份引用丢失。
example : recipient.expected.map councilRef.referent =
    [some (.organization stateCouncilIdentity.expected)] := rfl

-- 逐款回归，防止计算未变但误引相邻条款或把规章误挂在法律条号下。
example :
    [nationalMakers.reading.source, department.reading.source, localPairs.reading.source,
     decisionCheck.reading.source, marks.reading.source, formGround.reading.source,
     prohibitions.reading.source, interference.reading.source, disciplineAndNotice.reading.source,
     disclosureGround.reading.source, unitDiscipline.reading.source, staffDiscipline.reading.source].map
        (fun s => s.provision) =
    ([(14, "1"), (14, "2"), (14, "3"), (15, "1"), (17, "1"), (17, "2"),
      (28, "1"), (40, "1.3"), (40, "1"), (42, "1.3"), (42, "1"), (42, "2")] :
      List (ArticleId × String)).map
        (fun p => ⟨.registered "cn_05_003", "2024-09-13", p.1, p.2⟩) := rfl

example : department.reading.supporting.map (fun s => s.source.provision) =
    [⟨.pending "nbs-order-22" "部门统计调查项目管理办法", "2017-07-14", 14, "1"⟩] := rfl

/-! ## 逐条机器核验投影（第14、15、17、28、40、42条） -/

@[legal_model, legal_non_action] inductive SurveyNormClause where
  | art14p1NationalFormulate
  | art14p1NationalFiling
  | art14p1NationalMajorApproval
  | art14p2DeptFormulate
  | art14p2DeptFiling
  | art14p2DeptApproval
  | art14p3LocalFormulate
  | art14p3Connector
  | art14p3ProvincialApproval
  | art14p3SubProvincialApproval
  | art14p3LocalDeptApproval
  | art15p1ReviewCriteria
  | art15p1ApproveAndPublish
  | art15p1DisapproveWithReasons
  | art17p1FormMarksDuty
  | art17p2RefuseFillRight
  | art17p2OrderStopSurvey
  | art28p1NoIdentifyDisclosureOrMisuse
  | art40p1LeaderPenaltyIntro
  | art40p1Item1ModifyOrFabricate
  | art40p1Item2DirectFalsification
  | art40p1Item3InduceFalseReport
  | art40p1Item4FailureToDetect
  | art40p1Item5OtherFraud
  | art40p2RetaliationPenalty
  | art42p1AgencyPenaltyIntro
  | art42p1Item1IllegalPublish
  | art42p1Item2LeakSecretsOrPrivacy
  | art42p1Item3LeakIdentifiableData
  | art42p1Item4DestroyData
  | art42p2StaffPenalty
  deriving DecidableEq, Repr

@[legal_model] def art14p1FormulateModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 14 "1"
    "国家统计调查项目由国家统计局制定，或者由国家统计局和国务院有关部门共同制定，报国务院备案；").literalModel
    "国家统计调查项目由国家统计局制定或与国务院有关部门共同制定并报国务院备案。"
    "仅核对第14条第1款制定权限记录。"
    [.art14p1NationalFormulate]

@[legal_model] def art14p1FormulateMapping : LegalModel.EnumerationMapping art14p1FormulateModel :=
  art14p1FormulateModel.mapSingleExplicit "国家统计调查项目由国家统计局制定，或者由国家统计局和国务院有关部门共同制定，报国务院备案" [.art14p1NationalFormulate]

@[norm_projection] def art14p1FormulateProjection : LegalModel.EnumerationProjection art14p1FormulateModel :=
  art14p1FormulateMapping.statement .authority "国家统计局"
    (decode := art14p1FormulateMapping.decodeExact
      "制定国家统计调查项目，或者由国家统计局和国务院有关部门共同制定"
      "国家统计调查项目由国家统计局制定，或者由国家统计局和国务院有关部门共同制定，报国务院备案")

@[legal_model] def art14p1FilingModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 14 "1" "报国务院备案；").literalModel
    "一般国家统计调查项目报国务院备案。"
    "仅核对第14条第1款备案程序记录。"
    [.art14p1NationalFiling]

@[legal_model] def art14p1FilingMapping : LegalModel.EnumerationMapping art14p1FilingModel :=
  art14p1FilingModel.mapSingleExplicit "报国务院备案" [.art14p1NationalFiling]

@[norm_projection] def art14p1FilingProjection : LegalModel.EnumerationProjection art14p1FilingModel :=
  art14p1FilingMapping.statement .procedure "国家统计局"
    (decode := art14p1FilingMapping.decodeExact "报国务院备案" "报国务院备案")
    (prerequisites := ["制定国家统计调查项目"])

@[legal_model] def art14p1MajorModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 14 "1" "重大的国家统计调查项目报国务院审批。").literalModel
    "重大的国家统计调查项目报国务院审批。"
    "仅核对第14条第1款重大项目审批程序记录。"
    [.art14p1NationalMajorApproval]

@[legal_model] def art14p1MajorMapping : LegalModel.EnumerationMapping art14p1MajorModel :=
  art14p1MajorModel.mapSingleExplicit "重大的国家统计调查项目报国务院审批" [.art14p1NationalMajorApproval]

@[norm_projection] def art14p1MajorProjection : LegalModel.EnumerationProjection art14p1MajorModel :=
  art14p1MajorMapping.statement .procedure "国家统计局"
    (decode := art14p1MajorMapping.decodeExact "报国务院审批" "重大的国家统计调查项目报国务院审批")
    (prerequisites := ["重大的国家统计调查项目"])

@[legal_model] def art14p2FormulateModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 14 "2" "部门统计调查项目由国务院有关部门制定。").literalModel
    "部门统计调查项目由国务院有关部门制定。"
    "仅核对第14条第2款制定权限记录。"
    [.art14p2DeptFormulate]

@[legal_model] def art14p2FormulateMapping : LegalModel.EnumerationMapping art14p2FormulateModel :=
  art14p2FormulateModel.mapSingleExplicit "部门统计调查项目由国务院有关部门制定" [.art14p2DeptFormulate]

@[norm_projection] def art14p2FormulateProjection : LegalModel.EnumerationProjection art14p2FormulateModel :=
  art14p2FormulateMapping.statement .authority "国务院有关部门"
    (decode := art14p2FormulateMapping.decodeExact "制定部门统计调查项目" "部门统计调查项目由国务院有关部门制定")

@[legal_model] def art14p2FilingModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 14 "2"
    "统计调查对象属于本部门管辖系统的，报国家统计局备案；").literalModel
    "统计调查对象属于本部门管辖系统的部门项目报国家统计局备案。"
    "仅核对第14条第2款备案程序记录。"
    [.art14p2DeptFiling]

@[legal_model] def art14p2FilingMapping : LegalModel.EnumerationMapping art14p2FilingModel :=
  art14p2FilingModel.mapSingleExplicit "统计调查对象属于本部门管辖系统的，报国家统计局备案" [.art14p2DeptFiling]

@[norm_projection] def art14p2FilingProjection : LegalModel.EnumerationProjection art14p2FilingModel :=
  art14p2FilingMapping.statement .procedure "国务院有关部门"
    (decode := art14p2FilingMapping.decodeExact "报国家统计局备案" "统计调查对象属于本部门管辖系统的，报国家统计局备案")
    (prerequisites := ["统计调查对象属于本部门管辖系统"])

@[legal_model] def art14p2ApprovalModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 14 "2"
    "统计调查对象超出本部门管辖系统的，报国家统计局审批。").literalModel
    "统计调查对象超出本部门管辖系统的部门项目报国家统计局审批。"
    "仅核对第14条第2款审批程序记录。"
    [.art14p2DeptApproval]

@[legal_model] def art14p2ApprovalMapping : LegalModel.EnumerationMapping art14p2ApprovalModel :=
  art14p2ApprovalModel.mapSingleExplicit "统计调查对象超出本部门管辖系统的，报国家统计局审批" [.art14p2DeptApproval]

@[norm_projection] def art14p2ApprovalProjection : LegalModel.EnumerationProjection art14p2ApprovalModel :=
  art14p2ApprovalMapping.statement .procedure "国务院有关部门"
    (decode := art14p2ApprovalMapping.decodeExact "报国家统计局审批" "统计调查对象超出本部门管辖系统的，报国家统计局审批")
    (prerequisites := ["统计调查对象超出本部门管辖系统"])

@[legal_model] def art14p3FormulateModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 14 "3"
    "地方统计调查项目由县级以上地方人民政府统计机构和有关部门分别制定或者共同制定。").literalModel
    "地方统计调查项目由县级以上地方人民政府统计机构和有关部门分别或共同制定。"
    "仅核对第14条第3款第一句制定权限记录。"
    [.art14p3LocalFormulate]

@[legal_model] def art14p3FormulateMapping : LegalModel.EnumerationMapping art14p3FormulateModel :=
  art14p3FormulateModel.mapSingleExplicit "地方统计调查项目由县级以上地方人民政府统计机构和有关部门分别制定或者共同制定" [.art14p3LocalFormulate]

@[norm_projection] def art14p3FormulateProjection : LegalModel.EnumerationProjection art14p3FormulateModel :=
  art14p3FormulateMapping.statement .authority "县级以上地方人民政府统计机构和有关部门"
    (decode := art14p3FormulateMapping.decodeExact
      "分别制定或者共同制定地方统计调查项目"
      "地方统计调查项目由县级以上地方人民政府统计机构和有关部门分别制定或者共同制定")

@[legal_model] def art14p3ConnectorModel : LegalModel (List SurveyNormClause) :=
  localPairs.reading.source.literalModel
    "第14条第3款第二句以“其中”承接前句地方统计调查项目并分列三类报批路径。"
    "覆盖第14条第3款段内承接词原文。"
    [.art14p3Connector]

@[legal_model] def art14p3ConnectorMapping : LegalModel.EnumerationMapping art14p3ConnectorModel :=
  art14p3ConnectorModel.mapSingleExplicit "其中" [.art14p3Connector]

@[legal_model] def art14p3ProvModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 14 "3"
    "由省级人民政府统计机构单独制定或者和有关部门共同制定的，报国家统计局审批；").literalModel
    "省级政府统计机构单独或与有关部门共同制定的地方项目报国家统计局审批。"
    "仅核对第14条第3款省级路径记录。"
    [.art14p3ProvincialApproval]

@[legal_model] def art14p3ProvMapping : LegalModel.EnumerationMapping art14p3ProvModel :=
  art14p3ProvModel.mapSingleExplicit "由省级人民政府统计机构单独制定或者和有关部门共同制定的，报国家统计局审批" [.art14p3ProvincialApproval]

@[norm_projection] def art14p3ProvProjection : LegalModel.EnumerationProjection art14p3ProvModel :=
  art14p3ProvMapping.statement .procedure "省级人民政府统计机构"
    (decode := art14p3ProvMapping.decodeExact
      "报国家统计局审批"
      "由省级人民政府统计机构单独制定或者和有关部门共同制定的，报国家统计局审批")
    (prerequisites := ["由省级人民政府统计机构单独制定或者和有关部门共同制定"])

@[legal_model] def art14p3SubProvModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 14 "3"
    "由省级以下人民政府统计机构单独制定或者和有关部门共同制定的，报省级人民政府统计机构审批；").literalModel
    "省级以下政府统计机构单独或与有关部门共同制定的地方项目报省级统计机构审批。"
    "仅核对第14条第3款省级以下路径记录。"
    [.art14p3SubProvincialApproval]

@[legal_model] def art14p3SubProvMapping : LegalModel.EnumerationMapping art14p3SubProvModel :=
  art14p3SubProvModel.mapSingleExplicit "由省级以下人民政府统计机构单独制定或者和有关部门共同制定的，报省级人民政府统计机构审批" [.art14p3SubProvincialApproval]

@[norm_projection] def art14p3SubProvProjection : LegalModel.EnumerationProjection art14p3SubProvModel :=
  art14p3SubProvMapping.statement .procedure "省级以下人民政府统计机构"
    (decode := art14p3SubProvMapping.decodeExact
      "报省级人民政府统计机构审批"
      "由省级以下人民政府统计机构单独制定或者和有关部门共同制定的，报省级人民政府统计机构审批")
    (prerequisites := ["由省级以下人民政府统计机构单独制定或者和有关部门共同制定"])

@[legal_model] def art14p3DeptModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 14 "3"
    "由县级以上地方人民政府有关部门制定的，报本级人民政府统计机构审批。").literalModel
    "县级以上地方政府有关部门制定的地方项目报本级统计机构审批。"
    "仅核对第14条第3款部门路径记录。"
    [.art14p3LocalDeptApproval]

@[legal_model] def art14p3DeptMapping : LegalModel.EnumerationMapping art14p3DeptModel :=
  art14p3DeptModel.mapSingleExplicit "由县级以上地方人民政府有关部门制定的，报本级人民政府统计机构审批" [.art14p3LocalDeptApproval]

@[norm_projection] def art14p3DeptProjection : LegalModel.EnumerationProjection art14p3DeptModel :=
  art14p3DeptMapping.statement .procedure "县级以上地方人民政府有关部门"
    (decode := art14p3DeptMapping.decodeExact
      "报本级人民政府统计机构审批"
      "由县级以上地方人民政府有关部门制定的，报本级人民政府统计机构审批")
    (prerequisites := ["由县级以上地方人民政府有关部门制定"])

@[legal_model] def art15p1ReviewModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 15 "1"
    "统计调查项目的审批机关应当对调查项目的必要性、可行性、科学性进行审查，").literalModel
    "统计调查项目审批机关应当对项目的必要性、可行性、科学性进行审查。"
    "仅核对第15条第1款第一分句。"
    [.art15p1ReviewCriteria]

@[legal_model] def art15p1ReviewMapping : LegalModel.EnumerationMapping art15p1ReviewModel :=
  art15p1ReviewModel.mapSingleExplicit "统计调查项目的审批机关应当对调查项目的必要性、可行性、科学性进行审查" [.art15p1ReviewCriteria]

@[norm_projection] def art15p1ReviewProjection : LegalModel.EnumerationProjection art15p1ReviewModel :=
  art15p1ReviewMapping.statement .duty "统计调查项目的审批机关"
    (decode := art15p1ReviewMapping.decodeExact
      "对调查项目的必要性、可行性、科学性进行审查"
      "统计调查项目的审批机关应当对调查项目的必要性、可行性、科学性进行审查")

@[legal_model] def art15p1ApproveModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 15 "1"
    "对符合法定条件的，作出予以批准的书面决定，并公布；").literalModel
    "对符合法定条件的调查项目，审批机关作出予以批准的书面决定并公布。"
    "仅核对第15条第1款第二分句。"
    [.art15p1ApproveAndPublish]

@[legal_model] def art15p1ApproveMapping : LegalModel.EnumerationMapping art15p1ApproveModel :=
  art15p1ApproveModel.mapSingleExplicit "对符合法定条件的，作出予以批准的书面决定，并公布" [.art15p1ApproveAndPublish]

@[norm_projection] def art15p1ApproveProjection : LegalModel.EnumerationProjection art15p1ApproveModel :=
  art15p1ApproveMapping.statement .procedure "统计调查项目的审批机关"
    (decode := art15p1ApproveMapping.decodeExact
      "对符合法定条件的，作出予以批准的书面决定，并公布"
      "对符合法定条件的，作出予以批准的书面决定，并公布")
    (prerequisites := ["符合法定条件"])

@[legal_model] def art15p1DisapproveModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 15 "1"
    "对不符合法定条件的，作出不予批准的书面决定，并说明理由。").literalModel
    "对不符合法定条件的调查项目，审批机关作出不予批准的书面决定并说明理由。"
    "仅核对第15条第1款第三分句。"
    [.art15p1DisapproveWithReasons]

@[legal_model] def art15p1DisapproveMapping : LegalModel.EnumerationMapping art15p1DisapproveModel :=
  art15p1DisapproveModel.mapSingleExplicit "对不符合法定条件的，作出不予批准的书面决定，并说明理由" [.art15p1DisapproveWithReasons]

@[norm_projection] def art15p1DisapproveProjection : LegalModel.EnumerationProjection art15p1DisapproveModel :=
  art15p1DisapproveMapping.statement .procedure "统计调查项目的审批机关"
    (decode := art15p1DisapproveMapping.decodeExact
      "对不符合法定条件的，作出不予批准的书面决定，并说明理由"
      "对不符合法定条件的，作出不予批准的书面决定，并说明理由")
    (prerequisites := ["不符合法定条件"])

@[legal_model] def art17p1Model : LegalModel (List SurveyNormClause) :=
  marks.reading.source.literalModel
    "统计调查表应当标明表号、制定机关、批准或者备案文号、有效期限等标志。"
    "仅核对第17条第1款。"
    [.art17p1FormMarksDuty]

@[legal_model] def art17p1Mapping : LegalModel.EnumerationMapping art17p1Model :=
  art17p1Model.mapSingleExplicit "统计调查表应当标明表号、制定机关、批准或者备案文号、有效期限等标志" [.art17p1FormMarksDuty]

@[norm_projection] def art17p1Projection : LegalModel.EnumerationProjection art17p1Model :=
  art17p1Mapping.statement .duty "统计调查表"
    (decode := art17p1Mapping.decodeExact
      "应当标明表号、制定机关、批准或者备案文号、有效期限等标志"
      "统计调查表应当标明表号、制定机关、批准或者备案文号、有效期限等标志")

@[legal_model] def art17p2RightModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 17 "2"
    "对未标明前款规定的标志或者超过有效期限的统计调查表，统计调查对象有权拒绝填报；").literalModel
    "对未标明法定标志或超过有效期限的统计调查表，调查对象有权拒绝填报。"
    "仅核对第17条第2款前分句。"
    [.art17p2RefuseFillRight]

@[legal_model] def art17p2RightMapping : LegalModel.EnumerationMapping art17p2RightModel :=
  art17p2RightModel.mapSingleExplicit "对未标明前款规定的标志或者超过有效期限的统计调查表，统计调查对象有权拒绝填报" [.art17p2RefuseFillRight]

@[norm_projection] def art17p2RightProjection : LegalModel.EnumerationProjection art17p2RightModel :=
  art17p2RightMapping.statement .right "统计调查对象"
    (decode := art17p2RightMapping.decodeExact
      "有权拒绝填报"
      "对未标明前款规定的标志或者超过有效期限的统计调查表，统计调查对象有权拒绝填报")
    (prerequisites := ["统计调查表未标明前款规定的标志或者超过有效期限"])

@[legal_model] def art17p2StopModel : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 17 "2"
    "县级以上人民政府统计机构应当依法责令停止有关统计调查活动。").literalModel
    "县级以上人民政府统计机构对涉案违规统计调查表应当依法责令停止有关统计调查活动。"
    "仅核对第17条第2款后分句。"
    [.art17p2OrderStopSurvey]

@[legal_model] def art17p2StopMapping : LegalModel.EnumerationMapping art17p2StopModel :=
  art17p2StopModel.mapSingleExplicit "县级以上人民政府统计机构应当依法责令停止有关统计调查活动" [.art17p2OrderStopSurvey]

@[norm_projection] def art17p2StopProjection : LegalModel.EnumerationProjection art17p2StopModel :=
  art17p2StopMapping.statement .duty "县级以上人民政府统计机构"
    (decode := art17p2StopMapping.decodeExact
      "应当依法责令停止有关统计调查活动"
      "县级以上人民政府统计机构应当依法责令停止有关统计调查活动")
    (prerequisites := ["统计调查表未标明前款规定的标志或者超过有效期限"])

@[legal_model] def art28p1Model : LegalModel (List SurveyNormClause) :=
  prohibitions.reading.source.literalModel
    "统计调查中获得的能够识别或推断单个调查对象身份的资料不得对外提供、泄露或用于统计以外目的。"
    "仅核对第28条第1款。"
    [.art28p1NoIdentifyDisclosureOrMisuse]

@[legal_model] def art28p1Mapping : LegalModel.EnumerationMapping art28p1Model :=
  art28p1Model.mapSingleExplicit "统计调查中获得的能够识别或者推断单个统计调查对象身份的资料，任何单位和个人不得对外提供、泄露，不得用于统计以外的目的"
  [.art28p1NoIdentifyDisclosureOrMisuse]

@[norm_projection] def art28p1Projection : LegalModel.EnumerationProjection art28p1Model :=
  art28p1Mapping.statement .prohibition "任何单位和个人"
    (decode := art28p1Mapping.decodeExact
      "对外提供、泄露统计调查中获得的能够识别或者推断单个统计调查对象身份的资料，或用于统计以外的目的"
      "统计调查中获得的能够识别或者推断单个统计调查对象身份的资料，任何单位和个人不得对外提供、泄露，不得用于统计以外的目的")

@[legal_model] def art40p1IntroModel : LegalModel (List SurveyNormClause) :=
  disciplineAndNotice.reading.source.literalModel
    "列明负责人有第40条第1款违法行为之一的，由任免机关、单位或者监察机关依法给予处分并由县级以上政府统计机构通报。"
    "仅核对第40条第1款主干句。"
    [.art40p1LeaderPenaltyIntro]

@[legal_model] def art40p1IntroMapping : LegalModel.EnumerationMapping art40p1IntroModel :=
  art40p1IntroModel.mapSingleExplicit "地方各级人民政府、县级以上人民政府统计机构或者有关部门、单位的负责人有下列行为之一的，由任免机关、单位或者监察机关依法给予处分，并由县级以上人民政府统计机构予以通报"
  [.art40p1LeaderPenaltyIntro]

@[norm_projection] def art40p1IntroProjection : LegalModel.EnumerationProjection art40p1IntroModel :=
  art40p1IntroMapping.statement .penalty "地方各级人民政府、县级以上人民政府统计机构或者有关部门、单位的负责人"
    (decode := art40p1IntroMapping.decodeExact
      "由任免机关、单位或者监察机关依法给予处分，并由县级以上人民政府统计机构予以通报"
      "地方各级人民政府、县级以上人民政府统计机构或者有关部门、单位的负责人有下列行为之一的，由任免机关、单位或者监察机关依法给予处分，并由县级以上人民政府统计机构予以通报")
    (prerequisites := ["有列举的统计违法行为之一"])

@[legal_model] def art40p1Item1Model : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 40 "1.1"
    "（一）自行修改统计资料、编造虚假统计数据的；").literalModel
    "第40条第1款第1项列明自行修改统计资料、编造虚假统计数据的违法行为。"
    "逐项覆盖第40条第1款第1项实质原文。"
    [.art40p1Item1ModifyOrFabricate]

@[legal_model] def art40p1Item1Mapping : LegalModel.EnumerationMapping art40p1Item1Model :=
  art40p1Item1Model.mapSingleExplicit "自行修改统计资料、编造虚假统计数据的" [.art40p1Item1ModifyOrFabricate]

@[legal_model] def art40p1Item2Model : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 40 "1.2"
    "（二）要求统计机构、统计人员或者其他机构、人员伪造、篡改统计资料的；").literalModel
    "第40条第1款第2项列明要求统计机构、统计人员或者其他机构、人员伪造、篡改统计资料的违法行为。"
    "逐项覆盖第40条第1款第2项实质原文。"
    [.art40p1Item2DirectFalsification]

@[legal_model] def art40p1Item2Mapping : LegalModel.EnumerationMapping art40p1Item2Model :=
  art40p1Item2Model.mapSingleExplicit "要求统计机构、统计人员或者其他机构、人员伪造、篡改统计资料的" [.art40p1Item2DirectFalsification]

@[legal_model] def art40p1Item3Model : LegalModel (List SurveyNormClause) :=
  interference.reading.source.literalModel
    "第40条第1款第3项列明明示、暗示下级单位及其人员或者统计调查对象填报虚假统计数据的违法行为。"
    "逐项覆盖第40条第1款第3项实质原文。"
    [.art40p1Item3InduceFalseReport]

@[legal_model] def art40p1Item3Mapping : LegalModel.EnumerationMapping art40p1Item3Model :=
  art40p1Item3Model.mapSingleExplicit "明示、暗示下级单位及其人员或者统计调查对象填报虚假统计数据的" [.art40p1Item3InduceFalseReport]

@[legal_model] def art40p1Item4Model : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 40 "1.4"
    "（四）对本地方、本部门、本单位发生的统计数据严重失实情况和严重统计违法行为失察的；").literalModel
    "第40条第1款第4项列明对本地方、本部门、本单位严重失实情况和严重统计违法行为失察的违法行为。"
    "逐项覆盖第40条第1款第4项实质原文。"
    [.art40p1Item4FailureToDetect]

@[legal_model] def art40p1Item4Mapping : LegalModel.EnumerationMapping art40p1Item4Model :=
  art40p1Item4Model.mapSingleExplicit "对本地方、本部门、本单位发生的统计数据严重失实情况和严重统计违法行为失察的" [.art40p1Item4FailureToDetect]

@[legal_model] def art40p1Item5Model : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 40 "1.5"
    "（五）有其他统计造假、弄虚作假行为的。").literalModel
    "第40条第1款第5项列明有其他统计造假、弄虚作假行为的情形。"
    "逐项覆盖第40条第1款第5项实质原文。"
    [.art40p1Item5OtherFraud]

@[legal_model] def art40p1Item5Mapping : LegalModel.EnumerationMapping art40p1Item5Model :=
  art40p1Item5Model.mapSingleExplicit "有其他统计造假、弄虚作假行为的" [.art40p1Item5OtherFraud]

@[legal_model] def art40p2Model : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 40 "2"
    "对依法履行职责或者拒绝、抵制统计违法行为的单位和个人打击报复的，依照前款规定给予处分和予以通报。").literalModel
    "对依法履职或拒绝抵制统计违法行为的单位和个人打击报复的，依照第40条第1款给予处分和通报。"
    "仅核对第40条第2款。"
    [.art40p2RetaliationPenalty]

@[legal_model] def art40p2Mapping : LegalModel.EnumerationMapping art40p2Model :=
  art40p2Model.mapSingleExplicit "对依法履行职责或者拒绝、抵制统计违法行为的单位和个人打击报复的，依照前款规定给予处分和予以通报" [.art40p2RetaliationPenalty]

@[norm_projection] def art40p2Projection : LegalModel.EnumerationProjection art40p2Model :=
  art40p2Mapping.statement .penalty "对依法履行职责或者拒绝、抵制统计违法行为的单位和个人打击报复的单位和个人"
    (decode := art40p2Mapping.decodeExact
      "依照前款规定给予处分和予以通报"
      "对依法履行职责或者拒绝、抵制统计违法行为的单位和个人打击报复的，依照前款规定给予处分和予以通报")
    (prerequisites := ["对依法履行职责或者拒绝、抵制统计违法行为的单位和个人打击报复"])

@[legal_model] def art42p1IntroModel : LegalModel (List SurveyNormClause) :=
  unitDiscipline.reading.source.literalModel
    "县级以上政府统计机构或者有关部门有列举行为之一的，对负有责任的领导人员和直接责任人员依法给予处分。"
    "仅核对第42条第1款主干句。"
    [.art42p1AgencyPenaltyIntro]

@[legal_model] def art42p1IntroMapping : LegalModel.EnumerationMapping art42p1IntroModel :=
  art42p1IntroModel.mapSingleExplicit "县级以上人民政府统计机构或者有关部门有下列行为之一的，对负有责任的领导人员和直接责任人员由任免机关或者监察机关依法给予处分"
  [.art42p1AgencyPenaltyIntro]

@[norm_projection] def art42p1IntroProjection : LegalModel.EnumerationProjection art42p1IntroModel :=
  art42p1IntroMapping.statement .penalty "县级以上人民政府统计机构或者有关部门"
    (decode := art42p1IntroMapping.decodeExact
      "对负有责任的领导人员和直接责任人员由任免机关或者监察机关依法给予处分"
      "县级以上人民政府统计机构或者有关部门有下列行为之一的，对负有责任的领导人员和直接责任人员由任免机关或者监察机关依法给予处分")
    (prerequisites := ["有列举的统计违法行为之一"])

@[legal_model] def art42p1Item1Model : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 42 "1.1"
    "（一）违法公布统计资料的；").literalModel
    "第42条第1款第1项列明违法公布统计资料的违法行为。"
    "逐项覆盖第42条第1款第1项实质原文。"
    [.art42p1Item1IllegalPublish]

@[legal_model] def art42p1Item1Mapping : LegalModel.EnumerationMapping art42p1Item1Model :=
  art42p1Item1Model.mapSingleExplicit "违法公布统计资料的" [.art42p1Item1IllegalPublish]

@[legal_model] def art42p1Item2Model : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 42 "1.2"
    "（二）泄露或者向他人非法提供统计调查对象的商业秘密、个人隐私、个人信息的；").literalModel
    "第42条第1款第2项列明泄露或者向他人非法提供商业秘密、个人隐私、个人信息的违法行为。"
    "逐项覆盖第42条第1款第2项实质原文。"
    [.art42p1Item2LeakSecretsOrPrivacy]

@[legal_model] def art42p1Item2Mapping : LegalModel.EnumerationMapping art42p1Item2Model :=
  art42p1Item2Model.mapSingleExplicit "泄露或者向他人非法提供统计调查对象的商业秘密、个人隐私、个人信息的" [.art42p1Item2LeakSecretsOrPrivacy]

@[legal_model] def art42p1Item3Model : LegalModel (List SurveyNormClause) :=
  disclosureGround.reading.source.literalModel
    "第42条第1款第3项列明对外提供、泄露可识别或推断单个调查对象身份资料的违法行为。"
    "逐项覆盖第42条第1款第3项实质原文。"
    [.art42p1Item3LeakIdentifiableData]

@[legal_model] def art42p1Item3Mapping : LegalModel.EnumerationMapping art42p1Item3Model :=
  art42p1Item3Model.mapSingleExplicit "对外提供、泄露在统计调查中获得的能够识别或者推断单个统计调查对象身份的资料的" [.art42p1Item3LeakIdentifiableData]

@[legal_model] def art42p1Item4Model : LegalModel (List SurveyNormClause) :=
  (nationalMakers.reading.source.atPosition 42 "1.4"
    "（四）违反国家有关规定，造成统计资料毁损、灭失的。").literalModel
    "第42条第1款第4项列明违反国家有关规定造成统计资料毁损、灭失的违法行为。"
    "逐项覆盖第42条第1款第4项实质原文。"
    [.art42p1Item4DestroyData]

@[legal_model] def art42p1Item4Mapping : LegalModel.EnumerationMapping art42p1Item4Model :=
  art42p1Item4Model.mapSingleExplicit "违反国家有关规定，造成统计资料毁损、灭失的" [.art42p1Item4DestroyData]

@[legal_model] def art42p2Model : LegalModel (List SurveyNormClause) :=
  staffDiscipline.reading.source.literalModel
    "统计人员有前款所列行为之一的，依法给予处分。"
    "仅核对第42条第2款。"
    [.art42p2StaffPenalty]

@[legal_model] def art42p2Mapping : LegalModel.EnumerationMapping art42p2Model :=
  art42p2Model.mapSingleExplicit "统计人员有前款所列行为之一的，依法给予处分" [.art42p2StaffPenalty]

@[norm_projection] def art42p2Projection : LegalModel.EnumerationProjection art42p2Model :=
  art42p2Mapping.statement .penalty "统计人员"
    (decode := art42p2Mapping.decodeExact
      "依法给予处分"
      "统计人员有前款所列行为之一的，依法给予处分")
    (prerequisites := ["有前款所列行为之一"])

end CnLaw.Semantics.Statistics.Survey
