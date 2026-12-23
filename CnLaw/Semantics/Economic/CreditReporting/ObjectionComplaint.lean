import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 征信异议与投诉
《征信业管理条例》（国务院令第631号，2013-03-15施行）第25、26、32条。
《征信投诉办理规程》（银发〔2024〕37号，2024-04-15施行）第11、16、18条。
仅比较适用上述文本的程序。版本、主体、管辖、程序状态和日数由外部核定。
-/

namespace CnLaw.Semantics.CreditReporting
open CnLaw CnLaw.Organization

/-- 针对同一单位，身份可以重合。两项主张分别指信息主体认为相关信息有误或遗漏、
认为该单位侵害自身合法权益。无需先证实错误或侵权。 -/
@[legal_model] structure Grounds where
  agency : FactStatus
  provider : FactStatus
  operator : FactStatus
  user : FactStatus
  allegesError : FactStatus
  allegesInjury : FactStatus
  deriving DecidableEq, Repr

/-- 两列分别指向该单位提异议、向有管辖权的人民银行分支机构投诉该单位。 -/
@[legal_model] structure Routes where
  objectTo : FactStatus
  complainAbout : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def routes : LegalModel (Grounds → Routes) :=
  ⟨{ source := ⟨⟨.pending "state-council-order-631" "征信业管理条例", "2013-03-15", 25, "1"⟩,
       "信息主体认为征信机构采集、保存、提供的信息存在错误、遗漏的，有权向征信机构或者信息提供者提出异议，要求更正。"⟩
     supporting := [
       ⟨⟨⟨.pending "state-council-order-631" "征信业管理条例", "2013-03-15", 26, "1"⟩,
         "信息主体认为征信机构或者信息提供者、信息使用者侵害其合法权益的，可以向所在地的国务院征信业监督管理部门派出机构投诉。"⟩,
         .relatedProvision, "投诉另看权益受侵害主张和被投诉人身份。"⟩,
       ⟨⟨⟨.pending "state-council-order-631" "征信业管理条例", "2013-03-15", 32, "1"⟩,
         "本条例第十四条、第十六条、第十七条、第十八条、第二十二条、第二十三条、第二十四条、第二十五条、第二十六条适用于金融信用信息基础数据库运行机构。"⟩,
         .relatedProvision, "两条均适用于金融信用信息基础数据库运行机构。"⟩]
     methods := [.literal, .systematic]
     conclusion := "单具信息使用者身份可成为被投诉人。投诉不以提出异议为前提。"
     scopeNote := "只核提出途径，不推定已收到、应受理或侵权成立。" },
   fun g =>
     let common := (g.agency.or g.provider).or g.operator
     ⟨common.and g.allegesError, (common.or g.user).and g.allegesInjury⟩⟩

/-- 已收到适格异议。日数计至核查处理完成。另核是否按规定标注过、
是否已将结果书面答复异议人，不以当前是否仍显示标注代替历史事实。 -/
@[legal_model] structure Objection where
  marked : FactStatus
  handlingDaysFromReceipt : Option Nat
  writtenResult : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def objectionSteps : LegalModel (Objection → FactStatus) :=
  ⟨{ source := routes.reading.source.atPosition 25 "2"
       "征信机构或者信息提供者收到异议，应当按照国务院征信业监督管理部门的规定对相关信息作出存在异议的标注，自收到异议之日起20日内进行核查和处理，并将结果书面答复异议人。"
     methods := [.literal]
     conclusion := "逐项核对标注、收到后20日内核查处理、书面答复结果。"
     scopeNote := "不判定异议答复的具体到期日。缺少完成日数时期限待核。" },
   fun o => o.marked.and ((match o.handlingDaysFromReceipt with
     | none => FactStatus.undetermined
     | some d => FactStatus.ofBool (decide (d ≤ 20))).and o.writtenResult)⟩

/-- 核查结论对应的法定义务。更正涉及信息提供者、征信机构双方。 -/
@[legal_model] structure FollowUp where
  correct : Bool
  cancelMark : Bool
  recordFindings : Bool
  recordObjection : Bool
  deriving DecidableEq, Repr

/-- 输入为核查对错误遗漏的认定。none 表示尚无可用结论，some .undetermined
专指已经核查仍不能确认。false 只表示这一分支未明示该要求。 -/
@[legal_model] def followUp : LegalModel (Option FactStatus → Option FollowUp) :=
  ⟨{ source := routes.reading.source.atPosition 25 "3"
       "经核查，确认相关信息确有错误、遗漏的，信息提供者、征信机构应当予以更正；确认不存在错误、遗漏的，应当取消异议标注；经核查仍不能确认的，对核查情况和异议内容应当予以记载。"
     methods := [.literal]
     conclusion := "核查后仍不能确认时须记载核查情况和异议内容。"
     scopeNote := "只列明本款要求，不判断实际是否履行。" },
   fun result => result.map fun
     | .established => ⟨true, false, false, false⟩
     | .negated => ⟨false, true, false, false⟩
     | .undetermined => ⟨false, false, true, true⟩⟩

/-- 各数值仅在对应行为已发生且日数已依法核定时给出。材料审查按本轮收件
（含收到补正材料）起算。后两项分别计至作出结论制作意见书、书面答复投诉人，
按受理起算且已扣除依法中止期间。及时核查处理另核。 -/
@[legal_model] structure Complaint where
  reviewWorkdaysFromMaterials : Option Nat
  accepted : FactStatus
  timelyHandling : FactStatus
  decisionDaysFromAcceptance : Option Nat
  replyDaysFromAcceptance : Option Nat
  deriving DecidableEq, Repr

/-- 受理未证实则不评价受理后各项。none 不表示逾期或免除义务。 -/
@[legal_model] structure Checks where
  reviewInTime : Option Bool
  handling : Option FactStatus
  decisionInTime : Option Bool
  replyInTime : Option Bool
  deriving DecidableEq, Repr

@[legal_model] def complaintSteps : LegalModel (Complaint → Checks) :=
  ⟨{ source := routes.reading.source.atPosition 26 "2"
       "受理投诉的机构应当及时进行核查和处理，自受理之日起30日内书面答复投诉人。"
     supporting := [
       ⟨⟨⟨.pending "pbc-yinfa-2024-37" "征信投诉办理规程", "2024-04-15", 11, "1"⟩,
         "中国人民银行分支机构应当自收到投诉材料之日起的10个工作日内进行材料审查，并分别按以下情况处理："⟩,
         .relatedProvision, "第十一条首句。第二项补正后重算，第三项以告知之日为受理之日。"⟩,
       ⟨⟨⟨.pending "pbc-yinfa-2024-37" "征信投诉办理规程", "2024-04-15", 16, "1"⟩,
         "中国人民银行分支机构应当自受理征信投诉之日起30日内作出处理结论，制作《征信投诉答复意见书》（附3）。"⟩,
         .relatedProvision, "制作意见书和书面答复分别取证。"⟩,
       ⟨⟨⟨.pending "pbc-yinfa-2024-37" "征信投诉办理规程", "2024-04-15", 18, "2"⟩,
         "决定中止处理的，应当告知投诉人并说明中止原因。中止期间不计入投诉办理期限。中止原因消除后，应当恢复投诉处理并告知投诉人。"⟩,
         .relatedProvision, "办理日数按依法扣除后的结果输入。"⟩]
     methods := [.literal, .systematic]
     conclusion := "材料审查按工作日核对，受理后分别核对及时处理、作出结论制书和书面答复。"
     scopeNote := "未受理时仍可核材料审查。受理后只核普通办理，终止、合并等特殊程序另核。"
     externalFacts := ["告知受理、各阶段行为、依法中止和恢复、法定计日结果。"] },
   fun c =>
     let review := c.reviewWorkdaysFromMaterials.map (fun d => decide (d ≤ 10))
     if c.accepted = .established then
       ⟨review, some c.timelyHandling, c.decisionDaysFromAcceptance.map (fun d => decide (d ≤ 30)),
        c.replyDaysFromAcceptance.map (fun d => decide (d ≤ 30))⟩
     else ⟨review, none, none, none⟩⟩

@[legal_auxiliary "三值析取的确证条件供两条途径共用"]
private theorem orEstablished (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem routes_iff (g : Grounds) :
    ((routes.expected g).objectTo = .established ↔
      ((g.agency = .established ∨ g.provider = .established) ∨ g.operator = .established) ∧
        g.allegesError = .established) ∧
    ((routes.expected g).complainAbout = .established ↔
      (((g.agency = .established ∨ g.provider = .established) ∨ g.operator = .established) ∨
        g.user = .established) ∧ g.allegesInjury = .established) := by
  simp [routes, FactStatus.and_eq_established_iff, orEstablished]

theorem userOnly (error injury : FactStatus) :
    routes.expected ⟨.negated, .negated, .negated, .established, error, injury⟩ =
      ⟨.negated, injury⟩ := by
  cases error <;> cases injury <;> rfl

theorem databaseOperator (a p u error injury : FactStatus) :
    routes.expected ⟨a, p, .established, u, error, injury⟩ = ⟨error, injury⟩ := by
  change Routes.mk ((((a.or p).or .established)).and error)
    ((((a.or p).or .established).or u).and injury) = _
  have h : (a.or p).or .established = .established := by cases a.or p <;> rfl
  rw [h]
  cases u <;> simp [FactStatus.or, FactStatus.established_and]

theorem objectionSteps_iff (o : Objection) :
    objectionSteps.expected o = .established ↔
      o.marked = .established ∧ (∃ d, o.handlingDaysFromReceipt = some d ∧ d ≤ 20) ∧
        o.writtenResult = .established := by
  cases o with
  | mk m days w =>
    cases days <;> simp [objectionSteps, FactStatus.and_eq_established_iff, FactStatus.ofBool]
    split <;> simp_all

theorem missingDate (m w : FactStatus) :
    objectionSteps.expected ⟨m, none, w⟩ ≠ .established := by
  simp [objectionSteps_iff]

theorem missingDate_status (m w : FactStatus) :
    objectionSteps.expected ⟨m, none, w⟩ =
      if m = .negated ∨ w = .negated then .negated else .undetermined := by
  cases m <;> cases w <;> decide

/-- 已按规定标注且按期处理时，书面答复事实未明则整体仍待核。 -/
theorem markedOnTime (d : Nat) (h : d ≤ 20) (w : FactStatus) :
    objectionSteps.expected ⟨.established, some d, w⟩ = w := by
  cases w <;> simp [objectionSteps, h, FactStatus.ofBool, FactStatus.and]

theorem handlingLate (m w : FactStatus) (d : Nat) (h : 20 < d) :
    objectionSteps.expected ⟨m, some d, w⟩ = .negated := by
  cases m <;> cases w <;> simp [objectionSteps, Nat.not_le.mpr h, FactStatus.ofBool, FactStatus.and]

/-- 尚无结论时不列义务，核查后仍不能确认时须同时记载两项。 -/
theorem followUp_cases :
    followUp.expected none = none ∧
    followUp.expected (some .established) = some ⟨true, false, false, false⟩ ∧
    followUp.expected (some .negated) = some ⟨false, true, false, false⟩ ∧
    followUp.expected (some .undetermined) = some ⟨false, false, true, true⟩ := by
  decide

theorem followUp_none_iff (r : Option FactStatus) :
    followUp.expected r = none ↔ r = none := by
  cases r with
  | none => decide
  | some s => cases s <;> decide

theorem recordFindings_iff (r : Option FactStatus) :
    (followUp.expected r).map FollowUp.recordFindings = some true ↔ r = some .undetermined := by
  cases r with
  | none => decide
  | some s => cases s <;> decide

theorem recordObjection_iff (r : Option FactStatus) :
    (followUp.expected r).map FollowUp.recordObjection = some true ↔ r = some .undetermined := by
  cases r with
  | none => decide
  | some s => cases s <;> decide

theorem dualRecord_iff (r : Option FactStatus) :
    (∃ duties, followUp.expected r = some duties ∧ duties.recordFindings = true ∧
      duties.recordObjection = true) ↔ r = some .undetermined := by
  cases r with
  | none => simp [followUp]
  | some s => cases s <;> simp [followUp]

theorem correction_iff (r : Option FactStatus) :
    (followUp.expected r).map FollowUp.correct = some true ↔ r = some .established := by
  cases r with
  | none => decide
  | some s => cases s <;> decide

theorem cancellation_iff (r : Option FactStatus) :
    (followUp.expected r).map FollowUp.cancelMark = some true ↔ r = some .negated := by
  cases r with
  | none => decide
  | some s => cases s <;> decide

theorem review_iff (c : Complaint) :
    (complaintSteps.expected c).reviewInTime = some true ↔
      ∃ d, c.reviewWorkdaysFromMaterials = some d ∧ d ≤ 10 := by
  rcases c with ⟨days, a, t, d, r⟩
  cases a <;> cases days <;> simp [complaintSteps]

theorem noAcceptance (c : Complaint) (h : c.accepted ≠ .established) :
    (complaintSteps.expected c).handling = none ∧
    (complaintSteps.expected c).decisionInTime = none ∧
    (complaintSteps.expected c).replyInTime = none := by
  simp [complaintSteps, h]

theorem reply_iff (c : Complaint) :
    (complaintSteps.expected c).replyInTime = some true ↔
      c.accepted = .established ∧ ∃ d, c.replyDaysFromAcceptance = some d ∧ d ≤ 30 := by
  rcases c with ⟨days, a, t, d, r⟩
  cases a <;> cases r <;> simp [complaintSteps]

theorem decision_iff (c : Complaint) :
    (complaintSteps.expected c).decisionInTime = some true ↔
      c.accepted = .established ∧ ∃ d, c.decisionDaysFromAcceptance = some d ∧ d ≤ 30 := by
  rcases c with ⟨days, a, t, d, r⟩
  cases a <;> cases d <;> simp [complaintSteps]

theorem reviewOutcomes (c : Complaint) :
    ((complaintSteps.expected c).reviewInTime = none ↔ c.reviewWorkdaysFromMaterials = none) ∧
    ((complaintSteps.expected c).reviewInTime = some false ↔
      ∃ d, c.reviewWorkdaysFromMaterials = some d ∧ 10 < d) := by
  rcases c with ⟨days, a, t, d, r⟩
  cases a <;> cases days <;> simp [complaintSteps]

theorem handlingAfterAcceptance (c : Complaint) (h : c.accepted = .established) :
    (complaintSteps.expected c).handling = some c.timelyHandling := by
  simp [complaintSteps, h]

theorem decisionOutcomes (c : Complaint) (h : c.accepted = .established) :
    ((complaintSteps.expected c).decisionInTime = none ↔ c.decisionDaysFromAcceptance = none) ∧
    ((complaintSteps.expected c).decisionInTime = some false ↔
      ∃ d, c.decisionDaysFromAcceptance = some d ∧ 30 < d) := by
  simp only [complaintSteps, h, ↓reduceIte]
  cases c.decisionDaysFromAcceptance <;> simp

theorem replyOutcomes (c : Complaint) (h : c.accepted = .established) :
    ((complaintSteps.expected c).replyInTime = none ↔ c.replyDaysFromAcceptance = none) ∧
    ((complaintSteps.expected c).replyInTime = some false ↔
      ∃ d, c.replyDaysFromAcceptance = some d ∧ 30 < d) := by
  simp only [complaintSteps, h, ↓reduceIte]
  cases c.replyDaysFromAcceptance <;> simp

theorem objectionEdges :
    objectionSteps.expected ⟨.established, some 20, .established⟩ = .established ∧
    objectionSteps.expected ⟨.established, some 21, .established⟩ = .negated ∧
    objectionSteps.expected ⟨.established, some 20, .negated⟩ = .negated ∧
    objectionSteps.expected ⟨.undetermined, some 20, .established⟩ = .undetermined := by decide

theorem complaintEdges :
    complaintSteps.expected ⟨some 10, .established, .undetermined, some 30, some 31⟩ =
      ⟨some true, some .undetermined, some true, some false⟩ ∧
    complaintSteps.expected ⟨some 11, .established, .established, some 29, some 30⟩ =
      ⟨some false, some .established, some true, some true⟩ ∧
    complaintSteps.expected ⟨some 2, .established, .established, some 28, some 29⟩ =
      ⟨some true, some .established, some true, some true⟩ := by decide

end CnLaw.Semantics.CreditReporting
