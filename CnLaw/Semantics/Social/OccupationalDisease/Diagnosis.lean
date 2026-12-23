import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国职业病防治法》诊断、调查、鉴定与疑似病人保护
2018-12-29 修正施行文本，第44、46、47、48、52、55条节录。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202509/t20250902_4189399.html

同一劳动者、同一次程序，逐个法定主体核查。事实未核定时保留三值。
期间只比较已依法折算的日数，不从自然日期推算。否定某项触发条件不授予相反权限。
-/

namespace CnLaw.Semantics.Social.OccupationalDisease.Diagnosis
open CnLaw CnLaw.Organization

/-- 同一家候选机构可以同时满足多个地点条件。 -/
@[legal_model, legal_non_action] inductive Place where
  | employer | registration | habitual
  deriving DecidableEq, Repr

@[legal_model] def places : LegalModel (List Place) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 44, "1"⟩,
        "用人单位所在地、本人户籍所在地或者经常居住地"⟩
     methods := [.literal]
     conclusion := "分别按用人单位、劳动者户籍和经常居住地定位。"
     scopeNote := "仅列地点，不认定机构资格。" },
   [.employer, .registration, .habitual]⟩

@[legal_model] def placeTerms : LegalModel.EnumerationMapping places :=
  { entries := [("用人单位所在地", [.employer]), ("本人户籍所在地", [.registration]),
                ("经常居住地", [.habitual])] }

@[legal_model] def venue : LegalModel (FactStatus → (Place → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 44, "1"⟩,
        "劳动者可以在用人单位所在地、本人户籍所在地或者经常居住地依法承担职业病诊断的医疗卫生机构进行职业病诊断。"⟩
     methods := [.literal]
     conclusion := "三地择一，均须是依法承担诊断的医疗卫生机构。"
     scopeNote := "只核选择地点与资格，不能据此确定鉴定管辖。"
     externalFacts := ["候选机构依法承担职业病诊断的资格及其与各地点的对应关系。"] },
   fun eligible atPlace =>
     eligible.and ((places.expected.map atPlace).foldr FactStatus.or .negated)⟩

theorem venue_iff (q : FactStatus) (p : Place → FactStatus) :
    venue.expected q p = .established ↔ q = .established ∧
      (p .employer = .established ∨ p .registration = .established ∨ p .habitual = .established) := by
  change q.and ((p .employer).or ((p .registration).or ((p .habitual).or .negated))) = _ ↔ _
  rw [FactStatus.and_eq_established_iff]
  apply and_congr_right
  intro _
  generalize p .employer = a
  generalize p .registration = b
  generalize p .habitual = c
  cases a <;> cases b <;> cases c <;> decide

/-- 第一项为应作肯定诊断的明文条件，第二项核实是否已有该义务而未作肯定诊断。
否定证据存在时不反推必须作否定诊断。 -/
@[legal_model] def diagnosis : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 46, "2"⟩,
        "没有证据否定职业病危害因素与病人临床表现之间的必然联系的，应当诊断为职业病。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_015", "2018-12-29", 46, "1"⟩,
        "职业病诊断，应当综合分析下列因素："⟩, .relatedProvision, "综合分析义务独立存在。"⟩]
     conclusion := "须查清没有否定必然联系的证据。证据状态未知时不能推定没有。"
     scopeNote := "限职业病诊断，职业病危害因素与临床表现的必然联系由专业判断核查。"
     externalFacts := ["有无否定该必然联系的证据、是否已诊断为职业病。"] },
   fun contrary positive => (contrary.not, contrary.not.and positive.not)⟩

theorem diagnosis_outstanding (c p : FactStatus) :
    (diagnosis.expected c p).2 = .established ↔ c = .negated ∧ p = .negated := by
  cases c <;> cases p <;> decide

theorem unknown_evidence (p : FactStatus) :
    (diagnosis.expected .undetermined p).1 = .undetermined ∧
    (diagnosis.expected .undetermined p).2 ≠ .established := by
  cases p <;> decide

/-- 诊断证明书的签署和机构手续独立核查。 -/
@[legal_model] def certificate :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 46, "3"⟩,
        "职业病诊断证明书应当由参与诊断的取得职业病诊断资格的执业医师签署，并经承担职业病诊断的医疗卫生机构审核盖章。"⟩
     methods := [.literal]
     conclusion := "签署执业医师须参与诊断且取得诊断资格，承担机构还须审核、盖章。"
     scopeNote := "只核所查执业医师和承担机构的手续，不判断签署人数或实体结论。"
     externalFacts := ["同一执业医师的参与、资格、签署和承担机构的审核、盖章。"] },
   fun joined qualified signed reviewed sealedDoc =>
     (joined.and qualified).and (signed.and (reviewed.and sealedDoc))⟩

theorem certificate_iff (j q s r stamp : FactStatus) :
    certificate.expected j q s r stamp = .established ↔
      (j = .established ∧ q = .established) ∧ s = .established ∧
      r = .established ∧ stamp = .established := by
  simp only [certificate, FactStatus.and_eq_established_iff]

/-- 比较已核定的计入日数与含本数的上限，未能核定时不作逾期判断。 -/
@[legal_auxiliary "两个程序共用的可选自然数上限比较"] def withinDays
    (limit : Nat) (days : Option Nat) : FactStatus :=
  match days with
  | none => .undetermined
  | some n => .ofBool (decide (n ≤ limit))

/-- 第一项是需要了解危害因素时可自行调查，第二项是向卫生行政部门提出后
该部门的组织义务，第三项是该义务已触发且已组织的调查符合时限。 -/
@[legal_model] def siteInquiry :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 47, "2"⟩,
        "职业病诊断、鉴定机构需要了解工作场所职业病危害因素情况时，可以对工作场所进行现场调查，也可以向卫生行政部门提出，卫生行政部门应当在十日内组织现场调查。"⟩
     methods := [.literal]
     conclusion := "自行调查可选。需要了解情况并向部门提出才触发其组织义务，十日内含本数。"
     scopeNote := "限职业病诊断、鉴定机构及相应卫生行政部门。核组织时间，不核完成时间。"
     externalFacts := ["了解工作场所危害因素的需要、是否已向部门提出、从提出至组织依法计入的日数。"] },
   fun need requested days =>
     let duty := need.and requested
     (need, duty, duty.and (withinDays 10 days))⟩

theorem organization_iff (n r : FactStatus) (d : Option Nat) :
    (siteInquiry.expected n r d).2.1 = .established ↔ n = .established ∧ r = .established :=
  FactStatus.and_eq_established_iff n r

/-- 同一批资料可能先已提供并被质疑，后来单位解散。两条路径不互斥。 -/
@[legal_model] def referral :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 48, "2"⟩,
        "劳动者对用人单位提供的工作场所职业病危害因素检测结果等资料有异议，或者因劳动者的用人单位解散、破产，无用人单位提供上述资料的，诊断、鉴定机构应当提请卫生行政部门进行调查，卫生行政部门应当自接到申请之日起三十日内对存在异议的资料或者工作场所职业病危害因素情况作出判定"⟩
     methods := [.literal]
     conclusion := "劳动者对已提供资料有异议即须提请。另一路要求因解散或破产而无单位提供。接到申请后判定的三十日上限含本数。"
     scopeNote := "只核诊断、鉴定机构的提请义务和卫生行政部门收到相应申请后的判定义务。"
     externalFacts := ["劳动者对所供检测结果等资料有异议、分别因解散、破产无单位提供、部门收到该项申请、自收到至判定依法计入的日数。"] },
   fun disputed dissolution bankruptcy received days =>
     (disputed.or (dissolution.or bankruptcy), received, received.and (withinDays 30 days))⟩

theorem referral_iff (o d b r : FactStatus) (days : Option Nat) :
    (referral.expected o d b r days).1 = .established ↔
      o = .established ∨ d = .established ∨ b = .established := by
  change o.or (d.or b) = _ ↔ _
  cases o <;> cases d <;> cases b <;> decide

theorem disputed_before_receipt (d b : FactStatus) (days : Option Nat) :
    referral.expected .established d b .negated days = (.established, .negated, .negated) := by
  cases d <;> cases b <;> rfl

/-- 因解散而无人提供资料触发调查，不能替代对否定证据的独立核定。 -/
theorem referral_not_diagnosis (r p : FactStatus) (days : Option Nat) :
    (referral.expected .negated .established .negated r days).1 = .established ∧
    (diagnosis.expected .undetermined p).1 = .undetermined ∧
    (diagnosis.expected .negated p).1 = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-- 两项均已触发时，同一个计入日数分别对照两种行为的上限。 -/
theorem distinct_limits (o d b : FactStatus) (n : Nat) :
    ((siteInquiry.expected .established .established (some n)).2.2 = .established ↔ n ≤ 10) ∧
    ((referral.expected o d b .established (some n)).2.2 = .established ↔ n ≤ 30) := by
  by_cases h : n ≤ 10 <;> by_cases k : n ≤ 30 <;>
    simp [siteInquiry, referral, withinDays, h, k, FactStatus.ofBool, FactStatus.established_and]

theorem missing_days (o d b : FactStatus) :
    (siteInquiry.expected .established .established none).2 = (.established, .undetermined) ∧
    (referral.expected o d b .established none).2 = (.established, .undetermined) := by
  exact ⟨rfl, rfl⟩

example : [9, 10, 11].map (fun n =>
    (siteInquiry.expected .established .established (some n)).2.2) =
    [.established, .established, .negated] := by decide

example : [29, 30, 31].map (fun n =>
    (referral.expected .established .negated .negated .established (some n)).2.2) =
    [.established, .established, .negated] := by decide

/-- 首次申请的地域与组织鉴定的层级分别核对。申请资格本身不能替代实际申请。 -/
@[legal_model] def firstReview :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 52, "1"⟩,
        "当事人对职业病诊断有异议的，可以向作出诊断的医疗卫生机构所在地地方人民政府卫生行政部门申请鉴定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_015", "2018-12-29", 52, "2"⟩,
        "职业病诊断争议由设区的市级以上地方人民政府卫生行政部门根据当事人的申请，组织职业病诊断鉴定委员会进行鉴定。"⟩, .relatedProvision, "组织鉴定须根据申请，组织部门另有层级要求。"⟩]
     conclusion := "诊断异议的申请指向诊断机构所在地，组织鉴定另核实际申请及设区的市级以上层级。"
     scopeNote := "分别核申请地域条件和当地卫生行政部门组织委员会的条件。未判断受理、移送或期限。"
     externalFacts := ["当事人的诊断异议、部门是否在诊断机构所在地、实际申请、当地部门层级。"] },
   fun objection localDept applied level =>
     let route := objection.and localDept
     (route, route.and (applied.and level))⟩

theorem organize_review_iff (o l a h : FactStatus) :
    (firstReview.expected o l a h).2 = .established ↔
      (o = .established ∧ l = .established) ∧ a = .established ∧ h = .established := by
  simp only [firstReview, FactStatus.and_eq_established_iff]

theorem objection_alone (level : FactStatus) :
    firstReview.expected .established .established .negated level = (.established, .negated) := by
  cases level <;> rfl

/-- 按各类行政区核查拟申请再鉴定的去向，允许同时核查多个去向。 -/
@[legal_model, legal_non_action] inductive Region where
  | province | autonomousRegion | municipality
  deriving DecidableEq, Repr

@[legal_model] def regions : LegalModel (List Region) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 52, "3"⟩,
        "省、自治区、直辖市"⟩
     methods := [.literal]
     conclusion := "三类省级行政区分别列出。"
     scopeNote := "只列行政区类别，不登记具体机关。" },
   [.province, .autonomousRegion, .municipality]⟩

@[legal_model] def regionTerms : LegalModel.EnumerationMapping regions :=
  { entries := [("省", [.province]), ("自治区", [.autonomousRegion]), ("直辖市", [.municipality])] }

/-- 不服针对所查结论。若结论本身不存在而称不服，保留未决。 -/
@[legal_model] def furtherReview :
    LegalModel (FactStatus → FactStatus → FactStatus → (Region → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 52, "3"⟩,
        "当事人对设区的市级职业病诊断鉴定委员会的鉴定结论不服的，可以向省、自治区、直辖市人民政府卫生行政部门申请再鉴定。"⟩
     methods := [.literal]
     conclusion := "不服的对象须为设区的市级委员会的鉴定结论，再鉴定向所列省级卫生行政部门申请。"
     scopeNote := "只核再鉴定对象与去向，不由诊断异议推定不服鉴定。不核期间及最终性。"
     externalFacts := ["是否已有鉴定结论、是否为设区的市级委员会所作、当事人是否不服、拟投递的卫生行政部门中是否有属于相应省级类别者。"] },
   fun result municipal opposed target =>
     if result = .negated then
       if opposed = .negated ∧ municipal = .negated then .negated else .undetermined
     else (result.and municipal).and
       (opposed.and ((regions.expected.map target).foldr FactStatus.or .negated))⟩

theorem no_leap (target : Region → FactStatus) :
    furtherReview.expected .negated .negated .negated target = .negated ∧
    furtherReview.expected .negated .negated .established target = .undetermined := by
  exact ⟨rfl, rfl⟩

theorem municipal_required (m o : FactStatus) (t : Region → FactStatus) :
    furtherReview.expected .established m o t = .established ↔
      m = .established ∧ o = .established ∧
      (t .province = .established ∨ t .autonomousRegion = .established ∨
       t .municipality = .established) := by
  change (FactStatus.established.and m).and
    (o.and ((t .province).or ((t .autonomousRegion).or ((t .municipality).or .negated)))) = _ ↔ _
  simp only [FactStatus.established_and, FactStatus.and_eq_established_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  generalize t .province = a
  generalize t .autonomousRegion = b
  generalize t .municipality = c
  cases a <;> cases b <;> cases c <;> decide

/-- 疑似病人的保护期。两种期间可以重叠。 -/
@[legal_model, legal_non_action] inductive Period where
  | diagnosis | observation
  deriving DecidableEq, Repr

@[legal_model] def periods : LegalModel (List Period) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 55, "2"⟩,
        "诊断或者医学观察期间"⟩
     methods := [.literal]
     conclusion := "任一期间均纳入保护。"
     scopeNote := "仅指疑似职业病病人。" },
   [.diagnosis, .observation]⟩

@[legal_model] def periodTerms : LegalModel.EnumerationMapping periods :=
  { entries := [("诊断", [.diagnosis]), ("医学观察", [.observation])] }

/-- 分别输出禁令触发和用人单位所涉解除或终止行为命中禁令的状态。 -/
@[legal_model] def protection :
    LegalModel (FactStatus → (Period → FactStatus) → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 55, "2"⟩,
        "在疑似职业病病人诊断或者医学观察期间，不得解除或者终止与其订立的劳动合同。"⟩
     methods := [.literal]
     conclusion := "疑似病人在诊断或医学观察期间均受保护，解除与终止分别足以触及禁令。"
     scopeNote := "限与该病人订约的用人单位。未触发不表示其他条文允许解约。"
     externalFacts := ["疑似身份、各期间、用人单位解除或终止该劳动合同的事实。"] },
   fun suspected active rescind terminate =>
     let bar := suspected.and ((periods.expected.map active).foldr FactStatus.or .negated)
     (bar, bar.and (rescind.or terminate))⟩

theorem bar_iff (s : FactStatus) (p : Period → FactStatus) (r t : FactStatus) :
    (protection.expected s p r t).1 = .established ↔ s = .established ∧
      (p .diagnosis = .established ∨ p .observation = .established) := by
  change s.and ((p .diagnosis).or ((p .observation).or .negated)) = _ ↔ _
  rw [FactStatus.and_eq_established_iff]
  apply and_congr_right
  intro _
  generalize p .diagnosis = a
  generalize p .observation = b
  cases a <;> cases b <;> decide

theorem prohibited_acts (s : FactStatus) (p : Period → FactStatus) (r t : FactStatus) :
    (protection.expected s p r t).2 = .established ↔
      (s = .established ∧ (p .diagnosis = .established ∨ p .observation = .established)) ∧
      (r = .established ∨ t = .established) := by
  change (protection.expected s p r t).1.and (r.or t) = _ ↔ _
  rw [FactStatus.and_eq_established_iff, bar_iff]
  apply and_congr_right
  intro _
  cases r <;> cases t <;> decide

-- 同一条款有多处节录，分别锁定主引和辅引的条款定位，防止相邻条号误植。
example :
    [places.reading.source, venue.reading.source, diagnosis.reading.source,
     certificate.reading.source, siteInquiry.reading.source, referral.reading.source,
     firstReview.reading.source, regions.reading.source, furtherReview.reading.source,
     periods.reading.source, protection.reading.source].map
       (fun s => (s.provision.article, s.provision.paragraph)) =
    [(44,"1"), (44,"1"), (46,"2"), (46,"3"), (47,"2"), (48,"2"),
     (52,"1"), (52,"3"), (52,"3"), (55,"2"), (55,"2")] := by decide

example :
    (diagnosis.reading.supporting ++ firstReview.reading.supporting).map
      (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
    [(46,"1"), (52,"2")] := by decide

/-! ## 法条规范条款对照模型与独立投影（第44、46、47、48、52、55条） -/

/-- 第44、46、47、48、52、55条完整规范条款与列举要素（用于独立规范核验与全条文覆盖）。 -/
@[legal_model, legal_non_action] inductive DiagnosisNormClause where
  | art44p1VenueChoice
  | art46p1ComprehensiveIntro
  | art46p1ItemHistory
  | art46p1ItemExposure
  | art46p1ItemClinical
  | art46p2NoContraryEvidenceDiagnosis
  | art46p3PhysicianSignature
  | art46p3InstitutionSeal
  | art47p1EmployerProvideMaterials
  | art47p1HealthDeptSupervise
  | art47p1WorkerOthersProvide
  | art47p2InstitutionSiteInquiry
  | art47p2HealthDeptOrganize10d
  | art47p2EmployerNoObstruction
  | art48p1AlternativeEvidenceDiagnosis
  | art48p2InstitutionRequestInvestigation
  | art48p2HealthDeptDetermine30d
  | art48p2RelevantDeptCooperate
  | art52p1ApplyFirstAppraisal
  | art52p2MunicipalOrganizeAppraisal
  | art52p3ApplyProvincialReappraisal
  | art55p1NotifySuspectedPatient
  | art55p2ArrangeDiagnosis
  | art55p2NoContractTermination
  | art55p3EmployerBearCost
  deriving DecidableEq, Repr

/-! ### 第44条 -/

@[legal_model] def art44p1Norm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 44, "1"⟩,
    "劳动者可以在用人单位所在地、本人户籍所在地或者经常居住地依法承担职业病诊断的医疗卫生机构进行职业病诊断。"⟩
    "劳动者可在三类法定地点的依法承担职业病诊断医疗卫生机构进行职业病诊断。"
    "限第44条第1款完整条款规范对照。"
    [.art44p1VenueChoice]

@[legal_model] def art44p1NormMap : LegalModel.EnumerationMapping art44p1Norm :=
  art44p1Norm.mapSingleExplicit
    "劳动者可以在用人单位所在地、本人户籍所在地或者经常居住地依法承担职业病诊断的医疗卫生机构进行职业病诊断。"
    [.art44p1VenueChoice]

@[norm_projection] def art44p1NormProjection : LegalModel.EnumerationProjection art44p1Norm :=
  art44p1NormMap.statement .permission "劳动者"
    (decode := art44p1NormMap.decodeWrapped "劳动者可以" "。")

/-! ### 第46条 -/

@[legal_model] def art46p1IntroNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 46, "1"⟩, "职业病诊断，应当综合分析下列因素："⟩
    "职业病诊断应当综合分析法定三项因素。"
    "限第46条第1款统领规范对照；具体三项因素见 art46p1ItemsNorm。"
    [.art46p1ComprehensiveIntro]

@[legal_model] def art46p1IntroNormMap : LegalModel.EnumerationMapping art46p1IntroNorm :=
  art46p1IntroNorm.mapSingleExplicit "职业病诊断，应当综合分析下列因素：" [.art46p1ComprehensiveIntro]

@[norm_projection] def art46p1IntroNormProjection :
    LegalModel.EnumerationProjection art46p1IntroNorm :=
  art46p1IntroNormMap.statement .procedure "职业病诊断机构"
    (decode := art46p1IntroNormMap.decodeExact
      "综合分析病人的职业史、职业病危害接触史和工作场所职业病危害因素情况、临床表现以及辅助检查结果等因素"
      "职业病诊断，应当综合分析下列因素：")
    (prerequisites := ["职业病诊断"])

@[legal_model] def art46p1ItemsNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 46, "1"⟩,
    "职业病诊断，应当综合分析下列因素：\n（一）病人的职业史；\n（二）职业病危害接触史和工作场所职业病危害因素情况；\n（三）临床表现以及辅助检查结果等。"⟩
    "职业病诊断综合分析法定三项因素：病人职业史、接触史及危害因素情况、临床表现及辅助检查结果。"
    "限第46条第1款三项列举覆盖。"
    [.art46p1ItemHistory, .art46p1ItemExposure, .art46p1ItemClinical]

@[legal_model] def art46p1ItemsNormMap : LegalModel.EnumerationMapping art46p1ItemsNorm :=
  art46p1ItemsNorm.mapAtoms
    [("（一）病人的职业史；", .art46p1ItemHistory),
     ("（二）职业病危害接触史和工作场所职业病危害因素情况；", .art46p1ItemExposure),
     ("（三）临床表现以及辅助检查结果等。", .art46p1ItemClinical)]

@[legal_model] def art46p2Norm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 46, "2"⟩,
    "没有证据否定职业病危害因素与病人临床表现之间的必然联系的，应当诊断为职业病。"⟩
    "没有证据否定职业病危害因素与病人临床表现之间必然联系的，应当诊断为职业病。"
    "限第46条第2款完整条款规范对照。"
    [.art46p2NoContraryEvidenceDiagnosis]

@[legal_model] def art46p2NormMap : LegalModel.EnumerationMapping art46p2Norm :=
  art46p2Norm.mapSingleExplicit
    "没有证据否定职业病危害因素与病人临床表现之间的必然联系的，应当诊断为职业病。"
    [.art46p2NoContraryEvidenceDiagnosis]

@[norm_projection] def art46p2NormProjection : LegalModel.EnumerationProjection art46p2Norm :=
  art46p2NormMap.statement .duty "职业病诊断机构"
    (decode := art46p2NormMap.decodeWrapped
      "没有证据否定职业病危害因素与病人临床表现之间的必然联系的，应当" "。")
    (prerequisites := ["没有证据否定职业病危害因素与病人临床表现之间的必然联系"])

@[legal_model] def art46p3PhysicianNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 46, "3"⟩,
    "职业病诊断证明书应当由参与诊断的取得职业病诊断资格的执业医师签署，"⟩
    "职业病诊断证明书应当由参与诊断的取得职业病诊断资格的执业医师签署。"
    "限第46条第3款医师签署程序规范对照。"
    [.art46p3PhysicianSignature]

@[legal_model] def art46p3PhysicianNormMap : LegalModel.EnumerationMapping art46p3PhysicianNorm :=
  art46p3PhysicianNorm.mapSingleExplicit
    "职业病诊断证明书应当由参与诊断的取得职业病诊断资格的执业医师签署，"
    [.art46p3PhysicianSignature]

@[norm_projection] def art46p3PhysicianNormProjection :
    LegalModel.EnumerationProjection art46p3PhysicianNorm :=
  art46p3PhysicianNormMap.statement .procedure "参与诊断的取得职业病诊断资格的执业医师"
    (decode := art46p3PhysicianNormMap.decodeExact
      "签署职业病诊断证明书"
      "职业病诊断证明书应当由参与诊断的取得职业病诊断资格的执业医师签署，")

@[legal_model] def art46p3InstitutionNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 46, "3"⟩, "并经承担职业病诊断的医疗卫生机构审核盖章。"⟩
    "职业病诊断证明书应当经承担职业病诊断的医疗卫生机构审核盖章。"
    "限第46条第3款机构审核盖章程序规范对照。"
    [.art46p3InstitutionSeal]

@[legal_model] def art46p3InstitutionNormMap :
    LegalModel.EnumerationMapping art46p3InstitutionNorm :=
  art46p3InstitutionNorm.mapSingleExplicit "并经承担职业病诊断的医疗卫生机构审核盖章。" [.art46p3InstitutionSeal]

@[norm_projection] def art46p3InstitutionNormProjection :
    LegalModel.EnumerationProjection art46p3InstitutionNorm :=
  art46p3InstitutionNormMap.statement .procedure "承担职业病诊断的医疗卫生机构"
    (decode := art46p3InstitutionNormMap.decodeExact
      "审核盖章职业病诊断证明书"
      "并经承担职业病诊断的医疗卫生机构审核盖章。")

/-! ### 第47条 -/

@[legal_model] def art47p1EmployerNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 47, "1"⟩,
    "用人单位应当如实提供职业病诊断、鉴定所需的劳动者职业史和职业病危害接触史、工作场所职业病危害因素检测结果等资料；"⟩
    "用人单位应当如实提供职业病诊断、鉴定所需职业史、接触史与检测结果等资料。"
    "限第47条第1款用人单位资料提供义务。"
    [.art47p1EmployerProvideMaterials]

@[legal_model] def art47p1EmployerNormMap : LegalModel.EnumerationMapping art47p1EmployerNorm :=
  art47p1EmployerNorm.mapSingleExplicit
    "用人单位应当如实提供职业病诊断、鉴定所需的劳动者职业史和职业病危害接触史、工作场所职业病危害因素检测结果等资料；"
    [.art47p1EmployerProvideMaterials]

@[norm_projection] def art47p1EmployerNormProjection :
    LegalModel.EnumerationProjection art47p1EmployerNorm :=
  art47p1EmployerNormMap.statement .duty "用人单位"
    (decode := art47p1EmployerNormMap.decodeWrapped "用人单位应当" "；")

@[legal_model] def art47p1HealthDeptNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 47, "1"⟩, "卫生行政部门应当监督检查和督促用人单位提供上述资料；"⟩
    "卫生行政部门应当监督检查和督促用人单位提供职业病诊断、鉴定所需资料。"
    "限第47条第1款卫生行政部门监督督促义务。"
    [.art47p1HealthDeptSupervise]

@[legal_model] def art47p1HealthDeptNormMap : LegalModel.EnumerationMapping art47p1HealthDeptNorm :=
  art47p1HealthDeptNorm.mapSingleExplicit "卫生行政部门应当监督检查和督促用人单位提供上述资料；" [.art47p1HealthDeptSupervise]

@[norm_projection] def art47p1HealthDeptNormProjection :
    LegalModel.EnumerationProjection art47p1HealthDeptNorm :=
  art47p1HealthDeptNormMap.statement .duty "卫生行政部门"
    (decode := art47p1HealthDeptNormMap.decodeWrapped "卫生行政部门应当" "；")

@[legal_model] def art47p1WorkerOthersNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 47, "1"⟩, "劳动者和有关机构也应当提供与职业病诊断、鉴定有关的资料。"⟩
    "劳动者和有关机构也应当提供与职业病诊断、鉴定有关的资料。"
    "限第47条第1款劳动者和有关机构资料提供义务。"
    [.art47p1WorkerOthersProvide]

@[legal_model] def art47p1WorkerOthersNormMap :
    LegalModel.EnumerationMapping art47p1WorkerOthersNorm :=
  art47p1WorkerOthersNorm.mapSingleExplicit "劳动者和有关机构也应当提供与职业病诊断、鉴定有关的资料。" [.art47p1WorkerOthersProvide]

@[norm_projection] def art47p1WorkerOthersNormProjection :
    LegalModel.EnumerationProjection art47p1WorkerOthersNorm :=
  art47p1WorkerOthersNormMap.statement .duty "劳动者和有关机构"
    (decode := art47p1WorkerOthersNormMap.decodeWrapped "劳动者和有关机构也应当" "。")

@[legal_model] def art47p2InstitutionNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 47, "2"⟩,
    "职业病诊断、鉴定机构需要了解工作场所职业病危害因素情况时，可以对工作场所进行现场调查，也可以向卫生行政部门提出，"⟩
    "职业病诊断、鉴定机构需要了解工作场所危害因素情况时，可自行现场调查或向卫生行政部门提出。"
    "限第47条第2款机构现场调查权与提请权。"
    [.art47p2InstitutionSiteInquiry]

@[legal_model] def art47p2InstitutionNormMap :
    LegalModel.EnumerationMapping art47p2InstitutionNorm :=
  art47p2InstitutionNorm.mapSingleExplicit
    "职业病诊断、鉴定机构需要了解工作场所职业病危害因素情况时，可以对工作场所进行现场调查，也可以向卫生行政部门提出，"
    [.art47p2InstitutionSiteInquiry]

@[norm_projection] def art47p2InstitutionNormProjection :
    LegalModel.EnumerationProjection art47p2InstitutionNorm :=
  art47p2InstitutionNormMap.statement .permission "职业病诊断、鉴定机构"
    (decode := art47p2InstitutionNormMap.decodeExact
      "对工作场所进行现场调查，或者向卫生行政部门提出"
      "职业病诊断、鉴定机构需要了解工作场所职业病危害因素情况时，可以对工作场所进行现场调查，也可以向卫生行政部门提出，")
    (prerequisites := ["需要了解工作场所职业病危害因素情况"])

@[legal_model] def art47p2HealthDeptNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 47, "2"⟩, "卫生行政部门应当在十日内组织现场调查。"⟩
    "卫生行政部门经职业病诊断、鉴定机构提出，应当在十日内组织现场调查。"
    "限第47条第2款卫生行政部门十日内组织现场调查义务。"
    [.art47p2HealthDeptOrganize10d]

@[legal_model] def art47p2HealthDeptNormMap : LegalModel.EnumerationMapping art47p2HealthDeptNorm :=
  art47p2HealthDeptNorm.mapSingleExplicit "卫生行政部门应当在十日内组织现场调查。" [.art47p2HealthDeptOrganize10d]

@[norm_projection] def art47p2HealthDeptNormProjection :
    LegalModel.EnumerationProjection art47p2HealthDeptNorm :=
  art47p2HealthDeptNormMap.statement .duty "卫生行政部门"
    (decode := art47p2HealthDeptNormMap.decodeWrapped "卫生行政部门应当在十日内" "。")
    (prerequisites := ["职业病诊断、鉴定机构提出"])
    (proceduralTiming := some "十日内")

@[legal_model] def art47p2EmployerNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 47, "2"⟩, "用人单位不得拒绝、阻挠。"⟩
    "用人单位不得拒绝、阻挠工作场所现场调查。"
    "限第47条第2款用人单位禁止拒绝阻挠义务。"
    [.art47p2EmployerNoObstruction]

@[legal_model] def art47p2EmployerNormMap : LegalModel.EnumerationMapping art47p2EmployerNorm :=
  art47p2EmployerNorm.mapSingleExplicit "用人单位不得拒绝、阻挠。" [.art47p2EmployerNoObstruction]

@[norm_projection] def art47p2EmployerNormProjection :
    LegalModel.EnumerationProjection art47p2EmployerNorm :=
  art47p2EmployerNormMap.statement .prohibition "用人单位"
    (decode := art47p2EmployerNormMap.decodeExact
      "拒绝、阻挠现场调查"
      "用人单位不得拒绝、阻挠。")

/-! ### 第48条 -/

@[legal_model] def art48p1Norm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 48, "1"⟩,
    "职业病诊断、鉴定过程中，用人单位不提供工作场所职业病危害因素检测结果等资料的，诊断、鉴定机构应当结合劳动者的临床表现、辅助检查结果和劳动者的职业史、职业病危害接触史,并参考劳动者的自述、卫生行政部门提供的日常监督检查信息等，作出职业病诊断、鉴定结论。"⟩
    "用人单位不提供检测结果等资料时，诊断、鉴定机构应当结合临床、职业史等并参考自述及监管信息作出结论。"
    "限第48条第1款完整条款规范对照。"
    [.art48p1AlternativeEvidenceDiagnosis]

@[legal_model] def art48p1NormMap : LegalModel.EnumerationMapping art48p1Norm :=
  art48p1Norm.mapSingleExplicit
    "职业病诊断、鉴定过程中，用人单位不提供工作场所职业病危害因素检测结果等资料的，诊断、鉴定机构应当结合劳动者的临床表现、辅助检查结果和劳动者的职业史、职业病危害接触史,并参考劳动者的自述、卫生行政部门提供的日常监督检查信息等，作出职业病诊断、鉴定结论。"
    [.art48p1AlternativeEvidenceDiagnosis]

@[norm_projection] def art48p1NormProjection : LegalModel.EnumerationProjection art48p1Norm :=
  art48p1NormMap.statement .procedure "诊断、鉴定机构"
    (decode := art48p1NormMap.decodeExact
      "结合劳动者的临床表现、辅助检查结果和劳动者的职业史、职业病危害接触史，并参考劳动者的自述、卫生行政部门提供的日常监督检查信息等，作出职业病诊断、鉴定结论"
      "职业病诊断、鉴定过程中，用人单位不提供工作场所职业病危害因素检测结果等资料的，诊断、鉴定机构应当结合劳动者的临床表现、辅助检查结果和劳动者的职业史、职业病危害接触史,并参考劳动者的自述、卫生行政部门提供的日常监督检查信息等，作出职业病诊断、鉴定结论。")
    (prerequisites := ["用人单位不提供工作场所职业病危害因素检测结果等资料"])

@[legal_model] def art48p2InstitutionNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 48, "2"⟩,
    "劳动者对用人单位提供的工作场所职业病危害因素检测结果等资料有异议，或者因劳动者的用人单位解散、破产，无用人单位提供上述资料的，诊断、鉴定机构应当提请卫生行政部门进行调查，"⟩
    "劳动者对资料有异议或因单位解散、破产无单位提供资料时，诊断、鉴定机构应当提请卫生行政部门调查。"
    "限第48条第2款提请调查程序规范对照。"
    [.art48p2InstitutionRequestInvestigation]

@[legal_model] def art48p2InstitutionNormMap :
    LegalModel.EnumerationMapping art48p2InstitutionNorm :=
  art48p2InstitutionNorm.mapSingleExplicit
    "劳动者对用人单位提供的工作场所职业病危害因素检测结果等资料有异议，或者因劳动者的用人单位解散、破产，无用人单位提供上述资料的，诊断、鉴定机构应当提请卫生行政部门进行调查，"
    [.art48p2InstitutionRequestInvestigation]

@[norm_projection] def art48p2InstitutionNormProjection :
    LegalModel.EnumerationProjection art48p2InstitutionNorm :=
  art48p2InstitutionNormMap.statement .procedure "诊断、鉴定机构"
    (decode := art48p2InstitutionNormMap.decodeWrapped
      "劳动者对用人单位提供的工作场所职业病危害因素检测结果等资料有异议，或者因劳动者的用人单位解散、破产，无用人单位提供上述资料的，诊断、鉴定机构应当"
      "，")
    (prerequisites := ["劳动者对用人单位提供的工作场所职业病危害因素检测结果等资料有异议，或者因劳动者的用人单位解散、破产，无用人单位提供上述资料"])

@[legal_model] def art48p2HealthDeptNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 48, "2"⟩,
    "卫生行政部门应当自接到申请之日起三十日内对存在异议的资料或者工作场所职业病危害因素情况作出判定；"⟩
    "卫生行政部门应当自接到申请之日起三十日内对有异议资料或工作场所危害因素情况作出判定。"
    "限第48条第2款卫生行政部门三十日内判定义务。"
    [.art48p2HealthDeptDetermine30d]

@[legal_model] def art48p2HealthDeptNormMap : LegalModel.EnumerationMapping art48p2HealthDeptNorm :=
  art48p2HealthDeptNorm.mapSingleExplicit
    "卫生行政部门应当自接到申请之日起三十日内对存在异议的资料或者工作场所职业病危害因素情况作出判定；"
    [.art48p2HealthDeptDetermine30d]

@[norm_projection] def art48p2HealthDeptNormProjection :
    LegalModel.EnumerationProjection art48p2HealthDeptNorm :=
  art48p2HealthDeptNormMap.statement .duty "卫生行政部门"
    (decode := art48p2HealthDeptNormMap.decodeWrapped "卫生行政部门应当自接到申请之日起三十日内" "；")
    (prerequisites := ["接到申请"])
    (proceduralTiming := some "自接到申请之日起三十日内")

@[legal_model] def art48p2CooperateNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 48, "2"⟩, "有关部门应当配合。"⟩
    "有关部门应当配合卫生行政部门开展调查与判定。"
    "限第48条第2款有关部门配合义务。"
    [.art48p2RelevantDeptCooperate]

@[legal_model] def art48p2CooperateNormMap : LegalModel.EnumerationMapping art48p2CooperateNorm :=
  art48p2CooperateNorm.mapSingleExplicit "有关部门应当配合。" [.art48p2RelevantDeptCooperate]

@[norm_projection] def art48p2CooperateNormProjection :
    LegalModel.EnumerationProjection art48p2CooperateNorm :=
  art48p2CooperateNormMap.statement .duty "有关部门"
    (decode := art48p2CooperateNormMap.decodeExact
      "配合卫生行政部门进行调查判定"
      "有关部门应当配合。")

/-! ### 第52条 -/

@[legal_model] def art52p1Norm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 52, "1"⟩,
    "当事人对职业病诊断有异议的，可以向作出诊断的医疗卫生机构所在地地方人民政府卫生行政部门申请鉴定。"⟩
    "当事人对职业病诊断有异议的，可向诊断机构所在地地方人民政府卫生行政部门申请鉴定。"
    "限第52条第1款首次鉴定申请权。"
    [.art52p1ApplyFirstAppraisal]

@[legal_model] def art52p1NormMap : LegalModel.EnumerationMapping art52p1Norm :=
  art52p1Norm.mapSingleExplicit
    "当事人对职业病诊断有异议的，可以向作出诊断的医疗卫生机构所在地地方人民政府卫生行政部门申请鉴定。"
    [.art52p1ApplyFirstAppraisal]

@[norm_projection] def art52p1NormProjection : LegalModel.EnumerationProjection art52p1Norm :=
  art52p1NormMap.statement .permission "当事人"
    (decode := art52p1NormMap.decodeWrapped "当事人对职业病诊断有异议的，可以" "。")
    (prerequisites := ["对职业病诊断有异议"])

@[legal_model] def art52p2Norm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 52, "2"⟩,
    "职业病诊断争议由设区的市级以上地方人民政府卫生行政部门根据当事人的申请，组织职业病诊断鉴定委员会进行鉴定。"⟩
    "设区的市级以上地方人民政府卫生行政部门根据当事人申请组织职业病诊断鉴定委员会进行鉴定。"
    "限第52条第2款组织鉴定职权。"
    [.art52p2MunicipalOrganizeAppraisal]

@[legal_model] def art52p2NormMap : LegalModel.EnumerationMapping art52p2Norm :=
  art52p2Norm.mapSingleExplicit
    "职业病诊断争议由设区的市级以上地方人民政府卫生行政部门根据当事人的申请，组织职业病诊断鉴定委员会进行鉴定。"
    [.art52p2MunicipalOrganizeAppraisal]

@[norm_projection] def art52p2NormProjection : LegalModel.EnumerationProjection art52p2Norm :=
  art52p2NormMap.statement .authority "设区的市级以上地方人民政府卫生行政部门"
    (decode := art52p2NormMap.decodeWrapped
      "职业病诊断争议由设区的市级以上地方人民政府卫生行政部门根据当事人的申请，" "。")
    (prerequisites := ["根据当事人的申请"])

@[legal_model] def art52p3Norm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 52, "3"⟩,
    "当事人对设区的市级职业病诊断鉴定委员会的鉴定结论不服的，可以向省、自治区、直辖市人民政府卫生行政部门申请再鉴定。"⟩
    "当事人对设区的市级职业病诊断鉴定委员会鉴定结论不服的，可向省级人民政府卫生行政部门申请再鉴定。"
    "限第52条第3款再鉴定申请权。"
    [.art52p3ApplyProvincialReappraisal]

@[legal_model] def art52p3NormMap : LegalModel.EnumerationMapping art52p3Norm :=
  art52p3Norm.mapSingleExplicit
    "当事人对设区的市级职业病诊断鉴定委员会的鉴定结论不服的，可以向省、自治区、直辖市人民政府卫生行政部门申请再鉴定。"
    [.art52p3ApplyProvincialReappraisal]

@[norm_projection] def art52p3NormProjection : LegalModel.EnumerationProjection art52p3Norm :=
  art52p3NormMap.statement .permission "当事人"
    (decode := art52p3NormMap.decodeWrapped
      "当事人对设区的市级职业病诊断鉴定委员会的鉴定结论不服的，可以" "。")
    (prerequisites := ["对设区的市级职业病诊断鉴定委员会的鉴定结论不服"])

/-! ### 第55条 -/

@[legal_model] def art55p1Norm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 55, "1"⟩,
    "医疗卫生机构发现疑似职业病病人时，应当告知劳动者本人并及时通知用人单位。"⟩
    "医疗卫生机构发现疑似职业病病人时，应当告知劳动者本人并及时通知用人单位。"
    "限第55条第1款告知与通知义务。"
    [.art55p1NotifySuspectedPatient]

@[legal_model] def art55p1NormMap : LegalModel.EnumerationMapping art55p1Norm :=
  art55p1Norm.mapSingleExplicit
    "医疗卫生机构发现疑似职业病病人时，应当告知劳动者本人并及时通知用人单位。"
    [.art55p1NotifySuspectedPatient]

@[norm_projection] def art55p1NormProjection : LegalModel.EnumerationProjection art55p1Norm :=
  art55p1NormMap.statement .duty "医疗卫生机构"
    (decode := art55p1NormMap.decodeWrapped "医疗卫生机构发现疑似职业病病人时，应当" "。")
    (prerequisites := ["发现疑似职业病病人"])
    (proceduralTiming := some "及时")

@[legal_model] def art55p2ArrangeNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 55, "2"⟩, "用人单位应当及时安排对疑似职业病病人进行诊断"⟩
    "用人单位应当及时安排对疑似职业病病人进行诊断。"
    "限第55条第2款前段安排诊断义务。"
    [.art55p2ArrangeDiagnosis]

@[legal_model] def art55p2ArrangeNormMap : LegalModel.EnumerationMapping art55p2ArrangeNorm :=
  art55p2ArrangeNorm.mapSingleExplicit "用人单位应当及时安排对疑似职业病病人进行诊断" [.art55p2ArrangeDiagnosis]

@[norm_projection] def art55p2ArrangeNormProjection :
    LegalModel.EnumerationProjection art55p2ArrangeNorm :=
  art55p2ArrangeNormMap.statement .duty "用人单位"
    (decode := art55p2ArrangeNormMap.decodeWrapped "用人单位应当" "")
    (proceduralTiming := some "及时")

@[legal_model] def art55p2ContractBarNorm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 55, "2"⟩,
    "在疑似职业病病人诊断或者医学观察期间，不得解除或者终止与其订立的劳动合同。"⟩
    "疑似职业病病人在诊断或者医学观察期间，用人单位不得解除或者终止劳动合同。"
    "限第55条第2款后段劳动合同保护禁令。"
    [.art55p2NoContractTermination]

@[legal_model] def art55p2ContractBarNormMap :
    LegalModel.EnumerationMapping art55p2ContractBarNorm :=
  art55p2ContractBarNorm.mapSingleExplicit
    "在疑似职业病病人诊断或者医学观察期间，不得解除或者终止与其订立的劳动合同。"
    [.art55p2NoContractTermination]

@[norm_projection] def art55p2ContractBarNormProjection :
    LegalModel.EnumerationProjection art55p2ContractBarNorm :=
  art55p2ContractBarNormMap.statement .prohibition "用人单位"
    (decode := art55p2ContractBarNormMap.decodeWrapped
      "在疑似职业病病人诊断或者医学观察期间，不得" "。")
    (prerequisites := ["在疑似职业病病人诊断或者医学观察期间"])

@[legal_model] def art55p3Norm : LegalModel (List DiagnosisNormClause) :=
  LegalModel.literal ⟨⟨.registered "cn_06_015", "2018-12-29", 55, "3"⟩, "疑似职业病病人在诊断、医学观察期间的费用，由用人单位承担。"⟩
    "疑似职业病病人在诊断、医学观察期间的费用，由用人单位承担。"
    "限第55条第3款费用承担义务。"
    [.art55p3EmployerBearCost]

@[legal_model] def art55p3NormMap : LegalModel.EnumerationMapping art55p3Norm :=
  art55p3Norm.mapSingleExplicit "疑似职业病病人在诊断、医学观察期间的费用，由用人单位承担。" [.art55p3EmployerBearCost]

@[norm_projection] def art55p3NormProjection : LegalModel.EnumerationProjection art55p3Norm :=
  art55p3NormMap.statement .duty "用人单位"
    (decode := art55p3NormMap.decodeExact
      "承担疑似职业病病人在诊断、医学观察期间的费用"
      "疑似职业病病人在诊断、医学观察期间的费用，由用人单位承担。")

end CnLaw.Semantics.Social.OccupationalDisease.Diagnosis
