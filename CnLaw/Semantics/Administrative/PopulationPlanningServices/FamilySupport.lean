import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国人口与计划生育法》生育调节、家庭扶助与托育服务
2021-08-20 第二次修正并施行。第18、21、28、31、32、41、46条选款。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202306/t20230625_3144425.html
同一家庭、机构或管理事项内分别核实各项事实。证据不足或抵触记未定。
否定只表示该项条件不成立，不判断其他依据、处罚或最终待遇。
-/
namespace CnLaw.Semantics.Administrative.PopulationPlanningServices.FamilySupport
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.LocalOrgans

@[legal_auxiliary "三值析取的确证条件"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

/-- 对一对夫妻拟再生育一个子女，单看一般许可。已生育数按子女计。 -/
@[legal_model] def ordinary : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "1" "一对夫妻可以生育三个子女。"
     methods := [.literal]
     conclusion := "计入拟生育的一个子女后，三个仍在一般许可内。"
     scopeNote := "不判断多胎妊娠、计数争议或再生育条件。"
     externalFacts := ["按适用口径核定的既有子女数，未核定用 none。"] },
   fun count => match count with
     | none => .undetermined
     | some n => if n + 1 ≤ 3 then .established else .negated⟩

theorem count_boundary (n : Nat) :
    (ordinary.expected (some n) = .established ↔ n < 3) ∧
    (ordinary.expected (some n) = .negated ↔ 3 ≤ n) ∧
    ordinary.expected (some 2) = .established ∧ ordinary.expected (some 3) = .negated ∧
    ordinary.expected (some 4) = .negated := by
  simp [ordinary] <;> omega

theorem count_unknown (n : Option Nat) :
    ordinary.expected n = .undetermined ↔ n = none := by
  cases n <;> simp [ordinary] <;> split <;> decide

/-- 两项授权分别定位，机构类别复用宪法模型，地域层级另核。 -/
@[legal_model] def furtherMakers : LegalModel (List OrgType) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "2"
       "具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。"
     methods := [.literal]
     conclusion := "再生育办法的制定机关为省级人大或其常委会。"
     scopeNote := "只列机关类别，须另核省级范围。" },
   [localCongressType, localStandingCommitteeType]⟩

@[legal_model] def furtherTerms : LegalModel.EnumerationMapping furtherMakers :=
  { entries := [("省、自治区、直辖市人民代表大会", [localCongressType]),
      ("其常务委员会", [localStandingCommitteeType])] }

@[legal_model, legal_organization_use] def furtherRefs : OrganizationReferences furtherTerms :=
  ⟨fun org => some (.organizationType org)⟩

@[legal_model] def minorityMakers : LegalModel (List OrgType) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "3"
       "具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。"
     methods := [.literal]
     conclusion := "少数民族具体办法同由省级人大或其常委会规定。"
     scopeNote := "本款没有直接赋予一方为少数民族的夫妻额外名额。" },
   [localCongressType, localStandingCommitteeType]⟩

@[legal_model] def minorityTerms : LegalModel.EnumerationMapping minorityMakers :=
  { entries := [("省、自治区、直辖市人民代表大会", [localCongressType]),
      ("其常务委员会", [localStandingCommitteeType])] }

@[legal_model, legal_organization_use] def minorityRefs : OrganizationReferences minorityTerms :=
  ⟨fun org => some (.organizationType org)⟩

@[legal_model] def makerCheck : LegalModel (FactStatus → Option OrgType → FactStatus × FactStatus) :=
  ⟨{ source := furtherMakers.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨minorityMakers.reading.source, .relatedProvision, "核对少数民族具体办法的权限。"⟩]
     conclusion := "依次检查两款明示授权，机关类别和省级层级必须同时符合。"
     scopeNote := "仅判断是否列入授权，不裁定文件效力。"
     externalFacts := ["省级指省、自治区或直辖市，机关类别未知用 none。"] },
   fun provincial actor => match actor with
     | none => (.undetermined, .undetermined)
     | some org => (provincial.and (.ofBool (furtherMakers.expected.contains org)),
         provincial.and (.ofBool (minorityMakers.expected.contains org)))⟩

theorem maker_limits (level : FactStatus) :
    makerCheck.expected level (some localCongressType) = (level, level) ∧
    makerCheck.expected level (some localStandingCommitteeType) = (level, level) ∧
    makerCheck.expected level (some localGovernmentType) = (.negated, .negated) ∧
    makerCheck.expected level none = (.undetermined, .undetermined) := by
  cases level <;> decide

/-- 只比较同一再生育请求能否提出。两地结论相反而规则差异未证实时不选边。 -/
@[legal_model] def request : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "4"
       "夫妻双方户籍所在地的省、自治区、直辖市之间关于再生育子女的规定不一致的，按照有利于当事人的原则适用。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "2"
       "符合法律、法规规定条件的，可以要求安排再生育子女。", .relatedProvision, "比较的是请求条件。"⟩]
     conclusion := "规定不一致时任一方满足即可。否则仅采两边一致的资格结论。"
     scopeNote := "不推出批准或其他待遇，不比较多项利益。"
     externalFacts := ["两地规定是否不一致、同一夫妻依各地规则是否符合条件。"] },
   fun different a b => if different = .established then a.or b
     else if a = b then a else .undetermined⟩

theorem favorable_iff (a b : FactStatus) :
    request.expected .established a b = .established ↔
      a = .established ∨ b = .established := either a b

theorem inconsistent_inputs (d a b : FactStatus) (hd : d ≠ .established) (hab : a ≠ b) :
    request.expected d a b = .undetermined := by simp [request, hd, hab]

/-- 超出一般许可仍可提出请求，不能从人数推出禁止。 -/
theorem beyond_three (n : Nat) (h : 3 ≤ n) (other : FactStatus) :
    ordinary.expected (some n) = .negated ∧
    request.expected .established other .established = .established :=
  ⟨(count_boundary n).2.1.mpr h, (favorable_iff _ _).mpr (.inr rfl)⟩

/-- 第21条只核免费服务范围。 -/
@[legal_model] def freeService : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 21 "1"
       "实行计划生育的育龄夫妻免费享受国家规定的基本项目的计划生育技术服务。"
     methods := [.literal]
     conclusion := "免费范围同时受夫妻资格、实行计划生育与基本项目限制。"
     scopeNote := "不处理经费来源。"
     externalFacts := ["育龄夫妻身份、是否实行计划生育、是否为国家规定的基本项目。"] },
   fun couple planning basic => (couple.and planning).and basic⟩

theorem free_iff (c p b : FactStatus) :
    freeService.expected c p b = .established ↔
      (c = .established ∧ p = .established) ∧ b = .established := by
  simp only [freeService, FactStatus.and_eq_established_iff]

/-- 第28条分别检查标准符合性和向法定部门备案的履行情况。 -/
@[legal_model] def nursery : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 28 "3"
       "托育机构的设置和服务应当符合托育服务相关标准和规范。托育机构应当向县级人民政府卫生健康主管部门备案。"
     methods := [.literal]
     conclusion := "设置与服务均须符合标准规范，另查是否已向指定部门备案。"
     scopeNote := "主体未确认时两项均待核。不从备案情况推断服务质量。"
     externalFacts := ["托育机构身份、设置达标、服务达标、已向县级人民政府卫生健康主管部门备案。"] },
   fun institution setup service filed =>
     if institution = .established then (setup.and service, filed)
     else (.undetermined, .undetermined)⟩

theorem nursery_compliance (i a b f : FactStatus) :
    nursery.expected i a b f = (.established, .established) ↔
      i = .established ∧ (a = .established ∧ b = .established) ∧ f = .established := by
  by_cases h : i = .established <;> simp [nursery, h, FactStatus.and_eq_established_iff]

theorem filing_independent (a f : FactStatus) :
    nursery.expected .established a .negated f = (.negated, f) ∧
    nursery.expected .established .established .established f = (.established, f) := by
  cases a <;> exact ⟨rfl, rfl⟩

/-- 第31条发证条件、实际获证与单位执行义务分别核定。 -/
@[legal_model] def issue : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 31 "1"
       "在国家提倡一对夫妻生育一个子女期间，自愿终身只生育一个子女的夫妻，国家发给《独生子女父母光荣证》。"
     methods := [.literal]
     conclusion := "历史政策期间与夫妻自愿终身只生育一个子女共同限定发证。"
     scopeNote := "不推定已经领证或现时可补证。"
     externalFacts := ["政策期间与夫妻自愿终身只生育一个子女的事实。"] },
   fun period voluntary => period.and voluntary⟩

@[legal_model] def reward : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 31 "2"
       "获得《独生子女父母光荣证》的夫妻，按照国家和省、自治区、直辖市有关规定享受独生子女父母奖励。"
     methods := [.literal]
     conclusion := "具体奖励须结合获证事实和适用规定核定。"
     scopeNote := "不计算金额。"
     externalFacts := ["夫妻获证、符合该奖励适用的国家及省级有关规定。"] },
   fun certificate applicable => certificate.and applicable⟩

@[legal_model] def employer : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 31 "3"
       "法律、法规或者规章规定给予获得《独生子女父母光荣证》的夫妻奖励的措施中由其所在单位落实的，有关单位应当执行。"
     methods := [.systematic, .literal]
     supporting := [⟨reward.reading.source, .relatedProvision, "同一夫妻与同一奖励的适用性。"⟩]
     conclusion := "核对具体奖励及法律、法规或者规章是否指定所在单位落实。"
     scopeNote := "只查所在单位对该项奖励的义务。"
     externalFacts := ["获证、奖励适用、该措施依法由所在单位落实。"] },
   fun cert applicable assigned => (reward.expected cert applicable).and assigned⟩

theorem employer_iff (c r a : FactStatus) :
    employer.expected c r a = .established ↔
      (c = .established ∧ r = .established) ∧ a = .established := by
  simp only [employer, reward, FactStatus.and_eq_established_iff]

theorem issue_not_receipt (p v : FactStatus) :
    (issue.expected p v = .established ↔ p = .established ∧ v = .established) ∧
    employer.expected .undetermined .established .established = .undetermined ∧
    employer.expected .established .established .negated = .negated :=
  ⟨FactStatus.and_eq_established_iff p v, rfl, rfl⟩

/-- 继续享受奖励扶助取决于过去应享资格，不能用是否已领取替代。 -/
@[legal_model] def continued : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 31 "4"
       "在国家提倡一对夫妻生育一个子女期间，按照规定应当享受计划生育家庭老年人奖励扶助的，继续享受相关奖励扶助"
     methods := [.literal]
     conclusion := "以在该政策期间依规定应享为条件，不另加已领取或获证的独立门槛。"
     scopeNote := "仅核延续资格，不决定优先照顾的方式。"
     externalFacts := ["所查期间是否在提倡一孩时期、当时依规定是否应享老年人奖励扶助。"] },
   fun period entitled => period.and entitled⟩

theorem continued_independent (p e : FactStatus) :
    (continued.expected p e = .established ↔ p = .established ∧ e = .established) ∧
    continued.expected .established .undetermined = .undetermined ∧
    reward.expected .undetermined .established = .undetermined :=
  ⟨FactStatus.and_eq_established_iff p e, rfl, rfl⟩

/-- 第32条两个事件分开记录，避免将死亡和伤残读成必须同时发生。 -/
@[legal_model, legal_non_action] inductive Loss where
  | accidentalDisability | death
  deriving DecidableEq, Repr

@[legal_model] def losses : LegalModel (List Loss) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 32 "1" "独生子女发生意外伤残、死亡的"
     methods := [.literal]
     conclusion := "列出伤残和死亡两个事件，死亡是否也受意外限定另作比较。"
     scopeNote := "只列事件，不推定符合扶助规定。" },
   [.accidentalDisability, .death]⟩

@[legal_model] def lossTerms : LegalModel.EnumerationMapping losses :=
  { entries := [("意外伤残", [.accidentalDisability]), ("死亡", [.death])] }

/-- true 表示试读为死亡也须意外，false 表示仅修饰伤残。 -/
@[legal_model] def aid : LegalModel
    (Bool → FactStatus → (Loss → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 32 "1"
       "获得《独生子女父母光荣证》的夫妻，独生子女发生意外伤残、死亡的，按照规定获得扶助。"
     methods := [.literal]
     conclusion := "获证与适用规定共同约束扶助，比较意外一词的两种修饰范围。"
     scopeNote := "仅为文义敏感性检验，不宣称有权解释冲突。"
     externalFacts := ["获证、独生子女各事件、死亡原因是否意外、其他扶助条件。"] },
   fun restrictDeath cert event accidental eligible =>
     let death := if restrictDeath then (event .death).and accidental else event .death
     (cert.and eligible).and ((event .accidentalDisability).or death)⟩

theorem death_difference (c e : FactStatus) :
    let loss : Loss → FactStatus := fun l => if l = .death then .established else .negated
    (aid.expected false c loss .negated e = .established ∧
     aid.expected true c loss .negated e = .negated) ↔
       c = .established ∧ e = .established := by
  cases c <;> cases e <;> decide

theorem disability_suffices (r : Bool) (cause : FactStatus) (events : Loss → FactStatus)
    (h : events .accidentalDisability = .established) :
    aid.expected r .established events cause .established = .established := by
  cases r <;> simp [aid, h] <;> rfl

/-- 第41条第二款按个人核查直接责任，不以全体雇员代替列明人员。 -/
@[legal_model, legal_non_action] inductive Responsible where
  | supervisor | otherDirect
  deriving DecidableEq, Repr

@[legal_model] def persons : LegalModel (List Responsible) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 41 "2"
       "其直接负责的主管人员和其他直接责任人员"
     methods := [.literal]
     conclusion := "区分直接负责的主管人员和其余直接责任人员。"
     scopeNote := "任职本身不足以确认直接责任。" },
   [.supervisor, .otherDirect]⟩

@[legal_model] def personTerms : LegalModel.EnumerationMapping persons :=
  { entries := [("直接负责的主管人员", [.supervisor]), ("其他直接责任人员", [.otherDirect])] }

@[legal_model] def lifetime : LegalModel
    (FactStatus → FactStatus → (Responsible → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 41 "2"
       "托育机构有虐待婴幼儿行为的，其直接负责的主管人员和其他直接责任人员终身不得从事婴幼儿照护服务；"
     methods := [.literal]
     conclusion := "机构虐待事实和本人直接责任共同触发终身禁业。两类互斥身份同时报真时需复核。"
     scopeNote := "仅核婴幼儿照护禁业，不以刑事定罪、未备案或拒不改正为条件。"
     externalFacts := ["托育机构身份、虐待婴幼儿事实和同一人对同一行为的责任类别。"] },
   fun institution abuse role =>
     if institution ≠ .established ∨
        (role .supervisor = .established ∧ role .otherDirect = .established) then .undetermined
     else abuse.and ((role .supervisor).or (role .otherDirect))⟩

theorem ban_iff (i a : FactStatus) (r : Responsible → FactStatus) :
    lifetime.expected i a r = .established ↔
      i = .established ∧ a = .established ∧
      ((r .supervisor = .established ∧ r .otherDirect ≠ .established) ∨
       (r .otherDirect = .established ∧ r .supervisor ≠ .established)) := by
  unfold lifetime
  dsimp
  split
  · grind
  · rw [FactStatus.and_eq_established_iff, either]
    grind

theorem ban_pending (i a : FactStatus) (r : Responsible → FactStatus)
    (h : i ≠ .established ∨ (r .supervisor = .established ∧ r .otherDirect = .established)) :
    lifetime.expected i a r = .undetermined := by simp [lifetime, h]

/-- 即使两项履行均获确认，也须另查虐待与责任。 -/
theorem filing_no_immunity (r : Responsible → FactStatus)
    (h : r .supervisor = .negated) (d : r .otherDirect = .established) :
    nursery.expected .established .established .established .established =
      (.established, .established) ∧
    lifetime.expected .established .established r = .established :=
  ⟨rfl, (ban_iff _ _ _).mpr ⟨rfl, rfl, .inr ⟨d, by simp [h]⟩⟩⟩

/-- 第46条只判断可依法寻求救济的共同前提。 -/
@[legal_model, legal_non_action] inductive Applicant where
  | citizen | legalPerson | otherOrganization
  deriving DecidableEq, Repr

@[legal_model] def applicants : LegalModel (List Applicant) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 46 "1" "公民、法人或者其他组织"
     methods := [.literal]
     conclusion := "列举三类可主张自身权益的主体。"
     scopeNote := "不处理代理。" },
   [.citizen, .legalPerson, .otherOrganization]⟩

@[legal_model] def applicantTerms : LegalModel.EnumerationMapping applicants :=
  { entries := [("公民", [.citizen]), ("法人", [.legalPerson]), ("其他组织", [.otherOrganization])] }

@[legal_model] def remedy : LegalModel
    (Option Applicant → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_039", "2021-08-20"⟩ 46 "1"
       "公民、法人或者其他组织认为行政机关在实施计划生育管理过程中侵犯其合法权益，可以依法申请行政复议或者提起行政诉讼。"
     methods := [.literal]
     conclusion := "核对主张所指的管理情境与自身权益受侵害的认识，不要求已裁判确认侵权。"
     scopeNote := "只查申请复议或提起诉讼的共同依据，不决定受理、先后顺序或胜诉。"
     externalFacts := ["未核定为列明主体用 none，主张是否针对行政机关实施计划生育管理、是否认为自身合法权益受侵害。"] },
   fun who management own => match who with
     | none => .undetermined
     | some person => if person ∈ applicants.expected then management.and own else .undetermined⟩

theorem remedy_iff (who : Option Applicant) (m o : FactStatus) :
    remedy.expected who m o = .established ↔
      who ≠ none ∧ m = .established ∧ o = .established := by
  cases who with
  | none => simp [remedy]
  | some p => cases p <;> simp [remedy, applicants, FactStatus.and_eq_established_iff]

theorem applicant_unknown (m o : FactStatus) :
    remedy.expected none m o = .undetermined := rfl

example : request.expected .established .negated .undetermined = .undetermined := rfl
example : lifetime.expected .established .established (fun _ => .undetermined) = .undetermined := rfl
example : remedy.expected (some .otherOrganization) .established .undetermined = .undetermined := rfl

-- 复核同文异款、主辅引文和责任条款的定位。仅检验计算值不能发现错引。
example :
    [ordinary.reading.source, furtherMakers.reading.source, minorityMakers.reading.source,
     request.reading.source, freeService.reading.source, nursery.reading.source,
     issue.reading.source, reward.reading.source, employer.reading.source, continued.reading.source,
     losses.reading.source, aid.reading.source, persons.reading.source, lifetime.reading.source,
     applicants.reading.source, remedy.reading.source].map
        (fun s => (s.provision.article, s.provision.paragraph)) =
    [(18,"1"), (18,"2"), (18,"3"), (18,"4"), (21,"1"), (28,"3"),
     (31,"1"), (31,"2"), (31,"3"), (31,"4"), (32,"1"), (32,"1"),
     (41,"2"), (41,"2"), (46,"1"), (46,"1")] := rfl

example : request.reading.supporting.map (fun s => s.source.provision) =
    [furtherMakers.reading.source.provision] := rfl

example (org : OrgType) :
    furtherRefs.referent org = some (.organizationType org) ∧
    minorityRefs.referent org = some (.organizationType org) := ⟨rfl, rfl⟩

/-! ## 法条原文规范抽取对照投影（第 18、21、28、31、32、41、46 条） -/

@[legal_model, legal_non_action] inductive FertilityNormClause where
  | art18p1ThreeChildren | art18p2Further | art18p2ProvincialRules
  | art18p3Minority | art18p3ProvincialRules | art18p4Favorable
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive ChildcareNormClause where
  | art21p1FreeService | art21p2Funding
  | art28p1System | art28p2Encourage | art28p3Standards | art28p3Filing
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive FamilyAidNormClause where
  | art31p1HonorCert | art31p2Rewards | art31p3EmployerDuty | art31p4ElderlyAid
  | art32p1SpecialAid | art32p1SupportSystem
  | art41p1NurseryFine | art41p2LifetimeBan
  | art46p1Remedy
  deriving DecidableEq, Repr

@[legal_model] def art18p1ThreeChildrenScope : LegalModel (List FertilityNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "1" "国家提倡适龄婚育、优生优育。一对夫妻可以生育三个子女。")
    "国家提倡适龄婚育优生优育，一对夫妻可以生育三个子女。" "限第18条第1款。" [.art18p1ThreeChildren]
@[legal_model] def art18p1ThreeChildrenMapping :=
  art18p1ThreeChildrenScope.mapSingleExplicit "国家提倡适龄婚育、优生优育。一对夫妻可以生育三个子女。" [.art18p1ThreeChildren]
@[norm_projection] def art18p1ThreeChildrenProjection :=
  art18p1ThreeChildrenMapping.statement .permission "一对夫妻"
    (decode := art18p1ThreeChildrenMapping.decodeExact "可以生育三个子女" "国家提倡适龄婚育、优生优育。一对夫妻可以生育三个子女。") (quantityConstraint := some "三个子女")

@[legal_model] def art18p2FurtherScope : LegalModel (List FertilityNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "2" "符合法律、法规规定条件的，可以要求安排再生育子女。具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。")
    "符合法律法规规定条件的可要求安排再生育子女。" "限第18条第2款再生育许可记录。" [.art18p2Further]
@[legal_model] def art18p2FurtherMapping :=
  art18p2FurtherScope.mapSingleExplicit "符合法律、法规规定条件的，可以要求安排再生育子女。具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。" [.art18p2Further]
@[norm_projection] def art18p2FurtherProjection :=
  art18p2FurtherMapping.statement .permission "符合法律、法规规定条件的夫妻"
    (decode := art18p2FurtherMapping.decodeExact "可以要求安排再生育子女" "符合法律、法规规定条件的，可以要求安排再生育子女。具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。")
    (prerequisites := ["符合法律、法规规定条件"])

@[legal_model] def art18p2ProvincialRulesScope : LegalModel (List FertilityNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "2" "具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。")
    "再生育子女具体办法由省级人大或其常委会规定。" "限第18条第2款授权记录。" [.art18p2ProvincialRules]
@[legal_model] def art18p2ProvincialRulesMapping :=
  art18p2ProvincialRulesScope.mapSingleExplicit "具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。" [.art18p2ProvincialRules]
@[norm_projection] def art18p2ProvincialRulesProjection :=
  art18p2ProvincialRulesMapping.statement .authority "省、自治区、直辖市人民代表大会或者其常务委员会"
    (decode := art18p2ProvincialRulesMapping.decodeExact
      "规定再生育子女的具体办法"
      "具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。")

@[legal_model] def art18p3MinorityScope : LegalModel (List FertilityNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "3" "少数民族也要实行计划生育，具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。")
    "少数民族也要实行计划生育。" "限第18条第3款义务记录。" [.art18p3Minority]
@[legal_model] def art18p3MinorityMapping :=
  art18p3MinorityScope.mapSingleExplicit "少数民族也要实行计划生育，具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。" [.art18p3Minority]
@[norm_projection] def art18p3MinorityProjection :=
  art18p3MinorityMapping.statement .duty "少数民族"
    (decode := art18p3MinorityMapping.decodeExact "实行计划生育" "少数民族也要实行计划生育，具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。")

@[legal_model] def art18p3ProvincialRulesScope : LegalModel (List FertilityNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "3" "具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。")
    "少数民族实行计划生育具体办法由省级人大或其常委会规定。" "限第18条第3款授权记录。" [.art18p3ProvincialRules]
@[legal_model] def art18p3ProvincialRulesMapping :=
  art18p3ProvincialRulesScope.mapSingleExplicit "具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。" [.art18p3ProvincialRules]
@[norm_projection] def art18p3ProvincialRulesProjection :=
  art18p3ProvincialRulesMapping.statement .authority "省、自治区、直辖市人民代表大会或者其常务委员会"
    (decode := art18p3ProvincialRulesMapping.decodeExact
      "规定少数民族实行计划生育的具体办法"
      "具体办法由省、自治区、直辖市人民代表大会或者其常务委员会规定。")

@[legal_model] def art18p4FavorableScope : LegalModel (List FertilityNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 18 "4" "夫妻双方户籍所在地的省、自治区、直辖市之间关于再生育子女的规定不一致的，按照有利于当事人的原则适用。")
    "两地再生育规定不一致的按有利于当事人原则适用。" "限第18条第4款。" [.art18p4Favorable]
@[legal_model] def art18p4FavorableMapping :=
  art18p4FavorableScope.mapSingleExplicit "夫妻双方户籍所在地的省、自治区、直辖市之间关于再生育子女的规定不一致的，按照有利于当事人的原则适用。" [.art18p4Favorable]
@[norm_projection] def art18p4FavorableProjection :=
  art18p4FavorableMapping.statement .procedure "夫妻双方户籍所在地的省、自治区、直辖市"
    (decode := art18p4FavorableMapping.decodeExact "关于再生育子女的规定不一致的，按照有利于当事人的原则适用" "夫妻双方户籍所在地的省、自治区、直辖市之间关于再生育子女的规定不一致的，按照有利于当事人的原则适用。")
    (prerequisites := ["夫妻双方户籍所在地的省、自治区、直辖市之间关于再生育子女的规定不一致"])

@[legal_model] def art21p1FreeServiceScope : LegalModel (List ChildcareNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 21 "1" "实行计划生育的育龄夫妻免费享受国家规定的基本项目的计划生育技术服务。")
    "实行计划生育的育龄夫妻免费享受基本项目技术服务。" "限第21条第1款。" [.art21p1FreeService]
@[legal_model] def art21p1FreeServiceMapping :=
  art21p1FreeServiceScope.mapSingleExplicit "实行计划生育的育龄夫妻免费享受国家规定的基本项目的计划生育技术服务。" [.art21p1FreeService]
@[norm_projection] def art21p1FreeServiceProjection :=
  art21p1FreeServiceMapping.statement .right "实行计划生育的育龄夫妻"
    (decode := art21p1FreeServiceMapping.decodeExact "免费享受国家规定的基本项目的计划生育技术服务" "实行计划生育的育龄夫妻免费享受国家规定的基本项目的计划生育技术服务。") (prerequisites := ["实行计划生育"])

@[legal_model] def art21p2FundingScope : LegalModel (List ChildcareNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 21 "2" "前款规定所需经费，按照国家有关规定列入财政预算或者由社会保险予以保障。")
    "基本项目计划生育技术服务经费列入财政预算或由社保保障。" "限第21条第2款。" [.art21p2Funding]
@[legal_model] def art21p2FundingMapping :=
  art21p2FundingScope.mapSingleExplicit "前款规定所需经费，按照国家有关规定列入财政预算或者由社会保险予以保障。" [.art21p2Funding]
@[norm_projection] def art21p2FundingProjection :=
  art21p2FundingMapping.statement .duty "国家"
    (decode := art21p2FundingMapping.decodeExact
      "将前款规定所需经费列入财政预算或者由社会保险予以保障"
      "前款规定所需经费，按照国家有关规定列入财政预算或者由社会保险予以保障。")

@[legal_model] def art28p1SystemScope : LegalModel (List ChildcareNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 28 "1" "县级以上各级人民政府综合采取规划、土地、住房、财政、金融、人才等措施，推动建立普惠托育服务体系，提高婴幼儿家庭获得服务的可及性和公平性。")
    "县级以上政府综合采取措施推动建立普惠托育服务体系。" "限第28条第1款。" [.art28p1System]
@[legal_model] def art28p1SystemMapping :=
  art28p1SystemScope.mapSingleExplicit "县级以上各级人民政府综合采取规划、土地、住房、财政、金融、人才等措施，推动建立普惠托育服务体系，提高婴幼儿家庭获得服务的可及性和公平性。"
  [.art28p1System]
@[norm_projection] def art28p1SystemProjection :=
  art28p1SystemMapping.statement .duty "县级以上各级人民政府"
    (decode := art28p1SystemMapping.decodeExact "综合采取规划、土地、住房、财政、金融、人才等措施，推动建立普惠托育服务体系，提高婴幼儿家庭获得服务的可及性和公平性" "县级以上各级人民政府综合采取规划、土地、住房、财政、金融、人才等措施，推动建立普惠托育服务体系，提高婴幼儿家庭获得服务的可及性和公平性。")

@[legal_model] def art28p2EncourageScope : LegalModel (List ChildcareNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 28 "2" "国家鼓励和引导社会力量兴办托育机构，支持幼儿园和机关、企业事业单位、社区提供托育服务。")
    "国家鼓励社会力量兴办托育机构并支持多元主体提供托育服务。" "限第28条第2款。" [.art28p2Encourage]
@[legal_model] def art28p2EncourageMapping :=
  art28p2EncourageScope.mapSingleExplicit "国家鼓励和引导社会力量兴办托育机构，支持幼儿园和机关、企业事业单位、社区提供托育服务。" [.art28p2Encourage]
@[norm_projection] def art28p2EncourageProjection :=
  art28p2EncourageMapping.statement .purpose "国家"
    (decode := art28p2EncourageMapping.decodeExact "鼓励和引导社会力量兴办托育机构，支持幼儿园和机关、企业事业单位、社区提供托育服务" "国家鼓励和引导社会力量兴办托育机构，支持幼儿园和机关、企业事业单位、社区提供托育服务。")

@[legal_model] def art28p3StandardsScope : LegalModel (List ChildcareNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 28 "3" "托育机构的设置和服务应当符合托育服务相关标准和规范。")
    "托育机构设置和服务须符合相关标准规范。" "限第28条第3款首句。" [.art28p3Standards]
@[legal_model] def art28p3StandardsMapping :=
  art28p3StandardsScope.mapSingleExplicit "托育机构的设置和服务应当符合托育服务相关标准和规范。" [.art28p3Standards]
@[norm_projection] def art28p3StandardsProjection :=
  art28p3StandardsMapping.statement .duty "托育机构"
    (decode := art28p3StandardsMapping.decodeExact "设置和服务应当符合托育服务相关标准和规范" "托育机构的设置和服务应当符合托育服务相关标准和规范。")

@[legal_model] def art28p3FilingScope : LegalModel (List ChildcareNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 28 "3" "托育机构应当向县级人民政府卫生健康主管部门备案。")
    "托育机构须向县级卫健部门备案。" "限第28条第3款末句。" [.art28p3Filing]
@[legal_model] def art28p3FilingMapping :=
  art28p3FilingScope.mapSingleExplicit "托育机构应当向县级人民政府卫生健康主管部门备案。" [.art28p3Filing]
@[norm_projection] def art28p3FilingProjection :=
  art28p3FilingMapping.statement .duty "托育机构"
    (decode := art28p3FilingMapping.decodeExact "向县级人民政府卫生健康主管部门备案" "托育机构应当向县级人民政府卫生健康主管部门备案。")

/-- 第 31 条第 1 款原文映射（主体与模态待核，暂不附 `@[norm_projection]`）：
    《人口与计划生育法》第 31 条第 1 款规定，在国家提倡一对夫妻生育一个子女期间、自愿终身只生育一个子女的夫妻，
    由国家作为发证方发给《独生子女父母光荣证》，符合条件的夫妻为受领方；且本款历史资格不等同于第 2 款要求的
    已实际获证（发证资格与获证后奖励条件在 `issue` / `reward` / `issue_not_receipt` 中分列核定）。
    上游抽取记录 `CnLawNational/N/Administrative/S039.lean` (`i_57`) 将主体记为「自愿终身只生育一个子女的夫妻」、
    事项记为「国家发给《独生子女父母光荣证》」、模态记为 `.permission`，混淆了发证方与受领方，也不能据之推导
    夫妻被许可实施发证或国家可自行裁量是否发给。为避免对错误主体与模态组合给出类型化认可，本段仅保留原文字符映射，
    将该组明确列为主体与模态待核，待上游抽取修正后再补接类型化投影。 -/
@[legal_model] def art31p1HonorCertScope : LegalModel (List FamilyAidNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 31 "1" "在国家提倡一对夫妻生育一个子女期间，自愿终身只生育一个子女的夫妻，国家发给《独生子女父母光荣证》。")
    "发证方为国家，受领方为在历史时期内自愿终身只生育一个子女的夫妻；不推定已获证或现时可补领。"
    "仅保留第 31 条第 1 款原文字符映射；因上游抽取记录 i_57 混淆发证方与受领方并将模态记为 .permission，主体与模态均列为待核，暂不声明类型化投影。" [.art31p1HonorCert]
@[legal_model] def art31p1HonorCertMapping :=
  art31p1HonorCertScope.mapSingleExplicit "在国家提倡一对夫妻生育一个子女期间，自愿终身只生育一个子女的夫妻，国家发给《独生子女父母光荣证》。" [.art31p1HonorCert]

@[legal_model] def art31p2RewardsScope : LegalModel (List FamilyAidNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 31 "2" "获得《独生子女父母光荣证》的夫妻，按照国家和省、自治区、直辖市有关规定享受独生子女父母奖励。")
    "获得光荣证的夫妻按国家和省级规定享受独生子女父母奖励。" "限第31条第2款。" [.art31p2Rewards]
@[legal_model] def art31p2RewardsMapping :=
  art31p2RewardsScope.mapSingleExplicit "获得《独生子女父母光荣证》的夫妻，按照国家和省、自治区、直辖市有关规定享受独生子女父母奖励。" [.art31p2Rewards]
@[norm_projection] def art31p2RewardsProjection :=
  art31p2RewardsMapping.statement .right "获得《独生子女父母光荣证》的夫妻"
    (decode := art31p2RewardsMapping.decodeExact "按照国家和省、自治区、直辖市有关规定享受独生子女父母奖励" "获得《独生子女父母光荣证》的夫妻，按照国家和省、自治区、直辖市有关规定享受独生子女父母奖励。")

@[legal_model] def art31p3EmployerDutyScope : LegalModel (List FamilyAidNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 31 "3" "法律、法规或者规章规定给予获得《独生子女父母光荣证》的夫妻奖励的措施中由其所在单位落实的，有关单位应当执行。")
    "由所在单位落实的独生子女父母奖励措施，有关单位应当执行。" "限第31条第3款。" [.art31p3EmployerDuty]
@[legal_model] def art31p3EmployerDutyMapping :=
  art31p3EmployerDutyScope.mapSingleExplicit "法律、法规或者规章规定给予获得《独生子女父母光荣证》的夫妻奖励的措施中由其所在单位落实的，有关单位应当执行。"
  [.art31p3EmployerDuty]
@[norm_projection] def art31p3EmployerDutyProjection :=
  art31p3EmployerDutyMapping.statement .duty "有关单位"
    (decode := art31p3EmployerDutyMapping.decodeExact "执行由所在单位落实的奖励措施" "法律、法规或者规章规定给予获得《独生子女父母光荣证》的夫妻奖励的措施中由其所在单位落实的，有关单位应当执行。")
    (prerequisites := ["法律、法规或者规章规定给予获得《独生子女父母光荣证》的夫妻奖励的措施中由其所在单位落实的"])

@[legal_model] def art31p4ElderlyAidScope : LegalModel (List FamilyAidNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 31 "4" "在国家提倡一对夫妻生育一个子女期间，按照规定应当享受计划生育家庭老年人奖励扶助的，继续享受相关奖励扶助，并在老年人福利、养老服务等方面给予必要的优先和照顾。")
    "符合历史时期条件的计划生育家庭老年人继续享受奖励扶助及优先照顾。" "限第31条第4款。" [.art31p4ElderlyAid]
@[legal_model] def art31p4ElderlyAidMapping :=
  art31p4ElderlyAidScope.mapSingleExplicit "在国家提倡一对夫妻生育一个子女期间，按照规定应当享受计划生育家庭老年人奖励扶助的，继续享受相关奖励扶助，并在老年人福利、养老服务等方面给予必要的优先和照顾。"
  [.art31p4ElderlyAid]
@[norm_projection] def art31p4ElderlyAidProjection :=
  art31p4ElderlyAidMapping.statement .right "按照规定应当享受计划生育家庭老年人奖励扶助的人员"
    (decode := art31p4ElderlyAidMapping.decodeExact "继续享受相关奖励扶助，并在老年人福利、养老服务等方面给予必要的优先和照顾" "在国家提倡一对夫妻生育一个子女期间，按照规定应当享受计划生育家庭老年人奖励扶助的，继续享受相关奖励扶助，并在老年人福利、养老服务等方面给予必要的优先和照顾。")
    (prerequisites := ["在国家提倡一对夫妻生育一个子女期间", "按照规定应当享受计划生育家庭老年人奖励扶助"])

@[legal_model] def art32p1SpecialAidScope : LegalModel (List FamilyAidNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 32 "1" "获得《独生子女父母光荣证》的夫妻，独生子女发生意外伤残、死亡的，按照规定获得扶助。")
    "获证夫妻独生子女发生意外伤残或死亡的按规定获得扶助。" "限第32条第1款首句。" [.art32p1SpecialAid]
@[legal_model] def art32p1SpecialAidMapping :=
  art32p1SpecialAidScope.mapSingleExplicit "获得《独生子女父母光荣证》的夫妻，独生子女发生意外伤残、死亡的，按照规定获得扶助。" [.art32p1SpecialAid]
@[norm_projection] def art32p1SpecialAidProjection :=
  art32p1SpecialAidMapping.statement .right "获得《独生子女父母光荣证》的夫妻"
    (decode := art32p1SpecialAidMapping.decodeExact "独生子女发生意外伤残、死亡的，按照规定获得扶助" "获得《独生子女父母光荣证》的夫妻，独生子女发生意外伤残、死亡的，按照规定获得扶助。")
    (prerequisites := ["独生子女发生意外伤残、死亡"])

@[legal_model] def art32p1SupportSystemScope : LegalModel (List FamilyAidNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 32 "1" "县级以上各级人民政府建立、健全对上述人群的生活、养老、医疗、精神慰藉等全方位帮扶保障制度。")
    "县级以上政府建立健全对计生特殊家庭的全方位帮扶保障制度。" "限第32条第1款末句。" [.art32p1SupportSystem]
@[legal_model] def art32p1SupportSystemMapping :=
  art32p1SupportSystemScope.mapSingleExplicit "县级以上各级人民政府建立、健全对上述人群的生活、养老、医疗、精神慰藉等全方位帮扶保障制度。" [.art32p1SupportSystem]
@[norm_projection] def art32p1SupportSystemProjection :=
  art32p1SupportSystemMapping.statement .duty "县级以上各级人民政府"
    (decode := art32p1SupportSystemMapping.decodeExact "建立、健全对上述人群的生活、养老、医疗、精神慰藉等全方位帮扶保障制度" "县级以上各级人民政府建立、健全对上述人群的生活、养老、医疗、精神慰藉等全方位帮扶保障制度。")

@[legal_model] def art41p1NurseryFineScope : LegalModel (List FamilyAidNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 41 "1" "托育机构违反托育服务相关标准和规范的，由卫生健康主管部门责令改正，给予警告；拒不改正的，处五千元以上五万元以下的罚款；情节严重的，责令停止托育服务，并处五万元以上十万元以下的罚款。")
    "托育机构违反标准规范的行政处罚梯度。" "限第41条第1款。" [.art41p1NurseryFine]
@[legal_model] def art41p1NurseryFineMapping :=
  art41p1NurseryFineScope.mapSingleExplicit "托育机构违反托育服务相关标准和规范的，由卫生健康主管部门责令改正，给予警告；拒不改正的，处五千元以上五万元以下的罚款；情节严重的，责令停止托育服务，并处五万元以上十万元以下的罚款。"
  [.art41p1NurseryFine]
@[norm_projection] def art41p1NurseryFineProjection :=
  art41p1NurseryFineMapping.statement .penalty "托育机构"
    (decode := art41p1NurseryFineMapping.decodeExact
      "由卫生健康主管部门责令改正，给予警告；拒不改正的，处罚款；情节严重的，责令停止托育服务，并处罚款"
      "托育机构违反托育服务相关标准和规范的，由卫生健康主管部门责令改正，给予警告；拒不改正的，处五千元以上五万元以下的罚款；情节严重的，责令停止托育服务，并处五万元以上十万元以下的罚款。")
    (prerequisites := ["违反托育服务相关标准和规范"])
    (quantityConstraint := some "拒不改正的，处五千元以上五万元以下的罚款；情节严重的，并处五万元以上十万元以下的罚款")

@[legal_model] def art41p2LifetimeBanScope : LegalModel (List FamilyAidNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 41 "2" "托育机构有虐待婴幼儿行为的，其直接负责的主管人员和其他直接责任人员终身不得从事婴幼儿照护服务；构成犯罪的，依法追究刑事责任。")
    "托育机构虐待婴幼儿的直接责任人员终身禁业并依法追刑责。" "限第41条第2款。" [.art41p2LifetimeBan]
@[legal_model] def art41p2LifetimeBanMapping :=
  art41p2LifetimeBanScope.mapSingleExplicit "托育机构有虐待婴幼儿行为的，其直接负责的主管人员和其他直接责任人员终身不得从事婴幼儿照护服务；构成犯罪的，依法追究刑事责任。"
  [.art41p2LifetimeBan]
@[norm_projection] def art41p2LifetimeBanProjection :=
  art41p2LifetimeBanMapping.statement .penalty "托育机构直接负责的主管人员和其他直接责任人员"
    (decode := art41p2LifetimeBanMapping.decodeExact "终身不得从事婴幼儿照护服务；构成犯罪的，依法追究刑事责任" "托育机构有虐待婴幼儿行为的，其直接负责的主管人员和其他直接责任人员终身不得从事婴幼儿照护服务；构成犯罪的，依法追究刑事责任。")
    (prerequisites := ["托育机构有虐待婴幼儿行为"]) (proceduralTiming := some "终身")

@[legal_model] def art46p1RemedyScope : LegalModel (List FamilyAidNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_04_039", "2021-08-20"⟩ 46 "1" "公民、法人或者其他组织认为行政机关在实施计划生育管理过程中侵犯其合法权益，可以依法申请行政复议或者提起行政诉讼。")
    "认为行政机关在计生管理中侵犯合法权益可依法申请复议或起诉。" "限第46条第1款。" [.art46p1Remedy]
@[legal_model] def art46p1RemedyMapping :=
  art46p1RemedyScope.mapSingleExplicit "公民、法人或者其他组织认为行政机关在实施计划生育管理过程中侵犯其合法权益，可以依法申请行政复议或者提起行政诉讼。" [.art46p1Remedy]
@[norm_projection] def art46p1RemedyProjection :=
  art46p1RemedyMapping.statement .right "公民、法人或者其他组织"
    (decode := art46p1RemedyMapping.decodeExact "依法申请行政复议或者提起行政诉讼" "公民、法人或者其他组织认为行政机关在实施计划生育管理过程中侵犯其合法权益，可以依法申请行政复议或者提起行政诉讼。")
    (prerequisites := ["认为行政机关在实施计划生育管理过程中侵犯其合法权益"])

end CnLaw.Semantics.Administrative.PopulationPlanningServices.FamilySupport
