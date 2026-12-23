import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国国防动员法 · 从决定到资源征用与特别措施
2026-08-28 修订，2026-10-01 施行。https://www.mod.gov.cn/gfbw/fgwx/16482045.html
第13、14条区分决定、组织实施和应急报告。第42、63–65、67、73、74条各自
核查决定后的具体条件或实际发生后的义务。各项事实须对应同一事件、对象和时点。
只判断指定法条的要件，不从应急措施推定已有动员决定，也不裁判个案效力。
-/

namespace CnLaw.Semantics.DefenseMobilization.ResourceMeasures
open CnLaw CnLaw.Organization

/-- 核对决定的威胁背景、决定机关与事项。动员令另核。 -/
@[legal_model] def decision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_055", "2026-08-28"⟩ 13 "1"
        "国家的主权、统一、领土完整、安全和发展利益遭受威胁时，全国人民代表大会常务委员会依照宪法和有关法律的规定，决定全国总动员或者局部动员。中华人民共和国主席根据全国人民代表大会常务委员会的决定，发布动员令。"
     methods := [.literal]
     conclusion := "所列国家利益遭受威胁且全国人大常委会依法作出全国总动员或局部动员决定，才确认本条决定依据。"
     scopeNote := "只查决定，不由议案或威胁推断已决定。"
     externalFacts := ["法定威胁事实、全国人大常委会就相应范围依法作出的决定。"] },
   fun threat standingDecision => threat.and standingDecision⟩

theorem decision_iff (t d) :
    decision.expected t d = .established ↔ t = .established ∧ d = .established :=
  FactStatus.and_eq_established_iff _ _

/-- 国务院、中央军事委员会组织实施的一般依据。第三项核查主席据该决定发布的动员令。 -/
@[legal_model] def ordinaryBasis :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_055", "2026-08-28"⟩ 14 "1"
        "国务院、中央军事委员会向全国人民代表大会常务委员会提出实施全国总动员或者局部动员的议案，根据全国人民代表大会常务委员会的决定和中华人民共和国主席发布的动员令，组织国防动员的实施。"
     methods := [.literal, .systematic]
     supporting := [⟨decision.reading.source, .relatedProvision, "决定与发布动员令的主体和先后关系。"⟩]
     conclusion := "一般实施须同时有法定决定和据此发布的动员令。"
     scopeNote := "仅查两机关组织实施的依据，未判断提案手续。"
     externalFacts := ["主席发布动员令的事实和依据。"] },
   fun t d order => (decision.expected t d).and order⟩

theorem implementation_iff (t d o) :
    ordinaryBasis.expected t d o = .established ↔
      (t = .established ∧ d = .established) ∧ o = .established := by
  change (decision.expected t d).and o = _ ↔ _
  rw [FactStatus.and_eq_established_iff, decision_iff]

/-- 分别输出应急许可条件和已采取该措施但欠缺同时报告的情形。 -/
@[legal_model] def emergency : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_055", "2026-08-28"⟩ 14 "2"
        "国家的主权、统一、领土完整、安全和发展利益遭受直接威胁必须立即采取应对措施时，国务院、中央军事委员会可以根据应急处置的需要，采取本法规定的必要的国防动员措施，同时向全国人民代表大会常务委员会报告。"
     methods := [.literal]
     conclusion := "直接威胁、必须立即应对、应急处置需要和本法规定的必要措施共同限定许可。报告与采取措施同时进行。"
     scopeNote := "只查国务院、中央军事委员会的应急路径，不以事先报告为许可条件。"
     externalFacts := ["法定直接威胁、紧迫性、处置需要、措施依据及必要性、实际采取、同时向全国人大常委会报告。"] },
   fun direct immediate need necessary taken reported =>
     let basis := FactStatus.all [direct, immediate, need, necessary]
     (basis, (basis.and taken).and reported.not)⟩

theorem emergency_basis (d i n m a r) :
    (emergency.expected d i n m a r).1 = .established ↔
      d = .established ∧ i = .established ∧ n = .established ∧ m = .established := by
  simp [emergency, FactStatus.all, FactStatus.and_eq_established_iff]

theorem report_missing (d i n m a r) :
    (emergency.expected d i n m a r).2 = .established ↔
      ((emergency.expected d i n m a r).1 = .established ∧ a = .established) ∧
      r = .negated := by
  cases r <;> simp [emergency, FactStatus.and_eq_established_iff, FactStatus.not]

/-- 本规则的首项为该时点国家已决定实施，可接入 decision 的结果。
授权范围针对本次调用。直接批准与受权机关批准分别取证。 -/
@[legal_model] def reserve : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_055", "2026-08-28"⟩ 42 "1"
        "战略物资按照国家有关规定调用。国家决定实施国防动员后，战略物资的调用由国务院和中央军事委员会或者其授权的机关批准。"
     methods := [.literal]
     conclusion := "决定后可由国务院和中央军事委员会批准，也可由其授权机关在授权内批准。"
     scopeNote := "只查第二句路径，决定前的调用和其他国家规定另核。"
     externalFacts := ["国家决定、两机关共同批准、有效授权覆盖本次调用、相应机关批准。"] },
   fun decided joint delegated approval => decided.and (joint.or (delegated.and approval))⟩

theorem reserve_iff (d j g a) :
    reserve.expected d j g a = .established ↔
      d = .established ∧ (j = .established ∨ (g = .established ∧ a = .established)) := by
  cases d <;> cases j <;> cases g <;> cases a <;> decide

theorem uncertain_grant (j : FactStatus) :
    reserve.expected .established j .undetermined .established =
      (if j = .established then .established else .undetermined) := by
  cases j <;> decide

/-- 三项分别核定。机构项不封闭机构范围，第三项须有法律或行政法规依据。 -/
@[legal_model, legal_non_action] inductive Exemption where
  | household | institution | otherLaw
  deriving DecidableEq

@[legal_model] def exemptions : LegalModel (List Exemption) :=
  ⟨{ source := .inEdition ⟨"cn_04_055", "2026-08-28"⟩ 65 "1"
        "下列民用资源免予征收、征用："
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_055", "2026-08-28"⟩ 65 "1.1"
        "（一）个人和家庭生活必需的物品和居住场所；", .relatedProvision, "个人和家庭。"⟩,
       ⟨.inEdition ⟨"cn_04_055", "2026-08-28"⟩ 65 "1.2"
        "（二）托育机构、幼儿园、儿童福利机构、养老机构、残疾人康复机构、救助管理机构等保障儿童、老人、残疾人和救助对象生活必需的物品和居住场所；", .relatedProvision, "机构保障对象及生活必需范围。"⟩,
       ⟨.inEdition ⟨"cn_04_055", "2026-08-28"⟩ 65 "1.3"
        "（三）法律、行政法规规定免予征收、征用的其他民用资源。", .relatedProvision, "其他免予依据。"⟩]
     conclusion := "三项各自足以免予征收和征用。"
     scopeNote := "按完整项核实，不把机构的全部财产归入免予。" },
   [.household, .institution, .otherLaw]⟩

@[legal_model] def exemptionTerms : LegalModel.EnumerationMapping exemptions where
  entries := [("个人和家庭", [.household]),
    ("保障儿童、老人、残疾人和救助对象", [.institution]),
    ("法律、行政法规", [.otherLaw])]

/-- 在已核属第63条第2款民用资源的范围内，核查县级以上人民政府的实体条件。
有无具体机关资格另查，不将储备调用的批准作为储备不能及时满足需要的证明。 -/
@[legal_model] def available : LegalModel
    (FactStatus → FactStatus → (Exemption → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_055", "2026-08-28"⟩ 63 "1"
        "国家决定实施国防动员后，储备物资无法及时满足动员需要的，县级以上人民政府可以依法对民用资源进行征收、征用。"
     methods := [.literal, .systematic]
     supporting := [⟨exemptions.reading.source, .relatedProvision, "排除法定免予资源。"⟩,
       ⟨.inEdition ⟨"cn_04_055", "2026-08-28"⟩ 63 "2"
        "本法所称民用资源，是指组织和个人所有或者使用的用于社会生产、服务和生活的设施、设备、交通工具、场所和其他资源。", .relatedProvision, "民用资源范围。"⟩]
     conclusion := "已决定实施且储备无法及时满足需要，还要排除各项免予，才通过征收、征用实体筛查。"
     scopeNote := "不判断程序是否完成，也不推出必须征收或征用。"
     externalFacts := ["国家决定、储备供应及时性与各完整免予事由。"] },
   fun decided shortfall evidence =>
     (decided.and shortfall).and
       (FactStatus.all (exemptions.expected.map fun g => (evidence g).not))⟩

theorem available_iff (d s e) :
    available.expected d s e = .established ↔
      (d = .established ∧ s = .established) ∧ ∀ g, e g = .negated := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  have hm (g : Exemption) : g ∈ exemptions.expected := by cases g <;> decide
  simp only [available, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff,
    List.forall_mem_map, hn]
  exact and_congr_right fun _ => ⟨fun h g => h g (hm g), fun h g _ => h g⟩

theorem exemption_blocks (d s e) (g : Exemption) (h : e g = FactStatus.established) :
    available.expected d s e = .negated := by
  cases g <;> simp [available, exemptions, FactStatus.all, h, FactStatus.not] <;>
    cases d <;> cases s <;> cases e .household <;> cases e .institution <;> rfl

theorem unresolved_exemption (g : Exemption) :
    available.expected .established .established
      (fun x => if x = g then .undetermined else .negated) = .undetermined := by
  cases g <;> decide

/-- 第64条第2款列明的需求单位路径。只在主体和需要均核定后评价办理情况。
第三项为实际提出相应需求，第四项为县级以上人民政府依法统一组织。 -/
@[legal_model] def procedure : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus → FactStatus → (Exemption → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_055", "2026-08-28"⟩ 64 "2"
        "需要使用民用资源的中国人民解放军现役部队和预备役部队、中国人民武装警察部队、民兵组织，应当提出征收、征用需求，由县级以上人民政府依照法律规定的权限和程序统一组织征收、征用。"
     methods := [.literal, .systematic]
     supporting := [⟨available.reading.source, .relatedProvision, "实体条件。"⟩,
       ⟨exemptions.reading.source, .relatedProvision, "资源免予。"⟩]
     conclusion := "列明单位有使用需要时应提出需求，由县级以上政府依法统一组织。提出需求本身不能替代政府组织或排除免予。"
     scopeNote := "联查第63、65条条件和本句分工。不判断未列主体的办理途径或手续瑕疵对效力的影响。"
     externalFacts := ["属于本句所列单位、使用需要、已提出需求、县级以上人民政府按法定权限和程序统一组织。"] },
   fun listed need request government d s e =>
     if listed.and need = .established then
       (available.expected d s e).and (request.and government)
     else .undetermined⟩

theorem procedure_iff (l n r g d s e) :
    procedure.expected l n r g d s e = .established ↔
      (l = .established ∧ n = .established) ∧
      ((d = .established ∧ s = .established) ∧ ∀ x, e x = .negated) ∧
      r = .established ∧ g = .established := by
  simp only [procedure, FactStatus.and_eq_established_iff]
  split <;> simp_all [FactStatus.and_eq_established_iff, available_iff]

theorem outside_procedure (l n r g d s e) (h : l ≠ FactStatus.established) :
    procedure.expected l n r g d s e = .undetermined := by
  simp [procedure, FactStatus.and_eq_established_iff, h]

/-- 对已发生的征收或征用，核查县级以上人民政府是否办齐两项手续。 -/
@[legal_model] def records : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_055", "2026-08-28"⟩ 64 "2"
        "县级以上人民政府应当对被征收、征用的民用资源予以登记并出具凭证。"
     methods := [.literal]
     conclusion := "登记、出具凭证是累积要求。"
     scopeNote := "仅查实际征收或征用后的手续。未发生或发生与否不明时不评价履行情况。"
     externalFacts := ["实际征收或征用、县级以上人民政府对该资源登记、出具凭证。"] },
   fun actual registered issued =>
     if actual = .established then registered.and issued else .undetermined⟩

theorem records_iff (x r c) :
    records.expected x r c = .established ↔
      x = .established ∧ r = .established ∧ c = .established := by
  cases x <;> simp [records, FactStatus.and_eq_established_iff]

theorem no_assumed_compliance (x r c) (h : x ≠ FactStatus.established) :
    records.expected x r c = .undetermined := by simp [records, h]

/-- 征用物使用完毕后的及时组织返还义务和改造后恢复原使用功能的先后要求。
第四项是返还前已恢复的事实。即使物已灭失，也不在此裁判义务消灭或替代。 -/
@[legal_model] def restitution : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_055", "2026-08-28"⟩ 67 "1"
        "被征用的民用资源使用完毕，县级以上人民政府应当及时组织返还；经过改造的，应当恢复原使用功能后返还；毁损、灭失的，以及因征收、征用造成直接经济损失的，给予公平、合理的补偿。"
     methods := [.literal]
     conclusion := "被征用资源用毕触发及时组织返还。若经过改造，须先恢复原使用功能，另查此步骤是否欠缺。"
     scopeNote := "第一项为县级以上人民政府的义务触发，第二项为用毕且经过改造但未满足先恢复要求，不评价逾期。"
     externalFacts := ["被征用、使用完毕、该资源经过改造、返还前恢复原使用功能。"] },
   fun requisitioned finished modified restored =>
     let due := requisitioned.and finished
     (due, (due.and modified).and restored.not)⟩

theorem restoration_pending (q f m r) :
    (restitution.expected q f m r).2 = .established ↔
      ((q = .established ∧ f = .established) ∧ m = .established) ∧ r = .negated := by
  cases r <;> simp [restitution, FactStatus.and_eq_established_iff, FactStatus.not]

/-- 损害与具有法定因果关系的直接经济损失分别查证。 -/
@[legal_model] def compensation : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_055", "2026-08-28"⟩ 67 "1"
        "毁损、灭失的，以及因征收、征用造成直接经济损失的，给予公平、合理的补偿。"
     methods := [.literal]
     conclusion := "毁损、灭失或征收征用所致直接经济损失均可触发公平合理补偿。"
     scopeNote := "毁损和灭失按被征用资源核查，直接经济损失包括征收路径。不计算数额或重复给付。"
     externalFacts := ["被征用资源毁损、灭失、因征收或征用造成的直接经济损失。"] },
   fun damage loss direct => (damage.or loss).or direct⟩

theorem compensation_iff (d l e) :
    compensation.expected d l e = .established ↔
      (d = .established ∨ l = .established) ∨ e = .established := by
  cases d <;> cases l <;> cases e <;> decide

/-- 改造后恢复功能并不排除另有直接经济损失。 -/
theorem restored_with_loss (d l) :
    restitution.expected .established .established .established .established = (.established, .negated) ∧
    compensation.expected d l .established = .established := by
  cases d <;> cases l <;> decide

/-- 第73条只核统领句，具体措施是否属于列举范围另核。 -/
@[legal_model] def specialBasis : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_055", "2026-08-28"⟩ 73 "1"
        "国家决定实施国防动员后，根据需要，可以依法在实施国防动员的区域采取下列特别措施："
     methods := [.literal]
     conclusion := "需已决定实施、确有需要且地点位于实施动员区域。"
     scopeNote := "只查共通条件，未穷尽具体措施的法定依据与实施限制。"
     externalFacts := ["国家决定、需要、实施国防动员的地域范围。"] },
   fun d need area => (d.and need).and area⟩

theorem special_iff (d n a) :
    specialBasis.expected d n a = .established ↔
      (d = .established ∧ n = .established) ∧ a = .established := by
  simp [specialBasis, FactStatus.and_eq_established_iff]

/-- 按特别措施实际覆盖范围分组，不从局部动员一词推定省内局部。 -/
@[legal_model, legal_non_action] inductive Area where
  | nationalOrProvinces | withinProvince
  deriving DecidableEq

@[legal_model] def areas : LegalModel (List Area) :=
  ⟨{ source := .inEdition ⟨"cn_04_055", "2026-08-28"⟩ 74 "1"
        "全国或者部分省、自治区、直辖市"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_055", "2026-08-28"⟩ 74 "1"
        "省、自治区、直辖市范围内的部分地区", .relatedProvision, "省内部分地区。"⟩]
     conclusion := "按两段地域表述区分组织实施层级。"
     scopeNote := "无法归入两类时保持未定。" },
   [.nationalOrProvinces, .withinProvince]⟩

@[legal_model] def areaTerms : LegalModel.EnumerationMapping areas where
  entries := [("全国或者部分省、自治区、直辖市", [.nationalOrProvinces]),
              ("省、自治区、直辖市范围内的部分地区", [.withinProvince])]

/-- 第一个结果单独检查决定机关，第二个结果联查决定与组织实施分工。
central 指国务院与中央军委组织实施，province 与 military 指相关省级政府和同级军事机关。 -/
@[legal_model] def allocation : LegalModel (Option Area → FactStatus → FactStatus →
    FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_055", "2026-08-28"⟩ 74 "1"
        "在全国或者部分省、自治区、直辖市实行特别措施，由国务院、中央军事委员会决定并组织实施；在省、自治区、直辖市范围内的部分地区实行特别措施，由国务院、中央军事委员会决定，由特别措施实施区域所在省、自治区、直辖市人民政府和同级军事机关组织实施。"
     methods := [.literal]
     conclusion := "两类均由国务院、中央军事委员会决定。第一类由两机关组织实施，第二类由所在省级政府和同级军事机关组织实施。"
     scopeNote := "只核主体分工，不判断第73条条件是否成立。地域未核时第二项未定。"
     externalFacts := ["特别措施区域、两机关决定及各主体组织实施事实。"] },
   fun area joint central province military =>
     (joint, match area with
       | some .nationalOrProvinces => joint.and central
       | some .withinProvince => joint.and (province.and military)
       | none => .undetermined)⟩

theorem allocation_iff (a j c p m) :
    (allocation.expected (some a) j c p m).2 = .established ↔
      j = .established ∧ (match a with
        | .nationalOrProvinces => c = .established
        | .withinProvince => p = .established ∧ m = .established) := by
  cases a <;> simp [allocation, FactStatus.and_eq_established_iff]

theorem unknown_area (j c p m) :
    allocation.expected none j c p m = (j, .undetermined) := rfl

theorem different_organizers (m) :
    (allocation.expected (some .nationalOrProvinces) .established .established .negated m).2 =
      .established ∧
    (allocation.expected (some .withinProvince) .established .established .negated m).2 =
      .negated := by cases m <;> decide

example :
    restitution.expected .negated .established .established .negated = (.negated, .negated) ∧
    restitution.expected .established .established .established .undetermined =
      (.established, .undetermined) ∧
    procedure.expected .established .established .established .negated
      .established .established (fun _ => .negated) = .negated := by decide

example :
    ordinaryBasis.expected .established .established .negated = .negated ∧
    emergency.expected .established .established .established .established
      .established .undetermined = (.established, .undetermined) ∧
    records.expected .established .established .negated = .negated ∧
    available.expected .established .negated (fun _ => .negated) = .negated ∧
    available.expected .established .established (fun _ => .negated) = .established := by decide

-- 同一版的主条和辅助项定位回归，防止复用引文时串条。
example :
    [decision.reading, ordinaryBasis.reading, emergency.reading, reserve.reading,
     available.reading, procedure.reading, records.reading, exemptions.reading,
     restitution.reading, compensation.reading, specialBasis.reading, areas.reading,
     allocation.reading].map (fun r => r.source.provision.article) =
      [13, 14, 14, 42, 63, 64, 64, 65, 67, 67, 73, 74, 74] := by rfl

example :
    (exemptions.reading.supporting ++ available.reading.supporting ++ areas.reading.supporting).map
      (fun x => (x.source.provision.article, x.source.provision.paragraph)) =
      [(65, "1.1"), (65, "1.2"), (65, "1.3"), (65, "1"), (63, "2"), (74, "1")] := by rfl

/-! ## 逐条原文—规则机器核验投影（第 13、14、42、63、64、65、67、73、74 条） -/

/-- 第 13、14、42、63、64、65、67、73、74 条各规范分句的语义枚举。 -/
@[legal_model, legal_non_action] inductive ResourceClause where
  | art13NpcscDecision
  | art13PresidentOrder
  | art14p1Proposal
  | art14p1Implementation
  | art14p2EmergencyMeasure
  | art14p2SimultaneousReport
  | art42GeneralCall
  | art42MobilizedApproval
  | art63p1RequisitionPower
  | art63p2CivilianResourceDef
  | art64p1AcceptObligation
  | art64p2ForcesDemand
  | art64p2GovUnifiedOrganize
  | art64p2RegisterAndReceipt
  | art65ExemptionStem
  | art67p1Return
  | art67p1RestoreBeforeReturn
  | art67p1FairCompensation
  | art67p2FundingExecution
  | art73Stem
  | art73Item1IndustryControl
  | art73Item2MovementLimits
  | art73Item3SpecialWorkSystem
  | art73Item4PriorityTransport
  | art73Item5OtherSpecial
  | art74NationalOrProvince
  | art74WithinProvinceDecision
  | art74WithinProvinceExecute
  deriving DecidableEq, Repr

@[legal_model] def art13NpcscModel : LegalModel (List ResourceClause) :=
  (decision.reading.source.atPosition 13 "1"
    "国家的主权、统一、领土完整、安全和发展利益遭受威胁时，全国人民代表大会常务委员会依照宪法和有关法律的规定，决定全国总动员或者局部动员。").literalModel
    "国家核心利益遭受威胁时全国人大常委会依法决定全国总动员或者局部动员。" "仅第 13 条前句。" [.art13NpcscDecision]
@[legal_model] def art13NpcscMap : LegalModel.EnumerationMapping art13NpcscModel :=
  art13NpcscModel.mapSingleExplicit "国家的主权、统一、领土完整、安全和发展利益遭受威胁时，全国人民代表大会常务委员会依照宪法和有关法律的规定，决定全国总动员或者局部动员"
  [.art13NpcscDecision]
@[norm_projection] def art13NpcscProjection : LegalModel.EnumerationProjection art13NpcscModel :=
  art13NpcscMap.statement .authority "全国人民代表大会常务委员会"
    (decode := art13NpcscMap.decodeExact "决定全国总动员或者局部动员"
      "国家的主权、统一、领土完整、安全和发展利益遭受威胁时，全国人民代表大会常务委员会依照宪法和有关法律的规定，决定全国总动员或者局部动员")
    (prerequisites := ["国家的主权、统一、领土完整、安全和发展利益遭受威胁时"])

@[legal_model] def art13PresidentModel : LegalModel (List ResourceClause) :=
  (decision.reading.source.atPosition 13 "1"
    "中华人民共和国主席根据全国人民代表大会常务委员会的决定，发布动员令。").literalModel
    "中华人民共和国主席根据全国人大常委会的决定发布动员令。" "仅第 13 条后句。" [.art13PresidentOrder]
@[legal_model] def art13PresidentMap : LegalModel.EnumerationMapping art13PresidentModel :=
  art13PresidentModel.mapSingleExplicit "中华人民共和国主席根据全国人民代表大会常务委员会的决定，发布动员令" [.art13PresidentOrder]
@[norm_projection] def art13PresidentProjection : LegalModel.EnumerationProjection art13PresidentModel :=
  art13PresidentMap.statement .authority "中华人民共和国主席"
    (decode := art13PresidentMap.decodeExact "发布动员令"
      "中华人民共和国主席根据全国人民代表大会常务委员会的决定，发布动员令")
    (prerequisites := ["根据全国人民代表大会常务委员会的决定"])

@[legal_model] def art14p1ProposalModel : LegalModel (List ResourceClause) :=
  (ordinaryBasis.reading.source.atPosition 14 "1"
    "国务院、中央军事委员会向全国人民代表大会常务委员会提出实施全国总动员或者局部动员的议案").literalModel
    "国务院、中央军事委员会向全国人大常委会提出动员议案。" "仅第 14 条第 1 款前句。" [.art14p1Proposal]
@[legal_model] def art14p1ProposalMap : LegalModel.EnumerationMapping art14p1ProposalModel :=
  art14p1ProposalModel.mapSingleExplicit "国务院、中央军事委员会向全国人民代表大会常务委员会提出实施全国总动员或者局部动员的议案" [.art14p1Proposal]
@[norm_projection] def art14p1ProposalProjection : LegalModel.EnumerationProjection art14p1ProposalModel :=
  art14p1ProposalMap.statement .authority "国务院、中央军事委员会"
    (decode := art14p1ProposalMap.decodeExact "向全国人民代表大会常务委员会提出实施全国总动员或者局部动员的议案"
      "国务院、中央军事委员会向全国人民代表大会常务委员会提出实施全国总动员或者局部动员的议案")

@[legal_model] def art14p1ImplModel : LegalModel (List ResourceClause) :=
  (ordinaryBasis.reading.source.atPosition 14 "1"
    "根据全国人民代表大会常务委员会的决定和中华人民共和国主席发布的动员令，组织国防动员的实施。").literalModel
    "根据决定和动员令组织国防动员实施。" "仅第 14 条第 1 款后句。" [.art14p1Implementation]
@[legal_model] def art14p1ImplMap : LegalModel.EnumerationMapping art14p1ImplModel :=
  art14p1ImplModel.mapSingleExplicit "根据全国人民代表大会常务委员会的决定和中华人民共和国主席发布的动员令，组织国防动员的实施" [.art14p1Implementation]
@[norm_projection] def art14p1ImplProjection : LegalModel.EnumerationProjection art14p1ImplModel :=
  art14p1ImplMap.statement .duty "国务院、中央军事委员会"
    (decode := art14p1ImplMap.decodeExact "组织国防动员的实施"
      "根据全国人民代表大会常务委员会的决定和中华人民共和国主席发布的动员令，组织国防动员的实施")
    (prerequisites := ["根据全国人民代表大会常务委员会的决定和中华人民共和国主席发布的动员令"])

@[legal_model] def art14p2MeasureModel : LegalModel (List ResourceClause) :=
  (emergency.reading.source.atPosition 14 "2"
    "国家的主权、统一、领土完整、安全和发展利益遭受直接威胁必须立即采取应对措施时，国务院、中央军事委员会可以根据应急处置的需要，采取本法规定的必要的国防动员措施").literalModel
    "遭受直接威胁须立即应对时，国务院和中央军委可根据应急需要采取必要国防动员措施。" "仅第 14 条第 2 款前句。" [.art14p2EmergencyMeasure]
@[legal_model] def art14p2MeasureMap : LegalModel.EnumerationMapping art14p2MeasureModel :=
  art14p2MeasureModel.mapSingleExplicit "国家的主权、统一、领土完整、安全和发展利益遭受直接威胁必须立即采取应对措施时，国务院、中央军事委员会可以根据应急处置的需要，采取本法规定的必要的国防动员措施"
  [.art14p2EmergencyMeasure]
@[norm_projection] def art14p2MeasureProjection : LegalModel.EnumerationProjection art14p2MeasureModel :=
  art14p2MeasureMap.statement .authority "国务院、中央军事委员会"
    (decode := art14p2MeasureMap.decodeExact "采取本法规定的必要的国防动员措施"
      "国家的主权、统一、领土完整、安全和发展利益遭受直接威胁必须立即采取应对措施时，国务院、中央军事委员会可以根据应急处置的需要，采取本法规定的必要的国防动员措施")
    (prerequisites := ["国家的主权、统一、领土完整、安全和发展利益遭受直接威胁必须立即采取应对措施时"])

@[legal_model] def art14p2ReportModel : LegalModel (List ResourceClause) :=
  (emergency.reading.source.atPosition 14 "2" "同时向全国人民代表大会常务委员会报告。").literalModel
    "采取应急措施同时向全国人大常委会报告。" "仅第 14 条第 2 款后句。" [.art14p2SimultaneousReport]
@[legal_model] def art14p2ReportMap : LegalModel.EnumerationMapping art14p2ReportModel :=
  art14p2ReportModel.mapSingleExplicit "同时向全国人民代表大会常务委员会报告" [.art14p2SimultaneousReport]
@[norm_projection] def art14p2ReportProjection : LegalModel.EnumerationProjection art14p2ReportModel :=
  art14p2ReportMap.statement .duty "国务院、中央军事委员会"
    (decode := art14p2ReportMap.decodeExact "向全国人民代表大会常务委员会报告"
      "同时向全国人民代表大会常务委员会报告")
    (prerequisites := ["采取本法规定的必要的国防动员措施"])
    (proceduralTiming := some "同时")

@[legal_model] def art42GeneralModel : LegalModel (List ResourceClause) :=
  (reserve.reading.source.atPosition 42 "1" "战略物资按照国家有关规定调用。").literalModel
    "战略物资按照国家有关规定调用。" "仅第 42 条前句。" [.art42GeneralCall]
@[legal_model] def art42GeneralMap : LegalModel.EnumerationMapping art42GeneralModel :=
  art42GeneralModel.mapSingleExplicit "战略物资按照国家有关规定调用" [.art42GeneralCall]
@[norm_projection] def art42GeneralProjection : LegalModel.EnumerationProjection art42GeneralModel :=
  art42GeneralMap.statement .procedure "战略物资调用机关"
    (decode := art42GeneralMap.decodeExact "战略物资按照国家有关规定调用" "战略物资按照国家有关规定调用")

@[legal_model] def art42ApproveModel : LegalModel (List ResourceClause) :=
  (reserve.reading.source.atPosition 42 "1"
    "国家决定实施国防动员后，战略物资的调用由国务院和中央军事委员会或者其授权的机关批准。").literalModel
    "动员决定后战略物资调用由国务院和中央军委或其授权机关批准。" "仅第 42 条后句。" [.art42MobilizedApproval]
@[legal_model] def art42ApproveMap : LegalModel.EnumerationMapping art42ApproveModel :=
  art42ApproveModel.mapSingleExplicit "国家决定实施国防动员后，战略物资的调用由国务院和中央军事委员会或者其授权的机关批准" [.art42MobilizedApproval]
@[norm_projection] def art42ApproveProjection : LegalModel.EnumerationProjection art42ApproveModel :=
  art42ApproveMap.statement .authority "国务院和中央军事委员会或者其授权的机关"
    (decode := art42ApproveMap.decodeExact "批准战略物资的调用"
      "国家决定实施国防动员后，战略物资的调用由国务院和中央军事委员会或者其授权的机关批准")
    (prerequisites := ["国家决定实施国防动员后"])

@[legal_model] def art63p1Model : LegalModel (List ResourceClause) :=
  available.reading.source.literalModel
    "储备物资无法及时满足动员需要时，县级以上人民政府可以依法对民用资源征收、征用。" "仅第 63 条第 1 款。" [.art63p1RequisitionPower]
@[legal_model] def art63p1Map : LegalModel.EnumerationMapping art63p1Model :=
  art63p1Model.mapSingleExplicit "国家决定实施国防动员后，储备物资无法及时满足动员需要的，县级以上人民政府可以依法对民用资源进行征收、征用" [.art63p1RequisitionPower]
@[norm_projection] def art63p1Projection : LegalModel.EnumerationProjection art63p1Model :=
  art63p1Map.statement .authority "县级以上人民政府"
    (decode := art63p1Map.decodeExact "对民用资源进行征收、征用"
      "国家决定实施国防动员后，储备物资无法及时满足动员需要的，县级以上人民政府可以依法对民用资源进行征收、征用")
    (prerequisites := ["国家决定实施国防动员后", "储备物资无法及时满足动员需要"])

@[legal_model] def art63p2Model : LegalModel (List ResourceClause) :=
  (available.reading.source.atPosition 63 "2"
    "本法所称民用资源，是指组织和个人所有或者使用的用于社会生产、服务和生活的设施、设备、交通工具、场所和其他资源。").literalModel
    "界定民用资源的法定外延。" "仅第 63 条第 2 款。" [.art63p2CivilianResourceDef]
@[legal_model] def art63p2Map : LegalModel.EnumerationMapping art63p2Model :=
  art63p2Model.mapSingleExplicit "本法所称民用资源，是指组织和个人所有或者使用的用于社会生产、服务和生活的设施、设备、交通工具、场所和其他资源"
  [.art63p2CivilianResourceDef]
@[norm_projection] def art63p2Projection : LegalModel.EnumerationProjection art63p2Model :=
  art63p2Map.statement .composition "本法"
    (decode := art63p2Map.decodeExact "界定民用资源的法定概念，即组织和个人所有或者使用的用于社会生产、服务和生活的设施、设备、交通工具、场所和其他资源"
      "本法所称民用资源，是指组织和个人所有或者使用的用于社会生产、服务和生活的设施、设备、交通工具、场所和其他资源")
    (territorialScope := some "国防动员法适用范围")

@[legal_model] def art64p1Model : LegalModel (List ResourceClause) :=
  (procedure.reading.source.atPosition 64 "1" "任何组织和个人都有接受依法征收、征用民用资源的义务。").literalModel
    "任何组织和个人均有接受依法征收、征用民用资源的义务。" "仅第 64 条第 1 款。" [.art64p1AcceptObligation]
@[legal_model] def art64p1Map : LegalModel.EnumerationMapping art64p1Model :=
  art64p1Model.mapSingleExplicit "任何组织和个人都有接受依法征收、征用民用资源的义务" [.art64p1AcceptObligation]
@[norm_projection] def art64p1Projection : LegalModel.EnumerationProjection art64p1Model :=
  art64p1Map.statement .duty "任何组织和个人"
    (decode := art64p1Map.decodeExact "接受依法征收、征用民用资源的义务" "任何组织和个人都有接受依法征收、征用民用资源的义务")

@[legal_model] def art64p2DemandModel : LegalModel (List ResourceClause) :=
  (procedure.reading.source.atPosition 64 "2"
    "需要使用民用资源的中国人民解放军现役部队和预备役部队、中国人民武装警察部队、民兵组织，应当提出征收、征用需求").literalModel
    "需要使用民用资源的武装力量与民兵组织应当提出征收、征用需求。" "仅第 64 条第 2 款第一分句。" [.art64p2ForcesDemand]
@[legal_model] def art64p2DemandMap : LegalModel.EnumerationMapping art64p2DemandModel :=
  art64p2DemandModel.mapSingleExplicit "需要使用民用资源的中国人民解放军现役部队和预备役部队、中国人民武装警察部队、民兵组织，应当提出征收、征用需求" [.art64p2ForcesDemand]
@[norm_projection] def art64p2DemandProjection : LegalModel.EnumerationProjection art64p2DemandModel :=
  art64p2DemandMap.statement .duty "中国人民解放军现役部队和预备役部队、中国人民武装警察部队、民兵组织"
    (decode := art64p2DemandMap.decodeExact "提出征收、征用需求"
      "需要使用民用资源的中国人民解放军现役部队和预备役部队、中国人民武装警察部队、民兵组织，应当提出征收、征用需求")
    (prerequisites := ["需要使用民用资源"])

@[legal_model] def art64p2OrganizeModel : LegalModel (List ResourceClause) :=
  (procedure.reading.source.atPosition 64 "2"
    "由县级以上人民政府依照法律规定的权限和程序统一组织征收、征用。").literalModel
    "县级以上人民政府依法定权限和程序统一组织征收、征用。" "仅第 64 条第 2 款第二分句。" [.art64p2GovUnifiedOrganize]
@[legal_model] def art64p2OrganizeMap : LegalModel.EnumerationMapping art64p2OrganizeModel :=
  art64p2OrganizeModel.mapSingleExplicit "由县级以上人民政府依照法律规定的权限和程序统一组织征收、征用" [.art64p2GovUnifiedOrganize]
@[norm_projection] def art64p2OrganizeProjection : LegalModel.EnumerationProjection art64p2OrganizeModel :=
  art64p2OrganizeMap.statement .authority "县级以上人民政府"
    (decode := art64p2OrganizeMap.decodeExact "统一组织征收、征用"
      "由县级以上人民政府依照法律规定的权限和程序统一组织征收、征用")
    (prerequisites := ["依照法律规定的权限和程序"])

@[legal_model] def art64p2RecordModel : LegalModel (List ResourceClause) :=
  records.reading.source.literalModel
    "县级以上人民政府应当对被征收、征用的民用资源予以登记并出具凭证。" "仅第 64 条第 2 款末句。" [.art64p2RegisterAndReceipt]
@[legal_model] def art64p2RecordMap : LegalModel.EnumerationMapping art64p2RecordModel :=
  art64p2RecordModel.mapSingleExplicit "县级以上人民政府应当对被征收、征用的民用资源予以登记并出具凭证" [.art64p2RegisterAndReceipt]
@[norm_projection] def art64p2RecordProjection : LegalModel.EnumerationProjection art64p2RecordModel :=
  art64p2RecordMap.statement .duty "县级以上人民政府"
    (decode := art64p2RecordMap.decodeExact "对被征收、征用的民用资源予以登记并出具凭证"
      "县级以上人民政府应当对被征收、征用的民用资源予以登记并出具凭证")

@[legal_model] def art65StemModel : LegalModel (List ResourceClause) :=
  exemptions.reading.source.literalModel
    "下列民用资源免予征收、征用。" "仅第 65 条统领句。" [.art65ExemptionStem]
@[legal_model] def art65StemMap : LegalModel.EnumerationMapping art65StemModel :=
  art65StemModel.mapSingleExplicit "下列民用资源免予征收、征用" [.art65ExemptionStem]
@[norm_projection] def art65StemProjection : LegalModel.EnumerationProjection art65StemModel :=
  art65StemMap.statement .exemption "民用资源"
    (decode := art65StemMap.decodeExact "免予征收、征用" "下列民用资源免予征收、征用")
    (exceptions := [
      "个人和家庭生活必需的物品和居住场所",
      "托育机构、幼儿园、儿童福利机构、养老机构、残疾人康复机构、救助管理机构等保障儿童、老人、残疾人和救助对象生活必需的物品和居住场所",
      "法律、行政法规规定免予征收、征用的其他民用资源"])

@[legal_model] def art65Item1Model : LegalModel (List Exemption) :=
  (exemptions.reading.source.atPosition 65 "1.1" "（一）个人和家庭生活必需的物品和居住场所；").literalModel
    "个人和家庭生活必需品与居住场所免予征收征用。" "第 65 条第（一）项。" [.household]
@[legal_model] def art65Item1Map : LegalModel.EnumerationMapping art65Item1Model :=
  art65Item1Model.mapSingleExplicit "个人和家庭生活必需的物品和居住场所" [.household]

@[legal_model] def art65Item2Model : LegalModel (List Exemption) :=
  (exemptions.reading.source.atPosition 65 "1.2"
    "（二）托育机构、幼儿园、儿童福利机构、养老机构、残疾人康复机构、救助管理机构等保障儿童、老人、残疾人和救助对象生活必需的物品和居住场所；").literalModel
    "社会照护福利救助机构保障对象生活必需品与居住场所免予征收征用。" "第 65 条第（二）项。" [.institution]
@[legal_model] def art65Item2Map : LegalModel.EnumerationMapping art65Item2Model :=
  art65Item2Model.mapSingleExplicit "托育机构、幼儿园、儿童福利机构、养老机构、残疾人康复机构、救助管理机构等保障儿童、老人、残疾人和救助对象生活必需的物品和居住场所" [.institution]

@[legal_model] def art65Item3Model : LegalModel (List Exemption) :=
  (exemptions.reading.source.atPosition 65 "1.3" "（三）法律、行政法规规定免予征收、征用的其他民用资源。").literalModel
    "法律、行政法规规定免予征收、征用的其他民用资源。" "第 65 条第（三）项。" [.otherLaw]
@[legal_model] def art65Item3Map : LegalModel.EnumerationMapping art65Item3Model :=
  art65Item3Model.mapSingleExplicit "法律、行政法规规定免予征收、征用的其他民用资源" [.otherLaw]

@[legal_model] def art67p1ReturnModel : LegalModel (List ResourceClause) :=
  (restitution.reading.source.atPosition 67 "1" "被征用的民用资源使用完毕，县级以上人民政府应当及时组织返还").literalModel
    "被征用民用资源使用完毕应及时组织返还。" "仅第 67 条第 1 款第一分句。" [.art67p1Return]
@[legal_model] def art67p1ReturnMap : LegalModel.EnumerationMapping art67p1ReturnModel :=
  art67p1ReturnModel.mapSingleExplicit "被征用的民用资源使用完毕，县级以上人民政府应当及时组织返还" [.art67p1Return]
@[norm_projection] def art67p1ReturnProjection : LegalModel.EnumerationProjection art67p1ReturnModel :=
  art67p1ReturnMap.statement .duty "县级以上人民政府"
    (decode := art67p1ReturnMap.decodeExact "及时组织返还"
      "被征用的民用资源使用完毕，县级以上人民政府应当及时组织返还")
    (prerequisites := ["被征用的民用资源使用完毕"])
    (proceduralTiming := some "及时")

@[legal_model] def art67p1RestoreModel : LegalModel (List ResourceClause) :=
  (restitution.reading.source.atPosition 67 "1" "经过改造的，应当恢复原使用功能后返还").literalModel
    "经过改造的应当恢复原使用功能后返还。" "仅第 67 条第 1 款第二分句。" [.art67p1RestoreBeforeReturn]
@[legal_model] def art67p1RestoreMap : LegalModel.EnumerationMapping art67p1RestoreModel :=
  art67p1RestoreModel.mapSingleExplicit "经过改造的，应当恢复原使用功能后返还" [.art67p1RestoreBeforeReturn]
@[norm_projection] def art67p1RestoreProjection : LegalModel.EnumerationProjection art67p1RestoreModel :=
  art67p1RestoreMap.statement .duty "县级以上人民政府"
    (decode := art67p1RestoreMap.decodeExact "恢复原使用功能后返还" "经过改造的，应当恢复原使用功能后返还")
    (prerequisites := ["经过改造"])

@[legal_model] def art67p1CompModel : LegalModel (List ResourceClause) :=
  compensation.reading.source.literalModel
    "毁损、灭失及因征收征用造成直接经济损失的给予公平合理补偿。" "仅第 67 条第 1 款末分句。" [.art67p1FairCompensation]
@[legal_model] def art67p1CompMap : LegalModel.EnumerationMapping art67p1CompModel :=
  art67p1CompModel.mapSingleExplicit "毁损、灭失的，以及因征收、征用造成直接经济损失的，给予公平、合理的补偿" [.art67p1FairCompensation]

@[legal_model] def art67p2Model : LegalModel (List ResourceClause) :=
  (restitution.reading.source.atPosition 67 "2" "民用资源征收、征用与补偿经费，按照国家有关规定执行。").literalModel
    "民用资源征收、征用与补偿经费按照国家有关规定执行。" "仅第 67 条第 2 款。" [.art67p2FundingExecution]
@[legal_model] def art67p2Map : LegalModel.EnumerationMapping art67p2Model :=
  art67p2Model.mapSingleExplicit "民用资源征收、征用与补偿经费，按照国家有关规定执行" [.art67p2FundingExecution]
@[norm_projection] def art67p2Projection : LegalModel.EnumerationProjection art67p2Model :=
  art67p2Map.statement .procedure "民用资源征收、征用与补偿经费的管理执行单位"
    (decode := art67p2Map.decodeExact "民用资源征收、征用与补偿经费按照国家有关规定执行"
      "民用资源征收、征用与补偿经费，按照国家有关规定执行")
    (prerequisites := ["涉及民用资源征收、征用与补偿经费"])
    (territorialScope := some "民用资源征收、征用与补偿经费")

@[legal_model] def art73StemModel : LegalModel (List ResourceClause) :=
  specialBasis.reading.source.literalModel
    "国家决定实施国防动员后可在实施国防动员区域采取下列特别措施。" "仅第 73 条统领句。" [.art73Stem]
@[legal_model] def art73StemMap : LegalModel.EnumerationMapping art73StemModel :=
  art73StemModel.mapSingleExplicit "国家决定实施国防动员后，根据需要，可以依法在实施国防动员的区域采取下列特别措施" [.art73Stem]
@[norm_projection] def art73StemProjection : LegalModel.EnumerationProjection art73StemModel :=
  art73StemMap.statement .permission "国家"
    (decode := art73StemMap.decodeExact "依法在实施国防动员的区域采取特别措施"
      "国家决定实施国防动员后，根据需要，可以依法在实施国防动员的区域采取下列特别措施")
    (prerequisites := ["国家决定实施国防动员后", "根据需要"])
    (territorialScope := some "实施国防动员的区域")

@[legal_model] def art73Item1Model : LegalModel (List ResourceClause) :=
  (specialBasis.reading.source.atPosition 73 "1"
    "对金融、交通运输、邮政、电信、新闻出版、广播电视、信息网络、无线电、能源水源供应、医药卫生、食品和粮食供应、商业贸易等行业实行管制；").literalModel
    "对重点行业实行管制。" "仅第 73 条第（一）项。" [.art73Item1IndustryControl]
@[legal_model] def art73Item1Map : LegalModel.EnumerationMapping art73Item1Model :=
  art73Item1Model.mapSingleExplicit "对金融、交通运输、邮政、电信、新闻出版、广播电视、信息网络、无线电、能源水源供应、医药卫生、食品和粮食供应、商业贸易等行业实行管制"
  [.art73Item1IndustryControl]
@[norm_projection] def art73Item1Projection : LegalModel.EnumerationProjection art73Item1Model :=
  art73Item1Map.statement .permission "国家"
    (decode := art73Item1Map.decodeExact
      "对金融、交通运输、邮政、电信、新闻出版、广播电视、信息网络、无线电、能源水源供应、医药卫生、食品和粮食供应、商业贸易等行业实行管制"
      "对金融、交通运输、邮政、电信、新闻出版、广播电视、信息网络、无线电、能源水源供应、医药卫生、食品和粮食供应、商业贸易等行业实行管制")
    (prerequisites := ["国家决定实施国防动员后", "根据需要"])
    (territorialScope := some "实施国防动员的区域")

@[legal_model] def art73Item2Model : LegalModel (List ResourceClause) :=
  (specialBasis.reading.source.atPosition 73 "1"
    "对人员活动的区域、时间、方式以及物资、运载工具进出的区域进行必要的限制；").literalModel
    "对人员活动及物资运载工具进出区域进行必要限制。" "仅第 73 条第（二）项。" [.art73Item2MovementLimits]
@[legal_model] def art73Item2Map : LegalModel.EnumerationMapping art73Item2Model :=
  art73Item2Model.mapSingleExplicit "对人员活动的区域、时间、方式以及物资、运载工具进出的区域进行必要的限制" [.art73Item2MovementLimits]
@[norm_projection] def art73Item2Projection : LegalModel.EnumerationProjection art73Item2Model :=
  art73Item2Map.statement .permission "国家"
    (decode := art73Item2Map.decodeExact "对人员活动的区域、时间、方式以及物资、运载工具进出的区域进行必要的限制"
      "对人员活动的区域、时间、方式以及物资、运载工具进出的区域进行必要的限制")
    (prerequisites := ["国家决定实施国防动员后", "根据需要"])
    (territorialScope := some "实施国防动员的区域")

@[legal_model] def art73Item3Model : LegalModel (List ResourceClause) :=
  (specialBasis.reading.source.atPosition 73 "1" "在机关、团体和企业事业单位实行特殊工作制度；").literalModel
    "在机关、团体和企业事业单位实行特殊工作制度。" "仅第 73 条第（三）项。" [.art73Item3SpecialWorkSystem]
@[legal_model] def art73Item3Map : LegalModel.EnumerationMapping art73Item3Model :=
  art73Item3Model.mapSingleExplicit "在机关、团体和企业事业单位实行特殊工作制度" [.art73Item3SpecialWorkSystem]
@[norm_projection] def art73Item3Projection : LegalModel.EnumerationProjection art73Item3Model :=
  art73Item3Map.statement .permission "国家"
    (decode := art73Item3Map.decodeExact "在机关、团体和企业事业单位实行特殊工作制度"
      "在机关、团体和企业事业单位实行特殊工作制度")
    (prerequisites := ["国家决定实施国防动员后", "根据需要"])
    (territorialScope := some "实施国防动员的区域")

@[legal_model] def art73Item4Model : LegalModel (List ResourceClause) :=
  (specialBasis.reading.source.atPosition 73 "1" "为武装力量优先提供各种交通保障；").literalModel
    "为武装力量优先提供各种交通保障。" "仅第 73 条第（四）项。" [.art73Item4PriorityTransport]
@[legal_model] def art73Item4Map : LegalModel.EnumerationMapping art73Item4Model :=
  art73Item4Model.mapSingleExplicit "为武装力量优先提供各种交通保障" [.art73Item4PriorityTransport]
@[norm_projection] def art73Item4Projection : LegalModel.EnumerationProjection art73Item4Model :=
  art73Item4Map.statement .permission "国家"
    (decode := art73Item4Map.decodeExact "为武装力量优先提供各种交通保障" "为武装力量优先提供各种交通保障")
    (prerequisites := ["国家决定实施国防动员后", "根据需要"])
    (territorialScope := some "实施国防动员的区域")

@[legal_model] def art73Item5Model : LegalModel (List ResourceClause) :=
  (specialBasis.reading.source.atPosition 73 "1" "需要采取的其他特别措施。").literalModel
    "需要采取的其他特别措施。" "仅第 73 条第（五）项。" [.art73Item5OtherSpecial]
@[legal_model] def art73Item5Map : LegalModel.EnumerationMapping art73Item5Model :=
  art73Item5Model.mapSingleExplicit "需要采取的其他特别措施" [.art73Item5OtherSpecial]
@[norm_projection] def art73Item5Projection : LegalModel.EnumerationProjection art73Item5Model :=
  art73Item5Map.statement .permission "国家"
    (decode := art73Item5Map.decodeExact "采取需要采取的其他特别措施" "需要采取的其他特别措施")
    (prerequisites := ["国家决定实施国防动员后", "根据需要"])
    (territorialScope := some "实施国防动员的区域")

@[legal_model] def art74NationalModel : LegalModel (List ResourceClause) :=
  (allocation.reading.source.atPosition 74 "1"
    "在全国或者部分省、自治区、直辖市实行特别措施，由国务院、中央军事委员会决定并组织实施；").literalModel
    "在全国或部分省级区域实行特别措施由国务院和中央军委决定并组织实施。" "仅第 74 条第一分句。" [.art74NationalOrProvince]
@[legal_model] def art74NationalMap : LegalModel.EnumerationMapping art74NationalModel :=
  art74NationalModel.mapSingleExplicit "在全国或者部分省、自治区、直辖市实行特别措施，由国务院、中央军事委员会决定并组织实施" [.art74NationalOrProvince]
@[norm_projection] def art74NationalProjection : LegalModel.EnumerationProjection art74NationalModel :=
  art74NationalMap.statement .authority "国务院、中央军事委员会"
    (decode := art74NationalMap.decodeExact "决定并组织实施在全国或者部分省、自治区、直辖市实行特别措施"
      "在全国或者部分省、自治区、直辖市实行特别措施，由国务院、中央军事委员会决定并组织实施")
    (territorialScope := some "全国或者部分省、自治区、直辖市")

@[legal_model] def art74LocalDecideModel : LegalModel (List ResourceClause) :=
  (allocation.reading.source.atPosition 74 "1"
    "在省、自治区、直辖市范围内的部分地区实行特别措施，由国务院、中央军事委员会决定，").literalModel
    "在省内部分地区实行特别措施由国务院和中央军委决定。" "仅第 74 条第二分句。" [.art74WithinProvinceDecision]
@[legal_model] def art74LocalDecideMap : LegalModel.EnumerationMapping art74LocalDecideModel :=
  art74LocalDecideModel.mapSingleExplicit "在省、自治区、直辖市范围内的部分地区实行特别措施，由国务院、中央军事委员会决定" [.art74WithinProvinceDecision]
@[norm_projection] def art74LocalDecideProjection : LegalModel.EnumerationProjection art74LocalDecideModel :=
  art74LocalDecideMap.statement .authority "国务院、中央军事委员会"
    (decode := art74LocalDecideMap.decodeExact "决定在省、自治区、直辖市范围内的部分地区实行特别措施"
      "在省、自治区、直辖市范围内的部分地区实行特别措施，由国务院、中央军事委员会决定")
    (territorialScope := some "省、自治区、直辖市范围内的部分地区")

@[legal_model] def art74LocalExecModel : LegalModel (List ResourceClause) :=
  (allocation.reading.source.atPosition 74 "1"
    "由特别措施实施区域所在省、自治区、直辖市人民政府和同级军事机关组织实施。").literalModel
    "省内部分地区特别措施由所在省级人民政府和同级军事机关组织实施。" "仅第 74 条末分句。" [.art74WithinProvinceExecute]
@[legal_model] def art74LocalExecMap : LegalModel.EnumerationMapping art74LocalExecModel :=
  art74LocalExecModel.mapSingleExplicit "由特别措施实施区域所在省、自治区、直辖市人民政府和同级军事机关组织实施" [.art74WithinProvinceExecute]
@[norm_projection] def art74LocalExecProjection : LegalModel.EnumerationProjection art74LocalExecModel :=
  art74LocalExecMap.statement .authority "特别措施实施区域所在省、自治区、直辖市人民政府和同级军事机关"
    (decode := art74LocalExecMap.decodeExact "组织实施特别措施"
      "由特别措施实施区域所在省、自治区、直辖市人民政府和同级军事机关组织实施")
    (prerequisites := ["国务院、中央军事委员会决定在省、自治区、直辖市范围内的部分地区实行特别措施"])
    (territorialScope := some "特别措施实施区域")

end CnLaw.Semantics.DefenseMobilization.ResourceMeasures
