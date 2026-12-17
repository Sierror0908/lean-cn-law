import CnLaw.Kernel.LegalModel.Attributes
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

end CnLaw.Semantics.DefenseMobilization.ResourceMeasures
