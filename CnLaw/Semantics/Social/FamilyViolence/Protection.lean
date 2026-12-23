import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国反家庭暴力法》从发现危险到司法保护
2015-12-27 通过，2016-03-01 施行。第14、15、21、23、30条。
https://sfj.lf.gov.cn/system/2025/12/01/030367636.shtml

先按条文区分主体，再核报告、安置、监护资格撤销、代请与延长。
每次审查一个身份和一条路径。未列名不推出禁止，未核定的事实保留未定。
-/

namespace CnLaw.Semantics.Social.FamilyViolence.Protection
open CnLaw CnLaw.Organization FactStatus
open CnLaw.Semantics.Constitution.LocalOrgans CnLaw.Semantics.OrganizationAuthority

/-- 主体身份和安置去处按条款分别取用。工作人员报案时填所属单位。 -/
@[legal_model, legal_non_action] inductive Role where
  | school | kindergarten | medical | residents | villagers | socialWork | relief | welfare
  | shelter | relative | countyCivilAffairs | police | womensFederation
  deriving DecidableEq, Repr

@[legal_model] def reporters : LegalModel (List Role) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 14, "1"⟩,
        "学校、幼儿园、医疗机构、居民委员会、村民委员会、社会工作服务机构、救助管理机构、福利机构"⟩
     methods := [.literal]
     conclusion := "列出报案单位。工作人员按所属单位核对。"
     scopeNote := "逐一核对第14条列名身份，不据此认定个案资格。" },
   [.school, .kindergarten, .medical, .residents, .villagers, .socialWork, .relief, .welfare]⟩

@[legal_model] def reportersMapping : LegalModel.EnumerationMapping reporters :=
  { entries := [("学校", [.school]),
      ("幼儿园", [.kindergarten]),
      ("医疗机构", [.medical]),
      ("居民委员会", [.residents]),
      ("村民委员会", [.villagers]),
      ("社会工作服务机构", [.socialWork]),
      ("救助管理机构", [.relief]),
      ("福利机构", [.welfare])] }

@[legal_model, legal_organization_use] def reportersRefs :
    OrganizationReferences reportersMapping :=
  ⟨fun
    | .residents => some (.organizationType residentCommitteeType)
    | .villagers => some (.organizationType villageCommitteeType)
    | _ => none⟩

@[legal_model] def petitioners : LegalModel (List Role) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 21, "1"⟩,
        "被监护人的近亲属、居民委员会、村民委员会、县级人民政府民政部门"⟩
     methods := [.literal]
     conclusion := "仅列撤销监护资格的明示申请人。等字所及另核。"
     scopeNote := "逐一核对第21条列名身份，不据此认定个案资格。" },
   [.relative, .residents, .villagers, .countyCivilAffairs]⟩

@[legal_model] def petitionersMapping : LegalModel.EnumerationMapping petitioners :=
  { entries := [("被监护人的近亲属", [.relative]),
      ("居民委员会", [.residents]),
      ("村民委员会", [.villagers]),
      ("县级人民政府民政部门", [.countyCivilAffairs])] }

@[legal_model, legal_organization_use] def petitionersRefs :
    OrganizationReferences petitionersMapping :=
  ⟨fun
    | .residents => some (.organizationType residentCommitteeType)
    | .villagers => some (.organizationType villageCommitteeType)
    | _ => none⟩

@[legal_model] def proxies : LegalModel (List Role) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 23, "2"⟩,
        "近亲属、公安机关、妇女联合会、居民委员会、村民委员会、救助管理机构"⟩
     methods := [.literal]
     conclusion := "仅列本款代请主体。司法解释另有受理路径。"
     scopeNote := "逐一核对第23条列名身份，不据此认定个案资格。" },
   [.relative, .police, .womensFederation, .residents, .villagers, .relief]⟩

@[legal_model] def proxiesMapping : LegalModel.EnumerationMapping proxies :=
  { entries := [("近亲属", [.relative]),
      ("公安机关", [.police]),
      ("妇女联合会", [.womensFederation]),
      ("居民委员会", [.residents]),
      ("村民委员会", [.villagers]),
      ("救助管理机构", [.relief])] }

@[legal_model, legal_organization_use] def proxiesRefs :
    OrganizationReferences proxiesMapping :=
  ⟨fun
    | .residents => some (.organizationType residentCommitteeType)
    | .villagers => some (.organizationType villageCommitteeType)
    | .police => some (.organizationType publicSecurityType)
    | _ => none⟩

@[legal_auxiliary "三值析取成立的通用消去式"]
private theorem eitherYes (x y : FactStatus) :
    x.or y = established ↔ x = established ∨ y = established := by
  cases x <;> cases y <;> decide

/-- 第14条。单位或其工作人员在工作中发现，能力范围与受害或疑似受害分别核定。 -/
@[legal_model] def report :
    LegalModel (Option Role → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 14, "1"⟩,
        "学校、幼儿园、医疗机构、居民委员会、村民委员会、社会工作服务机构、救助管理机构、福利机构及其工作人员在工作中发现无民事行为能力人、限制民事行为能力人遭受或者疑似遭受家庭暴力的，应当及时向公安机关报案。公安机关应当对报案人的信息予以保密。"⟩
     methods := [.literal]
     conclusion := "明列单位及其工作人员在工作中发现无或限制民事行为能力人疑似受害即须及时向公安机关报案。"
     scopeNote := "主体未明或不在本列则待核。只判报案义务，不判保密履行和处分。"
     externalFacts := ["单位身份、工作中发现、无或限制民事行为能力、遭受、疑似遭受。"] },
   fun unit atWork protectedPerson suffered suspected =>
     match unit with
     | none => undetermined
     | some u => if u ∈ reporters.expected then
         atWork.and (protectedPerson.and (suffered.or suspected))
       else undetermined⟩

theorem report_iff (u : Role) (w c v s : FactStatus) :
    report.expected (some u) w c v s = established ↔
      u ∈ reporters.expected ∧ w = established ∧ c = established ∧
        (v = established ∨ s = established) := by
  by_cases h : u ∈ reporters.expected <;>
    simp [report, h, and_eq_established_iff, eitherYes]

theorem missing_unit (w c v s : FactStatus) :
    report.expected none w c v s = undetermined := rfl

/-- 第15条第2款。危险均须与家庭暴力有因果联系，其他危险保留开放评价。 -/
@[legal_model] structure Risk where
  severeInjury : FactStatus
  threat : FactStatus
  unattended : FactStatus
  otherDanger : FactStatus

@[legal_model] def destinations : LegalModel (List Role) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 15, "2"⟩,
        "临时庇护场所、救助管理机构或者福利机构"⟩
     methods := [.literal]
     conclusion := "三类去处择一即可。"
     scopeNote := "仅核指定安置地点类别。" },
   [.shelter, .relief, .welfare]⟩

@[legal_model] def destinationsMapping : LegalModel.EnumerationMapping destinations :=
  { entries := [("临时庇护场所", [.shelter]), ("救助管理机构", [.relief]), ("福利机构", [.welfare])] }

/-- 第一项为公安机关通知并协助安置的义务，第二项为该义务触发且两步均履行。 -/
@[legal_model] def placement :
    LegalModel (FactStatus → Risk → FactStatus → FactStatus → Option Role → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 15, "2"⟩,
        "无民事行为能力人、限制民事行为能力人因家庭暴力身体受到严重伤害、面临人身安全威胁或者处于无人照料等危险状态的，公安机关应当通知并协助民政部门将其安置到临时庇护场所、救助管理机构或者福利机构。"⟩
     methods := [.literal]
     conclusion := "无或限制民事行为能力且有任一法定危险，公安机关应通知并协助民政部门安置。"
     scopeNote := "不以已报案或已出警为附加条件。协助须针对本款指定去处。"
     externalFacts := ["能力范围、家暴所致各项危险、通知、协助安置、安置去处。"] },
   fun c risk notified assisted place =>
     let duty := c.and (risk.severeInjury.or (risk.threat.or (risk.unattended.or risk.otherDanger)))
     let listed := match place with
       | none => undetermined
       | some p => if p ∈ destinations.expected then established else negated
     (duty, duty.and (notified.and (assisted.and listed)))⟩

theorem placement_iff (c n a : FactStatus) (r : Risk) (p : Role) :
    (placement.expected c r n a (some p)).2 = established ↔
      (c = established ∧ (r.severeInjury = established ∨ r.threat = established ∨
        r.unattended = established ∨ r.otherDanger = established)) ∧
      n = established ∧ a = established ∧ p ∈ destinations.expected := by
  simp [placement, and_eq_established_iff, eitherYes]

theorem unknown_destination (r : Risk) (c : FactStatus) :
    let duty := (placement.expected c r established established none).1
    (placement.expected c r established established none).2 = duty.and undetermined := rfl

theorem suspicion_without_danger (v n a : FactStatus) (p : Option Role) :
    report.expected (some .school) established established v established = established ∧
    placement.expected established ⟨negated, negated, negated, negated⟩ n a p =
      (negated, negated) := by
  cases v <;> exact ⟨rfl, rfl⟩

theorem notice_alone (other : FactStatus) :
    placement.expected established ⟨negated, negated, negated, other⟩ established negated none =
      (other, negated) := by
  cases other <;> rfl

@[legal_model] def additionalApplicants : LegalModel (List Role) :=
  ⟨{ source := ⟨⟨.registered "cn_03_001", "2020-05-28", 36, "2"⟩,
        "学校、医疗机构、妇女联合会"⟩
     methods := [.literal]
     conclusion := "这三类组织亦可申请撤销监护人资格。"
     scopeNote := "只取本专题身份中与第21条列名不同的连续三项，不穷尽民法典申请人。" },
   [.school, .medical, .womensFederation]⟩

@[legal_model] def additionalMapping : LegalModel.EnumerationMapping additionalApplicants :=
  { entries := [("学校", [.school]), ("医疗机构", [.medical]), ("妇女联合会", [.womensFederation])] }

/-- 第21条与民法典第36条第2款。只取后者明列的三个补充身份作交叉核验。 -/
@[legal_model] def removal :
    LegalModel (Option Role → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 21, "1"⟩,
        "监护人实施家庭暴力严重侵害被监护人合法权益的，人民法院可以根据被监护人的近亲属、居民委员会、村民委员会、县级人民政府民政部门等有关人员或者单位的申请，依法撤销其监护人资格，另行指定监护人。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_03_001", "2020-05-28", 36, "2"⟩,
       "本条规定的有关个人、组织包括：其他依法具有监护资格的人，居民委员会、村民委员会、学校、医疗机构、妇女联合会、残疾人联合会、未成年人保护组织、依法设立的老年人组织、民政部门等。"⟩,
       .relatedProvision, "民法典施行后，学校、医疗机构和妇女联合会亦明列为申请人。"⟩]
     conclusion := "监护人实施家暴严重侵害被监护人合法权益且有适格申请，具备本条撤销并另行指定的条件。"
     scopeNote := "限两法共同适用时的条件，不判法院是否仍有裁量或已经撤销。其他身份仅在另有肯定依据时纳入。"
     externalFacts := ["申请人身份、其余身份的积极资格依据、申请事实、同一侵害是否源于监护人对被监护人实施家暴、侵害权益的严重程度。"] },
   fun role additional applied violence serious =>
     let eligible := match role with
       | some r => if r ∈ petitioners.expected then established else
           if r ∈ additionalApplicants.expected then established else additional
       | none => additional
     if eligible = established then applied.and (violence.and serious) else undetermined⟩

theorem named_removal (r : Role) (h : r ∈ petitioners.expected) (x a v s : FactStatus) :
    removal.expected (some r) x a v s = established ↔
      a = established ∧ v = established ∧ s = established := by
  simp [removal, h, and_eq_established_iff]

theorem additional_removal (r : Role) (h : r ∈ additionalApplicants.expected) (x a v s : FactStatus) :
    removal.expected (some r) x a v s = established ↔
      a = established ∧ v = established ∧ s = established := by
  simp [removal, h, and_eq_established_iff]

theorem open_petition (x a v s : FactStatus) :
    removal.expected none x a v s = established ↔
      x = established ∧ a = established ∧ v = established ∧ s = established := by
  cases x <;> simp [removal, and_eq_established_iff]

/-- 第2款另查已撤销事实，不能拿申请或条件具备代替裁判。 -/
@[legal_model] def continuingSupport : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 21, "2"⟩,
        "被撤销监护人资格的加害人，应当继续负担相应的赡养、扶养、抚养费用。"⟩
     methods := [.literal]
     conclusion := "加害人资格已被撤销时仍应负担原有的相应费用。"
     scopeNote := "仅核本款继续负担规则，不创设新的扶养关系。"
     externalFacts := ["加害人监护资格已撤销、该项费用原应由其负担。"] },
   fun removed owed => removed.and owed⟩

theorem application_not_removal (owed : FactStatus) :
    removal.expected (some .residents) undetermined established established established = established ∧
    continuingSupport.expected negated owed = negated ∧
    continuingSupport.expected established owed = owed := by
  cases owed <;> exact ⟨rfl, rfl, rfl⟩

/-- 第23条第2款。能力类别本身成支，强制、威吓及其他原因须导致无法申请。 -/
@[legal_model] def proxy :
    LegalModel (Option Role → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 23, "2"⟩,
        "当事人是无民事行为能力人、限制民事行为能力人，或者因受到强制、威吓等原因无法申请人身安全保护令的，其近亲属、公安机关、妇女联合会、居民委员会、村民委员会、救助管理机构可以代为申请。"⟩
     methods := [.literal]
     conclusion := "明列主体可为无或限制民事行为能力人代请，或因强制、威吓等致无法申请而代请。"
     scopeNote := "只核本款明列路径。未列名不排除法释〔2022〕17号第2条等依据。"
     externalFacts := ["代请身份、无或限制民事行为能力、强制致不能申请、威吓致不能申请、其他适格原因致不能申请。"] },
   fun role c forced intimidated other =>
     match role with
     | none => undetermined
     | some r => if r ∈ proxies.expected then c.or (forced.or (intimidated.or other))
       else undetermined⟩

theorem proxy_iff (r : Role) (c f i o : FactStatus) :
    proxy.expected (some r) c f i o = established ↔
      r ∈ proxies.expected ∧ (c = established ∨ f = established ∨ i = established ∨ o = established) := by
  by_cases h : r ∈ proxies.expected <;> simp [proxy, h, eitherYes]

theorem unknown_proxy (c f i o : FactStatus) :
    proxy.expected none c f i o = undetermined := rfl

theorem distinct_roles (x f i o : FactStatus) :
    Role.school ∉ petitioners.expected ∧
    removal.expected (some .school) x established established established = established ∧
    proxy.expected (some .school) established f i o = undetermined ∧
    proxy.expected (some .relief) established f i o = established := by
  exact ⟨by decide, rfl, rfl, rfl⟩

example : proxy.expected (some .police) negated negated established negated = established := by decide
example : proxy.expected (some .relative) negated negated negated undetermined = undetermined := by decide

/-- 第30条。以自作出日起完整日历月数及是否尚有正余期表示原定期限，不截尾。 -/
@[legal_model] def duration : LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 30, "1"⟩,
        "人身安全保护令的有效期不超过六个月，自作出之日起生效。人身安全保护令失效前，人民法院可以根据申请人的申请撤销、变更或者延长。"⟩
     methods := [.literal]
     conclusion := "不超过包含六个月整。满六个月另有正余期即超限。"
     scopeNote := "仅核原定期限上界，不判零期限是否有效，也不以固定日数折月。"
     externalFacts := ["自作出日起经日历核定的整月数及是否有剩余期间。"] },
   fun months extra =>
     match months with
     | none => undetermined
     | some m => if m < 6 then established else if m = 6 then extra.not else negated⟩

theorem within_cap (m : Nat) (e : FactStatus) :
    duration.expected (some m) e = established ↔ m < 6 ∨ (m = 6 ∧ e = negated) := by
  by_cases h : m < 6 <;> by_cases k : m = 6 <;> cases e <;> simp [duration, h, k, FactStatus.not]

theorem calendar_edges (e : FactStatus) :
    duration.expected none e = undetermined ∧
    duration.expected (some 5) e = established ∧
    duration.expected (some 6) e = e.not ∧
    duration.expected (some 7) e = negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 法院拟处理时相对失效时点的有符号秒差。第二项只评估延长，既往次数未知或
已有延长时，本条不足以单独确定次数限制。 -/
@[legal_model] def extension :
    LegalModel (Option Int → FactStatus → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := duration.reading.source
     methods := [.literal]
     conclusion := "失效前并有申请人申请是法院可撤销、变更或延长的共同条件。条文未写延长次数。"
     scopeNote := "第一项核共同条件，第二项核首次延长路径。再次延长条件具备仍待核，不推定准许或禁止。"
     assumptions := ["负差表示失效前，零为失效时点。只审已作出保护令，申请指届时已有申请人相应申请。"]
     externalFacts := ["法院处理时点与失效时点之差、申请事实、既往延长次数。"] },
   fun offset requested previous =>
     let before := match offset with
       | none => undetermined
       | some t => if t < 0 then established else negated
     let gate := before.and requested
     (gate, gate.and (match previous with | some 0 => established | _ => undetermined))⟩

theorem first_extension (t : Int) (a : FactStatus) (n : Option Nat) :
    (extension.expected (some t) a n).2 = established ↔
      t < 0 ∧ a = established ∧ n = some 0 := by
  cases n with
  | none => simp [extension, and_eq_established_iff]
  | some n => cases n <;> simp [extension, and_eq_established_iff]

theorem expiry_edges (n : Option Nat) (a : FactStatus) :
    (extension.expected (some (-1)) a n).1 = a ∧
    extension.expected (some 0) a n = (negated, negated) ∧
    extension.expected (some 1) a n = (negated, negated) := by
  cases a <;> exact ⟨rfl, rfl, rfl⟩

theorem repeat_unresolved (t : Int) (h : t < 0) (n : Nat) :
    extension.expected (some t) established (some (n+1)) = (established, undetermined) ∧
    extension.expected (some t) established none = (established, undetermined) := by
  simp [extension, h, FactStatus.and]

theorem unknown_expiry (n : Option Nat) :
    extension.expected none established n = (undetermined, undetermined) := by
  cases n with
  | none => rfl
  | some k => cases k <;> rfl

-- 同一机关在不同名单中出现。分别校验身份引用，防止把报案与代请的主体混用。
example :
    [reportersRefs.referent .residents, petitionersRefs.referent .residents,
      proxiesRefs.referent .residents] = List.replicate 3 (some (.organizationType residentCommitteeType)) ∧
    [reportersRefs.referent .villagers, petitionersRefs.referent .villagers,
      proxiesRefs.referent .villagers] = List.replicate 3 (some (.organizationType villageCommitteeType)) ∧
    proxiesRefs.referent .police = some (.organizationType publicSecurityType) :=
  ⟨rfl, rfl, rfl⟩

-- 名单节录、主规则和跨法依据须分别指向对应条款。
example :
    [reporters.reading.source, report.reading.source, destinations.reading.source,
      placement.reading.source, petitioners.reading.source, removal.reading.source,
      continuingSupport.reading.source, proxies.reading.source, proxy.reading.source,
      duration.reading.source, additionalApplicants.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(14,"1"), (14,"1"), (15,"2"), (15,"2"), (21,"1"), (21,"1"), (21,"2"),
      (23,"2"), (23,"2"), (30,"1"), (36,"2")] := rfl

example : removal.reading.supporting.map (fun s => s.source.provision) =
    [additionalApplicants.reading.source.provision] := rfl


/-! ## NormVerify 逐条原文—规则对照投影（第 14、15、21、23、30 条） -/

/-- 第 14、15、21、23、30 条逐条机器核验规范项。 -/
@[legal_model, legal_non_action] inductive FamilyViolenceProtectionNormClause where
  | art14p1r0
  | art14p1r1
  | art15p1r0
  | art15p2r0
  | art21p1r0
  | art21p2r0
  | art23p1r0
  | art23p2r0
  | art30p1r0
  | civilCode36p1Intro
  | civilCode36p1Item1
  | civilCode36p1Item2
  | civilCode36p1Item3
  | civilCode36p2Full
  | civilCode36p3CivilAffairs
  deriving DecidableEq

-- 第 14 条
@[legal_model] def nvart14p1r0Model : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 14 "1" "学校、幼儿园、医疗机构、居民委员会、村民委员会、社会工作服务机构、救助管理机构、福利机构及其工作人员在工作中发现无民事行为能力人、限制民事行为能力人遭受或者疑似遭受家庭暴力的，应当及时向公安机关报案。").literalModel
    "第 14 条第 1 款/项规范（记录 0）。"
    "仅核对第 14 条第 1 款/项对应规范。"
    [.art14p1r0]

@[legal_model] def nvart14p1r0Mapping : LegalModel.EnumerationMapping nvart14p1r0Model :=
  nvart14p1r0Model.mapSingleExplicit "学校、幼儿园、医疗机构、居民委员会、村民委员会、社会工作服务机构、救助管理机构、福利机构及其工作人员在工作中发现无民事行为能力人、限制民事行为能力人遭受或者疑似遭受家庭暴力的，应当及时向公安机关报案"
  [.art14p1r0]

@[norm_projection] def nvart14p1r0Projection : LegalModel.EnumerationProjection nvart14p1r0Model :=
  nvart14p1r0Mapping.statement .duty "学校、幼儿园、医疗机构、居民委员会、村民委员会、社会工作服务机构、救助管理机构、福利机构及其工作人员"
    (decode := nvart14p1r0Mapping.decodeExact "及时向公安机关报案" "学校、幼儿园、医疗机构、居民委员会、村民委员会、社会工作服务机构、救助管理机构、福利机构及其工作人员在工作中发现无民事行为能力人、限制民事行为能力人遭受或者疑似遭受家庭暴力的，应当及时向公安机关报案")
    (prerequisites := ["在工作中发现无民事行为能力人、限制民事行为能力人遭受或者疑似遭受家庭暴力"])
    (proceduralTiming := some "及时")

@[legal_model] def nvart14p1r1Model : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 14 "1" "公安机关应当对报案人的信息予以保密。").literalModel
    "第 14 条第 1 款/项规范（记录 1）。"
    "仅核对第 14 条第 1 款/项对应规范。"
    [.art14p1r1]

@[legal_model] def nvart14p1r1Mapping : LegalModel.EnumerationMapping nvart14p1r1Model :=
  nvart14p1r1Model.mapSingleExplicit "公安机关应当对报案人的信息予以保密" [.art14p1r1]

@[norm_projection] def nvart14p1r1Projection : LegalModel.EnumerationProjection nvart14p1r1Model :=
  nvart14p1r1Mapping.statement .duty "公安机关"
    (decode := nvart14p1r1Mapping.decodeExact "对报案人的信息予以保密" "公安机关应当对报案人的信息予以保密")

-- 第 15 条
@[legal_model] def nvart15p1r0Model : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 15 "1" "公安机关接到家庭暴力报案后应当及时出警，制止家庭暴力，按照有关规定调查取证，协助受害人就医、鉴定伤情。").literalModel
    "第 15 条第 1 款/项规范（记录 0）。"
    "仅核对第 15 条第 1 款/项对应规范。"
    [.art15p1r0]

@[legal_model] def nvart15p1r0Mapping : LegalModel.EnumerationMapping nvart15p1r0Model :=
  nvart15p1r0Model.mapSingleExplicit "公安机关接到家庭暴力报案后应当及时出警，制止家庭暴力，按照有关规定调查取证，协助受害人就医、鉴定伤情" [.art15p1r0]

@[norm_projection] def nvart15p1r0Projection : LegalModel.EnumerationProjection nvart15p1r0Model :=
  nvart15p1r0Mapping.statement .duty "公安机关"
    (decode := nvart15p1r0Mapping.decodeExact "及时出警，制止家庭暴力，按照有关规定调查取证，协助受害人就医、鉴定伤情" "公安机关接到家庭暴力报案后应当及时出警，制止家庭暴力，按照有关规定调查取证，协助受害人就医、鉴定伤情")
    (prerequisites := ["接到家庭暴力报案"])
    (proceduralTiming := some "接到报案后及时")

@[legal_model] def nvart15p2r0Model : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 15 "2" "无民事行为能力人、限制民事行为能力人因家庭暴力身体受到严重伤害、面临人身安全威胁或者处于无人照料等危险状态的，公安机关应当通知并协助民政部门将其安置到临时庇护场所、救助管理机构或者福利机构。").literalModel
    "第 15 条第 2 款/项规范（记录 0）。"
    "仅核对第 15 条第 2 款/项对应规范。"
    [.art15p2r0]

@[legal_model] def nvart15p2r0Mapping : LegalModel.EnumerationMapping nvart15p2r0Model :=
  nvart15p2r0Model.mapSingleExplicit "无民事行为能力人、限制民事行为能力人因家庭暴力身体受到严重伤害、面临人身安全威胁或者处于无人照料等危险状态的，公安机关应当通知并协助民政部门将其安置到临时庇护场所、救助管理机构或者福利机构"
  [.art15p2r0]

@[norm_projection] def nvart15p2r0Projection : LegalModel.EnumerationProjection nvart15p2r0Model :=
  nvart15p2r0Mapping.statement .duty "公安机关"
    (decode := nvart15p2r0Mapping.decodeExact "通知并协助民政部门将受害人安置到临时庇护场所、救助管理机构或者福利机构" "无民事行为能力人、限制民事行为能力人因家庭暴力身体受到严重伤害、面临人身安全威胁或者处于无人照料等危险状态的，公安机关应当通知并协助民政部门将其安置到临时庇护场所、救助管理机构或者福利机构")
    (prerequisites := ["无民事行为能力人、限制民事行为能力人因家庭暴力身体受到严重伤害、面临人身安全威胁或者处于无人照料等危险状态"])

-- 第 21 条
@[legal_model] def nvart21p1r0Model : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 21 "1" "监护人实施家庭暴力严重侵害被监护人合法权益的，人民法院可以根据被监护人的近亲属、居民委员会、村民委员会、县级人民政府民政部门等有关人员或者单位的申请，依法撤销其监护人资格，另行指定监护人。").literalModel
    "第 21 条第 1 款/项规范（记录 0）。"
    "仅核对第 21 条第 1 款/项对应规范。"
    [.art21p1r0]

@[legal_model] def nvart21p1r0Mapping : LegalModel.EnumerationMapping nvart21p1r0Model :=
  nvart21p1r0Model.mapSingleExplicit "监护人实施家庭暴力严重侵害被监护人合法权益的，人民法院可以根据被监护人的近亲属、居民委员会、村民委员会、县级人民政府民政部门等有关人员或者单位的申请，依法撤销其监护人资格，另行指定监护人"
  [.art21p1r0]

@[norm_projection] def nvart21p1r0Projection : LegalModel.EnumerationProjection nvart21p1r0Model :=
  nvart21p1r0Mapping.statement .authority "人民法院"
    (decode := nvart21p1r0Mapping.decodeExact "依法撤销监护人资格，另行指定监护人" "监护人实施家庭暴力严重侵害被监护人合法权益的，人民法院可以根据被监护人的近亲属、居民委员会、村民委员会、县级人民政府民政部门等有关人员或者单位的申请，依法撤销其监护人资格，另行指定监护人")
    (prerequisites := ["监护人实施家庭暴力严重侵害被监护人合法权益", "根据被监护人的近亲属、居民委员会、村民委员会、县级人民政府民政部门等有关人员或者单位的申请"])

@[legal_model] def nvart21p2r0Model : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 21 "2" "被撤销监护人资格的加害人，应当继续负担相应的赡养、扶养、抚养费用。").literalModel
    "第 21 条第 2 款/项规范（记录 0）。"
    "仅核对第 21 条第 2 款/项对应规范。"
    [.art21p2r0]

@[legal_model] def nvart21p2r0Mapping : LegalModel.EnumerationMapping nvart21p2r0Model :=
  nvart21p2r0Model.mapSingleExplicit "被撤销监护人资格的加害人，应当继续负担相应的赡养、扶养、抚养费用" [.art21p2r0]

@[norm_projection] def nvart21p2r0Projection : LegalModel.EnumerationProjection nvart21p2r0Model :=
  nvart21p2r0Mapping.statement .duty "被撤销监护人资格的加害人"
    (decode := nvart21p2r0Mapping.decodeExact "继续负担相应的赡养、扶养、抚养费用" "被撤销监护人资格的加害人，应当继续负担相应的赡养、扶养、抚养费用")

-- 第 23 条
@[legal_model] def nvart23p1r0Model : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 23 "1" "当事人因遭受家庭暴力或者面临家庭暴力的现实危险，向人民法院申请人身安全保护令的，人民法院应当受理。").literalModel
    "第 23 条第 1 款/项规范（记录 0）。"
    "仅核对第 23 条第 1 款/项对应规范。"
    [.art23p1r0]

@[legal_model] def nvart23p1r0Mapping : LegalModel.EnumerationMapping nvart23p1r0Model :=
  nvart23p1r0Model.mapSingleExplicit "当事人因遭受家庭暴力或者面临家庭暴力的现实危险，向人民法院申请人身安全保护令的，人民法院应当受理" [.art23p1r0]

@[norm_projection] def nvart23p1r0Projection : LegalModel.EnumerationProjection nvart23p1r0Model :=
  nvart23p1r0Mapping.statement .duty "人民法院"
    (decode := nvart23p1r0Mapping.decodeExact "受理人身安全保护令申请" "当事人因遭受家庭暴力或者面临家庭暴力的现实危险，向人民法院申请人身安全保护令的，人民法院应当受理")
    (prerequisites := ["当事人因遭受家庭暴力或者面临家庭暴力的现实危险向人民法院申请人身安全保护令"])

@[legal_model] def nvart23p2r0Model : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 23 "2" "当事人是无民事行为能力人、限制民事行为能力人，或者因受到强制、威吓等原因无法申请人身安全保护令的，其近亲属、公安机关、妇女联合会、居民委员会、村民委员会、救助管理机构可以代为申请。").literalModel
    "第 23 条第 2 款/项规范（记录 0）。"
    "仅核对第 23 条第 2 款/项对应规范。"
    [.art23p2r0]

@[legal_model] def nvart23p2r0Mapping : LegalModel.EnumerationMapping nvart23p2r0Model :=
  nvart23p2r0Model.mapSingleExplicit "当事人是无民事行为能力人、限制民事行为能力人，或者因受到强制、威吓等原因无法申请人身安全保护令的，其近亲属、公安机关、妇女联合会、居民委员会、村民委员会、救助管理机构可以代为申请"
  [.art23p2r0]

@[norm_projection] def nvart23p2r0Projection : LegalModel.EnumerationProjection nvart23p2r0Model :=
  nvart23p2r0Mapping.statement .permission "近亲属、公安机关、妇女联合会、居民委员会、村民委员会、救助管理机构"
    (decode := nvart23p2r0Mapping.decodeExact "代为申请人身安全保护令" "当事人是无民事行为能力人、限制民事行为能力人，或者因受到强制、威吓等原因无法申请人身安全保护令的，其近亲属、公安机关、妇女联合会、居民委员会、村民委员会、救助管理机构可以代为申请")
    (prerequisites := ["当事人是无民事行为能力人、限制民事行为能力人，或者因受到强制、威吓等原因无法申请人身安全保护令"])

-- 第 30 条
@[legal_model] def nvart30p1r0Model : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 30 "1" "人身安全保护令的有效期不超过六个月，自作出之日起生效。人身安全保护令失效前，人民法院可以根据申请人的申请撤销、变更或者延长。").literalModel
    "第 30 条第 1 款/项规范（记录 0）。"
    "仅核对第 30 条第 1 款/项对应规范。"
    [.art30p1r0]

@[legal_model] def nvart30p1r0Mapping : LegalModel.EnumerationMapping nvart30p1r0Model :=
  nvart30p1r0Model.mapSingleExplicit "人身安全保护令的有效期不超过六个月，自作出之日起生效。人身安全保护令失效前，人民法院可以根据申请人的申请撤销、变更或者延长" [.art30p1r0]

@[norm_projection] def nvart30p1r0Projection : LegalModel.EnumerationProjection nvart30p1r0Model :=
  nvart30p1r0Mapping.statement .effect "人民法院"
    (decode := nvart30p1r0Mapping.decodeExact "人身安全保护令有效期不超过六个月，自作出之日起生效；失效前可依申请撤销、变更或者延长" "人身安全保护令的有效期不超过六个月，自作出之日起生效。人身安全保护令失效前，人民法院可以根据申请人的申请撤销、变更或者延长")
    (prerequisites := ["申请人的申请"])
    (territorialScope := some "人身安全保护令")
    (proceduralTiming := some "自作出之日起生效；有效期不超过六个月")
    (quantityConstraint := some "六个月")

-- 民法典第 36 条（本模块 `additionalApplicants` 跨法衔接条文的本地完整映射，不新增跨法投影）
@[legal_model] def nvCivilCode36p1IntroModel : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ 36 "1"
    "监护人有下列情形之一的，人民法院根据有关个人或者组织的申请，撤销其监护人资格，安排必要的临时监护措施，并按照最有利于被监护人的原则依法指定监护人：").literalModel
    "民法典第 36 条第 1 款统领句规定撤销监护人资格与另行指定监护人。"
    "仅作本模块跨法衔接条文的本地完整映射。"
    [.civilCode36p1Intro]

@[legal_model] def nvCivilCode36p1IntroMapping :
    LegalModel.EnumerationMapping nvCivilCode36p1IntroModel :=
  nvCivilCode36p1IntroModel.mapSingleExplicit
    "监护人有下列情形之一的，人民法院根据有关个人或者组织的申请，撤销其监护人资格，安排必要的临时监护措施，并按照最有利于被监护人的原则依法指定监护人"
    [.civilCode36p1Intro]

@[legal_model] def nvCivilCode36p1Item1Model : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ 36 "1.1"
    "（一）实施严重损害被监护人身心健康的行为；").literalModel
    "民法典第 36 条第 1 款第 1 项。"
    "仅作跨法衔接条文第 1 项本地映射。"
    [.civilCode36p1Item1]

@[legal_model] def nvCivilCode36p1Item1Mapping :
    LegalModel.EnumerationMapping nvCivilCode36p1Item1Model :=
  nvCivilCode36p1Item1Model.mapSingleExplicit "实施严重损害被监护人身心健康的行为" [.civilCode36p1Item1]

@[legal_model] def nvCivilCode36p1Item2Model : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ 36 "1.2"
    "（二）怠于履行监护职责，或者无法履行监护职责且拒绝将监护职责部分或者全部委托给他人，导致被监护人处于危困状态；").literalModel
    "民法典第 36 条第 1 款第 2 项。"
    "仅作跨法衔接条文第 2 项本地映射。"
    [.civilCode36p1Item2]

@[legal_model] def nvCivilCode36p1Item2Mapping :
    LegalModel.EnumerationMapping nvCivilCode36p1Item2Model :=
  nvCivilCode36p1Item2Model.mapSingleExplicit "怠于履行监护职责，或者无法履行监护职责且拒绝将监护职责部分或者全部委托给他人，导致被监护人处于危困状态"
  [.civilCode36p1Item2]

@[legal_model] def nvCivilCode36p1Item3Model : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ 36 "1.3"
    "（三）实施严重侵害被监护人合法权益的其他行为。").literalModel
    "民法典第 36 条第 1 款第 3 项。"
    "仅作跨法衔接条文第 3 项本地映射。"
    [.civilCode36p1Item3]

@[legal_model] def nvCivilCode36p1Item3Mapping :
    LegalModel.EnumerationMapping nvCivilCode36p1Item3Model :=
  nvCivilCode36p1Item3Model.mapSingleExplicit "实施严重侵害被监护人合法权益的其他行为" [.civilCode36p1Item3]

@[legal_model] def nvCivilCode36p2FullModel : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ 36 "2"
    "本条规定的有关个人、组织包括：其他依法具有监护资格的人，居民委员会、村民委员会、学校、医疗机构、妇女联合会、残疾人联合会、未成年人保护组织、依法设立的老年人组织、民政部门等。").literalModel
    "民法典第 36 条第 2 款完整界定有权申请撤销监护人资格的个人与组织。"
    "仅作本模块跨法衔接条文的本地完整映射。"
    [.civilCode36p2Full]

@[legal_model] def nvCivilCode36p2FullMapping :
    LegalModel.EnumerationMapping nvCivilCode36p2FullModel :=
  nvCivilCode36p2FullModel.mapSingleExplicit
    "本条规定的有关个人、组织包括：其他依法具有监护资格的人，居民委员会、村民委员会、学校、医疗机构、妇女联合会、残疾人联合会、未成年人保护组织、依法设立的老年人组织、民政部门等"
    [.civilCode36p2Full]

@[legal_model] def nvCivilCode36p3Model : LegalModel (List FamilyViolenceProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ 36 "3"
    "前款规定的个人和民政部门以外的组织未及时向人民法院申请撤销监护人资格的，民政部门应当向人民法院申请。").literalModel
    "民法典第 36 条第 3 款规定民政部门的兜底申请义务。"
    "仅作本模块跨法衔接条文的本地完整映射。"
    [.civilCode36p3CivilAffairs]

@[legal_model] def nvCivilCode36p3Mapping :
    LegalModel.EnumerationMapping nvCivilCode36p3Model :=
  nvCivilCode36p3Model.mapSingleExplicit
    "前款规定的个人和民政部门以外的组织未及时向人民法院申请撤销监护人资格的，民政部门应当向人民法院申请"
    [.civilCode36p3CivilAffairs]

end CnLaw.Semantics.Social.FamilyViolence.Protection
