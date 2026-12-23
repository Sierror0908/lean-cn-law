import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国枪支管理法》第6至12条选段的权限、证件与地域限制

2015-04-24 第二次修正并施行，正文见
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_03a88157bf8a49c19f6b35a2e3ce5c19.html

先对照第6、8条的单位资格和权限，再核公务权限、配购证件、申请期限及携带禁令。
每次核同一事项。主体、对象或事实一致性未确认时不作个案结论。
否定只表示所问要件不成立，不推导许可效力、免责或处罚。
-/

namespace CnLaw.Semantics.FirearmsControl.Permits
open CnLaw CnLaw.Organization

/-- 仅在适用范围及事实一致性均获确认时采用要件判断。 -/
@[legal_auxiliary "各模型共用的三值结果保护，具体适用条件由调用方提供"]
private def scopedResult (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 左右两项分别是竞技单位与营业性射击场。 -/
@[legal_model, legal_non_action] inductive SportUnit where
  | competitive
  | commercial
  deriving DecidableEq, Repr

@[legal_model] def sportUnits : LegalModel (List SportUnit) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 6 "1.1"
       "（一）经省级人民政府体育行政主管部门批准专门从事射击竞技体育运动的单位、经省级人民政府公安机关批准的营业性射击场，可以配置射击运动枪支；"
     methods := [.literal]
     conclusion := "两种单位各有其省级批准条件。"
     scopeNote := "只列本项单位类别，批准事实另核。" },
   [.competitive, .commercial]⟩

@[legal_model] def sportTerms : LegalModel.EnumerationMapping sportUnits where
  entries := [("专门从事射击竞技体育运动的单位", [.competitive]), ("营业性射击场", [.commercial])]

/-- 各字段均指同一射击运动枪支配置事项，分别核省级资格批准及中央审批程序。 -/
@[legal_model] structure SportRecord where
  provincialSportApproval : FactStatus
  provincialPoliceApproval : FactStatus
  nationalSportProposal : FactStatus
  provincialPoliceReport : FactStatus
  nationalPoliceApproval : FactStatus

@[legal_model] def qualification : LegalModel (SportUnit → SportRecord → FactStatus) :=
  ⟨{ source := sportUnits.reading.source
     methods := [.literal]
     conclusion := "省级体育主管部门批准与省级公安机关批准分别修饰不同单位。"
     scopeNote := "仅核第6条第1款第1项的批准条件，不代替第8条审批。" },
   fun u f => match u with
     | .competitive => f.provincialSportApproval
     | .commercial => f.provincialPoliceApproval⟩

theorem qualification_iff (u : SportUnit) (f : SportRecord) :
    qualification.expected u f = .established ↔
      (u = .competitive ∧ f.provincialSportApproval = .established) ∨
      (u = .commercial ∧ f.provincialPoliceApproval = .established) := by
  cases u <;> simp [qualification]

@[legal_model] def sportReview : LegalModel (Option SportUnit → SportRecord → FactStatus) :=
  ⟨{ source := sportUnits.reading.source.atPosition 8 "1"
       "专门从事射击竞技体育运动的单位配置射击运动枪支，由国务院体育行政主管部门提出，由国务院公安部门审批。营业性射击场配置射击运动枪支，由省级人民政府公安机关报国务院公安部门批准。"
     methods := [.literal, .systematic]
     supporting := [⟨qualification.reading.source, .relatedProvision, "分别核对单位资格。"⟩]
     conclusion := "两类均核国务院公安部门批准，前置提出或报请机关随单位而变。"
     scopeNote := "核对资格与审批记录，未判持枪证件。"
     externalFacts := ["单位分类和材料一致性不明或范围外用 none。提出、报请须对应所核审批程序。"] },
   fun unit f => match unit with
     | none => .undetermined
     | some u => (qualification.expected u f).and
         ((match u with
           | .competitive => f.nationalSportProposal
           | .commercial => f.provincialPoliceReport).and f.nationalPoliceApproval)⟩

@[legal_model] def sportIssue : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sportUnits.reading.source.atPosition 8 "2"
       "配置射击运动枪支时，由省级人民政府公安机关发给民用枪支持枪证件。"
     methods := [.literal]
     conclusion := "配置时单核省级公安机关发给持枪证件，中央批准不能代替。"
     scopeNote := "两项输入为配置事实及该发证事实，前者含适用范围及记录一致性。" },
   scopedResult⟩

theorem competitive_iff (f : SportRecord) :
    sportReview.expected (some .competitive) f = .established ↔
      f.provincialSportApproval = .established ∧ f.nationalSportProposal = .established ∧
      f.nationalPoliceApproval = .established := by
  simp only [sportReview, qualification, FactStatus.and_eq_established_iff]

theorem commercial_iff (f : SportRecord) :
    sportReview.expected (some .commercial) f = .established ↔
      f.provincialPoliceApproval = .established ∧ f.provincialPoliceReport = .established ∧
      f.nationalPoliceApproval = .established := by
  simp only [sportReview, qualification, FactStatus.and_eq_established_iff]

theorem sport_limits (f : SportRecord) (s i : FactStatus) :
    sportReview.expected none f = .undetermined ∧
    (sportIssue.expected s i = .established ↔ s = .established ∧ i = .established) := by
  cases s <;> cases i <;> exact ⟨rfl, by decide⟩

/-! ## 第7条的公务用枪审批和发证 -/

/-- 第7条的两种公安机关类别，分别指国务院公安部门、省级人民政府公安机关。 -/
@[legal_model, legal_non_action] inductive PoliceLevel where
  | national
  | provincial
  deriving DecidableEq, Repr

@[legal_model] def officialReview : LegalModel ((PoliceLevel → FactStatus) → FactStatus) :=
  ⟨{ source := sportUnits.reading.source.atPosition 7 "1"
       "配备公务用枪，由国务院公安部门或者省级人民政府公安机关审批。"
     methods := [.literal]
     conclusion := "任一列明机关审批即满足本款机关范围。"
     scopeNote := "单核审批机关类别，具体管辖和第5条主体另核。" },
   fun r => (r .national).or (r .provincial)⟩

@[legal_model] def officialPair :
    LegalModel (FactStatus → (PoliceLevel → FactStatus) → (PoliceLevel → FactStatus) → FactStatus) :=
  ⟨{ source := sportUnits.reading.source.atPosition 7 "2"
       "配备公务用枪时，由国务院公安部门或者省级人民政府公安机关发给公务用枪持枪证件。"
     methods := [.literal, .systematic]
     supporting := [⟨officialReview.reading.source, .relatedProvision, "另核审批机关。"⟩]
     conclusion := "两个环节各列两类机关，逐项核范围，不另加同一机关条件。"
     scopeNote := "只核配备时两环节机关类别，不认定任意组合均有个案权限。"
     externalFacts := ["公务配备事项和记录一致性、审批及公务用枪持枪证件发给记录。"] },
   fun s a i => scopedResult s ((officialReview.expected a).and ((i .national).or (i .provincial)))⟩

@[legal_model] def approvalLevels : LegalModel (List PoliceLevel) :=
  ⟨{ source := officialReview.reading.source
     methods := [.literal]
     conclusion := "两类公安机关均在本款审批机关范围内。"
     scopeNote := "只列公务用枪审批机关类别。" },
   [.national, .provincial]⟩

@[legal_model] def approvalTerms : LegalModel.EnumerationMapping approvalLevels where
  entries := [("国务院公安部门", [.national]), ("省级人民政府公安机关", [.provincial])]

@[legal_model] def issuanceLevels : LegalModel (List PoliceLevel) :=
  ⟨{ source := officialPair.reading.source
     methods := [.literal]
     conclusion := "两类公安机关均在本款发证机关范围内。"
     scopeNote := "只列公务用枪发证机关类别。" },
   [.national, .provincial]⟩

@[legal_model] def issuanceTerms : LegalModel.EnumerationMapping issuanceLevels where
  entries := [("国务院公安部门", [.national]), ("省级人民政府公安机关", [.provincial])]

theorem official_pair_iff (s : FactStatus) (a i : (PoliceLevel → FactStatus)) :
    officialPair.expected s a i = .established ↔ s = .established ∧
      (a .national = .established ∨ a .provincial = .established) ∧
      (i .national = .established ∨ i .provincial = .established) := by
  have alt (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  cases s <;> simp [officialPair, scopedResult, officialReview, FactStatus.and_eq_established_iff, alt]

/-! ## 第9、10条的配购证件 -/

/-- 第9条的狩猎场事项。机关层级没有对应者或替代依据待查时，市级环节留待核实。 -/
@[legal_model] structure GroundRecord where
  coherentGroundCase : FactStatus
  forestryApprovalDocument : FactStatus
  policeReviewAtLeastProvincial : FactStatus
  cityPurchaseCertificate : FactStatus

@[legal_model] def groundReview : LegalModel (GroundRecord → FactStatus) :=
  ⟨{ source := sportUnits.reading.source.atPosition 9 "1"
       "狩猎场配置猎枪，凭省级以上人民政府林业行政主管部门的批准文件，报省级以上人民政府公安机关审批，由设区的市级人民政府公安机关核发民用枪支配购证件。"
     methods := [.literal]
     conclusion := "林业批准文件和公安审批均含省级本级，配购证件另核设区的市级公安机关。"
     scopeNote := "仅核狩猎场配置猎枪的三个环节，不推定替代管辖。"
     externalFacts := ["事项及记录一致性、林业文件签发层级与效力、公安审批层级及配购证件核发。"] },
   fun f => scopedResult f.coherentGroundCase (f.forestryApprovalDocument.and
     (f.policeReviewAtLeastProvincial.and f.cityPurchaseCertificate))⟩

theorem ground_iff (f : GroundRecord) :
    groundReview.expected f = .established ↔ f.coherentGroundCase = .established ∧
      f.forestryApprovalDocument = .established ∧ f.policeReviewAtLeastProvincial = .established ∧
      f.cityPurchaseCertificate = .established := by
  by_cases h : f.coherentGroundCase = .established <;>
    simp [groundReview, scopedResult, h, FactStatus.and_eq_established_iff]

/-- 受理机关是否已经审查批准，与是否已经报请分开。 -/
@[legal_model] def referralDue : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sportUnits.reading.source.atPosition 10 "2"
       "受理申请的公安机关审查批准后，应当报请设区的市级人民政府公安机关核发民用枪支配购证件。"
     methods := [.literal]
     conclusion := "受理机关审查批准后触发报请义务，单有受理不足。"
     scopeNote := "第一项为本条申请已由公安机关受理且记录一致，第二项为该机关批准。第1款申请去向与材料不在此核验。" },
   scopedResult⟩

@[legal_model] def referralCheck :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := referralDue.reading.source
     methods := [.literal]
     conclusion := "仅核批准后是否向设区的市级公安机关报请核发配购证件。"
     scopeNote := "第三项指批准后向法定机关报请的事实，不要求已经核发。" },
   fun s a r => scopedResult (referralDue.expected s a) r⟩

theorem referral_iff (s a r : FactStatus) :
    (referralDue.expected s a = .established ↔ s = .established ∧ a = .established) ∧
    (referralCheck.expected s a r = .established ↔
      s = .established ∧ a = .established ∧ r = .established) := by
  cases s <;> cases a <;> cases r <;> decide

theorem city_unresolved (r : FactStatus) :
    groundReview.expected ⟨.established, .established, .established, .undetermined⟩ = .undetermined ∧
    referralDue.expected .established .established = .established ∧
    referralCheck.expected .established .established .undetermined = .undetermined ∧
    referralCheck.expected .established .undetermined r = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 第11条的申请期限 -/

/-- 已提出申请。s 核实适用对象、先后顺序及记录一致性，d 为配购后依法计入日数，
i 表示向原配购证件核发机关申请。零表示配购之后尚无计入日。 -/
@[legal_model] def filing : LegalModel (FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := sportUnits.reading.source.atPosition 11 "1"
       "配购猎枪、麻醉注射枪的单位和个人，必须在配购枪支后三十日内向核发民用枪支配购证件的公安机关申请领取民用枪支持枪证件。"
     methods := [.literal]
     conclusion := "三十日内含第三十日，截止行为为申请，申请须向原核发机关提出。"
     scopeNote := "仅核上述单位和个人已提出的持枪证件申请，不计算发证期限。"
     externalFacts := ["配购与申请的顺序、依法计入的日数及机关同一性。日期无效或计日未核用 none。"] },
   fun s d i => scopedResult s (match d with
     | none => FactStatus.undetermined.and i
     | some n => (FactStatus.ofBool (decide (n ≤ 30))).and i)⟩

theorem filing_iff (s i : FactStatus) (n : Nat) :
    filing.expected s (some n) i = .established ↔
      s = .established ∧ n ≤ 30 ∧ i = .established := by
  by_cases h : n ≤ 30 <;> cases s <;> cases i <;> simp [filing, scopedResult, h, FactStatus.ofBool] <;> decide

theorem filing_edges (i : FactStatus) :
    filing.expected .established (some 0) i = i ∧
    filing.expected .established (some 29) i = i ∧
    filing.expected .established (some 30) i = i ∧
    filing.expected .established (some 31) i = .negated := by
  cases i <;> decide

theorem missing_days (s i : FactStatus) :
    filing.expected s none i =
      if s = .established ∧ i = .negated then .negated else .undetermined := by
  cases s <;> cases i <;> decide

theorem outside_scope (s : FactStatus) (h : s ≠ .established) (d : Option Nat) (i : FactStatus) :
    filing.expected s d i = .undetermined := by
  simp [filing, scopedResult, h]

/-! ## 第12条的两种地域限制 -/

/-- 营业性射击场与狩猎场。 -/
@[legal_model, legal_non_action] inductive Venue where
  | range
  | ground
  deriving DecidableEq, Repr

@[legal_model] def venueTypes : LegalModel (List Venue) :=
  ⟨{ source := sportUnits.reading.source.atPosition 12 "1"
       "营业性射击场、狩猎场配置的民用枪支不得携带出营业性射击场、狩猎场。"
     methods := [.literal]
     conclusion := "仅列本款配置主体。"
     scopeNote := "不扩及其他配置主体。" },
   [.range, .ground]⟩

@[legal_model] def venueTerms : LegalModel.EnumerationMapping venueTypes where
  entries := [("营业性射击场", [.range]), ("狩猎场", [.ground])]

@[legal_model] def venueBan :
    LegalModel (Option Venue → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := venueTypes.reading.source
     methods := [.literal]
     conclusion := "配置场所与携出界限对应，核民用枪支是否被携出原配置场所。"
     scopeNote := "只判所述携出禁令是否命中，不据此判断其他携带行为合法。"
     externalFacts := ["主体、配置对象未核实、范围外或记录冲突用 none。后两项分别为携出营业性射击场、狩猎场的事实。"] },
   fun subject left right => match subject with
     | some .range => left
     | some .ground => right
     | none => .undetermined⟩

theorem venue_ban_iff (u : Option Venue) (l r : FactStatus) :
    venueBan.expected u l r = .established ↔
      (u = some .range ∧ l = .established) ∨ (u = some .ground ∧ r = .established) := by
  cases u with
  | none => simp [venueBan]
  | some v => cases v <;> simp [venueBan]

/-- 猎民与牧民。 -/
@[legal_model, legal_non_action] inductive Holder where
  | hunter
  | herder
  deriving DecidableEq, Repr

@[legal_model] def regionTypes : LegalModel (List Holder) :=
  ⟨{ source := sportUnits.reading.source.atPosition 12 "2"
       "猎民、牧民配置的猎枪不得携带出猎区、牧区。"
     methods := [.literal]
     conclusion := "仅列本款配置主体。"
     scopeNote := "不扩及其他配置主体。" },
   [.hunter, .herder]⟩

@[legal_model] def regionTerms : LegalModel.EnumerationMapping regionTypes where
  entries := [("猎民", [.hunter]), ("牧民", [.herder])]

@[legal_model] def regionBan :
    LegalModel (Option Holder → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := regionTypes.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨sportUnits.reading.source.atPosition 6 "2"
       "猎民在猎区、牧民在牧区，可以申请配置猎枪。猎区和牧区的区域由省级人民政府划定。",
       .relatedProvision, "按第6条主体与区域的对应关系理解。"⟩]
     conclusion := "按猎民对应猎区、牧民对应牧区核猎枪携出事实。"
     scopeNote := "只判所述携出禁令是否命中，不据此判断其他携带行为合法。"
     externalFacts := ["主体、配置对象未核实、范围外或记录冲突用 none。后两项分别为携出猎区、牧区的事实。"] },
   fun subject left right => match subject with
     | some .hunter => left
     | some .herder => right
     | none => .undetermined⟩

theorem region_ban_iff (u : Option Holder) (l r : FactStatus) :
    regionBan.expected u l r = .established ↔
      (u = some .hunter ∧ l = .established) ∨ (u = some .herder ∧ r = .established) := by
  cases u with
  | none => simp [regionBan]
  | some v => cases v <;> simp [regionBan]

theorem unverified_subject (l r : FactStatus) :
    venueBan.expected none l r = .undetermined ∧
    regionBan.expected none l r = .undetermined := by exact ⟨rfl, rfl⟩

example : regionBan.expected (some .hunter) .established .negated = .established ∧
    regionBan.expected (some .herder) .established .negated = .negated := by decide

-- 同一机关名称和同类事项在相邻条款反复出现，回归检查主引及地域辅引的定位。
example :
    [sportUnits.reading.source, officialReview.reading.source, officialPair.reading.source,
     sportReview.reading.source, sportIssue.reading.source, groundReview.reading.source,
     referralDue.reading.source, filing.reading.source, venueTypes.reading.source,
     regionTypes.reading.source].map (fun x => (x.provision.article, x.provision.paragraph)) =
    [(6, "1.1"), (7, "1"), (7, "2"), (8, "1"), (8, "2"), (9, "1"), (10, "2"),
     (11, "1"), (12, "1"), (12, "2")] ∧
    regionBan.reading.supporting.map (fun x =>
      (x.source.provision.article, x.source.provision.paragraph)) = [(6, "2")] := by decide

/-! ## NormVerify 逐条结构化对照投影 -/

/-- 第6至12条民用与公务枪支配置、审批、发证与携出限制条款分项。 -/
@[legal_model, legal_non_action] inductive PermitNormClause where
  | art6p1Lead
  | art6p1SportUnits
  | art6p1HuntingGround
  | art6p1WildlifeUnits
  | art6p2HunterHerderApply
  | art6p2ProvinceDesignate
  | art6p3Measures
  | art7p1OfficialApprove
  | art7p2OfficialCert
  | art8p1CompetitiveApprove
  | art8p1CommercialApprove
  | art8p2SportCert
  | art9p1HuntingPermit
  | art10p1WildlifeApply
  | art10p1HunterApply
  | art10p1HerderApply
  | art10p2PurchasePermit
  | art11p1CertDeadline
  | art12p1VenueCarryBan
  | art12p2RegionCarryBan
  deriving DecidableEq

@[legal_model] def art6p1LeadModel : LegalModel (List PermitNormClause) :=
  (sportUnits.reading.source.atPosition 6 "1" "下列单位可以配置民用枪支：").literalModel
    "第6条第1款统领句限定可配置民用枪支的单位类别范围。"
    "覆盖第6条第1款统领句，三项具体单位见分项投影。"
    [.art6p1Lead]

@[legal_model] def art6p1LeadMapping : LegalModel.EnumerationMapping art6p1LeadModel :=
  art6p1LeadModel.mapSingleExplicit "下列单位可以配置民用枪支" [.art6p1Lead]

@[legal_model] def art6p1i1Model : LegalModel (List PermitNormClause) :=
  (sportUnits.reading.source.atPosition 6 "1" "经省级人民政府体育行政主管部门批准专门从事射击竞技体育运动的单位、经省级人民政府公安机关批准的营业性射击场，可以配置射击运动枪支；").literalModel
    "经省级体育主管部门批准的射击竞技单位与经省级公安机关批准的营业性射击场可以配置射击运动枪支。"
    "对应第6条第1款第1项抽取记录，具体资格判断见 qualification。"
    [.art6p1SportUnits]

@[legal_model] def art6p1i1Mapping : LegalModel.EnumerationMapping art6p1i1Model :=
  art6p1i1Model.mapSingleExplicit "经省级人民政府体育行政主管部门批准专门从事射击竞技体育运动的单位、经省级人民政府公安机关批准的营业性射击场，可以配置射击运动枪支"
  [.art6p1SportUnits]

@[norm_projection] def art6p1i1Projection : LegalModel.EnumerationProjection art6p1i1Model :=
  art6p1i1Mapping.statement .permission
    "经省级人民政府体育行政主管部门批准专门从事射击竞技体育运动的单位、经省级人民政府公安机关批准的营业性射击场"
    (decode := art6p1i1Mapping.decodeExact "可以配置射击运动枪支"
      "经省级人民政府体育行政主管部门批准专门从事射击竞技体育运动的单位、经省级人民政府公安机关批准的营业性射击场，可以配置射击运动枪支")
    (prerequisites := ["经省级人民政府体育行政主管部门批准专门从事射击竞技体育运动", "经省级人民政府公安机关批准"])

@[legal_model] def art6p1i2Model : LegalModel (List PermitNormClause) :=
  (sportUnits.reading.source.atPosition 6 "1" "经省级以上人民政府林业行政主管部门批准的狩猎场，可以配置猎枪；").literalModel
    "经省级以上林业行政主管部门批准的狩猎场可以配置猎枪。"
    "对应第6条第1款第2项。"
    [.art6p1HuntingGround]

@[legal_model] def art6p1i2Mapping : LegalModel.EnumerationMapping art6p1i2Model :=
  art6p1i2Model.mapSingleExplicit "经省级以上人民政府林业行政主管部门批准的狩猎场，可以配置猎枪" [.art6p1HuntingGround]

@[norm_projection] def art6p1i2Projection : LegalModel.EnumerationProjection art6p1i2Model :=
  art6p1i2Mapping.statement .permission "经省级以上人民政府林业行政主管部门批准的狩猎场"
    (decode := art6p1i2Mapping.decodeExact "可以配置猎枪"
      "经省级以上人民政府林业行政主管部门批准的狩猎场，可以配置猎枪")
    (prerequisites := ["经省级以上人民政府林业行政主管部门批准"])

@[legal_model] def art6p1i3Model : LegalModel (List PermitNormClause) :=
  (sportUnits.reading.source.atPosition 6 "1" "野生动物保护、饲养、科研单位因业务需要，可以配置猎枪、麻醉注射枪。").literalModel
    "野生动物保护、饲养、科研单位因业务需要可以配置猎枪、麻醉注射枪。"
    "对应第6条第1款第3项。"
    [.art6p1WildlifeUnits]

@[legal_model] def art6p1i3Mapping : LegalModel.EnumerationMapping art6p1i3Model :=
  art6p1i3Model.mapSingleExplicit "野生动物保护、饲养、科研单位因业务需要，可以配置猎枪、麻醉注射枪" [.art6p1WildlifeUnits]

@[norm_projection] def art6p1i3Projection : LegalModel.EnumerationProjection art6p1i3Model :=
  art6p1i3Mapping.statement .permission "野生动物保护、饲养、科研单位"
    (decode := art6p1i3Mapping.decodeExact "可以配置猎枪、麻醉注射枪"
      "野生动物保护、饲养、科研单位因业务需要，可以配置猎枪、麻醉注射枪")
    (prerequisites := ["因业务需要"])

@[legal_model] def art6p2r0Model : LegalModel (List PermitNormClause) :=
  (sportUnits.reading.source.atPosition 6 "2" "猎民在猎区、牧民在牧区，可以申请配置猎枪。").literalModel
    "猎民在猎区、牧民在牧区可以申请配置猎枪。"
    "对应第6条第2款前句。"
    [.art6p2HunterHerderApply]

@[legal_model] def art6p2r0Mapping : LegalModel.EnumerationMapping art6p2r0Model :=
  art6p2r0Model.mapSingleExplicit "猎民在猎区、牧民在牧区，可以申请配置猎枪" [.art6p2HunterHerderApply]

@[norm_projection] def art6p2r0Projection : LegalModel.EnumerationProjection art6p2r0Model :=
  art6p2r0Mapping.statement .permission "猎民、牧民"
    (decode := art6p2r0Mapping.decodeExact "可以申请配置猎枪"
      "猎民在猎区、牧民在牧区，可以申请配置猎枪")
    (prerequisites := ["在猎区、牧区"])
    (territorialScope := some "猎区、牧区")

@[legal_model] def art6p2r1Model : LegalModel (List PermitNormClause) :=
  (sportUnits.reading.source.atPosition 6 "2" "猎区和牧区的区域由省级人民政府划定。").literalModel
    "猎区和牧区的区域由省级人民政府划定。"
    "对应第6条第2款后句。"
    [.art6p2ProvinceDesignate]

@[legal_model] def art6p2r1Mapping : LegalModel.EnumerationMapping art6p2r1Model :=
  art6p2r1Model.mapSingleExplicit "猎区和牧区的区域由省级人民政府划定" [.art6p2ProvinceDesignate]

@[norm_projection] def art6p2r1Projection : LegalModel.EnumerationProjection art6p2r1Model :=
  art6p2r1Mapping.statement .authority "省级人民政府"
    (decode := art6p2r1Mapping.decodeExact "划定猎区和牧区的区域"
      "猎区和牧区的区域由省级人民政府划定")

@[legal_model] def art6p3Model : LegalModel (List PermitNormClause) :=
  (sportUnits.reading.source.atPosition 6 "3" "配置民用枪支的具体办法，由国务院公安部门按照严格控制的原则制定，报国务院批准后施行。").literalModel
    "配置民用枪支的具体办法由国务院公安部门按严格控制原则制定并报国务院批准后施行。"
    "对应第6条第3款。"
    [.art6p3Measures]

@[legal_model] def art6p3Mapping : LegalModel.EnumerationMapping art6p3Model :=
  art6p3Model.mapSingleExplicit "配置民用枪支的具体办法，由国务院公安部门按照严格控制的原则制定，报国务院批准后施行" [.art6p3Measures]

@[norm_projection] def art6p3Projection : LegalModel.EnumerationProjection art6p3Model :=
  art6p3Mapping.statement .procedure "国务院公安部门"
    (decode := art6p3Mapping.decodeExact "制定配置民用枪支的具体办法，报国务院批准后施行"
      "配置民用枪支的具体办法，由国务院公安部门按照严格控制的原则制定，报国务院批准后施行")

@[legal_model] def art7p1Model : LegalModel (List PermitNormClause) :=
  officialReview.reading.source.literalModel
    "配备公务用枪由国务院公安部门或者省级人民政府公安机关审批。"
    "对应第7条第1款。"
    [.art7p1OfficialApprove]

@[legal_model] def art7p1Mapping : LegalModel.EnumerationMapping art7p1Model :=
  art7p1Model.mapSingleExplicit "配备公务用枪，由国务院公安部门或者省级人民政府公安机关审批" [.art7p1OfficialApprove]

@[norm_projection] def art7p1Projection : LegalModel.EnumerationProjection art7p1Model :=
  art7p1Mapping.statement .authority "国务院公安部门或者省级人民政府公安机关"
    (decode := art7p1Mapping.decodeExact "审批配备公务用枪"
      "配备公务用枪，由国务院公安部门或者省级人民政府公安机关审批")

@[legal_model] def art7p2Model : LegalModel (List PermitNormClause) :=
  officialPair.reading.source.literalModel
    "配备公务用枪时由国务院公安部门或者省级人民政府公安机关发给公务用枪持枪证件。"
    "对应第7条第2款。"
    [.art7p2OfficialCert]

@[legal_model] def art7p2Mapping : LegalModel.EnumerationMapping art7p2Model :=
  art7p2Model.mapSingleExplicit "配备公务用枪时，由国务院公安部门或者省级人民政府公安机关发给公务用枪持枪证件" [.art7p2OfficialCert]

@[norm_projection] def art7p2Projection : LegalModel.EnumerationProjection art7p2Model :=
  art7p2Mapping.statement .procedure "国务院公安部门或者省级人民政府公安机关"
    (decode := art7p2Mapping.decodeExact "发给公务用枪持枪证件"
      "配备公务用枪时，由国务院公安部门或者省级人民政府公安机关发给公务用枪持枪证件")
    (prerequisites := ["配备公务用枪时"])

@[legal_model] def art8p1r0Model : LegalModel (List PermitNormClause) :=
  (sportUnits.reading.source.atPosition 8 "1" "专门从事射击竞技体育运动的单位配置射击运动枪支，由国务院体育行政主管部门提出，由国务院公安部门审批。").literalModel
    "射击竞技体育运动单位配置射击运动枪支，由国务院体育行政主管部门提出、国务院公安部门审批。"
    "对应第8条第1款前句。"
    [.art8p1CompetitiveApprove]

@[legal_model] def art8p1r0Mapping : LegalModel.EnumerationMapping art8p1r0Model :=
  art8p1r0Model.mapSingleExplicit "专门从事射击竞技体育运动的单位配置射击运动枪支，由国务院体育行政主管部门提出，由国务院公安部门审批" [.art8p1CompetitiveApprove]

@[norm_projection] def art8p1r0Projection : LegalModel.EnumerationProjection art8p1r0Model :=
  art8p1r0Mapping.statement .procedure "国务院体育行政主管部门、国务院公安部门"
    (decode := art8p1r0Mapping.decodeExact
      "专门从事射击竞技体育运动的单位配置射击运动枪支，由国务院体育行政主管部门提出，由国务院公安部门审批"
      "专门从事射击竞技体育运动的单位配置射击运动枪支，由国务院体育行政主管部门提出，由国务院公安部门审批")

@[legal_model] def art8p1r1Model : LegalModel (List PermitNormClause) :=
  (sportUnits.reading.source.atPosition 8 "1" "营业性射击场配置射击运动枪支，由省级人民政府公安机关报国务院公安部门批准。").literalModel
    "营业性射击场配置射击运动枪支，由省级人民政府公安机关报国务院公安部门批准。"
    "对应第8条第1款后句。"
    [.art8p1CommercialApprove]

@[legal_model] def art8p1r1Mapping : LegalModel.EnumerationMapping art8p1r1Model :=
  art8p1r1Model.mapSingleExplicit "营业性射击场配置射击运动枪支，由省级人民政府公安机关报国务院公安部门批准" [.art8p1CommercialApprove]

@[norm_projection] def art8p1r1Projection : LegalModel.EnumerationProjection art8p1r1Model :=
  art8p1r1Mapping.statement .procedure "省级人民政府公安机关、国务院公安部门"
    (decode := art8p1r1Mapping.decodeExact
      "营业性射击场配置射击运动枪支，由省级人民政府公安机关报国务院公安部门批准"
      "营业性射击场配置射击运动枪支，由省级人民政府公安机关报国务院公安部门批准")

@[legal_model] def art8p2Model : LegalModel (List PermitNormClause) :=
  sportIssue.reading.source.literalModel
    "配置射击运动枪支时，由省级人民政府公安机关发给民用枪支持枪证件。"
    "对应第8条第2款。"
    [.art8p2SportCert]

@[legal_model] def art8p2Mapping : LegalModel.EnumerationMapping art8p2Model :=
  art8p2Model.mapSingleExplicit "配置射击运动枪支时，由省级人民政府公安机关发给民用枪支持枪证件" [.art8p2SportCert]

@[norm_projection] def art8p2Projection : LegalModel.EnumerationProjection art8p2Model :=
  art8p2Mapping.statement .procedure "省级人民政府公安机关"
    (decode := art8p2Mapping.decodeExact "发给民用枪支持枪证件"
      "配置射击运动枪支时，由省级人民政府公安机关发给民用枪支持枪证件")
    (prerequisites := ["配置射击运动枪支时"])

@[legal_model] def art9p1Model : LegalModel (List PermitNormClause) :=
  groundReview.reading.source.literalModel
    "狩猎场配置猎枪凭省级以上林业主管部门批准文件报省级以上公安机关审批，并由设区的市级公安机关核发配购证件。"
    "对应第9条。"
    [.art9p1HuntingPermit]

@[legal_model] def art9p1Mapping : LegalModel.EnumerationMapping art9p1Model :=
  art9p1Model.mapSingleExplicit "狩猎场配置猎枪，凭省级以上人民政府林业行政主管部门的批准文件，报省级以上人民政府公安机关审批，由设区的市级人民政府公安机关核发民用枪支配购证件"
  [.art9p1HuntingPermit]

@[norm_projection] def art9p1Projection : LegalModel.EnumerationProjection art9p1Model :=
  art9p1Mapping.statement .procedure "省级以上人民政府公安机关、设区的市级人民政府公安机关"
    (decode := art9p1Mapping.decodeExact
      "狩猎场配置猎枪，凭省级以上人民政府林业行政主管部门的批准文件，报省级以上人民政府公安机关审批，由设区的市级人民政府公安机关核发民用枪支配购证件"
      "狩猎场配置猎枪，凭省级以上人民政府林业行政主管部门的批准文件，报省级以上人民政府公安机关审批，由设区的市级人民政府公安机关核发民用枪支配购证件")
    (prerequisites := ["凭省级以上人民政府林业行政主管部门的批准文件"])

@[legal_model] def art10p1r0Model : LegalModel (List PermitNormClause) :=
  (sportUnits.reading.source.atPosition 10 "1" "野生动物保护、饲养、科研单位申请配置猎枪、麻醉注射枪的，应当凭其所在地的县级人民政府野生动物行政主管部门核发的狩猎证或者特许猎捕证和单位营业执照，向所在地的县级人民政府公安机关提出；").literalModel
    "野生动物保护、饲养、科研单位申请配置猎枪、麻醉注射枪须凭狩猎证或特许猎捕证及营业执照向县级公安机关提出。"
    "对应第10条第1款第1分句。"
    [.art10p1WildlifeApply]

@[legal_model] def art10p1r0Mapping : LegalModel.EnumerationMapping art10p1r0Model :=
  art10p1r0Model.mapSingleExplicit "野生动物保护、饲养、科研单位申请配置猎枪、麻醉注射枪的，应当凭其所在地的县级人民政府野生动物行政主管部门核发的狩猎证或者特许猎捕证和单位营业执照，向所在地的县级人民政府公安机关提出"
  [.art10p1WildlifeApply]

@[norm_projection] def art10p1r0Projection : LegalModel.EnumerationProjection art10p1r0Model :=
  art10p1r0Mapping.statement .procedure "野生动物保护、饲养、科研单位"
    (decode := art10p1r0Mapping.decodeExact
      "申请配置猎枪、麻醉注射枪的，应当凭狩猎证或者特许猎捕证和单位营业执照向所在地的县级人民政府公安机关提出"
      "野生动物保护、饲养、科研单位申请配置猎枪、麻醉注射枪的，应当凭其所在地的县级人民政府野生动物行政主管部门核发的狩猎证或者特许猎捕证和单位营业执照，向所在地的县级人民政府公安机关提出")
    (prerequisites := ["凭其所在地的县级人民政府野生动物行政主管部门核发的狩猎证或者特许猎捕证和单位营业执照"])

@[legal_model] def art10p1r1Model : LegalModel (List PermitNormClause) :=
  (sportUnits.reading.source.atPosition 10 "1" "猎民申请配置猎枪的，应当凭其所在地的县级人民政府野生动物行政主管部门核发的狩猎证和个人身份证件，向所在地的县级人民政府公安机关提出；").literalModel
    "猎民申请配置猎枪须凭县级野生动物主管部门核发的狩猎证和个人身份证件向县级公安机关提出。"
    "对应第10条第1款第2分句。"
    [.art10p1HunterApply]

@[legal_model] def art10p1r1Mapping : LegalModel.EnumerationMapping art10p1r1Model :=
  art10p1r1Model.mapSingleExplicit "猎民申请配置猎枪的，应当凭其所在地的县级人民政府野生动物行政主管部门核发的狩猎证和个人身份证件，向所在地的县级人民政府公安机关提出"
  [.art10p1HunterApply]

@[norm_projection] def art10p1r1Projection : LegalModel.EnumerationProjection art10p1r1Model :=
  art10p1r1Mapping.statement .procedure "猎民"
    (decode := art10p1r1Mapping.decodeExact
      "申请配置猎枪的，应当凭狩猎证和个人身份证件向所在地的县级人民政府公安机关提出"
      "猎民申请配置猎枪的，应当凭其所在地的县级人民政府野生动物行政主管部门核发的狩猎证和个人身份证件，向所在地的县级人民政府公安机关提出")
    (prerequisites := ["凭其所在地的县级人民政府野生动物行政主管部门核发的狩猎证和个人身份证件"])

@[legal_model] def art10p1r2Model : LegalModel (List PermitNormClause) :=
  (sportUnits.reading.source.atPosition 10 "1" "牧民申请配置猎枪的，应当凭个人身份证件，向所在地的县级人民政府公安机关提出。").literalModel
    "牧民申请配置猎枪须凭个人身份证件向所在地的县级人民政府公安机关提出。"
    "对应第10条第1款第3分句。"
    [.art10p1HerderApply]

@[legal_model] def art10p1r2Mapping : LegalModel.EnumerationMapping art10p1r2Model :=
  art10p1r2Model.mapSingleExplicit "牧民申请配置猎枪的，应当凭个人身份证件，向所在地的县级人民政府公安机关提出" [.art10p1HerderApply]

@[norm_projection] def art10p1r2Projection : LegalModel.EnumerationProjection art10p1r2Model :=
  art10p1r2Mapping.statement .procedure "牧民"
    (decode := art10p1r2Mapping.decodeExact
      "申请配置猎枪的，应当凭个人身份证件向所在地的县级人民政府公安机关提出"
      "牧民申请配置猎枪的，应当凭个人身份证件，向所在地的县级人民政府公安机关提出")
    (prerequisites := ["凭个人身份证件"])

@[legal_model] def art10p2Model : LegalModel (List PermitNormClause) :=
  referralDue.reading.source.literalModel
    "受理申请的公安机关审查批准后应当报请设区的市级人民政府公安机关核发民用枪支配购证件。"
    "对应第10条第2款。"
    [.art10p2PurchasePermit]

@[legal_model] def art10p2Mapping : LegalModel.EnumerationMapping art10p2Model :=
  art10p2Model.mapSingleExplicit "受理申请的公安机关审查批准后，应当报请设区的市级人民政府公安机关核发民用枪支配购证件" [.art10p2PurchasePermit]

@[norm_projection] def art10p2Projection : LegalModel.EnumerationProjection art10p2Model :=
  art10p2Mapping.statement .procedure "受理申请的公安机关、设区的市级人民政府公安机关"
    (decode := art10p2Mapping.decodeExact "审查批准后，报请设区的市级人民政府公安机关核发民用枪支配购证件"
      "受理申请的公安机关审查批准后，应当报请设区的市级人民政府公安机关核发民用枪支配购证件")
    (prerequisites := ["受理申请的公安机关审查批准后"])

@[legal_model] def art11p1Model : LegalModel (List PermitNormClause) :=
  filing.reading.source.literalModel
    "配购猎枪、麻醉注射枪的单位和个人必须在配购枪支后三十日内向核发配购证件的公安机关申领持枪证件。"
    "对应第11条。"
    [.art11p1CertDeadline]

@[legal_model] def art11p1Mapping : LegalModel.EnumerationMapping art11p1Model :=
  art11p1Model.mapSingleExplicit "配购猎枪、麻醉注射枪的单位和个人，必须在配购枪支后三十日内向核发民用枪支配购证件的公安机关申请领取民用枪支持枪证件" [.art11p1CertDeadline]

@[norm_projection] def art11p1Projection : LegalModel.EnumerationProjection art11p1Model :=
  art11p1Mapping.statement .duty "配购猎枪、麻醉注射枪的单位和个人"
    (decode := art11p1Mapping.decodeExact
      "必须在配购枪支后三十日内向核发民用枪支配购证件的公安机关申请领取民用枪支持枪证件"
      "配购猎枪、麻醉注射枪的单位和个人，必须在配购枪支后三十日内向核发民用枪支配购证件的公安机关申请领取民用枪支持枪证件")
    (prerequisites := ["配购枪支后"])
    (proceduralTiming := some "三十日内")
    (quantityConstraint := some "三十日")

@[legal_model] def art12p1Model : LegalModel (List PermitNormClause) :=
  venueTypes.reading.source.literalModel
    "营业性射击场、狩猎场配置的民用枪支不得携带出营业性射击场、狩猎场。"
    "对应第12条第1款。"
    [.art12p1VenueCarryBan]

@[legal_model] def art12p1Mapping : LegalModel.EnumerationMapping art12p1Model :=
  art12p1Model.mapSingleExplicit "营业性射击场、狩猎场配置的民用枪支不得携带出营业性射击场、狩猎场" [.art12p1VenueCarryBan]

@[norm_projection] def art12p1Projection : LegalModel.EnumerationProjection art12p1Model :=
  art12p1Mapping.statement .prohibition "营业性射击场、狩猎场"
    (decode := art12p1Mapping.decodeExact "将配置的民用枪支携带出营业性射击场、狩猎场"
      "营业性射击场、狩猎场配置的民用枪支不得携带出营业性射击场、狩猎场")

@[legal_model] def art12p2Model : LegalModel (List PermitNormClause) :=
  regionTypes.reading.source.literalModel
    "猎民、牧民配置的猎枪不得携带出猎区、牧区。"
    "对应第12条第2款。"
    [.art12p2RegionCarryBan]

@[legal_model] def art12p2Mapping : LegalModel.EnumerationMapping art12p2Model :=
  art12p2Model.mapSingleExplicit "猎民、牧民配置的猎枪不得携带出猎区、牧区" [.art12p2RegionCarryBan]

@[norm_projection] def art12p2Projection : LegalModel.EnumerationProjection art12p2Model :=
  art12p2Mapping.statement .prohibition "猎民、牧民"
    (decode := art12p2Mapping.decodeExact "将配置的猎枪携带出猎区、牧区"
      "猎民、牧民配置的猎枪不得携带出猎区、牧区")

end CnLaw.Semantics.FirearmsControl.Permits
