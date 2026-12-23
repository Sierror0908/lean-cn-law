import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国消防法》工程、营业与消防组织（2021-04-29 第二次修正并施行）
第10至13条按工程阶段分流，第15条另查营业许可，第17、39、45条选取巡查、
建队与现场决定权。官方正文及配套依据见双语映射 fire-protection-regime。
每次核同一对象、同一阶段。事实未核或证据相互冲突填未定。
判断仅指指定条件是否成立，否定结果不能推出许可、免责或其他路径不适用。
-/

namespace CnLaw.Semantics.FireProtection.Regime
open CnLaw CnLaw.Organization

/-- 建设单位的报审义务与申请施工许可、批准开工报告时的供图供资料义务。 -/
@[legal_model] def design :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ 11 "1"
         "国务院住房和城乡建设主管部门规定的特殊建设工程，建设单位应当将消防设计文件报送住房和城乡建设主管部门审查，住房和城乡建设主管部门依法对审查的结果负责。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 10 "1"
         "对按照国家工程建设消防技术标准需要进行消防设计的建设工程，实行建设工程消防设计审查验收制度。",
         .relatedProvision, "两路均在按国家标准需要消防设计的工程内辨别。"⟩,
       ⟨.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 11 "2"
         "前款规定以外的其他建设工程，建设单位申请领取施工许可证或者申请批准开工报告时应当提供满足施工需要的消防设计图纸及技术资料。",
         .relatedProvision, "其他工程在两种申请中任一种提出时提供材料。"⟩]
     conclusion := "特殊工程报审不以申请开工为条件，其他工程须结合申请时点。"
     scopeNote := "不判断主管部门是否已履行审查责任。特殊工程与无需设计的矛盾记录待核。"
     externalFacts := ["按标准需设计、属特殊工程、申请领证、申请批准开工报告。"] },
   fun needed special license report =>
     if needed = .negated ∧ special = .established then (.undetermined, .undetermined)
     else (needed.and special, needed.and (special.not.and (license.or report)))⟩

theorem design_scope (s l r : FactStatus) :
    design.expected .established .negated .established r = (.negated, .established) ∧
    design.expected .negated .negated l r = (.negated, .negated) ∧
    (design.expected .undetermined s l r).1 ≠ .established ∧
    (design.expected .undetermined s l r).2 ≠ .established ∧
    design.expected .negated .established l r = (.undetermined, .undetermined) := by
  cases s <;> cases l <;> cases r <;> decide

theorem design_routes (l r : FactStatus) :
    design.expected .established .established l r = (.established, .negated) ∧
    ((design.expected .established .negated l r).2 = .established ↔
      l = .established ∨ r = .established) := by
  cases l <;> cases r <;> decide

/-- 在第10条范围内，分别判断建设、施工单位的施工禁令和有关部门的发证、批准禁令。
审查合格为否表示确定未经审查或确定不合格，材料须分别满足施工需要。 -/
@[legal_model] def construction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ 12 "1"
         "特殊建设工程未经消防设计审查或者审查不合格的，建设单位、施工单位不得施工；其他建设工程，建设单位未提供满足施工需要的消防设计图纸及技术资料的，有关部门不得发放施工许可证或者批准开工报告。"
     methods := [.literal, .systematic]
     supporting := [⟨design.reading.source, .relatedProvision, "沿用特殊工程分类。"⟩]
     conclusion := "特殊工程只查审查合格状态，其他工程缺图或缺技术资料均阻却发证及批准。"
     scopeNote := "仅核两项禁令，不从未见合格证明推定未经审查。"
     externalFacts := ["特殊工程、审查合格、提供足用图纸、提供足用技术资料。"] },
   fun special passed drawings data =>
     (special.and passed.not, special.not.and (drawings.and data).not)⟩

theorem construction_bars (s p d t : FactStatus) :
    ((construction.expected s p d t).1 = .established ↔
      s = .established ∧ p = .negated) ∧
    ((construction.expected s p d t).2 = .established ↔
      s = .negated ∧ (d = .negated ∨ t = .negated)) := by
  cases s <;> cases p <;> cases d <;> cases t <;> decide

/-- 建设单位竣工申请消防验收、其他工程验收后备案、主管部门对其他工程抽查。
末项为抽查制度适用范围，不断言每个工程必被抽中。 -/
@[legal_model] def completion :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ 13 "1"
         "国务院住房和城乡建设主管部门规定应当申请消防验收的建设工程竣工，建设单位应当向住房和城乡建设主管部门申请消防验收。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 13 "2"
         "前款规定以外的其他建设工程，建设单位在验收后应当报住房和城乡建设主管部门备案，住房和城乡建设主管部门应当进行抽查。",
       .relatedProvision, "分别核对验收后的备案时点和抽查范围。"⟩]
     conclusion := "应申请消防验收的工程看竣工，其他工程的备案看验收。"
     scopeNote := "按本条核触发点。配套规章的申请手续和抽查比例另核。"
     externalFacts := ["依法应申请消防验收、工程竣工、建设单位已完成竣工验收。"] },
   fun required finished accepted =>
     if finished = .negated ∧ accepted = .established then
       (.undetermined, .undetermined, required.not)
     else (required.and finished, required.not.and accepted, required.not)⟩

theorem filing_sequence (r : FactStatus) :
    completion.expected r .established .negated = (r, .negated, r.not) ∧
    completion.expected r .established .established = (r, r.not, r.not) ∧
    completion.expected r .negated .established = (.undetermined, .undetermined, r.not) := by
  cases r <;> decide

/-- 第一项为禁止投入使用，第二项为应停止使用。抽查失败须有依法抽查不合格的事实。 -/
@[legal_model] def useBars :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ 13 "3"
         "依法应当进行消防验收的建设工程，未经消防验收或者消防验收不合格的，禁止投入使用；其他建设工程经依法抽查不合格的，应当停止使用。"
     methods := [.literal]
     conclusion := "未验收或验收不合格触发前一路禁令。其他工程只有依法抽查不合格才触发本款停用。"
     scopeNote := "限本款的两类工程，未抽查与抽查结果待核分开，不判整改后恢复使用。"
     externalFacts := ["依法须消防验收、消防验收合格、依法抽查不合格。"] },
   fun required passed failedSample =>
     (required.and passed.not, required.not.and failedSample)⟩

theorem use_triggers (r p f : FactStatus) :
    ((useBars.expected r p f).1 = .established ↔ r = .established ∧ p = .negated) ∧
    ((useBars.expected r p f).2 = .established ↔ r = .negated ∧ f = .established) := by
  cases r <;> cases p <;> cases f <;> decide

theorem filing_duty_and_stop (p : FactStatus) :
    (completion.expected .negated .established .established).2.1 = .established ∧
    useBars.expected .negated p .established = (.negated, .established) ∧
    useBars.expected .negated p .undetermined = (.negated, .undetermined) := by
  cases p <;> decide

/-- 第15条的公众聚集场所。承诺路径指已按第一款作出承诺，否指明确选择不采用。
两条路径分别读取材料条件或检查结论。第二项是承诺后的及时核查义务。 -/
@[legal_model] def permit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ 15 "2"
         "消防救援机构对申请人提交的材料进行审查；申请材料齐全、符合法定形式的，应当予以许可。消防救援机构应当根据消防技术标准和管理规定，及时对作出承诺的公众聚集场所进行核查。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 15 "1"
         "公众聚集场所投入使用、营业前消防安全检查实行告知承诺管理。公众聚集场所在投入使用、营业前，建设单位或者使用单位应当向场所所在地的县级以上地方人民政府消防救援机构申请消防安全检查，作出场所符合消防技术标准和管理规定的承诺，提交规定的材料，并对其承诺和材料的真实性负责。",
         .relatedProvision, "限建设单位或使用单位向有管辖权的消防救援机构申请的场景。"⟩,
       ⟨.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 15 "3"
         "申请人选择不采用告知承诺方式办理的，消防救援机构应当自受理申请之日起十个工作日内，根据消防技术标准和管理规定，对该场所进行检查。经检查符合消防安全要求的，应当予以许可。",
         .relatedProvision, "明确选择不采用时以检查符合要求为许可条件。"⟩]
     conclusion := "作出承诺后，材料齐全且形式合法即应许可，仍须及时核查。不采用承诺则看检查结果。"
     scopeNote := "核消防救援机构的义务，不推定已发许可。路径不明或证据冲突保留未定。"
     externalFacts := ["办理路径、材料齐全、符合法定形式、经检查符合消防安全要求。"] },
   fun commitment complete formal safe =>
     match commitment with
     | .established => (complete.and formal, .established)
     | .negated => (safe, .negated)
     | .undetermined => (.undetermined, .undetermined)⟩

theorem permit_routes (c f s : FactStatus) :
    ((permit.expected .established c f s).1 = .established ↔
      c = .established ∧ f = .established) ∧
    (permit.expected .established c f s).2 = .established ∧
    permit.expected .negated c f s = (s, .negated) ∧
    permit.expected .undetermined c f s = (.undetermined, .undetermined) := by
  cases c <;> cases f <;> cases s <;> decide

/-- 已受理且已检查，按依法核定计入的工作日数核对期限。0 表示尚无计入日。
输入沿用 permit 的承诺路径状态、计入日数。 -/
@[legal_model] def inspectionTime : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ 15 "3"
         "申请人选择不采用告知承诺方式办理的，消防救援机构应当自受理申请之日起十个工作日内，根据消防技术标准和管理规定，对该场所进行检查。经检查符合消防安全要求的，应当予以许可。"
     methods := [.literal]
     conclusion := "自受理申请起十个工作日内检查，内含第十个工作日。"
     scopeNote := "只核非承诺方式的检查，未核定路径或日数及承诺核查均不按此期限判断。"
     externalFacts := ["不采用承诺、从受理至检查依法计入的工作日数，由外部核定起算和工作日历。"] },
   fun commitment days => match commitment, days with
     | .negated, some d => .ofBool (decide (d ≤ 10))
     | _, _ => .undetermined⟩

theorem inspection_limit (d : Nat) :
    (inspectionTime.expected .negated (some d) = .established ↔ d ≤ 10) ∧
    (inspectionTime.expected .negated (some d) = .negated ↔ 11 ≤ d) := by
  by_cases h : d ≤ 10 <;> simp [inspectionTime, FactStatus.ofBool, h] <;> omega

theorem inspection_edges (r : FactStatus) (d : Option Nat) :
    inspectionTime.expected r none = .undetermined ∧
    inspectionTime.expected .established d = .undetermined ∧
    inspectionTime.expected .undetermined d = .undetermined ∧
    inspectionTime.expected .negated (some 0) = .established ∧
    inspectionTime.expected .negated (some 9) = .established ∧
    inspectionTime.expected .negated (some 10) = .established ∧
    inspectionTime.expected .negated (some 11) = .negated := by
  cases r <;> exact ⟨rfl, rfl, rfl, by decide⟩

/-- 另核公众聚集场所投入使用、营业禁令。 -/
@[legal_model] def openingBar : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ 15 "4"
         "公众聚集场所未经消防救援机构许可的，不得投入使用、营业。消防安全检查的具体办法，由国务院应急管理部门制定。"
     methods := [.literal]
     conclusion := "公众聚集场所未取得消防救援机构许可时，两种活动均受禁止。"
     scopeNote := "场所属性未确认或不属该类，不据此判断能否营业。"
     externalFacts := ["属于公众聚集场所、实际取得许可。"] },
   fun publicVenue granted =>
     if publicVenue = .established then granted.not else .undetermined⟩

theorem duty_without_permission (s : FactStatus) :
    (permit.expected .established .established .established s).1 = .established ∧
    openingBar.expected .established .negated = .established ∧
    openingBar.expected .established .undetermined = .undetermined ∧
    openingBar.expected .established .established = .negated ∧
    openingBar.expected .negated s = .undetermined ∧
    openingBar.expected .undetermined s = .undetermined := by
  cases s <;> decide

/-- 同一已竣工的公众聚集场所，消防验收合格也不能替代营业许可。 -/
theorem acceptance_without_opening (f : FactStatus) :
    useBars.expected .established .established f = (.negated, .negated) ∧
    openingBar.expected .established .negated = .established := by
  cases f <;> decide

/-- 同一单位同一天，核重点单位新增的巡查、记录两项要求是否共同履行。
另给出连同基本职责的合并结果。 -/
@[legal_model] def patrol :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ 17 "2.3"
         "（三）实行每日防火巡查，并建立巡查记录；"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 17 "2"
         "消防安全重点单位除应当履行本法第十六条规定的职责外，还应当履行下列消防安全职责：",
       .relatedProvision, "重点单位仍承担第16条职责。"⟩]
     conclusion := "当日巡查和建立巡查记录缺一不可，二者不能替代基本职责。"
     scopeNote := "第一项仅核第三项履行，第二项加核基本职责。不评定其他特别职责。"
     externalFacts := ["重点单位身份、第16条职责履行、当日防火巡查、建立巡查记录。"] },
   fun key basic checked recorded =>
     if key = .established then
       let daily := checked.and recorded
       (daily, basic.and daily)
     else (.undetermined, .undetermined)⟩

theorem patrol_cumulative (b c r : FactStatus) :
    ((patrol.expected .established b c r).2 = .established ↔
      b = .established ∧ c = .established ∧ r = .established) ∧
    patrol.expected .negated b c r = (.undetermined, .undetermined) ∧
    patrol.expected .undetermined b c r = (.undetermined, .undetermined) := by
  cases b <;> cases c <;> cases r <;> decide

example : patrol.expected .established .established .established .negated =
    (.negated, .negated) := by decide

/-- 第四项的距离、危险性均为定性事实。前三项是否命中由外部逐项核定。 -/
@[legal_model] def enterpriseTeam :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ 39 "1.4"
         "（四）第一项、第二项、第三项规定以外的火灾危险性较大、距离国家综合性消防救援队较远的其他大型企业；"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 39 "1"
         "下列单位应当建立单位专职消防队，承担本单位的火灾扑救工作：",
       .relatedProvision, "符合本项的单位须建立承担本单位扑救工作的专职消防队。"⟩]
     conclusion := "前三项之外的大型企业还须火灾危险性较大且距离较远。"
     scopeNote := "只判断第四项条件，前三项已命中不能据此免除建队义务。"
     externalFacts := ["命中前三项任一项、大型企业、火灾危险性较大、距国家综合性消防救援队较远。"] },
   fun prior large risky far => prior.not.and (large.and (risky.and far))⟩

theorem residual_enterprise (p l r f : FactStatus) :
    enterpriseTeam.expected p l r f = .established ↔
      p = .negated ∧ l = .established ∧ r = .established ∧ f = .established := by
  cases p <;> simp [enterpriseTeam, FactStatus.not, FactStatus.and_eq_established_iff]

/-- 第五项就管理单位所管理的同一古建筑群核对距离与保护级别。 -/
@[legal_model] def heritageTeam : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ 39 "1.5"
         "（五）距离国家综合性消防救援队较远、被列为全国重点文物保护单位的古建筑群的管理单位。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 39 "1"
         "下列单位应当建立单位专职消防队，承担本单位的火灾扑救工作：",
       .relatedProvision, "本项也是单位专职消防队的独立建立条件。"⟩]
     conclusion := "管理古建筑群、该群为全国重点文物保护单位、距离较远须同时满足。"
     scopeNote := "仅判断第五项条件，不要求大型企业或另查第四项的危险性。"
     externalFacts := ["古建筑群管理单位、该群列为全国重点文物保护单位、距国家综合性消防救援队较远。"] },
   fun manages listed far => manages.and (listed.and far)⟩

theorem heritage_conditions (m l f : FactStatus) :
    heritageTeam.expected m l f = .established ↔
      m = .established ∧ l = .established ∧ f = .established := by
  simp [heritageTeam, FactStatus.and_eq_established_iff]

theorem distinct_team_routes (p : FactStatus) :
    enterpriseTeam.expected p .established .negated .established = .negated ∧
    heritageTeam.expected .established .established .established = .established ∧
    heritageTeam.expected .established .established .undetermined = .undetermined := by
  cases p <;> decide

/-- 分别核对使用水源和局部交通管制的决定权。只对现场总指挥作判断。 -/
@[legal_model] def command :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ 45 "2"
         "火灾现场总指挥根据扑救火灾的需要，有权决定下列事项："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 45 "2.1"
         "（一）使用各种水源；",
         .relatedProvision, "取使用各种水源的决定权。"⟩,
       ⟨.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 45 "2.3"
         "（三）划定警戒区，实行局部交通管制；",
         .relatedProvision, "只取局部交通管制，不扩及一般交通管制。"⟩]
     conclusion := "针对每项措施各查扑救需要，水源使用的需要不能替代局部交通管制的需要。"
     scopeNote := "仅核总指挥在本款下的决定权，不判断他人权限、实施程序或必须采取措施。"
     externalFacts := ["系火灾现场总指挥、扑救需要使用水源、扑救需要局部交通管制。"] },
   fun commander water localControl =>
     if commander = .established then (water, localControl) else (.undetermined, .undetermined)⟩

theorem separate_powers (c w t : FactStatus) :
    ((command.expected c w t).1 = .established ↔ c = .established ∧ w = .established) ∧
    ((command.expected c w t).2 = .established ↔ c = .established ∧ t = .established) ∧
    (c ≠ .established → command.expected c w t = (.undetermined, .undetermined)) := by
  cases c <;> cases w <;> cases t <;> decide

example : command.expected .established .established .undetermined =
    (.established, .undetermined) := by decide

-- 逐项锁定主引、辅引的条款路径，防止引文未变但误挂在相邻条款。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun s =>
        (s.provision.article, s.provision.paragraph)
    [design.reading, construction.reading, completion.reading, useBars.reading,
     permit.reading, inspectionTime.reading, openingBar.reading, patrol.reading,
     enterpriseTeam.reading, heritageTeam.reading, command.reading].map positions =
    [[(11,"1"), (10,"1"), (11,"2")], [(12,"1"), (11,"1")],
     [(13,"1"), (13,"2")], [(13,"3")], [(15,"2"), (15,"1"), (15,"3")],
     [(15,"3")], [(15,"4")], [(17,"2.3"), (17,"2")],
     [(39,"1.4"), (39,"1")], [(39,"1.5"), (39,"1")],
     [(45,"2"), (45,"2.1"), (45,"2.3")]] := by decide

/-! ## 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive RegimeClause where
  | art11p1SpecialDesignSubmit
  | art11p1ReviewResponsibility
  | art11p2OtherDrawings
  | art12p1NoConstruct
  | art12p1NoPermit
  | art13p1AcceptanceApply
  | art13p2Filing
  | art13p2SpotCheck
  | art13p3NoUseUnaccepted
  | art13p3StopFailedSample
  | art15p1CommitmentLead
  | art15p1ApplicationDuty
  | art15p2ReviewMaterials
  | art15p2GrantLicense
  | art15p2TimelyVerify
  | art15p3NonCommitInspect
  | art15p3NonCommitPermit
  | art15p4NoOpenWithoutPermit
  | art15p4RulesByEmergency
  | art17p1DesignateKeyUnits
  | art17p1ReportFiling
  | art17p2Intro
  | art17p2Item1
  | art17p2Item2
  | art17p2Item3
  | art17p2Item4
  | art39p1TeamIntro
  | art39p1Item1
  | art39p1Item2
  | art39p1Item3
  | art39p1Item4
  | art39p1Item5
  | art45p1UnifiedCommand
  | art45p2CommanderIntro
  | art45p2Item1
  | art45p2Item2
  | art45p2Item3
  | art45p2Item4
  | art45p2Item5
  | art45p2Item6
  | art45p3LocalGovSupport
  deriving DecidableEq, Repr

@[legal_model] def art11p1S1Model : LegalModel (List RegimeClause) :=
  design.reading.source.literalModel
    "特殊建设工程由建设单位报送消防设计文件审查，住建主管部门依法对审查结果负责。"
    "仅核对第 11 条第 1 款建设单位报审义务记录。"
    [.art11p1SpecialDesignSubmit]
@[legal_model] def art11p1S1Map : LegalModel.EnumerationMapping art11p1S1Model :=
  art11p1S1Model.mapSingleExplicit "国务院住房和城乡建设主管部门规定的特殊建设工程，建设单位应当将消防设计文件报送住房和城乡建设主管部门审查，住房和城乡建设主管部门依法对审查的结果负责"
  [.art11p1SpecialDesignSubmit]
@[norm_projection] def art11p1S1Projection : LegalModel.EnumerationProjection art11p1S1Model :=
  art11p1S1Map.statement .duty "建设单位"
    (decode := art11p1S1Map.decodeExact
      "将消防设计文件报送住房和城乡建设主管部门审查"
      "国务院住房和城乡建设主管部门规定的特殊建设工程，建设单位应当将消防设计文件报送住房和城乡建设主管部门审查，住房和城乡建设主管部门依法对审查的结果负责")
    (prerequisites := ["属于国务院住房和城乡建设主管部门规定的特殊建设工程"])

/-- 第 11 条第 1 款后段原文映射（暂不附 `@[norm_projection]`）：
    「住房和城乡建设主管部门依法对审查的结果负责」在规范性质上属于对审查结果依法承担责任的义务要求，
    与住建部门依法享有的消防设计审查职权分属不同判断（此处不质疑住建部门依法享有的审查职权）。
    上游抽取记录 `CnLawNational/N/Administrative/S034/Part001.lean` (`i_21`) 将该后项记为 `.power`，
    与内核区分义务/责任与授权（`.power`/`.authority`）的语义不符。为避免把结果责任登记为独立授权，
    本段仅保留原文字符映射与实际责任解释，将该记录隔离为待核，待上游抽取修正后再补接类型化投影。 -/
@[legal_model] def art11p1S2Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 11 "1"
    "住房和城乡建设主管部门依法对审查的结果负责。").literalModel
    "住房和城乡建设主管部门依法对审查的结果承担法定责任（属结果责任义务，不将其作为独立授权处理）。"
    "仅保留第 11 条第 1 款后段原文字符映射与责任解释；因上游抽取记录 i_21 将结果责任记为 .power，暂不声明类型化投影，待上游修正后补接。"
    [.art11p1ReviewResponsibility]
@[legal_model] def art11p1S2Map : LegalModel.EnumerationMapping art11p1S2Model :=
  art11p1S2Model.mapSingleExplicit "住房和城乡建设主管部门依法对审查的结果负责" [.art11p1ReviewResponsibility]

@[legal_model] def art11p2Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 11 "2"
    "前款规定以外的其他建设工程，建设单位申请领取施工许可证或者申请批准开工报告时应当提供满足施工需要的消防设计图纸及技术资料。").literalModel
    "其他建设工程申请施工许可或批准开工报告时应当提供满足施工需要的消防设计图纸及技术资料。"
    "仅核对第 11 条第 2 款。"
    [.art11p2OtherDrawings]
@[legal_model] def art11p2Map : LegalModel.EnumerationMapping art11p2Model :=
  art11p2Model.mapSingleExplicit "前款规定以外的其他建设工程，建设单位申请领取施工许可证或者申请批准开工报告时应当提供满足施工需要的消防设计图纸及技术资料"
  [.art11p2OtherDrawings]
@[norm_projection] def art11p2Projection : LegalModel.EnumerationProjection art11p2Model :=
  art11p2Map.statement .duty "建设单位"
    (decode := art11p2Map.decodeExact
      "申请领取施工许可证或者申请批准开工报告时应当提供满足施工需要的消防设计图纸及技术资料"
      "前款规定以外的其他建设工程，建设单位申请领取施工许可证或者申请批准开工报告时应当提供满足施工需要的消防设计图纸及技术资料")
    (prerequisites := ["前款规定以外的其他建设工程"])
    (proceduralTiming := some "申请领取施工许可证或者申请批准开工报告时")

@[legal_model] def art12p1S1Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 12 "1"
    "特殊建设工程未经消防设计审查或者审查不合格的，建设单位、施工单位不得施工；").literalModel
    "特殊建设工程未经消防设计审查或者审查不合格的，建设单位、施工单位不得施工。"
    "仅核对第 12 条第 1 款前段。"
    [.art12p1NoConstruct]
@[legal_model] def art12p1S1Map : LegalModel.EnumerationMapping art12p1S1Model :=
  art12p1S1Model.mapSingleExplicit "特殊建设工程未经消防设计审查或者审查不合格的，建设单位、施工单位不得施工" [.art12p1NoConstruct]
@[norm_projection] def art12p1S1Projection : LegalModel.EnumerationProjection art12p1S1Model :=
  art12p1S1Map.statement .prohibition "建设单位、施工单位"
    (decode := art12p1S1Map.decodeExact
      "特殊建设工程未经消防设计审查或者审查不合格的，不得施工"
      "特殊建设工程未经消防设计审查或者审查不合格的，建设单位、施工单位不得施工")
    (prerequisites := ["特殊建设工程未经消防设计审查或者审查不合格"])

@[legal_model] def art12p1S2Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 12 "1"
    "其他建设工程，建设单位未提供满足施工需要的消防设计图纸及技术资料的，有关部门不得发放施工许可证或者批准开工报告。").literalModel
    "其他建设工程未提供满足施工需要的消防设计图纸及技术资料的，有关部门不得发放施工许可证或者批准开工报告。"
    "仅核对第 12 条第 1 款后段。"
    [.art12p1NoPermit]
@[legal_model] def art12p1S2Map : LegalModel.EnumerationMapping art12p1S2Model :=
  art12p1S2Model.mapSingleExplicit "其他建设工程，建设单位未提供满足施工需要的消防设计图纸及技术资料的，有关部门不得发放施工许可证或者批准开工报告" [.art12p1NoPermit]
@[norm_projection] def art12p1S2Projection : LegalModel.EnumerationProjection art12p1S2Model :=
  art12p1S2Map.statement .prohibition "有关部门"
    (decode := art12p1S2Map.decodeExact
      "其他建设工程，建设单位未提供满足施工需要的消防设计图纸及技术资料的，不得发放施工许可证或者批准开工报告"
      "其他建设工程，建设单位未提供满足施工需要的消防设计图纸及技术资料的，有关部门不得发放施工许可证或者批准开工报告")
    (prerequisites := ["其他建设工程", "建设单位未提供满足施工需要的消防设计图纸及技术资料"])

@[legal_model] def art13p1Model : LegalModel (List RegimeClause) :=
  completion.reading.source.literalModel
    "依法应申请消防验收的建设工程竣工，建设单位应当向住房和城乡建设主管部门申请消防验收。"
    "仅核对第 13 条第 1 款。"
    [.art13p1AcceptanceApply]
@[legal_model] def art13p1Map : LegalModel.EnumerationMapping art13p1Model :=
  art13p1Model.mapSingleExplicit "国务院住房和城乡建设主管部门规定应当申请消防验收的建设工程竣工，建设单位应当向住房和城乡建设主管部门申请消防验收" [.art13p1AcceptanceApply]
@[norm_projection] def art13p1Projection : LegalModel.EnumerationProjection art13p1Model :=
  art13p1Map.statement .duty "建设单位"
    (decode := art13p1Map.decodeExact
      "向住房和城乡建设主管部门申请消防验收"
      "国务院住房和城乡建设主管部门规定应当申请消防验收的建设工程竣工，建设单位应当向住房和城乡建设主管部门申请消防验收")
    (prerequisites := ["国务院住房和城乡建设主管部门规定应当申请消防验收的建设工程竣工"])
    (proceduralTiming := some "竣工时")

@[legal_model] def art13p2S1Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 13 "2"
    "前款规定以外的其他建设工程，建设单位在验收后应当报住房和城乡建设主管部门备案").literalModel
    "其他建设工程建设单位在验收后应当报住房和城乡建设主管部门备案。"
    "仅核对第 13 条第 2 款前段。"
    [.art13p2Filing]
@[legal_model] def art13p2S1Map : LegalModel.EnumerationMapping art13p2S1Model :=
  art13p2S1Model.mapSingleExplicit "前款规定以外的其他建设工程，建设单位在验收后应当报住房和城乡建设主管部门备案" [.art13p2Filing]
@[norm_projection] def art13p2S1Projection : LegalModel.EnumerationProjection art13p2S1Model :=
  art13p2S1Map.statement .duty "建设单位"
    (decode := art13p2S1Map.decodeExact
      "报住房和城乡建设主管部门备案"
      "前款规定以外的其他建设工程，建设单位在验收后应当报住房和城乡建设主管部门备案")
    (prerequisites := ["前款规定以外的其他建设工程验收后"])
    (proceduralTiming := some "验收后")

@[legal_model] def art13p2S2Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 13 "2"
    "住房和城乡建设主管部门应当进行抽查。").literalModel
    "住房和城乡建设主管部门应当进行抽查。"
    "仅核对第 13 条第 2 款后段。"
    [.art13p2SpotCheck]
@[legal_model] def art13p2S2Map : LegalModel.EnumerationMapping art13p2S2Model :=
  art13p2S2Model.mapSingleExplicit "住房和城乡建设主管部门应当进行抽查" [.art13p2SpotCheck]
@[norm_projection] def art13p2S2Projection : LegalModel.EnumerationProjection art13p2S2Model :=
  art13p2S2Map.statement .duty "住房和城乡建设主管部门"
    (decode := art13p2S2Map.decodeExact
      "进行抽查"
      "住房和城乡建设主管部门应当进行抽查")

@[legal_model] def art13p3S1Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 13 "3"
    "依法应当进行消防验收的建设工程，未经消防验收或者消防验收不合格的，禁止投入使用").literalModel
    "依法应当进行消防验收的建设工程未经消防验收或不合格的，禁止投入使用。"
    "仅核对第 13 条第 3 款前段。"
    [.art13p3NoUseUnaccepted]
@[legal_model] def art13p3S1Map : LegalModel.EnumerationMapping art13p3S1Model :=
  art13p3S1Model.mapSingleExplicit "依法应当进行消防验收的建设工程，未经消防验收或者消防验收不合格的，禁止投入使用" [.art13p3NoUseUnaccepted]
@[norm_projection] def art13p3S1Projection : LegalModel.EnumerationProjection art13p3S1Model :=
  art13p3S1Map.statement .prohibition "依法应当进行消防验收的建设工程"
    (decode := art13p3S1Map.decodeExact
      "禁止投入使用"
      "依法应当进行消防验收的建设工程，未经消防验收或者消防验收不合格的，禁止投入使用")
    (prerequisites := ["未经消防验收或者消防验收不合格"])

@[legal_model] def art13p3S2Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 13 "3"
    "其他建设工程经依法抽查不合格的，应当停止使用。").literalModel
    "其他建设工程经依法抽查不合格的，应当停止使用。"
    "仅核对第 13 条第 3 款后段。"
    [.art13p3StopFailedSample]
@[legal_model] def art13p3S2Map : LegalModel.EnumerationMapping art13p3S2Model :=
  art13p3S2Model.mapSingleExplicit "其他建设工程经依法抽查不合格的，应当停止使用" [.art13p3StopFailedSample]
@[norm_projection] def art13p3S2Projection : LegalModel.EnumerationProjection art13p3S2Model :=
  art13p3S2Map.statement .duty "其他建设工程"
    (decode := art13p3S2Map.decodeExact
      "停止使用"
      "其他建设工程经依法抽查不合格的，应当停止使用")
    (prerequisites := ["经依法抽查不合格"])

@[legal_model] def art15p1LeadModel : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 15 "1"
    "公众聚集场所投入使用、营业前消防安全检查实行告知承诺管理。").literalModel
    "第 15 条第 1 款首句（告知承诺管理原则）。"
    "补齐上游抽取记录截断的首句原文。"
    [.art15p1CommitmentLead]
@[legal_model] def art15p1LeadMap : LegalModel.EnumerationMapping art15p1LeadModel :=
  art15p1LeadModel.mapSingleExplicit "公众聚集场所投入使用、营业前消防安全检查实行告知承诺管理" [.art15p1CommitmentLead]

@[legal_model] def art15p1S2Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 15 "1"
    "公众聚集场所在投入使用、营业前，建设单位或者使用单位应当向场所所在地的县级以上地方人民政府消防救援机构申请消防安全检查，作出场所符合消防技术标准和管理规定的承诺，提交规定的材料，并对其承诺和材料的真实性负责。").literalModel
    "公众聚集场所投入使用营业前，建设单位或使用单位应申请消防安全检查、作出承诺、提交材料并对真实性负责。"
    "仅核对第 15 条第 1 款第 2 句。"
    [.art15p1ApplicationDuty]
@[legal_model] def art15p1S2Map : LegalModel.EnumerationMapping art15p1S2Model :=
  art15p1S2Model.mapSingleExplicit "公众聚集场所在投入使用、营业前，建设单位或者使用单位应当向场所所在地的县级以上地方人民政府消防救援机构申请消防安全检查，作出场所符合消防技术标准和管理规定的承诺，提交规定的材料，并对其承诺和材料的真实性负责"
  [.art15p1ApplicationDuty]
@[norm_projection] def art15p1S2Projection : LegalModel.EnumerationProjection art15p1S2Model :=
  art15p1S2Map.statement .duty "建设单位或者使用单位"
    (decode := art15p1S2Map.decodeExact
      "向场所所在地的县级以上地方人民政府消防救援机构申请消防安全检查，作出场所符合消防技术标准和管理规定的承诺，提交规定的材料，并对其承诺和材料的真实性负责"
      "公众聚集场所在投入使用、营业前，建设单位或者使用单位应当向场所所在地的县级以上地方人民政府消防救援机构申请消防安全检查，作出场所符合消防技术标准和管理规定的承诺，提交规定的材料，并对其承诺和材料的真实性负责")
    (prerequisites := ["公众聚集场所在投入使用、营业前"])
    (proceduralTiming := some "投入使用、营业前")

@[legal_model] def art15p2S1Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 15 "2"
    "消防救援机构对申请人提交的材料进行审查").literalModel
    "消防救援机构对申请人提交的材料进行审查。"
    "仅核对第 15 条第 2 款第 1 分句。"
    [.art15p2ReviewMaterials]
@[legal_model] def art15p2S1Map : LegalModel.EnumerationMapping art15p2S1Model :=
  art15p2S1Model.mapSingleExplicit "消防救援机构对申请人提交的材料进行审查" [.art15p2ReviewMaterials]
@[norm_projection] def art15p2S1Projection : LegalModel.EnumerationProjection art15p2S1Model :=
  art15p2S1Map.statement .duty "消防救援机构"
    (decode := art15p2S1Map.decodeExact
      "对申请人提交的材料进行审查"
      "消防救援机构对申请人提交的材料进行审查")

@[legal_model] def art15p2S2Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 15 "2"
    "申请材料齐全、符合法定形式的，应当予以许可。").literalModel
    "申请材料齐全、符合法定形式的，应当予以许可。"
    "仅核对第 15 条第 2 款第 2 分句。"
    [.art15p2GrantLicense]
@[legal_model] def art15p2S2Map : LegalModel.EnumerationMapping art15p2S2Model :=
  art15p2S2Model.mapSingleExplicit "申请材料齐全、符合法定形式的，应当予以许可" [.art15p2GrantLicense]
@[norm_projection] def art15p2S2Projection : LegalModel.EnumerationProjection art15p2S2Model :=
  art15p2S2Map.statement .duty "消防救援机构"
    (decode := art15p2S2Map.decodeExact
      "予以许可"
      "申请材料齐全、符合法定形式的，应当予以许可")
    (prerequisites := ["申请材料齐全、符合法定形式"])

@[legal_model] def art15p2S3Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 15 "2"
    "消防救援机构应当根据消防技术标准和管理规定，及时对作出承诺的公众聚集场所进行核查。").literalModel
    "消防救援机构应当及时对作出承诺的公众聚集场所进行核查。"
    "仅核对第 15 条第 2 款第 3 句。"
    [.art15p2TimelyVerify]
@[legal_model] def art15p2S3Map : LegalModel.EnumerationMapping art15p2S3Model :=
  art15p2S3Model.mapSingleExplicit "消防救援机构应当根据消防技术标准和管理规定，及时对作出承诺的公众聚集场所进行核查" [.art15p2TimelyVerify]
@[norm_projection] def art15p2S3Projection : LegalModel.EnumerationProjection art15p2S3Model :=
  art15p2S3Map.statement .duty "消防救援机构"
    (decode := art15p2S3Map.decodeExact
      "根据消防技术标准和管理规定，及时对作出承诺的公众聚集场所进行核查"
      "消防救援机构应当根据消防技术标准和管理规定，及时对作出承诺的公众聚集场所进行核查")
    (proceduralTiming := some "及时")

@[legal_model] def art15p3S1Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 15 "3"
    "申请人选择不采用告知承诺方式办理的，消防救援机构应当自受理申请之日起十个工作日内，根据消防技术标准和管理规定，对该场所进行检查。").literalModel
    "申请人选择不采用告知承诺方式办理的，消防救援机构应当在十个工作日内进行检查。"
    "仅核对第 15 条第 3 款第 1 句。"
    [.art15p3NonCommitInspect]
@[legal_model] def art15p3S1Map : LegalModel.EnumerationMapping art15p3S1Model :=
  art15p3S1Model.mapSingleExplicit "申请人选择不采用告知承诺方式办理的，消防救援机构应当自受理申请之日起十个工作日内，根据消防技术标准和管理规定，对该场所进行检查"
  [.art15p3NonCommitInspect]
@[norm_projection] def art15p3S1Projection : LegalModel.EnumerationProjection art15p3S1Model :=
  art15p3S1Map.statement .duty "消防救援机构"
    (decode := art15p3S1Map.decodeExact
      "根据消防技术标准和管理规定，对该场所进行检查"
      "申请人选择不采用告知承诺方式办理的，消防救援机构应当自受理申请之日起十个工作日内，根据消防技术标准和管理规定，对该场所进行检查")
    (prerequisites := ["申请人选择不采用告知承诺方式办理"])
    (proceduralTiming := some "自受理申请之日起十个工作日内")
    (quantityConstraint := some "十个工作日")

@[legal_model] def art15p3S2Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 15 "3"
    "经检查符合消防安全要求的，应当予以许可。").literalModel
    "经检查符合消防安全要求的，应当予以许可。"
    "仅核对第 15 条第 3 款第 2 句。"
    [.art15p3NonCommitPermit]
@[legal_model] def art15p3S2Map : LegalModel.EnumerationMapping art15p3S2Model :=
  art15p3S2Model.mapSingleExplicit "经检查符合消防安全要求的，应当予以许可" [.art15p3NonCommitPermit]
@[norm_projection] def art15p3S2Projection : LegalModel.EnumerationProjection art15p3S2Model :=
  art15p3S2Map.statement .duty "消防救援机构"
    (decode := art15p3S2Map.decodeExact
      "予以许可"
      "经检查符合消防安全要求的，应当予以许可")
    (prerequisites := ["经检查符合消防安全要求"])

@[legal_model] def art15p4S1Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 15 "4"
    "公众聚集场所未经消防救援机构许可的，不得投入使用、营业。").literalModel
    "公众聚集场所未经消防救援机构许可的，不得投入使用、营业。"
    "仅核对第 15 条第 4 款第 1 句。"
    [.art15p4NoOpenWithoutPermit]
@[legal_model] def art15p4S1Map : LegalModel.EnumerationMapping art15p4S1Model :=
  art15p4S1Model.mapSingleExplicit "公众聚集场所未经消防救援机构许可的，不得投入使用、营业" [.art15p4NoOpenWithoutPermit]
@[norm_projection] def art15p4S1Projection : LegalModel.EnumerationProjection art15p4S1Model :=
  art15p4S1Map.statement .prohibition "公众聚集场所"
    (decode := art15p4S1Map.decodeExact
      "不得投入使用、营业"
      "公众聚集场所未经消防救援机构许可的，不得投入使用、营业")
    (prerequisites := ["未经消防救援机构许可"])

@[legal_model] def art15p4S2Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 15 "4"
    "消防安全检查的具体办法，由国务院应急管理部门制定。").literalModel
    "消防安全检查的具体办法，由国务院应急管理部门制定。"
    "仅核对第 15 条第 4 款第 2 句。"
    [.art15p4RulesByEmergency]
@[legal_model] def art15p4S2Map : LegalModel.EnumerationMapping art15p4S2Model :=
  art15p4S2Model.mapSingleExplicit "消防安全检查的具体办法，由国务院应急管理部门制定" [.art15p4RulesByEmergency]
@[norm_projection] def art15p4S2Projection : LegalModel.EnumerationProjection art15p4S2Model :=
  art15p4S2Map.statement .authority "国务院应急管理部门"
    (decode := art15p4S2Map.decodeExact
      "制定消防安全检查的具体办法"
      "消防安全检查的具体办法，由国务院应急管理部门制定")

@[legal_model] def art17p1S1Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 17 "1"
    "县级以上地方人民政府消防救援机构应当将发生火灾可能性较大以及发生火灾可能造成重大的人身伤亡或者财产损失的单位，确定为本行政区域内的消防安全重点单位").literalModel
    "县级以上地方人民政府消防救援机构应当确定本行政区域内的消防安全重点单位。"
    "仅核对第 17 条第 1 款前段。"
    [.art17p1DesignateKeyUnits]
@[legal_model] def art17p1S1Map : LegalModel.EnumerationMapping art17p1S1Model :=
  art17p1S1Model.mapSingleExplicit "县级以上地方人民政府消防救援机构应当将发生火灾可能性较大以及发生火灾可能造成重大的人身伤亡或者财产损失的单位，确定为本行政区域内的消防安全重点单位"
  [.art17p1DesignateKeyUnits]
@[norm_projection] def art17p1S1Projection : LegalModel.EnumerationProjection art17p1S1Model :=
  art17p1S1Map.statement .duty "县级以上地方人民政府消防救援机构"
    (decode := art17p1S1Map.decodeExact
      "将发生火灾可能性较大以及发生火灾可能造成重大的人身伤亡或者财产损失的单位，确定为本行政区域内的消防安全重点单位"
      "县级以上地方人民政府消防救援机构应当将发生火灾可能性较大以及发生火灾可能造成重大的人身伤亡或者财产损失的单位，确定为本行政区域内的消防安全重点单位")

@[legal_model] def art17p1S2Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 17 "1"
    "并由应急管理部门报本级人民政府备案。").literalModel
    "应急管理部门将消防安全重点单位报本级人民政府备案。"
    "仅核对第 17 条第 1 款后段。"
    [.art17p1ReportFiling]
@[legal_model] def art17p1S2Map : LegalModel.EnumerationMapping art17p1S2Model :=
  art17p1S2Model.mapSingleExplicit "并由应急管理部门报本级人民政府备案" [.art17p1ReportFiling]
@[norm_projection] def art17p1S2Projection : LegalModel.EnumerationProjection art17p1S2Model :=
  art17p1S2Map.statement .procedure "应急管理部门"
    (decode := art17p1S2Map.decodeExact
      "报本级人民政府备案"
      "并由应急管理部门报本级人民政府备案")
    (prerequisites := ["确定消防安全重点单位后"])

@[legal_model] def art17p2IntroModel : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 17 "2"
    "消防安全重点单位除应当履行本法第十六条规定的职责外，还应当履行下列消防安全职责：").literalModel
    "第 17 条第 2 款消防安全重点单位特别职责统领句。"
    "补齐上游抽取记录截断的统领句原文。"
    [.art17p2Intro]
@[legal_model] def art17p2IntroMap : LegalModel.EnumerationMapping art17p2IntroModel :=
  art17p2IntroModel.mapSingleExplicit "消防安全重点单位除应当履行本法第十六条规定的职责外，还应当履行下列消防安全职责：" [.art17p2Intro]

@[legal_model] def art17p2I1Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 17 "2.1"
    "（一）确定消防安全管理人，组织实施本单位的消防安全管理工作；").literalModel
    "第 17 条第 2 款第 1 项（确定消防安全管理人）。"
    "仅核对第 17 条第 2 款第 1 项。"
    [.art17p2Item1]
@[legal_model] def art17p2I1Map : LegalModel.EnumerationMapping art17p2I1Model :=
  art17p2I1Model.mapSingleExplicit "（一）确定消防安全管理人，组织实施本单位的消防安全管理工作；" [.art17p2Item1]
@[norm_projection] def art17p2I1Projection : LegalModel.EnumerationProjection art17p2I1Model :=
  art17p2I1Map.statement .duty "消防安全重点单位"
    (decode := art17p2I1Map.decodeExact
      "确定消防安全管理人，组织实施本单位的消防安全管理工作"
      "（一）确定消防安全管理人，组织实施本单位的消防安全管理工作；")

@[legal_model] def art17p2I2Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 17 "2.2"
    "（二）建立消防档案，确定消防安全重点部位，设置防火标志，实行严格管理；").literalModel
    "第 17 条第 2 款第 2 项（建立消防档案与重点部位管理）。"
    "仅核对第 17 条第 2 款第 2 项。"
    [.art17p2Item2]
@[legal_model] def art17p2I2Map : LegalModel.EnumerationMapping art17p2I2Model :=
  art17p2I2Model.mapSingleExplicit "（二）建立消防档案，确定消防安全重点部位，设置防火标志，实行严格管理；" [.art17p2Item2]
@[norm_projection] def art17p2I2Projection : LegalModel.EnumerationProjection art17p2I2Model :=
  art17p2I2Map.statement .duty "消防安全重点单位"
    (decode := art17p2I2Map.decodeExact
      "建立消防档案，确定消防安全重点部位，设置防火标志，实行严格管理"
      "（二）建立消防档案，确定消防安全重点部位，设置防火标志，实行严格管理；")

@[legal_model] def art17p2I3Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 17 "2.3"
    "（三）实行每日防火巡查，并建立巡查记录；").literalModel
    "第 17 条第 2 款第 3 项（每日防火巡查并建记录）。"
    "仅核对第 17 条第 2 款第 3 项。"
    [.art17p2Item3]
@[legal_model] def art17p2I3Map : LegalModel.EnumerationMapping art17p2I3Model :=
  art17p2I3Model.mapSingleExplicit "（三）实行每日防火巡查，并建立巡查记录；" [.art17p2Item3]
@[norm_projection] def art17p2I3Projection : LegalModel.EnumerationProjection art17p2I3Model :=
  art17p2I3Map.statement .duty "消防安全重点单位"
    (decode := art17p2I3Map.decodeExact
      "实行每日防火巡查，并建立巡查记录"
      "（三）实行每日防火巡查，并建立巡查记录；")
    (proceduralTiming := some "每日")

@[legal_model] def art17p2I4Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 17 "2.4"
    "（四）对职工进行岗前消防安全培训，定期组织消防安全培训和消防演练。").literalModel
    "第 17 条第 2 款第 4 项（消防安全培训与演练）。"
    "仅核对第 17 条第 2 款第 4 项。"
    [.art17p2Item4]
@[legal_model] def art17p2I4Map : LegalModel.EnumerationMapping art17p2I4Model :=
  art17p2I4Model.mapSingleExplicit "（四）对职工进行岗前消防安全培训，定期组织消防安全培训和消防演练。" [.art17p2Item4]
@[norm_projection] def art17p2I4Projection : LegalModel.EnumerationProjection art17p2I4Model :=
  art17p2I4Map.statement .duty "消防安全重点单位"
    (decode := art17p2I4Map.decodeExact
      "对职工进行岗前消防安全培训，定期组织消防安全培训和消防演练"
      "（四）对职工进行岗前消防安全培训，定期组织消防安全培训和消防演练。")
    (proceduralTiming := some "定期")

@[legal_model] def art39p1IntroModel : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 39 "1"
    "下列单位应当建立单位专职消防队，承担本单位的火灾扑救工作：").literalModel
    "法定五类单位应当建立单位专职消防队，承担本单位的火灾扑救工作。"
    "仅核对第 39 条第 1 款统领句。"
    [.art39p1TeamIntro]
@[legal_model] def art39p1IntroMap : LegalModel.EnumerationMapping art39p1IntroModel :=
  art39p1IntroModel.mapSingleExplicit "下列单位应当建立单位专职消防队，承担本单位的火灾扑救工作：" [.art39p1TeamIntro]
@[norm_projection] def art39p1IntroProjection : LegalModel.EnumerationProjection art39p1IntroModel :=
  art39p1IntroMap.statement .duty
    "大型核设施单位、大型发电厂、民用机场、主要港口；生产、储存易燃易爆危险品的大型企业；储备可燃的重要物资的大型仓库、基地；其他大型企业；古建筑群的管理单位"
    (decode := art39p1IntroMap.decodeExact
      "建立单位专职消防队，承担本单位的火灾扑救工作"
      "下列单位应当建立单位专职消防队，承担本单位的火灾扑救工作：")
    (prerequisites := ["属于下列单位之一：大型核设施单位、大型发电厂、民用机场、主要港口；生产、储存易燃易爆危险品的大型企业；储备可燃的重要物资的大型仓库、基地；火灾危险性较大、距离国家综合性消防救援队较远的其他大型企业；距离国家综合性消防救援队较远、被列为全国重点文物保护单位的古建筑群的管理单位"])

@[legal_model] def art39p1ItemsModel : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 39 "1"
    "（一）大型核设施单位、大型发电厂、民用机场、主要港口；\n（二）生产、储存易燃易爆危险品的大型企业；\n（三）储备可燃的重要物资的大型仓库、基地；\n（四）第一项、第二项、第三项规定以外的火灾危险性较大、距离国家综合性消防救援队较远的其他大型企业；\n（五）距离国家综合性消防救援队较远、被列为全国重点文物保护单位的古建筑群的管理单位。").literalModel
    "第 39 条第 1 款列举的五类应建专职消防队单位。"
    "覆盖第 39 条第 1 款全部五项子目原文。"
    [.art39p1Item1, .art39p1Item2, .art39p1Item3, .art39p1Item4, .art39p1Item5]
@[legal_model] def art39p1ItemsMap : LegalModel.EnumerationMapping art39p1ItemsModel :=
  art39p1ItemsModel.mapAtoms [
    ("（一）大型核设施单位、大型发电厂、民用机场、主要港口；", .art39p1Item1),
    ("（二）生产、储存易燃易爆危险品的大型企业；", .art39p1Item2),
    ("（三）储备可燃的重要物资的大型仓库、基地；", .art39p1Item3),
    ("（四）第一项、第二项、第三项规定以外的火灾危险性较大、距离国家综合性消防救援队较远的其他大型企业；", .art39p1Item4),
    ("（五）距离国家综合性消防救援队较远、被列为全国重点文物保护单位的古建筑群的管理单位。", .art39p1Item5)]

@[legal_model] def art45p1Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 45 "1"
    "消防救援机构统一组织和指挥火灾现场扑救，应当优先保障遇险人员的生命安全。").literalModel
    "消防救援机构统一组织和指挥火灾现场扑救，应当优先保障遇险人员的生命安全。"
    "覆盖第 45 条第 1 款全文原文（上游抽取层对该句同引文拆为两条重复引文记录，无法通过单句唯一筛选投影）。"
    [.art45p1UnifiedCommand]
@[legal_model] def art45p1Map : LegalModel.EnumerationMapping art45p1Model :=
  art45p1Model.mapSingleExplicit "消防救援机构统一组织和指挥火灾现场扑救，应当优先保障遇险人员的生命安全" [.art45p1UnifiedCommand]

@[legal_model] def art45p2IntroModel : LegalModel (List RegimeClause) :=
  command.reading.source.literalModel
    "火灾现场总指挥根据扑救火灾的需要，有权决定法定六项事项。"
    "仅核对第 45 条第 2 款统领句。"
    [.art45p2CommanderIntro]
@[legal_model] def art45p2IntroMap : LegalModel.EnumerationMapping art45p2IntroModel :=
  art45p2IntroModel.mapSingleExplicit "火灾现场总指挥根据扑救火灾的需要，有权决定下列事项：" [.art45p2CommanderIntro]
@[norm_projection] def art45p2IntroProjection : LegalModel.EnumerationProjection art45p2IntroModel :=
  art45p2IntroMap.statement .authority "火灾现场总指挥"
    (decode := art45p2IntroMap.decodeExact
      "根据扑救火灾的需要，有权决定下列事项：（一）使用各种水源；（二）截断电力、可燃气体和可燃液体的输送，限制用火用电；（三）划定警戒区，实行局部交通管制；（四）利用临近建筑物和有关设施；（五）为了抢救人员和重要物资，防止火势蔓延，拆除或者破损毗邻火灾现场的建筑物、构筑物或者设施等；（六）调动供水、供电、供气、通信、医疗救护、交通运输、环境保护等有关单位协助灭火救援"
      "火灾现场总指挥根据扑救火灾的需要，有权决定下列事项：")
    (prerequisites := ["根据扑救火灾的需要"])

@[legal_model] def art45p2ItemsModel : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 45 "2"
    "（一）使用各种水源；\n（二）截断电力、可燃气体和可燃液体的输送，限制用火用电；\n（三）划定警戒区，实行局部交通管制；\n（四）利用临近建筑物和有关设施；\n（五）为了抢救人员和重要物资，防止火势蔓延，拆除或者破损毗邻火灾现场的建筑物、构筑物或者设施等；\n（六）调动供水、供电、供气、通信、医疗救护、交通运输、环境保护等有关单位协助灭火救援。").literalModel
    "第 45 条第 2 款列举的六项火灾现场总指挥决定事项。"
    "覆盖第 45 条第 2 款全部六项子目原文。"
    [.art45p2Item1, .art45p2Item2, .art45p2Item3, .art45p2Item4, .art45p2Item5, .art45p2Item6]
@[legal_model] def art45p2ItemsMap : LegalModel.EnumerationMapping art45p2ItemsModel :=
  art45p2ItemsModel.mapAtoms [
    ("（一）使用各种水源；", .art45p2Item1),
    ("（二）截断电力、可燃气体和可燃液体的输送，限制用火用电；", .art45p2Item2),
    ("（三）划定警戒区，实行局部交通管制；", .art45p2Item3),
    ("（四）利用临近建筑物和有关设施；", .art45p2Item4),
    ("（五）为了抢救人员和重要物资，防止火势蔓延，拆除或者破损毗邻火灾现场的建筑物、构筑物或者设施等；", .art45p2Item5),
    ("（六）调动供水、供电、供气、通信、医疗救护、交通运输、环境保护等有关单位协助灭火救援。", .art45p2Item6)]

@[legal_model] def art45p3Model : LegalModel (List RegimeClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 45 "3"
    "根据扑救火灾的紧急需要，有关地方人民政府应当组织人员、调集所需物资支援灭火。").literalModel
    "根据扑救火灾的紧急需要，有关地方人民政府应当组织人员、调集所需物资支援灭火。"
    "仅核对第 45 条第 3 款。"
    [.art45p3LocalGovSupport]
@[legal_model] def art45p3Map : LegalModel.EnumerationMapping art45p3Model :=
  art45p3Model.mapSingleExplicit "根据扑救火灾的紧急需要，有关地方人民政府应当组织人员、调集所需物资支援灭火" [.art45p3LocalGovSupport]
@[norm_projection] def art45p3Projection : LegalModel.EnumerationProjection art45p3Model :=
  art45p3Map.statement .duty "有关地方人民政府"
    (decode := art45p3Map.decodeExact
      "组织人员、调集所需物资支援灭火"
      "根据扑救火灾的紧急需要，有关地方人民政府应当组织人员、调集所需物资支援灭火")
    (prerequisites := ["根据扑救火灾的紧急需要"])

end CnLaw.Semantics.FireProtection.Regime
