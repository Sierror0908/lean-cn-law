import CnLaw.Kernel.LegalModel.Attributes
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

end CnLaw.Semantics.FireProtection.Regime
