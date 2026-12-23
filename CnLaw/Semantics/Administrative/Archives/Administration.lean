import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国档案法》归档、移交与处置权限
2020年修订，2021-01-01施行。第14、15、21、22、23、25、37、43条。
https://www.saac.gov.cn/daj/falv/202006/79ca4f151fde470c996bec0d50601505.shtml
实施条例用2026-10-29修订本，moj-1851 为司法部法规库追踪键。
https://xzfg.moj.gov.cn/front/law/detail?LawID=1851

每次查同一材料或档案、同一事项。先核单位内部归档，再核进馆时间和保管，
最后区分原件、复制件、出境和检查。三值否定只针对所问条件，不推导一般许可。
-/

namespace CnLaw.Semantics.Archives.Administration
open CnLaw CnLaw.Organization

@[legal_auxiliary "分解三值析取的确证条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 分别查应归档和禁归档两项依据。冲突时保留两项原始事实，履行判断待核。 -/
@[legal_model] def filing : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2020-06-20", 14, "1"⟩,
       "应当归档的材料，按照国家有关规定定期向本单位档案机构或者档案工作人员移交，集中管理，任何个人不得拒绝归档或者据为己有。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_011", "2020-06-20", 14, "2"⟩,
       "国家规定不得归档的材料，禁止擅自归档。"⟩, .relatedProvision, "排查与禁归档规定相抵触的输入。"⟩]
     conclusion := "应归档材料须按规定定期交本单位档案机构或档案工作人员，并集中管理。"
     scopeNote := "仅在归档义务明确且无相反规定时查履行，不评价个人拒绝、侵占或擅自归档。"
     externalFacts := ["两项范围依据、向两个法定去向按期移交的事实及集中管理情况。"] },
   fun required barred office staff central =>
     if required = .established ∧ barred = .negated then (office.or staff).and central
     else .undetermined⟩

theorem filing_iff (r b o s c : FactStatus) :
    filing.expected r b o s c = .established ↔
      (r = .established ∧ b = .negated) ∧
      (o = .established ∨ s = .established) ∧ c = .established := by
  by_cases h : r = .established ∧ b = .negated <;>
    simp [filing, h, FactStatus.and_eq_established_iff, either]

example (o s c : FactStatus) :
    filing.expected .established .established o s c = .undetermined := rfl

/-- 按国家档案馆接收范围分类，市级只含设区的市。 -/
@[legal_model, legal_non_action] inductive Destination where
  | central | province | districtCity | county
  deriving DecidableEq, Repr

@[legal_model] def destinations : LegalModel (List Destination) :=
  ⟨{ source := ⟨⟨.pending "moj-1851" "中华人民共和国档案法实施条例", "2026-10-29", 20, "2"⟩,
       "属于中央级和省级、设区的市级国家档案馆接收范围的档案，移交单位应当自档案形成之日起满二十年即向有关的国家档案馆移交。属于县级国家档案馆接收范围的档案，移交单位应当自档案形成之日起满十年即向有关的县级国家档案馆移交。"⟩
     methods := [.literal]
     conclusion := "以接收范围分流，同一移交任务核定一个接收层级。"
     scopeNote := "未核定唯一去向时不选默认层级。" },
   [.central, .province, .districtCity, .county]⟩

@[legal_model] def destinationTerms : LegalModel.EnumerationMapping destinations where
  entries := [("中央级", [.central]), ("省级", [.province]),
    ("设区的市级", [.districtCity]), ("县级", [.county])]

/-- 已满公历周年从档案形成日起算，缺少可靠日期或接收范围时相应输入为 none。 -/
@[legal_model] def ordinary : LegalModel (Option Destination → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2020-06-20", 15, "1"⟩,
       "机关、团体、企业事业单位和其他组织应当按照国家有关规定，定期向档案馆移交档案，档案馆不得拒绝接收。"⟩
     methods := [.systematic]
     supporting := [⟨destinations.reading.source, .companionNorm, "实施条例细化向国家档案馆移交的普通期限。"⟩]
     conclusion := "县级满十年，其他列明层级满二十年即达到普通移交时点。"
     scopeNote := "只查所列移交单位的普通基准，不判断是否已移交、实际延期或是否逾期。"
     externalFacts := ["法定接收范围与形成后已满周年数，不按固定天数折年。"] },
   fun dest years => match dest, years with
    | some d, some n => if (if d = .county then 10 else 20) ≤ n then .established else .negated
    | _, _ => .undetermined⟩

theorem ordinary_iff (d : Destination) (n : Nat) :
    ordinary.expected (some d) (some n) = .established ↔
      (d = .county ∧ 10 ≤ n) ∨ (d ≠ .county ∧ 20 ≤ n) := by
  cases d <;> simp [ordinary]

theorem anniversary (d : Destination) :
    let k := match d with
      | .county => 10
      | _ => 20
    ordinary.expected (some d) (some 0) = .negated ∧
    ordinary.expected (some d) (some (k-1)) = .negated ∧
    ordinary.expected (some d) (some k) = .established ∧
    ordinary.expected (some d) (some (k+1)) = .established := by
  cases d <;> decide

theorem missing_basis (d : Option Destination) (n : Option Nat) :
    ordinary.expected d none = .undetermined ∧ ordinary.expected none n = .undetermined := by
  cases d <;> exact ⟨rfl, rfl⟩

/-- 三个独立的可选路径。风险指保管条件不合要求或其他原因所致的不安全或严重损毁可能。 -/
@[legal_model] structure Adjustment where
  specialized : FactStatus
  confidential : FactStatus
  checked : FactStatus
  agreed : FactStatus
  abolished : FactStatus
  risk : FactStatus
  consulted : FactStatus

@[legal_model] def alternatives : LegalModel (Adjustment → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ordinary.reading.source
     methods := [.systematic]
     supporting := [⟨⟨⟨.pending "moj-1851" "中华人民共和国档案法实施条例", "2026-10-29", 20, "3"⟩,
       "经同级档案主管部门检查和同意，专业性较强或者需要保密的档案，可以延长向有关的国家档案馆移交的期限。已撤销单位的档案可以提前向有关的国家档案馆移交。"⟩, .companionNorm, "延长和撤销单位提前移交。"⟩,
       ⟨⟨⟨.pending "moj-1851" "中华人民共和国档案法实施条例", "2026-10-29", 20, "4"⟩,
       "由于单位保管条件不符合要求或者存在其他原因可能导致不安全或者严重损毁的档案，经协商可以提前交有关档案馆保管。"⟩, .companionNorm, "风险下提前交馆保管。"⟩]
     conclusion := "延期须专业性较强或需要保密，并经同级主管部门检查和同意。撤销可提前移交，风险经协商可提前交馆保管。"
     scopeNote := "依次输出各路径条件，允许并存，不决定实际采用哪项措施或延期多久。"
     externalFacts := ["专业性、保密需要、同级主管部门检查及同意、单位撤销、保管风险与协商。"] },
   fun f => ((f.specialized.or f.confidential).and (f.checked.and f.agreed),
     f.abolished, f.risk.and f.consulted)⟩

theorem extension_iff (f : Adjustment) :
    (alternatives.expected f).1 = .established ↔
      (f.specialized = .established ∨ f.confidential = .established) ∧
      f.checked = .established ∧ f.agreed = .established := by
  simp only [alternatives, FactStatus.and_eq_established_iff, either]

theorem early_routes (f : Adjustment) :
    (alternatives.expected f).2 = (.established, .established) ↔
      f.abolished = .established ∧ f.risk = .established ∧ f.consulted = .established := by
  simp [alternatives, FactStatus.and_eq_established_iff]

example : alternatives.expected ⟨.established, .negated, .established, .established,
    .negated, .established, .established⟩ = (.established, .negated, .established) := rfl

/-- 提前保管后的政府信息公开。期满取实际适用期限，不能由普通基准直接替代。 -/
@[legal_model] def disclosure : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2020-06-20", 15, "2"⟩,
       "经档案馆同意，提前将档案交档案馆保管的，在国家规定的移交期限届满前，该档案所涉及政府信息公开事项仍由原制作或者保存政府信息的单位办理。移交期限届满的，涉及政府信息公开事项的档案按照档案利用规定办理。"⟩
     methods := [.literal]
     conclusion := "经馆同意且实际提前交馆保管，届满前仍由原制作或保存单位办理，届满后按档案利用规定。"
     scopeNote := "查已涉及政府信息公开的档案。两项分别表示本款前句、后句的适用条件。"
     externalFacts := ["档案馆同意、实际提前交馆保管、国家规定的适用期限是否已满。"] },
   fun consent early expired => ((consent.and early).and expired.not, expired)⟩

theorem disclosure_switch (c e : FactStatus) :
    disclosure.expected c e .negated = (c.and e, .negated) ∧
    disclosure.expected c e .established = (.negated, .established) := by
  cases c <;> cases e <;> decide

example : disclosure.expected .established .established .undetermined =
    (.undetermined, .undetermined) := rfl

/-- 只查单位保管档案到期后的鉴定报告和销毁。即使鉴定结论为需销毁，
仍然独立检查销毁行为是否擅自实施。 -/
@[legal_model] def disposal : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2020-06-20", 21, "2"⟩,
       "禁止篡改、损毁、伪造档案。禁止擅自销毁档案。"⟩
     methods := [.systematic]
     supporting := [⟨⟨⟨.registered "cn_04_011", "2020-06-20", 21, "1"⟩,
       "鉴定档案保存价值的原则、保管期限的标准以及销毁档案的程序和办法，由国家档案主管部门制定。"⟩, .relatedProvision, "销毁程序和办法的制定权限。"⟩,
       ⟨⟨⟨.pending "moj-1851" "中华人民共和国档案法实施条例", "2026-10-29", 24, "1"⟩,
       "机关、团体、企业事业单位和其他组织应当定期对本单位保管的保管期限届满的档案进行鉴定，形成鉴定工作报告。"⟩, .companionNorm, "单位到期鉴定和报告。"⟩,
       ⟨⟨⟨.pending "moj-1851" "中华人民共和国档案法实施条例", "2026-10-29", 24, "2"⟩,
       "经鉴定仍需继续保存的档案，应当重新划定保管期限并作出标注。经鉴定需要销毁的档案，其销毁工作应当遵守国家有关规定。"⟩, .companionNorm, "鉴定后仍须遵守销毁规定。"⟩]
     conclusion := "期限届满后查定期鉴定与报告是否有缺项。销毁且未经授权触及擅自销毁禁令。"
     scopeNote := "首项查到期义务缺项，次项单查擅自销毁，不以形成报告推定销毁合规。"
     externalFacts := ["保管期满、应履行时点是否完成鉴定、是否形成报告（有文书不推定已实际鉴定）、实际销毁及按国家规定核定的销毁授权。"] },
   fun expired assessed report destroyed authorized =>
     (expired.and (assessed.and report).not, destroyed.and authorized.not)⟩

theorem appraisal_gap (e a r d u : FactStatus) :
    (disposal.expected e a r d u).1 = .established ↔
      e = .established ∧ (a = .negated ∨ r = .negated) := by
  change e.and (a.and r).not = .established ↔ _
  cases e <;> cases a <;> cases r <;> decide

theorem report_not_authority (e u : FactStatus) :
    disposal.expected e .established .established .established u = (.negated, u.not) := by
  cases e <;> cases u <;> rfl

/-- 形成主体与现时所有权分开核定。第22条所列单位或个人形成的档案也可能后来转让。 -/
@[legal_model] structure Origin where
  listedCreator : FactStatus
  important : FactStatus
  secret : FactStatus

@[legal_model] def safekeeping : LegalModel (Origin → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2020-06-20", 22, "1"⟩,
       "非国有企业、社会服务机构等单位和个人形成的档案，对国家和社会具有重要保存价值或者应当保密的，档案所有者应当妥善保管。对保管条件不符合要求或者存在其他原因可能导致档案严重损毁和不安全的，省级以上档案主管部门可以给予帮助，或者经协商采取指定档案馆代为保管等确保档案完整和安全的措施；必要时，可以依法收购或者征购。"⟩
     methods := [.literal]
     conclusion := "所列主体形成且重要保存价值或应当保密至少一项成立，即触发所有者妥善保管义务。"
     scopeNote := "只查第一句的档案范围，不推定主管部门可以收购或征购。"
     externalFacts := ["形成时是否属于所列开放主体范围、重要保存价值、保密义务。"] },
   fun o => o.listedCreator.and (o.important.or o.secret)⟩

theorem custody_iff (o : Origin) :
    safekeeping.expected o = .established ↔ o.listedCreator = .established ∧
      (o.important = .established ∨ o.secret = .established) := by
  simp only [safekeeping, FactStatus.and_eq_established_iff, either]

/-- 对同一原件分别查国有买卖和向外国人或外国组织出卖、赠送两项禁令。
sale 是本次出卖（含相应买卖关系），gift 是赠送。 -/
@[legal_model] def alienation : LegalModel
    (Origin → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2020-06-20", 23, "1"⟩,
       "禁止买卖属于国家所有的档案。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨safekeeping.reading.source, .relatedProvision, "非国有单位等形成的特定档案。"⟩,
       ⟨⟨⟨.registered "cn_04_011", "2020-06-20", 22, "2"⟩,
       "前款所列档案，档案所有者可以向国家档案馆寄存或者转让。严禁出卖、赠送给外国人或者外国组织。"⟩, .relatedProvision, "对前款所列档案另核受让人。"⟩]
     conclusion := "国家所有档案买卖不问相对人。第二十二条另禁将前款档案出卖或赠送给外国人或外国组织。"
     scopeNote := "两项分别判断，不推断其他交易合法。出卖和赠送指同一处分的定性，双重肯定待核。"
     externalFacts := ["现时国家所有、出卖、赠送、相对人是否外国人或外国组织。"] },
   fun o state sale gift foreignParty =>
     if sale = .established ∧ gift = .established then (.undetermined, .undetermined)
     else (state.and sale, (safekeeping.expected o).and ((sale.or gift).and foreignParty))⟩

theorem sale_bans (o : Origin) (state foreignParty : FactStatus) :
    alienation.expected o state .established .negated foreignParty =
      (state, (safekeeping.expected o).and foreignParty) := by
  cases state <;> cases foreignParty <;> rfl

theorem foreign_gift (o : Origin) (s : FactStatus) :
    alienation.expected o s .negated .established .established =
      (.negated, safekeeping.expected o) := by
  change (s.and .negated, (safekeeping.expected o).and .established) = _
  rw [FactStatus.and_established]
  cases s <;> rfl

example (o : Origin) (s f : FactStatus) :
    alienation.expected o s .established .established f = (.undetermined, .undetermined) := rfl

/-- 核验拟出售国有档案复制件。按职权核实批准，不能用一般同意替代。 -/
@[legal_model] def copySale : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2020-06-20", 23, "3"⟩,
       "档案复制件的交换、转让，按照国家有关规定办理。"⟩
     methods := [.systematic]
     supporting := [⟨⟨⟨.pending "moj-1851" "中华人民共和国档案法实施条例", "2026-10-29", 26, "1"⟩,
       "档案馆和机关、团体、企业事业单位以及其他组织为了收集、交换散失在国外的档案、进行国际文化交流，以及适应经济建设、科学研究和科技成果推广等的需要，经国家档案主管部门或者省、自治区、直辖市档案主管部门依据职权审查批准，可以向国内外的单位或者个人赠送、交换、出售属于国家所有的档案的复制件。"⟩, .companionNorm, "出售国有档案复制件的目的和审批主体。"⟩]
     conclusion := "所列单位具备规定需要且取得有权国家或省级档案主管部门审查批准，可依该条出售复制件。"
     scopeNote := "主体不明或不属本条单位时待核。不判断复制件能否出境。"
     externalFacts := ["主体资格、规定需要、国家或省级档案主管部门各自依职权批准。"] },
   fun actor purpose national provincial =>
     if actor = .established then purpose.and (national.or provincial) else .undetermined⟩

theorem copy_sale_iff (a p n s : FactStatus) :
    copySale.expected a p n s = .established ↔
      a = .established ∧ p = .established ∧ (n = .established ∨ s = .established) := by
  cases a <;> simp [copySale, FactStatus.and_eq_established_iff, either]

/-- 对档案或其复制件追溯原档案。只查本条列举方式的擅自出境，
以及确需出境时的审批要求。前者不以有无实际需要为条件。 -/
@[legal_model] def outbound : LegalModel
    (Origin → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2020-06-20", 25, "1"⟩,
       "属于国家所有的档案和本法第二十二条规定的档案及其复制件，禁止擅自运送、邮寄、携带出境或者通过互联网传输出境。确需出境的，按照国家有关规定办理审批手续。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨safekeeping.reading.source, .relatedProvision, "第二十二条所列档案范围。"⟩,
       ⟨⟨⟨.pending "moj-1851" "中华人民共和国档案法实施条例", "2026-10-29", 27, "1"⟩,
       "一级档案严禁出境。二级档案需要出境的，应当经国家档案主管部门审查批准。"⟩, .companionNorm, "一级禁出，二级审批另有专门要求。"⟩,
       ⟨⟨⟨.pending "moj-1851" "中华人民共和国档案法实施条例", "2026-10-29", 27, "2"⟩,
       "除前款规定之外，属于《档案法》第二十五条规定的档案或者复制件确需出境的，有关档案馆、机关、团体、企业事业单位和其他组织以及个人应当按照管理权限，报国家档案主管部门或者省、自治区、直辖市档案主管部门审查批准，海关凭批准文件查验放行。"⟩, .companionNorm, "其余档案和复制件的审批。"⟩]
     conclusion := "国有或第二十二条所列档案及两类复制件均受限。一级严禁出境，其余确需出境须报批。"
     scopeNote := "首项只查擅自出境禁令是否触及，次项查一级禁出，末项查报批要求。一级禁出独立于是否擅自，不从任一否定推出放行。"
     externalFacts := ["原档案是否国有、本次是否擅自以列举方式出境、出境对象是否适用一级禁令、是否确需出境。"] },
   fun o state unauthorized first necessary =>
     let covered := state.or (safekeeping.expected o)
     (covered.and unauthorized, first, first.not.and (covered.and necessary))⟩

theorem unauthorized_iff (o : Origin) (s u f n : FactStatus) :
    (outbound.expected o s u f n).1 = .established ↔
      (s = .established ∨ safekeeping.expected o = .established) ∧ u = .established := by
  simp only [outbound, FactStatus.and_eq_established_iff, either]

theorem first_grade (o : Origin) (u n : FactStatus) :
    outbound.expected o .established u .established n = (u, .established, .negated) ∧
    outbound.expected o .established u .negated n = (u, .negated, n) := by
  cases n <;> cases u <;> exact ⟨rfl, rfl⟩

/-- 合成对照：出售复制件获批，仍可能另有擅自出境。 -/
theorem separate_approvals (o : Origin) :
    copySale.expected .established .established .negated .established = .established ∧
    outbound.expected o .established .established .negated .established =
      (.established, .negated, .established) := by exact ⟨rfl, rfl⟩

/-- 第一项查三项管理要求是否齐备，第二项只作正面确认，不从缺项反推无效。 -/
@[legal_model] def electronic : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2020-06-20", 37, "2"⟩,
       "电子档案与传统载体档案具有同等效力，可以以电子形式作为凭证使用。"⟩
     methods := [.systematic]
     supporting := [⟨⟨⟨.registered "cn_04_011", "2020-06-20", 37, "1"⟩,
       "电子档案应当来源可靠、程序规范、要素合规。"⟩, .relatedProvision, "电子档案的三项法定要求。"⟩]
     conclusion := "三项均成立时可确认电子档案同等效力及电子凭证使用。条文未明定缺项一律无效。"
     scopeNote := "限电子档案，不将数字化复制件自动视为电子档案，不评价个案证明力。"
     externalFacts := ["来源可靠、程序规范、要素合规分别依相应标准核实。"] },
   fun reliable regular compliant =>
     let quality := reliable.and (regular.and compliant)
     (quality, if quality = .established then .established else .undetermined)⟩

theorem electronic_iff (r p c : FactStatus) :
    (electronic.expected r p c).2 = .established ↔
      r = .established ∧ p = .established ∧ c = .established := by
  simp [electronic, FactStatus.and_eq_established_iff]

theorem irregular_procedure (r c : FactStatus) :
    electronic.expected r .negated c = (.negated, .undetermined) := by
  cases r <;> cases c <;> rfl

/-- 针对查阅有关材料，分开输出本条的客观条件与对所查机关的授权判断。 -/
@[legal_model] def inspection : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2020-06-20", 43, "1"⟩,
       "档案主管部门根据违法线索进行检查时，在符合安全保密要求的前提下，可以检查有关库房、设施、设备，查阅有关材料，询问有关人员，记录有关情况，有关单位和个人应当配合。"⟩
     methods := [.literal]
     conclusion := "根据违法线索检查，符合安全保密要求，档案主管部门才可循本条查阅有关材料。"
     scopeNote := "仅查该项权限，主体不符或未核时对其权限待核。不扩及其他检查依据。"
     externalFacts := ["有管辖权的档案主管部门、根据违法线索检查、安全保密要求是否满足、材料相关性。"] },
   fun actor clue secure related =>
     let conditions := clue.and (secure.and related)
     (conditions, if actor = .established then conditions else .undetermined)⟩

theorem inspection_iff (a l s r : FactStatus) :
    (inspection.expected a l s r).2 = .established ↔
      a = .established ∧ l = .established ∧ s = .established ∧ r = .established := by
  cases a <;> simp [inspection, FactStatus.and_eq_established_iff]

theorem outside_authority (a l s r : FactStatus) (h : a ≠ .established) :
    inspection.expected a l s r = (l.and (s.and r), .undetermined) := by
  simp [inspection, h]

-- 核对主引和辅引的条款顺序，防止条号偏移或相邻款误引。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun t =>
        (t.provision.article, t.provision.paragraph)
    [filing.reading, destinations.reading, ordinary.reading, alternatives.reading,
     disclosure.reading, disposal.reading, safekeeping.reading, alienation.reading,
     copySale.reading, outbound.reading, electronic.reading, inspection.reading].map positions =
    [[(14,"1"), (14,"2")], [(20,"2")], [(15,"1"), (20,"2")],
     [(15,"1"), (20,"3"), (20,"4")], [(15,"2")],
     [(21,"2"), (21,"1"), (24,"1"), (24,"2")], [(22,"1")],
     [(23,"1"), (22,"1"), (22,"2")], [(23,"3"), (26,"1")],
     [(25,"1"), (22,"1"), (27,"1"), (27,"2")], [(37,"2"), (37,"1")], [(43,"1")]] := rfl

/-! ## 逐条原文—规则机器核验投影（第 14、15、21、22、23、25、37、43 条） -/

/-- 本模块《档案法》各规范分句类别。 -/
@[legal_model, legal_non_action] inductive ArchiveAdminNormClause where
  | art14p1FilingTransfer
  | art14p1NoRefusalOrAppropriation
  | art14p2NoUnauthorizedFiling
  | art15p1PeriodicTransfer
  | art15p1NoRefusalToReceive
  | art15p2PreExpiryDisclosure
  | art15p2PostExpiryDisclosure
  | art21p1AppraisalStandards
  | art21p2NoTampering
  | art21p2NoUnauthorizedDestruction
  | art22p1OwnerSafekeeping
  | art22p1AuthorityAssistanceOrAcquisition
  | art22p2DepositOrTransfer
  | art22p2NoForeignSaleOrGift
  | art22p3DonationReward
  | art23p1NoStateArchiveSale
  | art23p2AssetTransferArchiveRules
  | art23p3CopyExchangeTransfer
  | art25NoUnauthorizedExport
  | art25ExportApprovalProcedure
  | art37p1ElectronicRequirements
  | art37p2ElectronicEqualEffect
  | art37p3ElectronicRegulations
  | art43InspectionPowers
  | art43CooperationDuty
  deriving DecidableEq, Repr

@[legal_model] def art14p1TransferClause : LegalModel (List ArchiveAdminNormClause) :=
  filing.reading.source.literalModel
    "应当归档的材料应当按照国家有关规定定期向本单位档案机构或者档案工作人员移交，集中管理。"
    "仅核对第 14 条第 1 款的定期移交与集中管理义务。"
    [.art14p1FilingTransfer]

@[legal_model] def art14p1TransferMapping : LegalModel.EnumerationMapping art14p1TransferClause :=
  art14p1TransferClause.mapSingleExplicit
    "应当归档的材料，按照国家有关规定定期向本单位档案机构或者档案工作人员移交，集中管理，任何个人不得拒绝归档或者据为己有"
    [.art14p1FilingTransfer]

@[norm_projection] def art14p1TransferProjection : LegalModel.EnumerationProjection art14p1TransferClause :=
  art14p1TransferMapping.statement .duty "应当归档材料的形成单位"
    (decode := art14p1TransferMapping.decodeExact
      "定期向本单位档案机构或者档案工作人员移交，集中管理"
      "应当归档的材料，按照国家有关规定定期向本单位档案机构或者档案工作人员移交，集中管理，任何个人不得拒绝归档或者据为己有")
    (prerequisites := ["材料属于应当归档的材料"])
    (proceduralTiming := some "定期")

@[legal_model] def art14p1NoRefusalClause : LegalModel (List ArchiveAdminNormClause) :=
  (filing.reading.source.atPosition (.ordinary 14) "1" "任何个人不得拒绝归档或者据为己有。").literalModel
    "任何个人不得拒绝归档或者据为己有。"
    "仅核对第 14 条第 1 款后句的个人禁止行为。"
    [.art14p1NoRefusalOrAppropriation]

@[legal_model] def art14p1NoRefusalMapping : LegalModel.EnumerationMapping art14p1NoRefusalClause :=
  art14p1NoRefusalClause.mapSingleExplicit "任何个人不得拒绝归档或者据为己有" [.art14p1NoRefusalOrAppropriation]

@[norm_projection] def art14p1NoRefusalProjection : LegalModel.EnumerationProjection art14p1NoRefusalClause :=
  art14p1NoRefusalMapping.statement .prohibition "任何个人"
    (decode := art14p1NoRefusalMapping.decodeExact
      "拒绝归档或者据为己有"
      "任何个人不得拒绝归档或者据为己有")
    (prerequisites := ["材料属于应当归档的材料"])

@[legal_source] def art14p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", .ordinary 14, "2"⟩
  quotation := "国家规定不得归档的材料，禁止擅自归档。"

@[legal_model] def art14p2NoFilingClause : LegalModel (List ArchiveAdminNormClause) :=
  art14p2Source.literalModel
    "国家规定不得归档的材料，禁止擅自归档。"
    "仅核对第 14 条第 2 款的禁止擅自归档规范。"
    [.art14p2NoUnauthorizedFiling]

@[legal_model] def art14p2NoFilingMapping : LegalModel.EnumerationMapping art14p2NoFilingClause :=
  art14p2NoFilingClause.mapSingleExplicit "国家规定不得归档的材料，禁止擅自归档" [.art14p2NoUnauthorizedFiling]

@[norm_projection] def art14p2NoFilingProjection : LegalModel.EnumerationProjection art14p2NoFilingClause :=
  art14p2NoFilingMapping.statement .prohibition "任何单位或个人"
    (decode := art14p2NoFilingMapping.decodeExact
      "擅自归档国家规定不得归档的材料"
      "国家规定不得归档的材料，禁止擅自归档")
    (prerequisites := ["材料属于国家规定不得归档的材料"])

@[legal_model] def art15p1TransferClause : LegalModel (List ArchiveAdminNormClause) :=
  ordinary.reading.source.literalModel
    "机关、团体、企业事业单位和其他组织应当按照国家有关规定定期向档案馆移交档案。"
    "仅核对第 15 条第 1 款的定期向档案馆移交义务。"
    [.art15p1PeriodicTransfer]

@[legal_model] def art15p1TransferMapping : LegalModel.EnumerationMapping art15p1TransferClause :=
  art15p1TransferClause.mapSingleExplicit
    "机关、团体、企业事业单位和其他组织应当按照国家有关规定，定期向档案馆移交档案，档案馆不得拒绝接收"
    [.art15p1PeriodicTransfer]

@[norm_projection] def art15p1TransferProjection : LegalModel.EnumerationProjection art15p1TransferClause :=
  art15p1TransferMapping.statement .duty "机关、团体、企业事业单位和其他组织"
    (decode := art15p1TransferMapping.decodeExact
      "定期向档案馆移交档案"
      "机关、团体、企业事业单位和其他组织应当按照国家有关规定，定期向档案馆移交档案，档案馆不得拒绝接收")
    (prerequisites := ["按照国家有关规定"])
    (proceduralTiming := some "定期")

@[legal_model] def art15p1NoRejectClause : LegalModel (List ArchiveAdminNormClause) :=
  (ordinary.reading.source.atPosition (.ordinary 15) "1" "档案馆不得拒绝接收。").literalModel
    "档案馆不得拒绝接收按规定移交的档案。"
    "仅核对第 15 条第 1 款后句的档案馆不得拒收禁令。"
    [.art15p1NoRefusalToReceive]

@[legal_model] def art15p1NoRejectMapping : LegalModel.EnumerationMapping art15p1NoRejectClause :=
  art15p1NoRejectClause.mapSingleExplicit "档案馆不得拒绝接收" [.art15p1NoRefusalToReceive]

@[norm_projection] def art15p1NoRejectProjection : LegalModel.EnumerationProjection art15p1NoRejectClause :=
  art15p1NoRejectMapping.statement .prohibition "档案馆"
    (decode := art15p1NoRejectMapping.decodeExact
      "拒绝接收移交的档案"
      "档案馆不得拒绝接收")
    (prerequisites := ["机关、团体、企业事业单位和其他组织按照国家有关规定移交档案"])

@[legal_model] def art15p2PreExpiryClause : LegalModel (List ArchiveAdminNormClause) :=
  (disclosure.reading.source.atPosition (.ordinary 15) "2"
    "经档案馆同意，提前将档案交档案馆保管的，在国家规定的移交期限届满前，该档案所涉及政府信息公开事项仍由原制作或者保存政府信息的单位办理。").literalModel
    "提前交馆保管的档案在移交期限届满前，政府信息公开事项仍由原制作或者保存单位办理。"
    "仅核对第 15 条第 2 款前句的移交期限届满前公开办理分工。"
    [.art15p2PreExpiryDisclosure]

@[legal_model] def art15p2PreExpiryMapping : LegalModel.EnumerationMapping art15p2PreExpiryClause :=
  art15p2PreExpiryClause.mapSingleExplicit
    "经档案馆同意，提前将档案交档案馆保管的，在国家规定的移交期限届满前，该档案所涉及政府信息公开事项仍由原制作或者保存政府信息的单位办理"
    [.art15p2PreExpiryDisclosure]

@[norm_projection] def art15p2PreExpiryProjection : LegalModel.EnumerationProjection art15p2PreExpiryClause :=
  art15p2PreExpiryMapping.statement .procedure "原制作或者保存政府信息的单位"
    (decode := art15p2PreExpiryMapping.decodeExact
      "办理档案所涉及政府信息公开事项"
      "经档案馆同意，提前将档案交档案馆保管的，在国家规定的移交期限届满前，该档案所涉及政府信息公开事项仍由原制作或者保存政府信息的单位办理")
    (prerequisites := ["经档案馆同意提前将档案交档案馆保管", "在国家规定的移交期限届满前"])
    (proceduralTiming := some "移交期限届满前")

@[legal_model] def art15p2PostExpiryClause : LegalModel (List ArchiveAdminNormClause) :=
  (disclosure.reading.source.atPosition (.ordinary 15) "2"
    "移交期限届满的，涉及政府信息公开事项的档案按照档案利用规定办理。").literalModel
    "移交期限届满的，涉及政府信息公开事项的档案按照档案利用规定办理。"
    "仅核对第 15 条第 2 款后句的移交期限届满后按利用规定办理程序。"
    [.art15p2PostExpiryDisclosure]

@[legal_model] def art15p2PostExpiryMapping : LegalModel.EnumerationMapping art15p2PostExpiryClause :=
  art15p2PostExpiryClause.mapSingleExplicit "移交期限届满的，涉及政府信息公开事项的档案按照档案利用规定办理" [.art15p2PostExpiryDisclosure]

@[norm_projection] def art15p2PostExpiryProjection : LegalModel.EnumerationProjection art15p2PostExpiryClause :=
  art15p2PostExpiryMapping.statement .procedure "档案馆"
    (decode := art15p2PostExpiryMapping.decodeExact
      "按照档案利用规定办理涉及政府信息公开事项的档案"
      "移交期限届满的，涉及政府信息公开事项的档案按照档案利用规定办理")
    (prerequisites := ["移交期限届满"])
    (proceduralTiming := some "移交期限届满后")

@[legal_source] def art21p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", .ordinary 21, "1"⟩
  quotation := "鉴定档案保存价值的原则、保管期限的标准以及销毁档案的程序和办法，由国家档案主管部门制定。"

@[legal_model] def art21p1StandardsClause : LegalModel (List ArchiveAdminNormClause) :=
  art21p1Source.literalModel
    "国家档案主管部门制定鉴定档案保存价值的原则、保管期限标准以及销毁程序和办法。"
    "仅核对第 21 条第 1 款的鉴定与销毁办法制定职权。"
    [.art21p1AppraisalStandards]

@[legal_model] def art21p1StandardsMapping : LegalModel.EnumerationMapping art21p1StandardsClause :=
  art21p1StandardsClause.mapSingleExplicit
    "鉴定档案保存价值的原则、保管期限的标准以及销毁档案的程序和办法，由国家档案主管部门制定"
    [.art21p1AppraisalStandards]

@[norm_projection] def art21p1StandardsProjection : LegalModel.EnumerationProjection art21p1StandardsClause :=
  art21p1StandardsMapping.statement .authority "国家档案主管部门"
    (decode := art21p1StandardsMapping.decodeExact
      "制定鉴定档案保存价值的原则、保管期限的标准以及销毁档案的程序和办法"
      "鉴定档案保存价值的原则、保管期限的标准以及销毁档案的程序和办法，由国家档案主管部门制定")

@[legal_model] def art21p2TamperClause : LegalModel (List ArchiveAdminNormClause) :=
  (disposal.reading.source.atPosition (.ordinary 21) "2" "禁止篡改、损毁、伪造档案。").literalModel
    "禁止篡改、损毁、伪造档案。"
    "仅核对第 21 条第 2 款前句的禁止篡改损毁伪造规范。"
    [.art21p2NoTampering]

@[legal_model] def art21p2TamperMapping : LegalModel.EnumerationMapping art21p2TamperClause :=
  art21p2TamperClause.mapSingleExplicit "禁止篡改、损毁、伪造档案" [.art21p2NoTampering]

@[norm_projection] def art21p2TamperProjection : LegalModel.EnumerationProjection art21p2TamperClause :=
  art21p2TamperMapping.statement .prohibition "任何单位或个人"
    (decode := art21p2TamperMapping.decodeExact
      "篡改、损毁、伪造档案"
      "禁止篡改、损毁、伪造档案")

@[legal_model] def art21p2DestroyClause : LegalModel (List ArchiveAdminNormClause) :=
  (disposal.reading.source.atPosition (.ordinary 21) "2" "禁止擅自销毁档案。").literalModel
    "禁止擅自销毁档案。"
    "仅核对第 21 条第 2 款后句的禁止擅自销毁规范。"
    [.art21p2NoUnauthorizedDestruction]

@[legal_model] def art21p2DestroyMapping : LegalModel.EnumerationMapping art21p2DestroyClause :=
  art21p2DestroyClause.mapSingleExplicit "禁止擅自销毁档案" [.art21p2NoUnauthorizedDestruction]

@[norm_projection] def art21p2DestroyProjection : LegalModel.EnumerationProjection art21p2DestroyClause :=
  art21p2DestroyMapping.statement .prohibition "任何单位或个人"
    (decode := art21p2DestroyMapping.decodeExact
      "擅自销毁档案"
      "禁止擅自销毁档案")

@[legal_model] def art22p1CustodyClause : LegalModel (List ArchiveAdminNormClause) :=
  (safekeeping.reading.source.atPosition (.ordinary 22) "1"
    "非国有企业、社会服务机构等单位和个人形成的档案，对国家和社会具有重要保存价值或者应当保密的，档案所有者应当妥善保管。").literalModel
    "非国有企业、社会服务机构等单位和个人形成的重要保存价值或应当保密的档案，所有者应当妥善保管。"
    "仅核对第 22 条第 1 款前句的妥善保管义务。"
    [.art22p1OwnerSafekeeping]

@[legal_model] def art22p1CustodyMapping : LegalModel.EnumerationMapping art22p1CustodyClause :=
  art22p1CustodyClause.mapSingleExplicit
    "非国有企业、社会服务机构等单位和个人形成的档案，对国家和社会具有重要保存价值或者应当保密的，档案所有者应当妥善保管"
    [.art22p1OwnerSafekeeping]

@[norm_projection] def art22p1CustodyProjection : LegalModel.EnumerationProjection art22p1CustodyClause :=
  art22p1CustodyMapping.statement .duty "非国有企业、社会服务机构等单位和个人（档案所有者）"
    (decode := art22p1CustodyMapping.decodeExact
      "妥善保管对国家和社会具有重要保存价值或者应当保密的档案"
      "非国有企业、社会服务机构等单位和个人形成的档案，对国家和社会具有重要保存价值或者应当保密的，档案所有者应当妥善保管")
    (prerequisites := ["档案对国家和社会具有重要保存价值或者应当保密"])

@[legal_model] def art22p1HelpClause : LegalModel (List ArchiveAdminNormClause) :=
  (safekeeping.reading.source.atPosition (.ordinary 22) "1"
    "对保管条件不符合要求或者存在其他原因可能导致档案严重损毁和不安全的，省级以上档案主管部门可以给予帮助，或者经协商采取指定档案馆代为保管等确保档案完整和安全的措施；必要时，可以依法收购或者征购。").literalModel
    "省级以上档案主管部门对存在损毁或不安全风险的前述档案可以给予帮助、协商代管，必要时依法收购或者征购。"
    "仅核对第 22 条第 1 款后句的主管部门保护与收购征购职权。"
    [.art22p1AuthorityAssistanceOrAcquisition]

@[legal_model] def art22p1HelpMapping : LegalModel.EnumerationMapping art22p1HelpClause :=
  art22p1HelpClause.mapSingleExplicit
    "对保管条件不符合要求或者存在其他原因可能导致档案严重损毁和不安全的，省级以上档案主管部门可以给予帮助，或者经协商采取指定档案馆代为保管等确保档案完整和安全的措施；必要时，可以依法收购或者征购"
    [.art22p1AuthorityAssistanceOrAcquisition]

@[norm_projection] def art22p1HelpProjection : LegalModel.EnumerationProjection art22p1HelpClause :=
  art22p1HelpMapping.statement .authority "省级以上档案主管部门"
    (decode := art22p1HelpMapping.decodeExact
      "给予帮助，或者经协商采取指定档案馆代为保管等确保档案完整和安全的措施；必要时，依法收购或者征购"
      "对保管条件不符合要求或者存在其他原因可能导致档案严重损毁和不安全的，省级以上档案主管部门可以给予帮助，或者经协商采取指定档案馆代为保管等确保档案完整和安全的措施；必要时，可以依法收购或者征购")
    (prerequisites := ["保管条件不符合要求或者存在其他原因可能导致档案严重损毁和不安全"])
    (proceduralTiming := some "必要时")

@[legal_source] def art22p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", .ordinary 22, "2"⟩
  quotation := "前款所列档案，档案所有者可以向国家档案馆寄存或者转让。严禁出卖、赠送给外国人或者外国组织。"

@[legal_model] def art22p2DepositClause : LegalModel (List ArchiveAdminNormClause) :=
  (art22p2Source.atPosition (.ordinary 22) "2"
    "前款所列档案，档案所有者可以向国家档案馆寄存或者转让。").literalModel
    "前款所列档案的所有者可以向国家档案馆寄存或者转让。"
    "仅核对第 22 条第 2 款前句的寄存或转让许可。"
    [.art22p2DepositOrTransfer]

@[legal_model] def art22p2DepositMapping : LegalModel.EnumerationMapping art22p2DepositClause :=
  art22p2DepositClause.mapSingleExplicit "前款所列档案，档案所有者可以向国家档案馆寄存或者转让" [.art22p2DepositOrTransfer]

@[norm_projection] def art22p2DepositProjection : LegalModel.EnumerationProjection art22p2DepositClause :=
  art22p2DepositMapping.statement .permission "档案所有者"
    (decode := art22p2DepositMapping.decodeExact
      "向国家档案馆寄存或者转让档案"
      "前款所列档案，档案所有者可以向国家档案馆寄存或者转让")
    (prerequisites := ["档案属于前款所列档案"])

@[legal_model] def art22p2ForeignClause : LegalModel (List ArchiveAdminNormClause) :=
  (art22p2Source.atPosition (.ordinary 22) "2"
    "严禁出卖、赠送给外国人或者外国组织。").literalModel
    "严禁将前款所列档案出卖、赠送给外国人或者外国组织。"
    "仅核对第 22 条第 2 款后句的涉外处分禁令。"
    [.art22p2NoForeignSaleOrGift]

@[legal_model] def art22p2ForeignMapping : LegalModel.EnumerationMapping art22p2ForeignClause :=
  art22p2ForeignClause.mapSingleExplicit "严禁出卖、赠送给外国人或者外国组织" [.art22p2NoForeignSaleOrGift]

@[norm_projection] def art22p2ForeignProjection : LegalModel.EnumerationProjection art22p2ForeignClause :=
  art22p2ForeignMapping.statement .prohibition "档案所有者"
    (decode := art22p2ForeignMapping.decodeExact
      "出卖、赠送给外国人或者外国组织"
      "严禁出卖、赠送给外国人或者外国组织")
    (prerequisites := ["档案属于前款所列档案"])

@[legal_source] def art22p3Source : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", .ordinary 22, "3"⟩
  quotation := "向国家捐献重要、珍贵档案的，国家档案馆应当按照国家有关规定给予奖励。"

@[legal_model] def art22p3RewardClause : LegalModel (List ArchiveAdminNormClause) :=
  art22p3Source.literalModel
    "向国家捐献重要、珍贵档案的，国家档案馆应当按照国家有关规定给予奖励。"
    "仅核对第 22 条第 3 款的捐献奖励义务。"
    [.art22p3DonationReward]

@[legal_model] def art22p3RewardMapping : LegalModel.EnumerationMapping art22p3RewardClause :=
  art22p3RewardClause.mapSingleExplicit "向国家捐献重要、珍贵档案的，国家档案馆应当按照国家有关规定给予奖励" [.art22p3DonationReward]

@[norm_projection] def art22p3RewardProjection : LegalModel.EnumerationProjection art22p3RewardClause :=
  art22p3RewardMapping.statement .duty "国家档案馆"
    (decode := art22p3RewardMapping.decodeExact
      "按照国家有关规定给予奖励"
      "向国家捐献重要、珍贵档案的，国家档案馆应当按照国家有关规定给予奖励")
    (prerequisites := ["向国家捐献重要、珍贵档案"])

@[legal_model] def art23p1NoSaleClause : LegalModel (List ArchiveAdminNormClause) :=
  alienation.reading.source.literalModel
    "禁止买卖属于国家所有的档案。"
    "仅核对第 23 条第 1 款的国有档案买卖禁令。"
    [.art23p1NoStateArchiveSale]

@[legal_model] def art23p1NoSaleMapping : LegalModel.EnumerationMapping art23p1NoSaleClause :=
  art23p1NoSaleClause.mapSingleExplicit "禁止买卖属于国家所有的档案" [.art23p1NoStateArchiveSale]

@[norm_projection] def art23p1NoSaleProjection : LegalModel.EnumerationProjection art23p1NoSaleClause :=
  art23p1NoSaleMapping.statement .prohibition "任何单位或个人"
    (decode := art23p1NoSaleMapping.decodeExact
      "买卖属于国家所有的档案"
      "禁止买卖属于国家所有的档案")
    (prerequisites := ["档案属于国家所有"])

@[legal_source] def art23p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", .ordinary 23, "2"⟩
  quotation := "国有企业事业单位资产转让时，转让有关档案的具体办法，由国家档案主管部门制定。"

@[legal_model] def art23p2AssetRulesClause : LegalModel (List ArchiveAdminNormClause) :=
  art23p2Source.literalModel
    "国有企业事业单位资产转让时，转让有关档案的具体办法由国家档案主管部门制定。"
    "仅核对第 23 条第 2 款的资产转让档案办法制定职权。"
    [.art23p2AssetTransferArchiveRules]

@[legal_model] def art23p2AssetRulesMapping : LegalModel.EnumerationMapping art23p2AssetRulesClause :=
  art23p2AssetRulesClause.mapSingleExplicit
    "国有企业事业单位资产转让时，转让有关档案的具体办法，由国家档案主管部门制定"
    [.art23p2AssetTransferArchiveRules]

@[norm_projection] def art23p2AssetRulesProjection : LegalModel.EnumerationProjection art23p2AssetRulesClause :=
  art23p2AssetRulesMapping.statement .authority "国家档案主管部门"
    (decode := art23p2AssetRulesMapping.decodeExact
      "制定国有企业事业单位资产转让时转让有关档案的具体办法"
      "国有企业事业单位资产转让时，转让有关档案的具体办法，由国家档案主管部门制定")
    (prerequisites := ["国有企业事业单位资产转让"])

@[legal_model] def art23p3CopyClause : LegalModel (List ArchiveAdminNormClause) :=
  copySale.reading.source.literalModel
    "档案复制件的交换、转让，按照国家有关规定办理。"
    "仅核对第 23 条第 3 款的档案复制件交换转让程序。"
    [.art23p3CopyExchangeTransfer]

@[legal_model] def art23p3CopyMapping : LegalModel.EnumerationMapping art23p3CopyClause :=
  art23p3CopyClause.mapSingleExplicit "档案复制件的交换、转让，按照国家有关规定办理" [.art23p3CopyExchangeTransfer]

@[norm_projection] def art23p3CopyProjection : LegalModel.EnumerationProjection art23p3CopyClause :=
  art23p3CopyMapping.statement .procedure "档案复制件持有单位"
    (decode := art23p3CopyMapping.decodeExact
      "按照国家有关规定办理档案复制件的交换、转让"
      "档案复制件的交换、转让，按照国家有关规定办理")

@[legal_model] def art25Prefix : LegalModel (List ArchiveAdminNormClause) :=
  (outbound.reading.source.atPosition (.ordinary 25) "1"
    "属于国家所有的档案和本法第二十二条规定的档案及其复制件，").literalModel
    "第 25 条受出境管制的国有档案与第 22 条档案及其复制件范围。"
    "覆盖上游抽取层未纳入引文的适用对象前缀原文。"
    [.art25NoUnauthorizedExport]

@[legal_model] def art25PrefixMapping : LegalModel.EnumerationMapping art25Prefix :=
  art25Prefix.mapSingleExplicit "属于国家所有的档案和本法第二十二条规定的档案及其复制件" [.art25NoUnauthorizedExport]

@[legal_model] def art25NoExportClause : LegalModel (List ArchiveAdminNormClause) :=
  (outbound.reading.source.atPosition (.ordinary 25) "1"
    "禁止擅自运送、邮寄、携带出境或者通过互联网传输出境。").literalModel
    "禁止擅自运送、邮寄、携带属于国家所有及第 22 条规定的档案及其复制件出境或者通过互联网传输出境。"
    "仅核对第 25 条第 1 款前句的禁止擅自出境规范。"
    [.art25NoUnauthorizedExport]

@[legal_model] def art25NoExportMapping : LegalModel.EnumerationMapping art25NoExportClause :=
  art25NoExportClause.mapSingleExplicit "禁止擅自运送、邮寄、携带出境或者通过互联网传输出境" [.art25NoUnauthorizedExport]

@[norm_projection] def art25NoExportProjection : LegalModel.EnumerationProjection art25NoExportClause :=
  art25NoExportMapping.statement .prohibition "任何单位和个人"
    (decode := art25NoExportMapping.decodeExact
      "禁止擅自运送、邮寄、携带属于国家所有的档案和本法第二十二条规定的档案及其复制件出境或者通过互联网传输出境"
      "禁止擅自运送、邮寄、携带出境或者通过互联网传输出境")
    (prerequisites := ["对象为属于国家所有的档案和本法第二十二条规定的档案及其复制件"])

@[legal_model] def art25ApprovalClause : LegalModel (List ArchiveAdminNormClause) :=
  (outbound.reading.source.atPosition (.ordinary 25) "1"
    "确需出境的，按照国家有关规定办理审批手续。").literalModel
    "确需出境的，按照国家有关规定办理审批手续。"
    "仅核对第 25 条第 1 款后句的出境审批程序。"
    [.art25ExportApprovalProcedure]

@[legal_model] def art25ApprovalMapping : LegalModel.EnumerationMapping art25ApprovalClause :=
  art25ApprovalClause.mapSingleExplicit "确需出境的，按照国家有关规定办理审批手续" [.art25ExportApprovalProcedure]

@[norm_projection] def art25ApprovalProjection : LegalModel.EnumerationProjection art25ApprovalClause :=
  art25ApprovalMapping.statement .procedure "需要将档案出境的单位或个人"
    (decode := art25ApprovalMapping.decodeExact
      "确需出境的，按照国家有关规定办理审批手续"
      "确需出境的，按照国家有关规定办理审批手续")
    (prerequisites := ["确需出境"])

@[legal_source] def art37p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", .ordinary 37, "1"⟩
  quotation := "电子档案应当来源可靠、程序规范、要素合规。"

@[legal_model] def art37p1RequirementsClause : LegalModel (List ArchiveAdminNormClause) :=
  art37p1Source.literalModel
    "电子档案应当来源可靠、程序规范、要素合规。"
    "仅核对第 37 条第 1 款的电子档案三项质量要求。"
    [.art37p1ElectronicRequirements]

@[legal_model] def art37p1RequirementsMapping : LegalModel.EnumerationMapping art37p1RequirementsClause :=
  art37p1RequirementsClause.mapSingleExplicit "电子档案应当来源可靠、程序规范、要素合规" [.art37p1ElectronicRequirements]

@[norm_projection] def art37p1RequirementsProjection : LegalModel.EnumerationProjection art37p1RequirementsClause :=
  art37p1RequirementsMapping.statement .duty "电子档案"
    (decode := art37p1RequirementsMapping.decodeExact
      "应当来源可靠、程序规范、要素合规"
      "电子档案应当来源可靠、程序规范、要素合规")

@[legal_model] def art37p2EffectClause : LegalModel (List ArchiveAdminNormClause) :=
  electronic.reading.source.literalModel
    "电子档案与传统载体档案具有同等效力，可以以电子形式作为凭证使用。"
    "仅核对第 37 条第 2 款的电子档案同等效力规范。"
    [.art37p2ElectronicEqualEffect]

@[legal_model] def art37p2EffectMapping : LegalModel.EnumerationMapping art37p2EffectClause :=
  art37p2EffectClause.mapSingleExplicit "电子档案与传统载体档案具有同等效力，可以以电子形式作为凭证使用" [.art37p2ElectronicEqualEffect]

@[norm_projection] def art37p2EffectProjection : LegalModel.EnumerationProjection art37p2EffectClause :=
  art37p2EffectMapping.statement .effect "电子档案"
    (decode := art37p2EffectMapping.decodeExact
      "与传统载体档案具有同等效力，可以以电子形式作为凭证使用"
      "电子档案与传统载体档案具有同等效力，可以以电子形式作为凭证使用")

@[legal_source] def art37p3Source : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", .ordinary 37, "3"⟩
  quotation := "电子档案管理办法由国家档案主管部门会同有关部门制定。"

@[legal_model] def art37p3RulesClause : LegalModel (List ArchiveAdminNormClause) :=
  art37p3Source.literalModel
    "电子档案管理办法由国家档案主管部门会同有关部门制定。"
    "仅核对第 37 条第 3 款的电子档案管理办法制定职权。"
    [.art37p3ElectronicRegulations]

@[legal_model] def art37p3RulesMapping : LegalModel.EnumerationMapping art37p3RulesClause :=
  art37p3RulesClause.mapSingleExplicit "电子档案管理办法由国家档案主管部门会同有关部门制定" [.art37p3ElectronicRegulations]

@[norm_projection] def art37p3RulesProjection : LegalModel.EnumerationProjection art37p3RulesClause :=
  art37p3RulesMapping.statement .authority "国家档案主管部门会同有关部门"
    (decode := art37p3RulesMapping.decodeExact
      "制定电子档案管理办法"
      "电子档案管理办法由国家档案主管部门会同有关部门制定")

@[legal_model] def art43PowerClause : LegalModel (List ArchiveAdminNormClause) :=
  inspection.reading.source.literalModel
    "档案主管部门根据违法线索检查时，在符合安全保密要求的前提下可以检查库房设施设备、查阅材料、询问人员并记录情况。"
    "仅核对第 43 条第 1 款的档案主管部门检查职权。"
    [.art43InspectionPowers]

@[legal_model] def art43PowerMapping : LegalModel.EnumerationMapping art43PowerClause :=
  art43PowerClause.mapSingleExplicit
    "档案主管部门根据违法线索进行检查时，在符合安全保密要求的前提下，可以检查有关库房、设施、设备，查阅有关材料，询问有关人员，记录有关情况，有关单位和个人应当配合"
    [.art43InspectionPowers]

@[norm_projection] def art43PowerProjection : LegalModel.EnumerationProjection art43PowerClause :=
  art43PowerMapping.statement .authority "档案主管部门"
    (decode := art43PowerMapping.decodeExact
      "可以检查有关库房、设施、设备，查阅有关材料，询问有关人员，记录有关情况"
      "档案主管部门根据违法线索进行检查时，在符合安全保密要求的前提下，可以检查有关库房、设施、设备，查阅有关材料，询问有关人员，记录有关情况，有关单位和个人应当配合")
    (prerequisites := ["根据违法线索进行检查时", "在符合安全保密要求的前提下"])

@[legal_model] def art43CooperateClause : LegalModel (List ArchiveAdminNormClause) :=
  (inspection.reading.source.atPosition (.ordinary 43) "1" "有关单位和个人应当配合。").literalModel
    "有关单位和个人应当配合档案主管部门依法进行的检查。"
    "仅核对第 43 条第 1 款后句的配合检查义务。"
    [.art43CooperationDuty]

@[legal_model] def art43CooperateMapping : LegalModel.EnumerationMapping art43CooperateClause :=
  art43CooperateClause.mapSingleExplicit "有关单位和个人应当配合" [.art43CooperationDuty]

@[norm_projection] def art43CooperateProjection : LegalModel.EnumerationProjection art43CooperateClause :=
  art43CooperateMapping.statement .duty "有关单位和个人"
    (decode := art43CooperateMapping.decodeExact
      "应当配合"
      "有关单位和个人应当配合")
    (prerequisites := ["档案主管部门根据违法线索进行检查时"])

end CnLaw.Semantics.Archives.Administration
