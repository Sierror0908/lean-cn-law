import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitutional.EthnicUnity.Editions
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 形式化范围：《中华人民共和国民族团结进步促进法》（2026年3月12日第十四届全国人民代表大会第四次会议通过，
中华人民共和国主席令第七十一号公布，自2026年7月1日起施行；全国目录编号 `cn_02_055`）

本模块按专题合批建模该法的**网络信息管理义务、监督救济与公益诉讼、第六章法律责任（第57—63条）及地方立法权限（第64条）**：
第65条施行日由 Editions.lean 的 commencement 登记，版本查询使用 ethnicUnityFamily.textAt，本专题不重复登记。
- 第31条第2款与第61条：网络运营者发现破坏民族团结进步信息后的五项累计处置义务、六类明列主管部门与两档责任（责令改正／拒不改正或情节严重处罚）。
- 第54条第1—2款：公民对破坏行为的投诉举报权、对国家机关履职瑕疵的检举权，以及人民检察院提起公益诉讼的法定要件。
- 第57条：国家机关及其工作人员履职瑕疵或对第58—61条违法行为未及时制止处理的三档责任，以及第二分支未明列第62—63条的文本边界。
- 第58条：任何组织和个人破坏民族团结进步的县级以上行政处置、治安管理处罚与刑事责任衔接。
- 第59条：以民族身份实施就业歧视、拒绝提供商品或服务等行为的三类县级以上主管部门、后果门槛及“法律法规另有处罚规定的，从其规定”特别法优先规则。
- 第60条：社会团体、企业事业组织和其他社会组织未及时制止本单位内破坏行为的责任，以及无“不良后果或者影响”时缺少“责令改正”档位的跨条不对称边界。
- 第62条第1—2款：暴恐、民族分裂、宗教极端活动实行行为与煽动、资助行为的刑事责任门槛，以及未达犯罪标准时本条无内置行政罚则的衔接边界。
- 第63条：境外组织和个人针对中华人民共和国实施破坏民族团结进步、制造民族分裂行为的域外追责要件。
- 第64条：省、自治区、直辖市和设区的市、自治州人大及其常委会的地方性法规制定权边界。

## 建模口径与外部事实边界
- 所有法律条文均按 2026 年 3 月 12 日通过的官方公布文本（版本标识 `"2026-03-12"`）逐字引用。
- “破坏民族团结进步”“造成不良后果或者影响”“情节严重”“构成违反治安管理行为”“构成犯罪”等开放评价要件均由外部认定，第62条允许事实尚未核定，模型不代替执法或司法机关作个案事实认定。
- 回归用例统一使用匿名 `example`，公开定理仅证明可复用的全称性质与法定边界。
-/
namespace CnLaw.Semantics.Constitutional.EthnicUnity.LiabilityAndRemedies

open CnLaw
open CnLaw.LawSource (SourceText)

/-! ## 第31条第2款与第61条：网络运营者管理义务及法律责任 -/

@[legal_source] def art31p1Source : SourceText where
  provision := LawSource.Provision.fromFamily Editions.ethnicUnityFamily .enacted2026 31 "1"
  quotation := "国家支持利用互联网、大数据、人工智能等现代技术手段开展交流活动，鼓励和引导网络产品、服务的提供者制作、传播体现中华民族大团结的作品和信息，营造有利于铸牢中华民族共同体意识的和谐网络环境。任何组织和个人不得以文字、图片和音视频等方式，制作和传播含有民族仇恨、民族歧视等破坏民族团结进步内容的信息。"

@[legal_source] def art31p2Source : SourceText where
  provision := LawSource.Provision.fromFamily Editions.ethnicUnityFamily .enacted2026 31 "2"
  quotation := "网络运营者应当加强对其用户发布的信息的管理，发现含有前款规定的破坏民族团结进步内容的信息的，应当依法立即停止传输该信息，采取消除等处置措施，防止信息扩散，保存有关记录，并向有关主管部门报告。"

/-- 第31条第2款明列的网络运营者发现违法信息后的五项处置义务类别。 -/
@[legal_model, legal_non_action] inductive NetworkDisposalDuty where
  | stopTransmission
  | eliminateAndDispose
  | preventSpread
  | preserveRecords
  | reportToAuthority
  deriving DecidableEq, Repr

@[legal_model] def art31DutyList : LegalModel (List NetworkDisposalDuty) :=
  ⟨{ source := art31p2Source
     methods := [.literal]
     conclusion := "网络运营者发现前款违法信息后，负有立即停止传输、采取消除等处置措施、防止信息扩散、保存有关记录及向有关主管部门报告五项累计义务。"
     scopeNote := "仅枚举第31条第2款明列的五项法定处置环节，不替代网信等部门对具体处置技术标准的审查。"
     supporting := [⟨art31p1Source, .relatedProvision, "前款界定禁止制作和传播的破坏民族团结进步内容信息。"⟩]
     externalFacts := ["用户发布信息是否含有前款禁止内容，以及网络运营者是否实际发现。"] },
   [.stopTransmission, .eliminateAndDispose, .preventSpread, .preserveRecords, .reportToAuthority]⟩

@[legal_model] def art31DutyMapping : LegalModel.EnumerationMapping art31DutyList :=
  { entries := [
      ("立即停止传输该信息", [.stopTransmission]),
      ("采取消除等处置措施", [.eliminateAndDispose]),
      ("防止信息扩散", [.preventSpread]),
      ("保存有关记录", [.preserveRecords]),
      ("向有关主管部门报告", [.reportToAuthority])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 网络运营者对第31条第2款处置义务的履行记录。 -/
@[legal_model] structure NetworkDutyRecord where
  discoveredProhibitedContent : Bool
  stoppedTransmission : Bool
  eliminatedContent : Bool
  preventedSpread : Bool
  preservedRecords : Bool
  reportedToAuthority : Bool
  deriving DecidableEq, Repr

/-- 判定网络运营者是否完整履行第31条第2款规定的发现后处置义务；未发现违法信息时不触发该五项处置义务。 -/
@[legal_model] def networkDutyCompliant (r : NetworkDutyRecord) : Bool :=
  !r.discoveredProhibitedContent ||
    (r.stoppedTransmission && r.eliminatedContent && r.preventedSpread &&
      r.preservedRecords && r.reportedToAuthority)

@[legal_model] def art31DutyComplianceModel : LegalModel (NetworkDutyRecord → Bool) :=
  ⟨{ source := art31p2Source
     methods := [.literal, .systematic]
     conclusion := "发现含有前款禁止内容的信息后，五项处置义务为累计必履行项，缺一即构成未履行管理责任。"
     scopeNote := "仅针对发现后的五项法定处置环节；未发现情形下日常加强信息管理义务仍另受监管审查。"
     supporting := [⟨art31p1Source, .relatedProvision, "前款明示违法信息内容范围。"⟩]
     externalFacts := ["是否实际发现违法信息及各项处置措施是否依法及时完成。"] }, networkDutyCompliant⟩

/-- 全称性质：网络运营者履行第31条第2款处置义务，当且仅当未发现违法信息或五项处置措施全部完成。 -/
theorem art31_compliant_iff (r : NetworkDutyRecord) :
    networkDutyCompliant r = true ↔
      (r.discoveredProhibitedContent = false ∨
        (r.stoppedTransmission = true ∧ r.eliminatedContent = true ∧
          r.preventedSpread = true ∧ r.preservedRecords = true ∧
          r.reportedToAuthority = true)) := by
  cases r
  simp [networkDutyCompliant, and_assoc]

/-- 边界定理：发现违法信息后仅遗漏“向有关主管部门报告”一项，即构成不合规。 -/
theorem art31_omitting_report_breaches (s e p k : Bool) :
    networkDutyCompliant ⟨true, s, e, p, k, false⟩ = false := by
  simp [networkDutyCompliant]

example : art31DutyComplianceModel.expected ⟨true, true, true, true, true, true⟩ = true := by decide
example : art31DutyComplianceModel.expected ⟨true, true, true, true, true, false⟩ = false := by decide
example : art31DutyComplianceModel.expected ⟨false, false, false, false, false, false⟩ = true := by decide

@[legal_source] def art61Source : SourceText where
  provision := LawSource.Provision.fromFamily Editions.ethnicUnityFamily .enacted2026 61 "1"
  quotation := "网络运营者违反本法规定，未履行管理责任的，由网信、电信、公安、国家安全、新闻出版、广播电视等有关主管部门按照职责责令改正；拒不改正或者情节严重的，依法给予处罚。"

/-- 第61条明列的六类网络管理有关主管部门（条文另含“等有关主管部门”开放兜底）。 -/
@[legal_model, legal_non_action] inductive Art61CompetentDept where
  | cyberspace
  | telecom
  | publicSecurity
  | nationalSecurity
  | pressAndPublication
  | radioAndTV
  deriving DecidableEq, Repr

@[legal_model] def art61DeptList : LegalModel (List Art61CompetentDept) :=
  ⟨{ source := art61Source
     methods := [.literal]
     conclusion := "第61条明列网信、电信、公安、国家安全、新闻出版、广播电视六类主管部门，并以“等有关主管部门”保留其他依法负有职责的部门。"
     scopeNote := "仅枚举条文明列的六类部门，不排斥“等”字涵盖的其他法定主管部门，亦不自动分配具体个案管辖权。"
     externalFacts := ["具体执法部门对涉案网络业务的法定职责分工。"] },
   [.cyberspace, .telecom, .publicSecurity, .nationalSecurity, .pressAndPublication, .radioAndTV]⟩

@[legal_model] def art61DeptMapping : LegalModel.EnumerationMapping art61DeptList :=
  { entries := [
      ("网信", [.cyberspace]),
      ("电信", [.telecom]),
      ("公安", [.publicSecurity]),
      ("国家安全", [.nationalSecurity]),
      ("新闻出版", [.pressAndPublication]),
      ("广播电视", [.radioAndTV])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第61条网络运营者责任评估事实。 -/
@[legal_model] structure Art61Facts where
  dutyRecord : NetworkDutyRecord
  otherManagementBreach : Bool
  refusedToCorrect : Bool
  seriousCircumstances : Bool
  deriving DecidableEq, Repr

/-- 第61条责任后果。 -/
@[legal_model] structure Art61Outcome where
  orderCorrection : Bool
  imposePenalty : Bool
  deriving DecidableEq, Repr

/-- 判定网络运营者是否触发第61条责令改正及处罚：未履行第31条第2款处置义务或其他管理责任时责令改正；
拒不改正或者情节严重的，依法给予处罚（不额外要求“造成不良后果或者影响”）。 -/
@[legal_model] def evalArt61 (f : Art61Facts) : Option Art61Outcome :=
  let breached := !networkDutyCompliant f.dutyRecord || f.otherManagementBreach
  if !breached then
    none
  else
    some {
      orderCorrection := true
      imposePenalty := f.refusedToCorrect || f.seriousCircumstances
    }

@[legal_model] def art61Model : LegalModel (Art61Facts → Option Art61Outcome) :=
  ⟨{ source := art61Source
     methods := [.literal, .systematic]
     conclusion := "网络运营者未履行第31条第2款或其他管理责任时，由有关主管部门责令改正；拒不改正或者情节严重的，依法给予处罚。"
     scopeNote := "衔接第31条第2款处置义务与第61条两档责任；具体罚款幅度须另依《网络安全法》等法律法规确定。"
     supporting := [⟨art31p2Source, .relatedProvision, "第31条第2款规定网络运营者发现违法信息后的管理处置义务。"⟩]
     externalFacts := ["是否拒不改正、是否属于情节严重，以及具体处罚所援引的配套法律依据。"] }, evalArt61⟩

/-- 全称性质：第61条触发责令改正及处罚的充要条件。 -/
theorem art61_liability_iff (f : Art61Facts) :
    (∃ out, evalArt61 f = some out) ↔
      (networkDutyCompliant f.dutyRecord = false ∨ f.otherManagementBreach = true) := by
  cases f with
  | mk r other ref ser =>
    unfold evalArt61
    cases h1 : networkDutyCompliant r <;> cases other <;> simp

/-- 边界定理：情节严重时，即使不存在“拒不改正”，亦依法触发处罚档位（析取条件）。 -/
theorem art61_serious_without_refusal_punishable (r : NetworkDutyRecord)
    (hbreach : networkDutyCompliant r = false) :
    evalArt61 ⟨r, false, false, true⟩ = some ⟨true, true⟩ := by
  simp [evalArt61, hbreach]

example : art61Model.expected ⟨⟨true, true, true, true, true, false⟩, false, false, false⟩ =
    some ⟨true, false⟩ := by decide
example : art61Model.expected ⟨⟨true, true, true, true, true, false⟩, false, true, false⟩ =
    some ⟨true, true⟩ := by decide

/-! ## 第54条：公民投诉举报检举权与检察公益诉讼 -/

@[legal_source] def art54p1Source : SourceText where
  provision := LawSource.Provision.fromFamily Editions.ethnicUnityFamily .enacted2026 54 "1"
  quotation := "公民对破坏民族团结进步的行为有权进行投诉和举报，对国家机关及其工作人员不履行或者不正确履行铸牢中华民族共同体意识、促进民族团结进步法定职责的行为有权进行检举。"

@[legal_source] def art54p2Source : SourceText where
  provision := LawSource.Provision.fromFamily Editions.ethnicUnityFamily .enacted2026 54 "2"
  quotation := "违反本法规定，破坏民族团结进步，损害国家利益或者社会公共利益的，人民检察院可以依法提起公益诉讼。"

/-- 第54条第1款区分的两类公民监督渠道。 -/
@[legal_model, legal_non_action] inductive CitizenSupervisionChannel where
  | complaintAndReport
  | accusation
  deriving DecidableEq, Repr

@[legal_model] def art54ChannelList : LegalModel (List CitizenSupervisionChannel) :=
  ⟨{ source := art54p1Source
     methods := [.literal]
     conclusion := "第54条第1款按对象区分两类监督权：对破坏民族团结进步行为行使投诉和举报权，对国家机关及其工作人员履职瑕疵行使检举权。"
     scopeNote := "仅区分法定监督渠道类别，不涉及受理机关内部办理期限。"
     externalFacts := ["被监督行为属于一般破坏行为还是国家机关及其工作人员履职瑕疵。"] },
   [.complaintAndReport, .accusation]⟩

@[legal_model] def art54ChannelMapping : LegalModel.EnumerationMapping art54ChannelList :=
  { entries := [
      ("投诉和举报", [.complaintAndReport]),
      ("检举", [.accusation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第54条第1款公民监督情形输入。 -/
@[legal_model] structure Art54CitizenFacts where
  destructiveActObserved : Bool
  stateOrganDerelictionObserved : Bool
  deriving DecidableEq, Repr

/-- 根据第54条第1款返回公民依法可使用的监督渠道列表。 -/
@[legal_model] def evalArt54CitizenChannels (f : Art54CitizenFacts) : List CitizenSupervisionChannel :=
  (if f.destructiveActObserved then [.complaintAndReport] else []) ++
    (if f.stateOrganDerelictionObserved then [.accusation] else [])

@[legal_model] def art54CitizenModel : LegalModel (Art54CitizenFacts → List CitizenSupervisionChannel) :=
  ⟨{ source := art54p1Source
     methods := [.literal]
     conclusion := "破坏行为对应投诉和举报，国家机关及其工作人员不履行或不正确履行法定职责对应检举；二者同时存在时两类渠道均可并行。"
     scopeNote := "仅针对公民依本条第1款享有的监督权类型。"
     externalFacts := ["是否存在破坏民族团结进步行为或国家机关履职瑕疵。"] }, evalArt54CitizenChannels⟩

/-- 第54条第2款检察公益诉讼要件输入。 -/
@[legal_model] structure Art54PilFacts where
  violatesThisLaw : Bool
  underminesEthnicUnity : Bool
  harmsStateInterest : Bool
  harmsPublicInterest : Bool
  deriving DecidableEq, Repr

/-- 判定是否满足第54条第2款人民检察院依法提起公益诉讼的法定实体要件。 -/
@[legal_model] def evalArt54PilEligible (f : Art54PilFacts) : Bool :=
  f.violatesThisLaw && f.underminesEthnicUnity && (f.harmsStateInterest || f.harmsPublicInterest)

@[legal_model] def art54PilModel : LegalModel (Art54PilFacts → Bool) :=
  ⟨{ source := art54p2Source
     methods := [.literal]
     conclusion := "人民检察院依法提起公益诉讼须同时满足违反本法规定、破坏民族团结进步，以及损害国家利益或者社会公共利益之一。"
     scopeNote := "仅核验实体启动要件；诉前检察建议、管辖法院等程序要件另依民事诉讼法、行政诉讼法及检察公益诉讼相关规定。"
     externalFacts := ["是否构成违反本法规定、破坏民族团结进步，以及是否损害国家利益或社会公共利益。"] }, evalArt54PilEligible⟩

/-- 全称性质：第54条第2款检察公益诉讼法定实体要件的充要刻画。 -/
theorem art54_pil_eligible_iff (f : Art54PilFacts) :
    evalArt54PilEligible f = true ↔
      (f.violatesThisLaw = true ∧ f.underminesEthnicUnity = true ∧
        (f.harmsStateInterest = true ∨ f.harmsPublicInterest = true)) := by
  cases f
  simp [evalArt54PilEligible, and_assoc]

/-- 全称性质：第54条第1款两类公民监督渠道严格对应各自事实前提。 -/
theorem art54_citizen_channels_iff (f : Art54CitizenFacts) :
    (.complaintAndReport ∈ evalArt54CitizenChannels f ↔ f.destructiveActObserved = true) ∧
      (.accusation ∈ evalArt54CitizenChannels f ↔ f.stateOrganDerelictionObserved = true) := by
  cases f with
  | mk d s => cases d <;> cases s <;> decide

example : art54PilModel.expected ⟨true, true, false, true⟩ = true := by decide
example : art54PilModel.expected ⟨true, true, false, false⟩ = false := by decide

/-! ## 第57条：国家机关及其工作人员法律责任 -/

@[legal_source] def art57Source : SourceText where
  provision := LawSource.Provision.fromFamily Editions.ethnicUnityFamily .enacted2026 57 "1"
  quotation := "国家机关及其工作人员不履行或者不正确履行本法规定职责的，或者对本法第五十八条、第五十九条、第六十条、第六十一条规定的违法行为未及时予以制止并依法予以处理的，由其主管部门或者有关机关责令改正；造成不良后果或者影响的，对负有责任的领导人员和直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"

/-- 第57条第二分支明列转致的四个违法行为条款，另设辅助构造子用于刻画未明列条款（如第62、63条）的文本边界。 -/
@[legal_model, legal_non_action] inductive Art57ReferencedArticle where
  | art58
  | art59
  | art60
  | art61
  | otherArticle
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于刻画第五十七条第二分支未明列的其他条款（如第六十二条、第六十三条）的规范边界"]
  Art57ReferencedArticle.otherArticle

@[legal_model] def art57RefList : LegalModel (List Art57ReferencedArticle) :=
  ⟨{ source := art57Source
     methods := [.literal]
     conclusion := "第57条第二分支明列转致第58、59、60、61条规定的违法行为，未明列第62条、第63条。"
     scopeNote := "仅忠实反映第57条第二分支的明列条号范围；对第62、63条行为未依法处理是否构成第一分支“不履行或者不正确履行本法规定职责”，须结合具体法定职责另行判定。"
     externalFacts := ["违法行为所对应的具体条文归属。"] },
   [.art58, .art59, .art60, .art61]⟩

@[legal_model] def art57RefMapping : LegalModel.EnumerationMapping art57RefList :=
  { entries := [
      ("第五十八条", [.art58]),
      ("第五十九条", [.art59]),
      ("第六十条", [.art60]),
      ("第六十一条", [.art61])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第57条责任评估事实。 -/
@[legal_model] structure Art57Facts where
  derelictionOfDuty : Bool
  failedToStopAndHandle : Bool
  underlyingArticle : Art57ReferencedArticle
  adverseConsequenceOrImpact : Bool
  constitutesCrime : Bool
  deriving DecidableEq, Repr

/-- 第57条三档法律责任后果。 -/
@[legal_model] structure Art57Outcome where
  orderCorrection : Bool
  disciplinarySanction : Bool
  criminalLiability : Bool
  deriving DecidableEq, Repr

/-- 判定国家机关及其工作人员是否触发第57条责任及适用档位。 -/
@[legal_model] def evalArt57 (f : Art57Facts) : Option Art57Outcome :=
  let branchB := f.failedToStopAndHandle && decide (f.underlyingArticle ≠ .otherArticle)
  if !(f.derelictionOfDuty || branchB) then
    none
  else
    some {
      orderCorrection := true
      disciplinarySanction := f.adverseConsequenceOrImpact
      criminalLiability := f.constitutesCrime
    }

@[legal_model] def art57Model : LegalModel (Art57Facts → Option Art57Outcome) :=
  ⟨{ source := art57Source
     methods := [.literal, .systematic]
     conclusion := "符合第一分支（履职瑕疵）或第二分支（对第58—61条违法行为未及时制止并依法处理）即由主管部门或有关机关责令改正；造成不良后果或影响的依法给予处分；构成犯罪的依法追究刑事责任。"
     scopeNote := "不自动把未明列于第二分支的第62、63条并入第二分支；具体处分种类另依《公职人员政务处分法》等确定。"
     externalFacts := ["是否属于不履行或不正确履行职责、是否造成不良后果或者影响、是否构成犯罪。"] }, evalArt57⟩

/-- 全称性质：第57条触发责任且必含责令改正；处分严格以“造成不良后果或者影响”为条件。 -/
theorem art57_sanction_tiers (f : Art57Facts) (out : Art57Outcome)
    (h : evalArt57 f = some out) :
    out.orderCorrection = true ∧
      (out.disciplinarySanction = true ↔ f.adverseConsequenceOrImpact = true) ∧
      (out.criminalLiability = true ↔ f.constitutesCrime = true) := by
  unfold evalArt57 at h
  dsimp only at h
  split at h
  · contradiction
  · cases h
    simp

/-- 文本边界定理：仅援引第二分支且底层行为不属于第58—61条（如第62、63条）时，第二分支本身不触发第57条。 -/
theorem art57_branch_b_excludes_unlisted_articles (adv crime : Bool) :
    evalArt57 ⟨false, true, .otherArticle, adv, crime⟩ = none := by
  simp [evalArt57]

example : art57Model.expected ⟨false, true, .art58, false, false⟩ = some ⟨true, false, false⟩ := by decide
example : art57Model.expected ⟨true, false, .otherArticle, true, true⟩ = some ⟨true, true, true⟩ := by decide

/-! ## 第58条：破坏民族团结进步的一般法律责任 -/

@[legal_source] def art58Source : SourceText where
  provision := LawSource.Provision.fromFamily Editions.ethnicUnityFamily .enacted2026 58 "1"
  quotation := "任何组织和个人违反本法有关规定，破坏民族团结进步的，由县级以上人民政府有关部门按照职责及时予以制止、责令改正，并依法给予处罚。构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"

/-- 第58条责任评估事实。 -/
@[legal_model] structure Art58Facts where
  violatesThisLaw : Bool
  underminesEthnicUnity : Bool
  authorityAtLeastCountyLevel : Bool
  violatesPublicSecurityAdmin : Bool
  constitutesCrime : Bool
  deriving DecidableEq, Repr

/-- 第58条法律责任后果。 -/
@[legal_model] structure Art58Outcome where
  adminStopCorrectPunish : Bool
  publicSecurityPenalty : Bool
  criminalLiability : Bool
  deriving DecidableEq, Repr

/-- 判定第58条责任后果：违反本法规定且破坏民族团结进步时，行政制止、责令改正与处罚须由县级以上人民政府有关部门行使；
治安管理处罚与刑事责任分别按法定要件触发。 -/
@[legal_model] def evalArt58 (f : Art58Facts) : Option Art58Outcome :=
  if !(f.violatesThisLaw && f.underminesEthnicUnity) then
    none
  else
    some {
      adminStopCorrectPunish := f.authorityAtLeastCountyLevel
      publicSecurityPenalty := f.violatesPublicSecurityAdmin
      criminalLiability := f.constitutesCrime
    }

@[legal_model] def art58Model : LegalModel (Art58Facts → Option Art58Outcome) :=
  ⟨{ source := art58Source
     methods := [.literal]
     conclusion := "违反本法有关规定并破坏民族团结进步的，由县级以上人民政府有关部门及时制止、责令改正并依法处罚；另按是否构成违反治安管理行为或犯罪衔接治安管理处罚和刑事责任。"
     scopeNote := "行政处置主体明确限定为县级以上人民政府有关部门，不含乡级人民政府；本条本身不设“造成不良后果或者影响”门槛。"
     externalFacts := ["执法部门是否属于县级以上人民政府有关部门、是否构成违反治安管理行为或犯罪。"] }, evalArt58⟩

/-- 全称性质：第58条行政处置权严格限定于县级以上人民政府有关部门，治安处罚与刑责分别由对应要件决定。 -/
theorem art58_jurisdiction_and_escalation (f : Art58Facts) (out : Art58Outcome)
    (h : evalArt58 f = some out) :
    (out.adminStopCorrectPunish = true ↔ f.authorityAtLeastCountyLevel = true) ∧
      (out.publicSecurityPenalty = true ↔ f.violatesPublicSecurityAdmin = true) ∧
      (out.criminalLiability = true ↔ f.constitutesCrime = true) := by
  unfold evalArt58 at h
  split at h
  · contradiction
  · cases h
    simp

-- 行为已违反本法并破坏民族团结进步。该部门层级不足，且未构成治安违法或犯罪，三项均否不表示行为合法。
example : evalArt58 ⟨true, true, false, false, false⟩ = some ⟨false, false, false⟩ := by decide
example : art58Model.expected ⟨true, true, true, false, false⟩ = some ⟨true, false, false⟩ := by decide
example : art58Model.expected ⟨true, true, false, true, false⟩ = some ⟨false, true, false⟩ := by decide

/-! ## 第59条：以民族身份为由实施歧视的法律责任与特别法优先 -/

@[legal_source] def art59Source : SourceText where
  provision := LawSource.Provision.fromFamily Editions.ethnicUnityFamily .enacted2026 59 "1"
  quotation := "任何组织和个人以民族身份为由实施就业歧视、拒绝提供商品或者服务，或者实施法律法规禁止的其他歧视行为的，由县级以上民族工作、人力资源和社会保障、市场监管等有关部门按照职责责令改正；造成不良后果或者影响的，予以警告或者通报批评。法律法规另有处罚规定的，从其规定。"

/-- 第59条明列的以民族身份为由实施的歧视行为类型。 -/
@[legal_model, legal_non_action] inductive Art59DiscriminationKind where
  | employmentDiscrimination
  | refusalOfGoodsOrServices
  | otherProhibitedDiscrimination
  deriving DecidableEq, Repr

@[legal_model] def art59DiscriminationList : LegalModel (List Art59DiscriminationKind) :=
  ⟨{ source := art59Source
     methods := [.literal]
     conclusion := "第59条明列以民族身份为由的就业歧视、拒绝提供商品或者服务，以及法律法规禁止的其他歧视行为三类。"
     scopeNote := "须以“民族身份为由”为前提；“其他歧视行为”须有其他法律法规明文禁止依据。"
     externalFacts := ["行为是否系以民族身份为由实施，以及是否属于法律法规禁止的其他歧视行为。"] },
   [.employmentDiscrimination, .refusalOfGoodsOrServices, .otherProhibitedDiscrimination]⟩

@[legal_model] def art59DiscriminationMapping : LegalModel.EnumerationMapping art59DiscriminationList :=
  { entries := [
      ("就业歧视", [.employmentDiscrimination]),
      ("拒绝提供商品或者服务", [.refusalOfGoodsOrServices]),
      ("法律法规禁止的其他歧视行为", [.otherProhibitedDiscrimination])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第59条明列的三类县级以上主管部门（条文另含“等有关部门”开放兜底）。 -/
@[legal_model, legal_non_action] inductive Art59CompetentDept where
  | ethnicAffairs
  | humanResourcesSocialSecurity
  | marketRegulation
  deriving DecidableEq, Repr

@[legal_model] def art59DeptList : LegalModel (List Art59CompetentDept) :=
  ⟨{ source := art59Source
     methods := [.literal]
     conclusion := "第59条明列县级以上民族工作、人力资源和社会保障、市场监管三类部门，并含“等有关部门”。"
     scopeNote := "仅枚举条文明列的三类部门，且执法层级须在县级以上。"
     externalFacts := ["执法部门层级及职责范围。"] },
   [.ethnicAffairs, .humanResourcesSocialSecurity, .marketRegulation]⟩

@[legal_model] def art59DeptMapping : LegalModel.EnumerationMapping art59DeptList :=
  { entries := [
      ("民族工作", [.ethnicAffairs]),
      ("人力资源和社会保障", [.humanResourcesSocialSecurity]),
      ("市场监管", [.marketRegulation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第59条歧视责任评估事实。 -/
@[legal_model] structure Art59Facts where
  basedOnEthnicIdentity : Bool
  kind : Art59DiscriminationKind
  authorityAtLeastCountyLevel : Bool
  adverseConsequenceOrImpact : Bool
  otherLawProvidesPenalty : Bool
  deriving DecidableEq, Repr

/-- 第59条责任后果：分别记录责令改正、本条处罚和其他法律法规的处罚转致。 -/
@[legal_model] structure Art59Outcome where
  orderCorrection : Bool
  warningOrCirculatedCriticism : Bool
  deferToOtherLawPenalty : Bool
  deriving DecidableEq, Repr

/-- 第59条仅适用于以民族身份为由的歧视。县级以上有关部门按职责责令改正。
另有适用罚则时仅转致处罚，否则本条警告或通报批评还须造成不良后果或者影响。 -/
@[legal_model] def evalArt59 (f : Art59Facts) : Option Art59Outcome :=
  if !f.basedOnEthnicIdentity then
    none
  else
    some {
      orderCorrection := f.authorityAtLeastCountyLevel
      warningOrCirculatedCriticism :=
        f.authorityAtLeastCountyLevel && f.adverseConsequenceOrImpact && !f.otherLawProvidesPenalty
      deferToOtherLawPenalty := f.otherLawProvidesPenalty
    }

@[legal_model] def art59Model : LegalModel (Art59Facts → Option Art59Outcome) :=
  ⟨{ source := art59Source
     methods := [.literal, .systematic]
     conclusion := "以民族身份为由实施歧视的，由县级以上有关部门按职责责令改正。处罚另有规定的从其规定，否则造成不良后果或影响的予以警告或通报批评。"
     scopeNote := "参照行政处罚法第9、28条区分处罚与责令改正。转致仅标识处罚依据，不比较轻重，不据此推定改正程序被替代。"
     externalFacts := ["歧视事由、部门层级与职责、是否造成不良后果或影响、其他法律法规的罚则及其适用范围。"] }, evalArt59⟩

/-- 另有适用罚则时转致处罚，责令改正仍取决于有关部门的层级。 -/
theorem art59_lex_specialis_overrides (k : Art59DiscriminationKind) (lvl adv : Bool) :
    evalArt59 ⟨true, k, lvl, adv, true⟩ = some ⟨lvl, false, true⟩ := by
  simp [evalArt59]

/-- 全称性质：无其他专门罚则且属县级以上执法时，必责令改正，且警告/通报批评严格以造成不良后果或影响为要件。 -/
theorem art59_warning_iff_adverse (k : Art59DiscriminationKind) (adv : Bool) :
    evalArt59 ⟨true, k, true, adv, false⟩ = some ⟨true, adv, false⟩ := by
  simp [evalArt59]

example : art59Model.expected ⟨true, .employmentDiscrimination, true, false, false⟩ =
    some ⟨true, false, false⟩ := by decide
example : art59Model.expected ⟨false, .employmentDiscrimination, true, true, false⟩ = none := by decide

/-- 对所有歧视类型和后果，是否另有罚则均不改变有权部门的改正义务。 -/
theorem art59_correction_independent_of_penalty (k : Art59DiscriminationKind) (lvl adv other : Bool) :
    (evalArt59 ⟨true, k, lvl, adv, other⟩).map Art59Outcome.orderCorrection = some lvl := by
  rfl

example : evalArt59 ⟨true, .employmentDiscrimination, true, false, true⟩ =
    some ⟨true, false, true⟩ := by decide

example : evalArt59 ⟨true, .employmentDiscrimination, true, true, false⟩ =
    some ⟨true, true, false⟩ := by decide
example : evalArt59 ⟨true, .employmentDiscrimination, true, true, true⟩ =
    some ⟨true, false, true⟩ := by decide

/-! ## 第60条：社会组织未及时制止本单位内破坏行为的责任及不对称边界 -/

@[legal_source] def art60Source : SourceText where
  provision := LawSource.Provision.fromFamily Editions.ethnicUnityFamily .enacted2026 60 "1"
  quotation := "社会团体、企业事业组织和其他社会组织对在本单位内发生的破坏民族团结进步的行为，应当及时予以制止；未及时制止，造成不良后果或者影响的，由上级机关或者有关主管部门予以警告或者通报批评，并对直接负责的主管人员和其他直接责任人员依法追究法律责任。"

/-- 第60条明列的单位主体类别。 -/
@[legal_model, legal_non_action] inductive Art60SocialOrgKind where
  | socialGroup
  | enterpriseOrInstitution
  | otherSocialOrg
  deriving DecidableEq, Repr

@[legal_model] def art60OrgList : LegalModel (List Art60SocialOrgKind) :=
  ⟨{ source := art60Source
     methods := [.literal]
     conclusion := "第60条适用于社会团体、企业事业组织和其他社会组织三类单位主体。"
     scopeNote := "国家机关内部制止义务另见第42条第1款及第57条，不混入本条。"
     externalFacts := ["涉案单位的法定组织类型。"] },
   [.socialGroup, .enterpriseOrInstitution, .otherSocialOrg]⟩

@[legal_model] def art60OrgMapping : LegalModel.EnumerationMapping art60OrgList :=
  { entries := [
      ("社会团体", [.socialGroup]),
      ("企业事业组织", [.enterpriseOrInstitution]),
      ("其他社会组织", [.otherSocialOrg])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第60条仅复用社会团体的组织标识，制止义务及责任要件仍由本条确定。 -/
@[legal_model, legal_organization_use] def art60OrgRefs :
    CnLaw.Organization.OrganizationReferences art60OrgMapping :=
  ⟨fun
    | .socialGroup => some (.organizationType CnLaw.Semantics.Constitution.IndependentPowers.socialGroupType)
    | _ => none⟩

/-- 第60条责任评估事实。 -/
@[legal_model] structure Art60Facts where
  orgKind : Art60SocialOrgKind
  inUnitDestructiveAct : Bool
  failedToStopTimely : Bool
  adverseConsequenceOrImpact : Bool
  deriving DecidableEq, Repr

/-- 第60条责任后果。 -/
@[legal_model] structure Art60Outcome where
  warningOrCirculatedCriticism : Bool
  responsiblePersonnelLiability : Bool
  deriving DecidableEq, Repr

/-- 判定第60条责任：本条无独立的“责令改正”基础档位，仅在“未及时制止”且“造成不良后果或者影响”同时满足时
触发警告/通报批评及对直接负责的主管人员和其他直接责任人员依法追究法律责任。 -/
@[legal_model] def evalArt60 (f : Art60Facts) : Option Art60Outcome :=
  if f.inUnitDestructiveAct && f.failedToStopTimely && f.adverseConsequenceOrImpact then
    some {
      warningOrCirculatedCriticism := true
      responsiblePersonnelLiability := true
    }
  else
    none

@[legal_model] def art60Model : LegalModel (Art60Facts → Option Art60Outcome) :=
  ⟨{ source := art60Source
     methods := [.literal, .systematic]
     conclusion := "单位内发生破坏行为且未及时制止、并造成不良后果或影响的，予以警告或通报批评并追究相关责任人员法律责任；仅未及时制止但未造成不良后果或影响的，本条未规定责令改正或处罚。"
     scopeNote := "按反隐藏冲突铁律忠实保留与第57、59、61条的跨条档位差异，不擅自补加本条原文未写的“责令改正”档位。"
     externalFacts := ["行为是否发生在本单位内、是否属于未及时制止、是否造成不良后果或者影响。"] }, evalArt60⟩

/-- 全称性质：第60条责任触发的充要条件。 -/
theorem art60_liability_iff (f : Art60Facts) :
    (evalArt60 f = some ⟨true, true⟩) ↔
      (f.inUnitDestructiveAct = true ∧ f.failedToStopTimely = true ∧
        f.adverseConsequenceOrImpact = true) := by
  cases f with
  | mk k act fail adv =>
    cases act <;> cases fail <;> cases adv <;> simp [evalArt60]

/-- 跨条不对称边界定理：即使单位对本单位内破坏行为未及时制止，只要未造成不良后果或影响，第60条不触发任何处分。 -/
theorem art60_no_adverse_consequence_no_sanction (k : Art60SocialOrgKind) :
    evalArt60 ⟨k, true, true, false⟩ = none := by
  simp [evalArt60]

example : art60Model.expected ⟨.enterpriseOrInstitution, true, true, true⟩ =
    some ⟨true, true⟩ := by decide
example : art60Model.expected ⟨.socialGroup, true, true, false⟩ = none := by decide

/-! ## 第62条：暴恐、民族分裂、宗教极端活动刑事责任及非罪衔接边界 -/

@[legal_source] def art62p1Source : SourceText where
  provision := LawSource.Provision.fromFamily Editions.ethnicUnityFamily .enacted2026 62 "1"
  quotation := "组织、策划、实施暴力恐怖活动、民族分裂活动或者宗教极端活动，构成犯罪的，依法追究刑事责任。"

@[legal_source] def art62p2Source : SourceText where
  provision := LawSource.Provision.fromFamily Editions.ethnicUnityFamily .enacted2026 62 "2"
  quotation := "煽动或者资助实施前款行为，构成犯罪的，依法追究刑事责任。"

/-- 第62条第1款明列的三类严重违法犯罪活动类别。 -/
@[legal_model, legal_non_action] inductive Art62ActivityKind where
  | violentTerrorism
  | ethnicSeparatism
  | religiousExtremism
  deriving DecidableEq, Repr

@[legal_model] def art62ActivityList : LegalModel (List Art62ActivityKind) :=
  ⟨{ source := art62p1Source
     methods := [.literal]
     conclusion := "第62条第1款明列暴力恐怖活动、民族分裂活动、宗教极端活动三类。"
     scopeNote := "仅枚举活动类别，构成犯罪的定罪量刑标准另依《刑法》及《反恐怖主义法》确定。"
     externalFacts := ["涉案活动的定性。"] },
   [.violentTerrorism, .ethnicSeparatism, .religiousExtremism]⟩

@[legal_model] def art62ActivityMapping : LegalModel.EnumerationMapping art62ActivityList :=
  { entries := [
      ("暴力恐怖活动", [.violentTerrorism]),
      ("民族分裂活动", [.ethnicSeparatism]),
      ("宗教极端活动", [.religiousExtremism])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model, legal_action] inductive Art62P1Conduct where
  | organize | plan | implement
  deriving DecidableEq, Repr

@[legal_model] def art62P1ConductList : LegalModel (List Art62P1Conduct) :=
  ⟨{ source := art62p1Source
     methods := [.literal]
     conclusion := "第62条第1款列举的行为方式为组织、策划、实施，对象为三类活动。"
     scopeNote := "仅列举本款行为方式，不据此认定犯罪。"
     externalFacts := ["行为人的参与方式。"] },
   [.organize, .plan, .implement]⟩

@[legal_model] def art62P1ConductMapping : LegalModel.EnumerationMapping art62P1ConductList :=
  { entries := [("组织", [.organize]), ("策划", [.plan]), ("实施", [.implement])] }

/-- 共享动作仅供分类，具体行为及其对象仍按本款判断。 -/
@[legal_model] def art62P1ConductActionAdapter :
    LegalModel (Art62P1Conduct → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨art62P1ConductList.reading, fun
    | .organize => [.organize]
    | .plan => [.prepare]
    | .implement => [.implement]⟩

@[legal_model, legal_action] inductive Art62P2Conduct where
  | incite | finance
  deriving DecidableEq, Repr

@[legal_model] def art62P2ConductList : LegalModel (List Art62P2Conduct) :=
  ⟨{ source := art62p2Source
     methods := [.literal]
     conclusion := "第62条第2款列举的行为方式为煽动、资助，对象为实施前款行为。"
     scopeNote := "仅列举本款行为方式，不据此认定犯罪。"
     externalFacts := ["行为人的参与方式。"] },
   [.incite, .finance]⟩

@[legal_model] def art62P2ConductMapping : LegalModel.EnumerationMapping art62P2ConductList :=
  { entries := [("煽动", [.incite]), ("资助", [.finance])] }

/-- 共享动作仅供分类，具体行为及其对象仍按本款判断。 -/
@[legal_model] def art62P2ConductActionAdapter :
    LegalModel (Art62P2Conduct → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨art62P2ConductList.reading, fun
    | .incite => [.conduct]
    | .finance => [.assist]⟩

open CnLaw.Organization (FactStatus)

/-- 区分已知不属于列举范围（包括未实施）与尚未查明。 -/
@[legal_model] inductive Art62Finding (α : Type) where
  | listed (value : α)
  | other
  | undetermined
  deriving DecidableEq, Repr

/-- 第二款须查明煽动或资助所指向的行为是否为第一款的组织、策划或实施。 -/
@[legal_model] abbrev Art62ConductMode :=
  Art62Finding (Sum Art62P1Conduct (Art62P2Conduct × Art62Finding Art62P1Conduct))

@[legal_model] structure Art62Facts where
  mode : Art62ConductMode
  activity : Art62Finding Art62ActivityKind
  constitutesCrime : FactStatus
  deriving DecidableEq, Repr

/-- 已知任一要件不符即排除本条适用，不能据此推断无罪。其余要件未查明时保留未决。 -/
@[legal_model] def evalArt62CriminalLiability (f : Art62Facts) : FactStatus :=
  let conduct : FactStatus := match f.mode with
    | .listed (.inl _) | .listed (.inr (_, (.listed _))) => .established
    | .other | .listed (.inr (_, .other)) => .negated
    | .undetermined | .listed (.inr (_, .undetermined)) => .undetermined
  let activity : FactStatus := match f.activity with
    | .listed _ => .established
    | .other => .negated
    | .undetermined => .undetermined
  (conduct.and activity).and f.constitutesCrime

@[legal_model] def art62Model : LegalModel (Art62Facts → FactStatus) :=
  ⟨{ source := art62p1Source
     methods := [.literal, .systematic]
     conclusion := "组织、策划、实施三类活动，或煽动、资助实施前款行为，构成犯罪的依法追究刑事责任。未构成犯罪时本条未规定行政处罚。"
     scopeNote := "未构成犯罪时是否转致适用本法第58条或《反恐怖主义法》行政处罚，属于跨条跨法衔接问题，留待法学复核。"
     supporting := [⟨art62p2Source, .relatedProvision, "第2款要求煽动或资助指向实施前款行为。"⟩]
     externalFacts := ["行为方式、行为对象、活动类别及该行为是否构成犯罪。"] }, evalArt62CriminalLiability⟩

theorem art62_p1_criminal_iff (m : Art62P1Conduct) (a : Art62Finding Art62ActivityKind)
    (c : FactStatus) :
    evalArt62CriminalLiability ⟨.listed (.inl m), a, c⟩ = .established ↔
      (∃ k, a = .listed k) ∧ c = .established := by
  cases a <;> simp [evalArt62CriminalLiability, FactStatus.and_eq_established_iff]

theorem art62_p2_criminal_iff (m : Art62P2Conduct) (t : Art62Finding Art62P1Conduct)
    (a : Art62Finding Art62ActivityKind) (c : FactStatus) :
    evalArt62CriminalLiability ⟨.listed (.inr (m, t)), a, c⟩ = .established ↔
      (∃ x, t = .listed x) ∧ (∃ k, a = .listed k) ∧ c = .established := by
  cases t <;> cases a <;> simp [evalArt62CriminalLiability, FactStatus.and_eq_established_iff]

theorem art62_unlisted_excluded (m : Art62ConductMode) (a : Art62Finding Art62ActivityKind)
    (i : Art62P2Conduct) (c : FactStatus) :
    evalArt62CriminalLiability ⟨.other, a, c⟩ = .negated ∧
    evalArt62CriminalLiability ⟨.listed (.inr (i, .other)), a, c⟩ = .negated ∧
    evalArt62CriminalLiability ⟨m, .other, c⟩ = .negated := by
  refine ⟨rfl, rfl, ?_⟩
  cases m with
  | listed mode =>
    cases mode with
    | inl => rfl
    | inr pair => obtain ⟨_, t⟩ := pair; cases t <;> rfl
  | _ => rfl

theorem art62_crime_undetermined (m t : Art62P1Conduct) (i : Art62P2Conduct)
    (k : Art62ActivityKind) :
    evalArt62CriminalLiability ⟨.listed (.inl m), .listed k, .undetermined⟩ = .undetermined ∧
    evalArt62CriminalLiability ⟨.listed (.inr (i, (.listed t))), .listed k, .undetermined⟩ =
      .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 两款均未规定未构成犯罪时的行政处罚。 -/
theorem art62_non_criminal_no_art62_sanction (m : Art62ConductMode)
    (a : Art62Finding Art62ActivityKind) :
    evalArt62CriminalLiability ⟨m, a, .negated⟩ = .negated := by
  have h (v : FactStatus) : v.and .negated = .negated := by cases v <;> rfl
  exact h _

example : art62Model.expected ⟨.listed (.inl .plan), .listed .religiousExtremism, .established⟩ =
    .established := by decide
example : art62Model.expected ⟨.listed (.inr (.incite, (.listed .implement))),
    .listed .ethnicSeparatism, .established⟩ = .established := by decide
example : art62Model.expected ⟨.listed (.inr (.finance, (.listed .organize))),
    .listed .violentTerrorism, .negated⟩ = .negated := by decide
example : art62Model.expected ⟨.other, .listed .ethnicSeparatism, .established⟩ = .negated := by decide
example : art62Model.expected ⟨.listed (.inl .plan), .other, .established⟩ = .negated := by decide
example : art62Model.expected ⟨.listed (.inr (.finance, .other)), .listed .violentTerrorism,
    .established⟩ = .negated := by decide
example : art62Model.expected ⟨.listed (.inr (.finance, .undetermined)), .listed .violentTerrorism,
    .established⟩ = .undetermined := by decide
example : art62Model.expected ⟨.listed (.inl .implement), .listed .violentTerrorism,
    .undetermined⟩ = .undetermined := by decide

/-! ## 第63条：境外组织和个人的域外法律责任 -/

@[legal_source] def art63Source : SourceText where
  provision := LawSource.Provision.fromFamily Editions.ethnicUnityFamily .enacted2026 63 "1"
  quotation := "中华人民共和国境外的组织和个人，针对中华人民共和国实施破坏民族团结进步、制造民族分裂行为的，依法追究法律责任。"

/-- 第63条域外追责事实输入。 -/
@[legal_model] structure Art63Facts where
  isOutsidePRC : Bool
  targetedAtPRC : Bool
  underminesEthnicUnity : Bool
  createsEthnicSeparatism : Bool
  deriving DecidableEq, Repr

/-- 判定是否满足第63条域外追责的法定要件。 -/
@[legal_model] def evalArt63Extraterritorial (f : Art63Facts) : Bool :=
  f.isOutsidePRC && f.targetedAtPRC && (f.underminesEthnicUnity || f.createsEthnicSeparatism)

@[legal_model] def art63Model : LegalModel (Art63Facts → Bool) :=
  ⟨{ source := art63Source
     methods := [.literal]
     conclusion := "境外组织和个人针对中华人民共和国实施破坏民族团结进步或者制造民族分裂行为的，依法追究法律责任。"
     scopeNote := "仅判定域外追责的法定实体连接点；具体管辖、反制措施及刑事/行政责任形式另依相关法律确定。"
     externalFacts := ["主体是否位于中华人民共和国境外、行为是否针对中华人民共和国及行为性质。"] }, evalArt63Extraterritorial⟩

/-- 全称性质：第63条域外追责的充要条件。 -/
theorem art63_extraterritorial_iff (f : Art63Facts) :
    evalArt63Extraterritorial f = true ↔
      (f.isOutsidePRC = true ∧ f.targetedAtPRC = true ∧
        (f.underminesEthnicUnity = true ∨ f.createsEthnicSeparatism = true)) := by
  cases f
  simp [evalArt63Extraterritorial, and_assoc]

example : art63Model.expected ⟨true, true, false, true⟩ = true := by decide
example : art63Model.expected ⟨true, false, true, true⟩ = false := by decide

/-! ## 第64条：促进民族团结进步的地方性法规制定权 -/

@[legal_source] def art64Source : SourceText where
  provision := LawSource.Provision.fromFamily Editions.ethnicUnityFamily .enacted2026 64 "1"
  quotation := "省、自治区、直辖市和设区的市、自治州人民代表大会及其常务委员会，可以结合当地实际情况，制定促进民族团结进步的地方性法规。"

/-- 第64条明列有权制定促进民族团结进步地方性法规的地方层级，另设辅助构造子用于对比未授权层级。 -/
@[legal_model, legal_non_action] inductive Art64LegislatureTier where
  | province
  | autonomousRegion
  | municipalityDirectlyUnderCentralGovt
  | cityWithDistricts
  | autonomousPrefecture
  | otherLocalTier
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于对比第六十四条未授权的其他地方层级（如不设区的市、县级或乡级）"]
  Art64LegislatureTier.otherLocalTier

@[legal_model] def art64TierList : LegalModel (List Art64LegislatureTier) :=
  ⟨{ source := art64Source
     methods := [.literal]
     conclusion := "第64条授权省、自治区、直辖市和设区的市、自治州人大及其常委会制定促进民族团结进步的地方性法规。"
     scopeNote := "仅判定主体层级范围，不替代《立法法》关于设区的市地方性法规事项范围及报批备案程序的审查。"
     externalFacts := ["地方人大及其常委会所属行政区划层级。"] },
   [.province, .autonomousRegion, .municipalityDirectlyUnderCentralGovt,
    .cityWithDistricts, .autonomousPrefecture]⟩

@[legal_model] def art64TierMapping : LegalModel.EnumerationMapping art64TierList :=
  { entries := [
      ("省", [.province]),
      ("自治区", [.autonomousRegion]),
      ("直辖市", [.municipalityDirectlyUnderCentralGovt]),
      ("设区的市", [.cityWithDistricts]),
      ("自治州", [.autonomousPrefecture])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model, legal_non_action] inductive Art64Body where
  | peoplesCongress
  | standingCommittee
  | otherBody
  deriving DecidableEq, Repr

attribute [legal_auxiliary "对照本条未授权的机关，包括同级行政机关"] Art64Body.otherBody

@[legal_model] def art64BodyList : LegalModel (List Art64Body) :=
  ⟨{ source := art64Source
     methods := [.literal]
     conclusion := "本条授权人民代表大会及其常务委员会。"
     scopeNote := "机关类型与所属地方层级须同时符合本条规定。"
     externalFacts := ["制定机关的类型。"] }, [.peoplesCongress, .standingCommittee]⟩

@[legal_model] def art64BodyMapping : LegalModel.EnumerationMapping art64BodyList :=
  { entries := [("人民代表大会", [.peoplesCongress]), ("常务委员会", [.standingCommittee])] }

@[legal_model] def evalArt64MayEnactLocalReg (tier : Art64LegislatureTier) (body : Art64Body) : Bool :=
  decide (tier ≠ .otherLocalTier) && decide (body = .peoplesCongress ∨ body = .standingCommittee)

@[legal_model] def art64Model : LegalModel (Art64LegislatureTier → Art64Body → Bool) :=
  ⟨{ source := art64Source
     methods := [.literal]
     conclusion := "省、自治区、直辖市和设区的市、自治州人大及其常委会可以制定促进民族团结进步的地方性法规。"
     scopeNote := "不涉及自治县依照宪法和民族区域自治法制定自治条例和单行条例的另行授权。"
     externalFacts := ["机关类型及所属行政区划层级。"] }, evalArt64MayEnactLocalReg⟩

theorem art64_legislative_competence_iff (tier : Art64LegislatureTier) (body : Art64Body) :
    evalArt64MayEnactLocalReg tier body = true ↔
      tier ≠ .otherLocalTier ∧ (body = .peoplesCongress ∨ body = .standingCommittee) := by
  simp [evalArt64MayEnactLocalReg]

example : art64Model.expected .autonomousPrefecture .peoplesCongress = true := by decide
example : art64Model.expected .province .standingCommittee = true := by decide
example : art64Model.expected .otherLocalTier .peoplesCongress = false := by decide
-- 同级人民政府属于其他机关。
example : art64Model.expected .province .otherBody = false := by decide

/-! ## 责任分句的原文与判定结果

按原文顺序读取已核定的事实与相应后果。各条沿用原判定函数的适用范围，
未触发时保留 none。警告或通报批评作为一个选择性后果，不推定两者并处。 -/

@[legal_model, legal_non_action] inductive Art57ClauseTerm where
  | adverse | discipline | crime | criminalLiability
  deriving DecidableEq, Repr

@[legal_model] def art57ClauseTerms : LegalModel (List Art57ClauseTerm) :=
  ⟨art57Model.reading, [.adverse, .discipline, .crime, .criminalLiability]⟩

@[legal_model] def art57ClauseMapping : LegalModel.EnumerationMapping art57ClauseTerms :=
  { entries := [
      ("造成不良后果或者影响的", [.adverse]),
      ("对负有责任的领导人员和直接责任人员依法给予处分", [.discipline]),
      ("构成犯罪的", [.crime]),
      ("依法追究刑事责任", [.criminalLiability])] }

@[legal_model] def art57ClauseValues (f : Art57Facts) : Option (List Bool) :=
  (evalArt57 f).map fun out =>
    (art57ClauseMapping.entries.flatMap Prod.snd).map fun
      | .adverse => f.adverseConsequenceOrImpact
      | .discipline => out.disciplinarySanction
      | .crime => f.constitutesCrime
      | .criminalLiability => out.criminalLiability

@[legal_model] def art57ClauseModel : LegalModel (Art57Facts → Option (List Bool)) :=
  ⟨art57Model.reading, art57ClauseValues⟩

theorem art57_clause_values (f : Art57Facts) (out : Art57Outcome)
    (h : evalArt57 f = some out) :
    art57ClauseValues f =
      some [f.adverseConsequenceOrImpact, f.adverseConsequenceOrImpact,
              f.constitutesCrime, f.constitutesCrime] := by
  unfold art57ClauseValues
  rw [h]
  unfold evalArt57 at h
  dsimp only at h
  split at h <;> try contradiction
  cases h
  rfl

@[legal_model, legal_non_action] inductive Art59ClauseTerm where
  | adverse | warningOrCriticism | otherPenalty | referral
  deriving DecidableEq, Repr

@[legal_model] def art59ClauseTerms : LegalModel (List Art59ClauseTerm) :=
  ⟨art59Model.reading, [.adverse, .warningOrCriticism, .otherPenalty, .referral]⟩

@[legal_model] def art59ClauseMapping : LegalModel.EnumerationMapping art59ClauseTerms :=
  { entries := [
      ("造成不良后果或者影响的", [.adverse]),
      ("予以警告或者通报批评", [.warningOrCriticism]),
      ("法律法规另有处罚规定的", [.otherPenalty]),
      ("从其规定", [.referral])] }

@[legal_model] def art59ClauseValues (f : Art59Facts) : Option (List Bool) :=
  (evalArt59 f).map fun out =>
    (art59ClauseMapping.entries.flatMap Prod.snd).map fun
      | .adverse => f.adverseConsequenceOrImpact
      | .warningOrCriticism => out.warningOrCirculatedCriticism
      | .otherPenalty => f.otherLawProvidesPenalty
      | .referral => out.deferToOtherLawPenalty

@[legal_model] def art59ClauseModel : LegalModel (Art59Facts → Option (List Bool)) :=
  ⟨art59Model.reading, art59ClauseValues⟩

theorem art59_clause_values (f : Art59Facts) (out : Art59Outcome)
    (h : evalArt59 f = some out) :
    art59ClauseValues f =
      some [f.adverseConsequenceOrImpact,
              f.authorityAtLeastCountyLevel && f.adverseConsequenceOrImpact && !f.otherLawProvidesPenalty,
              f.otherLawProvidesPenalty, f.otherLawProvidesPenalty] := by
  unfold art59ClauseValues
  rw [h]
  unfold evalArt59 at h

  split at h <;> try contradiction
  cases h
  rfl

@[legal_model, legal_non_action] inductive Art60ClauseTerm where
  | failure | adverse | warningOrCriticism | personnelLiability
  deriving DecidableEq, Repr

@[legal_model] def art60ClauseTerms : LegalModel (List Art60ClauseTerm) :=
  ⟨art60Model.reading, [.failure, .adverse, .warningOrCriticism, .personnelLiability]⟩

@[legal_model] def art60ClauseMapping : LegalModel.EnumerationMapping art60ClauseTerms :=
  { entries := [
      ("未及时制止", [.failure]),
      ("造成不良后果或者影响的", [.adverse]),
      ("由上级机关或者有关主管部门予以警告或者通报批评", [.warningOrCriticism]),
      ("并对直接负责的主管人员和其他直接责任人员依法追究法律责任", [.personnelLiability])] }

@[legal_model] def art60ClauseValues (f : Art60Facts) : Option (List Bool) :=
  (evalArt60 f).map fun out =>
    (art60ClauseMapping.entries.flatMap Prod.snd).map fun
      | .failure => f.failedToStopTimely
      | .adverse => f.adverseConsequenceOrImpact
      | .warningOrCriticism => out.warningOrCirculatedCriticism
      | .personnelLiability => out.responsiblePersonnelLiability

@[legal_model] def art60ClauseModel : LegalModel (Art60Facts → Option (List Bool)) :=
  ⟨art60Model.reading, art60ClauseValues⟩

theorem art60_clause_values (f : Art60Facts) (out : Art60Outcome)
    (h : evalArt60 f = some out) :
    art60ClauseValues f =
      some [f.failedToStopTimely, f.adverseConsequenceOrImpact, true, true] := by
  unfold art60ClauseValues
  rw [h]
  unfold evalArt60 at h

  split at h <;> try contradiction
  cases h
  rfl

@[legal_model, legal_non_action] inductive Art61ClauseTerm where
  | refusal | seriousness | penalty
  deriving DecidableEq, Repr

@[legal_model] def art61ClauseTerms : LegalModel (List Art61ClauseTerm) :=
  ⟨art61Model.reading, [.refusal, .seriousness, .penalty]⟩

@[legal_model] def art61ClauseMapping : LegalModel.EnumerationMapping art61ClauseTerms :=
  { entries := [
      ("拒不改正", [.refusal]),
      ("情节严重的", [.seriousness]),
      ("依法给予处罚", [.penalty])] }

@[legal_model] def art61ClauseValues (f : Art61Facts) : Option (List Bool) :=
  (evalArt61 f).map fun out =>
    (art61ClauseMapping.entries.flatMap Prod.snd).map fun
      | .refusal => f.refusedToCorrect
      | .seriousness => f.seriousCircumstances
      | .penalty => out.imposePenalty

@[legal_model] def art61ClauseModel : LegalModel (Art61Facts → Option (List Bool)) :=
  ⟨art61Model.reading, art61ClauseValues⟩

theorem art61_clause_values (f : Art61Facts) (out : Art61Outcome)
    (h : evalArt61 f = some out) :
    art61ClauseValues f =
      some [f.refusedToCorrect, f.seriousCircumstances,
              f.refusedToCorrect || f.seriousCircumstances] := by
  unfold art61ClauseValues
  rw [h]
  unfold evalArt61 at h
  dsimp only at h
  split at h <;> try contradiction
  cases h
  rfl

example : art57ClauseModel.expected ⟨true, false, .otherArticle, false, true⟩ =
    some [false, false, true, true] := by decide

example : art59ClauseModel.expected ⟨true, .employmentDiscrimination, true, true, true⟩ =
    some [true, false, true, true] := by decide

example : art60ClauseModel.expected ⟨.socialGroup, true, true, true⟩ =
    some [true, true, true, true] := by decide

example : art61ClauseModel.expected ⟨⟨true, true, true, true, true, false⟩, false, false, true⟩ =
    some [false, true, true] := by decide

end CnLaw.Semantics.Constitutional.EthnicUnity.LiabilityAndRemedies
