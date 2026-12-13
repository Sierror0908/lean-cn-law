import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDecisions
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilFunctions

/-!
# 国务院的审查、区划、局部紧急状态与行政人事（第89条第13—17项）

第13、14项区分两类文件改变撤销权限，第15项区划与建置，第16项各版名称及地域限制，第17项编制和依法行政人事。
不适当、地域、适用依据及人员身份须另核；第18项的个别授权另由相关模型处理。

## 明列文件和行政层级的区别
第89条第13、14项均可改变或撤销不适当文件，但部委文件与地方行政机关文件的类型不同。
第15项仅明列省级单位区域划分、其他所列单位的建置及区域划分；不能将省级建置纳入本项。
第16项1982为戒严、2004和2018为依法决定部分地区紧急状态；历史名称变化不等于自动获得现实授权。
第17项编制审定及依法任免、培训、考核、奖惩行政人员分列；真实身份和具体法律依据仍须查证。
模型是本条授权条件范围的抽象核验，非现实治理措施的合法性或操作指导。
-/

namespace CnLaw.Semantics.Constitution.CouncilAdministration

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第89条第13、14项：改变与撤销权限 -/

/-- 文件发布机关区分国务院各部、各委员会与地方各级国家行政机关，两个条款对象不能交叉。 -/
@[legal_model, legal_non_action] inductive Issuer where | ministry | commission | localAdministrativeOrgan deriving DecidableEq

/-- 第89条第13、14项列举的文件种类，须与相应发布机关匹配。 -/
@[legal_model, legal_non_action] inductive Instrument where | order | instruction | rule | decision deriving DecidableEq

/-- 改变与撤销是明列动作；实际对象不适当须先依法认定。 -/
@[legal_model, legal_action] inductive ReviewAction where | alter | revoke deriving DecidableEq

/-- 改变和撤销均以该发布机关的同一文件被认定为不适当为条件。
第13、14项都有改变或撤销动作，但须按发布机关和文件类型匹配，并核定文件不适当；未知不适当事实不自动成立。 -/
@[legal_model] def review (actor : OrgId) (_ : ReviewAction) (issuer : Issuer) (document : Instrument)
    (inappropriate : FactStatus) : FactStatus :=
  let listed := match issuer with
    | .ministry | .commission => [Instrument.order,.instruction,.rule].contains document
    | .localAdministrativeOrgan => [Instrument.decision,.order].contains document
  (FactStatus.ofBool (actor == stateCouncilOrgId && listed)).and inappropriate

@[legal_source] def source2018Art89p1Item13 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十三）改变或者撤销各部、各委员会发布的不适当的命令、指示和规章；"

@[legal_source] def source2018Art89p1Item14 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十四）改变或者撤销地方各级国家行政机关的不适当的决定和命令；"

@[legal_model] def administrativeReviewModelBinding : CnLaw.LegalModel (OrgId → ReviewAction → Issuer → Instrument → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art89p1Item13, methods := [.literal]
     conclusion := "国务院可改变或撤销部委不适当的命令、指示、规章，或地方行政机关不适当的决定、命令。"
     scopeNote := "两项明列对象不同；不适当须依法认定，而非由文件类别推断。"
     supporting := [⟨source2018Art89p1Item14,.relatedProvision,"地方行政机关的文件范围。"⟩] },
   review⟩

@[legal_model] def departmentIssuers : CnLaw.LegalModel (List Issuer) :=
  ⟨{ source := source2018Art89p1Item13, methods := [.literal]
     conclusion := "第13项明列部委发布机关。"
     scopeNote := "不同于第14项地方国家行政机关。" }, [.ministry,.commission]⟩

@[legal_model] def departmentIssuerMapping : CnLaw.LegalModel.EnumerationMapping departmentIssuers :=
  { entries := [("各部",[.ministry]), ("各委员会",[.commission])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def localIssuers : CnLaw.LegalModel (List Issuer) :=
  ⟨{ source := source2018Art89p1Item14, methods := [.literal]
     conclusion := "第14项明列地方国家行政机关。"
     scopeNote := "不据此扩大部委文件范围。" }, [.localAdministrativeOrgan]⟩

@[legal_model] def localIssuerMapping : CnLaw.LegalModel.EnumerationMapping localIssuers :=
  { entries := [("地方各级国家行政机关",[.localAdministrativeOrgan])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def departmentInstruments : CnLaw.LegalModel (List Instrument) :=
  ⟨{ source := source2018Art89p1Item13, methods := [.literal]
     conclusion := "明列部委三类文件。"
     scopeNote := "仍须有不适当的事实。" }, [.order,.instruction,.rule]⟩

@[legal_model] def departmentInstrumentMapping : CnLaw.LegalModel.EnumerationMapping departmentInstruments :=
  { entries := [("命令",[.order]), ("指示",[.instruction]), ("规章",[.rule])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def localInstruments : CnLaw.LegalModel (List Instrument) :=
  ⟨{ source := source2018Art89p1Item14, methods := [.literal]
     conclusion := "明列地方行政机关两类文件。"
     scopeNote := "仍须有不适当的事实。" }, [.decision,.order]⟩

@[legal_model] def localInstrumentMapping : CnLaw.LegalModel.EnumerationMapping localInstruments :=
  { entries := [("决定",[.decision]), ("命令",[.order])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reviewActions : CnLaw.LegalModel (List ReviewAction) :=
  CnLaw.LegalModel.mk administrativeReviewModelBinding.reading [.alter,.revoke]

@[legal_model] def reviewActionMapping : CnLaw.LegalModel.EnumerationMapping reviewActions :=
  { entries := [("改变",[.alter]), ("撤销",[.revoke])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 第89条第15项：行政区划及建置 -/

/-- 第15项区分省、自治区、直辖市与自治州、县、自治县、市等行政单位；只有后四类另列建置。 -/
@[legal_model, legal_non_action] inductive Division where
  | province | autonomousRegion | municipality | autonomousPrefecture | county | autonomousCounty | city
  deriving DecidableEq

/-- 第89条第15项分别规定区域划分和建置，不把省级区域划分扩张为其建置权限。 -/
@[legal_model, legal_action] inductive Approval where | establishment | territorialDivision deriving DecidableEq

/-- 第15项分两组列举。对省级三类单位，本项明列的是批准区域划分。
仅国务院且行为对象属于第15项相应组时判定明列权限。不能将区域划分解释为对同一单位拥有建置权。 -/
@[legal_model] def approves (actor : OrgId) (action : Approval) (unit : Division) :=
  actor == stateCouncilOrgId && (action == .territorialDivision ||
    [Division.autonomousPrefecture,.county,.autonomousCounty,.city].contains unit)

@[legal_source] def provincialDivisionBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十五）批准省、自治区、直辖市的区域划分，批准自治州、县、自治县、市的建置和区域划分；"

@[legal_model] def provincialDivisionBinding : CnLaw.LegalModel
    (List Division × (OrgId → Approval → Division → Bool)) :=
  ⟨{ source := provincialDivisionBindingSource, methods := [.literal]
     conclusion := "省级三类单位仅明列区域划分，其他四类列建置与区域划分。"
     scopeNote := "列举为区域划分对象，批准行为另分建置与区域划分；具体审批程序另查。" },
   ([Division.province,.autonomousRegion,.municipality,.autonomousPrefecture,.county,.autonomousCounty,.city].filter
     (fun d => approves stateCouncilOrgId .territorialDivision d), approves)⟩

@[legal_model] def territorialDivisions : CnLaw.LegalModel (List Division) :=
  CnLaw.LegalModel.mk provincialDivisionBinding.reading provincialDivisionBinding.expected.1

@[legal_model] def territorialDivisionMapping : CnLaw.LegalModel.EnumerationMapping territorialDivisions :=
  { entries := [("省、自治区、直辖市",[.province,.autonomousRegion,.municipality]), ("自治州、县、自治县、市",[.autonomousPrefecture,.county,.autonomousCounty,.city])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def approvalActions : CnLaw.LegalModel (List Approval) :=
  CnLaw.LegalModel.mk provincialDivisionBinding.reading [.establishment,.territorialDivision]

@[legal_model] def approvalActionMapping : CnLaw.LegalModel.EnumerationMapping approvalActions :=
  { entries := [("建置",[.establishment]), ("区域划分",[.territorialDivision])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def establishmentDivisions : CnLaw.LegalModel (List Division) :=
  ⟨{ source := ⟨provincialDivisionBindingSource.provision,
       "批准自治州、县、自治县、市的建置和区域划分；"⟩, methods := [.literal]
     conclusion := "本项只明列自治州、县、自治县、市的建置权限。"
     scopeNote := "仅建置对象，与相同条文的区域划分对象区分。" },
   provincialDivisionBinding.expected.1.filter (approves stateCouncilOrgId .establishment)⟩

@[legal_model] def establishmentDivisionMapping : CnLaw.LegalModel.EnumerationMapping establishmentDivisions :=
  { entries := [("自治州、县、自治县、市",[.autonomousPrefecture,.county,.autonomousCounty,.city])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 第89条第16项：各版本名称与地域范围 -/

@[legal_model, legal_non_action] inductive Regime where | martialLaw | emergency deriving DecidableEq

/-- 第89条第16项版本术语：1982年戒严，2004及2018年紧急状态。 -/
@[legal_model] def namedRegime : CouncilFunctions.Edition → Regime
  | ⟨.enacted1982, _⟩ => .martialLaw
  | ⟨.amended2004, _⟩ | ⟨.amended2018, _⟩ => .emergency

/-- 第16项（2004、2018文本）。地域须经核定为省、自治区、直辖市范围内的部分地区；
适用法律依据另查。1982年的戒严条文仅在 namedRegime 中作历史定位。
第16项依法决定省级行政单位范围内部分地区进入紧急状态，实际地域和适用法律须外部提供；不是认定紧急状态已经发生。 -/
@[legal_model] def emergency (actor : OrgId) (area : Option CommitteeDecisions.Area) (basis : FactStatus) :=
  FactStatus.all [.ofBool (actor == stateCouncilOrgId),
    (area.map (fun a => FactStatus.ofBool (a == .subprovincial))).getD .undetermined,basis]

/-- 复用两个机关权限地域比较的同一法源对象，不重复抄录版本原文。 -/
@[legal_source] abbrev source2018Art89p1Item16 : CnLaw.LawSource.SourceText :=
  CommitteeDecisions.subprovincialScopeSource

@[legal_source] def source1982Art89p1Item16 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","1982-12-04",⟨89,0⟩,"1"⟩
  quotation := "（十六）决定省、自治区、直辖市的范围内部分地区的戒严；"

@[legal_source] def source2004Art89p1Item16 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨89,0⟩,"1"⟩
  quotation := "（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态；"

@[legal_model] def administrativeEmergencyModelBinding : CnLaw.LegalModel ((CouncilFunctions.Edition → Regime) × (OrgId → Option CommitteeDecisions.Area → FactStatus → FactStatus)) :=
  ⟨{ source := source2018Art89p1Item16, methods := [.literal]
     conclusion := "现行条文规定国务院依法决定省级行政区范围内部分地区的紧急状态。"
     scopeNote := "地域和适用法律须核实；早期戒严仅保留名称沿革。"
     supporting := [⟨source1982Art89p1Item16,.relatedProvision,"1982年戒严表述。"⟩,⟨source2004Art89p1Item16,.relatedProvision,"2004年紧急状态表述。"⟩] },
   (namedRegime, emergency)⟩

@[legal_model] def originalRegimeBinding : CnLaw.LegalModel (Regime) :=
  ⟨{ source := source1982Art89p1Item16, methods := [.literal]
     conclusion := "1982年本项使用戒严。"
     scopeNote := "仅早期用语，不推定后来的行权条件。" },
   namedRegime .enacted1982⟩

@[legal_model] def historicRegimeBinding : CnLaw.LegalModel (Regime) :=
  ⟨{ source := source2004Art89p1Item16, methods := [.literal]
     conclusion := "2004年本项改为依法决定进入紧急状态。"
     scopeNote := "名称沿革，具体适用须按本版法律。" },
   namedRegime .amended2004⟩

@[legal_model] def originalRegimes : CnLaw.LegalModel (List Regime) :=
  CnLaw.LegalModel.mk originalRegimeBinding.reading [originalRegimeBinding.expected]

@[legal_model] def originalRegimeMapping : CnLaw.LegalModel.EnumerationMapping originalRegimes :=
  { entries := [("戒严",[.martialLaw])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicRegimes : CnLaw.LegalModel (List Regime) :=
  CnLaw.LegalModel.mk historicRegimeBinding.reading [historicRegimeBinding.expected]

@[legal_model] def historicRegimeMapping : CnLaw.LegalModel.EnumerationMapping historicRegimes :=
  { entries := [("紧急状态",[.emergency])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def currentRegimes : CnLaw.LegalModel (List Regime) :=
  CnLaw.LegalModel.mk administrativeEmergencyModelBinding.reading [namedRegime .amended2018]

@[legal_model] def currentRegimeMapping : CnLaw.LegalModel.EnumerationMapping currentRegimes :=
  { entries := [("紧急状态",[.emergency])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 第89条第17项：编制及行政人事 -/

/-- 第17项列任免、培训、考核、奖惩，均与行政人员及依法前提相联系，区别于编制审定。 -/
@[legal_model, legal_action] inductive PersonnelAction where | appoint | remove | train | assess | reward | discipline deriving DecidableEq

/-- 第17项前段的审定编制与后段的依法管理行政人员分列。
检查国务院及行政机构性质，仅核验编制审定的本条权限，不判断某编制已获批准。 -/
@[legal_model] def approvesStaffing (actor : OrgId) (administrativeInstitution : FactStatus) :=
  (FactStatus.ofBool (actor == stateCouncilOrgId)).and administrativeInstitution

/-- 第89条第17项人事管理须确定行政人员身份和适用该行为的法律依据。 -/
@[legal_model] def personnel (actor : OrgId) (action : PersonnelAction) (administrativePersonnel : FactStatus)
    (applicableBasis : PersonnelAction → FactStatus) :=
  FactStatus.all [.ofBool (actor == stateCouncilOrgId),administrativePersonnel,applicableBasis action]

@[legal_source] def source2018Art89p1Item17 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十七）审定行政机构的编制，依照法律规定任免、培训、考核和奖惩行政人员；"

@[legal_model] def staffingAndPersonnelModelBinding : CnLaw.LegalModel ((OrgId → FactStatus → FactStatus) × (OrgId → PersonnelAction → FactStatus → (PersonnelAction → FactStatus) → FactStatus)) :=
  ⟨{ source := source2018Art89p1Item17, methods := [.literal]
     conclusion := "审定行政机构编制和依法管理行政人员是分列事项。"
     scopeNote := "机构及人员身份、任免等具体依据须核实。" },
   (approvesStaffing, personnel)⟩

@[legal_model] def personnelActions : CnLaw.LegalModel (List PersonnelAction) :=
  CnLaw.LegalModel.mk staffingAndPersonnelModelBinding.reading [.appoint,.remove,.train,.assess,.reward,.discipline]

@[legal_model] def personnelActionsMapping : CnLaw.LegalModel.EnumerationMapping personnelActions :=
  { entries := [("任免",[.appoint,.remove]), ("培训",[.train]), ("考核",[.assess]), ("奖惩",[.reward,.discipline])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def reviewActionConcepts : CnLaw.LegalModel (ReviewAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk administrativeReviewModelBinding.reading
    (fun
      | .alter => [.change]
      | .revoke => [.revoke])

@[legal_model] def approvalActionConcepts : CnLaw.LegalModel (Approval → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk provincialDivisionBinding.reading
    (fun
      | .establishment => [.approve,.establish]
      | .territorialDivision => [.approve,.divide])

@[legal_model] def personnelActionConcepts : CnLaw.LegalModel (PersonnelAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk staffingAndPersonnelModelBinding.reading
    (fun
      | .appoint => [.appoint]
      | .remove => [.remove]
      | .train => [.train]
      | .assess => [.assess]
      | .reward => [.reward]
      | .discipline => [.discipline])


end CnLaw.Semantics.Constitution.CouncilAdministration
