import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国航道法》航道通航条件影响评价
2014年12月28日通过，采用2016年7月2日修正并于当日施行的版本。
官方文本 https://jtyst.fujian.gov.cn/mzwgk/zcfg/fl/201910/t20191018_5070010.htm

依次核对第28条建设单位的义务、补正许可和两种阻却效果，第29条审核分工，
第39条第1、2款违法开工的分阶段处理。每次查询同一工程，未核定事实保留待定。
不推断工程技术事实、具体地方分工、个案裁量或第39条第3款建成后的责任。
-/
namespace CnLaw.Semantics.Waterways.Assessment
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

/-! ## 第28条 -/

@[legal_source] def scopeText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_046", "2016-07-02", ⟨28, 0⟩, "1"⟩
  quotation := "建设与航道有关的工程，建设单位应当在工程可行性研究阶段就建设项目对航道通航条件的影响作出评价，并报送有审核权的交通运输主管部门或者航道管理机构审核，但下列工程除外：（一）临河、临湖的中小河流治理工程；（二）不通航河流上建设的水工程；（三）现有水工程的水毁修复、除险加固、不涉及通航建筑物和不改变航道原通航条件的更新改造等不影响航道通航条件的工程。"

/-- 可研阶段评价并报审义务。后三项依次为各项完整的例外事实，允许重叠。 -/
@[legal_model] def assessmentDue (related bankTreatment nonNavigableWorks noImpactClass : FactStatus) :
    FactStatus :=
  related.and ((bankTreatment.or (nonNavigableWorks.or noImpactClass)).not)

@[legal_model] def assessmentBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := scopeText, methods := [.literal]
     conclusion := "建设单位建设涉航工程时，任一除外项成立即排除本款的可研阶段评价并报有权机关审核义务。"
     scopeNote := "第一项限临河、临湖的中小河流治理，第二项限不通航河流上的水工程。"
     assumptions := ["第三项整体输入，保留等字范围，不从工程名称自动认定不影响通航。"]
     externalFacts := ["工程与航道的关联及三项归类，含更新改造是否涉及通航建筑物、是否改变原通航条件。"] },
    assessmentDue⟩

theorem assessmentDue_iff (r a b c : FactStatus) :
    assessmentDue r a b c = .established ↔
      r = .established ∧ a = .negated ∧ b = .negated ∧ c = .negated := by
  cases r <;> cases a <;> cases b <;> cases c <;> decide

/-- 例外已确定时，其他例外缺证不影响排除。仅有缺证不能认定豁免。 -/
theorem exception_edges :
    assessmentDue .established .established .undetermined .undetermined = .negated ∧
    assessmentDue .established .negated .established .undetermined = .negated ∧
    assessmentDue .established .negated .negated .established = .negated ∧
    assessmentDue .established .negated .negated .undetermined = .undetermined ∧
    assessmentDue .established .negated .negated .negated = .established := by decide

@[legal_source] def revisionText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_046", "2016-07-02", ⟨28, 0⟩, "2"⟩
  quotation := "建设单位报送的航道通航条件影响评价材料不符合本法规定的，可以进行补充或者修改，重新报送审核部门审核。"

/-- 已报材料不合规时许可补充或修改后重报，不产生审核通过效果。 -/
@[legal_model] def mayResubmit (submitted deficient : FactStatus) : FactStatus :=
  submitted.and deficient

@[legal_model] def revisionBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := revisionText, methods := [.literal]
     conclusion := "可以赋予建设单位补正重报的选择，须有已报送且不合规的材料。"
     scopeNote := "仅此款许可，不判定实体审核结果。"
     externalFacts := ["建设单位报送事实及材料是否不符合本法。"] }, mayResubmit⟩

theorem mayResubmit_iff (s d : FactStatus) :
    mayResubmit s d = .established ↔ s = .established ∧ d = .established :=
  FactStatus.and_eq_established_iff s d

@[legal_source] def barText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_046", "2016-07-02", ⟨28, 0⟩, "3"⟩
  quotation := "未进行航道通航条件影响评价或者经审核部门审核认为建设项目不符合本法规定的，建设单位不得建设。政府投资项目未进行航道通航条件影响评价或者经审核部门审核认为建设项目不符合本法规定的，负责建设项目审批的部门不予批准。"

/-- due 接第一款。依次返回建设单位不得建设、审批部门不予批准的触发状态。 -/
@[legal_model] def bars (due assessed adverse government : FactStatus) : FactStatus × FactStatus :=
  let blocked := due.and (assessed.not.or adverse)
  (blocked, blocked.and government)

@[legal_model] def barsBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := barText, methods := [.literal, .systematic]
     supporting := [⟨scopeText, .relatedProvision, "第三款在第一款应评价范围内适用，避免以未评价反向取消除外。"⟩]
     conclusion := "未评价和审核认定项目不合规各自足以阻却建设，政府投资限定另一个主体的不予批准义务。"
     scopeNote := "未触发不推出准建，材料瑕疵、未出意见均不自动等于认定项目不合规。"
     externalFacts := ["第一款适用状态、是否评价、审核部门的不合规认定、政府投资属性。"] }, bars⟩

theorem bars_iff (d a f g : FactStatus) :
    ((bars d a f g).1 = .established ↔
      d = .established ∧ (a = .negated ∨ f = .established)) ∧
    ((bars d a f g).2 = .established ↔
      (bars d a f g).1 = .established ∧ g = .established) := by
  cases d <;> cases a <;> cases f <;> cases g <;> decide

theorem exempt_unassessed (r a b g : FactStatus) :
    bars (assessmentDue r a b .established) .negated .undetermined g = (.negated, .negated) := by
  cases r <;> cases a <;> cases b <;> cases g <;> decide

/-! ## 第29条 -/

@[legal_source] def authorityText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_046", "2016-07-02", ⟨29, 0⟩, "1"⟩
  quotation := "国务院或者国务院有关部门批准、核准的建设项目，以及与国务院交通运输主管部门直接管理的航道有关的建设项目的航道通航条件影响评价，由国务院交通运输主管部门审核；其他建设项目的航道通航条件影响评价，按照省、自治区、直辖市人民政府的规定由县级以上地方人民政府交通运输主管部门或者航道管理机构审核。"

/-- 对应审核的项目，分别判断国务院交通运输主管部门、依省级规定的地方机关两条路径。 -/
@[legal_model] def reviewers (centralApproval directManagement : FactStatus) : FactStatus × FactStatus :=
  let central := centralApproval.or directManagement
  (central, central.not)

@[legal_model] def reviewerBinding : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := authorityText, methods := [.literal]
     conclusion := "两类项目并列，任一成立即归国务院交通运输主管部门。其他项目须两类均排除。"
     scopeNote := "地方路径指按省级政府规定由县级以上地方政府交通运输主管部门或者航道管理机构审核，不直接指定机关。"
     externalFacts := ["国务院或国务院有关部门批准、核准事实，是否涉及国务院交通运输主管部门直接管理的航道。"] },
    reviewers⟩

theorem reviewers_iff (a b : FactStatus) :
    ((reviewers a b).1 = .established ↔ a = .established ∨ b = .established) ∧
    ((reviewers a b).2 = .established ↔ a = .negated ∧ b = .negated) ∧
    ((reviewers a b).1 = .undetermined ↔ (reviewers a b).2 = .undetermined) := by
  cases a <;> cases b <;> decide

theorem reviewer_edges :
    reviewers .negated .undetermined = (.undetermined, .undetermined) ∧
    reviewers .negated .negated = (.negated, .established) ∧
    reviewers .established .established = (.established, .negated) := by decide

/-! ## 第39条第1、2款 -/

@[legal_source] def missingText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_046", "2016-07-02", ⟨39, 0⟩, "1"⟩
  quotation := "建设单位未依法报送航道通航条件影响评价材料而开工建设的，由有审核权的交通运输主管部门或者航道管理机构责令停止建设，限期补办手续，处三万元以下的罚款；逾期不补办手续继续建设的，由有审核权的交通运输主管部门或者航道管理机构责令恢复原状，处二十万元以上五十万元以下的罚款。"

@[legal_source] def failedText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_046", "2016-07-02", ⟨39, 0⟩, "2"⟩
  quotation := "报送的航道通航条件影响评价材料未通过审核，建设单位开工建设的，由有审核权的交通运输主管部门或者航道管理机构责令停止建设、恢复原状，处二十万元以上五十万元以下的罚款。"

/-- 分别查询初次未报、逾期未补办仍继续、报送未通过即开工的法律效果。 -/
@[legal_model] inductive Measure where
  | stopAndFile
  | restore
  | stopAndRestore
  deriving DecidableEq, Repr

/-- missing 和 failed 分别表示开工时未依法报送、报送的材料未通过审核。
overdueMissing 指责令限期补办后逾期仍不补办，continuing 另行核实。 -/
@[legal_model] def triggered (m : Measure)
    (due started missing overdueMissing continuing failed : FactStatus) : FactStatus :=
  let opened := due.and started
  match m with
  | .stopAndFile => opened.and missing
  | .restore => ((opened.and missing).and overdueMissing).and continuing
  | .stopAndRestore => opened.and failed

/-- 对已触发的单项措施检验普通罚款。档位按元，拟罚金额按分，零代表不处罚款。 -/
@[legal_model] def fine (m : Measure) (fen : Nat) : Bool :=
  match m with
  | .stopAndFile => accepts (.band false 0 30000) fen
  | .restore | .stopAndRestore => accepts (.band false 200000 500000) fen

@[legal_model] def enforcementBinding :=
  LegalModel.mk
    { source := missingText, methods := [.literal, .systematic]
      supporting := [⟨failedText, .relatedProvision, "第二款同为高档罚款，另有停止建设命令，无须第一款的逾期条件。"⟩,
        ⟨scopeText, .relatedProvision, "以建设单位负有评价报送义务为适用范围。"⟩,
        ⟨authorityText, .relatedProvision, "由有审核权的交通运输主管部门或者航道管理机构作出命令并处罚款。"⟩]
      conclusion := "未依法报送即开工触发停建、限期补办及三万元以下罚款。逾期不补办且继续建设触发恢复原状及二十万至五十万元罚款。报送未通过即开工触发停建、恢复原状及同一高档罚款。"
      scopeNote := "分阶段独立查询，不合计处罚，不将审核中自动定性为未通过，不推定减免。"
      assumptions := ["按分检验正额罚款，一分是表示精度下的最小正值。"]
      externalFacts := ["应报状态、开工、未依法报送、逾期未补办、继续建设、所报材料未通过审核分别核定。"] }
    (triggered, fine)

/-- 初次命令、后续恢复原状和第二款命令分别有独立的触发条件。 -/
theorem measures_iff (d s m o c f : FactStatus) :
    (triggered .stopAndFile d s m o c f = .established ↔
      (d = .established ∧ s = .established) ∧ m = .established) ∧
    (triggered .restore d s m o c f = .established ↔
      (((d = .established ∧ s = .established) ∧ m = .established) ∧ o = .established) ∧
        c = .established) ∧
    (triggered .stopAndRestore d s m o c f = .established ↔
      (d = .established ∧ s = .established) ∧ f = .established) := by
  simp only [triggered, FactStatus.and_eq_established_iff, iff_self, and_self]

theorem enforcement_edges :
    triggered .restore .established .established .established .established .negated .negated = .negated ∧
    triggered .restore .established .established .established .negated .established .negated = .negated ∧
    triggered .restore .established .established .established .established .established .negated = .established ∧
    triggered .stopAndRestore .established .established .negated .negated .negated .undetermined = .undetermined ∧
    triggered .stopAndRestore .established .established .negated .negated .negated .established = .established := by
  decide

theorem fine_iff (m : Measure) (n : Nat) :
    fine m n = true ↔
      (m = .stopAndFile ∧ 1 ≤ n ∧ n ≤ 3000000) ∨
      ((m = .restore ∨ m = .stopAndRestore) ∧ 20000000 ≤ n ∧ n ≤ 50000000) := by
  cases m <;> simp [fine, accepts_band]

theorem fine_edges :
    fine .stopAndFile 0 = false ∧ fine .stopAndFile 1 = true ∧
    fine .stopAndFile 3000000 = true ∧ fine .stopAndFile 3000001 = false ∧
    fine .restore 19999999 = false ∧ fine .restore 20000000 = true ∧
    fine .stopAndRestore 50000000 = true ∧ fine .stopAndRestore 50000001 = false := by decide

end CnLaw.Semantics.Waterways.Assessment
