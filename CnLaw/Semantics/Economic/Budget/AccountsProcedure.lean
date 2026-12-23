import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国预算法》决算草案与备案（2018-12-29 第二次修正并施行）
https://sjt.ln.gov.cn/sjt/sjzc/flfg/2026092410042787974/index.shtml
2026-12-22 逐款核对固定镜像 CnLawNational/N/Economic/S019/Part002.lean。

第74至77条核编制、报送、纠正权限和审计顺序，第79、81条核审查材料与备案。
每次核同一年度同一对象。首参核适用范围及证据一致性，主体不符或资料冲突均不作结论。
其余参数按 externalFacts 的顺序输入。否定只表示所查要件未满足，不推断法律责任。
-/

namespace CnLaw.Semantics.Budget.AccountsProcedure
open CnLaw CnLaw.Organization

/-- 部门草案须在年度终了后且符合国务院规定的时间。 -/
@[legal_model] def draftTiming :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 74 "1"
        "决算草案由各级政府、各部门、各单位，在每一预算年度终了后按照国务院规定的时间编制。"
     methods := [.literal]
     conclusion := "部门草案须在年度终了后且符合国务院规定的时间。"
     scopeNote := "仅查部门编制时点，不推算具体期限。"
     externalFacts := ["主体为本部门、编制在年度终了后、符合规定时间。"] },
   fun scope afterClose prescribed =>
     match scope with
     | .established => FactStatus.all [afterClose, prescribed]
     | _ => .undetermined⟩

theorem department_closing_time (s a p : FactStatus) :
    (draftTiming.expected s a p = .established ↔
      s = .established ∧ a = .established ∧ p = .established) ∧
    (draftTiming.expected s a p = .negated ↔
      s = .established ∧ (a = .negated ∨ p = .negated)) := by
  cases s <;> cases a <;> cases p <;> decide

/-- 两种分类分别达到项和款才满足编列要求。 -/
@[legal_model] def expenseDetail :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 75 "2"
        "一般公共预算支出应当按其功能分类编列到项，按其经济性质分类编列到款。"
     methods := [.literal]
     conclusion := "两种分类分别达到项和款才满足编列要求。"
     scopeNote := "仅查第2款第二句的一般公共预算支出，不查首句的对应与分列。"
     externalFacts := ["支出属于该范围、功能分类到项、经济性质分类到款。"] },
   fun scope functionalItem economicKuan =>
     match scope with
     | .established => FactStatus.all [functionalItem, economicKuan]
     | _ => .undetermined⟩

theorem accounts_dual_classification (s f e : FactStatus) :
    (expenseDetail.expected s f e = .established ↔
      s = .established ∧ f = .established ∧ e = .established) ∧
    (expenseDetail.expected s f e = .negated ↔
      s = .established ∧ (f = .negated ∨ e = .negated)) := by
  cases s <;> cases f <;> cases e <;> decide

/-- 审核所属单位草案、汇总编制及按期报审均须完成。 -/
@[legal_model] def departmentReturn :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 76 "1"
        "各部门对所属各单位的决算草案，应当审核并汇总编制本部门的决算草案，在规定的期限内报本级政府财政部门审核。"
     methods := [.literal]
     conclusion := "审核所属单位草案、汇总编制及按期报审均须完成。"
     scopeNote := "核对部门就所属单位草案履行的程序，不判断财政部门已审核。"
     externalFacts := ["部门及隶属关系、审核、汇总编制、本部门草案在规定期限内报本级政府财政部门审核。"] },
   fun scope checked consolidated timelyDelivery =>
     match scope with
     | .established => FactStatus.all [checked, consolidated, timelyDelivery]
     | _ => .undetermined⟩

theorem accounts_department_return (s c m t : FactStatus) :
    (departmentReturn.expected s c m t = .established ↔
      s = .established ∧ c = .established ∧ m = .established ∧ t = .established) ∧
    (departmentReturn.expected s c m t = .negated ↔
      s = .established ∧ (c = .negated ∨ m = .negated ∨ t = .negated)) := by
  cases s <;> cases c <;> cases m <;> cases t <;> decide

/-- 财政部门审核后发现违反法律或行政法规时有权纠正。 -/
@[legal_model] def correctionPower :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 76 "2"
        "各级政府财政部门对本级各部门决算草案审核后发现有不符合法律、行政法规规定的，有权予以纠正。"
     methods := [.literal]
     conclusion := "财政部门审核后发现违反法律或行政法规时有权纠正。"
     scopeNote := "只核本级部门决算草案，不推定纠正义务或已纠正。"
     assumptions := ["后一事实指在前一环节中或其后完成。前者已否而后者肯定，证据矛盾待核。"]
     externalFacts := ["本级政府财政部门与本级部门草案的对应关系、审核、审核后发现不符合法律或行政法规。"] },
   fun scope reviewed found =>
     match scope, reviewed, found with
     | .established, .negated, .established => .undetermined
     | .established, _, _ => FactStatus.all [reviewed, found]
     | _, _, _ => .undetermined⟩

theorem accounts_correction_power (s r f : FactStatus) :
    (correctionPower.expected s r f = .established ↔
      s = .established ∧ r = .established ∧ f = .established) ∧
    (correctionPower.expected s r f = .negated ↔
      s = .established ∧ (f = .negated ∨ (r = .negated ∧ f = .undetermined))) := by
  cases s <;> cases r <;> cases f <;> decide

/-- 本级政府审计部门完成审计须先于报本级政府审定。 -/
@[legal_model] def auditSequence :
    LegalModel (FactStatus → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 77 "2"
        "县级以上地方各级政府财政部门编制本级决算草案，经本级政府审计部门审计后，报本级政府审定，由本级政府提请本级人民代表大会常务委员会审查和批准。"
     methods := [.literal]
     conclusion := "本级政府审计部门完成审计须先于报本级政府审定。"
     scopeNote := "只比较县级以上地方财政部门已编制的本级草案的两次事件，不判后续审批。"
     assumptions := ["按同一时间轴排序，同号表示同时。缺号表示先后证据不足，不表示事件未发生。"]
     externalFacts := ["主体、层级、草案及两事件归属一致，审计完成与报审的先后序号。"] },
   fun scope audit submission =>
     match scope, audit, submission with
     | .established, some i, some j => FactStatus.ofBool (decide (i < j))
     | _, _, _ => .undetermined⟩

theorem accounts_audit_sequence (s : FactStatus) (audit submission : Option Nat) :
    auditSequence.expected s audit submission =
      match s, audit, submission with
      | .established, some i, some j => if i < j then .established else .negated
      | _, _, _ => .undetermined := by
  cases s <;> cases audit <;> cases submission <;> simp [auditSequence, FactStatus.ofBool]
  rename_i i j
  by_cases h : i < j <;> simp [h]

-- 相邻、同时、逆序和缺证分别复验。同日无法分辨先后时不能填同号。
example (i : Nat) :
    auditSequence.expected .established (some i) (some (i+1)) = .established ∧
    auditSequence.expected .established (some i) (some i) = .negated ∧
    auditSequence.expected .established (some (i+1)) (some i) = .negated ∧
    auditSequence.expected .established (some i) none = .undetermined ∧
    auditSequence.expected .undetermined (some i) (some i) = .undetermined := by
  simp [accounts_audit_sequence]

/-- 审查本级草案还须结合指定的审计工作报告。 -/
@[legal_model] def reviewReport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 79 "2"
        "县级以上各级人民代表大会常务委员会应当结合本级政府提出的上一年度预算执行和其他财政收支的审计工作报告，对本级决算草案进行审查。"
     methods := [.literal]
     conclusion := "审查本级草案还须结合指定的审计工作报告。"
     scopeNote := "仅核县级以上人大常委会的审查，不以草案已经审计替代审查时结合报告。"
     assumptions := ["后一事实指在前一环节中或其后完成。前者已否而后者肯定，证据矛盾待核。"]
     externalFacts := ["本级常委会及草案适格、进行审查、审查中结合本级政府提出的上一年度预算执行和其他财政收支的审计工作报告。"] },
   fun scope reviewed considered =>
     match scope, reviewed, considered with
     | .established, .negated, .established => .undetermined
     | .established, _, _ => FactStatus.all [reviewed, considered]
     | _, _, _ => .undetermined⟩

theorem accounts_report_considered (s r c : FactStatus) :
    (reviewReport.expected s r c = .established ↔
      s = .established ∧ r = .established ∧ c = .established) ∧
    (reviewReport.expected s r c = .negated ↔
      s = .established ∧ (c = .negated ∨ (r = .negated ∧ c = .undetermined))) := by
  cases s <;> cases r <;> cases c <;> decide

/-- 向上一级政府备案的汇总须兼含本级已批准决算和下一级上报备案的决算。 -/
@[legal_model] def upwardFiling :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 81 "1"
        "地方各级政府应当将经批准的决算及下一级政府上报备案的决算汇总，报上一级政府备案。"
     methods := [.literal]
     conclusion := "向上一级政府备案的汇总须兼含本级已批准决算和下一级上报备案的决算。"
     scopeNote := "查有下一级上报决算的地方政府，不判断无下级时的材料。"
     externalFacts := ["地方政府与下级报送事实、本级已批准决算纳入、下级报备决算纳入、汇总件报上一级政府备案。"] },
   fun scope own lower sent =>
     match scope with
     | .established => FactStatus.all [own, lower, sent]
     | _ => .undetermined⟩

theorem accounts_upward_contents (s o l t : FactStatus) :
    (upwardFiling.expected s o l t = .established ↔
      s = .established ∧ o = .established ∧ l = .established ∧ t = .established) ∧
    (upwardFiling.expected s o l t = .negated ↔
      s = .established ∧ (o = .negated ∨ l = .negated ∨ t = .negated)) := by
  cases s <;> cases o <;> cases l <;> cases t <;> decide

/-- 下一级报备决算汇总后须报本级人大常委会备案。 -/
@[legal_model] def committeeFiling :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 81 "2"
        "县级以上各级政府应当将下一级政府报送备案的决算汇总后，报本级人民代表大会常务委员会备案。"
     methods := [.literal]
     conclusion := "下一级报备决算汇总后须报本级人大常委会备案。"
     scopeNote := "县级以上政府的本级备案，不加报本级已批准决算的要件。"
     assumptions := ["后一事实指在前一环节中或其后完成。前者已否而后者肯定，证据矛盾待核。"]
     externalFacts := ["县级以上政府及下级报送事实、汇总下级报备决算、汇总后向本级常委会备案。"] },
   fun scope aggregated filedAfter =>
     match scope, aggregated, filedAfter with
     | .established, .negated, .established => .undetermined
     | .established, _, _ => FactStatus.all [aggregated, filedAfter]
     | _, _, _ => .undetermined⟩

theorem accounts_committee_filing (s a f : FactStatus) :
    (committeeFiling.expected s a f = .established ↔
      s = .established ∧ a = .established ∧ f = .established) ∧
    (committeeFiling.expected s a f = .negated ↔
      s = .established ∧ (f = .negated ∨ (a = .negated ∧ f = .undetermined))) := by
  cases s <;> cases a <;> cases f <;> decide

/-- 部门按期报审与财政部门取得纠正权可分离，反向也一样。 -/
theorem accounts_return_vs_power (finding : FactStatus) :
    departmentReturn.expected .established .established .established .established = .established ∧
    correctionPower.expected .established .established finding = finding ∧
    departmentReturn.expected .established .established .established .negated = .negated ∧
    correctionPower.expected .established .established .established = .established := by
  cases finding <;> decide

/-- 两份备案可独立完成，遗漏本级决算只影响向上备案的材料。 -/
theorem accounts_filing_independence (own filed : FactStatus) :
    upwardFiling.expected .established own .established .established = own ∧
    committeeFiling.expected .established .established filed = filed := by
  cases own <;> cases filed <;> decide

/-- 报审顺序正确，仍不能推出常委会审查时结合了审计工作报告。 -/
theorem accounts_audit_vs_report (i j : Nat) (h : i < j) (used : FactStatus) :
    auditSequence.expected .established (some i) (some j) = .established ∧
    reviewReport.expected .established .established used = used := by
  exact ⟨by simp [accounts_audit_sequence, h], by cases used <;> decide⟩

example :
    correctionPower.expected .established .negated .established = .undetermined ∧
    correctionPower.expected .established .established .negated = .negated ∧
    upwardFiling.expected .established .negated .established .established = .negated ∧
    committeeFiling.expected .established .established .established = .established := by
  decide

-- 依原文次序锁定每个模型的主引和辅引位置。
example :
    [draftTiming.reading,
     expenseDetail.reading,
     departmentReturn.reading,
     correctionPower.reading,
     auditSequence.reading,
     reviewReport.reading,
     upwardFiling.reading,
     committeeFiling.reading].map
      (fun r => ((r.source.provision.article, r.source.provision.paragraph),
        r.supporting.map fun h => (h.source.provision.article, h.source.provision.paragraph))) =
    [((74, "1"), []),
     ((75, "2"), []),
     ((76, "1"), []),
     ((76, "2"), []),
     ((77, "2"), []),
     ((79, "2"), []),
     ((81, "1"), []),
     ((81, "2"), [])] := by rfl

end CnLaw.Semantics.Budget.AccountsProcedure
