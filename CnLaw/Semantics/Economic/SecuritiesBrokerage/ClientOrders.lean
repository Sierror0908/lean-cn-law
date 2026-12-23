import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国证券法》客户资金、经纪委托与记录保存
2019 年修订，2020-03-01 施行。第 131 至 137 条的部分规则。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202111/t20211124_2544351.html

按条核查同一证券公司的一笔客户业务。主体或场景不符、未核或证据冲突时，
将相应的适用事实留待核实。各行为判断只说明是否命中所引分句，不推断责任。
最后联核未成交委托的保存地点、期限下限与成交报告义务。
-/

namespace CnLaw.Semantics.SecuritiesBrokerage.ClientOrders
open CnLaw CnLaw.Organization

@[legal_model] def custody :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 131 "1"
        "证券公司客户的交易结算资金应当存放在商业银行，以每个客户的名义单独立户管理。"
     methods := [.literal]
     conclusion := "银行存放与客户本人名下单独立户须同时满足。"
     scopeNote := "限该证券公司客户的交易结算资金。"
     externalFacts := ["证券公司及资金范围、商业银行存放、客户名下单独立户管理。"] },
   fun scope bank individual =>
     if scope = .established then bank.and individual else .undetermined⟩

theorem broker_custody_joint_test (s b i : FactStatus) :
    (custody.expected s b i = .established ↔ s = .established ∧ b = .established ∧ i = .established) ∧
    (custody.expected s b i = .negated ↔ s = .established ∧ (b = .negated ∨ i = .negated)) := by
  cases s <;> cases b <;> cases i <;> decide

@[legal_model] def orderIntake :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 132 "1"
        "证券公司办理经纪业务，应当置备统一制定的证券买卖委托书，供委托人使用。采取其他委托方式的，必须作出委托记录。"
     methods := [.literal]
     conclusion := "置备统一委托书供使用的要求不因采用其他方式消失。另查其他方式下的记录义务。"
     scopeNote := "首项为置备要求是否满足，次项为另作记录义务是否触发。"
     externalFacts := ["证券公司经纪业务、是否已置备供用、是否采取其他委托方式。"] },
   fun scope ready alternative =>
     if scope = .established then (ready, alternative) else (.undetermined, .undetermined)⟩

theorem broker_intake_scope (s r a : FactStatus) :
    (s = .established → orderIntake.expected s r a = (r, a)) ∧
    (s ≠ .established → orderIntake.expected s r a = (.undetermined, .undetermined)) := by
  cases s <;> simp [orderIntake]

example : orderIntake.expected .established .negated .established =
    (.negated, .established) := rfl

@[legal_model] def retention :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 132 "2"
        "客户的证券买卖委托，不论是否成交，其委托记录应当按照规定的期限，保存于证券公司。"
     methods := [.literal]
     conclusion := "客户证券买卖委托成立即须保存，另核是否保存在证券公司。"
     scopeNote := "输出保存义务和地点要求的满足状态，不推断已存满期限。"
     externalFacts := ["证券公司客户委托的适用范围及记录保存地点。"] },
   fun scope atFirm =>
     if scope = .established then (.established, atFirm) else (.undetermined, .undetermined)⟩

theorem broker_record_location (s l : FactStatus) :
    retention.expected s l =
      match s with
      | .established => (.established, l)
      | _ => (.undetermined, .undetermined) := by
  cases s <;> rfl

@[legal_model] def tradeReport :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 133 "1"
        "买卖成交后，应当按照规定制作买卖成交报告单交付客户。"
     methods := [.literal]
     conclusion := "已受托的证券公司在成交后才负有按规定制作报告单并交付客户的义务。"
     scopeNote := "只判该项义务的触发，不评判交易执行质量或报告履行。"
     externalFacts := ["证券公司已接受该笔委托及该笔买卖是否成交。"] },
   fun accepted filled => if accepted = .established then filled else .undetermined⟩

theorem broker_report_after_fill (a f : FactStatus) :
    (tradeReport.expected a f = .established ↔ a = .established ∧ f = .established) ∧
    (tradeReport.expected a f = .negated ↔ a = .established ∧ f = .negated) := by
  cases a <;> cases f <;> decide

@[legal_model] def nameLending :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 134 "2"
        "证券公司不得允许他人以证券公司的名义直接参与证券的集中交易。"
     methods := [.literal]
     conclusion := "允许他人以公司名义参与和参与方式为直接集中交易须同时具备。"
     scopeNote := "查允许行为，无须等待实际成交。"
     externalFacts := ["证券公司身份、允许他人以本公司名义参与的事实及获准参与的方式。"] },
   fun firm permission direct =>
     if firm = .established then permission.and direct else .undetermined⟩

theorem broker_name_direct_access (s p d : FactStatus) :
    (nameLending.expected s p d = .established ↔ s = .established ∧ p = .established ∧ d = .established) ∧
    (nameLending.expected s p d = .negated ↔ s = .established ∧ (p = .negated ∨ d = .negated)) := by
  cases s <;> cases p <;> cases d <;> decide

/-- 客户证券买卖承诺的标的，区分收益与损失赔偿。 -/
@[legal_model, legal_non_action] inductive PromiseObject where
  | returnOnTrade
  | lossCompensation
  deriving DecidableEq, Repr

@[legal_model] def promiseObjects :
    LegalModel (List PromiseObject) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 135 "1"
        "证券公司不得对客户证券买卖的收益或者赔偿证券买卖的损失作出承诺。"
     methods := [.literal]
     conclusion := "收益与赔偿损失分别属于禁止承诺的标的。"
     scopeNote := "限证券公司对客户证券买卖所作承诺。"
     externalFacts := ["核定承诺内容。"] },
   [.returnOnTrade, .lossCompensation]⟩

@[legal_model] def promiseTerms : LegalModel.EnumerationMapping promiseObjects :=
  { entries := [("收益", [.returnOnTrade]), ("赔偿证券买卖的损失", [.lossCompensation])] }

@[legal_model] def promiseBan :
    LegalModel (FactStatus → (PromiseObject → FactStatus) → FactStatus) :=
  ⟨{ promiseObjects.reading with
     conclusion := "任一承诺足以命中禁令，无须实际发生收益或亏损。"
     externalFacts := ["证券公司及客户交易范围、两类承诺分别是否作出。"] },
   fun scope promised =>
     if scope = .established then
       promiseObjects.expected.foldl (fun acc obj => acc.or (promised obj)) .negated
     else .undetermined⟩

theorem broker_promise_either (s : FactStatus) (p : PromiseObject → FactStatus) :
    (promiseBan.expected s p = .established ↔ s = .established ∧
      (p .returnOnTrade = .established ∨ p .lossCompensation = .established)) ∧
    (promiseBan.expected s p = .negated ↔ s = .established ∧
      p .returnOnTrade = .negated ∧ p .lossCompensation = .negated) := by
  change ((if s = .established then
    (FactStatus.negated.or (p .returnOnTrade)).or (p .lossCompensation)
    else FactStatus.undetermined) = _ ↔ _) ∧
    ((if s = .established then
    (FactStatus.negated.or (p .returnOnTrade)).or (p .lossCompensation)
    else FactStatus.undetermined) = _ ↔ _)
  cases s <;> cases p .returnOnTrade <;> cases p .lossCompensation <;> decide

@[legal_model] def privateOrder :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 136 "2"
        "证券公司的从业人员不得私下接受客户委托买卖证券。"
     methods := [.literal]
     conclusion := "私下方式和接受客户证券买卖委托须并存，成交并非要件。"
     scopeNote := "仅判断从业人员禁令，不判公司责任。"
     externalFacts := ["证券公司从业人员身份、所查接洽是否私下进行、是否接受客户买卖证券委托。"] },
   fun staff privateContact accepted =>
     if staff = .established then privateContact.and accepted else .undetermined⟩

theorem broker_employee_private_order (s p a : FactStatus) :
    (privateOrder.expected s p a = .established ↔ s = .established ∧ p = .established ∧ a = .established) ∧
    (privateOrder.expected s p a = .negated ↔ s = .established ∧ (p = .negated ∨ a = .negated)) := by
  cases s <;> cases p <;> cases a <;> decide

/-- 只取义务分量时，不对保存地点或委托书置备情况作事实认定。 -/
@[legal_auxiliary "联核时未调查的履行证据"]
private def unexaminedEvidence : FactStatus := .undetermined

example (other : FactStatus) :
    (retention.expected .established unexaminedEvidence).2 = .undetermined ∧
    (orderIntake.expected .established unexaminedEvidence other).1 = .undetermined := ⟨rfl, rfl⟩

@[legal_model] def recordTerm :
    LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 137 "2"
        "证券公司应当妥善保存客户开户资料、委托记录、交易记录和与内部管理、业务经营有关的各项信息，任何人不得隐匿、伪造、篡改或者毁损。上述信息的保存期限不得少于二十年。"
     methods := [.literal, .systematic]
     supporting := [⟨retention.reading.source, .relatedProvision, "同一笔委托不以成交为保存条件。"⟩]
     conclusion := "委托记录属于上述信息。保存安排覆盖至少二十个完整公历年才达到本款下限。"
     scopeNote := "只核委托记录的期限安排，不计算起止日期，也不认定届满即可销毁。"
     externalFacts := ["证券公司客户委托适用事实、核定的保存安排所覆盖的完整公历年数。"] },
   fun scope years =>
     if (retention.expected scope unexaminedEvidence).1 = .established then
       match years with
       | some n => FactStatus.ofBool (decide (20 ≤ n))
       | none => .undetermined
     else .undetermined⟩

theorem broker_record_floor (s : FactStatus) (n : Nat) :
    (recordTerm.expected s (some n) = .established ↔ s = .established ∧ n ≥ 20) ∧
    (recordTerm.expected s (some n) = .negated ↔ s = .established ∧ n < 20) := by
  cases s <;> by_cases h : 20 ≤ n <;>
    simp [recordTerm, retention, h, FactStatus.ofBool] <;> omega

theorem broker_term_missing (s : FactStatus) :
    recordTerm.expected s none = .undetermined := by
  cases s <;> rfl

/-- 同一笔已受托业务依次输出另作记录义务、保存义务、成交报告义务和期限下限测试。 -/
@[legal_model] def orderDuties :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat →
      FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ retention.reading with
     methods := [.literal, .systematic]
     supporting := [
       ⟨orderIntake.reading.source, .relatedProvision, "其他委托方式另须记录。"⟩,
       ⟨tradeReport.reading.source, .relatedProvision, "成交后制单交付。"⟩,
       ⟨recordTerm.reading.source, .relatedProvision, "委托记录适用最低保存期限。"⟩]
     conclusion := "委托方式决定另作记录义务，成交决定报告义务，两者均不改变保存义务和期限下限。"
     scopeNote := "联核同一证券公司已接受的客户经纪委托，不判实际履行。"
     externalFacts := ["受托业务适用范围、其他委托方式、成交、安排保存的完整公历年数。"] },
   fun scope other filled years =>
     ((orderIntake.expected scope unexaminedEvidence other).2,
      (retention.expected scope unexaminedEvidence).1,
      tradeReport.expected scope filled, recordTerm.expected scope years)⟩

theorem broker_order_outside_scope (s other filled : FactStatus) (years : Option Nat)
    (h : s ≠ .established) :
    orderDuties.expected s other filled years =
      (.undetermined, .undetermined, .undetermined, .undetermined) := by
  cases s <;> first | contradiction | rfl

theorem broker_order_unknown_term (other filled : FactStatus) :
    orderDuties.expected .established other filled none =
      (other, .established, filled, .undetermined) := rfl

/-- 只改变成交事实，另作记录和保存义务不变，期限安排单独核查。 -/
theorem broker_fill_changes_report_only (other filled : FactStatus) (years : Nat) :
    orderDuties.expected .established other filled (some years) =
      (other, .established, filled, if years < 20 then .negated else .established) := by
  by_cases h : 20 ≤ years <;>
    simp [orderDuties, orderIntake, tradeReport, retention, recordTerm, FactStatus.ofBool,
      h, show years < 20 ↔ ¬ 20 ≤ years by omega]

theorem broker_retention_neighbors (other filled : FactStatus) :
    orderDuties.expected .established other filled (some 19) =
      (other, .established, filled, .negated) ∧
    orderDuties.expected .established other filled (some 20) =
      (other, .established, filled, .established) ∧
    orderDuties.expected .established other filled (some 21) =
      (other, .established, filled, .established) := by
  exact ⟨rfl, rfl, rfl⟩

example : orderDuties.expected .established .established .negated (some 19) =
    (.established, .established, .negated, .negated) := rfl

-- 按正文次序固定主引及辅引位置。
example :
    let position := fun (src : LawSource.SourceText) =>
      (src.provision.article, src.provision.paragraph)
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (position r.source, r.supporting.map fun x => position x.source)
    [positions custody.reading,
     positions orderIntake.reading,
     positions retention.reading,
     positions orderDuties.reading,
     positions tradeReport.reading,
     positions nameLending.reading,
     positions promiseObjects.reading,
     positions promiseBan.reading,
     positions privateOrder.reading,
     positions recordTerm.reading] =
    [((131, "1"), []),
     ((132, "1"), []),
     ((132, "2"), []),
     ((132, "2"), [(132, "1"), (133, "1"), (137, "2")]),
     ((133, "1"), []),
     ((134, "2"), []),
     ((135, "1"), []),
     ((135, "1"), []),
     ((136, "2"), []),
     ((137, "2"), [(132, "2")])] := by rfl

/-- 核实保存义务与实际未履行。履行输入同时涵盖地点和规定期限。 -/
@[legal_model] def keepOrder : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 132 "2"
       "其委托记录应当按照规定的期限，保存于证券公司。"
     methods := [.literal]
     conclusion := "沿用本款的保存义务，按规定期限和保存地点核对实际履行。"
     assumptions := ["义务成立时，履行事实取反即为未履行状态。义务未确认时，两项均待核。"]
     scopeNote := "只查同一笔客户委托的实际保存，不以拟定年限推断履行。"
     externalFacts := ["客户委托适用范围、是否已按规定期限保存在该证券公司。"] },
   fun scope kept =>
     let duty := (retention.expected scope unexaminedEvidence).1
     (duty, if duty = .established then kept.not else .undetermined)⟩

theorem broker_retention_compliance (s k : FactStatus) :
    keepOrder.expected s k =
      (if s = .established then .established else .undetermined,
       if s = .established ∧ k = .negated then .established
       else if s = .established ∧ k = .established then .negated else .undetermined) := by
  cases s <;> cases k <;> rfl

example : keepOrder.expected .established .negated = (.established, .established) := rfl
example : keepOrder.expected .established .established = (.established, .negated) := rfl

/-- 分别判断报告义务和手续缺失。保存义务仍由 retention 独立判断。 -/
@[legal_model] def reportPerformance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ tradeReport.reading with
     conclusion := "成交后须按规定制作并交付，任一步明确缺失即未完整履行。"
     scopeNote := "仅核本笔报告，不推断交易执行质量或迟延。"
     assumptions := ["未成交却有肯定的制单或交付证据时，两项均待核。交付不证明制作合规。"]
     externalFacts := ["证券公司已受托、成交、按规定制作报告单、交付客户。"] },
   fun scope filled made sent =>
     let duty := tradeReport.expected scope filled
     if scope ≠ .established ∨ (duty = .negated ∧ (made = .established ∨ sent = .established))
     then (.undetermined, .undetermined)
     else (duty, duty.and (FactStatus.not (made.and sent)))⟩

theorem broker_report_performance (s f m d : FactStatus) :
    reportPerformance.expected s f m d =
      if s = .established then
        (if f = .negated ∧ (m = .established ∨ d = .established) then .undetermined else f,
         if f = .established ∧ (m = .negated ∨ d = .negated) then .established
         else if (f = .negated ∧ m ≠ .established ∧ d ≠ .established) ∨
                 (f ≠ .negated ∧ m = .established ∧ d = .established)
              then .negated else .undetermined)
      else (.undetermined, .undetermined) := by
  cases s <;> cases f <;> cases m <;> cases d <;> decide

example : reportPerformance.expected .established .negated .undetermined .established =
    (.undetermined, .undetermined) := rfl
example : reportPerformance.expected .established .established .established .negated =
    (.established, .established) := rfl
example : reportPerformance.expected .undetermined .established .established .established =
    (.undetermined, .undetermined) := rfl

/-- 第137条第2款的保存对象。后两类分别对应内部管理、业务经营相关信息。 -/
@[legal_model, legal_non_action] inductive FileKind where
  | opening | order | transaction | management | operations
  deriving DecidableEq

@[legal_model] def preservedFiles : LegalModel (List FileKind) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 137 "2"
       "证券公司应当妥善保存客户开户资料、委托记录、交易记录和与内部管理、业务经营有关的各项信息"
     methods := [.literal]
     conclusion := "把内部管理和业务经营两个关联领域分列，同一材料可分别核查。"
     scopeNote := "只列保存对象，查询范围另核。" },
   [.opening, .order, .transaction, .management, .operations]⟩

@[legal_model] def fileMapping : LegalModel.EnumerationMapping preservedFiles where
  entries := [("客户开户资料", [.opening]), ("委托记录", [.order]), ("交易记录", [.transaction]),
              ("与内部管理、业务经营有关的各项信息", [.management, .operations])]

/-- 核对证券公司就指定材料拟定的期限是否达到最低要求。按完整公历年输入，
不从年数推断起算事件、届满日期、实际保管情况或销毁权限。 -/
@[legal_model] def fileTerm : LegalModel (FactStatus → FileKind → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 137 "2"
       "上述信息的保存期限不得少于二十年。"
     supporting := [⟨preservedFiles.reading.source, .relatedProvision, "上述信息回指同款列明的保存对象。"⟩]
     methods := [.literal, .systematic]
     conclusion := "各类材料共用同一保存年限下限。"
     scopeNote := "复用委托记录的年限比较，适用范围由本类材料单独核实，不要求另有客户委托。"
     externalFacts := ["证券公司及材料归类、拟定期限所含完整公历年数。"] },
   fun scope _ years => recordTerm.expected scope years⟩

theorem broker_file_term_status (s : FactStatus) (k : FileKind) (y : Option Nat) :
    k ∈ preservedFiles.expected ∧
    fileTerm.expected s k y =
      if s = .established then
        match y with
        | none => .undetermined
        | some n => if n < 20 then .negated else .established
      else .undetermined := by
  refine ⟨by cases k <;> decide, ?_⟩
  change recordTerm.expected s y = _
  cases y with
  | none => rw [broker_term_missing]; cases s <;> rfl
  | some n =>
    cases s <;> try rfl
    by_cases h : n < 20
    · exact ((broker_record_floor _ n).2.mpr ⟨rfl, h⟩).trans (ite_eq_left h).symm
    · exact ((broker_record_floor _ n).1.mpr ⟨rfl, Nat.le_of_not_gt h⟩).trans (ite_eq_right h).symm

example : fileTerm.expected .established .management (some 19) = .negated ∧
    fileTerm.expected .established .operations (some 20) = .established := ⟨rfl, rfl⟩

example :
    let pos := fun (src : LawSource.SourceText) => (src.provision.article, src.provision.paragraph)
    keepOrder.reading.source.quotation = "其委托记录应当按照规定的期限，保存于证券公司。" ∧
    [pos keepOrder.reading.source, pos reportPerformance.reading.source,
     pos preservedFiles.reading.source, pos fileTerm.reading.source] =
      [(132, "2"), (133, "1"), (137, "2"), (137, "2")] := ⟨rfl, rfl⟩

end CnLaw.Semantics.SecuritiesBrokerage.ClientOrders
