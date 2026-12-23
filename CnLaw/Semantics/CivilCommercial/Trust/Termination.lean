import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 信托终止后的财产归属、转移和清算
《中华人民共和国信托法》（2001-10-01 施行）。
https://www.nfra.gov.cn/cbircweb/download/downloadPdf?docId=879933&itemId=927&zcfg=0#page=3

第54–58条，按同一项原信托财产、同一候选归属人和同一份清算报告分别核对。
信托已否终止须依第52、53条等独立查明。受托人辞任本身不能替代终止事实。
-/

namespace CnLaw.Semantics.Trust.Termination
open CnLaw CnLaw.Organization

/-- 对一项财产依次核对文件有无规定、第一顺位有无人、第二顺位有无人。
有规定与指定的人已经查明不同。各顺位内继承关系等由外部依法查清。 -/
@[legal_model] structure Devolution where
  terminated : FactStatus
  disposition : FactStatus
  beneficiaryOrHeir : FactStatus
  settlorOrHeir : FactStatus

/-- 某一路径成立表示应据此确定归属，不表明已经交付。 -/
@[legal_model] structure Grounds where
  instrument : FactStatus
  beneficiaryLine : FactStatus
  settlorLine : FactStatus

@[legal_model] def orderOfTaking : LegalModel (Devolution → Grounds) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-04-28", 54, "1"⟩,
        "信托终止的，信托财产归属于信托文件规定的人；信托文件未规定的，按下列顺序确定归属："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_03_016", "2001-04-28", 54, "1.1"⟩, "（一）受益人或者其继承人；"⟩,
        .relatedProvision, "文件未规定时的第一顺位。"⟩,
       ⟨⟨⟨.registered "cn_03_016", "2001-04-28", 54, "1.2"⟩, "（二）委托人或者其继承人。"⟩,
        .relatedProvision, "仅当第一顺位无人时进入第二顺位。"⟩]
     conclusion := "终止后先查信托文件。有无规定未明不能径取法定顺位，第一顺位未查清不能径取第二顺位。"
     scopeNote := "只识别普通信托归属依据，不处理无效指定、继承份额或公益信托第72条的特别用途。"
     externalFacts := ["信托终止、文件有无规定、各顺位是否有适格归属人。"] },
   fun x =>
    let fallback := x.terminated.and x.disposition.not
    ⟨x.terminated.and x.disposition, fallback.and x.beneficiaryOrHeir,
      fallback.and (x.beneficiaryOrHeir.not.and x.settlorOrHeir)⟩⟩

theorem instrument_controls (b s : FactStatus) :
    let g := orderOfTaking.expected ⟨.established, .established, b, s⟩
    g.instrument = .established ∧ g.beneficiaryLine = .negated ∧ g.settlorLine = .negated := by
  exact ⟨rfl, rfl, rfl⟩

theorem settlor_last (x : Devolution) :
    (orderOfTaking.expected x).settlorLine = .established ↔
      (x.terminated = .established ∧ x.disposition = .negated) ∧
      (x.beneficiaryOrHeir = .negated ∧ x.settlorOrHeir = .established) := by
  have hn (f : FactStatus) : f.not = .established ↔ f = .negated := by cases f <;> decide
  simp only [orderOfTaking, FactStatus.and_eq_established_iff, hn]

theorem priority_exclusive (x : Devolution)
    (h : (orderOfTaking.expected x).beneficiaryLine = .established) :
    (orderOfTaking.expected x).instrument = .negated ∧
      (orderOfTaking.expected x).settlorLine = .negated := by
  simp only [orderOfTaking, FactStatus.and_eq_established_iff] at h
  have hd : x.disposition = .negated := by
    have hn (f : FactStatus) : f.not = .established → f = .negated := by cases f <;> decide
    exact hn _ h.1.2
  simp only [orderOfTaking, h.1.1, hd, h.2]
  exact ⟨rfl, rfl⟩

theorem earlier_uncertain :
    (orderOfTaking.expected ⟨.established, .negated, .undetermined, .established⟩).settlorLine =
      .undetermined ∧
    (orderOfTaking.expected ⟨.established, .undetermined, .established, .established⟩).beneficiaryLine =
      .undetermined := by decide

/-- 选中依据与实际归属人的查明分离。只核对本次依据是否成立、该人是否据此确定。 -/
@[legal_model] def transition :
    LegalModel (Devolution → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-04-28", 55, "1"⟩,
        "依照前条规定，信托财产的归属确定后，在该信托财产转移给权利归属人的过程中，信托视为存续，权利归属人视为受益人。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨orderOfTaking.reading.source, .relatedProvision, "第54条要求先核对归属依据。"⟩]
     conclusion := "按第54条确定归属后，且处于向该人转移的过程中，信托视为存续且该人视为受益人。"
     scopeNote := "输出两项法律拟制的共同触发条件。转移已完成时本条不再提供该依据。"
     externalFacts := ["归属人已按选中的依据具体确定、正在向该人转移财产。"] },
   fun x identified transferring =>
     let g := orderOfTaking.expected x
     (g.instrument.or (g.beneficiaryLine.or g.settlorLine)).and (identified.and transferring)⟩

theorem no_transfer (x : Devolution) (i : FactStatus) :
    transition.expected x i .negated = .negated := by
  have h (a : FactStatus) : a.and .negated = .negated := by cases a <;> rfl
  simp only [transition, h]

theorem recipient_needed (b s i : FactStatus) :
    transition.expected ⟨.established, .established, b, s⟩ i .established = i := by
  cases i <;> rfl

theorem statutory_transfer (s : FactStatus) :
    transition.expected ⟨.established, .negated, .established, s⟩ .established .established =
      .established := by rfl

@[legal_model] def respondent : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-04-28", 56, "1"⟩,
        "信托终止后，人民法院依据本法第十七条的规定对原信托财产进行强制执行的，以权利归属人为被执行人。"⟩
     methods := [.literal, .systematic]
     conclusion := "终止后法院依第17条执行原信托财产时，本次权利归属人是被执行人。"
     scopeNote := "只核对拟列人员。本条不创设新的执行事由，不以转移过程中的拟制为前提。"
     externalFacts := ["信托终止、法院依第17条执行该项原信托财产、候选人系该财产权利归属人。"] },
   fun ended executing recipient => ended.and (executing.and recipient)⟩

theorem respondent_iff (e x r : FactStatus) :
    respondent.expected e x r = .established ↔
      e = .established ∧ x = .established ∧ r = .established := by
  simp only [respondent, FactStatus.and_eq_established_iff]

theorem distinct_execution :
    transition.expected ⟨.established, .negated, .negated, .established⟩
      .established .established = .established ∧
    respondent.expected .established .negated .established = .negated := by decide

/-- 每次只判断一项拟采取的措施。第一项为留置本项财产，第二项为向特定相对人请求。 -/
@[legal_model] def trusteeOptions :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-04-28", 57, "1"⟩,
        "信托终止后，受托人依照本法规定行使请求给付报酬、从信托财产中获得补偿的权利时，可以留置信托财产或者对信托财产的权利归属人提出请求。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_03_016", "2001-04-28", 36, "1"⟩,
        "受托人违反信托目的处分信托财产或者因违背管理职责、处理信托事务不当致使信托财产受到损失的，在未恢复信托财产的原状或者未予赔偿前，不得请求给付报酬。"⟩, .relatedProvision, "请求报酬另受本条损失未修复时的限制。"⟩]
     conclusion := "终止后依法行使报酬或补偿请求权，可以留置信托财产，向特定人请求还须该人为权利归属人。"
     scopeNote := "仅判各路径是否可选，不推定可以重复受偿。报酬和补偿权基础分别依第35至37条等核定。"
     externalFacts := ["信托终止、受托人正依法行使报酬请求权或从信托财产中获得补偿的权利、请求对象身份。"] },
   fun ended pay reimbursement recipient =>
     let basis := ended.and (pay.or reimbursement)
     (basis, basis.and recipient)⟩

theorem wrong_addressee (p : FactStatus) :
    trusteeOptions.expected .established p .established .negated =
      (.established, .negated) := by cases p <;> rfl

theorem no_underlying_right (e r : FactStatus) :
    trusteeOptions.expected e .negated .negated r = (.negated, .negated) := by cases e <;> rfl

theorem claim_needs_recipient (e p c r : FactStatus)
    (h : (trusteeOptions.expected e p c r).2 = .established) :
    e = .established ∧ r = .established := by
  simp only [trusteeOptions, FactStatus.and_eq_established_iff] at h
  exact ⟨h.1.1, h.2⟩

/-- 对同一清算报告逐项核对。无异议须由适格受益人或者权利归属人的情况独立核定。 -/
@[legal_model] structure Accounting where
  terminated : FactStatus
  reportMade : FactStatus
  listed : FactStatus
  unopposed : FactStatus
  misconduct : FactStatus

/-- 第一项为制作清算报告的义务，第二项为就当前事项解除责任。 -/
@[legal_model] def discharge : LegalModel (Accounting → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-04-28", 58, "1"⟩,
        "信托终止的，受托人应当作出处理信托事务的清算报告。受益人或者信托财产的权利归属人对清算报告无异议的，受托人就清算报告所列事项解除责任。但受托人有不正当行为的除外。"⟩
     methods := [.literal]
     conclusion := "终止即应作清算报告。仅在已作报告、事项列明、适格主体无异议且排除受托人不正当行为时，才据此解除该项责任。"
     scopeNote := "没有异议记录不当然等于无异议。多方意见分歧、公益信托特别程序及其他责任依据另核。"
     externalFacts := ["信托终止、报告制作、所查事项列入报告、受益人或者归属人无异议、受托人有无不正当行为。"] },
   fun a => (a.terminated, a.terminated.and
     (a.reportMade.and (a.listed.and (a.unopposed.and a.misconduct.not))))⟩

theorem release_iff (a : Accounting) :
    (discharge.expected a).2 = .established ↔
      a.terminated = .established ∧ a.reportMade = .established ∧ a.listed = .established ∧
      a.unopposed = .established ∧ a.misconduct = .negated := by
  have hn (f : FactStatus) : f.not = .established ↔ f = .negated := by cases f <;> decide
  simp only [discharge, FactStatus.and_eq_established_iff, hn]

theorem unlisted (o m : FactStatus) :
    discharge.expected ⟨.established, .established, .negated, o, m⟩ =
      (.established, .negated) := by rfl

theorem misconduct_defeats_release (o : FactStatus) :
    discharge.expected ⟨.established, .established, .established, o, .established⟩ =
      (.established, .negated) := by cases o <;> rfl

theorem unresolved_objections :
    discharge.expected ⟨.established, .established, .established, .undetermined, .negated⟩ =
      (.established, .undetermined) ∧
    discharge.expected ⟨.established, .established, .established, .established, .negated⟩ =
      (.established, .established) := by decide

/-! ## 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive TerminationClause where
  | art54p1DevolutionIntro
  | art54p1Item1Beneficiary
  | art54p1Item2Settlor
  | art55p1LeadCondition
  | art55p1FictionalContinuation
  | art56p1EnforcementRespondent
  | art57p1LienOrClaim
  | art58p1LiquidationReport
  | art58p1ReleaseLiability
  | art58p1MisconductProviso
  deriving DecidableEq, Repr

@[legal_model] def art54p1Model : LegalModel (List TerminationClause) :=
  orderOfTaking.reading.source.literalModel
    "信托终止的，信托财产归属于信托文件规定的人；未规定的按法定顺序确定归属。"
    "仅核对第 54 条第 1 款统领句。"
    [.art54p1DevolutionIntro]
@[legal_model] def art54p1Map : LegalModel.EnumerationMapping art54p1Model :=
  art54p1Model.mapSingleExplicit "信托终止的，信托财产归属于信托文件规定的人；信托文件未规定的，按下列顺序确定归属：" [.art54p1DevolutionIntro]
@[norm_projection] def art54p1Projection : LegalModel.EnumerationProjection art54p1Model :=
  art54p1Map.statement .effect "信托财产"
    (decode := art54p1Map.decodeExact
      "归属于信托文件规定的人；信托文件未规定的，按下列顺序确定归属：（一）受益人或者其继承人；（二）委托人或者其继承人"
      "信托终止的，信托财产归属于信托文件规定的人；信托文件未规定的，按下列顺序确定归属：")
    (prerequisites := ["信托终止"])

@[legal_model] def art54p1ItemsModel : LegalModel (List TerminationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 54 "1"
    "（一）受益人或者其继承人；\n（二）委托人或者其继承人。").literalModel
    "第 54 条第 1 款法定归属两项顺位。"
    "覆盖第 54 条第 1 款两项子目原文。"
    [.art54p1Item1Beneficiary, .art54p1Item2Settlor]
@[legal_model] def art54p1ItemsMap : LegalModel.EnumerationMapping art54p1ItemsModel :=
  art54p1ItemsModel.mapAtoms [
    ("（一）受益人或者其继承人；", .art54p1Item1Beneficiary),
    ("（二）委托人或者其继承人。", .art54p1Item2Settlor)]

@[legal_model] def art55p1LeadModel : LegalModel (List TerminationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 55 "1"
    "依照前条规定，信托财产的归属确定后，").literalModel
    "第 55 条第 1 款前提分句（依照前条规定确定归属后）。"
    "补齐上游抽取记录截断的前提分句原文。"
    [.art55p1LeadCondition]
@[legal_model] def art55p1LeadMap : LegalModel.EnumerationMapping art55p1LeadModel :=
  art55p1LeadModel.mapSingleExplicit "依照前条规定，信托财产的归属确定后" [.art55p1LeadCondition]

@[legal_model] def art55p1Model : LegalModel (List TerminationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 55 "1"
    "在该信托财产转移给权利归属人的过程中，信托视为存续，权利归属人视为受益人。").literalModel
    "在信托财产转移给权利归属人的过程中，信托视为存续，权利归属人视为受益人。"
    "仅核对第 55 条第 1 款拟制分句。"
    [.art55p1FictionalContinuation]
@[legal_model] def art55p1Map : LegalModel.EnumerationMapping art55p1Model :=
  art55p1Model.mapSingleExplicit "在该信托财产转移给权利归属人的过程中，信托视为存续，权利归属人视为受益人" [.art55p1FictionalContinuation]
@[norm_projection] def art55p1Projection : LegalModel.EnumerationProjection art55p1Model :=
  art55p1Map.statement .effect "信托"
    (decode := art55p1Map.decodeExact
      "视为存续，权利归属人视为受益人"
      "在该信托财产转移给权利归属人的过程中，信托视为存续，权利归属人视为受益人")
    (prerequisites := ["依照前条规定，信托财产的归属确定后，在该信托财产转移给权利归属人的过程中"])

@[legal_model] def art56p1Model : LegalModel (List TerminationClause) :=
  respondent.reading.source.literalModel
    "信托终止后人民法院依第 17 条对原信托财产强制执行的，以权利归属人为被执行人。"
    "仅核对第 56 条第 1 款。"
    [.art56p1EnforcementRespondent]
@[legal_model] def art56p1Map : LegalModel.EnumerationMapping art56p1Model :=
  art56p1Model.mapSingleExplicit "信托终止后，人民法院依据本法第十七条的规定对原信托财产进行强制执行的，以权利归属人为被执行人" [.art56p1EnforcementRespondent]
@[norm_projection] def art56p1Projection : LegalModel.EnumerationProjection art56p1Model :=
  art56p1Map.statement .procedure "人民法院"
    (decode := art56p1Map.decodeExact
      "对原信托财产进行强制执行，以权利归属人为被执行人"
      "信托终止后，人民法院依据本法第十七条的规定对原信托财产进行强制执行的，以权利归属人为被执行人")
    (prerequisites := ["信托终止后", "依据本法第十七条的规定"])

@[legal_model] def art57p1Model : LegalModel (List TerminationClause) :=
  trusteeOptions.reading.source.literalModel
    "信托终止后受托人依法行使报酬或补偿请求权时，可以留置信托财产或对权利归属人提出请求。"
    "仅核对第 57 条第 1 款。"
    [.art57p1LienOrClaim]
@[legal_model] def art57p1Map : LegalModel.EnumerationMapping art57p1Model :=
  art57p1Model.mapSingleExplicit "信托终止后，受托人依照本法规定行使请求给付报酬、从信托财产中获得补偿的权利时，可以留置信托财产或者对信托财产的权利归属人提出请求"
  [.art57p1LienOrClaim]
@[norm_projection] def art57p1Projection : LegalModel.EnumerationProjection art57p1Model :=
  art57p1Map.statement .permission "受托人"
    (decode := art57p1Map.decodeExact
      "留置信托财产或者对信托财产的权利归属人提出请求"
      "信托终止后，受托人依照本法规定行使请求给付报酬、从信托财产中获得补偿的权利时，可以留置信托财产或者对信托财产的权利归属人提出请求")
    (prerequisites := ["信托终止后", "依照本法规定行使请求给付报酬、从信托财产中获得补偿的权利时"])

@[legal_model] def art58p1S1Model : LegalModel (List TerminationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 58 "1"
    "信托终止的，受托人应当作出处理信托事务的清算报告。").literalModel
    "信托终止的，受托人应当作出处理信托事务的清算报告。"
    "仅核对第 58 条第 1 款第 1 句。"
    [.art58p1LiquidationReport]
@[legal_model] def art58p1S1Map : LegalModel.EnumerationMapping art58p1S1Model :=
  art58p1S1Model.mapSingleExplicit "信托终止的，受托人应当作出处理信托事务的清算报告" [.art58p1LiquidationReport]
@[norm_projection] def art58p1S1Projection : LegalModel.EnumerationProjection art58p1S1Model :=
  art58p1S1Map.statement .duty "受托人"
    (decode := art58p1S1Map.decodeExact
      "作出处理信托事务的清算报告"
      "信托终止的，受托人应当作出处理信托事务的清算报告")
    (prerequisites := ["信托终止"])

@[legal_model] def art58p1S2Model : LegalModel (List TerminationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 58 "1"
    "受益人或者信托财产的权利归属人对清算报告无异议的，受托人就清算报告所列事项解除责任。").literalModel
    "受益人或者权利归属人对清算报告无异议的，受托人就清算报告所列事项解除责任。"
    "仅核对第 58 条第 1 款第 2 句。"
    [.art58p1ReleaseLiability]
@[legal_model] def art58p1S2Map : LegalModel.EnumerationMapping art58p1S2Model :=
  art58p1S2Model.mapSingleExplicit "受益人或者信托财产的权利归属人对清算报告无异议的，受托人就清算报告所列事项解除责任" [.art58p1ReleaseLiability]
@[norm_projection] def art58p1S2Projection : LegalModel.EnumerationProjection art58p1S2Model :=
  art58p1S2Map.statement .exemption "受托人"
    (decode := art58p1S2Map.decodeExact
      "就清算报告所列事项解除责任"
      "受益人或者信托财产的权利归属人对清算报告无异议的，受托人就清算报告所列事项解除责任")
    (prerequisites := ["受益人或者信托财产的权利归属人对清算报告无异议"])
    (exceptions := ["受托人有不正当行为的除外"])

@[legal_model] def art58p1S3Model : LegalModel (List TerminationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 58 "1"
    "但受托人有不正当行为的除外。").literalModel
    "第 58 条第 1 款但书（受托人有不正当行为的除外）。"
    "补齐上游抽取记录截断的但书原文。"
    [.art58p1MisconductProviso]
@[legal_model] def art58p1S3Map : LegalModel.EnumerationMapping art58p1S3Model :=
  art58p1S3Model.mapSingleExplicit "但受托人有不正当行为的除外" [.art58p1MisconductProviso]

end CnLaw.Semantics.Trust.Termination
