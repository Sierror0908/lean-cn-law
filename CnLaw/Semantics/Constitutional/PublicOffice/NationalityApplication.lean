import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国籍法》第13至16条　恢复国籍与申请程序

1980年9月10日通过、公布并施行的文本（全国目录 `cn_02_005`）。
依次判断恢复国籍的申请条件与批准后限制、申请手续与代办、国内外受理机关、审批与发证。
事实依外部核定，采用成立、否定、未定三值。年龄为办理时已满周岁，缺失年龄保留未定。
仅核一般申请程序。出生时国籍、特别行政区适用的专门规范、审批裁量和证书证明力另核。
-/

namespace CnLaw.Semantics.Constitutional.PublicOffice.NationalityApplication

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.LegalModel

/-! ## 第十三条　申请资格与批准后限制 -/

/-- 申请恢复须为曾具有中国国籍的外国人且有正当理由。理由是否正当由外部判断。 -/
@[legal_model] def restorationEligibility : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_02_005", "1980-09-10"⟩ (.ordinary 13) "1"
      "曾有过中国国籍的外国人，具有正当理由，可以申请恢复中国国籍")
    "申请资格同时要求曾有中国国籍、现属外国人及具有正当理由。"
    "仅判断可否依本条申请，不推定批准或申请人的现有国籍。"
    (fun formerlyChinese foreignNow reason => (formerlyChinese.and foreignNow).and reason)
    (externalFacts := ["曾有中国国籍、外国人身份及正当理由的认定。"])

/-- 拒绝、尚未批准和已经批准须区分。此处仅判断批准后仍保留外国国籍是否触及禁令。 -/
@[legal_model] def prohibitedRetention : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_02_005", "1980-09-10"⟩ (.ordinary 13) "1"
      "被批准恢复中国国籍的，不得再保留外国国籍。")
    "获准恢复后继续保留外国国籍才触及本句禁令。"
    "不得把批准后的限制提前当作提出申请的要件。其他法律后果另核。"
    (fun approved retainsForeign => approved.and retainsForeign)

theorem restoration_eligibility_iff (former foreignNow reason : FactStatus) :
    (restorationEligibility.expected former foreignNow reason = .established ↔
      former = .established ∧ foreignNow = .established ∧ reason = .established) ∧
    (restorationEligibility.expected former foreignNow reason = .negated ↔
      former = .negated ∨ foreignNow = .negated ∨ reason = .negated) := by
  simp [restorationEligibility, LegalModel.literal, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, and_assoc, or_assoc]

theorem retention_requires_approval (approved retained : FactStatus) :
    (prohibitedRetention.expected approved retained = .established ↔
      approved = .established ∧ retained = .established) ∧
    (prohibitedRetention.expected approved retained = .negated ↔
      approved = .negated ∨ retained = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

/-! ## 第十四条　手续例外和未成年人代办 -/

/-- 审查丧失国籍时，分别输出第九条自动丧失例外和申请退出手续要求。两者均以事前为中国公民为前提。 -/
@[legal_model] def lossRoutes :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_02_005", "1980-09-10"⟩ (.ordinary 14) "1"
      "中国国籍的取得、丧失和恢复，除第九条规定的以外，必须办理申请手续。")
    "就国籍丧失区分申请退出和第九条自动丧失，单有境外定居事实不能免除手续。"
    "只审查丧失途径。非中国公民两项均不适用，未查明例外也不表示必须办理申请。"
    (fun chineseCitizen settledAbroad voluntary =>
      let automatic := settledAbroad.and voluntary
      (chineseCitizen.and automatic, chineseCitizen.and automatic.not))
    (methods := [.literal, .systematic])
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_02_005", "1980-09-10"⟩ (.ordinary 9) "1"
        "定居外国的中国公民，自愿加入或取得外国国籍的，即自动丧失中国国籍。")
      "第九条规定无需办理申请手续的自动丧失情形。"])
    (externalFacts := ["事件前的国籍、定居状态、是否自愿加入或取得外国国籍。"])

/-- 年龄按已满周岁输入。该款许可父母或其他法定代理人代办，并未要求二者兼具。 -/
@[legal_model] def representation : LegalModel (Option Nat → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_02_005", "1980-09-10"⟩ (.ordinary 14) "1"
      "未满十八周岁的人，可由其父母或其他法定代理人代为办理申请。")
    "未满十八周岁且代办人是父母或其他法定代理人，符合本句代办许可。"
    "未满十八周岁并不强制代办。本句不能推出其他情形一律不得委托。"
    (fun age parent otherRepresentative =>
      let minor := match age with
        | none => FactStatus.undetermined
        | some years => FactStatus.ofBool (decide (years < 18))
      minor.and (parent.or otherRepresentative))
    (externalFacts := ["办理时已满周岁及亲子关系、其他法定代理资格。"])

-- 第十四条明指第九条的例外，不能误引相邻条文。
example : lossRoutes.supporting.map (·.provision) =
    [⟨.registered "cn_02_005", "1980-09-10", .ordinary 9, "1"⟩] := by rfl

theorem automatic_loss_exception (citizen settled voluntary : FactStatus) :
    ((lossRoutes.expected citizen settled voluntary).1 = .established ↔
      citizen = .established ∧ settled = .established ∧ voluntary = .established) ∧
    ((lossRoutes.expected citizen settled voluntary).1 = .negated ↔
      citizen = .negated ∨ settled = .negated ∨ voluntary = .negated) ∧
    ((lossRoutes.expected citizen settled voluntary).2 = .established ↔
      citizen = .established ∧ (settled = .negated ∨ voluntary = .negated)) ∧
    ((lossRoutes.expected citizen settled voluntary).2 = .negated ↔
      citizen = .negated ∨ (settled = .established ∧ voluntary = .established)) := by
  simp [lossRoutes, LegalModel.literal, FactStatus.not_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

/-- 退籍申请和自动丧失不能同时成立。中国公民定居外国但取得外国国籍的自愿性未查明时，两项都待核。 -/
theorem loss_routes_exclusive (citizen settled voluntary : FactStatus) :
    ((lossRoutes.expected citizen settled voluntary).1 = .established →
      (lossRoutes.expected citizen settled voluntary).2 = .negated) ∧
    lossRoutes.expected .established .established .undetermined = (.undetermined, .undetermined) ∧
    lossRoutes.expected .negated settled voluntary = (.negated, .negated) := by
  cases citizen <;> cases settled <;> cases voluntary <;> decide

theorem representation_iff (age : Nat) (parent other : FactStatus) :
    (representation.expected (some age) parent other = .established ↔
      age < 18 ∧ (parent = .established ∨ other = .established)) ∧
    (representation.expected (some age) parent other = .negated ↔
      18 ≤ age ∨ (parent = .negated ∧ other = .negated)) := by
  simp [representation, LegalModel.literal, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_established_iff,
    FactStatus.ofBool_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff]

theorem missing_age (parent other : FactStatus) :
    representation.expected none parent other =
      if parent = .negated ∧ other = .negated then .negated else .undetermined := by
  cases parent <;> cases other <;> decide

/-! ## 第十五条　受理地点与机关 -/

/-- 各字段分别核对同一受理机关的身份。市、县公安局还须符合“当地”条件。
`domestic` 成立表示在国内，否定表示在国外，位置未核定时保留未定。 -/
@[legal_model] structure ReceptionEvidence where
  domestic : FactStatus
  locality : FactStatus
  cityPublicSecurity : FactStatus
  countyPublicSecurity : FactStatus
  chineseDiplomaticMission : FactStatus
  chineseConsularPost : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def reception : LegalModel (ReceptionEvidence → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_02_005", "1980-09-10"⟩ (.ordinary 15) "1"
      "受理国籍申请的机关，在国内为当地市、县公安局，在国外为中国外交代表机关和领事机关。")
    "国内核对当地市、县公安局，国外核对中国外交代表机关或领事机关。"
    "仅核受理机关与地点是否相符。受理不能推定审批或发证。"
    (fun f =>
      let home := f.domestic.and (f.locality.and (f.cityPublicSecurity.or f.countyPublicSecurity))
      let abroad := f.domestic.not.and (f.chineseDiplomaticMission.or f.chineseConsularPost)
      home.or abroad)
    (externalFacts := ["受理地点、受理机关的级别和类型，以及国内受理的当地管辖关系。"])

theorem reception_iff (f : ReceptionEvidence) :
    reception.expected f = .established ↔
      (f.domestic = .established ∧ f.locality = .established ∧
        (f.cityPublicSecurity = .established ∨ f.countyPublicSecurity = .established)) ∨
      (f.domestic = .negated ∧
        (f.chineseDiplomaticMission = .established ∨ f.chineseConsularPost = .established)) := by
  simp [reception, LegalModel.literal, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem reception_denied_iff (f : ReceptionEvidence) :
    reception.expected f = .negated ↔
      (f.domestic = .negated ∨ f.locality = .negated ∨
        (f.cityPublicSecurity = .negated ∧ f.countyPublicSecurity = .negated)) ∧
      (f.domestic = .established ∨
        (f.chineseDiplomaticMission = .negated ∧ f.chineseConsularPost = .negated)) := by
  simp [reception, LegalModel.literal, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-! ## 第十六条　审批机关与证书 -/

/-- 加入、退出、恢复三类申请均核验实际审批机关及决定结果。 -/
@[legal_model] def ministryApproval : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_02_005", "1980-09-10"⟩ (.ordinary 16) "1"
      "加入、退出和恢复中国国籍的申请，由中华人民共和国公安部审批。")
    "对加入、退出和恢复国籍的申请，须核对公安部审批权限及批准决定。"
    "受理、审批、发证分别核验，不判断越权决定的效力。"
    (fun decidedByMinistry positiveDecision => decidedByMinistry.and positiveDecision)

/-- 输出批准后由公安部发证的义务是否触发和已核见由公安部发证的事实是否齐备。 -/
@[legal_model] def certificate :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_02_005", "1980-09-10"⟩ (.ordinary 16) "1"
      "经批准的，由公安部发给证书。")
    "经公安部批准触发发证义务。判断履行还须核实公安部发证事实。"
    "未核见发证不能倒推未批准，未触发也不等于已履行。本条未指定发证期限。"
    (fun ministry positive issued =>
      let approved := ministryApproval.expected ministry positive
      (approved, approved.and issued))
    (methods := [.literal, .systematic])
    (supporting := [ministryApproval.asRelatedSupport "本条前句规定审批机关和申请范围。"])
    (externalFacts := ["决定机关、决定内容和公安部发证事实。"])

theorem certificate_iff (ministry positive issued : FactStatus) :
    ((certificate.expected ministry positive issued).1 = .established ↔
      ministry = .established ∧ positive = .established) ∧
    ((certificate.expected ministry positive issued).1 = .negated ↔
      ministry = .negated ∨ positive = .negated) ∧
    ((certificate.expected ministry positive issued).2 = .established ↔
      ministry = .established ∧ positive = .established ∧ issued = .established) ∧
    ((certificate.expected ministry positive issued).2 = .negated ↔
      ministry = .negated ∨ positive = .negated ∨ issued = .negated) := by
  simp [certificate, ministryApproval, LegalModel.literal, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, and_assoc, or_assoc]

/-- 恢复获准且仍保留外国国籍时，即使证书情况尚未查明也须单独核验第十三条禁令。 -/
theorem retention_independent_of_certificate (ministry positive issued retained : FactStatus) :
    prohibitedRetention.expected (certificate.expected ministry positive issued).1 retained =
      .established ↔ ministry = .established ∧ positive = .established ∧ retained = .established := by
  simp [prohibitedRetention, certificate, ministryApproval, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_assoc]

/-! ## 七项结构化记录对照

按原文分句核对两条恢复规则、两条申请规则、受理地点、审批与发证。各句沿用计算模型的法源与解释。 -/

/-- 仅作条文分句的含义标记，具体事实及其适用条件由上文三值模型判断。 -/
@[legal_model, legal_non_action] inductive Clause where
  | formerCitizen | goodReason | restorationRequest | restorationGranted | retentionBar
  | changes | lossException | requiredApplication | underEighteen | representative
  | receivingBodies | domesticOffice | overseasOffice
  | applications | approvalAuthority | approvalCondition | issuance
  deriving DecidableEq, Repr

@[legal_model] def requestText : LegalModel (List Clause) :=
  restorationEligibility.withExpected [.formerCitizen, .goodReason, .restorationRequest]

@[legal_model] def requestMapping : EnumerationMapping requestText :=
  requestText.mapAtoms
    [("曾有过中国国籍的外国人", .formerCitizen), ("具有正当理由", .goodReason),
     ("可以申请恢复中国国籍", .restorationRequest)]

@[norm_projection] def requestProjection : EnumerationProjection requestText :=
  requestMapping.statement .permission "曾有过中国国籍的外国人"
    (prerequisites := ["具有正当理由"])
    (decode := requestMapping.decodeSplit "，" "曾有过中国国籍的外国人，具有正当理由，可以")
    (variants := [(fun s => s.replace "申请" "", none)])
    (wrongActors := ["外国人"])

@[legal_model] def retentionText : LegalModel (List Clause) :=
  prohibitedRetention.withExpected [.restorationGranted, .retentionBar]

@[legal_model] def retentionMapping : EnumerationMapping retentionText :=
  retentionText.mapAtoms [("被批准恢复中国国籍的", .restorationGranted), ("不得再保留外国国籍", .retentionBar)]

@[norm_projection] def retentionProjection : EnumerationProjection retentionText :=
  retentionMapping.statement .prohibition "被批准恢复中国国籍的人"
    (prerequisites := ["被批准恢复中国国籍"])
    (decode := retentionMapping.decodeSplit "，" "被批准恢复中国国籍的，不得")
    (wrongActors := ["申请恢复中国国籍的人"])

@[legal_model] def applicationText : LegalModel (List Clause) :=
  lossRoutes.withExpected [.changes, .lossException, .requiredApplication]
    "取得、丧失和恢复国籍须办理申请手续，保留第九条明文例外。"
    "逐项核对手续规定。上文仅计算丧失途径，不解释出生时的国籍认定。"

@[legal_model] def applicationMapping : EnumerationMapping applicationText :=
  applicationText.mapAtoms
    [("中国国籍的取得、丧失和恢复", .changes), ("除第九条规定的以外", .lossException),
     ("必须办理申请手续", .requiredApplication)]

@[norm_projection] def applicationProjection : EnumerationProjection applicationText :=
  applicationMapping.statement .duty "中国国籍的取得、丧失和恢复的申请人"
    (prerequisites := ["中国国籍的取得、丧失和恢复", "除第九条规定的以外"])
    (exceptions := ["第九条规定的除外"])
    (decode := applicationMapping.decodeSplit "，" "中国国籍的取得、丧失和恢复，除第九条规定的以外，必须")
    (wrongActors := ["第九条规定的自动丧失国籍者"])

@[legal_model] def representationText : LegalModel (List Clause) :=
  representation.withExpected [.underEighteen, .representative]

@[legal_model] def representationMapping : EnumerationMapping representationText :=
  representationText.mapAtoms
    [("未满十八周岁的人", .underEighteen), ("可由其父母或其他法定代理人代为办理申请", .representative)]

@[norm_projection] def representationProjection : EnumerationProjection representationText :=
  representationMapping.statement .permission "未满十八周岁的人的父母或其他法定代理人"
    (prerequisites := ["申请人未满十八周岁"])
    (decode := representationMapping.decodeSplit "，" "未满十八周岁的人，可由其父母或其他法定代理人")
    (wrongActors := ["未满十八周岁的人的父母"])

@[legal_model] def receptionText : LegalModel (List Clause) :=
  reception.withExpected [.receivingBodies, .domesticOffice, .overseasOffice]

@[legal_model] def receptionMapping : EnumerationMapping receptionText :=
  receptionText.mapAtoms
    [("受理国籍申请的机关", .receivingBodies), ("在国内为当地市、县公安局", .domesticOffice),
     ("在国外为中国外交代表机关和领事机关", .overseasOffice)]

@[norm_projection] def receptionProjection : EnumerationProjection receptionText :=
  receptionMapping.statement .procedure "受理国籍申请的机关"
    (decode := receptionMapping.decodeSplit "，" "受理国籍申请的机关，")
    (variants := [(fun s => s.replace "当地" "", none),
                  (fun s => s.replace "，在国外为中国外交代表机关和领事机关" "", some false)])
    (wrongActors := ["审批国籍申请的机关"])

@[legal_model] def approvalText : LegalModel (List Clause) :=
  ministryApproval.withExpected [.applications, .approvalAuthority]

@[legal_model] def approvalMapping : EnumerationMapping approvalText :=
  approvalText.mapAtoms
    [("加入、退出和恢复中国国籍的申请", .applications), ("由中华人民共和国公安部审批", .approvalAuthority)]

@[norm_projection] def approvalProjection : EnumerationProjection approvalText :=
  approvalMapping.statement .authority "中华人民共和国公安部"
    (decode := fun text => do
      let applications ← approvalMapping.decodeStripped (dropPre := "审批") (text := text)
      let authority ← approvalMapping.decode "由中华人民共和国公安部审批"
      return applications ++ authority)
    (variants := [(fun s => s.replace "和恢复" "", none)])
    (wrongActors := ["当地市、县公安局", "中国外交代表机关"])

@[legal_model] def issuanceText : LegalModel (List Clause) :=
  certificate.withExpected [.approvalCondition, .issuance]

@[legal_model] def issuanceMapping : EnumerationMapping issuanceText :=
  issuanceText.mapAtoms [("经批准的", .approvalCondition), ("由公安部发给证书", .issuance)]

@[norm_projection] def issuanceProjection : EnumerationProjection issuanceText :=
  issuanceMapping.statement .duty "公安部"
    (prerequisites := ["申请经批准"])
    (decode := issuanceMapping.decodeSplit "，" "经批准的，由公安部")
    (wrongActors := ["领事机关"])

end CnLaw.Semantics.Constitutional.PublicOffice.NationalityApplication
