import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 民事诉讼法第202–204条与第186条 · 财产无主的公告、程序终结与撤销判决
版本施行日 2024-01-01，核对日期 2026-12-15。
https://ipc.court.gov.cn/zh-cn/news/view-6231.html
最高人民法院民诉法解释（2022年修正）第348条 https://www.court.gov.cn/zixun/xiangqing/353651.html
仅核对同一财产、同一程序。公告期内请求和判后请求分开，不推定申请即受理。
-/

namespace CnLaw.Semantics.CivilProcedure.OwnerlessProperty
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的纯逻辑消去引理"]
private theorem or_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的纯逻辑消去引理"]
private theorem not_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_model] structure Application where
  citizen : FactStatus
  legalPerson : FactStatus
  otherOrganization : FactStatus
  localBasicCourt : FactStatus
  propertyKind : FactStatus
  quantity : FactStatus
  grounds : FactStatus

@[legal_source] def particulars : LawSource.SourceText where
  provision := ⟨.registered "cn_09_003", "2023-09-01", 202, "2"⟩
  quotation := "申请书应当写明财产的种类、数量以及要求认定财产无主的根据。"

@[legal_model] def filing : LegalModel (Application → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2023-09-01", 202, "1"⟩,
       "申请认定财产无主，由公民、法人或者其他组织向财产所在地基层人民法院提出。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨particulars, .relatedProvision, "申请书中三项记载累积核对。"⟩]
     conclusion := "申请人属于所列主体之一，向财产所在地基层法院提出且三项记载齐备。"
     scopeNote := "只核对申请条件，不推定法院已受理或申请根据属实。"
     externalFacts := ["申请人身份、受申请法院级别和地域、申请书各项记载。"] },
   fun f => ((f.citizen.or (f.legalPerson.or f.otherOrganization)).and f.localBasicCourt).and
     (f.propertyKind.and (f.quantity.and f.grounds))⟩

theorem filing_iff (f : Application) :
    filing.expected f = .established ↔
      ((f.citizen = .established ∨ f.legalPerson = .established ∨
        f.otherOrganization = .established) ∧ f.localBasicCourt = .established) ∧
        f.propertyKind = .established ∧ f.quantity = .established ∧ f.grounds = .established := by
  simp only [filing, FactStatus.and_eq_established_iff, or_iff]

theorem local_court_and_contents :
    filing.expected ⟨.undetermined, .negated, .established, .established,
      .established, .established, .established⟩ = .established ∧
    filing.expected ⟨.established, .negated, .negated, .negated,
      .established, .established, .established⟩ = .negated ∧
    filing.expected ⟨.established, .negated, .negated, .established,
      .established, .undetermined, .established⟩ = .undetermined := by decide

@[legal_source] def notice : LawSource.SourceText where
  provision := ⟨.registered "cn_09_003", "2023-09-01", 203, "1"⟩
  quotation := "人民法院受理申请后，经审查核实，应当发出财产认领公告。公告满一年无人认领的，判决认定财产无主，收归国家或者集体所有。"

@[legal_source] def dispute : LawSource.SourceText where
  provision := ⟨.registered "cn_09_003", "2023-09-01", 186, "1"⟩
  quotation := "人民法院在依照本章程序审理案件的过程中，发现本案属于民事权益争议的，应当裁定终结特别程序，并告知利害关系人可以另行起诉。"

@[legal_source] def claim : LawSource.SourceText where
  provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
    "2022-04-10", 348, "1"⟩
  quotation := "认定财产无主案件，公告期间有人对财产提出请求的，人民法院应当裁定终结特别程序，告知申请人另行起诉，适用普通程序审理。"

/-- requestDuring 仅指该院真实公告期间的请求，不限于权利已获确认的请求。
disputeFound 是法院在特别程序中已发现民事权益争议的独立事实。 -/
@[legal_model] structure Record where
  accepted : FactStatus
  checked : FactStatus
  published : FactStatus
  requestDuring : FactStatus
  disputeFound : FactStatus
  /-- 按本次一年公告期核定的末日日序号，含依法适用的顺延。 -/
  lastDay : Option Nat

@[legal_model] def issueNotice : LegalModel (Record → FactStatus) :=
  ⟨{ source := notice
     methods := [.literal, .systematic]
     supporting := [⟨dispute, .relatedProvision, "已发现争议则转入终结程序。"⟩]
     conclusion := "在拟公告阶段，受理且审查核实，并未发现须终结的民事权益争议，应公告。"
     scopeNote := "核对发出公告前的状态，后续事实不倒推。"
     externalFacts := ["受理、审查核实、法院发现争议与否。"] },
   fun f => (f.accepted.and f.checked).and f.disputeFound.not⟩

theorem issue_iff (f : Record) :
    issueNotice.expected f = .established ↔
      (f.accepted = .established ∧ f.checked = .established) ∧
        f.disputeFound = .negated := by
  simp only [issueNotice, FactStatus.and_eq_established_iff, not_iff]

/-- 第一项为两路任一路触发的终结裁定义务；第二项专指解释第348条的告知申请人义务。 -/
@[legal_model] def exitDuties : LegalModel (Record → FactStatus × FactStatus) :=
  ⟨{ source := dispute
     methods := [.systematic]
     supporting := [⟨claim, .relatedProvision, "公告期内有人提出请求即可触发特别规定。"⟩]
     conclusion := "发现民事权益争议，须终结并告知利害关系人可另诉。公告期间有人请求，亦须终结并告知申请人另行起诉，依普通程序审理。"
     scopeNote := "在审中的财产无主特别程序。一般告知随发现争议另行发生，第二项不表示全部告知义务。"
     externalFacts := ["是否发现争议、是否已公告、公告期间是否有人提出请求。"] },
   fun f => let specific := f.published.and f.requestDuring
            (f.disputeFound.or specific, specific)⟩

theorem exit_iff (f : Record) :
    (exitDuties.expected f).1 = .established ↔
      f.disputeFound = .established ∨
        f.published = .established ∧ f.requestDuring = .established := by
  simp only [exitDuties, or_iff, FactStatus.and_eq_established_iff]

theorem distinct_addressees (f : Record) :
    exitDuties.expected { f with disputeFound := .established, published := .negated } =
      (.established, .negated) := rfl

theorem claim_suffices (f : Record) :
    exitDuties.expected { f with published := .established, requestDuring := .established } =
      (.established, .established) := by
  unfold exitDuties
  dsimp
  cases f.disputeFound <;> rfl

@[legal_model] def declaration : LegalModel (Record → Nat → FactStatus) :=
  ⟨{ source := notice
     methods := [.literal, .systematic]
     supporting := [⟨dispute, .relatedProvision, "发现争议先终结。"⟩,
       ⟨claim, .relatedProvision, "公告期间提出请求即阻却本途径。"⟩]
     conclusion := "核对受理、核实、已公告、一年期间已过、期间无人请求且未发现争议，方可依本途径判决无主并收归国家或者集体所有。"
     scopeNote := "观察点为当日开始，末日全天仍可认领。只检验本条路径，不决定具体归属、公告后另有请求的实体处理或审限。"
     assumptions := ["公告期内认领均作为对该财产提出请求处理；其他请求也受解释第348条约束。"]
     externalFacts := ["同一案件过程、公告期间请求记录、争议认定、依第85条等核准的一年公告末日及观察日日序号。"] },
   fun f today =>
     ((issueNotice.expected f).and (f.published.and f.requestDuring.not)).and
       (match f.lastDay with
        | none => .undetermined
        | some d => .ofBool (decide (d < today)))⟩

theorem declaration_iff (f : Record) (today : Nat) :
    declaration.expected f today = .established ↔
      (issueNotice.expected f = .established ∧
        f.published = .established ∧ f.requestDuring = .negated) ∧
        ∃ d, f.lastDay = some d ∧ d < today := by
  simp only [declaration, FactStatus.and_eq_established_iff, not_iff]
  cases f.lastDay with
  | none => simp
  | some d => by_cases h : d < today <;> simp [h, FactStatus.ofBool]

theorem no_parallel_exit (f : Record) (today : Nat)
    (h : declaration.expected f today = .established) :
    exitDuties.expected f = (.negated, .negated) := by
  obtain ⟨⟨h₁, h₂, h₃⟩, _⟩ := (declaration_iff f today).mp h
  have hd := ((issue_iff f).mp h₁).2
  simp only [exitDuties, hd, h₂, h₃]
  rfl

theorem end_of_notice (d : Nat) :
    let f : Record := ⟨.established, .established, .established, .negated, .negated, some d⟩
    declaration.expected f d = .negated ∧ declaration.expected f (d+1) = .established := by
  simp [declaration, issueNotice, FactStatus.ofBool, FactStatus.and, FactStatus.not]

theorem missing_end (today : Nat) :
    declaration.expected ⟨.established, .established, .established, .negated, .negated, none⟩
      today = .undetermined := rfl

theorem request_blocks (d : Nat) :
    declaration.expected ⟨.established, .established, .established, .established, .negated, some d⟩
      (d+1) = .negated := rfl

/-- 针对本次判后请求分别记录申请资格、时效与实质审查情况。 -/
@[legal_model] structure Reappearance where
  declarationMade : FactStatus
  originalOwnerAppeared : FactStatus
  heirAppeared : FactStatus
  withinLimitation : FactStatus
  claimFiled : FactStatus
  judiciallyConfirmed : FactStatus

@[legal_model] def reversal : LegalModel (Reappearance → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2023-09-01", 204, "1"⟩,
       "判决认定财产无主后，原财产所有人或者继承人出现，在民法典规定的诉讼时效期间可以对财产提出请求，人民法院审查属实后，应当作出新判决，撤销原判决。"⟩
     methods := [.literal]
     conclusion := "判后原所有人或继承人出现且在法定时效期间可请求；实际请求并经审查属实才触发另作新判决撤销原判决的义务。"
     scopeNote := "不把公告一年用作诉讼时效。仅判断本条路径，未判断时效抗辩、返还方式或第三人权利。"
     externalFacts := ["无主判决、同一请求人的出现及身份、民法典时效核验、请求行为和法院核实结果。"] },
   fun f =>
     let eligible := (f.declarationMade.and
       (f.originalOwnerAppeared.or f.heirAppeared)).and f.withinLimitation
     (eligible, eligible.and (f.claimFiled.and f.judiciallyConfirmed))⟩

theorem eligibility_iff (f : Reappearance) :
    (reversal.expected f).1 = .established ↔
      (f.declarationMade = .established ∧
        (f.originalOwnerAppeared = .established ∨ f.heirAppeared = .established)) ∧
        f.withinLimitation = .established := by
  simp only [reversal, FactStatus.and_eq_established_iff, or_iff]

theorem new_judgment_iff (f : Reappearance) :
    (reversal.expected f).2 = .established ↔
      (reversal.expected f).1 = .established ∧
        f.claimFiled = .established ∧ f.judiciallyConfirmed = .established := by
  exact (FactStatus.and_eq_established_iff _ _).trans
    (and_congr_right fun _ => FactStatus.and_eq_established_iff _ _)

theorem heir_awaits_review :
    reversal.expected ⟨.established, .negated, .established, .established, .established,
      .undetermined⟩ = (.established, .undetermined) ∧
    reversal.expected ⟨.established, .negated, .established, .established, .established,
      .established⟩ = (.established, .established) ∧
    reversal.expected ⟨.established, .established, .negated, .negated, .established,
      .established⟩ = (.negated, .negated) := by decide


/-! ## NormVerify 逐条结构化对照投影 -/

/-- 本模块已建模条款的逐条结构化规范分句索引（供 NormVerify 机器对照核验）。 -/
@[legal_model, legal_non_action] inductive OwnerlessPropertyNormClause where
  | art186_r0
  | art202_r0
  | art202_r1
  | art203_r0
  | art204_r0
  deriving DecidableEq

@[legal_model] def cpopArt186R0Model : LegalModel (List OwnerlessPropertyNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 186 "1"
    "人民法院在依照本章程序审理案件的过程中，发现本案属于民事权益争议的，应当裁定终结特别程序，并告知利害关系人可以另行起诉。").literalModel
    "第186条第1款规定：人民法院——裁定终结特别程序，并告知利害关系人可以另行起诉。"
    "仅核对第186条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art186_r0]

@[legal_model] def cpopArt186R0Mapping : LegalModel.EnumerationMapping cpopArt186R0Model :=
  cpopArt186R0Model.mapSingleExplicit "人民法院在依照本章程序审理案件的过程中，发现本案属于民事权益争议的，应当裁定终结特别程序，并告知利害关系人可以另行起诉" [.art186_r0]

@[norm_projection] def cpopArt186R0Projection : LegalModel.EnumerationProjection cpopArt186R0Model :=
  cpopArt186R0Mapping.statement .duty "人民法院"
    (decode := cpopArt186R0Mapping.decodeExact "裁定终结特别程序，并告知利害关系人可以另行起诉"
      "人民法院在依照本章程序审理案件的过程中，发现本案属于民事权益争议的，应当裁定终结特别程序，并告知利害关系人可以另行起诉")
    (prerequisites := ["在依照本章程序审理案件的过程中发现本案属于民事权益争议"])

@[legal_model] def cpopArt202R0Model : LegalModel (List OwnerlessPropertyNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 202 "1"
    "申请认定财产无主，由公民、法人或者其他组织向财产所在地基层人民法院提出。").literalModel
    "第202条第1款规定：公民、法人或者其他组织——向财产所在地基层人民法院提出申请认定财产无主。"
    "仅核对第202条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art202_r0]

@[legal_model] def cpopArt202R0Mapping : LegalModel.EnumerationMapping cpopArt202R0Model :=
  cpopArt202R0Model.mapSingleExplicit "申请认定财产无主，由公民、法人或者其他组织向财产所在地基层人民法院提出" [.art202_r0]

@[norm_projection] def cpopArt202R0Projection : LegalModel.EnumerationProjection cpopArt202R0Model :=
  cpopArt202R0Mapping.statement .procedure "公民、法人或者其他组织"
    (decode := cpopArt202R0Mapping.decodeExact "向财产所在地基层人民法院提出申请认定财产无主"
      "申请认定财产无主，由公民、法人或者其他组织向财产所在地基层人民法院提出")

@[legal_model] def cpopArt202R1Model : LegalModel (List OwnerlessPropertyNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 202 "2"
    "申请书应当写明财产的种类、数量以及要求认定财产无主的根据。").literalModel
    "第202条第2款规定：申请人——在申请书中写明财产的种类、数量以及要求认定财产无主的根据。"
    "仅核对第202条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art202_r1]

@[legal_model] def cpopArt202R1Mapping : LegalModel.EnumerationMapping cpopArt202R1Model :=
  cpopArt202R1Model.mapSingleExplicit "申请书应当写明财产的种类、数量以及要求认定财产无主的根据" [.art202_r1]

@[norm_projection] def cpopArt202R1Projection : LegalModel.EnumerationProjection cpopArt202R1Model :=
  cpopArt202R1Mapping.statement .duty "申请人"
    (decode := cpopArt202R1Mapping.decodeExact "在申请书中写明财产的种类、数量以及要求认定财产无主的根据"
      "申请书应当写明财产的种类、数量以及要求认定财产无主的根据")

@[legal_model] def cpopArt203R0Model : LegalModel (List OwnerlessPropertyNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 203 "1"
    "人民法院受理申请后，经审查核实，应当发出财产认领公告。公告满一年无人认领的，判决认定财产无主，收归国家或者集体所有。").literalModel
    "第203条第1款规定：人民法院——经审查核实，应当发出财产认领公告；公告满一年无人认领的，判决认定财产无主，收归国家或者集体所有。"
    "仅核对第203条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art203_r0]

@[legal_model] def cpopArt203R0Mapping : LegalModel.EnumerationMapping cpopArt203R0Model :=
  cpopArt203R0Model.mapSingleExplicit "人民法院受理申请后，经审查核实，应当发出财产认领公告。公告满一年无人认领的，判决认定财产无主，收归国家或者集体所有" [.art203_r0]

@[norm_projection] def cpopArt203R0Projection : LegalModel.EnumerationProjection cpopArt203R0Model :=
  cpopArt203R0Mapping.statement .procedure "人民法院"
    (decode := cpopArt203R0Mapping.decodeExact "经审查核实，应当发出财产认领公告；公告满一年无人认领的，判决认定财产无主，收归国家或者集体所有"
      "人民法院受理申请后，经审查核实，应当发出财产认领公告。公告满一年无人认领的，判决认定财产无主，收归国家或者集体所有")
    (prerequisites := ["受理申请后"])
    (proceduralTiming := some "公告满一年")

@[legal_model] def cpopArt204R0Model : LegalModel (List OwnerlessPropertyNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 204 "1"
    "判决认定财产无主后，原财产所有人或者继承人出现，在民法典规定的诉讼时效期间可以对财产提出请求，人民法院审查属实后，应当作出新判决，撤销原判决。").literalModel
    "第204条第1款规定：人民法院——审查属实后，应当作出新判决，撤销原判决。"
    "仅核对第204条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art204_r0]

@[legal_model] def cpopArt204R0Mapping : LegalModel.EnumerationMapping cpopArt204R0Model :=
  cpopArt204R0Model.mapSingleExplicit "判决认定财产无主后，原财产所有人或者继承人出现，在民法典规定的诉讼时效期间可以对财产提出请求，人民法院审查属实后，应当作出新判决，撤销原判决"
  [.art204_r0]

@[norm_projection] def cpopArt204R0Projection : LegalModel.EnumerationProjection cpopArt204R0Model :=
  cpopArt204R0Mapping.statement .duty "人民法院"
    (decode := cpopArt204R0Mapping.decodeExact "审查属实后，应当作出新判决，撤销原判决"
      "判决认定财产无主后，原财产所有人或者继承人出现，在民法典规定的诉讼时效期间可以对财产提出请求，人民法院审查属实后，应当作出新判决，撤销原判决")
    (prerequisites := ["判决认定财产无主后", "原财产所有人或者继承人出现", "在民法典规定的诉讼时效期间可以对财产提出请求"])
    (proceduralTiming := some "在民法典规定的诉讼时效期间")

end CnLaw.Semantics.CivilProcedure.OwnerlessProperty
