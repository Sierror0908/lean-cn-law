import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.NumericBounds

/-!
# 《中华人民共和国进出境动植物检疫法》第三章 出境检疫

1992-04-01 起施行，采用 2009-08-27 修正文本。
商务部 https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=47471
依次核对第20条报检与隔离场所、第21条出境与验放、第22条重新报检。
限本章所列输出物，按同一批次分别核实事实，未查明的事项保留未定。
-/

namespace CnLaw.Semantics.Economic.PlantAnimalQuarantine.Export
open CnLaw CnLaw.Organization CnLaw.Semantics.ComparisonConditions

@[legal_auxiliary "仅刻画 FactStatus 三值析取的成立条件，供各条共用"]
private theorem either_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_source] def filingText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_011", "2009-08-27", 20, "1"⟩
  quotation := "货主或者其代理人在动植物、动植物产品和其他检疫物出境前，向口岸动植物检疫机关报检。"

/-- 本章报检对象按第20条第一款列为动植物、动植物产品和其他检疫物。 -/
@[legal_model, legal_non_action] inductive ExportObject where
  | animalOrPlant | product | otherQuarantineObject
  deriving DecidableEq

@[legal_model] def exportObjects : LegalModel (List ExportObject) :=
  ⟨{ source := filingText
     methods := [.literal]
     conclusion := "本章报检对象按第20条第一款列为动植物、动植物产品和其他检疫物。"
     scopeNote := "其他检疫物为明文类别，具体归类由外部核定，未明对象不自动归入该类。" },
   [.animalOrPlant, .product, .otherQuarantineObject]⟩

@[legal_model] def exportObjectsMapping : LegalModel.EnumerationMapping exportObjects where
  entries :=
    [ ("动植物、", [.animalOrPlant]),
      ("动植物产品", [.product]),
      ("其他检疫物", [.otherQuarantineObject]) ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 货主与该货主的代理人均可报检。 -/
@[legal_model, legal_non_action] inductive Filer where
  | owner | agent
  deriving DecidableEq

@[legal_model] def filers : LegalModel (List Filer) :=
  ⟨{ source := filingText
     methods := [.literal]
     conclusion := "货主与该货主的代理人均可报检。"
     scopeNote := "仅区分报检身份，不判定代理权。" },
   [.owner, .agent]⟩

@[legal_model] def filersMapping : LegalModel.EnumerationMapping filers where
  entries :=
    [ ("货主", [.owner]),
      ("其代理人", [.agent]) ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 按明列次序合并事实，保留未定。非空表以首项起算，空表无成立项。 -/
@[legal_auxiliary "对有限列表的事实状态作三值析取，不决定各项的法律含义"]
private def anyListed {α : Type} (items : List α) (status : α → FactStatus) : FactStatus :=
  match items with
  | [] => .negated
  | first :: rest => rest.foldl (fun acc item => acc.or (status item)) (status first)

@[legal_model] def filing (owner agent beforeExit toPortAuthority : FactStatus) : FactStatus :=
  let eligible := anyListed filers.expected fun
    | .owner => owner
    | .agent => agent
  (eligible.and beforeExit).and toPortAuthority

@[legal_model] def filingBinding := LegalModel.mk
  { source := filingText
    methods := [.literal]
    conclusion := "货主或其代理人任一身份即可，报检须同时符合出境前和向口岸动植物检疫机关提出两项要求。"
    scopeNote := "只核对本款报检行为，不推定检疫合格。"
    externalFacts := ["报检人身份与代理关系、报检相对出境的先后、受理机关。"] }
  filing

theorem filing_iff (o a b p : FactStatus) :
    filing o a b p = .established ↔
      ((o = .established ∨ a = .established) ∧ b = .established) ∧ p = .established := by
  simp [filing, anyListed, filers, FactStatus.and_eq_established_iff, either_established]

theorem agent_timing (b : FactStatus) :
    filing .negated .established b .established = b := by
  cases b <;> decide

@[legal_source] def isolationText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_011", "2009-08-27", 20, "2"⟩
  quotation := "出境前需经隔离检疫的动物，在口岸动植物检疫机关指定的隔离场所检疫。"

@[legal_model] def designatedSiteRequired (animal needsIsolation : FactStatus) : FactStatus :=
  animal.and needsIsolation

@[legal_model] def isolationBinding := LegalModel.mk
  { source := isolationText
    methods := [.literal]
    conclusion := "输出对象为动物且出境前需隔离检疫时，须在口岸动植物检疫机关指定的隔离场所检疫。"
    scopeNote := "仅判定指定场所要求是否触发，不判断实际履行。"
    externalFacts := ["是否为动物，是否需要出境前隔离检疫。"] }
  designatedSiteRequired

theorem site_iff (a i : FactStatus) :
    designatedSiteRequired a i = .established ↔ a = .established ∧ i = .established :=
  FactStatus.and_eq_established_iff a i

/-! ## 第21条 分开记录准予、不准和验放凭据，避免从未获准反推明文禁止。 -/

@[legal_source] def exitText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_011", "2009-08-27", 21, "1"⟩
  quotation := "输出动植物、动植物产品和其他检疫物，由口岸动植物检疫机关实施检疫，经检疫合格或者经除害处理合格的，准予出境；海关凭口岸动植物检疫机关签发的检疫证书或者在报关单上加盖的印章验放。检疫不合格又无有效方法作除害处理的，不准出境。"

/-- 检疫合格与除害处理合格是准予出境的两种合格结果。 -/
@[legal_model, legal_non_action] inductive Qualification where
  | quarantine | treatment
  deriving DecidableEq

@[legal_model] def qualifications : LegalModel (List Qualification) :=
  ⟨{ source := exitText
     methods := [.literal]
     conclusion := "检疫合格与除害处理合格是准予出境的两种合格结果。"
     scopeNote := "只列合格结果，不把可处理视为已合格。" },
   [.quarantine, .treatment]⟩

@[legal_model] def qualificationsMapping : LegalModel.EnumerationMapping qualifications where
  entries :=
    [ ("经检疫合格", [.quarantine]),
      ("经除害处理合格", [.treatment]) ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def permission (passed passedAfterTreatment : FactStatus) : FactStatus :=
  anyListed qualifications.expected fun
    | .quarantine => passed
    | .treatment => passedAfterTreatment

@[legal_model] def permissionBinding := LegalModel.mk
  { source := exitText
    methods := [.literal]
    conclusion := "口岸动植物检疫机关实施检疫，检疫合格或除害处理合格任一成立即有准予出境依据。"
    scopeNote := "仅核对准予依据，不能以存在处理方法代替处理合格。"
    externalFacts := ["检疫合格、除害处理合格分别核定。"] }
  permission

@[legal_model] def prohibition (failed effectiveMethod : FactStatus) : FactStatus :=
  failed.and effectiveMethod.not

@[legal_model] def prohibitionBinding := LegalModel.mk
  { source := exitText
    methods := [.literal]
    conclusion := "检疫不合格并且没有有效除害方法，才触发末句不准出境。"
    scopeNote := "未检或结果未明不能按不合格处理。与准予依据分别输出，不为矛盾记录设置优先级。"
    externalFacts := ["检疫不合格的认定、有无有效除害方法。"] }
  prohibition

/-- 海关验放凭据为口岸动植物检疫机关签发的检疫证书或在报关单上加盖的印章。 -/
@[legal_model, legal_non_action] inductive ReleaseEvidence where
  | certificate | stamp
  deriving DecidableEq

@[legal_model] def releaseEvidenceList : LegalModel (List ReleaseEvidence) :=
  ⟨{ source := exitText
     methods := [.literal]
     conclusion := "海关验放凭据为口岸动植物检疫机关签发的检疫证书或在报关单上加盖的印章。"
     scopeNote := "仅列凭据类别，有效性另行核定。" },
   [.certificate, .stamp]⟩

@[legal_model] def releaseEvidenceListMapping : LegalModel.EnumerationMapping releaseEvidenceList where
  entries :=
    [ ("检疫证书", [.certificate]),
      ("在报关单上加盖的印章", [.stamp]) ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def releaseBasis (passed treated certificate stamp : FactStatus) : FactStatus :=
  (permission passed treated).and (anyListed releaseEvidenceList.expected fun
    | .certificate => certificate
    | .stamp => stamp)

@[legal_model] def releaseBinding := LegalModel.mk
  { source := exitText
    methods := [.literal, .systematic]
    conclusion := "在具备准予出境依据时，口岸动植物检疫机关签发的检疫证书和报关单上的相应印章有其一即满足本条验放凭据要求。"
    scopeNote := "仅检查本条正面依据，不决定实际通关或重新报检后的单证效力。"
    externalFacts := ["两种合格事实及对应证书、印章的有效性。"] }
  releaseBasis

theorem permission_iff (p t : FactStatus) :
    permission p t = .established ↔ p = .established ∨ t = .established :=
  either_established p t

theorem prohibition_iff (f m : FactStatus) :
    prohibition f m = .established ↔ f = .established ∧ m = .negated := by
  cases f <;> cases m <;> decide

theorem release_iff (p t c s : FactStatus) :
    releaseBasis p t c s = .established ↔
      (p = .established ∨ t = .established) ∧ (c = .established ∨ s = .established) := by
  simp [releaseBasis, anyListed, releaseEvidenceList, FactStatus.and_eq_established_iff, permission_iff, either_established]

example :
    prohibition .established .established = .negated ∧
    releaseBasis .negated .undetermined .established .negated = .undetermined ∧
    releaseBasis .negated .established .negated .established = .established := by decide

-- 合成的矛盾记录会同时命中两个依据，须复核事实。
example :
    permission .negated .established = .established ∧
    prohibition .established .negated = .established := by decide

/-! ## 第22条 有效期限与重新报检 -/

@[legal_source] def refilingText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_011", "2009-08-27", 22, "1"⟩
  quotation := "经检疫合格的动植物、动植物产品和其他检疫物，有下列情形之一的，货主或者其代理人应当重新报检：\n（一）更改输入国家或者地区，更改后的输入国家或者地区又有不同检疫要求的；\n（二）改换包装或者原未拼装后来拼装的；\n（三）超过检疫规定有效期限的。"

@[legal_model] def expired (elapsed validity : Nat) : FactStatus :=
  let limit : Bound := ⟨.gt, validity, .count, ⟨"出境检疫有效期限", "同一起点与单位的时长计数"⟩⟩
  FactStatus.ofBool (limit.holds elapsed)

@[legal_model] def expiryBinding := LegalModel.mk
  { source := refilingText
    methods := [.literal]
    conclusion := "第（三）项的超过采用严格大于，恰好到期不触发该项。"
    scopeNote := "仅比较已经核定的时长，不设统一有效期。"
    assumptions := ["同一起算点和计量单位，以自然数计量，未知时直接向重新报检规则传入未定。"]
    externalFacts := ["适用的有效期限及已过时长。"] }
  expired

/-- 重新报检事由按三项区分，第二项保留换包装与拼装变化的析取。 -/
@[legal_model, legal_non_action] inductive RefilingGround where
  | destination | packagingOrConsolidation | expiry
  deriving DecidableEq

@[legal_model] def refilingGrounds : LegalModel (List RefilingGround) :=
  ⟨{ source := refilingText
     methods := [.literal]
     conclusion := "重新报检事由按三项区分，第二项保留换包装与拼装变化的析取。"
     scopeNote := "仅列经检疫合格后的触发条件，各项事实另行核实。" },
   [.destination, .packagingOrConsolidation, .expiry]⟩

@[legal_model] def refilingGroundsMapping : LegalModel.EnumerationMapping refilingGrounds where
  entries :=
    [ ("更改输入国家或者地区，更改后的输入国家或者地区又有不同检疫要求的", [.destination]),
      ("改换包装或者原未拼装后来拼装的", [.packagingOrConsolidation]),
      ("超过检疫规定有效期限的", [.expiry]) ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def refile (qualified changed different repacked originallyPacked nowPacked
    overdue : FactStatus) : FactStatus :=
  qualified.and (anyListed refilingGrounds.expected fun
    | .destination => changed.and different
    | .packagingOrConsolidation => repacked.or (originallyPacked.not.and nowPacked)
    | .expiry => overdue)

@[legal_model] def refileBinding := LegalModel.mk
  { source := refilingText
    methods := [.literal]
    conclusion := "经检疫合格后，改换输入地且检疫要求不同、改换包装、原未拼装后来拼装、超期任一成立，货主或其代理人须重新报检。"
    scopeNote := "只判断本条义务，不推定除害处理合格已取得本条检疫合格认定，也不决定原证书效力。"
    externalFacts := ["检疫合格认定、输入国家或地区变更及要求差异、换包装、前后拼装状态和是否超期。"] }
  refile

theorem expired_iff (e v : Nat) : expired e v = .established ↔ v < e := by
  by_cases h : v < e <;> simp [expired, Bound.holds, FactStatus.ofBool, h]

theorem refile_iff (q c d r o n x : FactStatus) :
    refile q c d r o n x = .established ↔ q = .established ∧
      (((c = .established ∧ d = .established) ∨
      (r = .established ∨ (o = .negated ∧ n = .established))) ∨ x = .established) := by
  have hn : o.not = .established ↔ o = .negated := by cases o <;> decide
  simp [refile, anyListed, refilingGrounds, FactStatus.and_eq_established_iff, either_established, hn]

/-- 单改输入地而要求相同，分别检查尚在期限内（含端点）与刚刚超期。 -/
theorem expiry_boundary (e v : Nat) (h : e ≤ v) :
    refile .established .established .negated .negated .negated .negated (expired e v) = .negated ∧
    refile .established .established .negated .negated .negated .negated (expired (v+1) v) =
      .established := by
  simp [expired, Bound.holds, Nat.not_lt.mpr h, FactStatus.ofBool, refile, anyListed, refilingGrounds, FactStatus.and,
    FactStatus.or, FactStatus.not]

theorem consolidation_boundary (o : FactStatus) :
    refile .established .negated .negated .negated o .established .negated = o.not := by
  cases o <;> decide

theorem repacking_suffices (c d o n x : FactStatus) :
    refile .established c d .established o n x = .established := by
  exact (refile_iff ..).2 ⟨rfl, .inl (.inr (.inl rfl))⟩

/-- 无其他事由，改换输入地后须核实要求差异。 -/
theorem destination_difference (d : FactStatus) :
    refile .established .established d .negated .negated .negated .negated = d := by
  cases d <;> decide

example :
    expired 0 0 = .negated ∧ expired 9 10 = .negated ∧ expired 10 10 = .negated ∧
    expired 11 10 = .established := by decide


/-! ## NormVerify 逐条原文与抽取记录对照投影（第20、21、22条） -/

/-- 出境检疫第20—22条逐句规范条目分类，与既有可执行规则共同锚定原文。 -/
@[legal_model, legal_non_action] inductive ExportClause where
  | filingDuty
  | isolationSiteRule
  | portInspectionDuty
  | exitProhibitionRule
  | approvalRelease
  | customsReleaseProof
  | refilingDutyLead
  deriving DecidableEq, Repr

@[legal_model] def art20FilingClause : LegalModel (List ExportClause) :=
  filingBinding.withExpected [.filingDuty]
    (conclusion := "第20条第1款：货主或其代理人在动植物、动植物产品和其他检疫物出境前，须向口岸动植物检疫机关报检。")
    (scopeNote := "仅对照第20条第1款报检义务原文句段，实体要件与三态判断见 filing。")

@[legal_model] def art20FilingClauseMapping : LegalModel.EnumerationMapping art20FilingClause :=
  art20FilingClause.mapSingleExplicit "货主或者其代理人在动植物、动植物产品和其他检疫物出境前，向口岸动植物检疫机关报检" [.filingDuty]

@[norm_projection] def art20FilingProjection : LegalModel.EnumerationProjection art20FilingClause :=
  art20FilingClauseMapping.statement .duty "货主或者其代理人"
    (decode := art20FilingClauseMapping.decodeWrapped "货主或者其代理人在动植物、动植物产品和其他检疫物出境前，")
    (prerequisites := ["动植物、动植物产品和其他检疫物出境前"])
    (proceduralTiming := some "出境前")

@[legal_model] def art20IsolationClause : LegalModel (List ExportClause) :=
  isolationBinding.withExpected [.isolationSiteRule]
    (conclusion := "第20条第2款：出境前需经隔离检疫的动物，须在口岸动植物检疫机关指定的隔离场所检疫。")
    (scopeNote := "仅对照第20条第2款指定隔离场所程序句段，实体要件见 designatedSiteRequired。")

@[legal_model] def art20IsolationClauseMapping : LegalModel.EnumerationMapping art20IsolationClause :=
  art20IsolationClause.mapSingleExplicit "出境前需经隔离检疫的动物，在口岸动植物检疫机关指定的隔离场所检疫" [.isolationSiteRule]

@[norm_projection] def art20IsolationProjection : LegalModel.EnumerationProjection art20IsolationClause :=
  art20IsolationClauseMapping.statement .procedure "口岸动植物检疫机关"
    (decode := art20IsolationClauseMapping.decodeExact
      "在指定的隔离场所检疫"
      "出境前需经隔离检疫的动物，在口岸动植物检疫机关指定的隔离场所检疫")
    (prerequisites := ["出境前需经隔离检疫的动物"])
    (proceduralTiming := some "出境前")

@[legal_model] def art21InspectionClause : LegalModel (List ExportClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_011", "2009-08-27"⟩ 21 "1"
      "输出动植物、动植物产品和其他检疫物，由口岸动植物检疫机关实施检疫，")
    "第21条第1款首句：输出动植物、动植物产品和其他检疫物由口岸动植物检疫机关实施检疫。"
    "对应第21条第1款实施检疫职责句段，与准予出境及不准出境句段分列核验。"
    [.portInspectionDuty]

@[legal_model] def art21InspectionMapping : LegalModel.EnumerationMapping art21InspectionClause :=
  art21InspectionClause.mapSingleExplicit "输出动植物、动植物产品和其他检疫物，由口岸动植物检疫机关实施检疫" [.portInspectionDuty]

@[norm_projection] def art21InspectionProjection : LegalModel.EnumerationProjection art21InspectionClause :=
  art21InspectionMapping.statement .duty "口岸动植物检疫机关"
    (decode := art21InspectionMapping.decodeWrapped "输出动植物、动植物产品和其他检疫物，由口岸动植物检疫机关")
    (prerequisites := ["输出动植物、动植物产品和其他检疫物"])

@[legal_model] def art21ApprovalClause : LegalModel (List ExportClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_011", "2009-08-27"⟩ 21 "1"
      "经检疫合格或者经除害处理合格的，准予出境；")
    "第21条第1款准予出境句段：经检疫合格或经除害处理合格任一成立即准予出境。"
    "直接复用 Qualification 合格结果集合，与 permission 规则一致。"
    [.approvalRelease]

@[legal_model] def art21ApprovalMapping : LegalModel.EnumerationMapping art21ApprovalClause :=
  art21ApprovalClause.mapSingleExplicit "经检疫合格或者经除害处理合格的，准予出境" [.approvalRelease]

@[norm_projection] def art21ApprovalProjection : LegalModel.EnumerationProjection art21ApprovalClause :=
  art21ApprovalMapping.statement .permission "输出动植物、动植物产品和其他检疫物的货主或其代理人"
    (decode := art21ApprovalMapping.decodeWrapped "经检疫合格或者经除害处理合格的，")
    (prerequisites := ["经检疫合格或者经除害处理合格"])

@[legal_model] def art21ReleaseClause : LegalModel (List ExportClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_011", "2009-08-27"⟩ 21 "1"
      "海关凭口岸动植物检疫机关签发的检疫证书或者在报关单上加盖的印章验放。")
    "第21条第1款验放句段：海关凭检疫证书或在报关单上加盖的印章验放。"
    "直接复用 ReleaseEvidence 凭据集合，与 releaseBasis 规则一致。"
    [.customsReleaseProof]

@[legal_model] def art21ReleaseMapping : LegalModel.EnumerationMapping art21ReleaseClause :=
  art21ReleaseClause.mapSingleExplicit "海关凭口岸动植物检疫机关签发的检疫证书或者在报关单上加盖的印章验放" [.customsReleaseProof]

@[norm_projection] def art21ReleaseProjection : LegalModel.EnumerationProjection art21ReleaseClause :=
  art21ReleaseMapping.statement .duty "海关"
    (decode := art21ReleaseMapping.decodeWrapped "海关")
    (prerequisites := ["输出动植物、动植物产品和其他检疫物经检疫合格或者经除害处理合格"])

@[legal_model] def art21ProhibitionClause : LegalModel (List ExportClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_011", "2009-08-27"⟩ 21 "1"
      "检疫不合格又无有效方法作除害处理的，不准出境。")
    "第21条第1款末句：检疫不合格又无有效方法作除害处理的，不准出境。"
    "对应第21条不准出境禁令句段，实体三态判断见 prohibition。"
    [.exitProhibitionRule]

@[legal_model] def art21ProhibitionMapping : LegalModel.EnumerationMapping art21ProhibitionClause :=
  art21ProhibitionClause.mapSingleExplicit "检疫不合格又无有效方法作除害处理的，不准出境" [.exitProhibitionRule]

@[norm_projection] def art21ProhibitionProjection : LegalModel.EnumerationProjection art21ProhibitionClause :=
  art21ProhibitionMapping.statement .prohibition "输出动植物、动植物产品和其他检疫物的货主或其代理人"
    (decode := art21ProhibitionMapping.decodeWrapped "检疫不合格又无有效方法作除害处理的，不准")
    (prerequisites := ["检疫不合格又无有效方法作除害处理"])

@[legal_model] def art22RefilingLeadClause : LegalModel (List ExportClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_011", "2009-08-27"⟩ 22 "1"
      "经检疫合格的动植物、动植物产品和其他检疫物，有下列情形之一的，货主或者其代理人应当重新报检：")
    "第22条第1款统领句：经检疫合格的出境检疫物具备所列情形之一时，货主或其代理人应当重新报检。"
    "与既有 refilingGroundsMapping 三项事由共同覆盖第22条全部实质原文；三项子项在抽取侧仅合入 cond 字段，保留独立抽取复核标记。"
    [.refilingDutyLead]

@[legal_model] def art22RefilingLeadMapping : LegalModel.EnumerationMapping art22RefilingLeadClause :=
  art22RefilingLeadClause.mapSingleExplicit "经检疫合格的动植物、动植物产品和其他检疫物，有下列情形之一的，货主或者其代理人应当重新报检" [.refilingDutyLead]

@[norm_projection] def art22RefilingLeadProjection : LegalModel.EnumerationProjection art22RefilingLeadClause :=
  art22RefilingLeadMapping.statement .duty "货主或者其代理人"
    (decode := art22RefilingLeadMapping.decodeWrapped "经检疫合格的动植物、动植物产品和其他检疫物，有下列情形之一的，货主或者其代理人应当")
    (prerequisites := ["经检疫合格的动植物、动植物产品和其他检疫物，有下列情形之一的：（一）更改输入国家或者地区，更改后的输入国家或者地区又有不同检疫要求的；（二）改换包装或者原未拼装后来拼装的；（三）超过检疫规定有效期限的"])

end CnLaw.Semantics.Economic.PlantAnimalQuarantine.Export
