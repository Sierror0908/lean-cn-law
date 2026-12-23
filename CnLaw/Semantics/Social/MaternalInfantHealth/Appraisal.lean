import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国母婴保健法第四章（2017-11-04 第二次修正，修正决定自次日施行）

第25条分开检查设立权限和争议范围，第26条核对人员条件与聘任，第27条核对个案回避。
并读《中华人民共和国母婴保健法实施办法》（2023-07-20 第三次修订，司法部目录 LawID 1680）
第31条、第33条第1款。仅审查这些要件，不判断鉴定意见效力或申请期限。
法源 https://banshi.beijing.gov.cn/pubtask/bhyjs/baby/mybjf.pdf
配套 https://xzfg.moj.gov.cn/front/law/detail?LawID=1680
-/

namespace CnLaw.Semantics.Social.MaternalInfantHealth.Appraisal
open CnLaw CnLaw.Organization

/-! ## 第25条 -/

@[legal_source] def art25 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_011", "2017-11-04", ArticleId.ordinary 25, "1"⟩
  quotation := "县级以上地方人民政府可以设立医学技术鉴定组织，负责对婚前医学检查、遗传病诊断和产前诊断结果有异议的进行医学技术鉴定。"

/-- 主体须为地方人民政府；达到县级包括本级。 -/
@[legal_model] def mayEstablish (localGovernment countyOrAbove : FactStatus) :=
  localGovernment.and countyOrAbove

/-- 其他已知结果与尚不知结果类别（none）分开。 -/
@[legal_model, legal_non_action] inductive ResultKind where
  | premaritalExam | geneticDiagnosis | prenatalDiagnosis | other
  deriving DecidableEq

attribute [legal_auxiliary "非本条明列的结果类别"] ResultKind.other

@[legal_model] def resultKindsModel : LegalModel (List ResultKind) :=
  art25.literalModel
    "第 25 条明列三类可申请医学技术鉴定的异议结果类别。"
    "仅核对第 25 条明列的三类结果类别。"
    [.premaritalExam, .geneticDiagnosis, .prenatalDiagnosis]

@[legal_model] def resultKindsMapping : LegalModel.EnumerationMapping resultKindsModel :=
  resultKindsModel.mapAtoms [
    ("婚前医学检查", .premaritalExam),
    ("遗传病诊断", .geneticDiagnosis),
    ("产前诊断", .prenatalDiagnosis)]

/-- 对具体结果提出异议，独立于当地是否实际设立组织。 -/
@[legal_model] def inScope (kind : Option ResultKind) (objection : FactStatus) : FactStatus :=
  match kind with
  | none => FactStatus.undetermined.and objection
  | some .other => .negated
  | some _ => objection

@[legal_model] def scopeBinding :=
  LegalModel.mk { source := art25, methods := [.literal]
                  conclusion := "可以设立只授予权限；三类结果任一有异议即属本条鉴定事项。"
                  scopeNote := "不推定组织已设立，也不据此判定申请应予受理。"
                  externalFacts := ["设立机关性质、层级、结果类别和异议事实。"] }
    (mayEstablish, inScope)

theorem establishment_iff (g c : FactStatus) :
    mayEstablish g c = .established ↔ g = .established ∧ c = .established :=
  FactStatus.and_eq_established_iff g c

theorem disputed_result_iff (k : Option ResultKind) (o : FactStatus) :
    inScope k o = .established ↔ o = .established ∧
      (k = some .premaritalExam ∨ k = some .geneticDiagnosis ∨ k = some .prenatalDiagnosis) := by
  cases k with
  | none => cases o <;> decide
  | some k => cases k <;> cases o <;> decide

theorem unknown_result (o : FactStatus) :
    inScope none o = .undetermined ↔ o ≠ .negated := by
  cases o <;> decide

/-! ## 第26条与实施办法第31条 -/

@[legal_source] def art26p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_011", "2017-11-04", ArticleId.ordinary 26, "1"⟩
  quotation := "从事医学技术鉴定的人员，必须具有临床经验和医学遗传学知识，并具有主治医师以上的专业技术职务。"

@[legal_source] def countyRank : LawSource.SourceText where
  provision := ⟨.registered "1680", "2023-07-20", ArticleId.ordinary 31, "2"⟩
  quotation := "（一）县级母婴保健医学技术鉴定委员会成员应当具有主治医师以上专业技术职务；"

@[legal_source] def higherRank : LawSource.SourceText where
  provision := ⟨.registered "1680", "2023-07-20", ArticleId.ordinary 31, "2"⟩
  quotation := "（二）设区的市级和省级母婴保健医学技术鉴定委员会成员应当具有副主任医师以上专业技术职务。"

/-- 仅按实施办法明列层级归类；无法归类用 none。 -/
@[legal_model, legal_non_action] inductive Tier where
  | county | districtedCity | province
  deriving DecidableEq

/-- 分别为未达主治、已达主治未达副主任、已达副主任。 -/
@[legal_model, legal_non_action] inductive Rank where
  | belowAttending | attending | associateChiefOrAbove
  deriving DecidableEq

attribute [legal_auxiliary "未达到主治医师的职级状态"] Rank.belowAttending

@[legal_model] def tiersModel : LegalModel (List Tier) :=
  LegalModel.literal countyRank
    "实施办法第 31 条第 2 款明列三级母婴保健医学技术鉴定委员会层级。"
    "仅核对县级、设区的市级与省级三级委员会层级。"
    [.county, .districtedCity, .province]
    (supporting := [.companion higherRank "设区的市级与省级委员会层级。"])

@[legal_model] def tiersMapping : LegalModel.EnumerationMapping tiersModel :=
  tiersModel.mapAtoms [
    ("县级", .county),
    ("设区的市级", .districtedCity),
    ("省级", .province)]

@[legal_model] def ranksModel : LegalModel (List Rank) :=
  LegalModel.literal countyRank
    "实施办法第 31 条第 2 款明列两档专业技术职务下限。"
    "仅核对主治医师以上与副主任医师以上两档法定职级。"
    [.attending, .associateChiefOrAbove]
    (supporting := [.companion higherRank "设区的市级和省级委员会职级下限。"])

@[legal_model] def ranksMapping : LegalModel.EnumerationMapping ranksModel :=
  ranksModel.mapAtoms [
    ("主治医师以上", .attending),
    ("副主任医师以上", .associateChiefOrAbove)]

/-- 层级未明时，两端职级仍能确定是否满足这三个层级的职级条件。 -/
@[legal_model] def rankMet (tier : Option Tier) : Option Rank → FactStatus
  | none => .undetermined
  | some .belowAttending => .negated
  | some .associateChiefOrAbove => .established
  | some .attending => match tier with
    | some .county => .established
    | some _ => .negated
    | none => .undetermined

/-- 拟参加鉴定的委员须同时符合经验、知识和相应职级要求。 -/
@[legal_model] def qualified (t : Option Tier) (r : Option Rank)
    (clinical genetics : FactStatus) :=
  clinical.and (genetics.and (rankMet t r))

@[legal_model] def qualificationBinding :=
  LegalModel.mk { source := art26p1, methods := [.literal, .systematic]
                  conclusion := "经验和知识均不可缺；委员会层级决定是否须在主治基础上提高职级下限。"
                  scopeNote := "限于上述三级委员会中从事鉴定人员的专业条件。"
                  supporting := [⟨countyRank, .companionNorm, "县级含主治本级。"⟩,
                    ⟨higherRank, .companionNorm, "设区的市级及省级含副主任本级。"⟩]
                  assumptions := ["职级按两道门槛分组；未知层级表示三者之一尚待查明。"]
                  externalFacts := ["委员会层级、专业技术职务、临床经验和医学遗传学知识。"] }
    (qualified, rankMet)

theorem rank_iff (t : Option Tier) (r : Option Rank) :
    rankMet t r = .established ↔
      r = some .associateChiefOrAbove ∨ (r = some .attending ∧ t = some .county) := by
  cases r with
  | none => simp [rankMet]
  | some r => cases t with
    | none => cases r <;> decide
    | some t => cases t <;> cases r <;> decide

theorem qualification_iff (t : Option Tier) (r : Option Rank) (c g : FactStatus) :
    qualified t r c g = .established ↔ c = .established ∧ g = .established ∧
      (r = some .associateChiefOrAbove ∨ (r = some .attending ∧ t = some .county)) := by
  simp only [qualified, FactStatus.and_eq_established_iff, rank_iff]

theorem rank_unresolved_iff (t : Option Tier) (r : Option Rank) :
    rankMet t r = .undetermined ↔ r = none ∨ (r = some .attending ∧ t = none) := by
  cases t with
  | none => cases r with
    | none => decide
    | some r => cases r <;> decide
  | some t => cases r with
    | none => cases t <;> decide
    | some r => cases t <;> cases r <;> decide

@[legal_source] def art26p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_011", "2017-11-04", ArticleId.ordinary 26, "2"⟩
  quotation := "医学技术鉴定组织的组成人员，由卫生行政部门提名，同级人民政府聘任。"

@[legal_model] def appointment (healthNomination sameLevelGovernmentAppointment : FactStatus) :=
  healthNomination.and sameLevelGovernmentAppointment

@[legal_model] def appointmentBinding :=
  LegalModel.mk { source := art26p2, methods := [.literal]
                  conclusion := "提名与聘任分属不同机关，单有提名不能满足聘任程序。"
                  scopeNote := "只核对两个行为及主体，不判定任职效力。"
                  externalFacts := ["卫生行政部门提名、与该部门同级的人民政府聘任。"] }
    appointment

theorem appointment_iff (n a : FactStatus) :
    appointment n a = .established ↔ n = .established ∧ a = .established :=
  FactStatus.and_eq_established_iff n a

/-! ## 第27条与实施办法第33条第1款 -/

@[legal_source] def art27 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_011", "2017-11-04", ArticleId.ordinary 27, "1"⟩
  quotation := "医学技术鉴定实行回避制度。凡与当事人有利害关系，可能影响公正鉴定的人员，应当回避。"

@[legal_model] def mustRecuse (interest possibleBias : FactStatus) :=
  interest.and possibleBias

@[legal_model] def recusalBinding :=
  LegalModel.mk { source := art27, methods := [.literal]
                  conclusion := "利害关系与可能影响公正共同触发回避，无须证明已发生不公。"
                  scopeNote := "仅判断本条所列义务；未触发不授予参加资格。"
                  externalFacts := ["与当事人的利害关系及其可能影响公正鉴定的评价。"] }
    mustRecuse

theorem recusal_iff (i b : FactStatus) :
    mustRecuse i b = .established ↔ i = .established ∧ b = .established :=
  FactStatus.and_eq_established_iff i b

theorem recusal_pending_iff (i b : FactStatus) :
    mustRecuse i b = .undetermined ↔
      (i = .undetermined ∧ b ≠ .negated) ∨ (b = .undetermined ∧ i ≠ .negated) := by
  cases i <;> cases b <;> decide

@[legal_source] def rule33 : LawSource.SourceText where
  provision := ⟨.registered "1680", "2023-07-20", ArticleId.ordinary 33, "1"⟩
  quotation := "母婴保健医学技术鉴定委员会进行医学鉴定时须有5名以上相关专业医学技术鉴定委员会成员参加。"

/-- 其他实际参加的相关专业委员人数，加上一名拟参加的相关专业委员。
仅在遵守回避义务、无其他出席障碍的场景预测人数是否足够。 -/
@[legal_model] def quorum (others : Nat) (interest possibleBias : FactStatus) : FactStatus :=
  if 5 ≤ others then .established
  else if others + 1 < 5 then .negated
  else (mustRecuse interest possibleBias).not

@[legal_model] def quorumBinding :=
  LegalModel.mk { source := rule33, methods := [.literal, .systematic]
                  conclusion := "五人含本数；恰有四名其他参加者时，第五人是否须回避决定能否达到人数下限。"
                  scopeNote := "只预测人数，不据人数充足免除回避，也不推断违法参会的效力。"
                  supporting := [⟨art27, .relatedProvision, "依法回避者不参加本次鉴定。"⟩]
                  assumptions := ["另有一名拟参加者，若无本条回避事由即参加，否则退出。"]
                  externalFacts := ["其他实际参加的相关专业委员去重人数、拟参加者的身份与回避事实。"] }
    quorum

/-- 任意人数下，回避事实只可能在四人处改变人数判断。 -/
theorem quorum_cases (n : Nat) (i b : FactStatus) :
    (n < 4 → quorum n i b = .negated) ∧
    (n = 4 → quorum n i b = (mustRecuse i b).not) ∧
    (5 ≤ n → quorum n i b = .established) := by
  unfold quorum
  split <;> try split
  all_goals simp_all <;> omega

theorem quorum_pending_iff (n : Nat) (i b : FactStatus) :
    quorum n i b = .undetermined ↔ n = 4 ∧ mustRecuse i b = .undetermined := by
  unfold quorum
  split
  · simp [show n ≠ 4 by omega]
  split
  · simp [show n ≠ 4 by omega]
  simp only [show n = 4 by omega, true_and]
  cases mustRecuse i b <;> decide

/-- 合成对照：主治在县级达标，换至设区市即不达标；副主任以上在省级仍需遗传学知识。 -/
theorem credential_examples :
    qualified (some .county) (some .attending) .established .established = .established ∧
    qualified (some .districtedCity) (some .attending) .established .established = .negated ∧
    qualified (some .province) (some .associateChiefOrAbove) .established .negated = .negated ∧
    appointment .established .negated = .negated := by decide

/-- 同一第五人，改变公正性风险；即使其应回避，另有五人仍够数。 -/
theorem quorum_examples :
    quorum 3 .negated .negated = .negated ∧
    quorum 4 .established .negated = .established ∧
    quorum 4 .established .undetermined = .undetermined ∧
    quorum 4 .established .established = .negated ∧
    quorum 5 .established .established = .established := by decide


/-! ## NormVerify 逐条原文—规则对照投影（第 25、26、27 条） -/

/-- 第 25、26、27 条逐条机器核验规范项。 -/
@[legal_model, legal_non_action] inductive AppraisalNormClause where
  | art25p1r0
  | art26p1r0
  | art26p2r0
  | art27p1r0
  | art27p1TruncSeg0
  deriving DecidableEq

-- 第 25 条
@[legal_model] def nvart25p1r0Model : LegalModel (List AppraisalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_011", "2017-11-04"⟩ 25 "1" "县级以上地方人民政府可以设立医学技术鉴定组织，负责对婚前医学检查、遗传病诊断和产前诊断结果有异议的进行医学技术鉴定。").literalModel
    "第 25 条第 1 款/项规范（记录 0）。"
    "仅核对第 25 条第 1 款/项对应规范。"
    [.art25p1r0]

@[legal_model] def nvart25p1r0Mapping : LegalModel.EnumerationMapping nvart25p1r0Model :=
  nvart25p1r0Model.mapSingleExplicit "县级以上地方人民政府可以设立医学技术鉴定组织，负责对婚前医学检查、遗传病诊断和产前诊断结果有异议的进行医学技术鉴定" [.art25p1r0]

@[norm_projection] def nvart25p1r0Projection : LegalModel.EnumerationProjection nvart25p1r0Model :=
  nvart25p1r0Mapping.statement .authority "县级以上地方人民政府"
    (decode := nvart25p1r0Mapping.decodeExact "设立医学技术鉴定组织，负责对婚前医学检查、遗传病诊断和产前诊断结果有异议的进行医学技术鉴定" "县级以上地方人民政府可以设立医学技术鉴定组织，负责对婚前医学检查、遗传病诊断和产前诊断结果有异议的进行医学技术鉴定")

-- 第 26 条
@[legal_model] def nvart26p1r0Model : LegalModel (List AppraisalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_011", "2017-11-04"⟩ 26 "1" "从事医学技术鉴定的人员，必须具有临床经验和医学遗传学知识，并具有主治医师以上的专业技术职务。").literalModel
    "第 26 条第 1 款/项规范（记录 0）。"
    "仅核对第 26 条第 1 款/项对应规范。"
    [.art26p1r0]

@[legal_model] def nvart26p1r0Mapping : LegalModel.EnumerationMapping nvart26p1r0Model :=
  nvart26p1r0Model.mapSingleExplicit "从事医学技术鉴定的人员，必须具有临床经验和医学遗传学知识，并具有主治医师以上的专业技术职务" [.art26p1r0]

@[norm_projection] def nvart26p1r0Projection : LegalModel.EnumerationProjection nvart26p1r0Model :=
  nvart26p1r0Mapping.statement .duty "从事医学技术鉴定的人员"
    (decode := nvart26p1r0Mapping.decodeExact "必须具有临床经验和医学遗传学知识，并具有主治医师以上的专业技术职务" "从事医学技术鉴定的人员，必须具有临床经验和医学遗传学知识，并具有主治医师以上的专业技术职务")

@[legal_model] def nvart26p2r0Model : LegalModel (List AppraisalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_011", "2017-11-04"⟩ 26 "2" "医学技术鉴定组织的组成人员，由卫生行政部门提名，同级人民政府聘任。").literalModel
    "第 26 条第 2 款/项规范（记录 0）。"
    "仅核对第 26 条第 2 款/项对应规范。"
    [.art26p2r0]

@[legal_model] def nvart26p2r0Mapping : LegalModel.EnumerationMapping nvart26p2r0Model :=
  nvart26p2r0Model.mapSingleExplicit "医学技术鉴定组织的组成人员，由卫生行政部门提名，同级人民政府聘任" [.art26p2r0]

@[norm_projection] def nvart26p2r0Projection : LegalModel.EnumerationProjection nvart26p2r0Model :=
  nvart26p2r0Mapping.statement .procedure "卫生行政部门、同级人民政府"
    (decode := nvart26p2r0Mapping.decodeExact "医学技术鉴定组织的组成人员由卫生行政部门提名，同级人民政府聘任" "医学技术鉴定组织的组成人员，由卫生行政部门提名，同级人民政府聘任")

-- 第 27 条
@[legal_model] def nvart27p1r0Model : LegalModel (List AppraisalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_011", "2017-11-04"⟩ 27 "1" "凡与当事人有利害关系，可能影响公正鉴定的人员，应当回避。").literalModel
    "第 27 条第 1 款/项规范（记录 0）。"
    "仅核对第 27 条第 1 款/项对应规范。"
    [.art27p1r0]

@[legal_model] def nvart27p1r0Mapping : LegalModel.EnumerationMapping nvart27p1r0Model :=
  nvart27p1r0Model.mapSingleExplicit "凡与当事人有利害关系，可能影响公正鉴定的人员，应当回避" [.art27p1r0]

@[norm_projection] def nvart27p1r0Projection : LegalModel.EnumerationProjection nvart27p1r0Model :=
  nvart27p1r0Mapping.statement .duty "与当事人有利害关系，可能影响公正鉴定的人员"
    (decode := nvart27p1r0Mapping.decodeExact "应当回避" "凡与当事人有利害关系，可能影响公正鉴定的人员，应当回避")
    (prerequisites := ["与当事人有利害关系，可能影响公正鉴定"])

@[legal_model] def nvart27p1TruncSeg0Model : LegalModel (List AppraisalNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_011", "2017-11-04"⟩ 27 "1" "医学技术鉴定实行回避制度。").literalModel
    "第 27 条第 1 款上游抽取截断片段的本地完整映射。"
    "仅核对第 27 条第 1 款上游抽取截断正文。"
    [.art27p1TruncSeg0]

@[legal_model] def nvart27p1TruncSeg0Mapping : LegalModel.EnumerationMapping nvart27p1TruncSeg0Model :=
  nvart27p1TruncSeg0Model.mapSingleExplicit "医学技术鉴定实行回避制度" [.art27p1TruncSeg0]

end CnLaw.Semantics.Social.MaternalInfantHealth.Appraisal
