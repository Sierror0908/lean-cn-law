import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》进口报检、接受检验与擅自销售使用
2021-04-29 第五次修正并施行，第11、12、13、21条及第32条进口分支。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_c7eb1ede24c3424795bbcf3c7e6bb60a.html
第32条参照《中华人民共和国进出口商品检验法实施条例》第42条（2026-08-08
第六次修订，2026-08-15施行）。https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1829

同一批进口商品。mandatory 由外部核定是否属于本法规定必须经商检机构检验的范围，
须先查目录、免验及其他机构检验的特别安排。履行项表示义务适用且满足所列条件。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.Imports
open CnLaw CnLaw.Organization

@[legal_source] def filingText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_008", "2021-04-29", 11, "1"⟩
  quotation := "本法规定必须经商检机构检验的进口商品的收货人或者其代理人，应当向报关地的商检机构报检。"

@[legal_source] def letterText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_008", "2021-04-29", 21, "1"⟩
  quotation := "为进出口货物的收发货人办理报检手续的代理人办理报检手续时应当向商检机构提交授权委托书。"

/-- 第11条的报检主体和受理机关，另查第21条代理人未提交授权委托书。
单次报检的办理人及报检地须指向同一次行为。 -/
@[legal_model] def filing (mandatory consigneeFiled agentFiled atCustomsPlace letter : FactStatus) :
    FactStatus × FactStatus :=
  (mandatory.and ((consigneeFiled.or agentFiled).and atCustomsPlace), agentFiled.and letter.not)

@[legal_model] def filingRule := LegalModel.mk
  { source := filingText
    supporting := [⟨letterText, .relatedProvision, "代理人办理报检手续时的独立交件义务。"⟩]
    methods := [.literal, .systematic]
    conclusion := "法定进口报检查收货人或其代理人向报关地商检机构报检。代理人办理报检手续另须提交授权委托书。"
    scopeNote := "第一项只核对第11条，不代表手续齐全。第二项不以法定检验为前提，不从缺少委托书推定没有代理权或未报检。"
    externalFacts := ["法定检验范围、收货人或其代理人实际向商检机构报检、机关是否在报关地、办理时是否提交授权委托书。"] }
  filing

@[legal_auxiliary "仅为三值析取的真值表，用于展开不同条文的成立条件"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem filing_iff (m c a p l : FactStatus) :
    (filing m c a p l).1 = .established ↔
      m = .established ∧ (c = .established ∨ a = .established) ∧ p = .established := by
  simp only [filing, FactStatus.and_eq_established_iff, either_iff]

theorem missing_letter_iff (m c a p l : FactStatus) :
    (filing m c a p l).2 = .established ↔ a = .established ∧ l = .negated := by
  simp only [filing]
  cases a <;> cases l <;> decide

theorem agency_at_wrong_place (m l : FactStatus) :
    filing m .negated .established .negated l = (.negated, l.not) := by
  cases m <;> cases l <;> decide

example : filing .established .negated .established .established .negated =
    (.established, .established) ∧
    filing .negated .negated .established .established .undetermined =
      (.negated, .undetermined) := by decide

@[legal_source] def examinationText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_008", "2021-04-29", 12, "1"⟩
  quotation := "本法规定必须经商检机构检验的进口商品的收货人或者其代理人，应当在商检机构规定的地点和期限内，接受商检机构对进口商品的检验。商检机构应当在国家商检部门统一规定的期限内检验完毕，并出具检验证单。"

/-- 分别核对收货人一方接受检验、商检机构完成检验和出证。
两个期限按不同规定独立核定。 -/
@[legal_model] def examination (mandatory properParty place timely completedInTime issued : FactStatus) :
    FactStatus × FactStatus :=
  (mandatory.and (properParty.and (place.and timely)), mandatory.and (completedInTime.and issued))

@[legal_model] def examinationRule := LegalModel.mk
  { source := examinationText
    methods := [.literal]
    conclusion := "收货人或其代理人须在商检机构规定的地点和期限内接受检验。商检机构须在国家商检部门统一规定的期限内检验完毕，并出具检验证单。"
    scopeNote := "不把报关地当作指定检验地，不以出证推断合格，不另设出证期限。"
    externalFacts := ["法定检验范围、接受商检机构检验的主体、地点与期限、机构是否按期完检以及是否出证。"] }
  examination

theorem examination_iff (m a p t c i : FactStatus) :
    ((examination m a p t c i).1 = .established ↔ m = .established ∧ a = .established ∧
      p = .established ∧ t = .established) ∧
    ((examination m a p t c i).2 = .established ↔ m = .established ∧ c = .established ∧
      i = .established) := by
  simp only [examination, FactStatus.and_eq_established_iff, and_self]

/-- 在报关地报检，不足以证明在指定地点接受检验。 -/
theorem distinct_places (p i : FactStatus) :
    (filing .established .established .negated .established .undetermined).1 = .established ∧
    examination .established .established p .established .established i = (p, i) := by
  cases p <;> cases i <;> decide

@[legal_source] def claimText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_008", "2021-04-29", 13, "1"⟩
  quotation := "本法规定必须经商检机构检验的进口商品以外的进口商品的收货人，发现进口商品质量不合格或者残损短缺，需要由商检机构出证索赔的，应当向商检机构申请检验出证。"

/-- 收货人已发现质量不合格，或已发现残损短缺，且索赔需商检机构出证。 -/
@[legal_model] def claimApplication (mandatory qualityIssue damageOrShortage needsProof : FactStatus) :
    FactStatus :=
  mandatory.not.and ((qualityIssue.or damageOrShortage).and needsProof)

@[legal_model] def claimRule := LegalModel.mk
  { source := claimText
    methods := [.literal]
    conclusion := "法定商检范围以外，收货人发现法定问题且需要商检机构出证索赔的，应向商检机构申请检验出证。"
    scopeNote := "只查第13条申请义务，不将其排除解释为禁止申请、无需其他检验或索赔不能成立。"
    externalFacts := ["法定检验范围、收货人是否发现质量不合格或者残损短缺、是否需要商检机构出证索赔。"] }
  claimApplication

theorem claim_iff (m q d n : FactStatus) :
    claimApplication m q d n = .established ↔
      m = .negated ∧ (q = .established ∨ d = .established) ∧ n = .established := by
  have h : m.not = .established ↔ m = .negated := by cases m <;> decide
  simp only [claimApplication, FactStatus.and_eq_established_iff, either_iff, h]

theorem scope_unresolved (q : FactStatus) :
    (filing .undetermined .established .negated .established .undetermined).1 = .undetermined ∧
    claimApplication .undetermined q .established .established = .undetermined := by
  cases q <;> decide

example : claimApplication .negated .established .negated .established = .established ∧
    claimApplication .negated .established .established .negated = .negated ∧
    claimApplication .established .established .negated .established = .negated := by decide

@[legal_source] def penaltyText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_008", "2021-04-29", 32, "1"⟩
  quotation := "违反本法规定，将必须经商检机构检验的进口商品未报经检验而擅自销售或者使用的，或者将必须经商检机构检验的出口商品未报经检验合格而擅自出口的，由商检机构没收违法所得，并处货值金额百分之五以上百分之二十以下的罚款；构成犯罪的，依法追究刑事责任。"

@[legal_source] def implementingText : LawSource.SourceText where
  provision := ⟨.pending "import-export-inspection-rules-2026" "中华人民共和国进出口商品检验法实施条例",
                "2026-08-15", 42, "1"⟩
  quotation := "擅自销售、使用未报检或者未经检验的属于法定检验的进口商品，或者擅自销售、使用应当申请进口验证而未申请的进口商品的，由出入境检验检疫机构没收违法所得，并处商品货值金额5%以上20%以下罚款；构成犯罪的，依法追究刑事责任。"

/-- 第32条进口分支。报检、经检验是截至擅自销售或使用时的独立认定。
不得直接把上游某一手续不符当作未报检，也不得把检验不合格当作未经检验。 -/
@[legal_model] def sanction (mandatory filed inspected soldWithoutLeave usedWithoutLeave : FactStatus) :
    FactStatus :=
  mandatory.and ((filed.not.or inspected.not).and (soldWithoutLeave.or usedWithoutLeave))

@[legal_model] def sanctionRule := LegalModel.mk
  { source := penaltyText
    supporting := [⟨implementingText, .relatedProvision, "第42条在法定检验的进口商品分支中将未报检和未经检验并列。"⟩]
    methods := [.literal, .systematic]
    conclusion := "法定检验进口商品未报检或未经检验，擅自销售或使用的，由商检机构没收违法所得并处罚款。"
    scopeNote := "仅查该分支，不及另行验证、已检不合格的处置、出口或刑责。未得出处罚依据不等于准许销售使用。"
    assumptions := ["按实施条例第42条解释未报经检验，仅用于相应版本适用的案件。"]
    externalFacts := ["法定检验范围、已依法报检与经检验的认定、擅自销售或使用。违法所得及减免事由另核。"] }
  sanction

theorem sanction_iff (m f i s u : FactStatus) :
    sanction m f i s u = .established ↔
      m = .established ∧ (f = .negated ∨ i = .negated) ∧
        (s = .established ∨ u = .established) := by
  have no (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [sanction, FactStatus.and_eq_established_iff, either_iff, no]

theorem filing_alone (i : FactStatus) :
    sanction .established .established i .negated .established = i.not := by
  cases i <;> decide

theorem no_unauthorized_act (m f i : FactStatus) :
    sanction m f i .negated .negated = .negated := by
  cases m <;> cases f <;> cases i <;> decide

/-- 已触发本条时，核验建议罚款是否落入闭区间。按整数分交叉相乘，不擅自取整。
零货值转复核，不用零元罚款替代并处义务。 -/
@[legal_model] def inBand (value : Option Nat) (fine : Nat) : FactStatus :=
  match value with
  | none | some 0 => .undetermined
  | some (v + 1) => .ofBool (decide (5 * (v + 1) ≤ 100 * fine ∧ 100 * fine ≤ 20 * (v + 1)))

@[legal_model] def fineRule := LegalModel.mk
  { source := penaltyText
    methods := [.literal]
    conclusion := "第32条并处罚款为货值的百分之五至百分之二十，包含两端。"
    scopeNote := "给定进口分支处罚成立，仅检验比例，不推定裁量结果。整分无解须复核计量与取整依据。"
    assumptions := ["只对已核定的正货值检验整分候选。零货值或货值缺证保留待核。"]
    externalFacts := ["该批商品的货值和候选罚款，均以人民币分表示。"] }
  inBand

theorem fine_iff (v f : Nat) :
    inBand (some v) f = .established ↔ 0 < v ∧ v ≤ 20 * f ∧ 5 * f ≤ v := by
  cases v with
  | zero => simp [inBand]
  | succ v =>
    by_cases h : 5 * (v + 1) ≤ 100 * f ∧ 100 * f ≤ 20 * (v + 1)
    · simp [inBand, FactStatus.ofBool, h]
      omega
    · simp [inBand, FactStatus.ofBool, h]
      omega

theorem integer_fine_exists (v : Nat) :
    (∃ f, inBand (some v) f = .established) ↔ 5 ≤ v := by
  constructor
  · rintro ⟨f, hf⟩
    rw [fine_iff] at hf
    omega
  · intro hv
    refine ⟨v / 5, (fine_iff _ _).mpr ?_⟩
    omega

theorem valuation_pending (v : Option Nat) (f : Nat) :
    inBand v f = .undetermined ↔ v = none ∨ v = some 0 := by
  rcases v with _ | (_ | n)
  · simp [inBand]
  · simp [inBand]
  · by_cases h : 5 * (n + 1) ≤ 100 * f ∧ 100 * f ≤ 20 * (n + 1) <;>
      simp [inBand, FactStatus.ofBool, h]

example :
    sanction .established .negated .undetermined .established .negated = .established ∧
    sanction .established .established .undetermined .established .negated = .undetermined ∧
    inBand (some 4) 1 = .negated ∧ inBand (some 5) 1 = .established ∧
    inBand (some 100) 4 = .negated ∧ inBand (some 100) 5 = .established ∧
    inBand (some 100) 20 = .established ∧ inBand (some 100) 21 = .negated ∧
    inBand (some 101) 5 = .negated ∧ inBand (some 101) 6 = .established := by decide


/-! ## NormVerify 逐条结构化对照投影 -/

/-- 本模块已建模条款的逐条结构化规范分句索引（供 NormVerify 机器对照核验）。 -/
@[legal_model, legal_non_action] inductive InspectionImportsNormClause where
  | art11_r0
  | art12_r0
  | art12_r1
  | art13_r0
  | art21_r0
  | art32_u0
  | art32_r0
  | art32_r1
  deriving DecidableEq

@[legal_model] def ieimpArt11R0Model : LegalModel (List InspectionImportsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_008", "2021-04-29"⟩ 11 "1"
    "本法规定必须经商检机构检验的进口商品的收货人或者其代理人，应当向报关地的商检机构报检。").literalModel
    "第11条第1款规定：本法规定必须经商检机构检验的进口商品的收货人或者其代理人——应当向报关地的商检机构报检。"
    "仅核对第11条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art11_r0]

@[legal_model] def ieimpArt11R0Mapping : LegalModel.EnumerationMapping ieimpArt11R0Model :=
  ieimpArt11R0Model.mapSingleExplicit "本法规定必须经商检机构检验的进口商品的收货人或者其代理人，应当向报关地的商检机构报检" [.art11_r0]

@[norm_projection] def ieimpArt11R0Projection : LegalModel.EnumerationProjection ieimpArt11R0Model :=
  ieimpArt11R0Mapping.statement .duty "本法规定必须经商检机构检验的进口商品的收货人或者其代理人"
    (decode := ieimpArt11R0Mapping.decodeExact "应当向报关地的商检机构报检"
      "本法规定必须经商检机构检验的进口商品的收货人或者其代理人，应当向报关地的商检机构报检")
    (prerequisites := ["进口商品属于本法规定必须经商检机构检验的商品"])

@[legal_model] def ieimpArt12R0Model : LegalModel (List InspectionImportsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_008", "2021-04-29"⟩ 12 "1"
    "本法规定必须经商检机构检验的进口商品的收货人或者其代理人，应当在商检机构规定的地点和期限内，接受商检机构对进口商品的检验。").literalModel
    "第12条第1款规定：本法规定必须经商检机构检验的进口商品的收货人或者其代理人——应当在商检机构规定的地点和期限内，接受商检机构对进口商品的检验。"
    "仅核对第12条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art12_r0]

@[legal_model] def ieimpArt12R0Mapping : LegalModel.EnumerationMapping ieimpArt12R0Model :=
  ieimpArt12R0Model.mapSingleExplicit "本法规定必须经商检机构检验的进口商品的收货人或者其代理人，应当在商检机构规定的地点和期限内，接受商检机构对进口商品的检验" [.art12_r0]

@[norm_projection] def ieimpArt12R0Projection : LegalModel.EnumerationProjection ieimpArt12R0Model :=
  ieimpArt12R0Mapping.statement .duty "本法规定必须经商检机构检验的进口商品的收货人或者其代理人"
    (decode := ieimpArt12R0Mapping.decodeExact "应当在商检机构规定的地点和期限内，接受商检机构对进口商品的检验"
      "本法规定必须经商检机构检验的进口商品的收货人或者其代理人，应当在商检机构规定的地点和期限内，接受商检机构对进口商品的检验")
    (prerequisites := ["进口商品属于本法规定必须经商检机构检验的商品"])
    (proceduralTiming := some "商检机构规定的期限内")

@[legal_model] def ieimpArt12R1Model : LegalModel (List InspectionImportsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_008", "2021-04-29"⟩ 12 "1"
    "商检机构应当在国家商检部门统一规定的期限内检验完毕，并出具检验证单。").literalModel
    "第12条第1款规定：商检机构——应当在国家商检部门统一规定的期限内检验完毕，并出具检验证单。"
    "仅核对第12条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art12_r1]

@[legal_model] def ieimpArt12R1Mapping : LegalModel.EnumerationMapping ieimpArt12R1Model :=
  ieimpArt12R1Model.mapSingleExplicit "商检机构应当在国家商检部门统一规定的期限内检验完毕，并出具检验证单" [.art12_r1]

@[norm_projection] def ieimpArt12R1Projection : LegalModel.EnumerationProjection ieimpArt12R1Model :=
  ieimpArt12R1Mapping.statement .duty "商检机构"
    (decode := ieimpArt12R1Mapping.decodeExact "应当在国家商检部门统一规定的期限内检验完毕，并出具检验证单"
      "商检机构应当在国家商检部门统一规定的期限内检验完毕，并出具检验证单")
    (proceduralTiming := some "国家商检部门统一规定的期限内")

@[legal_model] def ieimpArt13R0Model : LegalModel (List InspectionImportsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_008", "2021-04-29"⟩ 13 "1"
    "本法规定必须经商检机构检验的进口商品以外的进口商品的收货人，发现进口商品质量不合格或者残损短缺，需要由商检机构出证索赔的，应当向商检机构申请检验出证。").literalModel
    "第13条第1款规定：进口商品的收货人——向商检机构申请检验出证。"
    "仅核对第13条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art13_r0]

@[legal_model] def ieimpArt13R0Mapping : LegalModel.EnumerationMapping ieimpArt13R0Model :=
  ieimpArt13R0Model.mapSingleExplicit "本法规定必须经商检机构检验的进口商品以外的进口商品的收货人，发现进口商品质量不合格或者残损短缺，需要由商检机构出证索赔的，应当向商检机构申请检验出证"
  [.art13_r0]

@[norm_projection] def ieimpArt13R0Projection : LegalModel.EnumerationProjection ieimpArt13R0Model :=
  ieimpArt13R0Mapping.statement .duty "进口商品的收货人"
    (decode := ieimpArt13R0Mapping.decodeExact "向商检机构申请检验出证"
      "本法规定必须经商检机构检验的进口商品以外的进口商品的收货人，发现进口商品质量不合格或者残损短缺，需要由商检机构出证索赔的，应当向商检机构申请检验出证")
    (prerequisites := ["发现进口商品质量不合格或者残损短缺", "需要由商检机构出证索赔", "商品属于本法规定必须经商检机构检验的进口商品以外的进口商品"])

@[legal_model] def ieimpArt21R0Model : LegalModel (List InspectionImportsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_008", "2021-04-29"⟩ 21 "1"
    "为进出口货物的收发货人办理报检手续的代理人办理报检手续时应当向商检机构提交授权委托书。").literalModel
    "第21条第1款规定：为进出口货物的收发货人办理报检手续的代理人——向商检机构提交授权委托书。"
    "仅核对第21条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art21_r0]

@[legal_model] def ieimpArt21R0Mapping : LegalModel.EnumerationMapping ieimpArt21R0Model :=
  ieimpArt21R0Model.mapSingleExplicit "为进出口货物的收发货人办理报检手续的代理人办理报检手续时应当向商检机构提交授权委托书" [.art21_r0]

@[norm_projection] def ieimpArt21R0Projection : LegalModel.EnumerationProjection ieimpArt21R0Model :=
  ieimpArt21R0Mapping.statement .duty "为进出口货物的收发货人办理报检手续的代理人"
    (decode := ieimpArt21R0Mapping.decodeExact "向商检机构提交授权委托书"
      "为进出口货物的收发货人办理报检手续的代理人办理报检手续时应当向商检机构提交授权委托书")
    (prerequisites := ["办理报检手续时"])

@[legal_model] def ieimpArt32U0Model : LegalModel (List InspectionImportsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_008", "2021-04-29"⟩ 32 "1"
    "违反本法规定，将必须经商检机构检验的进口商品未报经检验而擅自销售或者使用的，或者将必须经商检机构检验的出口商品未报经检验合格而擅自出口的，").literalModel
    "第32条第1款（项）原文规范内容：违反本法规定，将必须经商检机构检验的进口商品未报经检验而擅自销售或者使用的，或者将必须经商检机构检验的出口商品未报经检验合格而擅自出口的。"
    "补齐第32条第1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art32_u0]

@[legal_model] def ieimpArt32U0Mapping : LegalModel.EnumerationMapping ieimpArt32U0Model :=
  ieimpArt32U0Model.mapSingleExplicit "违反本法规定，将必须经商检机构检验的进口商品未报经检验而擅自销售或者使用的，或者将必须经商检机构检验的出口商品未报经检验合格而擅自出口的"
  [.art32_u0]

@[legal_model] def ieimpArt32R0Model : LegalModel (List InspectionImportsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_008", "2021-04-29"⟩ 32 "1"
    "由商检机构没收违法所得，并处货值金额百分之五以上百分之二十以下的罚款").literalModel
    "第32条第1款规定：商检机构——没收违法所得，并处货值金额百分之五以上百分之二十以下的罚款。"
    "仅核对第32条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art32_r0]

@[legal_model] def ieimpArt32R0Mapping : LegalModel.EnumerationMapping ieimpArt32R0Model :=
  ieimpArt32R0Model.mapSingleExplicit "由商检机构没收违法所得，并处货值金额百分之五以上百分之二十以下的罚款" [.art32_r0]

@[norm_projection] def ieimpArt32R0Projection : LegalModel.EnumerationProjection ieimpArt32R0Model :=
  ieimpArt32R0Mapping.statement .penalty "商检机构"
    (decode := ieimpArt32R0Mapping.decodeExact "没收违法所得，并处货值金额百分之五以上百分之二十以下的罚款"
      "由商检机构没收违法所得，并处货值金额百分之五以上百分之二十以下的罚款")
    (prerequisites := ["将必须经商检机构检验的进口商品未报经检验而擅自销售或者使用，或者将必须经商检机构检验的出口商品未报经检验合格而擅自出口"])
    (quantityConstraint := some "货值金额百分之五以上百分之二十以下")

@[legal_model] def ieimpArt32R1Model : LegalModel (List InspectionImportsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_008", "2021-04-29"⟩ 32 "1"
    "构成犯罪的，依法追究刑事责任。").literalModel
    "第32条第1款规定：构成犯罪的——依法追究刑事责任。"
    "仅核对第32条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art32_r1]

@[legal_model] def ieimpArt32R1Mapping : LegalModel.EnumerationMapping ieimpArt32R1Model :=
  ieimpArt32R1Model.mapSingleExplicit "构成犯罪的，依法追究刑事责任" [.art32_r1]

@[norm_projection] def ieimpArt32R1Projection : LegalModel.EnumerationProjection ieimpArt32R1Model :=
  ieimpArt32R1Mapping.statement .penalty "构成犯罪的"
    (decode := ieimpArt32R1Mapping.decodeExact "依法追究刑事责任"
      "构成犯罪的，依法追究刑事责任")
    (prerequisites := ["构成犯罪"])

end CnLaw.Semantics.Economic.ImportExportInspection.Imports
