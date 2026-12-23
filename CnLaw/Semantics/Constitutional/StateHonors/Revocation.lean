import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国家勋章和国家荣誉称号法》第十三、十八条
2015 年 12 月 27 日通过、公布，依第二十一条自 2016 年 1 月 1 日施行。
[主席令第三十八号及法律全文](https://hrss.qingdao.gov.cn/zcfg_47/flfggz_47/202206/t20220613_6133385.shtml)

先判断第十八条的撤销决定及公告条件，再核对第十三条的终身享有例外。
每次针对同一在世获得者的同一项国家勋章或国家荣誉称号。三值输入保留未核事实。
-/

namespace CnLaw.Semantics.StateHonors
open CnLaw CnLaw.Organization

/-- sentenced 指因犯罪被依法判处刑罚，other 指其他严重违法、违纪等行为，
harm 指继续享有将严重损害国家最高荣誉的声誉。输出为全国人大常委会
决定撤销并予以公告的实体条件是否具备，不记录机关是否已经行动。 -/
@[legal_model] def revocationGrounds (sentenced other harm : FactStatus) : FactStatus :=
  (sentenced.or other).and harm

@[legal_source] def art18 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_041", "2015-12-27", .ordinary 18, "1"⟩
  quotation := "国家勋章和国家荣誉称号获得者因犯罪被依法判处刑罚或者有其他严重违法、违纪等行为，继续享有国家勋章、国家荣誉称号将会严重损害国家最高荣誉的声誉的，由全国人民代表大会常务委员会决定撤销其国家勋章、国家荣誉称号并予以公告。"

@[legal_model] def groundsModel : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art18
     methods := [.literal]
     conclusion := "或者连接两类行为，逗号后的声誉要件约束两支。任一行为成立且声誉要件成立，方具备全国人大常委会决定撤销并公告的实体条件。"
     scopeNote := "只核对获得者的实体条件，不推定决定或公告已经作出。"
     externalFacts := ["依法判刑、其他严重违法违纪等行为及继续享有的声誉影响分别核定。"] },
   revocationGrounds⟩

/-- 两支均须满足声誉要件；其中一支已证实时无需等另一支查清。 -/
theorem grounds_iff (s o h : FactStatus) :
    groundsModel.expected s o h = .established ↔
      (s = .established ∨ o = .established) ∧ h = .established := by
  cases s <;> cases o <;> cases h <;> decide

/-- 声誉要件已否定，或两类行为都已排除，才可给出否定判断。 -/
theorem grounds_negated_iff (s o h : FactStatus) :
    groundsModel.expected s o h = .negated ↔
      h = .negated ∨ (s = .negated ∧ o = .negated) := by
  cases s <;> cases o <;> cases h <;> decide

/-- 未定的声誉影响在两类行为均排除时不妨碍否定，否则保留未定。 -/
theorem harm_pending (s o : FactStatus) :
    groundsModel.expected s o .undetermined = .undetermined ↔
      s ≠ .negated ∨ o ≠ .negated := by
  cases s <;> cases o <;> decide

/-- 已判刑而声誉要件不成立，与未判刑但另一支和声誉要件均成立。 -/
example : groundsModel.expected .established .negated .negated = .negated ∧
    groundsModel.expected .negated .established .established = .established := by decide

/-- 对在世获得者，revoked 专指该项荣誉已依本法被撤销的法律状态。 -/
@[legal_model] def stillEnjoys (revoked : FactStatus) : FactStatus := revoked.not

@[legal_source] def art13 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_041", "2015-12-27", .ordinary 13, "1"⟩
  quotation := "国家勋章和国家荣誉称号为其获得者终身享有，但依照本法规定被撤销的除外。"

@[legal_model] def enjoymentModel : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art13
     methods := [.literal, .systematic]
     conclusion := "终身享有以已依法撤销为例外。即使具备第十八条的实体条件，也不能用该判断替代已经撤销的事实。"
     scopeNote := "限在世获得者，不判断决定与公告的效力时点或身后实物保管。"
     supporting := [⟨art18, .relatedProvision, "同版第十八条指定全国人大常委会决定撤销并予以公告。"⟩]
     externalFacts := ["该项荣誉是否已依本法被撤销须另行核实。"] },
   stillEnjoys⟩

/-- 分别刻画仍享有、已失去和待核三种结果。 -/
theorem enjoyment_cases (r : FactStatus) :
    (enjoymentModel.expected r = .established ↔ r = .negated) ∧
    (enjoymentModel.expected r = .negated ↔ r = .established) ∧
    (enjoymentModel.expected r = .undetermined ↔ r = .undetermined) := by
  cases r <;> decide

/-- 反例：以实体条件直接替代已撤销状态，会把尚未撤销误判为丧失荣誉。 -/
theorem grounds_do_not_end_enjoyment :
    groundsModel.expected .established .undetermined .established = .established ∧
    enjoymentModel.expected .negated = .established ∧
    enjoymentModel.expected .established = .negated := by decide

/-! ## 逐条原文—规则机器核验对照 -/

/-- 第十三条终身享有规则与第十八条撤销决定规则。 -/
@[legal_model, legal_non_action] inductive HonorRule where
  | lifetimeEnjoymentUnlessRevoked
  | revocationGrounds
  | revocationDecisionAndAnnouncement
  deriving DecidableEq, Repr

@[legal_model] def art13Scope : LegalModel (List HonorRule) :=
  ⟨enjoymentModel.reading, [.lifetimeEnjoymentUnlessRevoked]⟩

@[legal_model] def art13Mapping : LegalModel.EnumerationMapping art13Scope :=
  art13Scope.mapSingle "国家勋章和国家荣誉称号为其获得者终身享有，但依照本法规定被撤销的除外"

@[norm_projection] def art13Projection : LegalModel.EnumerationProjection art13Scope :=
  art13Mapping.statement .right "国家勋章和国家荣誉称号获得者"
    (decode := art13Mapping.decodeExact
      "终身享有国家勋章和国家荣誉称号"
      "国家勋章和国家荣誉称号为其获得者终身享有，但依照本法规定被撤销的除外")
    (exceptions := ["依照本法规定被撤销的除外"])
    (proceduralTiming := some "终身")

/-- 第十八条全句：两类行为与声誉要件构成的撤销条件。 -/
@[legal_model] def art18Scope : LegalModel (List HonorRule) :=
  ⟨groundsModel.reading, [.revocationGrounds]⟩

@[legal_model] def art18Mapping : LegalModel.EnumerationMapping art18Scope :=
  art18Scope.mapSingle "国家勋章和国家荣誉称号获得者因犯罪被依法判处刑罚或者有其他严重违法、违纪等行为，继续享有国家勋章、国家荣誉称号将会严重损害国家最高荣誉的声誉的，由全国人民代表大会常务委员会决定撤销其国家勋章、国家荣誉称号并予以公告"

/-- 第十八条后句：全国人大常委会决定撤销并予以公告。 -/
@[legal_model] def art18DecisionScope : LegalModel (List HonorRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_041", "2015-12-27"⟩ (.ordinary 18) "1"
    "由全国人民代表大会常务委员会决定撤销其国家勋章、国家荣誉称号并予以公告。").literalModel
    "具备第十八条条件时，由全国人大常委会决定撤销该项荣誉并予以公告。"
    "对应第十八条后句的决定机关与行为，不推定决定已经作出。"
    [.revocationDecisionAndAnnouncement]
    (supporting := [⟨art18, .relatedProvision, "同条前半句的撤销条件。"⟩])

@[legal_model] def art18DecisionMapping : LegalModel.EnumerationMapping art18DecisionScope :=
  art18DecisionScope.mapSingle "由全国人民代表大会常务委员会决定撤销其国家勋章、国家荣誉称号并予以公告"

@[norm_projection] def art18Projection : LegalModel.EnumerationProjection art18DecisionScope :=
  art18DecisionMapping.statement .authority "全国人民代表大会常务委员会"
    (decode := art18DecisionMapping.decodeWrapped "由全国人民代表大会常务委员会")
    (prerequisites :=
      ["因犯罪被依法判处刑罚或者有其他严重违法、违纪等行为",
       "继续享有国家勋章、国家荣誉称号将会严重损害国家最高荣誉的声誉"])

end CnLaw.Semantics.StateHonors
