import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Trust.TrustEnforcement

/-!
# 《中华人民共和国信托法》第十七条逐条原文—规则机器核验投影

对应 `CnLaw.Semantics.CivilCommercial.Trust.TrustEnforcement`（2001-04-28 通过、2001-10-01 施行）。
在不扰动既有规则定义与已证定理的前提下，补齐第 17 条第 1 款与第 2 款的权威全文映射与逐条核验投影。
-/

namespace CnLaw.Semantics.Trust.TrustEnforcementNormVerify
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive TrustEnforcementClause where
  | art17p1BarredIntro
  | art17p1Item1Priority
  | art17p1Item2TrustDebt
  | art17p1Item3PropertyTax
  | art17p1Item4OtherLaw
  | art17p2ObjectionRight
  deriving DecidableEq, Repr

@[legal_model] def art17p1Model : LegalModel (List TrustEnforcementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 17 "1"
    "除因下列情形之一外，对信托财产不得强制执行：").literalModel
    "除因法定四种例外情形之一外，对信托财产不得强制执行。"
    "仅核对第 17 条第 1 款统领句。"
    [.art17p1BarredIntro]

@[legal_model] def art17p1Map : LegalModel.EnumerationMapping art17p1Model :=
  art17p1Model.mapSingleExplicit "除因下列情形之一外，对信托财产不得强制执行：" [.art17p1BarredIntro]

@[norm_projection] def art17p1Projection : LegalModel.EnumerationProjection art17p1Model :=
  art17p1Map.statement .prohibition "任何主体"
    (decode := art17p1Map.decodeExact
      "对信托财产不得强制执行"
      "除因下列情形之一外，对信托财产不得强制执行：")
    (exceptions := [
      "设立信托前债权人已对该信托财产享有优先受偿的权利，并依法行使该权利的",
      "受托人处理信托事务所产生债务，债权人要求清偿该债务的",
      "信托财产本身应担负的税款",
      "法律规定的其他情形"])

@[legal_model] def art17p1ItemsModel : LegalModel (List TrustEnforcementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 17 "1"
    "（一）设立信托前债权人已对该信托财产享有优先受偿的权利，并依法行使该权利的；\n（二）受托人处理信托事务所产生债务，债权人要求清偿该债务的；\n（三）信托财产本身应担负的税款；\n（四）法律规定的其他情形。").literalModel
    "第 17 条第 1 款列举的四项强制执行例外情形。"
    "覆盖第 17 条第 1 款全部四项子目原文。"
    [.art17p1Item1Priority, .art17p1Item2TrustDebt, .art17p1Item3PropertyTax, .art17p1Item4OtherLaw]

@[legal_model] def art17p1ItemsMap : LegalModel.EnumerationMapping art17p1ItemsModel :=
  art17p1ItemsModel.mapAtoms [
    ("（一）设立信托前债权人已对该信托财产享有优先受偿的权利，并依法行使该权利的；", .art17p1Item1Priority),
    ("（二）受托人处理信托事务所产生债务，债权人要求清偿该债务的；", .art17p1Item2TrustDebt),
    ("（三）信托财产本身应担负的税款；", .art17p1Item3PropertyTax),
    ("（四）法律规定的其他情形。", .art17p1Item4OtherLaw)]

@[legal_model] def art17p2Model : LegalModel (List TrustEnforcementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_016", "2001-04-28"⟩ 17 "2"
    "对于违反前款规定而强制执行信托财产，委托人、受托人或者受益人有权向人民法院提出异议。").literalModel
    "对于违反第 17 条第 1 款规定而强制执行信托财产的，委托人、受托人或者受益人有权向人民法院提出异议。"
    "仅核对第 17 条第 2 款。"
    [.art17p2ObjectionRight]

@[legal_model] def art17p2Map : LegalModel.EnumerationMapping art17p2Model :=
  art17p2Model.mapSingleExplicit "对于违反前款规定而强制执行信托财产，委托人、受托人或者受益人有权向人民法院提出异议" [.art17p2ObjectionRight]

@[norm_projection] def art17p2Projection : LegalModel.EnumerationProjection art17p2Model :=
  art17p2Map.statement .right "委托人、受托人或者受益人"
    (decode := art17p2Map.decodeExact
      "有权向人民法院提出异议"
      "对于违反前款规定而强制执行信托财产，委托人、受托人或者受益人有权向人民法院提出异议")
    (prerequisites := ["对于违反前款规定而强制执行信托财产"])

end CnLaw.Semantics.Trust.TrustEnforcementNormVerify
